"""kit#616: calls to the pinned software-double helpers in the allowlisted volatile semantic check."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import match
import plausible
import software_double_profile as double
import software_float_profile as software_float
import volatile_loop_induction as induction
import volatile_semantics as semantics
from test_volatile_semantics import DECLARATION, HEADER, SYMBOL, assembly
import test_volatile_loop_induction as loops

try:
    import capstone  # noqa: F401
except ImportError:
    capstone = None

BASE = 0x08000000
PRELUDE = "int func_08028C34(int a);\n"


def helper_rows():
    """index rows for every pinned helper body and the private bodies they call"""
    rows = {}
    for start, end, count, _ in double.IDENTITIES + double.WIDE_IDENTITIES + double.DIVISION_IDENTITIES:
        rows.setdefault(start, (end, count))
    return sorted((start, end, count) for start, (end, count) in rows.items())


def snapshots(extra=()):
    entries = [{"rom": f"0x{a:08X}", "end": f"0x{b:08X}", "mode": "thumb", "instrs": n}
               for a, b, n in sorted(list(extra) + helper_rows())]
    mapping = json.dumps(entries).encode()
    index = "".join(f"{a:08X} {b:08X} {b - a} {n} return\n" for a, b, n in sorted(list(extra) + helper_rows())).encode()
    return mapping, index


@unittest.skipUnless(capstone, "capstone required")
class DoubleHelperTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        selected = os.environ.get("FFTA_ROM")
        if not selected or not Path(selected).is_file():
            raise unittest.SkipTest("FFTA_ROM must reference the approved ROM")
        cls.rom = Path(selected).read_bytes()
        if hashlib.sha256(cls.rom).hexdigest() != software_float.ROM_SHA256:
            raise unittest.SkipTest("FFTA_ROM is not the approved image")
        cls.mapping, cls.index = snapshots()

    def helpers(self, rom=None, mapping=None):
        return semantics.DoubleHelpers(self.rom if rom is None else rom,
                                       self.mapping if mapping is None else mapping, self.index)

    def compare(self, real, stripped, helpers=True, prelude=PRELUDE):
        token = semantics.DOUBLE_HELPERS.set(self.helpers() if helpers is True else helpers)
        try:
            return semantics._compare_compiles(real, stripped, prelude, SYMBOL, DECLARATION)
        finally:
            semantics.DOUBLE_HELPERS.reset(token)

    def refused(self, real, stripped, reason, **kwargs):
        with self.assertRaises(semantics.SemanticError) as caught:
            self.compare(real, stripped, **kwargs)
        self.assertIn(reason, str(caught.exception))

    def test_the_table_is_every_pinned_helper(self):
        self.assertEqual(set(semantics.DOUBLE_INTERFACES), set(double.OPERATIONS) | set(double.WIDE_OPERATIONS))
        # the ROM confirms only that the result registers are written, so the C types fix the rows
        self.assertEqual(semantics.DOUBLE_INTERFACES, {
            "__floatsidf": (1, 2), "__fixdfsi": (2, 1), "__fixunsdfsi": (2, 1), "__truncdfsf2": (2, 1),
            "__floatdidf": (2, 2), "__fixunsdfdi": (2, 2), "__negdf2": (2, 2), "__negdi2": (2, 2),
            "__fixdfdi": (2, 2),
            "__adddf3": (4, 2), "__subdf3": (4, 2), "__muldf3": (4, 2), "__divdf3": (4, 2),
            "__muldi3": (4, 2), "__divdi3": (4, 2), "__ltdf2": (4, 1), "__cmpdi2": (4, 1)})
        for name, (arguments, results) in semantics.DOUBLE_INTERFACES.items():
            with self.subTest(helper=name):
                self.assertIn(arguments, (1, 2, 4))
                self.assertIn(results, (1, 2))

    def test_each_interface_is_the_one_its_rom_code_has(self):
        helpers = self.helpers()
        for name, (arguments, results) in semantics.DOUBLE_INTERFACES.items():
            with self.subTest(helper=name):
                count, words, reads, writes = helpers.interface(name)
                self.assertEqual((count, words), (arguments, results))
                self.assertEqual(reads, frozenset(f"r{n}" for n in range(arguments)))
                self.assertLessEqual({f"r{n}" for n in range(results)}, writes)
        self.assertEqual(helpers.interface("__floatsidf")[3], frozenset({"r0", "r1", "r2"}))
        self.assertEqual(helpers.interface("__cmpdi2")[3], frozenset({"r0"}))

    def test_a_row_the_rom_code_contradicts_is_refused(self):
        for name, row in (("__floatsidf", (2, 2)), ("__muldf3", (2, 2)), ("__fixdfsi", (1, 1)),
                          ("__cmpdi2", (4, 2)), ("__floatsidf", (1, 4))):
            with self.subTest(helper=name, row=row), mock.patch.dict(semantics.DOUBLE_INTERFACES, {name: row}):
                with self.assertRaises(semantics.SemanticError) as caught:
                    self.helpers().interface(name)
                self.assertIn(f"the ROM code of {name} reads", str(caught.exception))

    def test_an_underivable_interface_is_refused(self):
        helpers = self.helpers()
        with mock.patch.object(semantics.RomInterfaces, "__call__", return_value=None):
            with self.assertRaises(semantics.SemanticError) as caught:
                helpers.interface("__floatsidf")
        self.assertIn("cannot be derived", str(caught.exception))

    def test_an_unpinned_helper_body_or_index_is_refused(self):
        start = double.OPERATIONS["__floatsidf"]
        changed = bytearray(self.rom)
        changed[start - BASE + 6] ^= 1
        entries = json.loads(self.mapping)
        entries = [entry for entry in entries if int(entry["rom"], 16) != 0x08142D34]
        for helpers in (self.helpers(rom=bytes(changed)), self.helpers(mapping=json.dumps(entries).encode())):
            with self.subTest(), self.assertRaises(semantics.SemanticError) as caught:
                helpers.interface("__muldf3")
            self.assertIn("not pinned to this ROM", str(caught.exception))

    def test_the_wide_closure_is_pinned_before_a_wide_helper_is_trusted(self):
        # str r4, [sp, #0x58] for str r4, [sp]: __divdi3 then writes the caller's frame at entry sp + 4.
        # The binary64 closures do not cover __divdi3; the wide-integer closure proof refuses it.
        changed = bytearray(self.rom)
        self.assertEqual(changed[0x0814228E - BASE:0x08142290 - BASE], b"\x00\x94")
        changed[0x0814228E - BASE] = 0x16
        helpers = self.helpers(rom=bytes(changed))
        self.assertEqual(helpers.interface("__floatsidf")[0], 1)
        for name in ("__divdi3", "__muldi3"):
            # the wide-integer closure is proved whole, so __muldi3 falls with __divdi3
            with self.subTest(helper=name), self.assertRaises(semantics.SemanticError) as caught:
                helpers.interface(name)
            self.assertIn("not pinned to this ROM", str(caught.exception))
        self.assertEqual(self.helpers().interface("__divdi3")[:2], (4, 2))

    def test_a_helper_call_needs_the_pinned_helpers(self):
        call = assembly("push\t{lr}", "bl\t__floatsidf", "pop\t{r1}", "bx\tr1")
        self.refused(call, call, "no prototype with a fixed argument list", helpers=None)
        self.assertEqual(self.compare(call, call)[0][1], 1)

    def test_only_the_argument_words_are_compared(self):
        def call(helper, value):
            return assembly("push\t{lr}", f"mov\tr1, #{value}", f"bl\t{helper}", "pop\t{r1}", "bx\tr1")
        # r1 is not an argument of the one-word __floatsidf, but is one of the two-word __fixdfsi
        self.assertEqual(self.compare(call("__floatsidf", 1), call("__floatsidf", 2))[0][1], 1)
        self.refused(call("__fixdfsi", 1), call("__fixdfsi", 2), "differ in observable behaviour")
        # a four-word helper compares r3, a one- or two-word one does not
        def r3(helper, value):
            return assembly("push\t{lr}", f"mov\tr3, #{value}", f"bl\t{helper}", "pop\t{r1}", "bx\tr1")
        self.refused(r3("__muldf3", 1), r3("__muldf3", 2), "differ in observable behaviour")
        self.assertEqual(self.compare(r3("__fixdfsi", 1), r3("__fixdfsi", 2))[0][1], 1)

    def test_a_two_word_result_compares_like_r0(self):
        def returned(helper, register):
            return assembly("push\t{lr}", f"bl\t{helper}", f"mov\tr0, {register}", "pop\t{r1}", "bx\tr1")
        self.assertEqual(self.compare(returned("__floatsidf", "r1"), returned("__floatsidf", "r1"))[0][1], 1)
        self.refused(returned("__floatsidf", "r1"), returned("__floatsidf", "r0"), "differ in observable behaviour")
        self.refused(returned("__muldf3", "r1"), returned("__muldf3", "r2"), "differ in observable behaviour")

    def test_an_unwritten_r3_keeps_its_value_through_the_call(self):
        # __floatsidf may leave r3 alone, so a different r3 before it is a different r3 after it;
        # __fixdfsi writes r3 on every path, so what r3 held before is gone
        def kept(helper, value):
            return assembly("push\t{lr}", f"mov\tr3, #{value}", f"bl\t{helper}", "mov\tr0, r3",
                            "pop\t{r1}", "bx\tr1")
        self.refused(kept("__floatsidf", 1), kept("__floatsidf", 2), "differ in observable behaviour")
        self.assertEqual(self.compare(kept("__floatsidf", 1), kept("__floatsidf", 1))[0][1], 1)
        self.assertEqual(self.compare(kept("__fixdfsi", 1), kept("__fixdfsi", 2))[0][1], 1)
        # a dead read-modify-write load in r3 stays live across __floatsidf and dies at __fixdfsi
        def dead(helper, after):
            # r1 held the object's address, which the two-word __fixdfsi would be passed
            return assembly("push\t{lr}", "ldr\tr1, .L3", "ldrb\tr2, [r0, #4]", "add\tr1, r1, #60",
                            "ldrb\tr3, [r1]", "strb\tr2, [r1]", "mov\tr1, #0", f"bl\t{helper}", *after)
        for helper, after, passes in (("__floatsidf", ("pop\t{r1}", "bx\tr1"), True),
                                      ("__floatsidf", ("mov\tr0, r3", "pop\t{r1}", "bx\tr1"), False),
                                      ("__fixdfsi", ("mov\tr0, r3", "pop\t{r1}", "bx\tr1"), True)):
            real = dead(helper, after)
            stripped = real.replace("ldrb\tr3, [r1]\n\t", "")
            with self.subTest(helper=helper, after=after):
                if passes:
                    results = self.compare(real, stripped, prelude="int func_08028C34(u8 *p);\n")
                    self.assertEqual(results[0][2], [4])
                    # the dead load relies on what the helper's ROM code reads and writes
                    interface = "{r0} writes {r0, r1, r2}" if helper == "__floatsidf" else \
                        "{r0, r1} writes {r0, r1, r2, r3}"
                    self.assertIn(f"callee interfaces from ROM: {helper} reads {interface}",
                                  semantics.record(SYMBOL, results))
                else:
                    self.refused(real, stripped, "without the read-modify-write load",
                                 prelude="int func_08028C34(u8 *p);\n")

    def test_a_kept_register_holds_no_memory_value_unless_it_did(self):
        # r3 (across __floatsidf) and r1 (across __cmpdi2, which writes only r0) are kept but were
        # built from immediates, so the zero they give may build an object offset
        for setup, helper, register in ((("mov\tr3, #4",), "__floatsidf", "r3"),
                                        (("mov\tr1, #4", "mov\tr2, #0", "mov\tr3, #0"), "__cmpdi2", "r1")):
            kept = assembly("push\t{lr}", *setup, f"bl\t{helper}", f"sub\tr2, {register}, {register}", "ldr\tr1, .L3",
                            "add\tr1, r1, r2", "mov\tr0, #1", "strb\tr0, [r1, #4]", "pop\t{r1}", "bx\tr1")
            with self.subTest(helper=helper):
                self.assertEqual(self.compare(kept, kept)[0][1], 1)

    def test_a_kept_register_stays_a_value_read_back_from_memory(self):
        # r3 is read back from memory, kept through __floatsidf and then builds an object address
        kept = assembly("push\t{lr}", "ldr\tr3, [r0]", "bl\t__floatsidf", "ldr\tr1, .L3", "add\tr1, r1, r3",
                        "mov\tr2, #1", "strb\tr2, [r1]", "pop\t{r1}", "bx\tr1")
        self.refused(kept, kept, "computed from a value read back from memory")

    def test_a_source_that_defines_a_helper_name_is_refused(self):
        call = assembly("push\t{lr}", "bl\t__floatsidf", "pop\t{r1}", "bx\tr1")
        defined = call + assembly("bx\tlr", name="__floatsidf").split(".gcc2_compiled.:\n", 1)[1]
        self.refused(defined, defined, "defines __floatsidf, the name of a pinned software-double helper")
        # without the pinned helpers it is an ordinary call (which then needs a prototype)
        self.refused(defined, defined, "no prototype with a fixed argument list", helpers=None)

    def test_the_record_names_each_helper_and_its_interface(self):
        call = assembly("push\t{lr}", "bl\t__floatsidf", "bl\t__fixdfsi", "pop\t{r1}", "bx\tr1")
        token = semantics.DOUBLE_HELPERS.set(self.helpers())
        try:
            results = semantics.compare(call, call, PRELUDE, SYMBOL, DECLARATION, call)
        finally:
            semantics.DOUBLE_HELPERS.reset(token)
        text = semantics.record(SYMBOL, results, perturbed=True)
        self.assertIn("software-double helper calls by their pinned word interfaces, checked against their ROM "
                      "code (argument words exactly, result words as written registers): __fixdfsi 2 in, 1 out (reads {r0, r1} writes {r0, r1, r2, r3}); __floatsidf 1 in, "
                      "2 out (reads {r0} writes {r0, r1, r2}) (software-double-call-interface-v1)", text)
        plain = assembly("bx\tlr")
        # one DoubleHelpers serves every compare of a check: each record names only its own calls
        helpers = self.helpers()
        token = semantics.DOUBLE_HELPERS.set(helpers)
        try:
            semantics.compare(call, call, PRELUDE, SYMBOL, DECLARATION, call)
            results = semantics.compare(plain, plain, PRELUDE, SYMBOL, DECLARATION, plain)
        finally:
            semantics.DOUBLE_HELPERS.reset(token)
        self.assertNotIn("software-double helper", semantics.record(SYMBOL, results, perturbed=True))

    def test_loop_induction_reads_kills_and_returns(self):
        helpers = self.helpers()
        token = semantics.DOUBLE_HELPERS.set(helpers)
        try:
            context = induction.Context("func_08028C34", {}, SYMBOL, None)
            for name in ("__floatsidf", "__fixdfsi", "__cmpdi2"):
                with self.subTest(helper=name):
                    returned = context.return_registers(name, None)
                    self.assertEqual(returned, induction.popped_return_registers(
                        helpers.rom, double.OPERATIONS[name]))
            self.assertEqual(context.returns["__floatsidf"], frozenset({"r2"}))
            self.assertEqual(context.returns["__cmpdi2"], frozenset())
        finally:
            semantics.DOUBLE_HELPERS.reset(token)

    def test_a_kept_register_renumbers_its_call_and_what_it_held(self):
        value = ("clobber", 3, "r3", ("ret", 1))
        self.assertEqual(semantics.canonical_versions(value, {3: 2, 1: 0}), ("clobber", 2, "r3", ("ret", 0)))
        with self.assertRaises(semantics.SemanticError):
            semantics.canonical_versions(value, {3: 2})


@unittest.skipUnless(capstone, "capstone required")
class InductionDoubleHelperTests(loops.Base):
    """a helper call in a loop the bounded check cannot finish: the induction run's call model"""

    setUpClass = classmethod(DoubleHelperTests.setUpClass.__func__)

    def setUp(self):
        token = semantics.DOUBLE_HELPERS.set(semantics.DoubleHelpers(self.rom, self.mapping, self.index))
        self.addCleanup(semantics.DOUBLE_HELPERS.reset, token)

    def interfaces(self):
        return semantics.RomInterfaces(*loops.synthetic_rom())

    def test_an_unwritten_r3_through_a_helper_reaches_the_next_call(self):
        def body(helper, *before):
            return loops.FRAME + loops.loop(*before, "mov\tr0, r4", f"bl\t{helper}", "bl\t__muldf3") + \
                loops.MEMBER + loops.END
        message = self.refused(body("__floatsidf", ("real", "mov\tr3, #7"), ("stripped", "mov\tr3, #8")),
                               "differ in observable behaviour")
        self.assertIn("real call __muldf3(", message)
        self.compare(body("__floatsidf", "mov\tr3, #7"))
        # __fixdfsi writes r3 on every path, so what it held before is not passed on
        self.compare(body("__fixdfsi", ("real", "mov\tr3, #7"), ("stripped", "mov\tr3, #8")))

    def test_a_register_the_helper_kills_is_not_related_at_the_cut(self):
        # r2 differs before the loop, and __floatsidf writes it before anything reads it
        body = loops.FRAME + (("real", "mov\tr2, #7"), ("stripped", "mov\tr2, #8")) + \
            loops.loop("mov\tr0, r4", "bl\t__floatsidf") + loops.MEMBER + loops.END
        self.compare(body)

    def test_the_result_does_not_hang_on_the_call_site(self):
        # the dead load before the loop moves the call site; the result is the call's own
        # (MEMBER leaves the object's address in r1, which the wider helpers would be passed)
        for helper in ("__floatsidf", "__fixdfsi", "__cmpdi2"):
            with self.subTest(helper=helper):
                self.compare(loops.FRAME + loops.MEMBER + loops.loop("mov\tr0, r4", "mov\tr1, #0",
                                                                     f"bl\t{helper}", "bl\tfunc_08000240") +
                             loops.END, self.interfaces())

    def test_the_return_address_a_helper_leaves_hangs_on_the_call_site(self):
        # __floatsidf returns through r2 (pop {r2}; bx r2), so r2 after it is the return address,
        # which the dead load before the loop moves; r1 is the result's second word
        def body(register):
            return loops.FRAME + loops.MEMBER + loops.loop("mov\tr0, r4", "bl\t__floatsidf",
                                                           f"mov\tr0, {register}", "bl\tfunc_08000240") + loops.END
        self.compare(body("r1"), self.interfaces())
        self.refused(body("r2"), "differ in observable behaviour", self.interfaces())

    def test_without_the_pinned_helpers_the_call_has_no_interface(self):
        semantics.DOUBLE_HELPERS.set(None)
        body = loops.FRAME + loops.loop("mov\tr0, r4", "bl\t__floatsidf") + loops.MEMBER + loops.END
        with self.assertRaises(semantics.SemanticError) as caught:
            self.compare(body)
        self.assertIn("no prototype with a fixed argument list", str(caught.exception))


@unittest.skipUnless(capstone, "capstone required")
class CompiledDoubleHelperTests(unittest.TestCase):
    """the check through agbcc and match.py: a natural double expression on a pinned member"""

    @classmethod
    def setUpClass(cls):
        selected = os.environ.get("FFTA_ROM")
        if not selected or not Path(selected).is_file():
            raise unittest.SkipTest("FFTA_ROM must reference the approved ROM")
        if hashlib.sha256(Path(selected).read_bytes()).hexdigest() != software_float.ROM_SHA256:
            raise unittest.SkipTest("FFTA_ROM is not the approved image")
        cls.directory = tempfile.TemporaryDirectory()
        cls.root = Path(cls.directory.name)
        entry = plausible.volatile_allow_entries()[0]
        for name in ("config", "src", "include", "symbols"):
            (cls.root / name).mkdir()
        (cls.root / "config" / "data_symbols.json").write_text(json.dumps({entry["symbol"]: entry["address"]}))
        declaration = entry["declaration"].replace("; ", ";\n    ")
        (cls.root / entry["header"]).write_text(HEADER.format(declaration=declaration))
        shutil.copyfile(selected, cls.root / "baserom.bin")
        mapping, index = snapshots([(0x08028C34, 0x08028C36, 1)])
        (cls.root / "config" / "functions.json").write_bytes(mapping)
        (cls.root / "symbols" / "functions.txt").write_bytes(index)
        cls.member = "bg0hofs"

    @classmethod
    def tearDownClass(cls):
        cls.directory.cleanup()

    def check(self, body):
        (self.root / "src" / "08028C34.c").write_text(
            '#include "control_flags.h"\n' + f"void func_08028C34(int x)\n{{\n{body}\n}}\n")
        with mock.patch.dict(os.environ, FFTA_ROM=str(self.root / "baserom.bin")):
            return match.allowlisted_volatile_semantics(self.root, 0x08028C34)

    def test_a_malformed_function_index_leaves_the_check_without_helpers(self):
        mapping = self.root / "config" / "functions.json"
        saved = mapping.read_bytes()
        mapping.write_bytes(b"{not json")
        try:
            (record,) = self.check(f"{SYMBOL}.{self.member} = x;")
            self.assertNotIn("software-double helper", record)
            with self.assertRaises(ValueError) as caught:
                self.check(f"{SYMBOL}.{self.member} = (int)(x * 1.5);")
            self.assertIn("no prototype with a fixed argument list", str(caught.exception))
        finally:
            mapping.write_bytes(saved)

    def test_a_double_expression_on_a_pinned_member(self):
        body = f"{SYMBOL}.{self.member} = (int)(x * 1.5);"
        (record,) = self.check(body)
        self.assertIn("__floatsidf 1 in, 2 out", record)
        self.assertIn("__muldf3 4 in, 2 out", record)
        self.assertIn("__fixdfsi 2 in, 1 out", record)
        # the same source without a pinned index has no helper interface
        index = self.root / "symbols" / "functions.txt"
        saved = index.read_bytes()
        index.rename(self.root / "functions.txt.aside")
        try:
            with self.assertRaises(ValueError) as caught:
                self.check(body)
            self.assertIn("no prototype with a fixed argument list", str(caught.exception))
        finally:
            (self.root / "functions.txt.aside").rename(index)
        self.assertEqual(index.read_bytes(), saved)


if __name__ == "__main__":
    unittest.main()
