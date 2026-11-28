"""A store of a branch-proven constant is no self-assignment (volatile_semantics.branch_constants).

agbcc's cse stores `sym.x = 0;` in the arm of `if (sym.x != 0) ... else` from the register the
`cmp rN, #0; beq` tested (0809E8F8, `strb r2, [r4]`).  On the edge that implies rN == K, every
register joined to rN by register-to-register copies holds K, so check 4 lets such a store through
and the record lists it.  The values stay symbolic: only that exemption changes.
"""
import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import match
import plausible
import volatile_loop_induction
import volatile_semantics as semantics
import test_volatile_semantics as fixtures

SYMBOL = fixtures.SYMBOL
SELF = "self-assignment"


def shape(*, load=("ldrb\tr0, [r4]", "add\tr2, r0, #0"), test=("cmp\tr2, #0", "beq\t.L10"),
          other=("ldrb\tr1, [r4]", "mov\tr1, #1", "strb\tr1, [r4]", "b\t.L11"),
          arm=("ldrb\tr1, [r4]", "strb\tr2, [r4]"), stripped=False):
    """`if (sym.unknown_3D != 0) sym.unknown_3D = 1; else sym.unknown_3D = 0;` as agbcc spells it,
    the zero stored from the tested register; stripped drops the read-modify-write loads"""
    if stripped:
        other = tuple(line for line in other if line != "ldrb\tr1, [r4]")
        arm = tuple(line for line in arm if line != "ldrb\tr1, [r4]")
    return fixtures.assembly("ldr\tr4, .L3", "add\tr4, r4, #61", *load, *test, *other, ".L10:", *arm,
                             ".L11:", "bx\tlr")


def plain(real):
    """the stripped compile of a shape: the same code without the read-modify-write loads (`ldrb r1, [r4]`)"""
    return real.replace("\tldrb\tr1, [r4]\n", "")


def compare(real, stripped=None):
    return fixtures.compare(real, plain(real) if stripped is None else stripped)


class BranchConstantTests(unittest.TestCase):
    def refused(self, real, reason=SELF, stripped=None):
        with self.assertRaises(semantics.SemanticError) as caught:
            compare(real, stripped)
        self.assertIn(reason, str(caught.exception))

    def admitted(self, real, stripped=None):
        results = compare(real, stripped)
        record = semantics.record(SYMBOL, results)
        self.assertIn("branch-proven constant stores: ", record)
        return record

    def test_the_tested_register_stored_on_the_equality_edge_is_a_constant(self):
        record = self.admitted(shape())
        self.assertEqual(plain(shape()), shape(stripped=True))
        self.assertIn("branch-proven constant stores: `strb r2, [r4]` (instruction 12) stores r2 = 0x0 to "
                      f"{SYMBOL}+0x3d, proved by `cmp r2, #0` (instruction 5) and the taken `beq .L10` "
                      "(instruction 6)", record)

    def test_without_the_rule_it_is_a_self_assignment(self):
        with mock.patch.object(semantics.Executor, "BRANCH_CONSTANTS", False):
            self.refused(shape())
        # relational loop induction merges states at its cuts and joins: the rule is off there
        self.assertFalse(volatile_loop_induction.InductionExecutor.BRANCH_CONSTANTS)
        self.assertTrue(semantics.Executor.BRANCH_CONSTANTS)

    def test_the_untaken_bne_is_the_equality_edge_too(self):
        real = fixtures.assembly("ldr\tr4, .L3", "add\tr4, r4, #61", "ldrb\tr0, [r4]", "add\tr2, r0, #0",
                                 "cmp\tr2, #0", "bne\t.L10", "ldrb\tr1, [r4]", "strb\tr2, [r4]", "b\t.L11",
                                 ".L10:", "ldrb\tr1, [r4]", "mov\tr1, #1", "strb\tr1, [r4]", ".L11:", "bx\tlr")
        self.assertIn("and the untaken `bne .L10` (instruction 6)", self.admitted(real))

    def test_other_constants_and_copies_of_the_tested_register(self):
        # K need not be 0; the copy's source, a high-register copy and a copy made after the edge hold it
        self.assertIn("stores r2 = 0x5", self.admitted(shape(test=("cmp\tr2, #5", "beq\t.L10"))))
        self.assertIn("stores r0 = 0x0", self.admitted(shape(arm=("ldrb\tr1, [r4]", "strb\tr0, [r4]"))))
        self.assertIn("stores r3 = 0x0", self.admitted(shape(
            load=("ldrb\tr0, [r4]", "add\tr2, r0, #0", "mov\tr8, r2"),
            arm=("mov\tr3, r8", "ldrb\tr1, [r4]", "strb\tr3, [r4]"))))
        self.assertIn("stores r3 = 0x0", self.admitted(shape(arm=("add\tr3, r2, #0", "ldrb\tr1, [r4]",
                                                                    "strb\tr3, [r4]"))))

    def test_the_inequality_edge_proves_nothing(self):
        # the store on the taken `bne` is a real self-assignment
        self.refused(shape(test=("cmp\tr2, #0", "bne\t.L10")))

    def test_no_other_condition_narrows(self):
        # `bls` after `cmp r2, #0` implies r2 == 0 as well; only `beq` and `bne` are admitted
        for condition in ("bls", "bcc", "bcs", "bhi", "blt", "bge", "bgt", "ble", "bmi", "bpl"):
            with self.subTest(condition=condition):
                self.refused(shape(test=("cmp\tr2, #0", f"{condition}\t.L10")))

    def test_an_equal_value_that_is_not_a_copy_is_not_narrowed(self):
        # r3 = (r0 + 1) - 1 holds the loaded value, but by arithmetic, not a copy
        self.refused(shape(load=("ldrb\tr0, [r4]", "add\tr3, r0, #1", "sub\tr3, r3, #1", "add\tr2, r0, #0"),
                           arm=("ldrb\tr1, [r4]", "strb\tr3, [r4]")))

    def test_a_write_to_the_copy_s_source_ends_its_class(self):
        # control: r0, the copy's source, holds the value at the `cmp`
        self.admitted(shape(arm=("ldrb\tr1, [r4]", "strb\tr0, [r4]")))
        # r0 rewritten (with the same value) between the copy and the `cmp`: no longer a holder
        self.refused(shape(load=("ldrb\tr0, [r4]", "add\tr2, r0, #0", "add\tr0, r0, #1", "sub\tr0, r0, #1"),
                           arm=("ldrb\tr1, [r4]", "strb\tr0, [r4]")))
        # and the class is the copies' alone: rewriting the copy leaves the source a holder of nothing
        self.refused(shape(load=("ldrb\tr0, [r4]", "add\tr2, r0, #0", "add\tr2, r2, #1", "sub\tr2, r2, #1"),
                           arm=("ldrb\tr1, [r4]", "strb\tr0, [r4]")))

    def test_a_write_after_the_edge_ends_the_constant(self):
        self.refused(shape(arm=("add\tr2, r2, #1", "sub\tr2, r2, #1", "ldrb\tr1, [r4]", "strb\tr2, [r4]")))
        # a volatile `sym.x = sym.x;` in the arm reloads the member: the reloaded register is no constant
        self.refused(shape(arm=("ldrb\tr1, [r4]", "strb\tr1, [r4]")))

    def test_flags_from_anything_but_cmp_with_an_immediate_do_not_narrow(self):
        for test in (("beq\t.L10",),                        # the copy's own flags: adds r2, r0, #0
                     ("sub\tr3, r2, #0", "beq\t.L10"),      # the flags of `cmp r2, #0` exactly
                     ("tst\tr2, r2", "beq\t.L10"),
                     ("mov\tr3, #0", "cmp\tr2, r3", "beq\t.L10")):
            with self.subTest(test=test):
                self.refused(shape(test=test))

    def test_the_branch_must_directly_follow_the_cmp(self):
        # `mov r3, r8` writes no flags and not r2, but sits between them
        self.refused(shape(test=("cmp\tr2, #0", "mov\tr3, r8", "beq\t.L10")))

    def test_the_constant_is_a_fact_of_one_path(self):
        # the store after the join is exempt on the equality path only; the other path refuses
        real = fixtures.assembly("ldr\tr4, .L3", "add\tr4, r4, #61", "ldrb\tr0, [r4]", "add\tr2, r0, #0",
                                 "cmp\tr2, #0", "beq\t.L10", "mov\tr3, r8", ".L10:", "ldrb\tr1, [r4]",
                                 "strb\tr2, [r4]", "bx\tlr")
        self.refused(real)

    def test_a_fact_is_held_only_while_its_register_keeps_the_value(self):
        # every write inside an instruction ends a fact (track_copies); a register replaced outside one, as a
        # cut or join of a subclass would, ends it too, because each fact is checked against its value
        executor = semantics.Executor("func_08028C34", ([], {}, {}), {}, "real", (SYMBOL, 0x3E, {}))
        executor.regs = {"r2": ("load", 1, ("sym", SYMBOL))}
        executor.proven = {"r2": ("fact", executor.regs["r2"])}
        self.assertEqual(executor.holding(executor.proven, "r2"), "fact")
        executor.regs["r2"] = ("load", 1, ("sym", SYMBOL))
        self.assertIsNone(executor.holding(executor.proven, "r2"))
        self.assertIsNone(executor.holding(executor.proven, "r3"))

    def test_the_values_stay_symbolic(self):
        # the stripped compile storing the literal 0 does not pair with the real store of r2: the rule
        # lifts only the self-assignment refusal (a false refusal, kept on purpose)
        self.refused(shape(), "differ in observable behaviour",
                     stripped=shape(arm=("mov\tr1, #0", "strb\tr1, [r4]"), stripped=True))


SOURCE = (f"if ({SYMBOL}.bldalpha_hi != 0) {{\n        {SYMBOL}.bldalpha_hi--;\n    }} else {{\n"
          f"        {SYMBOL}.bldcnt_lo = 0;\n        {SYMBOL}.bldcnt_hi = 0;\n"
          f"        {SYMBOL}.bldalpha_lo = 0x10;\n        {SYMBOL}.bldalpha_hi = 0;\n    }}")


@unittest.skipUnless(Path(os.path.expandvars(match.DEFAULT_CC)).is_file() and
                     shutil.which("cpp") and shutil.which("arm-none-eabi-as") and
                     shutil.which("arm-none-eabi-objcopy"), "fixed compiler required")
class CompiledBranchConstantTests(unittest.TestCase):
    """through agbcc: 0809E8F8's case 4 passes; a reloading self-assignment in either arm does not"""

    @classmethod
    def setUpClass(cls):
        cls.directory = tempfile.TemporaryDirectory()
        cls.root = Path(cls.directory.name)
        entry = plausible.volatile_allow_entries()[0]
        for name in ("config", "src", "include"):
            (cls.root / name).mkdir()
        (cls.root / "config" / "data_symbols.json").write_text(json.dumps({entry["symbol"]: entry["address"]}))
        declaration = entry["declaration"].replace("; ", ";\n    ")
        (cls.root / entry["header"]).write_text(fixtures.HEADER.format(declaration=declaration))

    @classmethod
    def tearDownClass(cls):
        cls.directory.cleanup()

    def check(self, body):
        (self.root / "src" / "08028C34.c").write_text(
            '#include "control_flags.h"\nvoid func_08028C34(void)\n{\n    ' + body + "\n}\n")
        with mock.patch.dict(os.environ, FFTA_ROM=str(self.root / "baserom.bin")):
            return match.allowlisted_volatile_semantics(self.root, 0x08028C34)

    def test_the_zero_stored_from_the_tested_register_passes(self):
        (record,) = self.check(SOURCE)
        self.assertRegex(record, r"branch-proven constant stores: `strb r\d, \[r\d\]` \(instruction \d+\) "
                                 rf"stores r\d = 0x0 to {SYMBOL}\+0x4d, proved by `cmp r\d, #0` \(instruction "
                                 r"\d+\) and the (taken `beq|untaken `bne)")
        with mock.patch.object(semantics.Executor, "BRANCH_CONSTANTS", False), \
                self.assertRaises(semantics.SemanticError) as caught:
            self.check(SOURCE)
        self.assertIn(SELF, str(caught.exception))

    def test_a_self_assignment_in_either_arm_still_refuses(self):
        # volatile reloads the member for its own right-hand side, and the reloaded register holds no constant
        for body, reason in (
                (f"if ({SYMBOL}.bldalpha_hi == 0) {SYMBOL}.bldalpha_hi = {SYMBOL}.bldalpha_hi;", SELF),
                (f"if ({SYMBOL}.bldalpha_hi == 0) {SYMBOL}.bldalpha_hi |= 0;", SELF),
                (f"if ({SYMBOL}.bldalpha_hi != 0) {SYMBOL}.bldalpha_hi--; "
                 f"else {SYMBOL}.bldalpha_hi = {SYMBOL}.bldalpha_hi;", SELF),
                # the stripped compile drops the whole statement, and its branch with it
                (f"if ({SYMBOL}.bldalpha_hi != 0) {SYMBOL}.bldalpha_hi = {SYMBOL}.bldalpha_hi;",
                 "branch on different conditions")):
            with self.subTest(body=body), self.assertRaises(semantics.SemanticError) as caught:
                self.check(body)
            self.assertIn(reason, str(caught.exception))

    def test_a_local_holding_the_tested_value_stores_the_constant(self):
        # `t = sym.x; if (t == 0) sym.x = t;` stores t, which is 0 on that path: the same code as
        # `sym.x = 0;`, and admitted for the same reason
        (record,) = self.check(f"unsigned char t = {SYMBOL}.bldalpha_hi;\n    if (t == 0) {SYMBOL}.bldalpha_hi = t;")
        self.assertIn("and the untaken `bne ", record)

if __name__ == "__main__":
    unittest.main()
