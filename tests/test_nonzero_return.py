"""A divisor returned by a callee whose own code never returns 0 (nonzero_return_profile)."""
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

import test_data_buffer_calls as data_calls
import test_division_callee_sites as callee_sites
import test_division_leaf_summary as division
import test_signed_remainder_leaf as base

match, evidence, leaf = base.match, base.evidence, base.leaf
premise, nonzero = leaf.premise, leaf.nonzero_return
A, CALLEES, STORES, BASE = base.A, base.CALLEES, base.STORES, base.BASE
F, OTHER = CALLEES + 0x100, CALLEES + 0x200
OUT = "pop {r4}\npop {r1}\nbx r1"
FRAME = "push {r4, lr}\n%s\n" + OUT
TEST = "cmp r0, #0\nbne 1f\nmovs r0, #1\n1:"
WORD = "ldr r0, =0x02000000\nldrh r0, [r0]\n"
# (name, the function's body, whether its own code never returns 0)
FUNCTIONS = (
    ("turns 0 into 1", FRAME % (WORD + TEST) + "\n.ltorg", True),
    ("leaf", TEST + "\nbx lr", True),
    ("beq", FRAME % "cmp r0, #0\nbeq 1f\nb 2f\n1:\nmovs r0, #9\n2:", True),
    ("two returns", "push {lr}\ncmp r0, #0\nbeq 1f\npop {r1}\nbx r1\n1:\nmovs r0, #3\npop {r1}\nbx r1", True),
    ("constants", "push {lr}\ncmp r0, #0\nbeq 1f\nmovs r0, #5\npop {r1}\nbx r1\n1:\nmovs r0, #3\npop {r1}\nbx r1", True),
    ("greater than 0", FRAME % "cmp r0, #0\nbgt 1f\nmovs r0, #1\n1:", True),
    ("kept across a call", FRAME % "adds r4, r0, #0\ncmp r4, #0\nbne 1f\nmovs r4, #1\n1:\nbl other\nadds r0, r4, #0", False),
    ("tested after a call", FRAME % "adds r4, r0, #0\nbl other\nadds r0, r4, #0\ncmp r0, #0\nbne 1f\nmovs r0, #1\n1:", True),
    ("a store over the saved lr", "push {r4, lr}\n" + TEST + "\nstr r0, [sp, #4]\n" + OUT, False),
    ("a store beside the saved lr", "push {r4, lr}\nsub sp, #4\n" + TEST + "\nstr r0, [sp]\nadd sp, #4\n" + OUT, True),
    ("a far jump", "push {lr}\n" + TEST + "\nbl 2f\n2:\npop {r1}\nbx r1", False),
    ("a far jump in a leaf", TEST + "\nbl 2f\n2:\nbx lr", False),
    ("loaded by the return", "push {r0, lr}\n" + TEST + "\npop {r0, pc}", False),
    ("loaded by the return with others", "push {r4, lr}\nsub sp, #4\nstr r1, [sp]\n" + TEST + "\npop {r0, r4, pc}", False),
    ("returned by a pop of others", "push {r4, lr}\n" + TEST + "\npop {r4, pc}", True),
    ("the test on a copy, r0 loaded since", "adds r1, r0, #0\nldrh r0, [r2]\ncmp r1, #0\nbne 1f\nmovs r0, #1\n1:\nbx lr", False),
    ("a product", TEST + "\nmuls r0, r0\nbx lr", False),
    ("the return address in r0", "push {lr}\n" + TEST + "\npop {r0}\nbx r0", False),
    ("after a division", FRAME % ("movs r1, #100\nbl rt_divsi3\n" + TEST), True),
    ("after a loop", FRAME % ("movs r4, #3\n3:\nsubs r4, #1\nbne 3b\n" + TEST), True),
    ("a value in the frame", "push {r4, lr}\nsub sp, #4\nstr r0, [sp]\nldr r0, [sp]\n" + TEST + "\nadd sp, #4\n" + OUT, True),
    ("no test", FRAME % WORD + "\n.ltorg", False),
    ("one return skips the test", "push {lr}\ncmp r1, #0\nbeq 9f\n" + TEST + "\npop {r1}\nbx r1\n9:\npop {r1}\nbx r1", False),
    ("a path joins behind the test", FRAME % "cmp r1, #0\nbeq 2f\ncmp r0, #0\nbne 2f\nmovs r0, #1\n2:", False),
    ("another number", FRAME % "cmp r0, #1\nbne 1f\nmovs r0, #1\n1:", False),
    ("another register", FRAME % "cmp r1, #0\nbne 1f\nmovs r0, #1\n1:", False),
    ("sets 0", FRAME % "cmp r0, #0\nbne 1f\nmovs r0, #0\n1:", False),
    ("the wrong way round", FRAME % "cmp r0, #0\nbeq 1f\nmovs r0, #1\n1:", False),
    ("not less than 0", FRAME % "cmp r0, #0\nbge 1f\nmovs r0, #1\n1:", False),
    ("a constant 0", "push {lr}\ncmp r0, #0\nbeq 1f\nmovs r0, #5\npop {r1}\nbx r1\n1:\nmovs r0, #0\npop {r1}\nbx r1", False),
    ("cut to a byte", FRAME % (TEST + "\nlsls r0, r0, #24\nlsrs r0, r0, #24"), False),
    ("shifted", FRAME % (TEST + "\nlsrs r0, r0, #1"), False),
    ("less one", FRAME % (TEST + "\nsubs r0, #1"), False),
    ("loaded again", FRAME % (TEST + "\n" + WORD) + "\n.ltorg", False),
    ("popped", "push {r3, lr}\n" + TEST + "\npop {r0}\npop {r1}\nbx r1", False),
    ("a call behind the test", FRAME % (TEST + "\nbl other"), False),
    ("only its callee tests", FRAME % "bl other", False),
    ("a swi behind the test", FRAME % (TEST + "\nswi #6"), False),
    ("a swi before the test", FRAME % ("swi #6\n" + TEST), False),
    ("the compare is not next to the branch", FRAME % "cmp r0, #0\nmovs r2, #1\nbne 1f\nmovs r0, #1\n1:", False),
    ("a jump between compare and branch", FRAME % "cmp r1, #0\nbeq 3f\ncmp r0, #0\n3:\nbne 1f\nmovs r0, #1\n1:", False),
    ("a tail call", "push {lr}\n" + TEST + "\npop {r1}\nmov lr, r1\nb other", False),
    ("returns somewhere else", "push {r4, lr}\n" + TEST + "\nldr r1, =0x08000601\npop {r4}\nadd sp, #4\nbx r1\n.ltorg", False),
    ("an unbalanced frame", "push {r4, lr}\n" + TEST + "\npop {r1}\nbx r1", False),
    ("a jump table", "push {lr}\ncmp r0, #1\nbhi 9f\nlsls r0, r0, #2\nldr r1, 8f\nadds r0, r0, r1\nldr r0, [r0]\nmov pc, r0\n"
                     ".balign 4, 0\n8: .word 7f\n7: .word 5f, 6f\n5: movs r0, #1\nb 9f\n6: movs r0, #2\n9:\n" + TEST +
                     "\npop {r1}\nbx r1", False),
)
# (name, the owner's divisor, whether the callee's result reaches it unchanged); u32 value, phase.
OWNERS = (
    ("direct", "value / func_08000500(value)", True),
    ("remainder", "value % func_08000500(value)", True),
    ("two of them", "value / func_08000500(value) + phase % func_08000500(phase)", True),
    ("a byte", "value / (unsigned char)func_08000500(value)", False),
    ("a halfword", "value / (u16)func_08000500(value)", False),
    ("less one", "value / (func_08000500(value) - 1)", False),
    ("shifted", "value / (func_08000500(value) >> 1)", False),
    ("the dividend", "func_08000500(value) / phase", False),
    ("the other function", "value / (func_08000500(value), func_08000600(value))", False),
)


# The divisor is a local that two paths set; agbcc gives `a ? b : c` in the operand one division per arm.
JOINS = (("either way", "5", "func_08000500(value)", True), ("both ways", "func_08000500(phase)", "func_08000500(value)", True),
         ("one path", "phase", "func_08000500(value)", False), ("the other path", "func_08000500(value)", "phase", False),
         ("0 on one path", "0", "func_08000500(value)", False),
         # The third function returns 0: the first of two callees must not answer for the second.
         ("a second function that returns 0", "func_08000500(phase)", "func_08000600(value)", False),
         ("a first function that returns 0", "func_08000600(phase)", "func_08000500(value)", False))


def owner(operation, setup=""):
    text = (division.UNSIGNED % dict(division=operation)).replace(
        "extern void", "extern u32 func_08000500(u32 value);\nextern u32 func_08000600(u32 value);\nextern void", 1)
    return text.replace("    u16 buffer[4];", "    u16 buffer[4];\n    u32 limit;\n" + setup) if setup else text


@unittest.skipUnless(data_calls.tools_present(), "fixed compiler and ARM tools required")
class NonzeroReturnTests(unittest.TestCase):
    setUpClass = classmethod(callee_sites.CalleeDivisionTests.setUpClass.__func__)
    tearDownClass = classmethod(callee_sites.CalleeDivisionTests.tearDownClass.__func__)
    replays = callee_sites.CalleeDivisionTests.replays

    @classmethod
    def fixture(cls, name, function, operation="value / func_08000500(value)", setup=""):
        return base.build(cls.base / re.sub(r"\W", "_", name), owner(operation, setup), [
            ("func_08000400", STORES), ("func_08000500", function), ("func_08000600", "movs r0, #0\nbx lr")],
            runtime=cls.runtime)

    @staticmethod
    def assembled(body):
        """The fixture's name for its third function."""
        return body.replace("bl other", "bl func_08000600").replace("b other", "b func_08000600")

    @staticmethod
    def proof(root, target=F):
        return nonzero.proved((root / "baserom.bin").read_bytes(), (root / "config/functions.json").read_bytes(), target)

    def refused(self, root, *, policy=True):
        with patch.object(nonzero.POLICY, "enabled", policy):
            status, output = base.cli(root)
        self.assertIsInstance(status, str, output)
        return status

    def test_which_functions_never_return_0(self):
        for name, body, never in FUNCTIONS:
            with self.subTest(name):
                root = self.fixture(f"f_{name}", self.assembled(body))
                rom, rows = (root / "baserom.bin").read_bytes(), json.loads((root / "config/functions.json").read_text())
                end = next(int(row["end"], 16) for row in rows if int(row["rom"], 16) == F)
                self.assertEqual(self.proof(root), hashlib.sha256(rom[F - BASE:end - BASE]).hexdigest() if never else None)
                if never:
                    self.assertFalse(base.cli(root)[0])
                else:
                    self.assertEqual(self.refused(root), self.refused(root, policy=False))

    def test_what_the_owner_does_with_the_result(self):
        for name, operation, admitted in OWNERS:
            with self.subTest(name):
                root = self.fixture(f"o_{name}", TEST + "\nbx lr", operation)
                before = self.refused(root, policy=False)
                self.assertIn("unsigned division leaf requires a CFG-proven nonzero constant in r1", before)
                if admitted:
                    self.assertFalse(base.cli(root)[0])
                else:
                    self.assertEqual(self.refused(root), before)

    def test_a_divisor_that_two_paths_set(self):
        for name, first, second, admitted in JOINS:
            with self.subTest(name):
                root = self.fixture(f"j_{name}", TEST + "\nbx lr", "value / limit",
                                    f"\n    limit = {first};\n    if (data_02000000[3])\n        limit = {second};\n")
                before = self.refused(root, policy=False)
                if admitted:
                    self.assertFalse(base.cli(root)[0])
                else:
                    self.assertEqual(self.refused(root), before)

    def test_the_result_survives_another_call_in_a_saved_register(self):
        root = self.fixture("saved", TEST + "\nbx lr", "value / limit", "\n    limit = func_08000500(value);\n")
        self.assertFalse(base.cli(root)[0])
        rom = (root / "baserom.bin").read_bytes()
        calls = [at for at in range(A, CALLEES, 2) if leaf.direct_call(rom, at, F)]
        self.assertEqual(len(calls), 1)
        self.assertTrue(all(at > calls[0] for at in range(A, CALLEES, 2) if leaf.direct_call(rom, at, CALLEES)))

    def test_a_signed_division_keeps_its_other_claim(self):
        text = (division.SIGNED % dict(division="value / func_08000500(value)")).replace(
            "extern void", "extern int func_08000500(int value);\nextern void", 1)
        root = base.build(self.base / "signed", text, [("func_08000400", STORES), ("func_08000500", TEST + "\nbx lr")],
                          runtime=self.runtime)
        status = self.refused(root)
        self.assertEqual(status, self.refused(root, policy=False))
        self.assertIn(premise.NOT_OVERFLOW, status)

    def test_the_report_names_the_function_and_replays(self):
        body = TEST + "\nbx lr"
        root = self.fixture("report", body)
        code, output, report = base.run(root)
        self.assertEqual(code, 0, output)
        self.assertNotIn(premise.FIELD, report)
        digest = self.proof(root)
        line, = [line for line in callee_sites.lines(report) if "func_08000500" in line]
        self.assertIn(f"__udivsi3: divisor not 0 on every path ({premise.PROVED_DIVISOR}); func_08000500 (SHA-256 `{digest}`) "
                      "never returns 0, by its own code; dead scratch discarded", line)
        self.assertIn(f"`{premise.SCHEMA}`", callee_sites.lines(report)[0])
        self.assertEqual(base.run(root, "--check-report")[0], 0)
        self.assertTrue(self.replays(report, root))
        for name, forged in (("another function", report.replace("func_08000500 (SHA", "func_08000600 (SHA")),
                             ("another digest", report.replace(digest, "0" * 64)),
                             ("no function", re.sub(r"; func_08000500 \(SHA-256 `\w+`\) never returns 0, by its own code", "",
                                                    report))):
            with self.subTest(name):
                self.assertNotEqual(forged, report)
                self.assertFalse(self.replays(forged, root))
        with patch.object(nonzero.POLICY, "enabled", False):
            self.assertFalse(self.replays(report, root))
        with patch.object(nonzero, "CONTRACT", "; another contract"):       # the fingerprint binds it
            self.assertFalse(self.replays(report, root))
        rom = (root / "baserom.bin").read_bytes()
        at = F - BASE
        self.assertEqual(rom[at + 4], 1)                          # movs r0, #1
        for name, value, held in (("returns 0", 0, False), ("returns 2", 2, False)):
            with self.subTest(name):
                changed = bytearray(rom)
                changed[at + 4] = value
                (root / "baserom.bin").write_bytes(changed)
                self.assertEqual(self.replays(report, root), held)
                self.assertEqual(self.proof(root) is None, value == 0)

    def test_only_whole_functions_of_the_index(self):
        root = self.fixture("index", "push {r4, lr}\n" + TEST + "\n" + OUT)
        place = root / "config/functions.json"
        rows = json.loads(place.read_text())
        row = next(row for row in rows if int(row["rom"], 16) == F)
        self.assertIsNotNone(self.proof(root))
        for name, change in (("too short", dict(end=f"0x{F + 4:08X}")), ("no row", None), ("arm code", dict(mode="arm")),
                             ("empty", dict(end=f"0x{F:08X}")), ("past the ROM", dict(end="0x09000000"))):
            with self.subTest(name):
                place.write_text(json.dumps([dict(entry, **(change or {})) if entry is row else entry for entry in rows
                                             if change is not None or entry is not row]))
                self.assertIsNone(self.proof(root))
        place.write_text(json.dumps(rows + [row]))
        self.assertIsNone(self.proof(root))
        place.write_text(json.dumps(rows))
        self.assertIsNone(self.proof(root, F + 2))

    def test_a_bl_into_the_matched_function_gives_nothing(self):
        # Its own far jumps and a call of its own entry, asked directly: r1 is r0 after the BL.
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        root = self.fixture("own", TEST + "\nbx lr")
        mapping = (root / "config/functions.json").read_bytes()
        kept = (root / "baserom.bin").read_bytes()

        def asked(target, branches, bound=None):
            """The answer for `bl target; adds r1, r0, #0; bl __udivsi3` written over the owner's first bytes; the
            link says that the BL calls ``bound``."""
            rom, offset = bytearray(kept), target - (A + 4)
            code = (0xF000 | offset >> 12 & 0x7FF, 0xF800 | offset >> 1 & 0x7FF, 0x1C01, 0x4770)
            rom[A - BASE:A - BASE + 8] = b"".join(value.to_bytes(2, "little") for value in code)
            instructions = {item.address: item for item in decoder.disasm(bytes(rom[A - BASE:A - BASE + 8]), A)}
            edges = {A: (A + 4,), A + 4: (A + 6,), A + 6: ()}
            return nonzero.divisor(bytes(rom), mapping, instructions, edges, A, branches, {A: bound or target}, A + 6)
        self.assertEqual(asked(F, {}), [[F, self.proof(root)]])
        self.assertIsNone(asked(F, {A: F}))
        self.assertIsNone(asked(OTHER, {}, F))          # a call the link resolved through a thunk: no direct BL
        with patch.object(nonzero, "proved", return_value="a digest"):
            self.assertEqual(asked(F, {}), [[F, "a digest"]])
            for name, target in (("its entry", A), ("its inside", A + 4)):
                with self.subTest(name):
                    self.assertIsNone(asked(target, {}))

    def test_a_c_function_with_a_narrow_result(self):
        # agbcc widens such a result after the call, `lsls r1, #16; lsrs r1, #16` and the like, and the shifts end
        # the fact: 0x10000 would become 0.
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        for kind, shifts in (("u16", ("lsls", "lsrs")), ("unsigned char", ("lsls", "lsrs")), ("short", ("lsls", "asrs")),
                             ("signed char", ("lsls", "asrs")), ("u32", None)):
            with self.subTest(kind):
                text = owner("value / func_08000500(value)").replace("extern u32 func_08000500", f"extern {kind} func_08000500")
                root = base.build(self.base / f"kind_{kind.replace(' ', '')}", text, [("func_08000400", STORES), (
                    "func_08000500", TEST + "\nbx lr")], runtime=self.runtime)
                rom = (root / "baserom.bin").read_bytes()
                call = next(at for at in range(A, CALLEES, 2) if leaf.direct_call(rom, at, F))
                after = [item.mnemonic for item in decoder.disasm(rom[call + 4 - BASE:call + 10 - BASE], call + 4)]
                self.assertEqual(tuple(after[1:3]) == shifts if shifts else "lsls" not in after, True, after)
                if shifts is None:
                    self.assertFalse(base.cli(root)[0])
                else:
                    self.assertEqual(self.refused(root), self.refused(root, policy=False))

    def test_a_result_through_a_pointer_gives_nothing(self):
        text = owner("value / hook(value)").replace("u32 func_08000200(u32 phase, u32 value)\n{", "u32 func_08000200(u32 phase, u32 value)\n{\n"
                                                    "    u32 (*hook)(u32) = (u32 (*)(u32))data_02000000[1];")
        root = base.build(self.base / "pointer", text, [("func_08000400", STORES), ("func_08000500", TEST + "\nbx lr")],
                          runtime=self.runtime)
        self.assertEqual(self.refused(root), self.refused(root, policy=False))

    def test_a_divisor_that_the_owner_proves_itself_names_no_function(self):
        # Beside a call that could answer too: the record is the one the owner's code gives, word for word.
        root = self.fixture("itself", TEST + "\nbx lr", "(phase != 0 ? value % phase : func_08000500(value))")
        with patch.object(nonzero, "divisor", side_effect=AssertionError("asked")):
            self.assertFalse(base.cli(root)[0])
        code, output, report = base.run(root)
        self.assertEqual(code, 0, output)
        line, = [line for line in callee_sites.lines(report) if premise.PROVED_DIVISOR in line]
        self.assertIn(f"divisor not 0 on every path ({premise.PROVED_DIVISOR}); dead scratch discarded", line)
        self.assertNotIn("never returns 0", report)
        self.assertTrue(self.replays(report, root))
        with patch.object(nonzero, "CONTRACT", "; another contract"):       # not a part of this report
            self.assertTrue(self.replays(report, root))

    def test_records_of_today_never_ask(self):
        root = self.fixture("constant", TEST + "\nbx lr", "func_08000500(value) / 7")
        with patch.object(nonzero, "divisor", side_effect=AssertionError("asked")):
            self.assertFalse(base.cli(root)[0])

    def test_two_functions_are_both_proved_and_named(self):
        text = owner("value / limit", "\n    limit = func_08000500(phase);\n    if (data_02000000[3])\n"
                                      "        limit = func_08000600(value);\n")
        body = TEST + "\nbx lr"
        root = base.build(self.base / "both", text, [("func_08000400", STORES), ("func_08000500", body), (
            "func_08000600", body.replace("#1", "#2"))], runtime=self.runtime)
        code, output, report = base.run(root)
        self.assertEqual(code, 0, output)
        line, = [line for line in callee_sites.lines(report) if "func_08000500" in line]
        for target in (F, OTHER):
            self.assertIn(f"func_{target:08X} (SHA-256 `{self.proof(root, target)}`) never returns 0", line)
        self.assertNotEqual(self.proof(root, F), self.proof(root, OTHER))

    def test_every_condition_stands_by_itself(self):
        # The graph and the frame proof refuse most of these before the module's own conditions see them.  Here
        # both accept everything, and only the condition itself can refuse.
        import local_long_branch_profile as frame
        import owner_admission_profile as admission
        import owner_graph_profile as graph
        root = self.fixture("alone", "movs r0, #1\nbx lr")
        rom, rows = (root / "baserom.bin").read_bytes(), json.loads((root / "config/functions.json").read_text())
        row = next(row for row in rows if int(row["rom"], 16) == F)
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True

        def asked(raw=(0x2001, 0x4770), edges=None, branches={}, words={}, mapping=rows):
            code = b"".join(value.to_bytes(2, "little") for value in raw)
            instructions = {item.address: item for item in decoder.disasm(code, F)}
            last = max(instructions)
            edges = {at: () if at == last else (at + 2,) for at in instructions} if edges is None else edges
            with patch.object(admission, "refine", return_value={}), patch.object(frame, "prove_frame"), \
                    patch.object(graph, "graph", return_value=(instructions, edges, branches, {}, words)):
                return nonzero.proved(rom, json.dumps(mapping).encode(), F)
        self.assertIsNotNone(asked())
        for name, change in (
                ("a far jump", dict(branches={F: F + 2})), ("a table", dict(words={0: 0})),
                ("no return", dict(edges={F: (F + 2,), F + 2: (F,)})),
                ("a swi", dict(raw=(0xDF06, 0x2001, 0x4770))), ("r0 loaded by the return", dict(raw=(0x2001, 0xBD01))),
                ("two rows", dict(mapping=rows + [row])), ("no row", dict(mapping=[])),
                ("arm code", dict(mapping=[dict(row, mode="arm")]))):
            with self.subTest(name):
                self.assertIsNone(asked(**change))

    def test_a_call_gives_not_0_and_nothing_else(self):
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        instructions = {item.address: item for item in decoder.disasm(bytes.fromhex("00f000f87047"), F)}
        edges = {F: (F + 4,), F + 4: ()}
        for sites, facts in ((frozenset({F}), {"nz"}), (frozenset(), set())):
            self.assertEqual(leaf.divisor_facts(instructions, edges, F, {F + 4}, register=match.ARM_REG_R0,
                                                nonzero=sites)[F + 4], facts)

    def test_a_software_interrupt_ends_every_scratch_fact(self):
        # A BIOS routine returns in r0 to r3, so no fact may cross it.  No function with a SWI gets as far as the facts
        # today (its graph is not closed), so they are asked directly.
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        for name, raw, kept in (("swi #6", 0xDF06, False), ("adds r2, r2, #0", 0x1C12, True)):
            code = b"".join(value.to_bytes(2, "little") for value in (0x2001, 0x2101, 0x2401, raw, 0x4770))
            instructions = {item.address: item for item in decoder.disasm(code, F)}
            edges = {at: (at + 2,) if at != F + 8 else () for at in instructions}
            for number, survives in ((0, kept), (1, kept), (4, True)):
                with self.subTest(name, register=number):
                    facts = leaf.divisor_facts(instructions, edges, F, {F + 6, F + 8}, register=match.ARM_REG_R0 + number)
                    self.assertIn("nz", facts[F + 6])
                    self.assertEqual("nz" in facts[F + 8], survives)
        root = self.fixture("swi", FRAME % ("swi #6\n" + TEST))
        self.assertIsNone(self.proof(root))


if __name__ == "__main__":
    unittest.main()
