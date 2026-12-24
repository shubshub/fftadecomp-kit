"""Compiler __divsi3 beside the owner's own jump table, refused in main's signed-quotient branch, retried by
the division leaf retry (signed_remainder_leaf_profile.QUOTIENT_SWITCH_EXCLUSION).

kit #383 admits __divsi3 beside one guarded table at link time, so a framed owner takes the signed-quotient
branch, which proves only a frameless caller and the fixed table layout. Its walk refusal used to stop the
owner: it is not one of the link exclusions the retry starts from. On a plain run the branch now re-raises
it under a fixed prefix, and only that text starts the retry from there. Natural C callers are compiled with
the fixed agbcc, as in test_division_leaf_summary.
"""
import os
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "tests"))
import match
import match_evidence as evidence
import data_buffer_profile as data_buffer
import divsi3_profile as divsi3
import owner_switch_buffer_profile as owner_switch_buffer
import signed_remainder_leaf_profile as leaf
# Modules, not their classes: importing a TestCase class would make it run here again.
import test_signed_remainder_leaf as base

HEADER = base.HEADER
# The refusal text the signed-quotient branch gives a table owner it does not prove, and the plain
# walk refusal under it for a framed owner.
PREFIX = "signed quotient beside a jump table requires a frameless caller and its fixed table layout: "
FRAME = "switch evidence excludes fixed frames and runtime call thunks"
# The branch walk's own refusal of FRAMED and NO_TABLE (kit main 8b757471e gives exactly this text for both, and
# for FRAMED under the framed selector): the local handed to the callee crosses its call.
BRANCH = "stack aliases cannot cross calls in caller-clobbered registers"
# Where the retry's default switch walk refuses FRAMED: it binds each summarised __divsi3 site to the pinned entry,
# which function-address evidence refuses. The owner switch then takes FRAMED without typed objects
# (owner_switch_buffer_profile.OWNER_SWITCH_UNTYPED); with that off, the retry stops here.
RETRY_REASON = "division runtime requires its canonical versioned proof"
# The lines that admit FRAMED: the data-buffer proof over its fixed frame and the buffer handed to the callee, its
# one guarded table, the three quotients as summarised __divsi3 leaves, and a manifest with no typed data.
ADMITTED = (
    f"* verification: `{data_buffer.SCHEMA}`",
    "* frame premise: `untracked-pointer-frame-v1`; unproved premise: ",
    "* stack frame: fixed Thumb frames and bounded stack aliases with return provenance\n",
    "* buffer calls: ROM-checked bounded register and stack buffer arguments with returned alias provenance\n",
    f"{leaf.DIVISION_LINE}`{leaf.DIVISION_SUMMARY_SCHEMA}` __divsi3 0x081426B8 (72 instructions, ",
    f"{leaf.DIVISION_LINE}call 0x0800023C (0x08000200+0x3C) __divsi3: divisor 10 (positive-signed32-constant-divisor); "
    "dead scratch discarded: none\n",
    f"{leaf.DIVISION_LINE}call 0x0800024A (0x08000200+0x4A) __divsi3: divisor 3 (positive-signed32-constant-divisor); "
    "dead scratch discarded: none\n",
    f"{leaf.DIVISION_LINE}call 0x08000266 (0x08000200+0x66) __divsi3: divisor 9 (positive-signed32-constant-divisor); "
    "dead scratch discarded: none\n",
    "* data buffer calls: no object literals beside the ROM-checked version-2 buffer proof; every reached RAM/ROM "
    "address word is the owner switch's own table pointer or a bound read-only initialiser word, and every other "
    "reached word a number (numeric hardware words included)\n",
    '* data buffer manifest: `{"calls":[[48,"func_08000400"],[60,"__divsi3"],[74,"__divsi3"],[84,"func_08000400"],'
    '[102,"__divsi3"]],"data":[],"functions":[]}`\n',
    "**MATCH - byte identical** - 120/120 bytes\n",
)
# The owner switch line: its one table, with the table's own hash, and the dispatch as the table pointer's only load.
OWNER_SWITCH = re.compile(r"^\* buffer owner switch: `" + re.escape(owner_switch_buffer.POLICY) +
                          r"` 0x08000200: dispatch at 0x08000212, bound 4, 5 successors, table [0-9a-f]{16}; "
                          r"table pointer: only PC load is the dispatch, case uses of the table registers unchecked$",
                          re.MULTILINE)
# A framed table owner: a local handed to a callee, quotients by constants, no typed data, literal or thunk.
FRAMED = HEADER + """extern void func_08000400(u16 value, u16 *out);
u32 func_08000200(u32 phase, int value)
{
    u16 buffer[4];

    switch (phase) {
    case 0:
        func_08000400(1, buffer);
        return buffer[0] + value / 10;
    case 1:
        return value / 3;
    case 2:
        func_08000400(2, buffer);
        return buffer[3];
    case 3:
        return 7;
    case 4:
        return value / 9 + 2;
    }
    return 0;
}
"""
# The same framed owner without a table: the branch refuses it, and it is not the table owner the prefix names
# (the branch's marked refusal retries it: test_division_runtime_walk_retry).
NO_TABLE = HEADER + """extern void func_08000400(u16 value, u16 *out);
u32 func_08000200(u32 phase, int value)
{
    u16 buffer[4];

    if (phase == 0) {
        func_08000400(1, buffer);
        return buffer[0] + value / 10;
    }
    if (phase == 1)
        return value / 3;
    return value / 9 + 2;
}
"""
# The frameless table owner kit #383 admits: the branch proves it, and nothing retries it.
FRAMELESS = HEADER + """u32 func_08000200(u32 phase, int value)
{
    switch (phase) {
    case 0:
        return value / 10;
    case 1:
        return value / 3 + 1;
    case 2:
        return 4;
    case 3:
        return 7;
    case 4:
        return value / 9 + 2;
    }
    return 0;
}
"""


class QuotientSwitchRetryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.runtime = base.approved_rom()
        if cls.runtime is None:
            raise unittest.SkipTest("FFTA_ROM must reference the approved ROM")
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="quotient_switch_retry_", dir=scratch)
        cls.base = Path(cls.temporary.name)
        cls.framed = base.build(cls.base / "framed", FRAMED, [("func_08000400", base.STORES)], runtime=cls.runtime)
        cls.frameless = base.build(cls.base / "frameless", FRAMELESS, [("func_08000400", base.STORES)],
                                   runtime=cls.runtime)
        cls.no_table = base.build(cls.base / "no_table", NO_TABLE, [("func_08000400", base.STORES)],
                                  runtime=cls.runtime)

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def test_the_prefix_is_the_retry_trigger_text(self):
        self.assertEqual(leaf.QUOTIENT_SWITCH_EXCLUSION + ": ", PREFIX)

    def test_a_framed_table_owner_refused_by_the_branch_is_retried(self):
        # The branch's walk refuses the owner and the retry runs from that prefixed refusal. Its default switch
        # walk refuses the summarised __divsi3 call binding, and the owner switch without typed objects admits it.
        code, output, report = base.run(self.framed)
        self.assertEqual(code, 0, output)
        self.assertIn("verdict MATCH - byte identical", output)
        for line in ADMITTED:
            self.assertIn(line, report)
        self.assertEqual(len(OWNER_SWITCH.findall(report)), 1, report)
        code, output, _ = base.run(self.framed, "--check-report", "--no-write")
        self.assertEqual(code, 0, output)
        self.assertIn("identical to the saved docs/match/08000200.md", output)
        # The replay status.py's verify runs on the written report, and a forged divisor fails it.
        forged = report.replace("divisor 10 (positive-signed32-constant-divisor)",
                                "divisor 11 (positive-signed32-constant-divisor)")
        self.assertNotEqual(forged, report)
        with patch.dict(os.environ, FFTA_ROM=str(self.framed / "baserom.bin")):
            self.assertTrue(evidence.report_matches(report, str(self.framed), 0x08000200))
            self.assertFalse(evidence.report_matches(forged, str(self.framed), 0x08000200))
        # In process: one retry, started by the prefixed branch refusal.
        refusals = []
        retry = leaf.Policy.retry

        def counted(policy, main, refusal, *owner):
            refusals.append(refusal)
            return retry(policy, main, refusal, *owner)
        with patch.object(leaf.Policy, "retry", counted):
            code, output = base.cli(self.framed)
        self.assertEqual(code, 0, output)
        self.assertEqual(refusals, [f"compile failed:\n{PREFIX}{BRANCH}"])
        # Without the untyped owner switch, the retry stops at the call binding.
        with patch.object(owner_switch_buffer.OWNER_SWITCH_UNTYPED, "enabled", False):
            code, output = base.cli(self.framed)
        self.assertEqual(code, f"compile failed:\n{PREFIX}{BRANCH}{leaf.DIVISION_RETRY}{RETRY_REASON}")

    def test_the_branch_alone_keeps_its_plain_refusal_when_the_policies_are_off(self):
        for policy in (leaf.POLICY, leaf.DIVISION):
            with self.subTest(policy=type(policy).__name__), patch.object(policy, "enabled", False), \
                    patch.object(leaf.Policy, "retry", side_effect=AssertionError("retried")):
                code, output = base.cli(self.framed)
                self.assertEqual(code, f"compile failed:\n{BRANCH}")

    def test_a_selector_run_is_neither_prefixed_nor_retried(self):
        # Exactly kit main's refusal text for this run.
        with patch.object(leaf.Policy, "retry", side_effect=AssertionError("retried")):
            code, output = base.cli(self.framed, "--signed-quotient-profile", divsi3.FRAMED_SELECTOR)
        self.assertEqual(code, f"compile failed:\n{BRANCH}")

    def test_an_owner_without_a_table_is_not_prefixed(self):
        # The branch walk is reached and refuses with its own text, exactly kit main's: the retry starts from
        # that unprefixed, marked refusal (test_division_runtime_walk_retry), and without the mark nothing does.
        refusals = []
        retry = leaf.Policy.retry

        def counted(policy, main, refusal, *owner):
            refusals.append(refusal)
            return retry(policy, main, refusal, *owner)
        with patch.object(leaf.Policy, "retry", counted):
            base.cli(self.no_table)
        self.assertEqual(refusals, [f"compile failed:\n{BRANCH}"])
        with patch.object(leaf.RUNTIME_WALK, "enabled", False), \
                patch.object(leaf.Policy, "retry", side_effect=AssertionError("retried")):
            code, output = base.cli(self.no_table)
        self.assertEqual(code, f"compile failed:\n{BRANCH}")

    def test_an_addressed_spelling_is_not_retried(self):
        # The link refuses the addressed quotient before the branch (its own refusal, unchanged); the
        # prefixed branch refusal of an object naming it is never a trigger either (the unit test below).
        root = base.build(self.base / "addressed", FRAMED.replace(
            "u32 func_08000200", "extern int func_081426B8(int, int);\nu32 func_08000200").replace(
            "value / 10", "func_081426B8(value, 10)").replace("value / 3", "func_081426B8(value, 3)").replace(
            "value / 9", "func_081426B8(value, 9)"), [("func_08000400", base.STORES)], runtime=self.runtime)
        with patch.object(leaf.Policy, "retry", side_effect=AssertionError("retried")):
            code, output = base.cli(root)
        self.assertEqual(code, "compile failed:\ndivision runtime requires its canonical compiler alias")

    def test_the_frameless_owner_is_still_the_branch_s_and_never_retried(self):
        with patch.object(leaf.Policy, "retry", side_effect=AssertionError("retried")):
            code, output = base.cli(self.frameless)
        self.assertEqual(code, 0, output)
        self.assertIn("verdict MATCH - byte identical", output)
        code, output, report = base.run(self.frameless)
        self.assertEqual(code, 0, output)
        self.assertIn(f"* verification: `{divsi3.SWITCH_SCHEMA}`", report)
        self.assertNotIn(leaf.DIVISION_LINE, report)

    def test_the_trigger_is_the_prefixed_branch_refusal_of_a_divsi3_object(self):
        args = match.argparse.Namespace(mode="thumb", control_flow_profile="ordinary", label="")
        divsi3_object = {"symbols": [{"name": "__divsi3", "section": 0}]}
        with patch("library_units._selectors", return_value=()):
            for text, expected in ((PREFIX + FRAME, True),
                                   (PREFIX + "switch requires one exact adjacent unsigned guard and five-op dispatch", True),
                                   (FRAME, False),
                                   (PREFIX.rstrip(": "), False),
                                   ("buffer callee 0x08000400: " + PREFIX + FRAME, False)):
                with self.subTest(text=text):
                    self.assertEqual(leaf.POLICY.applies(args, None, divsi3_object, ValueError(text)), expected)
            # Only an object that names compiler __divsi3, and no addressed spelling of any runtime.
            for symbols in (["__modsi3"], ["__udivsi3"], ["__divsi3", "func_081426B8"], ["__divsi3", "func_08142B28"]):
                with self.subTest(symbols=symbols):
                    original = {"symbols": [{"name": name, "section": 0} for name in symbols]}
                    self.assertFalse(leaf.POLICY.applies(args, None, original, ValueError(PREFIX + FRAME)))
            with patch.object(leaf.DIVISION, "enabled", False):
                self.assertFalse(leaf.POLICY.applies(args, None, divsi3_object, ValueError(PREFIX + FRAME)))
            with leaf.activated():
                self.assertFalse(leaf.POLICY.applies(args, None, divsi3_object, ValueError(PREFIX + FRAME)))


if __name__ == "__main__":
    unittest.main()
