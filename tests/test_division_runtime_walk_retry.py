"""A plain runtime branch's stack-alias refusal as the division leaf retry's trigger
(signed_remainder_leaf_profile.RuntimeWalkRefusal).

A compiler runtime that no link exclusion refuses takes one of main's four plain runtime branches, whose walks
have no buffer proof. A framed owner that holds a local's address across a call in a caller-clobbered register is
refused there with RUNTIME_WALK_TEXT. main marks that refusal, the text unchanged, and the division leaf retry
proves the owner with the buffer walk. Natural C callers are compiled with the fixed agbcc and linked beside
assembled callees, as in test_signed_remainder_leaf.
"""
import os
from pathlib import Path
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
import signed_remainder_leaf_profile as leaf
# Modules, not their classes: importing a TestCase class would make it run here again.
import test_data_buffer_calls as data_calls
import test_quotient_switch_retry as quotient_switch
import test_signed_remainder_leaf as base

HEADER = base.HEADER
TEXT = "stack aliases cannot cross calls in caller-clobbered registers"
PLAIN = f"compile failed:\n{TEXT}"
CALLEE = "extern void func_08000400(u16 value, u16 *out);\n"
UNSIGNED = HEADER + CALLEE + """u32 func_08000200(u32 value)
{
    u16 buffer[4];

    func_08000400(value, buffer);
    return buffer[0] + value %s;
}
"""
# One framed owner per branch: a local handed to a callee, then divisions by constants. The lines each admitted
# report carries for its sites (kit main refuses all four with TEXT, unmarked).
OWNERS = {
    "__modsi3": (base.FRAMED, leaf.LINE, leaf.SUMMARY_SCHEMA, (
        "call 0x08000216 (0x08000200+0x16): divisor 7 (positive-signed32-constant-divisor); "
        "dead scratch discarded: none",)),
    "__divsi3": (quotient_switch.NO_TABLE, leaf.DIVISION_LINE, leaf.DIVISION_SUMMARY_SCHEMA, (
        "call 0x0800021A (0x08000200+0x1A) __divsi3: divisor 10 (positive-signed32-constant-divisor); "
        "dead scratch discarded: none",
        "call 0x0800022C (0x08000200+0x2C) __divsi3: divisor 9 (positive-signed32-constant-divisor); "
        "dead scratch discarded: none",
        "call 0x08000238 (0x08000200+0x38) __divsi3: divisor 3 (positive-signed32-constant-divisor); "
        "dead scratch discarded: none")),
    "__udivsi3": (UNSIGNED % "/ 264", leaf.DIVISION_LINE, leaf.DIVISION_SUMMARY_SCHEMA, (
        "call 0x0800021A (0x08000200+0x1A) __udivsi3: divisor 264 (nonzero-u32-constant-divisor); "
        "dead scratch discarded: none",)),
    "__umodsi3": (UNSIGNED % "% 40", leaf.DIVISION_LINE, leaf.DIVISION_SUMMARY_SCHEMA, (
        "call 0x08000218 (0x08000200+0x18) __umodsi3: divisor 40 (nonzero-u32-constant-divisor); "
        "dead scratch discarded: none",)),
}
# No runtime: a self-recursive framed owner (0x0801F1A8's shape). Its self-call walk refuses with TEXT.
SELF = HEADER + CALLEE + """int func_08000200(u16 value)
{
    u16 buffer[4];

    if (value == 0)
        return 0;
    func_08000400(value, buffer);
    return buffer[0] + func_08000200(value - 1);
}
"""
# The remainder branch's other refusal: a variable divisor.
VARIABLE = HEADER + "int func_08000200(int value, int divisor)\n{\n    return value % divisor;\n}\n"


@unittest.skipUnless(data_calls.tools_present(), "fixed compiler and ARM tools required")
class RuntimeWalkRetryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.runtime = base.approved_rom()
        if cls.runtime is None:
            raise unittest.SkipTest("FFTA_ROM must reference the approved ROM")
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="division_runtime_walk_", dir=scratch)
        cls.base = Path(cls.temporary.name)
        cls.owners = {runtime: cls.fixture(runtime.strip("_"), source)
                      for runtime, (source, *_) in OWNERS.items()}

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    @classmethod
    def fixture(cls, name, source):
        return base.build(cls.base / name, source, [("func_08000400", base.STORES)], runtime=cls.runtime)

    def retried(self, root, *options):
        """match.main in this process with the retry counted: (exit status or message, refusals retried)."""
        refusals = []
        retry = leaf.Policy.retry

        def counted(policy, main, refusal, *owner):
            refusals.append(refusal)
            return retry(policy, main, refusal, *owner)
        with patch.object(leaf.Policy, "retry", counted):
            code, output = base.cli(root, *options)
        return code, refusals

    def assertPlain(self, root, text=PLAIN, *options):
        """The plain refusal exactly, and no retry."""
        with patch.object(leaf.Policy, "retry", side_effect=AssertionError("retried")):
            code, output = base.cli(root, *options)
        self.assertEqual(code, text)

    def test_each_branch_s_refusal_starts_the_retry_which_admits_the_owner(self):
        for runtime, (source, field, schema, sites) in OWNERS.items():
            root = self.owners[runtime]
            with self.subTest(runtime=runtime):
                code, refusals = self.retried(root)
                self.assertEqual(code, 0)
                # Started once, by the branch's refusal, whose text is the plain one.
                self.assertEqual(refusals, [PLAIN])
                code, output, report = base.run(root)
                self.assertEqual(code, 0, output)
                self.assertIn("verdict MATCH - byte identical", output)
                self.assertEqual(data_calls.verification(report), evidence.STACK_BUFFER_SCHEMA)
                lines = [line[len(field):] for line in report.splitlines() if line.startswith(field)]
                self.assertTrue(lines[0].startswith(f"`{schema}` {runtime} 0x{leaf.ENTRIES[runtime]:08X} "), lines)
                self.assertEqual(lines[1:], list(sites))
                code, output, _ = base.run(root, "--check-report", "--no-write")
                self.assertEqual(code, 0, output)
                self.assertIn("identical to the saved docs/match/08000200.md", output)
                # The replay binds the records: a forged divisor fails it.
                forged = report.replace(sites[0], sites[0].replace("divisor ", "divisor 1", 1))
                self.assertNotEqual(forged, report)
                with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
                    self.assertTrue(evidence.report_matches(report, str(root), base.A))
                    self.assertFalse(evidence.report_matches(forged, str(root), base.A))

    def test_the_disabled_trigger_keeps_the_plain_refusal(self):
        for runtime, root in self.owners.items():
            with self.subTest(runtime=runtime), patch.object(leaf.RUNTIME_WALK, "enabled", False):
                self.assertPlain(root)
            with self.subTest(runtime=runtime, policy="POLICY"), patch.object(leaf.POLICY, "enabled", False):
                self.assertPlain(root)

    def test_without_the_other_runtimes_only_the_remainder_branch_retries(self):
        with patch.object(leaf.DIVISION, "enabled", False):
            code, refusals = self.retried(self.owners["__modsi3"])
            self.assertEqual((code, refusals), (0, [PLAIN]))
            for runtime in ("__divsi3", "__udivsi3", "__umodsi3"):
                with self.subTest(runtime=runtime):
                    self.assertPlain(self.owners[runtime])

    def test_a_labelled_run_keeps_the_plain_refusal(self):
        self.assertPlain(self.owners["__udivsi3"], PLAIN, "--label", "probe")

    def test_the_same_text_outside_the_four_runtimes_is_not_retried(self):
        # No runtime: the self-call walk refuses with exactly the plain walk's text.
        root = self.fixture("self", SELF)
        self.assertPlain(root)

    def test_an_addressed_spelling_is_not_retried(self):
        # The remainder branch refuses the addressed __modsi3 with the same text; it is marked, but the
        # object spells the runtime by its address.
        root = self.fixture("addressed", base.FRAMED.replace(
            "int func_08000200", "extern int func_08142950(int, int);\nint func_08000200").replace(
            "(s16)buffer[0] % 7", "func_08142950((s16)buffer[0], 7)"))
        self.assertPlain(root)

    def test_another_refusal_of_a_branch_is_not_retried(self):
        root = self.fixture("variable", VARIABLE)
        self.assertPlain(root, "compile failed:\nsigned remainder requires proven signed16 r0 and nonzero r1")

    def test_only_the_exact_refusal_of_a_runtime_branch_is_marked(self):
        marked = leaf.runtime_walk(ValueError(TEXT), "__udivsi3")
        self.assertIs(type(marked), leaf.RuntimeWalkRefusal)
        self.assertEqual((str(marked), marked.runtime), (TEXT, "__udivsi3"))
        self.assertEqual(leaf.RUNTIME_WALK_TEXT, TEXT)
        for error, runtime in ((ValueError(TEXT + "."), "__modsi3"),
                               (ValueError("buffer callee 0x08000400: " + TEXT), "__modsi3"),
                               (ValueError("signed remainder requires proven signed16 r0 and nonzero r1"), "__modsi3"),
                               (TypeError(TEXT), "__modsi3"),
                               (match.Refusal(TEXT), "__modsi3"),
                               (ValueError(TEXT), "__ashldi3"),
                               (ValueError(TEXT), "func_08142950")):
            with self.subTest(error=repr(error), runtime=runtime):
                self.assertIs(leaf.runtime_walk(error, runtime), error)
        with patch.object(leaf.RUNTIME_WALK, "enabled", False):
            error = ValueError(TEXT)
            self.assertIs(leaf.runtime_walk(error, "__modsi3"), error)

    def test_the_trigger_is_a_marked_refusal_of_the_branch_s_own_runtime(self):
        args = match.argparse.Namespace(mode="thumb", control_flow_profile="ordinary", label="")

        def applies(names, error, arguments=args, gate=None):
            original = {"symbols": [{"name": name, "section": 0} for name in names]}
            return leaf.POLICY.applies(arguments, gate, original, error)
        marked = {runtime: leaf.RuntimeWalkRefusal(TEXT, runtime) for runtime in leaf.ENTRIES}
        with patch("library_units._selectors", return_value=()):
            for runtime in leaf.ENTRIES:
                with self.subTest(runtime=runtime):
                    self.assertTrue(applies([runtime, "func_08000400"], marked[runtime]))
            # Outside the four runtimes, and another runtime than the branch's.
            for names in ([], ["func_08000400"], ["__ashldi3"], ["__mulsf3", "__fixsfsi"], ["__divsi3"]):
                with self.subTest(names=names):
                    self.assertFalse(applies(names, marked["__modsi3"]))
            # Any addressed spelling of the four.
            for addressed in leaf.ADDRESSED_NAMES:
                with self.subTest(addressed=addressed):
                    self.assertFalse(applies(["__modsi3", addressed], marked["__modsi3"]))
            # The same text unmarked, a mark on other text, a runtime the retry does not bind.
            self.assertFalse(applies(["__modsi3"], ValueError(TEXT)))
            self.assertFalse(applies(["__modsi3"], leaf.RuntimeWalkRefusal(TEXT + ".", "__modsi3")))
            self.assertFalse(applies(["__ashldi3"], leaf.RuntimeWalkRefusal(TEXT, "__ashldi3")))
            # The run conditions.
            self.assertFalse(applies(["__modsi3"], marked["__modsi3"], gate={"unit": "x"}))
            for name, value in (("mode", "arm"), ("control_flow_profile", "inert-spin"), ("label", "probe")):
                with self.subTest(**{name: value}):
                    arguments = match.argparse.Namespace(**{**vars(args), name: value})
                    self.assertFalse(applies(["__modsi3"], marked["__modsi3"], arguments))
            with leaf.activated():
                self.assertFalse(applies(["__modsi3"], marked["__modsi3"]))
            for policy in (leaf.POLICY, leaf.RUNTIME_WALK):
                with self.subTest(policy=type(policy).__name__), patch.object(policy, "enabled", False):
                    self.assertFalse(applies(["__modsi3"], marked["__modsi3"]))
            with patch.object(leaf.DIVISION, "enabled", False):
                self.assertTrue(applies(["__modsi3"], marked["__modsi3"]))
                self.assertFalse(applies(["__udivsi3"], marked["__udivsi3"]))
        with patch("library_units._selectors", return_value=["signed_quotient_profile"]):
            self.assertFalse(applies(["__divsi3"], marked["__divsi3"]))


if __name__ == "__main__":
    unittest.main()
