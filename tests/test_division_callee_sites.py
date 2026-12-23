"""Divisions in walked callees without an operand record (signed_remainder_leaf_profile.CALLEE_SITES)."""
import os
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

import test_data_buffer_calls as data_calls
import test_division_leaf_summary as division
import test_owner_switch_thunks as switch_thunks
import test_signed_remainder_leaf as base
import test_store_bound_premises as store_bounds

match, evidence, leaf = base.match, base.evidence, base.leaf
A, CALLEES, STORES, HEADER, TAIL = base.A, base.CALLEES, base.STORES, base.HEADER, base.CALLEE_TAIL
SIGNED = division.SIGNED % dict(division="value % 10")
# An owner that hands a local to a callee and divides nowhere itself.
PLAIN_OWNER = HEADER + """extern void func_08000400(u16 value, u16 *out);
int func_08000200(u16 value)
{
    u16 buffer[4];

    func_08000400(value, buffer);
    return buffer[0] + buffer[3];
}
"""
TWO_CALLEES = PLAIN_OWNER.replace(
    "extern void func_08000400(u16 value, u16 *out);",
    "extern void func_08000400(u16 value, u16 *out);\nextern void func_08000500(u16 value, u16 *out);").replace(
    "    return", "    func_08000500(value, buffer);\n    return")
ENTER = "push {r4, lr}\nadds r4, r1, #0\n"
SITES = {
    "zero": division.QUOTIENT_CALLEE % 0, "minus_one": division.MINUS_ONE_CALLEE, "int_min": division.INT_MIN_CALLEE,
    "variable": division.UMOD_CALLEE, "umod_zero": division.UMOD_ZERO_CALLEE,
    "killed": division.KILLED_CONSTANT_CALLEE, "one_path": division.ONE_PATH_CALLEE,
    "other_path": division.OTHER_PATH_CALLEE,
    "signed_variable": ENTER + "adds r1, r0, #0\nmovs r0, #100\nbl rt_modsi3\n" + TAIL,
}
# Callees that must stay refused, whatever the operands are.
HOSTILE = {
    # out[x % 4], four elements: no range leaves the call.
    "remainder_index": ENTER + "movs r1, #4\nbl rt_umodsi3\nlsls r0, r0, #1\nstrh r0, [r4, r0]\npop {r4}\npop {r1}\nbx r1",
    "variable_index": ENTER + "adds r1, r0, #0\nbl rt_umodsi3\nlsls r0, r0, #1\nstrh r0, [r4, r0]\npop {r4}\npop {r1}\nbx r1",
    # x % 3 stores: the count is not known.
    "remainder_loop": ENTER + "movs r1, #3\nbl rt_umodsi3\n1:\nstrh r0, [r4]\nadds r4, #2\nsubs r0, #1\nbne 1b\n"
                              "pop {r4}\npop {r1}\nbx r1",
    "quotient_loop": ENTER + "adds r1, r0, #0\nbl rt_udivsi3\n1:\nstrh r0, [r4]\nadds r4, #2\nsubs r0, #1\nbne 1b\n"
                             "pop {r4}\npop {r1}\nbx r1",
    "pointer_dividend": ENTER + "adds r2, r0, #0\nadds r0, r1, #0\nadds r1, r2, #0\nmovs r2, #0\nbl rt_umodsi3\n" + TAIL,
    "pointer_divisor": ENTER + "movs r0, #100\nbl rt_umodsi3\n" + TAIL,
    # A divisor of zero hands r2, r3 (not __modsi3's) and r12 back unchanged.
    "pointer_in_r2": ENTER + "adds r2, r1, #0\nadds r1, r0, #0\nbl rt_udivsi3\nstrh r0, [r2, #8]\n" + TAIL,
    "pointer_in_r2_signed": ENTER + "adds r2, r1, #0\nadds r1, r0, #0\nbl rt_divsi3\nstrh r0, [r2, #8]\n" + TAIL,
    "pointer_in_r3": ENTER + "adds r3, r1, #0\nadds r1, r0, #0\nbl rt_divsi3\nstrh r0, [r3, #8]\n" + TAIL,
    "pointer_in_r12": ENTER + "mov r12, r1\nadds r1, r0, #0\nbl rt_divsi3\nmov r3, r12\nstrh r0, [r3, #8]\n" + TAIL,
    "past_the_end": ENTER + "adds r1, r0, #0\nbl rt_udivsi3\nstrh r0, [r4, #8]\n" + TAIL,
    "interior": ENTER + "adds r1, r0, #0\nbl rt_divsi3 + 2\n" + TAIL,
}


def lines(report):
    return [line for line in report.splitlines() if line.startswith(leaf.DIVISION_LINE)]


@unittest.skipUnless(data_calls.tools_present(), "fixed compiler and ARM tools required")
class CalleeDivisionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.runtime = base.approved_rom()
        if cls.runtime is None:
            raise unittest.SkipTest("FFTA_ROM must reference the approved ROM")
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", base.ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="callee_sites_", dir=scratch)
        cls.base = Path(cls.temporary.name)

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    @classmethod
    def fixture(cls, name, source, callees, runtime=None, **options):
        return base.build(cls.base / name, source, list(callees), runtime=runtime or cls.runtime, **options)

    def written(self, root):
        """The report that match.main writes in this process, under the patches of the moment."""
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")), patch.object(match, "ROOT", match.ROOT), \
                patch.object(base.sys, "argv", ["match.py", "--root", str(root), "0x08000200"]), \
                base.redirect_stdout(base.io.StringIO()):
            self.assertFalse(match.main())
        return (root / "docs/match/08000200.md").read_text()

    def replays(self, report, root):
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            return evidence.report_matches(report, root, A)

    def test_a_callee_site_without_a_record_is_stated(self):
        for owner, source in (("dividing", SIGNED), ("plain", PLAIN_OWNER)):
            for name, callee in SITES.items():
                with self.subTest(owner=owner, callee=name):
                    root = self.fixture(f"{owner}_{name}", source, (("func_08000400", callee),))
                    code, output, report = base.run(root)
                    self.assertEqual(code, 0, output)
                    self.assertIn("MATCH - byte identical", report)
                    stated = lines(report)
                    self.assertIn(f"`{leaf.OPEN_SUMMARY_SCHEMA}`", stated[0])
                    marked = [line for line in stated if "operands not constrained" in line]
                    self.assertTrue(marked)
                    for line in marked:
                        self.assertIn(f"(0x{CALLEES:08X}+", line)
                    # The owner's own divisions keep their records.
                    self.assertEqual(sum(f"(0x{A:08X}+" in line and "divisor 10 " in line for line in stated),
                                     2 if owner == "dividing" else 0)
                    self.assertTrue(self.replays(report, root))

    def test_a_callee_only_owner_with_records_keeps_the_v1_schema(self):
        root = self.fixture("only_v1", PLAIN_OWNER, (("func_08000400", division.QUOTIENT_CALLEE % 9),))
        code, output, report = base.run(root)
        self.assertEqual(code, 0, output)
        self.assertIn(f"`{leaf.DIVISION_SUMMARY_SCHEMA}`", lines(report)[0])
        self.assertNotIn("not constrained", report)
        self.assertTrue(self.replays(report, root))

    def test_hostile_callees_stay_refused(self):
        for owner, source in (("dividing", SIGNED), ("plain", PLAIN_OWNER)):
            for name, callee in HOSTILE.items():
                with self.subTest(owner=owner, callee=name):
                    root = self.fixture(f"hostile_{owner}_{name}", source, (("func_08000400", callee),))
                    code, output, report = base.run(root)
                    self.assertNotEqual(code, 0, output)
                    self.assertIsNone(report)

    def test_an_owner_site_still_needs_its_record(self):
        for name, value in (("remainder", "value % (int)phase"), ("quotient", "value / (int)phase")):
            with self.subTest(name):
                root = self.fixture(f"owner_{name}", division.SIGNED % dict(division=value),
                                    (("func_08000400", division.UMOD_CALLEE),))
                code, output, report = base.run(root)
                self.assertNotEqual(code, 0, output)
                self.assertIsNone(report)
                self.assertTrue(output.rstrip().endswith(
                    leaf.OPEN_RETRY + "signed remainder requires proven signed16 r0 and nonzero r1") or
                    leaf.OPEN_RETRY in output and "signed remainder requires proven" in
                    output.rsplit(leaf.OPEN_RETRY, 1)[1], output)

    def test_an_abandoned_inspection_is_no_evidence(self):
        # The owner's only call: a callee that overwrites the pointer unread, divides, then is refused.
        body = "push {r4, lr}\nadds r1, r0, #0\nmovs r0, #100\n%s\nadd r0, sp, #0\nmov r12, r0\n" \
               "ldr r3, =0x02000000\nstr r0, [r3]\npop {r4}\npop {r1}\nbx r1\n.ltorg"
        for name, operation in (("divides", "bl rt_modsi3"), ("adds", "adds r0, r0, r1\nadds r0, r0, r1")):
            with self.subTest(name):
                root = self.fixture(f"abandoned_{name}", PLAIN_OWNER, (("func_08000400", body % operation),))
                code, output, report = base.run(root)
                self.assertNotEqual(code, 0, output)
                self.assertIsNone(report)
                self.assertIn("inspected buffer call", output)

    def test_a_discarded_inspection_leaves_no_site(self):
        two = SIGNED.replace(
            "extern void func_08000400(u16 value, u16 *out);",
            "extern void func_08000400(u16 value, u16 *out);\nextern void func_08000500(u16 value, u16 *out);").replace(
            "func_08000400(2, buffer);", "func_08000500(2, buffer);")
        # The second callee overwrites the pointer unread, divides by a variable, then does what no walk admits.
        dead = "push {r4, lr}\nadds r1, r0, #0\nbl rt_modsi3\nadd r0, sp, #0\nmov r12, r0\nbl func_08000400\n" \
               "pop {r4}\npop {r1}\nbx r1"
        for name, callee in (("dead", base.DEAD_CALLEE), ("dead_refused", dead)):
            with self.subTest(name):
                root = self.fixture(name, two, (("func_08000400", STORES), ("func_08000500", callee)))
                code, output, report = base.run(root)
                self.assertEqual(code, 0, output)
                self.assertTrue(any("dead register" in line for line in report.splitlines()))
                self.assertFalse([line for line in lines(report) if f"(0x{CALLEES + 0x100:08X}+" in line])
                self.assertTrue(self.replays(report, root))

    def test_a_reviewed_row_may_not_rest_on_a_division(self):
        with leaf.activated():
            summary = leaf.summaries(b"", b"[]", b"[]")

        class Proof:
            runtime_summaries, stack_index_retry, callee_index_retries, store_bounds = None, None, set(), None

        summary.sites[0x08000404] = leaf.ADDRESS
        summary.records[0x08000404] = [0x08000400, 4, leaf.REMAINDER_KINDS[0], 41]
        summary.check_rows(Proof())
        row = {"evidence": {"preconditions": [{"expression": "(u32)(3 & ret(0x%08X))", "bound": 4}]}}
        for name, site, refused in (("the division", 0x08000404, True), ("another call", 0x08000408, False)):
            for held in ("stack_index_retry", "callee_index_retries"):
                with self.subTest(name, held=held):
                    proof, text = Proof(), base.json.dumps(row) % site
                    setattr(proof, held, base.json.loads(text) if held == "stack_index_retry" else {text})
                    if refused:
                        with self.assertRaisesRegex(ValueError, "rests on the result of the division at 0x08000404"):
                            summary.check_rows(proof)
                    else:
                        summary.check_rows(proof)
        proof = Proof()
        proof.store_bounds = object()
        summary.check_rows(proof)           # every site has its record
        summary.records[0x08000404] = [0x08000400, 4, leaf.UNCONSTRAINED]
        with self.assertRaisesRegex(ValueError, "store bound does not stand beside a division"):
            summary.check_rows(proof)
        proof = Proof()
        summary.check_rows(proof)
        proof.callee_index_retries = {base.json.dumps(row) % 0x08000408}
        with self.assertRaisesRegex(ValueError, "names the result of the call at 0x08000408 beside a division"):
            summary.check_rows(proof)

    def test_a_reviewed_row_may_not_rest_on_a_callee_that_divides(self):
        # buffer[callee(x, n, buffer)] needs a reviewed row, `ret(call) < 8`.  With a callee that returns n & 7 the
        # row admits; with one that returns x % (n & 7) it is refused, although the row names the call only.
        source = HEADER + """extern u32 func_08000400(u32 x, u32 n, unsigned char *out);
u32 func_08000200(u32 x, u32 n)
{
    unsigned char buffer[8];

""" + "".join(f"    buffer[{place}] = {place + 1};\n" for place in range(8)) + """    n = func_08000400(x, n, buffer);
    return buffer[n];
}
"""
        body = "push {r4, r5, lr}\nadds r5, r2, #0\nmovs r2, #0\nmovs r3, #0\nmovs r4, #7\nands r1, r4\n%s\n" \
               "movs r4, #0\nstr r4, [r5]\n" \
               "str r4, [r5, #4]\npop {r4, r5}\npop {r1}\nbx r1"
        for name, operation, message in (
                ("plain", "adds r0, r1, #0", None),
                ("divides", "bl rt_umodsi3", "names the result of the call at 0x0800")):
            with self.subTest(name):
                root = self.fixture(f"row_{name}", source, (("func_08000400", body % operation),))
                code, output, _ = base.run(root)
                self.assertNotEqual(code, 0, output)
                if message is None:         # the refusal prints the row to review; the owner is the same in both cases
                    start = output.rindex('{\n  "0x08000200"')
                    entry, _ = base.json.JSONDecoder().raw_decode(output[start:])
                    self.assertIn("ret(0x0800", base.json.dumps(entry))
                    entry["0x08000200"]["review"] = "fixture"
                (root / "config/stack_index_premises.json").write_text(base.json.dumps(entry))
                code, output, report = base.run(root)
                if message is None:
                    self.assertEqual(code, 0, output)
                    self.assertTrue(self.replays(report, root))
                else:
                    self.assertNotEqual(code, 0, output)
                    self.assertIsNone(report)
                    self.assertIn(message, output)
                    # A kit without the check writes a report.  Its replay checks the rows again, and nothing else
                    # refuses it.
                    with patch.object(leaf.summaries_class(), "check_rows", lambda summary, proof: None):
                        report = self.written(root)
                        self.assertTrue(self.replays(report, root))
                    self.assertFalse(self.replays(report, root))

    def test_no_reviewed_store_bound_beside_a_site_without_a_record(self):
        # The loop of test_store_bound_premises stores at most twice by a reviewed bound; here it divides first.
        # With a constant divisor the bound admits, with the caller's value it does not: on the plain walk and
        # on the walk of the owner's own table.
        start = "strh r0, [r6, #2]\n"
        self.assertEqual(store_bounds.NATIVE_LOOP.count(start), 1)
        loop = store_bounds.NATIVE_LOOP.replace(start, start + "movs r0, #100\n%s\nbl rt_umodsi3\n")
        for owner, source in (("plain", store_bounds.PLAIN_C), ("table", store_bounds.SWITCH_C)):
            for name, operand, admitted in (("constant", "movs r1, #7", True), ("variable", "mov r1, sb", False)):
                with self.subTest(owner=owner, divisor=name):
                    root = self.fixture(f"bound_{owner}_{name}", source, (
                        ("func_08000400", loop % operand), ("func_08000500", store_bounds.QUERY)))
                    site = CALLEES + (root / "baserom.bin").read_bytes()[0x400:0x500].index(bytes.fromhex("3480"))
                    code, output, _ = base.run(root)
                    self.assertNotEqual(code, 0, output)
                    self.assertIn("that repeats these rows (none found)", output)
                    (root / store_bounds.store_bound.PREMISES_PATH).write_text(base.json.dumps({"0x08000200": {
                        "review": "fixture: at most two", "rows": [
                            {"callee": "0x08000400", "site": f"0x{site:08X}", "bound": 2}]}}))
                    code, output, report = base.run(root)
                    if admitted:
                        self.assertEqual(code, 0, output)
                        self.assertIn("* buffer store bound row: ", report)
                        self.assertTrue(lines(report))
                        self.assertTrue(self.replays(report, root))
                    else:
                        self.assertNotEqual(code, 0, output)
                        self.assertIsNone(report)
                        self.assertIn("a reviewed store bound does not stand beside a division", output)

    def test_the_thunk_route_comes_first(self):
        # That route refuses a local handed to a callee.  The strict retry then lacks the callee's record, and the
        # open mode follows, with the route's refusal in the text when the policy is off.
        root = self.fixture("route_refuses", base.THUNK, (("func_08000400", division.UMOD_CALLEE),))
        with patch.object(leaf.CALLEE_SITES, "enabled", False):
            status, _ = base.cli(root)
        self.assertIn(leaf.ROUTED, str(status))
        self.assertIn("unsigned division leaf requires", str(status))
        code, output, report = base.run(root)
        self.assertEqual(code, 0, output)
        self.assertTrue([line for line in lines(report) if "operands not constrained" in line])
        self.assertTrue(self.replays(report, root))
        # The order itself, whether the strict retry applies or not: no retry when the route admits, the open
        # mode only after its refusal.  (Today the link refuses a runtime beside a thunk before any walk could
        # note a callee's division, so only a patched applies_open reaches this.)
        route = type(match.addressed_signed_runtime.COMPILER_THUNKS_POLICY)

        def refuses(policy, refusal):
            raise SystemExit(f"compile failed:\n{refusal}{leaf.ROUTED}no")

        for strict in (False, True):
            with self.subTest(strict=strict), patch.object(leaf.Policy, "applies", return_value=strict), \
                    patch.object(leaf.Policy, "applies_open", return_value=True), \
                    patch.object(leaf.Policy, "retry", return_value=3) as retry, \
                    patch.object(leaf.Policy, "retry_open", return_value=4) as opened:
                with patch.object(route, "issue", lambda policy, refusal: lambda *arguments, **options: 0):
                    self.assertEqual(base.cli(root)[0], 0)
                self.assertFalse(retry.called or opened.called)
                with patch.object(route, "issue", refuses):
                    self.assertEqual(base.cli(root)[0], 3 if strict else 4)
                self.assertEqual((retry.called, opened.called), (strict, not strict))

    def test_an_owner_with_function_literals_is_in_scope(self):
        source = PLAIN_OWNER.replace("int func_08000200(u16 value)", """extern void func_08000500(void (*hook)(u16, u16 *));
int func_08000200(u16 value)""").replace("    return", "    func_08000500(func_08000400);\n    return")
        other = "push {lr}\npop {r0}\nbx r0"
        for name, callee, admitted in (("variable", division.UMOD_CALLEE, True),
                                       ("index", HOSTILE["variable_index"], False)):
            with self.subTest(name):
                root = self.fixture(f"literal_{name}", source, (("func_08000400", callee), ("func_08000500", other)))
                code, output, report = base.run(root)
                self.assertEqual(code == 0, admitted, output)
                if admitted:
                    self.assertTrue([line for line in lines(report) if "operands not constrained" in line])
                    self.assertTrue(self.replays(report, root))

    def test_a_note_from_a_discarded_inspection_only_starts_the_run(self):
        leak = "push {lr}\nldr r3, =0x02000000\nstr r1, [r3]\npop {r1}\nbx r1\n.ltorg"
        root = self.fixture("spurious", TWO_CALLEES, (("func_08000400", base.DEAD_CALLEE), ("func_08000500", leak)))
        code, output, report = base.run(root)
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)

    def test_a_division_in_a_callee_opens_no_thunk_beside_the_table(self):
        # The retry admits this owner with a division of its own; without one it stays refused, whatever
        # its callee does.
        for name, own, callee, admitted in (
                ("own", "value % 7", STORES, True), ("own_and_callee", "value % 7", division.UMOD_CALLEE, True),
                ("neither", "0", STORES, False), ("callee", "0", division.UMOD_CALLEE, False)):
            with self.subTest(name):
                root = self.fixture(f"thunk_{name}", switch_thunks.SWITCH_THUNK % dict(division=own),
                                    (("func_08000400", callee),))
                code, output, report = base.run(root)
                self.assertEqual(code == 0, admitted, output)
                if name == "callee":
                    self.assertIn("owner switch thunks in the division leaf retry require a division of the owner's own",
                                  output.rsplit(leaf.OPEN_RETRY, 1)[1])

    def test_an_addressed_spelling_in_the_owner_is_not_retried(self):
        source = PLAIN_OWNER.replace("    return buffer[0]", "    return func_08142950(value, 7) + buffer[0]").replace(
            "extern void", "extern int func_08142950(int, int);\nextern void", 1)
        root = self.fixture("addressed", source, (("func_08000400", division.UMOD_CALLEE),))
        code, output, report = base.run(root)
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertNotIn(leaf.OPEN_RETRY, output)

    def test_which_owners_open_the_run_for_a_refused_callee(self):
        # The link refuses an addressed runtime before any walk could note a callee's division, so the condition
        # is asked directly.
        args = base.argparse.Namespace(mode="thumb", control_flow_profile="ordinary", label=None)
        self.addCleanup(leaf.NOTES.clear)
        for notes, names, opens in (
                ([("refused", CALLEES, CALLEES + 4)], ("func_08000400",), True),
                ([("refused", CALLEES, CALLEES + 4)], ("func_08000400", "__modsi3"), True),
                ([("refused", CALLEES, CALLEES + 4)], ("func_08000400", "func_08142950"), False),
                ([("refused", CALLEES, CALLEES + 4)], ("func_08142B28",), False),
                ([("missing", CALLEES, None)], ("func_08000400",), False), ([], ("func_08000400",), False)):
            with self.subTest(notes=notes, names=names), patch("library_units._selectors", return_value=[]):
                leaf.NOTES.clear()
                leaf.NOTES.update(notes)
                original = {"symbols": [{"name": name, "section": None} for name in names]}
                self.assertEqual(leaf.POLICY.applies_open(args, None, original), opens)

    def test_a_structural_refusal_is_no_missing_record(self):
        # The signed records turn such a refusal of the sign pass into "no record".  The open run asks the pass
        # again before it marks the site.
        root = self.fixture("structural", PLAIN_OWNER, (("func_08000400", SITES["signed_variable"]),))
        self.assertEqual(base.cli(root)[0], 0)
        with patch.object(leaf, "sign_guarded_sites", side_effect=ValueError("a structural refusal")):
            status, output = base.cli(root)
        self.assertIn("a structural refusal", str(status), output)

    def test_completion_needs_a_summarised_site(self):
        class Proof:
            runtime_summaries, stack_index_retry, callee_index_retries, store_bounds = None, None, set(), None

        with leaf.activated(True):
            proof = Proof()
            proof.runtime_summaries = leaf.summaries(b"", b"[]", b"[]")
            with self.assertRaisesRegex(ValueError, "at every compiler runtime call"):
                leaf.require_summarised(proof, {0x08000200: 0x08000400})
            proof.runtime_summaries.sites[0x08000404] = leaf.ADDRESS
            proof.runtime_summaries.records[0x08000404] = [0x08000400, 4, leaf.UNCONSTRAINED]
            leaf.require_summarised(proof, {0x08000200: 0x08000400})
            with patch.object(leaf.CALLEE_SITES, "enabled", False), \
                    self.assertRaisesRegex(ValueError, "at every compiler runtime call"):
                leaf.require_summarised(proof, {0x08000200: 0x08000400})

    def test_a_runtime_reached_through_a_thunk_refuses(self):
        callee = ENTER + "adds r1, r0, #0\nldr r3, =0x08142B29\nbl via_r3\n" + TAIL + "\n.ltorg\n" \
            f".thumb_set via_r3, 0x{match.RUNTIME_HELPERS['_call_via_r3'] | 1:08X}"
        root = self.fixture("thunk_reached", PLAIN_OWNER, (("func_08000400", callee),))
        code, output, report = base.run(root)
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)

    def test_a_changed_runtime_or_hook_byte_refuses(self):
        for name, offset in (("hook", base.ZERO), ("umodsi3", 0x08142B2C)):
            with self.subTest(name):
                runtime = bytearray(self.runtime)
                runtime[offset - base.BASE] ^= 1
                root = self.fixture(f"byte_{name}", PLAIN_OWNER, (("func_08000400", division.UMOD_CALLEE),),
                                    runtime=bytes(runtime))
                code, output, report = base.run(root)
                self.assertNotEqual(code, 0, output)
                self.assertIsNone(report)

    def test_forged_reports_fail_replay(self):
        root = self.fixture("forged", SIGNED, (("func_08000400", division.UMOD_CALLEE),))
        code, output, report = base.run(root)
        self.assertEqual(code, 0, output)
        self.assertTrue(self.replays(report, root))
        marked = next(line for line in lines(report) if "not constrained" in line)
        owned = next(line for line in lines(report) if "divisor 10 " in line)
        for name, forged in (
                ("relabelled v1", report.replace(leaf.OPEN_SUMMARY_SCHEMA, leaf.DIVISION_SUMMARY_SCHEMA)),
                ("site removed", report.replace(marked + "\n", "")),
                ("record invented", report.replace(marked, re.sub(r"in an inspected callee: .*?;.*?;.*?; ", ": divisor 9 "
                                                                  "(nonzero-u32-constant-divisor); ", marked))),
                ("owner marked", report.replace(owned, owned.replace(
                    "divisor 10 (positive-signed32-constant-divisor)", "operands not constrained")))):
            with self.subTest(name):
                self.assertNotEqual(forged, report)
                self.assertFalse(self.replays(forged, root))
        with patch.object(leaf.CALLEE_SITES, "enabled", False):
            self.assertFalse(self.replays(report, root))

    def test_the_disabled_policy_restores_the_plain_refusals(self):
        for owner, source in (("dividing", SIGNED), ("plain", PLAIN_OWNER)):
            with self.subTest(owner):
                root = self.fixture(f"off_{owner}", source, (("func_08000400", division.UMOD_CALLEE),))
                with patch.object(leaf.CALLEE_SITES, "enabled", False):
                    status, _ = base.cli(root)
                self.assertNotIn(leaf.OPEN_RETRY, str(status))
                self.assertIn("unsigned remainder requires its canonical constant-divisor proof" if owner == "plain" else
                              "unsigned division leaf requires a CFG-proven nonzero constant", str(status))


if __name__ == "__main__":
    unittest.main()
