"""Reviewed reasons for a function's own division (division_premise_profile)."""
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import test_data_buffer_calls as data_calls
import test_division_callee_sites as callee_sites
import test_division_leaf_summary as division
import test_signed_remainder_leaf as base

match, evidence, leaf, premise = base.match, base.evidence, base.leaf, base.leaf.premise
A, CALLEES, STORES, BASE = base.A, base.CALLEES, base.STORES, base.BASE
BOTH = [premise.NOT_ZERO, premise.NOT_OVERFLOW]
HALF = "(int)data_02000000[1]"
BYTE = "(int)((unsigned char *)data_02000000)[2]"
# (name, the owner's operation, signed, the claims the kit leaves open)
OPEN = (
    ("signed_word", "value / (int)phase", True, BOTH),
    ("signed_remainder", "value % (int)phase", True, BOTH),
    ("unsigned_word", "value / phase", False, BOTH[:1]),
    ("unsigned_remainder", "value % phase", False, BOTH[:1]),
    ("halfword", f"value / {HALF}", True, BOTH[:1]),
    ("byte", f"value / {BYTE}", True, BOTH[:1]),
    # 0 - 1 is -1: what is known of the loaded value does not survive the subtraction.
    ("halfword_less_one", f"value / ({HALF} - 1)", True, BOTH),
    ("byte_less_one", f"value / ({BYTE} - 1)", True, BOTH),
    ("signed_halfword", "value / (int)((short *)data_02000000)[1]", True, BOTH),
    # Not 0 on one path only.
    ("one_path", "value / (data_02000000[3] ? 40 : (int)phase)", True, BOTH),
    ("unsigned_one_path", "value % (data_02000000[3] ? 40 : phase)", False, BOTH[:1]),
    # Guarded against 0, so only the other claim is open.
    ("guarded_word", "((int)phase != 0 ? value / (int)phase : 1)", True, BOTH[1:]),
)
PROVED = (
    ("two_constants", "value % limit", False),
    ("guarded_unsigned", "(phase != 0 ? value % phase : 1)", False),
)
# A divisor that is 40 or 48; agbcc would give a `?:` in the operand one call per constant.
LIMIT = "    u16 buffer[4];\n    u32 limit = 48;\n\n    if (data_02000000[3])\n        limit = 40;"


def source(operation, signed=True):
    text = (division.SIGNED if signed else division.UNSIGNED) % dict(division=operation)
    return text.replace("    u16 buffer[4];", LIMIT) if "limit" in operation else text


@unittest.skipUnless(data_calls.tools_present(), "fixed compiler and ARM tools required")
class DivisionPremiseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.runtime = base.approved_rom()
        if cls.runtime is None:
            raise unittest.SkipTest("FFTA_ROM must reference the approved ROM")
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", base.ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="division_premises_", dir=scratch)
        cls.base = Path(cls.temporary.name)

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    @classmethod
    def fixture(cls, name, text, callees=(("func_08000400", STORES),)):
        return base.build(cls.base / name, text, list(callees), runtime=cls.runtime)

    def replays(self, report, root, address=A):
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            return evidence.report_matches(report, root, address)

    def refused(self, root, *, policy=True):
        with patch.object(premise.POLICY, "enabled", policy):
            status, output = base.cli(root)
        self.assertIsInstance(status, str, output)
        self.assertNotIn("verdict", output)
        return status

    def suggestion(self, root):
        status = self.refused(root)
        self.assertIn(leaf.premise.RETRY, status)
        self.assertIn("is admitted, with identical bytes, if a reviewed entry", status)
        return json.loads(status[status.index('{\n  "0x08000200"'):])

    @staticmethod
    def digest(root, start, end):
        rom = (root / "baserom.bin").read_bytes()
        return hashlib.sha256(rom[start - BASE:end - BASE]).hexdigest()

    def function_range(self, root, address=CALLEES, what="the callee"):
        end = next(int(line.split()[1], 16) for line in (root / "symbols/functions.txt").read_text().splitlines()
                   if int(line.split()[0], 16) == address)
        return dict(function=f"0x{address:08X}", sha256=self.digest(root, address, end), what=what)

    def range(self, root, start, end, what="a table", digest=None):
        return dict(data=[f"0x{start:08X}", f"0x{end:08X}"], what=what, sha256=digest or self.digest(root, start, end))

    def reviewed(self, root):
        """The suggested entry with a review and a range, as a reviewer would complete it."""
        entries = self.suggestion(root)
        entries["0x08000200"].update(review="The divisor is never 0: fixture.", rests_on=[self.function_range(root)])
        return entries

    @staticmethod
    def store(root, entries):
        (root / premise.PREMISES_PATH).write_text(entries if type(entries) is str else json.dumps(entries))

    def admitted(self, root, entries):
        self.store(root, entries)
        code, output, report = base.run(root)
        self.assertEqual(code, 0, output)
        self.assertIn("MATCH - byte identical", report)
        return report

    def test_a_missing_entry_is_printed_with_the_open_claims(self):
        for name, operation, signed, claims in OPEN:
            with self.subTest(name):
                root = self.fixture(f"open_{name}", source(operation, signed))
                before = self.refused(root, policy=False)
                entries = self.suggestion(root)
                self.assertTrue(self.refused(root).startswith(before + premise.RETRY))
                self.assertEqual(set(entries), {"0x08000200"})
                rows = entries["0x08000200"]["rows"]
                self.assertEqual([row["claim"] for row in rows], [claims] * len(rows))
                self.assertTrue(rows)
                for row in rows:
                    self.assertEqual(row["expression"], "R1@" + row["site"])
                self.assertFalse((root / "docs/match/08000200.md").exists())
                # Pasted as it is, it stays refused; so it does with a review and no range.
                self.store(root, entries)
                self.assertIn("needs a written review", self.refused(root))
                entries["0x08000200"]["review"] = "fixture"
                self.store(root, entries)
                self.assertIn("rests_on is not a list of functions and data ranges", self.refused(root))
                del entries["0x08000200"]["rests_on"]
                self.store(root, entries)
                self.assertIn("rests on no ROM range", self.refused(root))

    def test_a_reviewed_entry_admits(self):
        for name, operation, signed, claims in OPEN:
            with self.subTest(name):
                root = self.fixture(f"entry_{name}", source(operation, signed))
                entries = self.reviewed(root)
                report = self.admitted(root, entries)
                stated = [line for line in report.splitlines() if line.startswith(premise.FIELD)]
                entry = entries["0x08000200"]
                expected = [
                    f"* buffer division premise: at {row['site']} "
                    + {1: {premise.NOT_ZERO: "the divisor is not 0", premise.NOT_OVERFLOW:
                           "the division is not INT_MIN / -1"}[claims[0]],
                       2: "the divisor is not 0 and the division is not INT_MIN / -1"}[len(claims)] +
                    ": a reviewed reason, not proved by the kit" for row in entry["rows"]]
                canonical = json.dumps(entry, sort_keys=True, separators=(",", ":"))
                expected.append("* buffer division premise: entry 0x08000200 of config/division_premises.json "
                                f"(canonical JSON SHA-256 `{hashlib.sha256(canonical.encode()).hexdigest()}`), resting "
                                "on 0x08000400 (the callee): The divisor is never 0: fixture.")
                self.assertEqual(stated, expected)
                sites = [line for line in callee_sites.lines(report) if "operands by the reviewed entry" in line]
                self.assertEqual([re.search("0x[0-9A-F]{8}", line)[0] for line in sites],
                                 [row["site"] for row in entry["rows"]])
                self.assertIn(f"`{premise.SCHEMA}`", callee_sites.lines(report)[0])
                self.assertEqual(base.run(root, "--check-report")[0], 0)
                self.assertTrue(self.replays(report, root))

    def test_a_divisor_proved_by_the_code_needs_no_entry(self):
        for name, operation, signed in PROVED + (
                ("guarded_halfword", f"({HALF} ? value / {HALF} : 1)", True),):
            with self.subTest(name):
                root = self.fixture(f"proved_{name}", source(operation, signed))
                self.assertNotIn(premise.RETRY, self.refused(root, policy=False))
                code, output, report = base.run(root)
                self.assertEqual(code, 0, output)
                self.assertNotIn(premise.FIELD, report)
                self.assertIn(f"`{premise.SCHEMA}`", callee_sites.lines(report)[0])
                self.assertIn(("neither 0 nor -1" if signed else "divisor not 0") +
                              f" on every path ({premise.PROVED_DIVISOR})", report)
                self.assertTrue(self.replays(report, root))
                with patch.object(premise.POLICY, "enabled", False):
                    self.assertFalse(self.replays(report, root))

    def test_a_proved_divisor_beside_an_open_callee_site_replays_in_the_open_mode(self):
        root = self.fixture("proved_open", source("value % limit", False), (("func_08000400", division.UMOD_CALLEE),))
        code, output, report = base.run(root)
        self.assertEqual(code, 0, output)
        self.assertIn(f"`{premise.SCHEMA}`", callee_sites.lines(report)[0])
        self.assertIn("operands not constrained", report)
        self.assertIn("divisor not 0 on every path", report)
        self.assertNotIn(premise.FIELD, report)
        self.assertTrue(self.replays(report, root))

    def test_no_entry_is_asked_for_when_the_function_fails_elsewhere(self):
        text = source("value / (int)phase")
        for name, callee in (("callee", callee_sites.HOSTILE["past_the_end"]),
                             ("index", callee_sites.HOSTILE["variable_index"])):
            with self.subTest(name):
                root = self.fixture(f"elsewhere_{name}", text, (("func_08000400", callee),))
                self.assertEqual(self.refused(root), self.refused(root, policy=False))

    # An owner without a table: `value / divisor` beside a call that fills a local, and with a typed store too.
    PLAIN = base.HEADER + """extern void func_08000400(u16 value, u16 *out);
int func_08000200(int value, int divisor)
{
    u16 buffer[4];

    func_08000400(3, buffer);
%s    return buffer[0] + value / divisor;
}
"""

    def test_no_entry_is_asked_for_when_a_byte_differs(self):
        # The C passes another immediate than the ROM; everything else is the same, the length too.
        import test_division_function_literal_host as literals
        for name, text, callees in (
                ("plain", self.PLAIN % "", None), ("data", self.PLAIN % "    data_02000000[1] = 5;\n", None),
                ("table", source("value / (int)phase"), None), ("literals", literals.VARIABLE.replace(
                    "func_08000400(value, buffer)", "func_08000400(3, buffer)"), literals.CALLEES)):
            with self.subTest(name):
                root = self.fixture(f"byte_{name}", text, *([callees] if callees else []))
                self.suggestion(root)
                place = root / "src/08000200.c"
                changed = re.sub(r"func_08000400\((\d), buffer\)", lambda found: f"func_08000400({int(found[1]) ^ 4}, buffer)",
                                 place.read_text(), count=1)
                self.assertNotEqual(changed, place.read_text())
                place.write_text(changed)
                status = self.refused(root)
                self.assertNotIn(premise.RETRY, status)
                self.assertEqual(status, self.refused(root, policy=False))

    def test_the_trial_run_asks_only_for_identical_bytes(self):
        # Today every proof compares the owner with the ROM before a run with assumed claims can end, so the
        # last look at the bytes (`TrialEnded.identical`) is a safeguard, tested by itself.
        root = self.fixture("ended", source("value / (int)phase"))
        site = 0x08000204

        def ends(identical, claims):
            def main():
                premise.current().settle({site: claims} if claims else {})
                premise.finish(identical)
            with self.assertRaises(SystemExit) as stop:
                premise.retry(main, "the earlier refusal", A, root)
            return stop.exception.code
        self.assertTrue(ends(True, BOTH).startswith("the earlier refusal" + premise.RETRY))
        self.assertEqual(ends(False, BOTH), "the earlier refusal")
        self.assertEqual(ends(True, []), "the earlier refusal")

    def test_an_entry_is_for_the_matched_function_only(self):
        # main names the function it matches, so the walk's own function is always the run's owner today; a run
        # for another function gives this one no claim.
        root = self.fixture("other_owner", source("value / (int)phase"))
        self.assertIn(premise.RETRY, self.refused(root))
        for owner, admitted in ((A, True), (A + 0x100, False)):
            with self.subTest(owner=hex(owner)), leaf.activated(True, premise.Run(owner, None)):
                if admitted:
                    with self.assertRaises(premise.TrialEnded):
                        base.cli(root)
                else:
                    self.assertIn("signed remainder requires proven signed16 r0 and nonzero r1", self.refused(root))

    def test_a_constant_zero_divisor_takes_no_reason(self):
        text = source("value / zero").replace("    u16 buffer[4];", "    u16 buffer[4];\n    int zero = 0;")
        root = self.fixture("constant_zero", text)
        self.assertEqual(self.refused(root), self.refused(root, policy=False))
        site = re.search(r"R1@(0x[0-9A-F]{8})", json.dumps(self.suggestion(
            self.fixture("constant_zero_sites", source("value / (int)phase")))))[1]
        self.store(root, {"0x08000200": dict(
            review="fixture", rests_on=[self.function_range(root)],
            rows=[dict(site=site, expression=f"R1@{site}", claim=BOTH)])})
        self.assertIn("is the constant 0", self.refused(root))

    def test_a_run_with_assumed_claims_leaves_nothing_behind(self):
        # That run can reach the verdict of an admitted function.  It must not.
        root = self.fixture("trial", source("value / (int)phase"))
        saved = root / "docs/match/08000200.md"
        entries = self.reviewed(root)
        report = self.admitted(root, entries)
        (root / premise.PREMISES_PATH).unlink()
        environment = dict(os.environ, FFTA_ROM=str(root / "baserom.bin"), PYTHONDONTWRITEBYTECODE="1")
        for before in (None, report, "another text\n"):
            for options in ((), ("--no-write",), ("--check-report",), ("--no-write", "--check-report")):
                with self.subTest(before=before and before[:12], options=options):
                    if before is None:
                        if saved.exists():
                            saved.replace(root / "aside.md")
                    else:
                        saved.write_text(before)
                    files = {path: path.read_bytes() for path in root.rglob("*") if path.is_file()}
                    result = subprocess.run([sys.executable, str(base.ROOT / "tools/match.py"), "--root", str(root),
                                             "0x08000200", *options], capture_output=True, text=True, env=environment,
                                            timeout=600)
                    output = result.stdout + result.stderr
                    self.assertIn("is admitted, with identical bytes, if a reviewed entry", output)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertNotIn("MATCH", output)
                    self.assertNotIn("verdict", output)
                    self.assertEqual({path: path.read_bytes() for path in root.rglob("*") if path.is_file()}, files)

    def test_which_entries_refuse(self):
        root = self.fixture("refuses", source("value / (int)phase"))
        good = self.reviewed(root)
        report = self.admitted(root, good)
        recorded = re.search(r"call (0x[0-9A-F]{8}) \(0x08000200\+0x[0-9A-F]+\) __divsi3: divisor 10 ", report)[1]
        site = good["0x08000200"]["rows"][0]["site"]
        row = dict(site=site, expression=f"R1@{site}", claim=BOTH)
        held = self.function_range(root)

        def rows(*items):
            return dict(rows=list(items))

        def ranges(**changes):
            return dict(rests_on=[{**held, **changes}])

        def data(start, end, digest=None):
            return dict(rests_on=[self.range(root, start, end, digest=digest)])

        end = CALLEES + len(STORES.splitlines()) * 2
        self.assertEqual(self.digest(root, CALLEES, end), held["sha256"])
        outside = 0x08000700
        for name, changes, message in (
                ("no rows", rows(), "needs a written review and its rows"),
                ("a recorded site too", rows(row, dict(row, site=recorded, expression=f"R1@{recorded}")),
                 f"the row at {recorded} names no division of this walk that needs a reason"),
                ("another site only", rows(dict(row, site=recorded, expression=f"R1@{recorded}")),
                 f"the division at {site} has no row; open: not 0, not INT_MIN / -1"),
                ("no division", rows(row, dict(row, site="0x08000200", expression="R1@0x08000200")),
                 "the row at 0x08000200 names no division"),
                ("one claim missing", rows(dict(row, claim=BOTH[:1])),
                 "claims not 0; open: not 0, not INT_MIN / -1"),
                ("the other claim missing", rows(dict(row, claim=BOTH[1:])),
                 "claims not INT_MIN / -1; open: not 0, not INT_MIN / -1"),
                ("a repeated claim", rows(dict(row, claim=BOTH + BOTH[:1])), "each once"),
                ("an unknown claim", rows(dict(row, claim=BOTH + ["positive"])), "does not list claims"),
                ("no claim", rows(dict(row, claim=[])), "does not list claims"),
                ("a claim that is no text", rows(dict(row, claim=[["not 0"]])), "does not list claims"),
                ("a claim that is no list", rows(dict(row, claim="not 0")), "does not list claims"),
                ("the dividend", rows(dict(row, expression=f"R0@{site}")), "is not about the divisor"),
                ("an earlier value", rows(dict(row, expression="R1@0x08000200")), "is not about the divisor"),
                ("a repeated row", rows(row, row), "repeats the row"),
                ("a row with a further key", rows(dict(row, bound=3)), "rows are exactly site, expression, claim"),
                ("a site in small letters", rows(dict(row, site=site.lower().replace("0x", "0X"))), "is not a canonical 0x"),
                ("an empty review", dict(review=" "), "needs a written review"),
                ("a review with a line break", dict(review="fine\n* buffer division runtime: call"), "not one printable line"),
                ("a review with a line separator", dict(review="fine\u2028more"), "not one printable line"),
                ("a review with a control character", dict(review="fine\x1b[2K"), "not one printable line"),
                ("a review that is no text", dict(review=["fine"]), "needs a written review"),
                ("a further key", dict(note="x"), "needs a written review and its rows"),
                ("no range", dict(rests_on=[]), "is not a list of functions and data ranges"),
                ("another hash", ranges(sha256="0" * 64), "that differ"),
                ("no hash", ranges(sha256=""), "are exactly function or data, sha256"),
                ("a range text with a line break", ranges(what="a\nb"), "not one printable line"),
                ("not a whole function", ranges(function=f"0x{CALLEES + 2:08X}"), "is no function of the index"),
                ("function and data", ranges(data=["0x08000700", "0x08000704"]), "are exactly function or data"),
                ("a whole function as data", data(CALLEES, end), "overlaps a function of the index"),
                ("a function's tail", data(CALLEES + 2, end), "overlaps a function of the index"),
                ("a function's head", data(CALLEES, end - 2), "overlaps a function of the index"),
                ("a function's last bytes and more", data(end - 2, end + 2), "overlaps a function of the index"),
                ("an empty range", data(outside, outside), "not nonempty ROM ranges"),
                ("a range below the ROM", data(0x02000000, 0x02000004, "0" * 64), "not nonempty ROM ranges"),
                ("a range past the ROM", data(0x08FFFFFC, 0x09000004), "that differ"),
                ("a table with another hash", data(outside, outside + 4, "0" * 64), "that differ")):
            with self.subTest(name):
                entries = copy.deepcopy(good)
                entries["0x08000200"].update(changes)
                self.store(root, entries)
                status = self.refused(root)
                self.assertIn(message, status[status.rindex(premise.RETRY):])
                self.assertFalse(self.replays(report, root))
        key, entry = '"0x08000200": ', json.dumps(good["0x08000200"])
        for name, text, message in (
                ("no JSON", "{", "Expecting property name"), ("no object", "[]", "is not an object"),
                ("the function twice", "{" + key + entry + ", " + key + entry + "}", "repeats the key"),
                ("a key twice inside", "{" + key + entry[:-1] + ', "review": "other"}}', "repeats the key"),
                ("another function key", json.dumps({**good, "8000400": {}}), "is not a canonical 0x")):
            with self.subTest(name):
                self.store(root, text)
                self.assertIn(message, self.refused(root))
        for name, changes in (("the claims in the other order", rows(dict(row, claim=BOTH[::-1]))),
                              ("a table", data(outside, outside + 4)),
                              ("a table right behind a function", data(end, end + 4)),
                              ("a table right before a function", data(CALLEES - 4, CALLEES))):
            with self.subTest(name):
                entries = copy.deepcopy(good)
                entries["0x08000200"].update(changes)
                self.assertNotEqual(self.admitted(root, entries), report)

    def test_a_row_may_not_claim_more_than_is_open(self):
        # The kit proves that a loaded halfword is not -1, so a row that claims it states a reason nobody needs.
        root = self.fixture("claims_more", source(f"value / {HALF}"))
        entries = self.reviewed(root)
        self.assertEqual([row["claim"] for row in entries["0x08000200"]["rows"]], [BOTH[:1]])
        self.admitted(root, entries)
        entries["0x08000200"]["rows"][0]["claim"] = BOTH
        self.store(root, entries)
        self.assertIn("claims not 0, not INT_MIN / -1; open: not 0", self.refused(root))

    def test_the_fingerprint_binds_the_entry(self):
        root = self.fixture("bound", source("value / (int)phase"))
        entries, found = self.reviewed(root), set()
        for review in ("The divisor is never 0: fixture.", "The divisor is never 0, for another reason."):
            entries["0x08000200"]["review"] = review
            found.add(next(line for line in self.admitted(root, entries).splitlines()
                           if line.startswith("* buffer proof SHA-256")))
        self.assertEqual(len(found), 2)

    def test_a_report_of_this_rule_is_known_by_either_kind_of_line(self):
        # A real report has both kinds; one that kept only the second must still go the way of this rule.
        root = self.fixture("kinds", source("value / 7"))
        line = f"{premise.LINE}at 0x08000204 the divisor is not 0"
        self.assertTrue(leaf.selected(line))
        self.assertFalse(leaf.selected("* buffer calls: x"))
        self.assertIsNone(premise.replay("* buffer calls: x", root, A))
        with self.assertRaisesRegex(ValueError, "the report states an entry, and config/division_premises.json has none"):
            premise.replay(line, root, A)

    def test_a_range_ends_where_it_says(self):
        start, end = 0x08000700, 0x08000710
        root = self.fixture("range", source("value / (int)phase"))
        entries = self.reviewed(root)
        entries["0x08000200"]["rests_on"] = [self.range(root, start, end)]
        report = self.admitted(root, entries)
        self.assertIn("resting on 0x08000700..0x08000710 (a table): ", report)
        rom = (root / "baserom.bin").read_bytes()
        for name, address, held in (("before", start - 1, True), ("first", start, False), ("last", end - 1, False),
                                    ("after", end, True)):
            with self.subTest(name):
                changed = bytearray(rom)
                changed[address - BASE] ^= 1
                (root / "baserom.bin").write_bytes(changed)
                status, _ = base.cli(root)
                self.assertEqual(status in (0, None), held, status)
                self.assertEqual(self.replays(report, root), held)

    def test_every_open_site_needs_its_row(self):
        text = source("value / (int)phase + value % (int)data_02000000[2]")
        root = self.fixture("two_sites", text)
        entries = self.reviewed(root)
        rows = entries["0x08000200"]["rows"]
        self.assertEqual([row["claim"] for row in rows], [BOTH, BOTH[:1]])
        for kept in (0, 1):
            with self.subTest(kept=kept):
                one = copy.deepcopy(entries)
                one["0x08000200"]["rows"] = [rows[kept]]
                self.store(root, one)
                self.assertIn(f"the division at {rows[1 - kept]['site']} has no row", self.refused(root))
        report = self.admitted(root, entries)
        self.assertEqual(sum("operands by the reviewed entry" in line for line in report.splitlines()), 2)
        self.assertTrue(self.replays(report, root))

    def test_a_callee_site_beside_a_reviewed_one(self):
        root = self.fixture("callee_site", source("value / (int)phase"), (("func_08000400", division.UMOD_CALLEE),))
        entries = self.reviewed(root)
        report = self.admitted(root, entries)
        for text in ("operands not constrained", "operands by the reviewed entry", "divisor 10 "):
            self.assertEqual(sum(text in line for line in callee_sites.lines(report)), 1, text)
        self.assertTrue(self.replays(report, root))
        # An entry of the callee says nothing here: it neither helps nor changes the report.
        other = dict(entries, **{"0x08000400": entries["0x08000200"]})
        self.assertEqual(self.admitted(root, other), report)
        self.store(root, {"0x08000400": entries["0x08000200"]})
        self.assertIn("is admitted, with identical bytes, if a reviewed entry", self.refused(root))

    def test_an_owner_with_function_literals_takes_an_entry(self):
        import test_division_function_literal_host as literals
        root = self.fixture("literals", literals.VARIABLE, literals.CALLEES)
        report = self.admitted(root, self.reviewed(root))
        self.assertIn("operands by the reviewed entry", report)
        self.assertTrue(self.replays(report, root))

    def test_forged_and_outdated_reports_fail_replay(self):
        root = self.fixture("forged", source("value / (int)phase"))
        entries = self.reviewed(root)
        report = self.admitted(root, entries)
        self.assertTrue(self.replays(report, root))
        lines = report.splitlines(keepends=True)
        at = [place for place, line in enumerate(lines) if line.startswith(premise.FIELD)]
        for name, forged in (
                ("v1", report.replace(premise.SCHEMA, leaf.DIVISION_SUMMARY_SCHEMA)),
                ("v2", report.replace(premise.SCHEMA, leaf.OPEN_SUMMARY_SCHEMA)),
                ("no claim line", "".join(lines[:at[0]] + lines[at[0] + 1:])),
                ("no entry line", "".join(lines[:at[1]] + lines[at[1] + 1:])),
                ("no line of the rule", "".join(line for line in lines if not line.startswith(premise.FIELD))),
                ("a weaker claim", report.replace("the divisor is not 0 and the division", "the division")),
                ("another reason", report.replace("never 0: fixture", "always 5: fixture"))):
            with self.subTest(name):
                self.assertNotEqual(forged, report)
                self.assertFalse(self.replays(forged, root))
        changed = copy.deepcopy(entries)
        changed["0x08000200"]["review"] += " More."
        for name, held, replays in (
                ("another function's entry", dict(entries, **{"0x08000300": entries["0x08000200"]}), True),
                ("an edited entry", changed, False), ("an entry moved away", {"0x08000300": entries["0x08000200"]}, False),
                ("an empty file", {}, False)):
            with self.subTest(name):
                self.store(root, held)
                self.assertEqual(self.replays(report, root), replays)
                if replays:
                    self.assertEqual(base.run(root, "--check-report")[0], 0)
        (root / premise.PREMISES_PATH).unlink()
        self.assertFalse(self.replays(report, root))
        self.store(root, entries)
        with patch.object(premise.POLICY, "enabled", False):
            self.assertFalse(self.replays(report, root))
        self.assertTrue(self.replays(report, root))

    def test_an_admitted_function_never_reads_an_entry(self):
        root = self.fixture("unread", source("value / 7"))
        code, output, report = base.run(root)
        self.assertEqual(code, 0, output)
        self.store(root, "{")
        self.assertEqual(base.run(root)[2], report)
        self.assertTrue(self.replays(report, root))

    def test_status_finds_an_entry_its_report_does_not_state(self):
        root = self.fixture("status", source("value / (int)phase"))
        self.assertEqual(premise.status_problems(root), [])
        entries = self.reviewed(root)
        report = self.admitted(root, entries)
        self.assertEqual(premise.status_problems(root), [])
        self.store(root, {"0x08000200": dict(entries["0x08000200"], review="other")})
        problem, = premise.status_problems(root)
        self.assertTrue(problem.startswith("0x08000200: the entry in config/division_premises.json"))
        self.store(root, {**entries, "0x08000300": entries["0x08000200"]})
        problem, = premise.status_problems(root)
        self.assertTrue(problem.startswith("0x08000300: "))
        self.store(root, "{")
        self.assertIn("division premise: Expecting property name", premise.status_problems(root)[0])
        self.store(root, entries)
        import status
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            self.assertFalse([line for line in status.collect(str(root), False, quiet=True)[4] if "division_" in line])
            (root / "docs/match/08000200.md").write_text(report.replace("fixture.", "other."))
            self.store(root, {"0x08000200": changed_review(entries)})
            self.assertTrue([line for line in status.collect(str(root), False, quiet=True)[4] if "division_" in line])

    def test_no_reviewed_row_rests_on_such_a_division(self):
        class Proof:
            runtime_summaries, stack_index_retry, callee_index_retries, store_bounds = None, None, set(), None

        with leaf.activated():
            summary = leaf.summaries(b"", b"[]", b"[]")
        summary.sites[A + 4] = leaf.ADDRESS
        row = {json.dumps({"expression": "(u32)(3 & ret(0x08000230))"})}
        for kind, refused in ((leaf.REMAINDER_KINDS[1], False), (premise.PROVED_DIVISOR, True),
                              (premise.REVIEWED, True), (leaf.UNCONSTRAINED, True)):
            for held, value in (("callee_index_retries", row), ("store_bounds", object())):
                with self.subTest(kind, held=held):
                    summary.records[A + 4] = [A, 4, kind]
                    proof = Proof()
                    summary.check_rows(proof)
                    setattr(proof, held, value)
                    if refused:
                        with self.assertRaisesRegex(ValueError, "beside a division without a numeric operand record"):
                            summary.check_rows(proof)
                    else:
                        summary.check_rows(proof)

    def test_no_reviewed_store_bound_beside_a_reviewed_divisor(self):
        import test_store_bound_premises as store_bounds
        for owner, text in (
                ("plain", store_bounds.PLAIN_C.replace("entries[0] + ", "100u % (unsigned int)unit + ")),
                ("table", store_bounds.SWITCH_C.replace("entries[1] + 3", "entries[1] + 100u % (unsigned int)unit"))):
            with self.subTest(owner):
                root = self.fixture(f"bound_{owner}", text, (("func_08000400", store_bounds.NATIVE_LOOP),
                                                             ("func_08000500", store_bounds.QUERY)))
                site = CALLEES + (root / "baserom.bin").read_bytes()[0x400:0x500].index(bytes.fromhex("3480"))
                (root / store_bounds.store_bound.PREMISES_PATH).write_text(json.dumps({"0x08000200": {
                    "review": "fixture: at most two", "rows": [
                        {"callee": "0x08000400", "site": f"0x{site:08X}", "bound": 2}]}}))
                # No reason is asked for, since none would admit the owner; one that is there does not help.
                self.assertEqual(self.refused(root), self.refused(root, policy=False))
                rom = (root / "baserom.bin").read_bytes()
                sites = [place for place in range(A, CALLEES, 2)
                         if leaf.direct_call(rom, place, leaf.ENTRIES["__umodsi3"])]
                self.store(root, {"0x08000200": dict(
                    review="The divisor is never 0: fixture.", rests_on=[self.function_range(root)],
                    rows=[dict(site=f"0x{place:08X}", expression=f"R1@0x{place:08X}", claim=BOTH[:1])
                          for place in sites])})
                self.assertIn("a reviewed store bound does not stand beside a division", self.refused(root))

    def test_a_reviewed_record_is_no_evidence_outside_its_run(self):
        with leaf.activated(True):
            summary = leaf.summaries(b"", b"[]", b"[]")
            summary.sites[A + 4] = leaf.ADDRESS
            summary.records[A + 4] = [A, 4, premise.REVIEWED, *BOTH]
            with self.assertRaisesRegex(ValueError, "a reviewed divisor requires the entry run"):
                summary.evidence()


def changed_review(entries):
    return dict(entries["0x08000200"], review="A later text.")


if __name__ == "__main__":
    unittest.main()
