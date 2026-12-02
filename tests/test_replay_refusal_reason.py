"""A report replay that refuses keeps its reason, and status.py says the refusal is the replay's.

legacy_report_control_flow and buffer_report_matches catch every exception their replay raises and
return False.  Each records why in match_evidence.REPORT_REFUSAL, which every report_matches call
clears first.  status.py --verify replays the report match.py has just called a MATCH; when that
replay refuses, the problem names the replay and its reason instead of "DOES NOT MATCH", which reads
as a byte verdict.  Every result is unchanged: the replays still return False.

The reason is printed as one line (status.refusal_text), with no host temporary path, in every problem a
replay's refusal produces: the ten saved-profile replays before match.py runs, the replay after it, and
the replay of a run without --verify.

An address on the maintainer's hand-asm allow list has no replay: status.py runs match.py for it and
requires the sanctioned HAND-ASM verdict.  When match.py gives another verdict, or stops before one, the
problem says which, on one line; a crash gives its exception, and paths in the root or the kit are relative.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import match_evidence as evidence
import status

ADDRESS = 0x08000000
BODY = "0000000000007047"
REPORT = ("# synthetic status fixture\n"
          f"* verification: `{evidence.SCHEMA}`\n"
          f"* compiled : `{BODY}`\n"
          "**MATCH - byte identical** - 8/8 bytes\n")
MATCH = "extent    8 bytes (complete ELF symbol; synthetic mock; no relocations)\nverdict MATCH - byte identical\n"
NOT_MATCHING = "verdict NOT MATCHING - bytes differ\n"
REASON = "control-flow replay: ValueError: buffer callee 0x08000400: unresolved program-counter write"


class Tree:
    def __init__(self, test):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix="replay_refusal_", dir=scratch)
        test.addCleanup(directory.cleanup)
        self.path = Path(directory.name)
        for relative in ("config", "src", "docs/match"):
            (self.path / relative).mkdir(parents=True)
        (self.path / "config/functions.json").write_text(json.dumps([
            {"rom": f"0x{ADDRESS:08X}", "end": f"0x{ADDRESS + 8:08X}", "mode": "thumb"}]))
        (self.path / f"src/{ADDRESS:08X}.c").write_text("/* synthetic; never compiled */\n")
        (self.path / "baserom.bin").write_bytes(bytes.fromhex(BODY))
        test.enterContext(patch.dict(os.environ, {"FFTA_ROM": str(self.path / "baserom.bin")}))
        (self.path / f"docs/match/{ADDRESS:08X}.md").write_text(REPORT)


class ReplayReasonTests(unittest.TestCase):
    def setUp(self):
        self.root = Tree(self).path
        evidence.REPORT_REFUSAL.set(None)

    def test_the_control_flow_catch_all_records_why_it_refused(self):
        lines = [f"* compiled : `{BODY}`"] * 2
        self.assertIs(evidence.legacy_report_control_flow(lines, self.root, ADDRESS, evidence.SCHEMA), False)
        self.assertEqual(evidence.REPORT_REFUSAL.get(),
                         "control-flow replay: ValueError: missing or duplicate legacy body evidence")

    def test_the_buffer_catch_all_records_why_it_refused(self):
        missing = self.root / "absent.bin"
        lines = [f"* compiled : `{BODY}`", "* buffer proof SHA-256: `00`",
                 f"* buffer calls: {evidence.STACK_BUFFER_SUMMARY}"]
        with patch.dict(os.environ, {"FFTA_ROM": str(missing)}):
            self.assertIs(evidence.buffer_report_matches(lines, self.root, ADDRESS, b"[]", stack_arguments=True),
                          False)
        self.assertEqual(evidence.REPORT_REFUSAL.get(),
                         f"buffer replay: ValueError: FFTA_ROM does not name a ROM file: {missing}")

    def test_a_plain_check_records_nothing(self):
        # A refusal at a plain check is not an exception: no reason, and no earlier one survives.
        lines = [f"* compiled : `{BODY}`"]
        evidence.REPORT_REFUSAL.set("an earlier call's reason")
        self.assertIs(evidence.report_matches("**MATCH - byte identical** - 9/8 bytes\n", self.root, ADDRESS),
                      False)
        self.assertIsNone(evidence.REPORT_REFUSAL.get())
        # Only report_matches clears the reason; a replay refusing at a plain check leaves it alone.
        evidence.REPORT_REFUSAL.set("an earlier call's reason")
        self.assertIs(evidence.buffer_report_matches(lines, self.root, ADDRESS, b"[]", stack_arguments=True),
                      False)
        self.assertEqual(evidence.REPORT_REFUSAL.get(), "an earlier call's reason")


try:
    from test_data_buffer_calls import A, build as data_buffer_tree, run as run_match, tools_present
except ImportError:            # pragma: no cover - the sibling fixtures are part of the suite
    tools_present = lambda: False

# An owner handing its own frame buffer to a leaf: a buffer schema, whose replay recompiles the source
# (legacy_report_control_flow, function_thunk_profile.legacy_absence).
OWNER_C = """typedef unsigned short u16;
extern void func_08000400(u16 *message);
void func_08000200(void)
{
    u16 message[4];

    func_08000400(message);
}
"""
LEAF = "movs r1, #1\nstrh r1, [r0]\nbx lr"


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class IssuedReportTests(unittest.TestCase):
    def test_report_matches_carries_the_reason_of_the_replay_it_ran(self):
        # An issued buffer report: its replay reaches legacy_report_control_flow's source replay.
        import function_thunk_profile as function_thunk
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="replay_refusal_issued_", dir=scratch) as directory:
            root = data_buffer_tree(Path(directory) / "tree", OWNER_C, [("func_08000400", LEAF)])
            code, output, text = run_match(root)
            self.assertEqual(code, 0, output[-2000:])
            (schema,) = [line for line in text.splitlines() if line.startswith("* verification: ")]
            self.assertIn(schema, [f"* verification: `{name}`"
                                   for name in (evidence.BUFFER_SCHEMA, evidence.STACK_BUFFER_SCHEMA)])
            with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
                evidence.REPORT_REFUSAL.set("an earlier report's reason")
                self.assertTrue(evidence.report_matches(text, root, A))
                self.assertIsNone(evidence.REPORT_REFUSAL.get())
                with patch.object(function_thunk, "legacy_absence",
                                  side_effect=ValueError("buffer callee 0x08000400: unresolved program-counter write")):
                    self.assertFalse(evidence.report_matches(text, root, A))
                self.assertEqual(evidence.REPORT_REFUSAL.get(), REASON)


class StatusReasonTests(unittest.TestCase):
    """status.py --verify with match.py and the replay mocked: only the problem text is under test."""

    def setUp(self):
        self.root = Tree(self).path

    def collect(self, output, replay, *, write_reports=False):
        with patch.object(status.subprocess, "run", return_value=subprocess.CompletedProcess([], 0, output, "")), \
                patch.object(status, "report_matches", side_effect=replay) as replayed:
            result = status.collect(str(self.root), True, write_reports=write_reports)
        return result[4], replayed.call_count

    @staticmethod
    def refusing(reason):
        def replay(*args):
            if reason is not None:
                evidence.REPORT_REFUSAL.set(reason)
            return False
        return replay

    def test_a_refused_replay_of_a_match_names_the_replay_and_its_reason(self):
        for write_reports in (False, True):
            with self.subTest(write_reports=write_reports):
                problems, calls = self.collect(MATCH, self.refusing(REASON), write_reports=write_reports)
                self.assertEqual(problems, [f"{ADDRESS:08X}: match.py says MATCH, but the replay refuses the report "
                                            f"({REASON})"])
                self.assertEqual(calls, 1)

    def test_a_refusal_without_a_reason_says_so_and_never_shows_an_earlier_one(self):
        evidence.REPORT_REFUSAL.set("an earlier report's reason")
        problems, _ = self.collect(MATCH, self.refusing(None), write_reports=True)
        self.assertEqual(problems, [f"{ADDRESS:08X}: match.py says MATCH, but the replay refuses the report "
                                    "(no reason recorded)"])

    def test_bytes_that_differ_still_do_not_match(self):
        evidence.REPORT_REFUSAL.set(REASON)
        for write_reports in (False, True):
            with self.subTest(write_reports=write_reports):
                problems, calls = self.collect(NOT_MATCHING, self.refusing(REASON), write_reports=write_reports)
                self.assertEqual(problems, [f"{ADDRESS:08X}: DOES NOT MATCH"])
                self.assertEqual(calls, 0)

    def test_an_accepted_replay_counts(self):
        evidence.REPORT_REFUSAL.set(REASON)
        problems, calls = self.collect(MATCH, lambda *args: True, write_reports=True)
        self.assertEqual((problems, calls), ([], 1))


# A reason as a compile failure prints it: several lines, and a path in a run's temporary workspace.
TEMP_REASON = ("control-flow replay: RuntimeError: cc1 failed:\n"
               f"{tempfile.gettempdir()}/ffta_thunk_replay_abc/src/x.c:3: error\n\tnext line")
TEMP_LINE = "control-flow replay: RuntimeError: cc1 failed: <tmp>/src/x.c:3: error next line"
KINDS = (("u16_switch", "u16 scalar switch"), ("typed_outgoing", "typed outgoing switch"),
         ("unsigned_runtime", "unsigned divmod"), ("addressed_runtime", "addressed signed runtime"),
         ("signed_runtime", "signed divmod"), ("unsigned_quotient_frame", "framed unsigned quotient"),
         ("quotient_frame", "framed signed quotient"), ("owner", "complete-owner"),
         ("target_remainder", "target-state remainder"), ("thunk", "function-thunk"))


def selectors(selected):
    """saved_selectors' namespace with only the named profile selected"""
    return SimpleNamespace(arguments=[], **{flag: flag == selected for flag, _ in KINDS})


class ReasonTextTests(unittest.TestCase):
    def test_whitespace_and_line_breaks_become_one_space(self):
        self.assertEqual(status.refusal_text("buffer replay:\r\n  ValueError:\tno\n\nproof "),
                         "buffer replay: ValueError: no proof")

    def test_a_temporary_workspace_loses_its_host_directories(self):
        for root in sorted({tempfile.gettempdir(), "/tmp", "/var/tmp"}):
            with self.subTest(root=root):
                self.assertEqual(status.refusal_text(f"cc1 failed: {root}/ffta_x_1a2b/src/x.c:3: error"),
                                 "cc1 failed: <tmp>/src/x.c:3: error")
                self.assertEqual(status.refusal_text(f"cannot open '{root}/w_9'"), "cannot open '<tmp>'")

    def test_other_paths_and_texts_are_kept(self):
        for text in ("/home/u/tmp/ffta_x/src/x.c:3: error", "/tmpfoo/bar", "a /tmp", REASON,
                     "buffer callee 0x0802995C: unresolved program-counter write"):
            with self.subTest(text=text):
                self.assertEqual(status.refusal_text(text), text)


class StatusReasonLineTests(unittest.TestCase):
    """Every problem a replay refusal gives carries its reason as one line (the needs-attention block)."""

    def setUp(self):
        self.root = Tree(self).path
        evidence.REPORT_REFUSAL.set(None)

    def collect(self, replay, *, verify=True, output=MATCH, selected=None, write_reports=True):
        patches = [patch.object(status.subprocess, "run",
                                return_value=subprocess.CompletedProcess([], 0, output, "")),
                   patch.object(status, "report_matches", side_effect=replay)]
        if selected is not None:
            patches.append(patch.object(status, "saved_selectors", return_value=selectors(selected)))
        for active in patches:
            self.enterContext(active)
        return status.collect(str(self.root), verify, write_reports=write_reports)

    def test_a_multi_line_reason_is_one_line_in_the_status_block(self):
        result = self.collect(StatusReasonTests.refusing(TEMP_REASON))
        line = f"{ADDRESS:08X}: match.py says MATCH, but the replay refuses the report ({TEMP_LINE})"
        self.assertEqual(result[4], [line])
        block, _, _ = status.render(*result[:5])
        lines = block.splitlines()
        start = lines.index("needs attention:")
        self.assertEqual(lines[start + 1:start + 3], [f"  {line}", "```"])
        self.assertNotIn(tempfile.gettempdir() + "/", block)
        self.assertNotIn("ffta_thunk_replay_abc", block)

    def test_each_saved_profile_refusal_carries_the_reason(self):
        for flag, kind in KINDS:
            for reason, shown in ((REASON, f" ({REASON})"), (TEMP_REASON, f" ({TEMP_LINE})"), (None, "")):
                with self.subTest(kind=kind, reason=reason), \
                        patch.object(status.subprocess, "run") as invocation, \
                        patch.object(status, "report_matches",
                                     side_effect=StatusReasonTests.refusing(reason)) as replayed, \
                        patch.object(status, "saved_selectors", return_value=selectors(flag)):
                    evidence.REPORT_REFUSAL.set("an earlier report's reason")
                    result = status.collect(str(self.root), True, write_reports=True)
                    self.assertEqual(result[4], [f"{ADDRESS:08X}: invalid saved {kind} report{shown}"])
                    self.assertEqual(replayed.call_count, 1)
                    invocation.assert_not_called()

    def test_a_reason_an_accepted_replay_left_never_reaches_the_next_replay(self):
        # The owner replay before match.py records a reason yet accepts (a later route admitted); the
        # replay after match.py refuses without one.
        answers = iter([("a route that did not admit", True), (None, False)])

        def replay(*args):
            reason, verdict = next(answers)
            if reason is not None:
                evidence.REPORT_REFUSAL.set(reason)
            return verdict
        result = self.collect(replay, selected="owner")
        self.assertEqual(result[4], [f"{ADDRESS:08X}: match.py says MATCH, but the replay refuses the report "
                                     "(no reason recorded)"])

    def test_the_check_without_verify_carries_the_reason(self):
        for reason, shown in ((REASON, f" ({REASON})"), (TEMP_REASON, f" ({TEMP_LINE})"), (None, "")):
            with self.subTest(reason=reason), \
                    patch.object(status, "report_matches", side_effect=StatusReasonTests.refusing(reason)) as replayed:
                evidence.REPORT_REFUSAL.set("an earlier report's reason")
                result = status.collect(str(self.root), False)
                self.assertEqual(result[4], [f"{ADDRESS:08X}: no current, source-bound MATCH report; "
                                             f"re-run match.py{shown}"])
                self.assertEqual(replayed.call_count, 1)

    def test_a_source_no_replay_ran_for_shows_no_reason(self):
        (self.root / f"docs/match/{ADDRESS:08X}.md").unlink()
        evidence.REPORT_REFUSAL.set("an earlier report's reason")
        with patch.object(status, "report_matches") as replayed:
            result = status.collect(str(self.root), False)
        self.assertEqual(result[4], [f"{ADDRESS:08X}: no match report in docs/match/",
                                     f"{ADDRESS:08X}: no current, source-bound MATCH report; re-run match.py"])
        replayed.assert_not_called()


SANCTIONED = ("HAND-ASM (sanctioned) - byte identical, but the source is not code a developer would "
              "have written")
LISTED_REPORT = REPORT.replace("**MATCH - byte identical**",
                               f"* hand-asm allow list: listed (synthetic)\n\n**{SANCTIONED}**")
LISTED_PROBLEM = "hand-asm source does not verify as sanctioned HAND-ASM; re-run match.py"


def crash(exception):
    """a traceback as Python prints it, with frames in this kit"""
    return (f'Traceback (most recent call last):\n  File "{ROOT}/tools/match.py", line 9, in <module>\n'
            f"    main()\n    ~~~~^^\n{exception}\n")


def list_address(test, root):
    """put ADDRESS on the allow list status.py, plausible.py and match.py read"""
    allow = root / "allow.json"
    allow.write_text(json.dumps({"entries": [{"address": f"0x{ADDRESS:08X}", "reason": "synthetic"}]}))
    test.enterContext(patch.dict(os.environ, {"FFTA_ASM_ALLOW": str(allow)}))


class ListedAddressTests(unittest.TestCase):
    """status.py's check of a listed address, with match.py mocked"""

    OTHER = ADDRESS + 8

    def setUp(self):
        self.root = Tree(self).path
        list_address(self, self.root)
        (self.root / f"docs/match/{ADDRESS:08X}.md").write_text(LISTED_REPORT)

    def collect(self, output, stderr="", code=1, *, write_reports=False, replay=None):
        self.progress = {}
        with patch.object(status.subprocess, "run", return_value=subprocess.CompletedProcess(
                [], code, output, stderr)), patch.object(status, "report_matches", side_effect=replay) as replayed:
            result = status.collect(str(self.root), True, write_reports=write_reports, progress=self.progress)
        return result, replayed.call_count

    def test_a_listed_address_that_does_not_verify_says_what_match_py_said(self):
        cases = (("another verdict", NOT_MATCHING, "", "verdict NOT MATCHING - bytes differ"),
                 ("plain C", MATCH, "", "verdict MATCH - byte identical"),
                 ("a verdict beside a warning", NOT_MATCHING, "a warning\n", "verdict NOT MATCHING - bytes differ"),
                 ("stopped before a verdict", "extent    8 bytes\n", TEMP_REASON + "\n", TEMP_LINE),
                 ("a crash", "extent    8 bytes\n", crash("OSError: no\n  indented\nmap"), "OSError: no map"),
                 ("a chained crash", "", crash("KeyError: 'rom'") + "\nDuring handling of the above exception, "
                  "another exception occurred:\n\n" + crash("ValueError: bad row"), "ValueError: bad row"),
                 ("a path in the root", "", f"cannot read {self.root}/symbols/functions.txt\n",
                  "cannot read symbols/functions.txt"),
                 ("a path in the kit", "", f"cannot read {ROOT}/tools/plausible.py\n", "cannot read tools/plausible.py"),
                 ("a crash that prints no exception", "", crash(""), "exit status 3"),
                 ("no text at all", "", "", "exit status 3"))
        for name, output, stderr, shown in cases:
            for write_reports in (False, True):
                with self.subTest(case=name, write_reports=write_reports):
                    evidence.REPORT_REFUSAL.set("an earlier report's reason")
                    result, replays = self.collect(output, stderr, 3, write_reports=write_reports)
                    self.assertEqual(result[4], [f"{ADDRESS:08X}: {LISTED_PROBLEM} ({shown})"])
                    self.assertEqual((result[1], result[3], replays), (0, 0, 0))
                    self.assertEqual(self.progress["hand_asm"], {"functions": 0, "bytes": 0})

    def test_a_listed_address_and_a_refused_replay_in_one_run_keep_their_own_texts(self):
        mapping = json.loads((self.root / "config/functions.json").read_text())
        mapping.append({"rom": f"0x{self.OTHER:08X}", "end": f"0x{self.OTHER + 8:08X}", "mode": "thumb"})
        (self.root / "config/functions.json").write_text(json.dumps(mapping))
        (self.root / f"src/{self.OTHER:08X}.c").write_text("/* synthetic; never compiled */\n")
        (self.root / f"docs/match/{self.OTHER:08X}.md").write_text(REPORT)
        refused = f"{self.OTHER:08X}: match.py says MATCH, but the replay refuses the report ({REASON})"
        output = f"{MATCH.splitlines()[0]}\nverdict {{}}\n"
        for verdict, listed in ((SANCTIONED, []),
                                ("MATCH - byte identical",
                                 [f"{ADDRESS:08X}: {LISTED_PROBLEM} (verdict MATCH - byte identical)"])):
            with self.subTest(verdict=verdict):
                def run(command, **_):
                    mine = command[command.index("--root") + 2] == f"{ADDRESS:08X}"
                    return subprocess.CompletedProcess(
                        command, 0, output.format(verdict if mine else "MATCH - byte identical"), "")
                progress = {}
                with patch.object(status.subprocess, "run", side_effect=run), \
                        patch.object(status, "report_matches", side_effect=StatusReasonTests.refusing(REASON)):
                    result = status.collect(str(self.root), True, progress=progress)
                self.assertCountEqual(result[4], [refused, *listed])
                self.assertEqual((result[1], result[3]), (0, 0))
                self.assertEqual(progress["hand_asm"]["functions"], 0 if listed else 1)


class ListedAddressEndToEndTests(unittest.TestCase):
    """the same check with the real match.py and compiler: an empty body is byte identical, not plausible"""

    IDENTICAL = f"void func_{ADDRESS:08X}(void)\n{{\n}}\n"

    def setUp(self):
        self.root = Tree(self).path
        for relative in ("include", "symbols"):
            (self.root / relative).mkdir()
        (self.root / "config/functions.json").write_text(json.dumps([
            {"rom": f"0x{ADDRESS:08X}", "end": f"0x{ADDRESS + 2:08X}", "mode": "thumb", "instrs": 1}]))
        (self.root / "symbols/functions.txt").write_text(f"{ADDRESS:08X} {ADDRESS + 2:08X} 2 1 return\n")
        (self.root / "baserom.bin").write_bytes(bytes.fromhex("70470000"))
        self.report = self.root / f"docs/match/{ADDRESS:08X}.md"
        self.report.unlink()
        list_address(self, self.root)

    def collect(self, source, *, write_reports):
        (self.root / f"src/{ADDRESS:08X}.c").write_text(source)
        self.progress = {}
        return status.collect(str(self.root), True, write_reports=write_reports, progress=self.progress)

    def test_a_listed_source_is_verified_published_and_never_counted(self):
        for write_reports in (True, False):
            with self.subTest(write_reports=write_reports):
                result = self.collect(self.IDENTICAL, write_reports=write_reports)
                self.assertEqual((result[1], result[3], result[4]), (0, 0, []))
                self.assertEqual(self.progress["hand_asm"], {"functions": 1, "bytes": 2})
                self.assertTrue(status.sanctioned_hand_asm_report(self.report.read_text()))
                self.assertIn("**Sanctioned hand-asm sources: 1 functions; 2 bytes.**",
                              status.render(*result[:5], progress=self.progress)[0])

    def test_a_listed_source_that_no_longer_verifies_carries_the_reason(self):
        self.assertEqual(self.collect(self.IDENTICAL, write_reports=True)[4], [])
        for write_reports in (False, True):
            with self.subTest(write_reports=write_reports):
                problems = self.collect(f"int func_{ADDRESS:08X}(void)\n{{\n    return 1;\n}}\n",
                                        write_reports=write_reports)[4]
                self.assertEqual(problems, [f"{ADDRESS:08X}: {LISTED_PROBLEM} (verdict NOT MATCHING - bytes differ)"])
                problems = self.collect("int broken(\n", write_reports=write_reports)[4]
                self.assertEqual(len(problems), 1)
                self.assertRegex(problems[0], rf"^{ADDRESS:08X}: {LISTED_PROBLEM} \(.*{ADDRESS:08X}\.c:.*\)$")
                self.assertNotIn(tempfile.gettempdir() + "/", problems[0])
                self.assertEqual(self.progress["hand_asm"], {"functions": 0, "bytes": 0})

    def test_a_crash_of_match_py_gives_its_exception_and_no_host_directory(self):
        (self.root / "symbols/functions.txt").unlink()
        result = self.collect(self.IDENTICAL, write_reports=True)
        self.assertEqual(result[4], [f"{ADDRESS:08X}: {LISTED_PROBLEM} (FileNotFoundError: [Errno 2] No such file or "
                                     "directory: 'symbols/functions.txt')"])
        block, _, _ = status.render(*result[:5], progress=self.progress)
        self.assertNotRegex(block.partition("needs attention:")[2], r"(?<![\w.<>-])/\w")


if __name__ == "__main__":
    unittest.main()
