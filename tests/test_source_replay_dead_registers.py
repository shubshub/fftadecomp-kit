"""The source replay of a stack-argument buffer report walks with the dead-register call rule, as issuance does.

A report in the frame-buffer schema (`elf-symbol-thumb-frame-buffer-calls-v2`) is replayed twice:
buffer_report_matches recomputes its buffer proof, lines and fingerprint, and
legacy_report_control_flow recompiles the source and walks the fresh bytes again
(function_thunk_profile.verify_source, through legacy_absence).  match.py issues with the dead-register
call rule (dead_register.DeadStackRegisters), and so does buffer_report_matches; the source replay built
its proof without it, so a report whose walk needed the rule was refused by its own replay.  A reviewed
call-via row (call_via_premise_profile) made two walks reach such a call for the first time
(0x0805F6EC and 0x08066C28 through the callback's callee 0x0802995C); the gap needs no row.

The fixture is the 0x08005C04 shape on the agbcc owner of test_call_via_premises: the owner hands a
sender a heap task and its own frame message; the sender calls the task's word 0 through
`_call_via_r3`, and the reviewed row names the callback.  The callback stores to the message and calls a
helper with the message still in R1; the helper overwrites R1 before reading it and then dispatches
through `mov pc, r0`, which no walk can follow, so only the dead-register rule admits the call.
"""
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import match
import call_via_premise_profile as premise

try:
    from test_data_buffer_calls import A, build as data_buffer_tree, run as run_match, tools_present
    from test_call_via_targets import index_thunks
    from test_call_via_premises import OWNER_C, NATIVE_SENDER, REVIEW, _bl_to
    import match_evidence as evidence
    import function_thunk_profile as function_thunk
    import status
except ImportError:            # pragma: no cover - the sibling fixtures are part of the suite
    tools_present = lambda: False

BASE = match.ROM_BASE
R3 = match.RUNTIME_HELPERS["_call_via_r3"]
DEAD = "* buffer dead register:"
# The callback: a store to the message, then a call with the message still in R1.
CALLBACK = "push {lr}\nmovs r2, #1\nstrh r2, [r1]\nbl func_08000600\npop {r0}\nbx r0"
# The helper: R1 overwritten at its entry, then a dispatch no walk follows (0x0802995C's `mov pc, r0`).
HELPER = "movs r1, #0\nmov pc, r0"
# The same helper reading R1 first: issuance refuses it, and so must the replay.
READS_FIRST = "adds r2, r1, #0\nmovs r1, #0\nmov pc, r0"
# A leaf callback: the walk needs no dead-register call.
LEAF = "movs r2, #1\nstrh r2, [r1]\nbx lr"
# The owner calling the helper directly, with no call-via call and no row; the leaf it calls first is
# the walk's inspected buffer call (an alias-free call alone is no buffer evidence).
DIRECT_C = """typedef unsigned short u16;
extern void func_08000400(u16 *message);
extern void func_08000500(void *task, u16 *message);
void func_08000200(void *task)
{
    u16 message[4];

    func_08000400(message);
    func_08000500(task, message);
}
"""
DIRECT_LEAF = "movs r1, #1\nstrh r1, [r0]\nbx lr"


def issue(directory, source, callees, row=True):
    """(root, exit status, output, report) for the owner over ``callees``, with the reviewed row for the
    sender's call-via site when ``row``."""
    root = index_thunks(data_buffer_tree(Path(directory) / "tree", source, callees, large=True))
    if row:
        rom = (root / "baserom.bin").read_bytes()
        call = _bl_to(rom, A, 0x40, 0x08000400)
        site = _bl_to(rom, 0x08000400, 0x20, R3)
        entry = {f"0x{A:08X}": {"review": REVIEW, "rows": [{
            "call": f"0x{call:08X}", "function": "0x08000400", "site": f"0x{site:08X}", "register": "r3",
            "object": "r0", "offset": 0, "target": "0x08000501"}]}}
        (root / "config/call_via_premises.json").write_text(json.dumps(entry))
    code, output, text = run_match(root)
    return root, code, output, text


def without(text, prefix):
    return "".join(line + "\n" for line in text.splitlines() if not line.startswith(prefix))


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class SourceReplayDeadRegisterTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="source_replay_dead_", dir=scratch)
        cls.base = Path(cls.temporary.name)
        cls.root, cls.code, cls.output, cls.text = issue(
            cls.base / "callvia", OWNER_C,
            [("func_08000400", NATIVE_SENDER), ("func_08000500", CALLBACK), ("func_08000600", HELPER)])
        cls.config = (cls.root / "config/call_via_premises.json").read_bytes()

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def setUp(self):
        self.enterContext(patch.dict(os.environ, FFTA_ROM=str(self.root / "baserom.bin")))
        self.addCleanup((self.root / "config/call_via_premises.json").write_bytes, self.config)

    def replays(self, text, root=None):
        return evidence.report_matches(text, root or self.root, A)

    # The issued report -------------------------------------------------------------------------

    def test_the_report_states_the_row_and_the_dead_register_call(self):
        self.assertEqual(self.code, 0, self.output[-2000:])
        lines = self.text.splitlines()
        self.assertIn(f"* verification: `{evidence.STACK_BUFFER_SCHEMA}`", lines)
        rows = [line for line in lines if line.startswith(premise.FIELD + ":")]
        self.assertEqual(len(rows), 1, self.text)
        self.assertIn(f"entered from 0x{_bl_to((self.root / 'baserom.bin').read_bytes(), A, 0x40, 0x08000400):08X}"
                      f" in 0x{A:08X}", rows[0])
        dead = [line for line in lines if line.startswith(DEAD)]
        self.assertEqual(len(dead), 1, self.text)
        self.assertIn("to 0x08000600 passes r1=", dead[0])

    def test_status_verify_and_the_replay_accept_the_issued_report(self):
        # match.py --write, then the replay of the report it wrote; before the fix the source replay's
        # walk stopped at the helper (`buffer callee 0x08000400: buffer callee 0x08000500: buffer callee
        # 0x08000600: unresolved program-counter write`).
        result = status.collect(str(self.root), True, write_reports=True)
        self.assertEqual((result[1], result[4]), (1, []))
        self.assertEqual((self.root / f"docs/match/{A:08X}.md").read_text(), self.text)
        self.assertTrue(self.replays(self.text), evidence.REPORT_REFUSAL.get())

    def test_the_source_replay_walks_with_the_rule(self):
        rom = (self.root / "baserom.bin").read_bytes()
        data = bytes.fromhex(next(line for line in self.text.splitlines()
                                  if line.startswith("* compiled : "))[len("* compiled : `"):-1])
        mapping = evidence.mapping_snapshot(self.root)
        self.assertTrue(function_thunk.legacy_absence(self.root, A, data, rom, mapping, buffer_stack_arguments=True))
        # The version-1 replay has no stack arguments, so it has no dead-register rule: it refuses at the
        # sender's call-via call, before the callback.
        with self.assertRaisesRegex(ValueError, "buffer callee 0x08000400: "):
            function_thunk.legacy_absence(self.root, A, data, rom, mapping, buffer_stack_arguments=False)

    # Refusals ----------------------------------------------------------------------------------

    def test_a_report_without_the_row_line_is_refused(self):
        self.assertFalse(self.replays(without(self.text, premise.FIELD)))

    def test_a_report_with_an_edited_row_line_is_refused(self):
        (line,) = [line for line in self.text.splitlines() if line.startswith(premise.FIELD + ":")]
        for edited in (line.replace("reviewed as 0x08000501", "reviewed as 0x08000601"),
                       line.replace(REVIEW, REVIEW + " Changed.")):
            with self.subTest(edited=edited[:120]):
                self.assertNotEqual(edited, line)
                self.assertFalse(self.replays(self.text.replace(line, edited)))

    def test_a_report_whose_row_left_the_config_is_refused(self):
        entry = json.loads(self.config)
        entry[f"0x{A:08X}"]["review"] = REVIEW + " Changed."
        for config in (b"{}", json.dumps(entry).encode()):
            with self.subTest(config=config[:40]):
                (self.root / "config/call_via_premises.json").write_bytes(config)
                self.assertFalse(self.replays(self.text))
        (self.root / "config/call_via_premises.json").unlink()
        self.assertFalse(self.replays(self.text))

    def test_a_report_without_the_dead_register_line_is_refused(self):
        self.assertFalse(self.replays(without(self.text, DEAD)))

    def test_a_helper_that_reads_the_message_is_refused_at_issuance_and_in_replay(self):
        directory = self.base / "reads"
        root, code, output, text = issue(directory, OWNER_C, [
            ("func_08000400", NATIVE_SENDER), ("func_08000500", CALLBACK), ("func_08000600", READS_FIRST)])
        self.assertNotEqual(code, 0, output[-2000:])
        self.assertIsNone(text)
        # The owner's bytes are the good report's; the source replay's walk refuses at the helper.
        rom = (root / "baserom.bin").read_bytes()
        data = bytes.fromhex(next(line for line in self.text.splitlines()
                                  if line.startswith("* compiled : "))[len("* compiled : `"):-1])
        self.assertEqual(rom[A - BASE:A - BASE + len(data)], data)
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")), \
                self.assertRaisesRegex(ValueError, "buffer callee 0x08000400: buffer callee 0x08000500: "
                                                   "buffer callee 0x08000600: "):
            function_thunk.legacy_absence(root, A, data, rom, evidence.mapping_snapshot(root),
                                          buffer_stack_arguments=True)

    # Reports the rule does not change ------------------------------------------------------------

    def test_a_dead_register_call_without_a_row_replays(self):
        root, code, output, text = issue(self.base / "direct", DIRECT_C,
                                         [("func_08000400", DIRECT_LEAF), ("func_08000500", HELPER)], row=False)
        self.assertEqual(code, 0, output[-2000:])
        lines = text.splitlines()
        self.assertIn(f"* verification: `{evidence.STACK_BUFFER_SCHEMA}`", lines)
        self.assertFalse(any(line.startswith(premise.FIELD) for line in lines))
        dead = [line for line in lines if line.startswith(DEAD)]
        self.assertEqual(len(dead), 1, text)
        self.assertIn("to 0x08000500 passes r1=", dead[0])
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            self.assertTrue(evidence.report_matches(text, root, A), evidence.REPORT_REFUSAL.get())

    def test_a_report_without_a_dead_register_call_replays(self):
        root, code, output, text = issue(self.base / "leaf", OWNER_C,
                                         [("func_08000400", NATIVE_SENDER), ("func_08000500", LEAF)])
        self.assertEqual(code, 0, output[-2000:])
        lines = text.splitlines()
        self.assertEqual(len([line for line in lines if line.startswith(premise.FIELD + ":")]), 1, text)
        self.assertFalse(any(line.startswith(DEAD) for line in lines))
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            self.assertTrue(evidence.report_matches(text, root, A), evidence.REPORT_REFUSAL.get())


if __name__ == "__main__":
    unittest.main()
