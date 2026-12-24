"""The pinned copy helper's summary inside the division leaf retry (copy_helper_summary_profile, contract 8).

Each owner both copies with 0x081443FC and divides with a compiler runtime, so only the retry can prove it.  They
are compiled with the fixed agbcc over test_signed_remainder_leaf's tree, with the pinned helper added to its ROM and
both indexes, and run through match.py: issuance, --check-report and the replay CI makes.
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
sys.path.insert(0, str(ROOT / "tests"))
import copy_helper_summary_profile as copy_summary
import data_buffer_profile as data_buffer
import match
import match_evidence as evidence
import signed_remainder_leaf_profile as leaf
# Modules, not their classes: importing a TestCase class would make it run here again.
import test_data_buffer_calls as data_calls
import test_signed_remainder_leaf as base

HELPER = copy_summary.HELPER
SIZE = 98
EXCLUDED = "copy summary excludes word-provenance, callee-frame and other summary contexts"
DECLARATIONS = ("extern void func_08000400(u16 value, u16 *out);\n"
                "extern void func_08000500(void (*hook)(void));\n"
                "extern void func_08000600(void);\n"
                "extern void func_081443FC(void *destination, const void *source, u32 size);\n")
# A copy into the owner's local, a buffer call, typed data, `%` and the owner's own table.
TABLE = base.HEADER + DECLARATIONS + """u32 func_08000200(u32 value, u32 phase)
{
    u16 buffer[4];

    func_081443FC(buffer, data_02000000, 8);
    func_08000400(value, buffer);
    data_02000000[0] = buffer[3];
    switch (phase) {
    case 0:
        return buffer[1];
    case 1:
        return 7;
    case 2:
        return buffer[2] + 1;
    case 3:
        return value % 10;
    case 4:
        return 9;
    }
    return buffer[0];
}
"""
LITERAL = TABLE.replace("    data_02000000[0] =", "    func_08000500(func_08000600);\n    data_02000000[0] =")
# No table: a framed owner that copies, hands the local on and takes a signed remainder.
FRAME = base.HEADER + DECLARATIONS + """int func_08000200(u16 value, int number)
{
    u16 buffer[4];

    func_081443FC(buffer, data_02000000, 8);
    func_08000400(value, buffer);
    data_02000000[0] = buffer[3];
    return number % 41;
}
"""
# A callee whose own frame takes the copy, after a division; `%s` prepares the count.
COPY = (".thumb_set copy_helper, 0x081443FD\npush {r4, lr}\nsub sp, #8\nadds r4, r1, #0\n%s\nldr r1, =0x02000000\n"
        "mov r0, sp\nbl copy_helper\nldrh r0, [r0]\nadd sp, #8\n" + base.CALLEE_TAIL + "\n.ltorg")
AFTER = "movs r1, #9\nbl rt_modsi3\nmovs r2, #8"
ACROSS = "movs r2, #8\nmovs r1, #9\nbl rt_modsi3"
CALLEES = [("func_08000400", base.STORES), ("func_08000500", "bx lr"), ("func_08000600", "bx lr")]
SOURCES = {"table": (TABLE, CALLEES), "literal": (LITERAL, CALLEES), "frame": (FRAME, CALLEES),
           "callee": (FRAME, [("func_08000400", COPY % AFTER)]),
           "count across the division": (FRAME, [("func_08000400", COPY % ACROSS)])}


def add_helper(root, runtime):
    """The pinned helper at its own address in the tree's ROM and both indexes."""
    rom = bytearray((root / "baserom.bin").read_bytes())
    start = HELPER - match.ROM_BASE
    rom.extend(bytes(start + SIZE - len(rom)))
    rom[start:start + SIZE] = runtime[start:start + SIZE]
    (root / "baserom.bin").write_bytes(bytes(rom))
    rows = json.loads((root / "config/functions.json").read_text())
    rows.append(dict(rom=f"0x{HELPER:08X}", end=f"0x{HELPER + SIZE:08X}", mode="thumb", instrs=49))
    (root / "config/functions.json").write_text(json.dumps(rows))
    with open(root / "symbols/functions.txt", "a") as index:
        index.write(f"{HELPER:08X} {HELPER + SIZE:08X} {SIZE} 49 return\n")
    return root


@unittest.skipUnless(data_calls.tools_present(), "fixed compiler and ARM tools required")
class CopyBesideDivisionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        runtime = base.approved_rom()
        if runtime is None:
            raise unittest.SkipTest("FFTA_ROM must reference the approved ROM")
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="copy_beside_division_", dir=scratch)
        cls.roots = {name: add_helper(base.build(Path(cls.temporary.name) / name.replace(" ", "_"), source, callees,
                                                 runtime=runtime), runtime)
                     for name, (source, callees) in SOURCES.items()}
        cls.runs = {name: base.run(root) for name, root in cls.roots.items()}

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def replays(self, name, report):
        root = self.roots[name]
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            return evidence.report_matches(report, str(root), base.A)

    def admitted(self, name, schema):
        """The issued, repeated and replayed report's copy lines and division lines."""
        code, output, report = self.runs[name]
        self.assertEqual(code, 0, output)
        self.assertIn("verdict MATCH - byte identical", output)
        self.assertEqual(data_calls.verification(report), schema)
        self.assertTrue(self.replays(name, report))
        code, output, _ = base.run(self.roots[name], "--check-report", "--no-write")
        self.assertEqual(code, 0, output)
        self.assertIn("identical to the saved docs/match/08000200.md", output)
        lines = report.splitlines()
        copies = [line for line in lines if line.startswith("* buffer copy summary: ")]
        return report, copies, [line for line in lines if line.startswith((leaf.LINE, leaf.DIVISION_LINE))]

    def test_an_owner_with_a_table_copies_and_divides(self):
        for name, schema in (("table", data_buffer.SCHEMA), ("literal", data_buffer.FUNCTION_SCHEMA)):
            with self.subTest(owner=name):
                _, copies, divisions = self.admitted(name, schema)
                line, = copies
                self.assertRegex(line, r"0x081443FC at 0x080002[0-9A-F]{2}: count 8, destination sp\+\d+, "
                                       r"source external; returns r0=sp\+\d+; drops none; pointer words 0; ")
                self.assertEqual(len(divisions), 2)
                self.assertIn("__umodsi3: divisor 10 ", divisions[1])

    def test_a_framed_owner_without_a_table_copies_and_divides(self):
        _, copies, divisions = self.admitted("frame", data_buffer.SCHEMA)
        self.assertEqual((len(copies), len(divisions)), (1, 2))
        self.assertIn("divisor 41 ", divisions[1])

    def test_a_callee_copies_into_its_own_frame_after_a_division(self):
        _, copies, divisions = self.admitted("callee", data_buffer.SCHEMA)
        # The owner's copy, and the callee's into its own frame.
        self.assertEqual(sorted(line.split("0x081443FC at 0x")[1][:6] for line in copies), ["080002", "080004"])
        self.assertEqual(len(divisions), 3)

    def test_a_count_held_across_the_division_is_unknown(self):
        code, output, report = self.runs["count across the division"]
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertIn("buffer callee 0x081443FC: copy summary count must be an exact constant from 1 to 256", output)

    def test_without_the_retrys_own_class_the_summary_refuses_as_before(self):
        report, _, _ = self.admitted("table", data_buffer.SCHEMA)
        real = copy_summary.CopySummaries.call

        def refusing(summaries, proof, *args, **kwargs):
            if proof.runtime_summaries is not None:
                raise ValueError(f"buffer callee 0x{HELPER:08X}: {EXCLUDED}")
            return real(summaries, proof, *args, **kwargs)
        with patch.object(copy_summary.CopySummaries, "call", refusing):
            self.assertFalse(self.replays("table", report))
            code, _ = base.cli(self.roots["table"])
            self.assertIn(EXCLUDED, str(code))


if __name__ == "__main__":
    unittest.main()
