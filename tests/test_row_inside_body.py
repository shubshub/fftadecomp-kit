"""Index rows that start inside a verified function, and rows that end before their function does.

A false row at the tail of a real function can have a plausible source of its own: here the function's last
two instructions are the whole of `return 1;`.  Both sources are byte-identical, so only the index can say that
the bytes are one function (status.rows_inside_bodies)."""

import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / "tools"
sys.path.insert(0, str(TOOLS))
import status

OUTER, INNER = 0x08000000, 0x08000004
OUTER_SOURCE = ("typedef unsigned int u32;\n\nu32 func_08000000(u32 *cells, u32 value)\n{\n"
                "    cells[0] = value;\n    cells[1] = value;\n    return 1;\n}\n")
INNER_SOURCE = "typedef unsigned int u32;\n\nu32 func_08000004(void)\n{\n    return 1;\n}\n"
# str r1, [r0]; str r1, [r0, #4]; movs r0, #1; bx lr; then the function after it, a bx lr and its padding
ROM = bytes.fromhex("0160416001207047" "70470000")


def scratch(test, prefix):
    parent = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
    parent.mkdir(parents=True, exist_ok=True)
    directory = tempfile.TemporaryDirectory(prefix=prefix, dir=parent)
    test.addCleanup(directory.cleanup)
    root = Path(directory.name)
    for name in ("config", "symbols", "src", "include", "docs/match"):
        (root / name).mkdir(parents=True)
    return root


def write_index(root, rows):
    """rows: (start, end, instructions)"""
    (root / "config/functions.json").write_text(json.dumps(
        [{"rom": f"0x{start:08X}", "end": f"0x{end:08X}", "mode": "thumb", "instrs": count, "kind": "return"}
         for start, end, count in rows]))
    (root / "symbols/functions.txt").write_text(
        "".join(f"{start:08X} {end:08X} {end - start} {count} return\n" for start, end, count in rows))


def inside(row, start, end):
    return (f"{row:08X}: the index row starts inside the verified body of {start:08X} "
            f"(0x{start:08X}..0x{end:08X})")


class CompiledRows(unittest.TestCase):
    """the real compiler, match.py and status.py on a ROM of three functions' bytes"""

    def setUp(self):
        self.root = scratch(self, "row_inside_body_")
        (self.root / "baserom.bin").write_bytes(ROM)
        (self.root / "src/08000000.c").write_text(OUTER_SOURCE)
        # An inherited FFTA_ROM would win over the fixture's own baserom.bin.
        self.enterContext(patch.dict(os.environ))
        os.environ.pop("FFTA_ROM", None)

    def match(self, address):
        return subprocess.run([sys.executable, str(TOOLS / "match.py"), "--root", str(self.root), f"0x{address:08X}"],
                              capture_output=True, text=True)

    def matched(self, address):
        result = self.match(address)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("\nverdict MATCH - byte identical\n", result.stdout)
        return result.stdout

    def test_a_false_row_with_a_matching_source_is_refused_and_not_counted(self):
        write_index(self.root, [(OUTER, OUTER + 8, 4), (INNER, INNER + 4, 2)])
        (self.root / "src/08000004.c").write_text(INNER_SOURCE)
        self.matched(OUTER)
        self.matched(INNER)
        for verify in (True, False):
            with self.subTest(verify=verify):
                self.assertEqual(status.collect(str(self.root), verify),
                                 (2, 1, 8, 8, [inside(INNER, OUTER, OUTER + 8)], 0, 0))

    def test_two_real_functions_side_by_side_are_both_counted(self):
        write_index(self.root, [(OUTER, OUTER + 8, 4), (OUTER + 8, OUTER + 10, 1)])
        (self.root / "src/08000008.c").write_text("void func_08000008(void)\n{\n}\n")
        self.matched(OUTER)
        self.matched(OUTER + 8)
        self.assertEqual(status.collect(str(self.root), True), (2, 2, 10, 10, [], 0, 0))

    def test_a_row_that_ends_early_is_named_and_the_whole_function_is_compared(self):
        write_index(self.root, [(OUTER, OUTER + 8, 4)])
        self.assertNotIn("index   ", self.matched(OUTER))
        full = (self.root / "docs/match/08000000.md").read_text()
        for short in (2, 4, 6):
            with self.subTest(short=short):
                write_index(self.root, [(OUTER, OUTER + 8 - short, 4 - short // 2)])
                self.assertIn(f"\nindex   the row ends {short} bytes early, at 0x{OUTER + 8 - short:08X}; "
                              "the compared function ends at 0x08000008\n", self.matched(OUTER))
                report = (self.root / "docs/match/08000000.md").read_text()
                self.assertIn("(8 bytes)", report)
                # Only the index digests follow the row; the line itself is not part of the report.
                digests = ("* mapping SHA-256:", "* function index SHA-256:")
                self.assertEqual([line for line in report.splitlines() if not line.startswith(digests)],
                                 [line for line in full.splitlines() if not line.startswith(digests)])

    def test_a_longer_symbol_that_differs_says_nothing_about_the_row(self):
        write_index(self.root, [(OUTER, OUTER + 6, 3)])
        (self.root / "baserom.bin").write_bytes(ROM[:4] + bytes.fromhex("0220") + ROM[6:])
        result = self.match(OUTER)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("\nbytes   DIFFER\n", result.stdout)
        self.assertNotIn("\nindex   ", result.stdout)

    def test_a_row_that_ends_late_is_still_refused(self):
        write_index(self.root, [(OUTER, OUTER + 10, 5)])
        result = self.match(OUTER)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("compiled symbol is shorter than the indexed span: 8 < 10", result.stderr)


class RowAccounting(unittest.TestCase):
    """status.collect over rows whose verified sizes the fixture chooses"""

    def setUp(self):
        self.root = scratch(self, "row_accounting_")
        rom = self.root / "fixture.rom"
        with rom.open("wb") as stream:
            stream.truncate(0x150100)
        self.enterContext(patch.object(status, "rom_path", return_value=str(rom)))
        self.sizes = {}
        self.enterContext(patch.object(status.subprocess, "run", side_effect=self.answer))

    def answer(self, command, **_):
        size = self.sizes[int(command[4], 16)]
        extent = "" if size is None else f"extent    {size} bytes (complete ELF symbol; closed CFG; no relocations)\n"
        return subprocess.CompletedProcess(command, 0, extent + "verdict MATCH - byte identical\n\n"
                                           "report  identical to the saved docs/match/fixture.md\n", "")

    def collect(self, rows, sizes, **kwargs):
        """rows: (start, end); sizes: the verified size of each address that has a source"""
        write_index(self.root, [(start, end, 1) for start, end in rows])
        self.sizes = sizes
        for address, size in sizes.items():
            (self.root / f"src/{address:08X}.c").write_text("void fixture(void) {}\n")
            (self.root / f"docs/match/{address:08X}.md").write_text(
                "fixture report\n" + ("" if size is None else f"* compiled : `{'00' * size}`\n"))
        with patch.object(status, "issued_report_pins", return_value=True):
            return status.collect(str(self.root), True, **kwargs)

    def test_every_row_inside_the_body_is_named_even_without_a_source(self):
        rows = [(0x08001000, 0x08001020), (0x08001002, 0x08001008), (0x0800101E, 0x08001020), (0x08001020, 0x08001030)]
        for jobs in (1, 4):
            with self.subTest(jobs=jobs):
                self.assertEqual(self.collect(rows, {0x08001000: 0x20, 0x08001020: 0x10}, jobs=jobs),
                                 (4, 2, 0x30, 0x30, [inside(0x08001002, 0x08001000, 0x08001020),
                                                     inside(0x0800101E, 0x08001000, 0x08001020)], 0, 0))

    def test_the_verified_size_decides_not_the_row(self):
        # The first row stops at its false neighbour; the compared function runs over it.
        rows = [(0x08001000, 0x08001008), (0x08001008, 0x08001010), (0x08001010, 0x08001018)]
        self.assertEqual(self.collect(rows, {0x08001000: 0x10, 0x08001008: 8, 0x08001010: 8}),
                         (3, 2, 0x18, 0x10, [inside(0x08001008, 0x08001000, 0x08001010)], 0, 0))

    def test_a_body_of_unknown_size_reaches_at_least_its_rows_end(self):
        rows = [(0x08001000, 0x08001010), (0x0800100C, 0x08001010), (0x08001010, 0x08001018)]
        self.assertEqual(self.collect(rows, {0x08001000: None}),
                         (3, 1, 0x18, 0x10, [inside(0x0800100C, 0x08001000, 0x08001010)], 0, 0))

    def test_rows_inside_a_function_without_a_verified_body_stay_accepted(self):
        # The two pairs of the game's index: labels inside hand-written library routines that other code calls.
        rows = [(0x08144594, 0x081448C4), (0x081448BE, 0x081448C0), (0x08144B2C, 0x08144D94), (0x08144D84, 0x08144D86)]
        self.assertEqual(self.collect(rows, {}), (4, 0, 0x598, 0, [], 0, 0))
        # A verified function inside an unverified row says that the outer row is provisional, not that it is false.
        self.assertEqual(self.collect(rows, {0x081448BE: 2}), (4, 1, 0x598, 2, [], 0, 0))

    def test_hand_written_assembly_may_have_an_entry_inside(self):
        rows = [(0x08144B2C, 0x08144D94), (0x08144D84, 0x08144D86)]
        size = 0x08144D94 - 0x08144B2C
        report = ("* hand-asm allow list: listed (fixture)\n\n**HAND-ASM (sanctioned) - byte identical, but the source "
                  f"is not code a developer would have written** - {size}/{size} bytes\n")
        (self.root / "docs/match").mkdir(exist_ok=True)
        with patch.object(status, "hand_asm_addresses", return_value={0x08144B2C}):
            write_index(self.root, [(start, end, 1) for start, end in rows])
            (self.root / "src/08144B2C.c").write_text("void fixture(void) {}\n")
            (self.root / "docs/match/08144B2C.md").write_text(report)
            self.assertEqual(status.collect(str(self.root), False), (2, 0, size, 0, [], 0, 0))

    def test_a_late_row_keeps_its_own_refusal(self):
        rows = [(0x0814FFF0, 0x0814FFF8), (0x08150000, 0x08150008)]
        self.assertEqual(self.collect(rows, {0x0814FFF0: 0x18, 0x08150000: 8}),
                         (1, 1, 8, 8, ["08150000: late function overlaps another verified body"], 0, 0))

    def test_the_command_fails_and_prints_the_row(self):
        rows = [(0x08001000, 0x08001010), (0x0800100C, 0x08001010)]
        self.collect(rows, {0x08001000: 0x10, 0x0800100C: 4})
        output = io.StringIO()
        with patch.object(status, "issued_report_pins", return_value=True), \
                patch.object(status, "badge_base_from_remote", return_value=None), \
                patch.object(sys, "argv", ["status.py", "--root", str(self.root), "--verify"]), \
                contextlib.redirect_stdout(output), contextlib.redirect_stderr(output):
            self.assertEqual(status.main(), 1)
        self.assertIn(inside(0x0800100C, 0x08001000, 0x08001010), output.getvalue())


if __name__ == "__main__":
    unittest.main(verbosity=2)
