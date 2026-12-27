"""tools/refine.py writes the count of instructions reached, never half the span."""
import contextlib
import io
import json
import os
from pathlib import Path
import struct
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import refine

BASE = 0x08000000
# address: (halfwords, end the index starts with, true end, instructions reached). Every body holds
# data between its instructions, so half its size is always a wrong count.
POOL = 0x08001000        # LDR R0, [PC]; BX LR; one pool word. A report proves its 8 bytes.
TABLE = 0x08001100       # a two-entry jump table behind one pool word. A report proves its 40 bytes.
CALLER = 0x08001200      # PUSH {LR}; BL LEAF; POP {R1}; BX R1: complete, and names an unindexed callee.
LEAF = 0x08001300        # LDR R0; B over one pool word; BX LR.
CUT = 0x08001400         # indexed only up to its BEQ.
FILL = 0x08001500        # indexed with the two zero bytes after its BX LR.
ARM = 0x08001600         # an ARM row whose report disagrees with the index.
LOOKS_CUT = 0x08001800   # its pool word ends in 0xD003, the halfword of a BEQ; other code follows.
ITSELF = 0x08001900      # PUSH {LR}; BL to its own entry; LDR R0; BL to its own entry again; POP; BX; one pool word.
OPEN = 0x08001700        # MOV PC, R1 with no table: the counter cannot follow it.
BODIES = {
    POOL: ([0x4800, 0x4770, 0x5678, 0x1234], POOL+4, POOL+8, 2),
    TABLE: ([0x2801, 0xD80F, 0x0080, 0x4902, 0x1840, 0x6800, 0x4687, 0x0000, 0x1114, 0x0800,
             0x111C, 0x0800, 0x1120, 0x0800, 0x2005, 0x4770, 0x2006, 0x4770, 0x2000, 0x4770],
            TABLE+0x24, TABLE+0x28, 13),
    CALLER: ([0xB500, 0xF000, 0xF87D, 0xBC02, 0x4708], CALLER+10, CALLER+10, 4),
    LEAF: ([0x4800, 0xE001, 0x5678, 0x1234, 0x4770], None, LEAF+10, 3),
    CUT: ([0x2800, 0xD003, 0x4800, 0xE001, 0x5678, 0x1234, 0x4770, 0xB500, 0xB500, 0xB500], CUT+4, CUT+14, 5),
    FILL: ([0x4800, 0xE001, 0x5678, 0x1234, 0x4770, 0x0000], FILL+12, FILL+10, 3),
    ARM: ([0x0000, 0xE1A0, 0xFF1E, 0xE12F, 0x4770, 0x0000], ARM+8, ARM+12, None),
    LOOKS_CUT: ([0x4800, 0x4770, 0x5678, 0xD003, 0xB500, 0xBD00], LOOKS_CUT+8, LOOKS_CUT+8, 2),
    ITSELF: ([0xB500, 0xF7FF, 0xFFFD, 0x4802, 0xF7FF, 0xFFFA, 0xBC02, 0x4708, 0x5678, 0x1234],
             ITSELF+16, ITSELF+20, 6),
    OPEN: ([0x2800, 0xD000, 0x468F, 0x4770], OPEN+6, OPEN+8, None),
}
REPORTED = (POOL, TABLE, ARM, OPEN, LOOKS_CUT, ITSELF)


class RefineCountTests(unittest.TestCase):
    def setUp(self):
        held = tempfile.TemporaryDirectory(dir=os.environ.get("FFTA_TEST_SCRATCH"))
        self.addCleanup(held.cleanup)
        self.root = Path(held.name)
        for name in ("config", "symbols", "docs/match"):
            (self.root / name).mkdir(parents=True)
        self.reports = self.root / "docs/match"

    def build(self, addresses, *, count=1, text_count=77):
        """An index over the chosen bodies; the text file's counts differ from the JSON file's."""
        rom = bytearray(0x6000)
        rows, lines = [], []
        for old in self.reports.iterdir():
            old.unlink()
        for a in sorted(addresses):
            words, end, true_end, _ = BODIES[a]
            rom[a-BASE:a-BASE+2*len(words)] = struct.pack(f"<{len(words)}H", *words)
            if end is not None:
                rows.append({"rom": f"0x{a:08X}", "end": f"0x{end:08X}", "mode": "arm" if a == ARM else "thumb",
                             "instrs": count, "kind": "call"})
                lines.append(f"{a:08X} {end:08X} {end-a:>5} {text_count:>3} call")
            if a in REPORTED:
                size = true_end-a
                (self.reports / f"{a:08X}.md").write_text(f"**MATCH - byte identical** - {size}/{size} bytes\n")
        (self.root / "rom.gba").write_bytes(rom)
        self.config, self.symbols = self.root / "config/functions.json", self.root / "symbols/functions.txt"
        self.config.write_text(json.dumps(rows, indent=2) + "\n")
        self.symbols.write_text("\n".join(lines) + "\n")

    def run_refine(self):
        out = io.StringIO()
        with mock.patch.dict(os.environ, FFTA_ROM=str(self.root / "rom.gba")), \
                mock.patch.object(sys, "argv", ["refine.py", str(self.root)]), contextlib.redirect_stdout(out):
            self.assertEqual(refine.main(), 0)
        rows = {int(row["rom"], 16): (int(row["end"], 16), row["instrs"]) for row in json.loads(self.config.read_text())}
        text = {int(p[0], 16): (int(p[1], 16), int(p[2]), int(p[3]))
                for p in map(str.split, self.symbols.read_text().splitlines())}
        return rows, text, out.getvalue()

    def test_every_pass_writes_the_instructions_reached(self):
        for bodies, summary in (((POOL,), "1 span(s) corrected"), ((TABLE,), "1 span(s) corrected"),
                                ((CUT,), "1 extended past"), ((FILL,), "1 trimmed"),
                                ((CALLER, LEAF), "1 callee/leaves added")):
            self.build(bodies)
            rows, text, out = self.run_refine()
            a = bodies[-1]
            _, _, end, count = BODIES[a]
            with self.subTest(address=hex(a)):
                self.assertNotEqual(count, (end-a)//2)
                self.assertEqual(rows[a], (end, count))
                self.assertEqual(text[a], (end, end-a, count))
                self.assertIn(summary, out)

    def test_a_function_that_calls_itself_is_counted_past_the_call(self):
        self.build((ITSELF, POOL))
        rows, text, _ = self.run_refine()
        _, _, end, count = BODIES[ITSELF]
        self.assertEqual((rows[ITSELF], text[ITSELF]), ((end, count), (end, end-ITSELF, count)))
        rom = (self.root / "rom.gba").read_bytes()
        funcs = json.loads(self.config.read_text())
        entry = next(row for row in funcs if row["rom"] == f"0x{ITSELF:08X}")
        self.assertEqual(refine.instruction_count(rom, funcs, entry), (count, None))
        # the counter itself, which the proofs use, still gives no answer
        import owner_admission_profile as owner
        seen = owner.refine(rom[ITSELF-BASE:end-BASE], ITSELF, json.dumps(funcs))
        self.assertFalse(seen["cfg_closed"])
        # without another function to stand in, or with one that shares a row's bytes, there is no answer
        overlapped = [entry, dict(funcs[0], rom=f"0x{POOL:08X}"), dict(funcs[0], rom=f"0x{POOL+2:08X}")]
        far = {"rom": f"0x{ITSELF+0x400100:08X}", "end": f"0x{ITSELF+0x400110:08X}", "mode": "thumb"}   # past a BL's reach
        for rows in ([entry], [entry, dict(funcs[0], mode="arm")], overlapped, [entry, far]):
            count, why = refine.instruction_count(rom, rows, entry)
            self.assertIsNone(count)
            self.assertIn("no instruction count: invalid local long branch", why)

    def test_stand_in_checks_a_long_span_before_many_nested_rows(self):
        source = dict(rom="0x08002000", end="0x08002008", mode="thumb")
        enclosing = dict(rom="0x08001000", end="0x08001200", mode="thumb")
        clear = dict(rom="0x08001200", end="0x08001202", mode="thumb")
        for count in (8, 9, 24):
            nested = [dict(rom=f"0x{0x08001010 + 0x10*k:08X}",
                           end=f"0x{0x08001012 + 0x10*k:08X}", mode="thumb")
                      for k in range(count)]
            with self.subTest(nested_rows=count):
                rows = [source, enclosing, *nested]
                self.assertIsNone(refine.stand_in(rows, 0x08002000, 0x08002008))
                self.assertEqual(refine.stand_in(rows + [clear], 0x08002000, 0x08002008),
                                 0x08001200)

    def test_a_call_to_a_function_without_a_row_still_gives_no_answer(self):
        self.build((CALLER, POOL))
        funcs = json.loads(self.config.read_text())
        entry = next(row for row in funcs if row["rom"] == f"0x{CALLER:08X}")
        count, why = refine.instruction_count((self.root / "rom.gba").read_bytes(), funcs, entry)
        self.assertEqual((count, why), (None, f"no instruction count: unmapped call target at 0x{CALLER+2:08X}"))

    def test_a_far_jump_into_the_function_is_not_taken_for_a_call(self):
        # BL past the entry is agbcc's far jump: the word between it and its target is never reached.
        jump = [0xB500, 0xF000, 0xF801, 0xFFFF, 0xBC02, 0x4708]
        self.build((POOL,))
        rom = bytearray((self.root / "rom.gba").read_bytes())
        at = 0x08001A00
        rom[at-BASE:at-BASE+12] = struct.pack("<6H", *jump)
        funcs = json.loads(self.config.read_text())
        entry = {"rom": f"0x{at:08X}", "end": f"0x{at+12:08X}", "mode": "thumb"}
        self.assertEqual(refine.instruction_count(bytes(rom), funcs + [entry], entry), (4, None))

    def test_rows_it_does_not_correct_keep_both_counts(self):
        self.build((POOL, CALLER, LEAF, CUT))
        caller = self.symbols.read_text().splitlines()[1]
        rows, _, _ = self.run_refine()
        self.assertEqual(rows[CALLER], (CALLER+10, 1))
        self.assertIn(caller, self.symbols.read_text().splitlines())

    def test_a_second_run_changes_no_byte(self):
        self.build(BODIES)
        self.run_refine()
        before = self.config.read_bytes(), self.symbols.read_bytes()
        _, _, out = self.run_refine()
        self.assertEqual((self.config.read_bytes(), self.symbols.read_bytes()), before)
        self.assertIn("refined: 0 span(s) corrected from reports, 0 trimmed of trailing fill, "
                      "0 extended past a conditional branch, 0 callee/leaves added", out)

    def test_a_pool_word_that_looks_like_a_branch_is_not_a_cut(self):
        self.build((LOOKS_CUT,), count=2, text_count=2)
        before = self.config.read_bytes(), self.symbols.read_bytes()
        _, _, out = self.run_refine()
        self.assertEqual((self.config.read_bytes(), self.symbols.read_bytes()), before)
        self.assertIn("0 extended past a conditional branch", out)

    def test_a_row_the_counter_cannot_judge_is_left_alone(self):
        for a, reason in ((ARM, "the instruction counter reads Thumb code only"), (OPEN, "no instruction count: ")):
            self.build((a,))
            before = self.config.read_bytes(), self.symbols.read_bytes()
            _, _, out = self.run_refine()
            with self.subTest(address=hex(a)):
                self.assertEqual((self.config.read_bytes(), self.symbols.read_bytes()), before)
                self.assertIn(f"left alone: {a:08X} ({reason}", out)
                self.assertIn("refined: 0 span(s) corrected", out)

    def test_a_callee_the_counter_cannot_judge_is_not_added(self):
        self.build((CALLER, LEAF))
        rom = bytearray((self.root / "rom.gba").read_bytes())
        body = struct.pack("<4H", 0x2800, 0xD000, 0x468F, 0x4770)
        rom[LEAF-BASE:LEAF-BASE+10] = body + b"\0\0"
        (self.root / "rom.gba").write_bytes(rom)
        rows, text, out = self.run_refine()
        self.assertEqual((set(rows), set(text)), ({CALLER}, {CALLER}))
        self.assertIn(f"left alone: {LEAF:08X} (no instruction count: ", out)
        self.assertIn("0 callee/leaves added, 1 entries", out)

    def test_a_callee_that_overlaps_another_row_reaches_neither_file(self):
        # The other row holds the callee, or starts inside the callee's own span.
        for start, end, why in (
                (LEAF-4, LEAF+16, f"it lies inside the span of 0x{LEAF-4:08X}, which is too large"),
                (LEAF+8, LEAF+16, f"its span runs into the row at 0x{LEAF+8:08X}")):
            self.build((CALLER, LEAF))
            rows = json.loads(self.config.read_text())
            rows.append({"rom": f"0x{start:08X}", "end": f"0x{end:08X}", "mode": "thumb", "instrs": 1, "kind": "call"})
            self.config.write_text(json.dumps(rows, indent=2) + "\n")
            with self.symbols.open("a") as text:
                text.write(f"{start:08X} {end:08X} {end-start:>5}   1 call\n")
            before = self.config.read_bytes(), self.symbols.read_bytes()
            with self.subTest(other=hex(start)):
                _, _, out = self.run_refine()
                self.assertEqual((self.config.read_bytes(), self.symbols.read_bytes()), before)
                self.assertIn(f"left alone: 0x{LEAF:08X} ({why})", out)
                self.assertIn("0 callee/leaves added", out)

    def test_only_the_armv4t_pair_is_a_call(self):
        # The ROM is long enough for every target Thumb-2 would give, so that length is not what refuses one.
        rom, at = bytearray(0xD00000), 0x2000
        for first, second, target in (
                (0xF000, 0xF87D, at+4+0xFA), (0xF001, 0xFC02, at+4+0x1804), (0xF7FF, 0xF800, at+4-0x1000),
                (0xF7FF, 0xFFFE, at), (0xF3FF, 0xFFFF, at+4+0x3FFFFE),
                # Thumb-2 reads these as BL to 12, 8 and 4 MiB further on.
                (0xF000, 0xD07D, None), (0xF000, 0xD87D, None), (0xF000, 0xF07D, None),
                # BLX (ARMv5) and B.W, and a second halfword without its first.
                (0xF000, 0xE87C, None), (0xF000, 0xB87D, None), (0xF87D, 0xF87D, None)):
            struct.pack_into("<2H", rom, at, first, second)
            with self.subTest(first=hex(first), second=hex(second)):
                self.assertEqual(refine.bl_targets(rom, BASE+at, BASE+at+4), [] if target is None else [BASE+target])

    def test_a_row_the_text_file_lacks_is_not_invented(self):
        self.build((CALLER, POOL))
        self.symbols.write_text(self.symbols.read_text().splitlines()[0] + "\n")
        rows, text, _ = self.run_refine()
        self.assertEqual((set(rows), set(text)), ({POOL, CALLER}, {POOL}))

    def test_a_stale_text_line_takes_the_index_row(self):
        self.build((CALLER,), count=4)
        self.symbols.write_text(f"{CALLER:08X} {CALLER+8:08X}     8   4 call\n")
        _, text, _ = self.run_refine()
        self.assertEqual(text[CALLER], (CALLER+10, 10, 4))


if __name__ == "__main__":
    unittest.main()
