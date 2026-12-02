"""tools/volatile_objects.json's reviewed-access entries: ordinary data behind a pointer, admitted case by case.

A reviewed decision may admit `volatile` on ordinary data that no symbol names (a
header read through a pointer loaded from a state block) for one function,
when the ROM shows loads that only the qualifier explains and a sibling makes
the same loads.  The proof re-reads the review's evidence at every run: the
function's and the sibling's pinned bytes, each cited load as a load of the
candidate that the non-volatile build drops, merges or moves, and the one
user variable the cited loads go through.  Only the candidate's accesses
through that variable, inside the listed size, are admitted.
"""
import os
from pathlib import Path
import shutil
import struct
import sys
import tempfile
import types
import unittest
from hashlib import sha256

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import volatile_rom_proof as proof

try:
    import capstone
except ImportError:
    capstone = None

FUNCTION = 0x08000400
SIBLING = 0x08000500
# ldrb r2, [r1, #2]; ldrb r0, [r1, #3]; bx lr: a sibling that reads the same two bytes
SIBLING_CODE = struct.pack("<3H", 0x788A, 0x78C8, 0x4770)


def rom_image(function=b"\x00" * 0x10):
    rom = bytearray(b"\xff" * 0x1000)
    rom[FUNCTION - proof.BASE:FUNCTION - proof.BASE + len(function)] = function
    rom[SIBLING - proof.BASE:SIBLING - proof.BASE + len(SIBLING_CODE)] = SIBLING_CODE
    return bytes(rom)


def entry(rom, end=FUNCTION + 0x10, loads=((FUNCTION + 4, 1), (FUNCTION + 6, 1)), **changes):
    item = {"kind": "reviewed-access", "functions": [f"0x{FUNCTION:08X}"], "start": f"0x{FUNCTION:08X}",
            "end": f"0x{end:08X}", "sha256": sha256(rom[FUNCTION - proof.BASE:end - proof.BASE]).hexdigest(),
            "size": 4, "loads": [[f"0x{at:08X}", width] for at, width in loads],
            "sibling": {"start": f"0x{SIBLING:08X}", "end": f"0x{SIBLING + 6:08X}",
                        "sha256": sha256(rom[SIBLING - proof.BASE:SIBLING + 6 - proof.BASE]).hexdigest(),
                        "loads": [[f"0x{SIBLING:08X}", 1], [f"0x{SIBLING + 2:08X}", 1]]},
            "ruling": "a test ruling", "unproved": "no other writer", "reason": "a test"}
    item.update(changes)
    return item


class PrintedPointerTests(unittest.TestCase):
    def test_a_constant_offset_is_split_off(self):
        for text, expected in (("(plus:SI V2 (const_int 2))", ("V2", 2)),
                               ("(plus:SI V2 (const_int -4))", ("V2", -4)),
                               ("V2", ("V2", 0)),
                               ("[SI (plus:SI V0 (const_int 8))]", ("[SI (plus:SI V0 (const_int 8))]", 0)),
                               ("(plus:SI (plus:SI V1 (const_int 4)) (const_int 2))",
                                ("(plus:SI V1 (const_int 4))", 2)),
                               ("(plus:SI V1 V2)", ("(plus:SI V1 V2)", 0))):
            with self.subTest(text=text):
                self.assertEqual(proof.printed_pointer(text), expected)


class EvidenceTests(unittest.TestCase):
    ROM = rom_image(bytes(range(0x10)))
    UNKNOWN = proof.Base("unknown")
    # V0 is a user variable set once, V1 one set twice
    FUNCTION_DUMP = types.SimpleNamespace(defs={100: [("set", "value")], 101: [("set", "a"), ("set", "b")]},
                                          users=[100, 101])
    SITES = [(FUNCTION + 4, False, 1, "dropped", "cse"), (FUNCTION + 6, False, 1, "dropped", "cse"),
             (FUNCTION + 8, False, 1, "kept", "final"), (FUNCTION + 10, False, 1, "kept", "final")]
    PRINTED = ["(plus:SI V0 (const_int 2))", "(plus:SI V0 (const_int 3))", "V0", "(plus:SI V0 (const_int 1))"]

    def evidence(self, entries=None, address=FUNCTION, size=0x10, resolved=None, sites=None, printed=None):
        resolved = [(self.UNKNOWN, None, 1, False)] * 4 if resolved is None else resolved
        return proof.reviewed_access([entry(self.ROM)] if entries is None else entries, address, self.ROM, size,
                                     self.FUNCTION_DUMP, resolved, self.SITES if sites is None else sites,
                                     self.PRINTED if printed is None else printed)

    def test_the_cited_loads_and_the_sibling_are_read_again(self):
        try:
            pointer, size, premise, evidence = self.evidence()
        except proof.ProofError as refusal:
            self.fail(f"the reviewed entry was refused: {refusal}")
        self.assertEqual((pointer, size), ("V0", 4))
        self.assertEqual(premise, "an object reached through V0 (a pointer the proof does not resolve), ordinary "
                                  "data admitted case by case for 08000400 by a reviewed volatile_objects.json "
                                  "entry (a test ruling); unproved: no other writer")
        item = entry(self.ROM)
        self.assertEqual(evidence, "reviewed loads that the non-volatile build drops or merges: 08000404, 08000406; "
                                   "the sibling 08000500 loads at 08000500, 08000502 (function and sibling bytes "
                                   f"SHA-256 `{item['sha256']}`, `{item['sibling']['sha256']}`)")
        for category in ("merged", "moved"):
            sites = [(FUNCTION + 4, False, 1, category, "cse"), (FUNCTION + 6, False, 1, "dropped", "cse")] + \
                self.SITES[2:]
            self.assertEqual(self.evidence(sites=sites)[0], "V0")

    def test_no_entry_for_the_function_or_no_unresolved_access_reads_nothing(self):
        for entries in ([], [entry(self.ROM, kind=proof.REVIEWED_KIND)], [entry(self.ROM, functions=["0x08000500"])]):
            with self.subTest(entries=entries):
                self.assertIsNone(self.evidence(entries=entries))
        # a candidate whose accesses all resolve never consults the entry, even in a listed function
        resolved = [(proof.Base("symbol", "data_03000100"), 0, 1, False)] * 4
        try:
            result = self.evidence(resolved=resolved)
        except proof.ProofError as refusal:
            self.fail(f"the entry was consulted for a candidate with no unresolved access: {refusal}")
        self.assertIsNone(result)

    def test_one_entry_per_function(self):
        with self.assertRaisesRegex(proof.ProofError, "more than one reviewed access entry"):
            self.evidence(entries=[entry(self.ROM), entry(self.ROM)])

    def test_the_pinned_span_must_be_the_function_s(self):
        # the end alone right (FUNCTION + 2 with 0x0E bytes ends where the entry's span ends), the end wrong,
        # and both wrong
        for address, size in ((FUNCTION + 2, 0x0E), (FUNCTION, 0x12), (FUNCTION + 2, 0x10)):
            with self.subTest(address=address, size=size), \
                    self.assertRaisesRegex(proof.ProofError, "not this function's span"):
                self.evidence(address=address, size=size,
                              entries=[entry(self.ROM, functions=[f"0x{address:08X}"])])
        with self.assertRaisesRegex(proof.ProofError, r"evidence 08000400\.\.08000410 changed"):
            self.evidence(entries=[entry(self.ROM, sha256="0" * 64)])

    def test_a_cited_load_the_plain_build_keeps_is_no_evidence(self):
        kept = (FUNCTION + 4, False, 1, "kept", "final")
        for first in (kept, (FUNCTION + 4, False, 1, "combined", "combine"), (FUNCTION + 4, True, 1, "dropped", "cse"),
                      (FUNCTION + 4, False, 2, "dropped", "cse"), (None, False, 1, "dropped", "expand"),
                      (FUNCTION + 12, False, 1, "dropped", "cse")):
            with self.subTest(first=first), \
                    self.assertRaisesRegex(proof.ProofError, "load at 08000404 is not a load of this qualifier"):
                self.evidence(sites=[first] + self.SITES[1:])
        # a cited load through a resolved base is not this rule's
        resolved = [(proof.Base("symbol", "data_03000100"), 2, 1, False)] + [(self.UNKNOWN, None, 1, False)] * 3
        with self.assertRaisesRegex(proof.ProofError, "load at 08000404 is not a load of this qualifier"):
            self.evidence(resolved=resolved)
        with self.assertRaisesRegex(proof.ProofError, "cites no load"):
            self.evidence(entries=[entry(self.ROM, loads=())])

    def test_the_cited_loads_go_through_one_variable_set_once(self):
        with self.assertRaisesRegex(proof.ProofError, "more than one pointer"):
            self.evidence(printed=["(plus:SI V0 (const_int 2))", "(plus:SI V1 (const_int 3))", "V0", "V0"])
        for pointer in ("V1", "T*", "h0", "[SI (plus:SI V0 (const_int 8))]"):
            printed = [f"(plus:SI {pointer} (const_int 2))", f"(plus:SI {pointer} (const_int 3))", "V0", "V0"]
            with self.subTest(pointer=pointer), \
                    self.assertRaisesRegex(proof.ProofError, "is not one user variable the function sets once"):
                self.evidence(printed=printed)

    def test_the_sibling_is_read_again(self):
        item = entry(self.ROM)
        item["sibling"] = dict(item["sibling"], sha256="0" * 64)
        with self.assertRaisesRegex(proof.ProofError, r"sibling 08000500\.\.08000506 changed"):
            self.evidence(entries=[item])
        # the second cited sibling load: not a load, the wrong width, past the span, before it; the ROM holds
        # the right load (ldrb r0,[r1,#3]) just before and just after the span, so only the bounds refuse those
        rom = bytearray(self.ROM)
        for at in (SIBLING - 2, SIBLING + 6):
            rom[at - proof.BASE:at - proof.BASE + 2] = struct.pack("<H", 0x78C8)
        rom = bytes(rom)
        for load, width in ((SIBLING + 4, 1), (SIBLING + 2, 2), (SIBLING + 6, 1), (SIBLING - 2, 1)):
            item = entry(rom)
            item["sibling"] = dict(item["sibling"], loads=[[f"0x{SIBLING:08X}", 1], [f"0x{load:08X}", width]])
            with self.subTest(load=load, width=width), \
                    self.assertRaisesRegex(proof.ProofError, f"holds no {width}-byte load at {load:08X}"):
                proof.reviewed_access([item], FUNCTION, rom, 0x10, self.FUNCTION_DUMP,
                                      [(self.UNKNOWN, None, 1, False)] * 4, self.SITES, self.PRINTED)
        # a load just past the pinned span does not count, even when the ROM holds one there
        item = entry(self.ROM)
        item["sibling"] = dict(item["sibling"], end=f"0x{SIBLING + 2:08X}",
                               sha256=sha256(self.ROM[SIBLING - proof.BASE:SIBLING + 2 - proof.BASE]).hexdigest())
        with self.assertRaisesRegex(proof.ProofError, f"holds no 1-byte load at {SIBLING + 2:08X}"):
            self.evidence(entries=[item])
        # one sibling load per cited load
        for loads in ([], [[f"0x{SIBLING:08X}", 1]]):
            item = entry(self.ROM)
            item["sibling"] = dict(item["sibling"], loads=loads)
            with self.subTest(loads=loads), \
                    self.assertRaisesRegex(proof.ProofError, f"cites {len(loads)} loads for 2 cited loads"):
                self.evidence(entries=[item])

    def test_the_sibling_makes_the_same_loads(self):
        # each sibling load must read the offset its cited load reads, at its width, through one base register
        for code, reason in ((struct.pack("<2H", 0x7948, 0x7990),       # ldrb r0,[r1,#5]; ldrb r0,[r2,#6]
                              r"holds no 1-byte load at 08000500 reading \+0x2 from its base"),
                             (struct.pack("<2H", 0x78CA, 0x788A),       # ldrb r2,[r1,#3]; ldrb r2,[r1,#2]: swapped
                              r"holds no 1-byte load at 08000500 reading \+0x2 from its base"),
                             (struct.pack("<2H", 0x8848, 0x78C8),       # ldrh r0,[r1,#2]: a halfword load
                              r"holds no 1-byte load at 08000500 reading \+0x2 from its base"),
                             (struct.pack("<2H", 0x5C88, 0x78C8),       # ldrb r0,[r1,r2]: no immediate offset
                              r"holds no 1-byte load at 08000500 reading \+0x2 from its base"),
                             (struct.pack("<2H", 0x788A, 0x78D0),       # ldrb r2,[r1,#2]; ldrb r0,[r2,#3]
                              "loads go through more than one base register")):
            rom = bytearray(self.ROM)
            rom[SIBLING - proof.BASE:SIBLING - proof.BASE + 4] = code
            rom = bytes(rom)
            with self.subTest(code=code.hex()), self.assertRaisesRegex(proof.ProofError, reason):
                proof.reviewed_access([entry(rom)], FUNCTION, rom, 0x10, self.FUNCTION_DUMP,
                                      [(self.UNKNOWN, None, 1, False)] * 4, self.SITES, self.PRINTED)
        # an odd address: the bytes at SIBLING+3..+4 read 0x78C8 (`ldrb r0, [r1, #3]`), but that halfword
        # straddles two instructions and is no load the sibling executes
        rom = bytearray(self.ROM)
        rom[SIBLING - proof.BASE:SIBLING - proof.BASE + 6] = bytes([0x8A, 0x78, 0x00, 0xC8, 0x78, 0x47])
        rom = bytes(rom)
        item = entry(rom)
        item["sibling"] = dict(item["sibling"], loads=[[f"0x{SIBLING:08X}", 1], [f"0x{SIBLING + 3:08X}", 1]])
        with self.assertRaisesRegex(proof.ProofError, f"holds no 1-byte load at {SIBLING + 3:08X}"):
            proof.reviewed_access([item], FUNCTION, rom, 0x10, self.FUNCTION_DUMP,
                                  [(self.UNKNOWN, None, 1, False)] * 4, self.SITES, self.PRINTED)
        # a halfword load listed as a halfword, where the cited load is a byte
        rom = bytearray(self.ROM)
        rom[SIBLING - proof.BASE:SIBLING - proof.BASE + 2] = struct.pack("<H", 0x8848)    # ldrh r0,[r1,#2]
        rom = bytes(rom)
        item = entry(rom)
        item["sibling"] = dict(item["sibling"], loads=[[f"0x{SIBLING:08X}", 2], [f"0x{SIBLING + 2:08X}", 1]])
        with self.assertRaisesRegex(proof.ProofError, r"holds no 2-byte load at 08000500 reading \+0x2 from its base"):
            proof.reviewed_access([item], FUNCTION, rom, 0x10, self.FUNCTION_DUMP,
                                  [(self.UNKNOWN, None, 1, False)] * 4, self.SITES, self.PRINTED)
        # the same loads through another base register (r3) still count
        rom = bytearray(self.ROM)
        rom[SIBLING - proof.BASE:SIBLING - proof.BASE + 4] = struct.pack("<2H", 0x789A, 0x78D8)
        rom = bytes(rom)
        try:
            result = proof.reviewed_access([entry(rom)], FUNCTION, rom, 0x10, self.FUNCTION_DUMP,
                                           [(self.UNKNOWN, None, 1, False)] * 4, self.SITES, self.PRINTED)
        except proof.ProofError as refusal:
            self.fail(f"the same loads through r3 were refused: {refusal}")
        self.assertEqual(result[0], "V0")

    def test_a_cited_load_reads_one_offset(self):
        sites = [self.SITES[0], (FUNCTION + 4, False, 1, "dropped", "cse")] + self.SITES[1:]
        printed = [self.PRINTED[0], "(plus:SI V0 (const_int 5))"] + self.PRINTED[1:]
        resolved = [(self.UNKNOWN, None, 1, False)] * 5
        with self.assertRaisesRegex(proof.ProofError, "load at 08000404 reads more than one offset"):
            self.evidence(resolved=resolved, sites=sites, printed=printed)


class ShippedEntryTests(unittest.TestCase):
    def test_the_one_reviewed_access_entry(self):
        reviewed = [item for item in proof.load_objects() if item.get("kind") == proof.REVIEWED_ACCESS_KIND]
        self.assertEqual([(item["functions"], item["start"], item["end"], item["size"]) for item in reviewed],
                         [(["0x0800E110"], "0x0800E110", "0x0800E1A0", 4)])
        item, = reviewed
        self.assertEqual(item["loads"], [["0x0800E134", 1], ["0x0800E136", 1]])
        self.assertEqual((item["sibling"]["start"], item["sibling"]["end"], item["sibling"]["loads"]),
                         ("0x0800E1A0", "0x0800E268", [["0x0800E1C2", 1], ["0x0800E1C4", 1]]))
        self.assertIn("2026-11-19", item["ruling"])
        self.assertIn("0x0800E110", item["ruling"])
        self.assertIn("2026-11-26", item["ruling"])
        self.assertTrue(item["unproved"] and item["reason"])
        rom = os.environ.get("FFTA_ROM")
        if rom and Path(rom).is_file():
            data = Path(rom).read_bytes()
            self.assertEqual(sha256(data[0xE110:0xE1A0]).hexdigest(), item["sha256"])
            self.assertEqual(sha256(data[0xE1A0:0xE268]).hexdigest(), item["sibling"]["sha256"])
            for load in (0x0800E134, 0x0800E136, 0x0800E1C2, 0x0800E1C4):
                self.assertEqual(proof.rom_access(data, load, 2, False, 1), load)


COMPILER = Path(os.path.expandvars(proof.CC)).is_file() and shutil.which("cpp") and shutil.which(proof.AS)
PROLOGUE = ("typedef unsigned char u8;\ntypedef unsigned short u16;\ntypedef short s16;\ntypedef unsigned int u32;\n"
            "typedef volatile struct __attribute__((packed)) { u16 width; s16 count; } Header;\n"
            "typedef struct { u32 unknown_00; const u8 *data; const u8 *other; } State;\n"
            "extern State *func_08000600(void *object);\nextern void func_08000700(const u8 *points, u32 width);\n")
# the header's count is read and never used (the ROM keeps the loads only because the type is volatile)
SOURCE = PROLOGUE + ("void func_08000400(void *object)\n{\n    State *state = func_08000600(object);\n"
                     "    const u8 *data;\n    s16 count;\n    u32 width;\n\n    data = state->data;\n"
                     "    count = ((const Header *)data)->count;\n    width = ((const Header *)data)->width;\n"
                     "    func_08000700(data + 4, width);\n}\n")
# the function also keeps a second pointer, which it passes on
TWO = SOURCE.replace("    const u8 *data;\n", "    const u8 *data;\n    const u8 *other;\n") \
    .replace("    data = state->data;\n", "    data = state->data;\n    other = state->other;\n") \
    .replace("func_08000700(data + 4, width);", "func_08000700(other, width);")
# a second qualifier on another object, read through the second pointer
SECOND = TWO.replace("    width = ((const Header *)data)->width;\n",
                     "    (void)*(const volatile u8 *)other;\n    width = ((const Header *)data)->width;\n")
# the qualifier also reaches bytes before the header, through the same pointer
BEFORE = SOURCE.replace("    width = ((const Header *)data)->width;\n",
                        "    (void)((const Header *)(data - 2))->width;\n    width = ((const Header *)data)->width;\n")
# the pointer is an integer variable (a narrow load), and a second read adds an anchor constant to it
ANCHOR = PROLOGUE + ("void func_08000400(void *object)\n{\n    State *state = func_08000600(object);\n"
                     "    u32 v;\n    s16 count;\n    u32 width;\n\n    v = *(const u16 *)state->data;\n"
                     "    count = ((const Header *)v)->count;\n    width = ((const Header *)(v + 0x04000000))->width;\n"
                     "    func_08000700((const u8 *)v, width);\n}\n")
# the same qualifier also reaches another object, through the second pointer
OTHER = TWO.replace("    width = ((const Header *)data)->width;\n",
                    "    (void)((const Header *)other)->count;\n    width = ((const Header *)data)->width;\n")


@unittest.skipUnless(COMPILER and capstone, "fixed compiler and capstone required")
class CompiledTests(unittest.TestCase):
    """the proof through agbcc, on a ROM built around the compiled function and an assembled sibling"""

    @classmethod
    def setUpClass(cls):
        cls.directory = tempfile.TemporaryDirectory()
        cls.base = Path(cls.directory.name)
        cls.cases = {name: cls.compiled(name, text) for name, text in
                     (("source", SOURCE), ("second", SECOND), ("other", OTHER), ("before", BEFORE),
                      ("anchor", ANCHOR))}

    @classmethod
    def compiled(cls, name, text):
        """(root, ROM, size, {byte offset: [ldrb addresses]}) of one source"""
        root = cls.base / name
        (root / "src").mkdir(parents=True)
        (root / "include").mkdir()
        relpath = f"src/{FUNCTION:08X}.c"
        (root / relpath).write_text(text)
        with tempfile.TemporaryDirectory(dir=root) as work:
            unit = proof.Unit(root, relpath, text, [], work)
            code, start, size, _ = unit.compile("probe", unit.real, f"func_{FUNCTION:08X}")["text"]
        rom = rom_image(code[start:start + size])
        decoder, loads, at = proof.thumb_decoder(), {}, 0
        while at < size:
            decoded = list(decoder.disasm(rom[FUNCTION - proof.BASE + at:FUNCTION - proof.BASE + at + 4],
                                          FUNCTION + at, count=1))
            if decoded and decoded[0].mnemonic == "ldrb":
                offset = decoded[0].operands[1].mem.disp
                loads.setdefault(offset, []).append(FUNCTION + at)
            at += decoded[0].size if decoded else 2
        return root, rom, size, loads

    @classmethod
    def tearDownClass(cls):
        cls.directory.cleanup()

    def run_proof(self, case="source", cite=(2, 3), **changes):
        root, rom, size, loads = self.cases[case]
        cited = [(loads[offset][0], 1) for offset in cite]
        item = entry(rom, end=FUNCTION + size, loads=cited, **changes)
        text = {"source": SOURCE, "second": SECOND, "other": OTHER, "before": BEFORE, "anchor": ANCHOR}[case]
        return [verdict for _, verdict in proof.prove(root, root, f"src/{FUNCTION:08X}.c", text, set(), {},
                                                     [item], rom)]

    def test_the_compiled_loads(self):
        # one load of each header byte; OTHER reads count through a second pointer as well
        # (SECOND's own read is a byte at offset 0 of the second pointer)
        for case, counts in (("source", [1, 1, 1, 1]), ("second", [2, 1, 1, 1]), ("other", [1, 1, 2, 2]),
                             ("before", [2, 2, 1, 1]), ("anchor", [1, 1, 1, 1])):
            with self.subTest(case=case):
                loads = self.cases[case][3]
                self.assertEqual([len(loads.get(offset, [])) for offset in (0, 1, 2, 3)], counts, loads)

    def test_the_reviewed_header_is_admitted_with_its_evidence(self):
        (state, text), = self.run_proof()
        self.assertEqual(state, "admitted", text)
        self.assertIn("ordinary data admitted case by case for 08000400 by a reviewed volatile_objects.json entry "
                      "(a test ruling); unproved: no other writer", text)
        loads = self.cases["source"][3]
        self.assertIn(f"reviewed loads that the non-volatile build drops or merges: {loads[2][0]:08X}, "
                      f"{loads[3][0]:08X}; the sibling 08000500 loads at 08000500, 08000502", text)
        self.assertIn(f"{loads[2][0]:08X} byte load dropped", text)
        self.assertIn(f"{loads[0][0]:08X} byte load kept", text)

    def test_citing_a_load_the_plain_build_keeps_is_refused(self):
        (state, text), = self.run_proof(cite=(0, 3))
        self.assertEqual(state, "refused")
        self.assertIn(f"the reviewed load at {self.cases['source'][3][0][0]:08X} is not a load of this qualifier "
                      "that the non-volatile build drops, merges or moves", text)

    def test_an_unlisted_function_stays_refused(self):
        for changes in ({"functions": ["0x08000500"]}, {"kind": "reviewed-ram"}):
            with self.subTest(changes=changes):
                (state, text), = self.run_proof(**changes)
                self.assertEqual(state, "refused")
                self.assertIn("the access goes through an unresolved address", text)

    def test_changed_bytes_are_refused(self):
        (state, text), = self.run_proof(sha256="0" * 64)
        self.assertEqual(state, "refused")
        self.assertIn("evidence 08000400..", text)
        self.assertIn("changed", text)
        root, rom, size, loads = self.cases["source"]
        item = entry(rom, end=FUNCTION + size, loads=[(loads[2][0], 1), (loads[3][0], 1)])
        item["sibling"] = dict(item["sibling"], sha256="0" * 64)
        (state, text), = [verdict for _, verdict in proof.prove(root, root, f"src/{FUNCTION:08X}.c", SOURCE, set(),
                                                               {}, [item], rom)]
        self.assertEqual(state, "refused")
        self.assertIn("the reviewed sibling 08000500..08000506 changed", text)

    def test_the_listed_size_bounds_the_offsets(self):
        (state, text), = self.run_proof(size=2)
        self.assertEqual(state, "refused")
        self.assertIn("+0x2 lies outside the reviewed object's 2 bytes", text)

    def test_an_access_before_the_object_is_refused(self):
        # the cited count reads come first; the later width read reaches data - 2, which prints as V+(-2)
        (state, text), = self.run_proof(case="before")
        self.assertEqual(state, "refused")
        self.assertIn("-0x2 lies outside the reviewed object's 4 bytes", text)

    def test_an_anchored_read_through_an_integer_pointer_keeps_its_refusal(self):
        # the cited reads resolve to no base; the anchored one resolves to 0x04000000 at no fixed offset, and
        # object_premise refuses it for that reason, not as an access of the reviewed pointer
        (state, text), = self.run_proof(case="anchor")
        self.assertEqual(state, "refused")
        self.assertIn("a variable offset from the constant address 0x04000000: nothing bounds it", text)

    def test_a_second_qualifier_is_not_admitted(self):
        verdicts = self.run_proof(case="second")
        self.assertEqual([state for state, _ in verdicts], ["admitted", "refused"], verdicts)
        self.assertIn("is not a load of this qualifier", verdicts[1][1])

    def test_only_the_cited_loads_pointer_is_admitted(self):
        root, rom, size, loads = self.cases["other"]
        # cite the loads through `data`: the first of each pair, as the source reads `data` first
        item = entry(rom, end=FUNCTION + size, loads=[(loads[2][0], 1), (loads[3][0], 1)])
        (state, text), = [verdict for _, verdict in proof.prove(root, root, f"src/{FUNCTION:08X}.c", OTHER, set(),
                                                               {}, [item], rom)]
        self.assertEqual(state, "refused")
        self.assertIn("the access goes through an unresolved address", text)


if __name__ == "__main__":
    unittest.main()
