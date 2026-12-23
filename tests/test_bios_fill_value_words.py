"""Literal words that are only the value of the owner's own BIOS fills (bios_fill_value_words).

0x03FF03FF, a tile fill's two halfwords, lies in the IWRAM window; it is a number when the function only stores it in
a frame word that only the BIOS reads, as a fill's source.  Natural C callers are compiled with the fixed agbcc,
linked at 0x08000200 beside an assembled callee and the indexed CpuSet wrapper (test_data_buffer_calls.build) and run
through match.py.  The shapes agbcc does not emit on demand are assembled by hand and given to ``classify`` with the
fills the BIOS wrapper summary would have recorded.
"""
import json
import os
from pathlib import Path
import struct
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import bios_fill_value_words as fill_values
import data_buffer_profile as data_buffer
import test_default_bios_controls as controls
from test_data_buffer_calls import A, build, run, tools_present, verification
from capstone import Cs, CS_ARCH_ARM, CS_MODE_THUMB

VALUE = 0x03FF03FF
CPUSET, CPUFASTSET = 0x0814186C, 0x08141868
UNTYPED = controls.UNTYPED
# One word fill of data_02000000 + 0x80, from a local that holds the value.
FILL = controls.HEADER + """void func_08000200(u16 value)
{
    u32 word;
%(locals)s
    data_02000000[0] = value;
%(before)s    word = 0x%(value)08X;
    func_0814186C(&word, data_02000000 + 0x80, 0x%(control)08X);
%(extra)s}
"""


def source(value=VALUE, control=0x05000040, before="", extra="", local=""):
    return FILL % dict(value=value, control=control, before=before, extra=extra, locals=local)


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class CompiledTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="bios_fill_values_", dir=scratch)
        cls.base = Path(cls.temporary.name)
        cls.fill = cls.fixture("fill", source())
        cls.code, cls.output, cls.report = run(cls.fill)

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    @classmethod
    def fixture(cls, name, text):
        return build(cls.base / name, text, [("func_08000400", "strh r0, [r1]\nbx lr")], large=True)

    # The sibling class's helpers, on this class's fixture.
    replays = controls.DefaultBiosControlTests.replays
    prove = controls.DefaultBiosControlTests.prove
    forge = controls.DefaultBiosControlTests.forge

    def assertRefused(self, root, value=VALUE):
        code, output, report = run(root)
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertRegex(output, UNTYPED + f"[0-9A-F]{{8}} = 0x{value:08X}")

    def test_a_fills_value_is_a_number(self):
        self.assertEqual(self.code, 0, self.output)
        self.assertEqual(verification(self.report), data_buffer.SCHEMA)
        record = json.loads(controls.manifest_of(self.report))[fill_values.MANIFEST_KEY]
        self.assertEqual((record["schema"], record["contract"]), (fill_values.SCHEMA, fill_values.CONTRACT))
        # the record against the linked bytes, decoded here: the load, the store after it and the call
        body, instructions = controls.decoded(self.fill)
        ((offset, value, uses),) = record["words"]
        self.assertEqual((value, int.from_bytes(body[offset:offset + 4], "little")), (VALUE, VALUE))
        ((load, store, word, call),) = uses
        register = instructions[load].op_str.split(",")[0]
        self.assertEqual(instructions[load].operands[1].mem.disp + ((A + load + 4) & ~3), A + offset)
        self.assertEqual(instructions[store].mnemonic, "str")
        self.assertRegex(instructions[store].op_str, rf"^{register}, \[sp(, #\d+)?\]$")
        self.assertEqual(instructions[call].operands[0].imm, CPUSET)
        frame = sum(4 * len(item.operands) if item.mnemonic == "push" else item.operands[-1].imm
                    for at, item in instructions.items() if at < load and
                    (item.mnemonic == "push" or item.mnemonic == "sub" and item.op_str.startswith("sp")))
        self.assertEqual(word, instructions[store].operands[1].mem.disp - frame)
        self.assertTrue(self.replays(self.report, self.fill))

    def test_replay_binds_the_record(self):
        text = controls.manifest_of(self.report)
        manifest = json.loads(text)
        self.assertTrue(self.replays(self.forge(self.report, text), self.fill))
        record = manifest[fill_values.MANIFEST_KEY]
        ((offset, value, (use,)),) = record["words"]
        edits = {"value": dict(record, words=[[offset, value ^ 1, [use]]]),
                 "frame word": dict(record, words=[[offset, value, [[*use[:2], use[2] - 4, use[3]]]]]),
                 "no word": dict(record, words=[]),
                 "contract": dict(record, contract=record["contract"] + ".")}
        for name, edited in edits.items():
            with self.subTest(edit=name):
                forged = data_buffer.manifest_text({**manifest, fill_values.MANIFEST_KEY: edited})
                self.assertFalse(self.replays(self.forge(self.report, forged), self.fill))
        dropped = {key: item for key, item in manifest.items() if key != fill_values.MANIFEST_KEY}
        self.assertFalse(self.replays(self.forge(self.report, data_buffer.manifest_text(dropped)), self.fill))

    def test_the_policy_object_restores_the_refusal(self):
        self.assertIn(fill_values.MANIFEST_KEY, self.prove(self.fill)[3])
        with patch.object(fill_values.POLICY, "enabled", False), \
                self.assertRaisesRegex(ValueError, UNTYPED + f"[0-9A-F]{{8}} = 0x{VALUE:08X}"):
            self.prove(self.fill)

    def test_a_value_outside_the_address_domain_needs_no_record(self):
        code, output, report = run(self.fixture("plain", source(value=0x11112222)))
        self.assertEqual(code, 0, output)
        self.assertNotIn(fill_values.MANIFEST_KEY, json.loads(controls.manifest_of(report)))

    def test_an_address_filled_as_a_number_keeps_the_refusal(self):
        # IWRAM, the stack, the interrupt vector's mirror, EWRAM and ROM, each spelled as a number
        for value in (0x03001234, 0x03007F00, 0x03FFFFFC, 0x02001234, 0x08000401):
            with self.subTest(value=f"0x{value:08X}"):
                self.assertRefused(self.fixture(f"address_{value:08X}", source(value=value)), value)

    def test_any_other_use_of_the_value_or_its_word_keeps_the_refusal(self):
        for name, options in (
                ("stored elsewhere", dict(extra=f"    *(u32 *)(data_02000000 + 4) = 0x{VALUE:08X};\n")),
                ("dereferenced", dict(extra=f"    data_02000000[1] = *(u16 *)0x{VALUE - 1:08X};\n", value=VALUE - 1)),
                ("the word read after the fill", dict(extra="    data_02000000[1] = word;\n")),
                ("the word handed to a callee", dict(before="    func_08000400(1, (u16 *)&word);\n")),
                ("another local handed to a callee", dict(local="    u16 buffer[4];\n",
                                                          before="    func_08000400(1, buffer);\n")),
                ("a copy, not a fill", dict(control=0x04000001))):
            with self.subTest(name):
                self.assertRefused(self.fixture(name.replace(" ", "_").replace(",", ""), source(**options)),
                                   options.get("value", VALUE))


# Thumb encodings of the hand-assembled owners below.  LDR0 loads the value word into r0, LDR1 and LDR2 the word
# after it into r1 and r2.
LDR0, LDR1, LDR2, LDR4 = 0x4800, 0x4901, 0x4A01, 0x4C00
PUSH_LR, SUB_SP_8, ADD_SP_8, POP_R1, BX_R1 = 0xB500, 0xB082, 0xB002, 0xBC02, 0x4708
STR_R0_SP, MOV_R0_SP, ADD_R0_SP_4, NOP = 0x9000, 0x4668, 0xA801, 0x46C0
FILLS, OTHER = ("bl", CPUSET), ("bl", 0x08001000)
HEAD, TAIL = [PUSH_LR, SUB_SP_8], [ADD_SP_8, POP_R1, BX_R1]
BODY = [LDR0, STR_R0_SP, LDR1, LDR2, MOV_R0_SP, FILLS]
WORD = -12          # sp+0 below `push {lr}; sub sp, #8`, from the entry SP


def owner(items):
    """(graph, edges, calls, words, offsets) of a hand-assembled owner at A: halfwords, ("bl", target) and
    ("b" or "beq", item index); each LDR reads the literal pool behind the code"""
    offsets, at = [], 0
    for item in items:
        offsets.append(at)
        at += 4 if isinstance(item, tuple) and item[0] in ("bl", "far") else 2
    pool, code = at + 3 & ~3, bytearray()
    loads = {}
    for item, here in zip(items, offsets):
        if isinstance(item, tuple) and item[0] in ("bl", "far"):
            step = (item[1] if item[0] == "bl" else A + offsets[item[1]]) - (A + here + 4)
            code += struct.pack("<HH", 0xF000 | step >> 12 & 0x7FF, 0xF800 | step >> 1 & 0x7FF)
        elif isinstance(item, tuple):
            step = (offsets[item[1]] - (here + 4)) // 2
            code += struct.pack("<H", 0xE000 | step & 0x7FF if item[0] == "b" else 0xD000 | step & 0xFF)
        elif item & 0xF800 == 0x4800:
            word = pool + 4 * (item & 0xFF)
            loads.setdefault(word, []).append(A + here)
            code += struct.pack("<H", item & 0xFF00 | (word - (here + 4 & ~3)) // 4)
        else:
            code += struct.pack("<H", item)
    decoder = Cs(CS_ARCH_ARM, CS_MODE_THUMB)
    decoder.detail = True
    graph, edges, calls = {}, {}, {}
    for item, here in zip(items, offsets):
        (graph[A + here],) = decoder.disasm(bytes(code[here:here + 4]), A + here, 1)
        after = A + here + graph[A + here].size
        kind = item[0] if isinstance(item, tuple) else None
        if kind == "bl":
            calls[A + here] = item[1]
        edges[A + here] = () if item == BX_R1 else (after,) if kind in (None, "bl") else \
            (A + offsets[item[1]],) if kind in ("b", "far") else (A + offsets[item[1]], after)
    # Only what the entry reaches, as the exact owner graph has it.
    reached, pending = set(), [A]
    while pending:
        site = pending.pop()
        if site not in reached:
            reached.add(site)
            pending.extend(edges[site])
    graph, edges, calls = ({site: item for site, item in part.items() if site in reached}
                           for part in (graph, edges, calls))
    values = {pool: VALUE, pool + 4: 0x05000040}
    return graph, edges, calls, {word: (values[word], sites) for word, sites in loads.items()}, offsets


def recorded(site, word=WORD, size=4, target=CPUSET, control=0x05000040, **extra):
    return dict(site=site, target=target, control=[control, 0xFFFFFFFF ^ control], source=[word, size], **extra)


class ShapeTests(unittest.TestCase):
    """``classify`` over hand-assembled owners"""

    def classify(self, body, records=None, value=VALUE, untyped=None):
        """the words taken in HEAD + body + TAIL; records: the recorded fills, by default one from sp+0 at every
        BL of CpuSet"""
        graph, edges, calls, words, offsets = owner(HEAD + body + TAIL)
        pool = min(words)
        words[pool] = (value, words[pool][1])
        if records is None:
            records = [recorded(site) for site, target in calls.items() if target == CPUSET]
        elif callable(records):
            records = records([A + offset for offset in offsets])
        with patch.object(data_buffer, "_owner_graph", return_value=((graph, edges, None), None)):
            rows = fill_values.classify(b"", A, b"[]", [], calls, words, [pool] if untyped is None else untyped,
                                        controls.Proof(*records))
        return rows, pool, offsets

    def assertTaken(self, body, uses, **options):
        """uses: [(load, store, frame word, call)], the instructions as item indices of body"""
        rows, pool, offsets = self.classify(body, **options)
        at = lambda k: offsets[len(HEAD) + k]
        self.assertEqual(rows, [[pool, options.get("value", VALUE),
                                 [[at(load), at(store), word, at(call)] for load, store, word, call in uses]]])

    def test_the_fills_shape(self):
        self.assertTaken(BODY, [(0, 1, WORD, 5)])
        self.assertTaken([LDR0, 0x9001, LDR1, LDR2, ADD_R0_SP_4, FILLS], [(0, 1, WORD + 4, 5)],
                         records=lambda at: [recorded(at[7], WORD + 4)])
        fast = BODY[:-1] + [("bl", CPUFASTSET)]
        self.assertTaken(fast, [(0, 1, WORD, 5)],
                         records=lambda at: [recorded(at[7], target=CPUFASTSET, control=0x01001000)])
        # through an unconditional branch, as 0x080D79C0 has it
        self.assertTaken(BODY[:5] + [("b", 9), NOP, FILLS], [(0, 1, WORD, 7)])
        # two loads of one word, each with its own fill
        self.assertTaken(BODY + BODY, [(0, 1, WORD, 5), (6, 7, WORD, 11)])
        # behind a push and its pop, and behind the frame released and taken again
        self.assertTaken([0xB401, 0xBC01] + BODY, [(2, 3, WORD, 7)])
        self.assertTaken([ADD_SP_8, 0xB082] + BODY, [(2, 3, WORD, 7)])
        # a register the line writes later may be read again then
        self.assertTaken([LDR0, STR_R0_SP, 0x2000, 0x1C01, LDR2, MOV_R0_SP, FILLS], [(0, 1, WORD, 6)])

    def test_the_values_range(self):
        for value in (0x03008000, 0x03FFFEFF):
            self.assertTaken(BODY, [(0, 1, WORD, 5)], value=value)
        for value in (0x03007FFF, 0x03FFFF00, 0x02FF02FF, 0x08FF08FF):
            with self.subTest(value=f"0x{value:08X}"):
                self.assertEqual(self.classify(BODY, value=value)[0], [])
        self.assertEqual(self.classify(BODY, untyped=[])[0], [])

    def test_the_call_must_be_a_recorded_word_fill_from_that_word(self):
        for label, records in (
                ("none recorded", lambda at: []),
                ("another site", lambda at: [recorded(at[7] + 4)]),
                ("another word", lambda at: [recorded(at[7], WORD + 4)]),
                ("a halfword", lambda at: [recorded(at[7], size=2)]),
                ("no fixed source", lambda at: [recorded(at[7], control=0x04000001)]),
                ("no local source", lambda at: [dict(recorded(at[7]), source=None)]),
                ("a walked callee's", lambda at: [recorded(at[7], nested=dict(callee=A, end=A + 4, depth=1))]),
                ("BgAffineSet", lambda at: [recorded(at[7], target=0x08141864)])):
            with self.subTest(label):
                self.assertEqual(self.classify(BODY, records=records)[0], [])

    def test_the_loaded_value_has_no_other_use(self):
        both = lambda at: [recorded(site) for site in at]
        for label, body in (
                ("dereferenced after the store", [LDR0, STR_R0_SP, 0x6801, LDR2, MOV_R0_SP, FILLS]),
                ("dereferenced before the store", [LDR0, 0x6801, STR_R0_SP, LDR2, MOV_R0_SP, FILLS]),
                ("stored in a second word after the fill's", [LDR0, STR_R0_SP, 0x9001, LDR2, MOV_R0_SP, FILLS]),
                ("stored in a second word before the fill's", [LDR0, 0x9001, STR_R0_SP, LDR2, MOV_R0_SP, FILLS]),
                # ldr r0, [r0]: its low byte reads as the store's `[sp, #0]`
                ("dereferenced and not stored", [LDR0, 0x6800, LDR1, LDR2, MOV_R0_SP, FILLS]),
                ("stored through a register", [LDR0, STR_R0_SP, 0x6008, LDR2, MOV_R0_SP, FILLS]),
                ("copied", [LDR0, STR_R0_SP, 0x1C03, LDR2, MOV_R0_SP, FILLS]),
                ("stored as a halfword through SP's copy", [LDR0, 0x4669, 0x8008, LDR2, MOV_R0_SP, FILLS]),
                ("never stored", [LDR0, LDR1, LDR2, MOV_R0_SP, FILLS]),
                ("live at the fill", [LDR4, 0x9400, LDR1, LDR2, MOV_R0_SP, FILLS]),
                ("live in r1 at the fill", [0x4900, 0x9100, LDR2, MOV_R0_SP, FILLS]),
                ("a call before the fill", [LDR0, STR_R0_SP, 0x2000, OTHER, LDR2, MOV_R0_SP, FILLS]),
                ("a conditional branch before the fill", [LDR0, STR_R0_SP, ("beq", 5), LDR2, MOV_R0_SP, FILLS]),
                ("a SWI before the fill", [LDR0, STR_R0_SP, 0xDF05, LDR2, MOV_R0_SP, FILLS]),
                ("a far jump before the fill", [LDR0, STR_R0_SP, ("far", 5), LDR2, MOV_R0_SP, FILLS]),
                ("a loop that reaches no fill", [LDR0, STR_R0_SP, 0x2000, ("b", 5)]),
                ("one load of two stored elsewhere", BODY + [LDR0, 0x6008])):
            with self.subTest(label):
                self.assertEqual(self.classify(body)[0], [])

    def test_nothing_else_reads_the_frame_word(self):
        for label, body in (
                ("a load off SP", BODY + [0x9800]),
                ("a load off SP before it", [0x9800] + BODY),
                ("a pop", BODY + [0xBC01, 0xB081]),
                ("a second pop that reaches it", BODY + [0xBC03, 0xB082]),
                ("its address read", BODY + [MOV_R0_SP, 0x6801, FILLS]),
                ("its address moved on", BODY + [MOV_R0_SP, 0x3004, FILLS]),
                ("its address in another register", BODY + [0x4669, FILLS]),
                ("its address in r1 of the fill", [LDR0, STR_R0_SP, 0x4669, LDR2, MOV_R0_SP, FILLS]),
                ("its address handed to a callee", BODY + [MOV_R0_SP, OTHER]),
                ("its address formed before a branch", BODY + [MOV_R0_SP, ("beq", 10), NOP, FILLS]),
                ("another word's address handed to a callee", BODY + [ADD_R0_SP_4, OTHER]),
                ("another word's address handed to its fill", BODY + [ADD_R0_SP_4, FILLS]),
                ("SP copied to a high register", BODY + [0x46E8]),
                ("SP added to a register", BODY + [0x4468]),
                ("SP compared", BODY + [0x4568]),
                ("SP moved by a register", [0x4485] + BODY)):
            with self.subTest(label):
                self.assertEqual(self.classify(body)[0], [])
        # its neighbours: a load and a pop of other words, and another fill's own word
        self.assertTaken(BODY + [0x9801], [(0, 1, WORD, 5)])
        self.assertTaken(BODY + [ADD_SP_8, 0xB082], [(0, 1, WORD, 5)])
        self.assertTaken(BODY + [ADD_R0_SP_4, FILLS], [(0, 1, WORD, 5)],
                         records=lambda at: [recorded(at[7]), recorded(at[9], WORD + 4)])

    def test_a_frame_that_differs_between_paths_takes_nothing(self):
        # sub sp, #4 on one way round only: sp+0 is another word after the join
        self.assertEqual(self.classify([("beq", 4), 0xB081] + BODY)[0], [])

    def test_without_the_graph_the_summaries_or_the_policy_nothing_is_taken(self):
        self.assertTaken(BODY, [(0, 1, WORD, 5)])
        with patch.object(fill_values.POLICY, "enabled", False):
            self.assertEqual(self.classify(BODY)[0], [])
        words = {0x20: (VALUE, [A + 4])}
        arguments = (b"", A, b"[]", [], {}, words, [0x20])
        with patch.object(data_buffer, "_owner_graph", return_value=(None, "no exact graph")):
            self.assertEqual(fill_values.classify(*arguments, controls.Proof()), [])
        with patch.object(data_buffer, "_owner_graph", side_effect=ValueError("graph refused")):
            self.assertEqual(fill_values.classify(*arguments, controls.Proof()), [])
        with patch.object(data_buffer, "_owner_graph", return_value=(({}, {}, None), None)):
            self.assertEqual(fill_values.classify(*arguments, object()), [])


if __name__ == "__main__":
    unittest.main()
