"""The default path's BIOS scalar control class (data_buffer_profile.bios_controls).

A CpuSet fill's control word (bit 24 set) in the address domain, 0x05000040 here, is a number when every load
of it reaches only R2 of the owner's own summarised CpuSet calls, and the BIOS wrapper summary recorded each of
those calls with exactly that R2.  Natural C callers are compiled with the fixed agbcc, linked at 0x08000200
beside an assembled callee and the indexed CpuSet wrapper (test_data_buffer_calls.build), and run through
match.py; the loads and uses a report records are checked against the linked bytes, decoded here.
"""
import argparse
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
import bios_wrapper_summary_profile as bios
import data_buffer_profile as data_buffer
import report_fixtures
from test_data_buffer_calls import A, STORES, build, run, tools_present, verification
from capstone import Cs, CS_ARCH_ARM, CS_MODE_THUMB

CPUSET = 0x0814186C
CONTROL = 0x05000040
HEADER = ("typedef unsigned short u16;\ntypedef unsigned int u32;\n"
          "extern u16 data_02000000[];\n"
          "extern void func_08000400(u16 value, u16 *out);\n"
          "extern void func_0814186C(const void *source, void *destination, u32 control);\n")
# One fill from a local zero word: the control reaches R2 of that call only.
FILL = HEADER + """void func_08000200(u16 value)
{
    u16 buffer[4];
    u32 zero;

    func_08000400(value, buffer);
    data_02000000[0] = buffer[0];
    zero = 0;
    func_0814186C(&zero, data_02000000 + 0x80, 0x%(control)08X);
%(extra)s}
"""
# Two fills with one control word, as 0x08031348 does.
TWICE = HEADER + """void func_08000200(u16 value)
{
    u16 buffer[4];
    u32 zero0;
    u32 zero1;

    func_08000400(value, buffer);
    data_02000000[0] = buffer[0];
    zero0 = 0;
    func_0814186C(&zero0, data_02000000 + 0x80, 0x%(control)08X);
    zero1 = 0;
    func_0814186C(&zero1, data_02000000 + 0x100, 0x%(control)08X);
}
"""
# The same control at a CpuSet call that receives no local address: the summary never sees the call.
UNSUMMARISED = HEADER + """void func_08000200(u16 value)
{
    u16 buffer[4];

    func_08000400(value, buffer);
    data_02000000[0] = buffer[0];
    func_0814186C(data_02000000, data_02000000 + 0x80, 0x%(control)08X);
}
"""
# One accepted fill control beside a second word (rv-nbown's TWO_WORDS).
TWO_WORDS = HEADER + """void func_08000200(u16 value)
{
    u16 buffer[4];
    u32 zero;

    func_08000400(value, buffer);
    data_02000000[0] = buffer[0];
    zero = 0;
    func_0814186C(&zero, data_02000000 + 0x80, 0x%(control)08X);
%(second)s}
"""
UNTYPED = "data-buffer address literals require exact typed object/function coverage: untyped word 0x"


def manifest_of(report):
    (encoded,) = [line for line in report.splitlines() if line.startswith(data_buffer.MANIFEST_FIELD)]
    return encoded[len(data_buffer.MANIFEST_FIELD) + 1:-1]


def decoded(root):
    """(body, {offset: instruction}) of the linked caller's code, decoded up to its first literal word."""
    rom = (Path(root) / "baserom.bin").read_bytes()
    (row,) = [row for row in json.loads((Path(root) / "config/functions.json").read_bytes())
              if int(row["rom"], 16) == A]
    body = rom[A - match.ROM_BASE:int(row["end"], 16) - match.ROM_BASE]
    decoder = Cs(CS_ARCH_ARM, CS_MODE_THUMB)
    decoder.detail = True
    result, offset, pool = {}, 0, len(body)
    while offset < min(pool, len(body)):
        items = list(decoder.disasm(body[offset:offset + 4], A + offset, 1))
        if not items:
            break
        item = items[0]
        result[offset] = item
        if item.mnemonic == "ldr" and "[pc" in item.op_str:
            pool = min(pool, ((A + offset + 4) & ~3) + item.operands[1].mem.disp - A)
        offset += item.size
    return body, result


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class DefaultBiosControlTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="default_bios_controls_", dir=scratch)
        cls.base = Path(cls.temporary.name)
        cls.fill = build(cls.base / "fill", FILL % dict(control=CONTROL, extra=""),
                         [("func_08000400", STORES)], large=True)
        cls.code, cls.output, cls.report = run(cls.fill)

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def fixture(self, name, source):
        return build(self.base / name, source, [("func_08000400", STORES)], large=True)

    def replays(self, report, root):
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            return report_fixtures.replay(report, root, A)

    def prove(self, root):
        """data_buffer.prove in this process on the linked caller, so a test's patches apply."""
        args = argparse.Namespace(cc=match.DEFAULT_CC, cpp=match.DEFAULT_CPP, assembler=match.DEFAULT_AS,
                                  objcopy=match.DEFAULT_OBJCOPY, linker=match.DEFAULT_LD,
                                  flags=match.DEFAULT_FLAGS)
        rom = (root / "baserom.bin").read_bytes()
        mapping = (root / "config/functions.json").read_bytes()
        objects = (root / "config/data_symbols.json").read_bytes()
        runner = match.Runner(match.DEFAULT_CC, root=root, wsl_path=match.DEFAULT_WSL_PATH, timeout=120)
        with runner.workspace() as workspace:
            _, _, original = match.compile_object(runner, workspace, args, root, A, "src/08000200.c")
            functions = {}
            body, calls, literals = match.link_calls(runner, workspace, args, original, A, mapping,
                                                     len(rom), rom, objects, functions)
        return data_buffer.prove(data=body, address=A, rom=rom, mapping=mapping, objects=objects, calls=calls,
                                 data_relocations=literals, function_relocations=functions)

    def forge(self, report, manifest):
        """The report with `manifest`, every data-buffer digest recomputed to agree."""
        lines = report.splitlines()

        def field(prefix):
            (line,) = [line for line in lines if line.startswith(prefix)]
            return line[len(prefix):].strip("`")
        digest = data_buffer.fingerprint(
            data_buffer.SCHEMA, A, bytes.fromhex(field("* compiled : ")), json.loads(manifest),
            field("* source SHA-256: "), (self.fill / "config/functions.json").read_bytes(),
            (self.fill / "config/data_symbols.json").read_bytes(), field("* buffer proof SHA-256: "))
        return "\n".join(f"{data_buffer.MANIFEST_FIELD}`{manifest}`" if line.startswith(data_buffer.MANIFEST_FIELD)
                         else f"{data_buffer.PROOF_FIELD}`{digest}`" if line.startswith(data_buffer.PROOF_FIELD)
                         else line for line in lines) + "\n"

    def assertRecordMatchesTheBytes(self, root, record):
        """Every load of the word in the code is recorded and every recorded use is a BL of CpuSet."""
        body, instructions = decoded(root)
        self.assertEqual(record["schema"], data_buffer.CONTROL_SCHEMA)
        self.assertEqual(record["contract"], data_buffer.CONTROL_CONTRACT)
        ((offset, value, observations),) = record["words"]
        self.assertEqual(value, CONTROL)
        self.assertEqual(int.from_bytes(body[offset:offset + 4], "little"), CONTROL)
        loads = {site for site, item in instructions.items()
                 if item.mnemonic == "ldr" and "[pc" in item.op_str and
                 ((A + site + 4) & ~3) + item.operands[1].mem.disp == A + offset}
        fills = {site for site, item in instructions.items()
                 if item.mnemonic == "bl" and item.operands[0].imm == CPUSET}
        self.assertTrue(loads and fills)
        self.assertEqual({load for load, _ in observations}, loads)
        self.assertEqual({use for _, uses in observations for use in uses}, fills)

    def test_a_fill_control_beside_a_local_source_is_a_number(self):
        self.assertEqual(self.code, 0, self.output)
        self.assertEqual(verification(self.report), data_buffer.SCHEMA)
        manifest = json.loads(manifest_of(self.report))
        self.assertRecordMatchesTheBytes(self.fill, manifest["bios_scalar_control_words"])
        self.assertNotIn("numeric_hardware_words", manifest)
        self.assertTrue(self.replays(self.report, self.fill))

    def test_report_replay_binds_the_control_record(self):
        text = manifest_of(self.report)
        manifest = json.loads(text)
        self.assertTrue(self.replays(self.forge(self.report, text), self.fill))
        record = manifest["bios_scalar_control_words"]
        (offset, value, observations), = record["words"]
        edits = {"value": [[offset, value + 4, observations]],
                 "offset": [[offset + 4, value, observations]],
                 "use": [[offset, value, [[load, [use + 2 for use in uses]] for load, uses in observations]]],
                 "none": []}
        for name, words in edits.items():
            with self.subTest(edit=name):
                edited = dict(manifest, bios_scalar_control_words=dict(record, words=words))
                self.assertFalse(self.replays(self.forge(self.report, data_buffer.manifest_text(edited)),
                                              self.fill))
        dropped = {key: item for key, item in manifest.items() if key != "bios_scalar_control_words"}
        self.assertFalse(self.replays(self.forge(self.report, data_buffer.manifest_text(dropped)), self.fill))
        contract = dict(manifest, bios_scalar_control_words=dict(record, contract=record["contract"] + "."))
        self.assertFalse(self.replays(self.forge(self.report, data_buffer.manifest_text(contract)), self.fill))

    def test_one_word_reaching_two_fills(self):
        root = self.fixture("twice", TWICE % dict(control=CONTROL))
        code, output, report = run(root)
        self.assertEqual(code, 0, output)
        record = json.loads(manifest_of(report))["bios_scalar_control_words"]
        self.assertRecordMatchesTheBytes(root, record)
        self.assertEqual(sum(len(uses) for _, uses in record["words"][0][2]), 2)
        self.assertTrue(self.replays(report, root))

    def test_a_control_outside_the_address_domain_needs_no_class(self):
        # 0x01000040 is not an address-domain word, so it is a plain number and the manifest has no key.
        root = self.fixture("low", FILL % dict(control=0x01000040, extra=""))
        code, output, report = run(root)
        self.assertEqual(code, 0, output)
        self.assertNotIn("bios_scalar_control_words", json.loads(manifest_of(report)))

    def test_a_control_also_stored_as_data_stays_a_numeric_hardware_word(self):
        # agbcc keeps the word in a saved register, copies it into R2 for the call and stores it afterwards: no
        # load is only a control, so the numeric hardware class takes it and this class claims nothing.
        root = self.fixture("mixed", FILL % dict(control=CONTROL,
                                                 extra=f"    *(u32 *)(data_02000000 + 4) = 0x{CONTROL:08X};\n"))
        code, output, report = run(root)
        self.assertEqual(code, 0, output)
        manifest = json.loads(manifest_of(report))
        self.assertNotIn("bios_scalar_control_words", manifest)
        self.assertEqual([row[1] for row in manifest["numeric_hardware_words"]["words"]], [CONTROL])
        _, instructions = decoded(root)
        self.assertTrue(any(item.mnemonic == "str" for item in instructions.values()))

    def test_a_control_with_a_reserved_bit_keeps_the_refusal(self):
        # IWRAM (bit 25), the IWRAM stack region, OAM (bit 25) and a palette value with bit 21: each reaches R2 of
        # a summarised CpuSet fill only, and each is refused for a bit outside the count, fill and width bits.
        for value in (0x03000040, 0x03007E00, 0x07000040, 0x05200040):
            with self.subTest(value=f"0x{value:08X}"):
                root = self.fixture(f"reserved_{value:08X}", FILL % dict(control=value, extra=""))
                code, output, report = run(root)
                self.assertNotEqual(code, 0, output)
                self.assertIsNone(report)
                self.assertRegex(output, UNTYPED + f"[0-9A-F]{{8}} = 0x{value:08X}")

    def test_a_rejected_word_beside_an_accepted_control_keeps_its_refusal(self):
        # rv-nbown's Q4 and Q5: the accepted 0x05000040 fill does not carry the other word with it.
        for name, second, value in (
                ("unsummarised", "    func_0814186C(data_02000000, data_02000000 + 0x100, 0x05000080);\n",
                 0x05000080),
                ("stored", "    *(u32 *)(data_02000000 + 4) = 0x03000040;\n", 0x03000040)):
            with self.subTest(case=name):
                root = self.fixture(f"beside_{name}", TWO_WORDS % dict(control=CONTROL, second=second))
                code, output, report = run(root)
                self.assertNotEqual(code, 0, output)
                self.assertIsNone(report)
                self.assertRegex(output, UNTYPED + f"[0-9A-F]{{8}} = 0x{value:08X}")
                self.assertNotRegex(output, UNTYPED + f"[0-9A-F]{{8}} = 0x{CONTROL:08X}")

    def test_an_unsummarised_cpuset_call_keeps_the_refusal(self):
        root = self.fixture("unsummarised", UNSUMMARISED % dict(control=CONTROL))
        code, output, report = run(root)
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertRegex(output, UNTYPED + f"[0-9A-F]{{8}} = 0x{CONTROL:08X}")

    def test_the_summary_must_record_exactly_this_control(self):
        self.assertIn("bios_scalar_control_words", self.prove(self.fill)[3])
        original = bios.BiosWrapperSummaries._discharge

        def other_control(summaries, *arguments, **options):
            original(summaries, *arguments, **options)
            for record in summaries.memory.values():
                record["control"] = [CONTROL ^ 0x10, 0xFFFFFFFF ^ (CONTROL ^ 0x10)]
        with patch.object(bios.BiosWrapperSummaries, "_discharge", other_control), \
                self.assertRaisesRegex(ValueError, UNTYPED + f"[0-9A-F]{{8}} = 0x{CONTROL:08X}"):
            self.prove(self.fill)

    def test_a_walked_callees_record_is_not_the_owners(self):
        original = bios.BiosWrapperSummaries._discharge

        def nested(summaries, *arguments, **options):
            original(summaries, *arguments, **options)
            for record in summaries.memory.values():
                record["nested"] = dict(callee=A, end=A + 4, depth=1)
        with patch.object(bios.BiosWrapperSummaries, "_discharge", nested), \
                self.assertRaisesRegex(ValueError, UNTYPED + f"[0-9A-F]{{8}} = 0x{CONTROL:08X}"):
            self.prove(self.fill)

    def test_the_policy_object_restores_the_refusal(self):
        with patch.object(data_buffer.DEFAULT_CONTROLS, "enabled", False), \
                self.assertRaisesRegex(ValueError, UNTYPED + f"[0-9A-F]{{8}} = 0x{CONTROL:08X}"):
            self.prove(self.fill)
        self.assertIn("bios_scalar_control_words", self.prove(self.fill)[3])

    def test_a_load_two_recognisers_accept_is_not_a_control(self):
        # The two recognisers take disjoint load registers (R2; R4-R7), so a load both accept is no known shape.
        import bios_cpuset_fill_profile as fill
        scalar = fill.scalar_control_words
        with patch.object(fill, "saved_scalar_control_words", lambda *arguments: scalar(*arguments)), \
                self.assertRaisesRegex(ValueError, UNTYPED + f"[0-9A-F]{{8}} = 0x{CONTROL:08X}"):
            self.prove(self.fill)


class Summaries:
    """A BIOS wrapper summary ledger holding exactly the given memory records."""

    def __init__(self, *records):
        self.memory = {index: record for index, record in enumerate(records)}


class Proof:
    def __init__(self, *records):
        self.bios_summaries = Summaries(*records)


def recorded(use, control=CONTROL, target=CPUSET, **extra):
    return dict(site=A + use, target=target, control=[control, 0xFFFFFFFF ^ control], **extra)


class ControlClassUnitTests(unittest.TestCase):
    """bios_controls over a stand-in graph: each recogniser answers per load site from a table."""

    WORD = 0x40

    def classify(self, words, proof, scalar=None, saved=None, untyped=None):
        """bios_controls with the graph stubbed; scalar/saved: {load offset: answer rows} for one-load queries."""
        import bios_cpuset_fill_profile as fill

        def answer(table):
            def finder(instructions, edges, calls, partition, address):
                ((row,),) = [partition["words"]]
                (site,) = row["load_sites"]
                return (table or {}).get(site - address, [])
            return finder
        with patch.object(data_buffer, "_owner_graph", return_value=(({}, {}, {"words": []}), None)), \
                patch.object(fill, "scalar_control_words", answer(scalar)), \
                patch.object(fill, "saved_scalar_control_words", answer(saved)):
            return data_buffer.bios_controls(b"\0" * 0x44, A, b"[]", [], {}, words,
                                             sorted(words) if untyped is None else untyped, proof)

    def test_a_scalar_load_into_a_recorded_call_is_a_control(self):
        words = {self.WORD: (CONTROL, [A + 0x10])}
        scalar = {0x10: [[self.WORD, CONTROL, [[0x10, 0x12]]]]}
        self.assertEqual(self.classify(words, Proof(recorded(0x12)), scalar=scalar),
                         [[self.WORD, CONTROL, [[0x10, [0x12]]]]])

    def test_a_saved_load_reaching_two_recorded_calls_is_a_control(self):
        words = {self.WORD: (CONTROL, [A + 0x10])}
        saved = {0x10: [[self.WORD, CONTROL, [[0x10, [0x20, 0x16]]]]]}
        self.assertEqual(self.classify(words, Proof(recorded(0x16), recorded(0x20)), saved=saved),
                         [[self.WORD, CONTROL, [[0x10, [0x16, 0x20]]]]])
        # One of its calls not recorded: no control.
        self.assertEqual(self.classify(words, Proof(recorded(0x16)), saved=saved), [])

    def test_every_load_must_be_a_control_load(self):
        words = {self.WORD: (CONTROL, [A + 0x10, A + 0x18])}
        scalar = {0x10: [[self.WORD, CONTROL, [[0x10, 0x12]]]], 0x18: [[self.WORD, CONTROL, [[0x18, 0x1A]]]]}
        proof = Proof(recorded(0x12), recorded(0x1A))
        self.assertEqual(self.classify(words, proof, scalar=scalar),
                         [[self.WORD, CONTROL, [[0x10, [0x12]], [0x18, [0x1A]]]]])
        del scalar[0x18]
        self.assertEqual(self.classify(words, proof, scalar=scalar), [])

    def test_the_recorded_call_must_be_the_owners_cpuset_with_exactly_this_r2(self):
        words = {self.WORD: (CONTROL, [A + 0x10])}
        scalar = {0x10: [[self.WORD, CONTROL, [[0x10, 0x12]]]]}
        for name, record in (("none", None), ("other site", recorded(0x14)),
                             ("other control", recorded(0x12, CONTROL ^ 1)),
                             ("partly known control", dict(recorded(0x12), control=[CONTROL, 0])),
                             ("CpuFastSet", recorded(0x12, target=0x08141868)),
                             ("walked callee", recorded(0x12, nested=dict(callee=A, end=A + 4, depth=1)))):
            with self.subTest(record=name):
                proof = Proof() if record is None else Proof(record)
                self.assertEqual(self.classify(words, proof, scalar=scalar), [])

    def test_a_load_both_or_neither_recogniser_answers_or_a_foreign_answer_is_not_a_control(self):
        words = {self.WORD: (CONTROL, [A + 0x10])}
        row = [[self.WORD, CONTROL, [[0x10, 0x12]]]]
        proof = Proof(recorded(0x12))
        self.assertEqual(self.classify(words, proof, scalar={0x10: row},
                                       saved={0x10: [[self.WORD, CONTROL, [[0x10, [0x12]]]]]}), [])
        self.assertEqual(self.classify(words, proof), [])
        # An answer about another load, or one without a use.
        self.assertEqual(self.classify(words, proof, scalar={0x10: [[self.WORD, CONTROL, [[0x0E, 0x12]]]]}), [])
        self.assertEqual(self.classify(words, proof, saved={0x10: [[self.WORD, CONTROL, [[0x10, []]]]]}), [])

    def test_only_untyped_well_formed_fill_candidates_are_classified(self):
        scalar = {0x10: [[self.WORD, CONTROL ^ (1 << 24), [[0x10, 0x12]]]]}
        copy = {self.WORD: (CONTROL ^ (1 << 24), [A + 0x10])}
        self.assertEqual(self.classify(copy, Proof(recorded(0x12, CONTROL ^ (1 << 24))), scalar=scalar), [])
        # Every bit outside the count (0-20), fill (24) and width (26) bits is reserved: never a candidate.
        for bit in (*range(21, 24), 25, *range(27, 32)):
            value = CONTROL | 1 << bit
            with self.subTest(bit=bit):
                self.assertEqual(self.classify({self.WORD: (value, [A + 0x10])}, Proof(recorded(0x12, value)),
                                               scalar={0x10: [[self.WORD, value, [[0x10, 0x12]]]]}), [])
        # The widest well-formed value in the address domain is taken.
        widest = 0x051FFFFF
        self.assertEqual(self.classify({self.WORD: (widest, [A + 0x10])}, Proof(recorded(0x12, widest)),
                                       scalar={0x10: [[self.WORD, widest, [[0x10, 0x12]]]]}),
                         [[self.WORD, widest, [[0x10, [0x12]]]]])
        words = {self.WORD: (CONTROL, [A + 0x10])}
        self.assertEqual(self.classify(words, Proof(recorded(0x12)), untyped=[],
                                       scalar={0x10: [[self.WORD, CONTROL, [[0x10, 0x12]]]]}), [])

    def test_no_graph_no_summaries_or_the_policy_off_take_nothing(self):
        words = {self.WORD: (CONTROL, [A + 0x10])}
        proof = Proof(recorded(0x12))
        with patch.object(data_buffer, "_owner_graph", return_value=(None, "numeric hardware words require "
                                                                          "the exact complete owner graph")):
            self.assertEqual(data_buffer.bios_controls(b"\0" * 0x44, A, b"[]", [], {}, words, [self.WORD],
                                                       proof), [])
        with patch.object(data_buffer, "_owner_graph", side_effect=ValueError("graph refused")):
            self.assertEqual(data_buffer.bios_controls(b"\0" * 0x44, A, b"[]", [], {}, words, [self.WORD],
                                                       proof), [])
        with patch.object(data_buffer, "_owner_graph", side_effect=AssertionError("graph built")):
            no_summaries = Proof()
            no_summaries.bios_summaries = None
            self.assertEqual(data_buffer.bios_controls(b"\0" * 0x44, A, b"[]", [], {}, words, [self.WORD],
                                                       no_summaries), [])
            with patch.object(data_buffer.DEFAULT_CONTROLS, "enabled", False):
                self.assertEqual(data_buffer.bios_controls(b"\0" * 0x44, A, b"[]", [], {}, words, [self.WORD],
                                                           proof), [])

    def test_the_numeric_hardware_class_keeps_its_refusals(self):
        with patch.object(data_buffer, "_owner_graph", return_value=(None, "some refusal")), \
                self.assertRaisesRegex(ValueError, "^some refusal$"):
            data_buffer.numeric_hardware(b"\0" * 8, A, b"[]", [], {}, {}, set())


if __name__ == "__main__":
    unittest.main(verbosity=2)
