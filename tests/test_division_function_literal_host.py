"""Function-literal owners in the division leaf retry (signed_remainder_leaf_profile.LITERALS).

An owner with function literals takes main's function-literal path: the frameless function-address proof, then
the function-literal buffer proofs. Inside the retry those two buffer proofs host the runtime summaries: a call
named by a compiler runtime binds to its pinned entry, and every summarised site carries its numeric record. The
frameless proof binds no runtime. Natural C callers are compiled with the fixed agbcc and linked beside assembled
callees, as in test_signed_remainder_leaf.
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
sys.path.insert(0, str(ROOT / "tests"))
import match
import match_evidence as evidence
import data_buffer_profile as data_buffer
import runtime_summary_profile as runtime_summary
import signed_remainder_leaf_profile as leaf
# Modules, not their classes: importing a TestCase class would make it run here again.
import test_data_buffer_calls as data_calls
import test_signed_remainder_leaf as base

A = base.A
HEADER = base.HEADER
DECLARATIONS = ("extern void func_08000400(u16 value, u16 *out);\n"
                "extern void func_08000500(void (*hook)(void));\n"
                "extern void func_08000600(void);\n")
# A buffer callee, a callee that takes a function's address (the literal), and that function.
CALLEES = [("func_08000400", base.STORES), ("func_08000500", "bx lr"), ("func_08000600", "bx lr")]
BODY = "{\n    u16 buffer[4];\n\n    func_08000400(value, buffer);\n    func_08000500(func_08000600);\n%s}\n"
OWNERS = {
    # No typed data: verify_function_buffers.
    "udiv": (HEADER + DECLARATIONS + "u32 func_08000200(u32 value)\n" +
             BODY % "    return buffer[0] + value / 264;\n",
             evidence.FUNCTION_BUFFER_SCHEMA,
             "division evidence excludes literal, switch and thunk combinations",
             ("call 0x08000220 (0x08000200+0x20) __udivsi3: divisor 264 (nonzero-u32-constant-divisor); "
              "dead scratch discarded: none",),
             '* function address manifest: `{"calls":[[12,"func_08000400"],[18,"func_08000500"],[32,"__udivsi3"]],'
             '"data":[],"functions":[[48,"func_08000600"]]}`'),
    # Typed data beside the literal: the data-buffer proof's function-literal path; two runtimes.
    "signed": (HEADER + DECLARATIONS + "u32 func_08000200(int value)\n" +
               BODY % "    data_02000000[0] = buffer[3];\n    return buffer[0] + value / 10 + value % 7;\n",
               data_buffer.FUNCTION_SCHEMA,
               "signed quotient excludes other runtime, literal, switch and thunk profiles",
               ("call 0x08000226 (0x08000200+0x26) __divsi3: divisor 10 (positive-signed32-constant-divisor); "
                "dead scratch discarded: none",
                "call 0x08000230 (0x08000200+0x30) __modsi3: divisor 7 (positive-signed32-constant-divisor); "
                "dead scratch discarded: none"),
               '* data buffer manifest: `{"calls":[[12,"func_08000400"],[18,"func_08000500"],[38,"__divsi3"],'
               '[48,"__modsi3"]],"data":[[68,"data_02000000",0]],"functions":[[64,"func_08000600"]]}`'),
    "umod": (HEADER + DECLARATIONS + "u32 func_08000200(u32 value)\n" +
             BODY % "    data_02000000[1] = value % 40;\n    return buffer[0];\n",
             data_buffer.FUNCTION_SCHEMA,
             "unsigned remainder excludes other runtime, switch, function and thunk profiles",
             ("call 0x0800021C (0x08000200+0x1C) __umodsi3: divisor 40 (nonzero-u32-constant-divisor); "
              "dead scratch discarded: none",),
             '* data buffer manifest: `{"calls":[[12,"func_08000400"],[18,"func_08000500"],[28,"__umodsi3"]],'
             '"data":[[52,"data_02000000",0]],"functions":[[48,"func_08000600"]]}`'),
}
OLD = "signed remainder leaf summary excludes other runtimes and function literals"
VARIABLE = HEADER + DECLARATIONS + "u32 func_08000200(u32 value, u32 divisor)\n" + \
    BODY % "    return buffer[0] + value / divisor;\n"
SWITCH = HEADER + DECLARATIONS + "u32 func_08000200(u32 value, u32 phase)\n" + BODY % (
    "    switch (phase) {\n    case 0:\n        return value / 10;\n    case 1:\n        return buffer[1];\n"
    "    case 2:\n        return 7;\n    case 3:\n        return buffer[2] + 1;\n    case 4:\n"
    "        return value / 3;\n    }\n    return buffer[0];\n")


def bl(site, target):
    """The two halfwords of a Thumb BL at site to target."""
    displacement = target - (site + 4)
    return struct.pack("<HH", 0xF000 | (displacement >> 12) & 0x7FF, 0xF800 | (displacement >> 1) & 0x7FF)


@unittest.skipUnless(data_calls.tools_present(), "fixed compiler and ARM tools required")
class FunctionLiteralHostTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.runtime = base.approved_rom()
        if cls.runtime is None:
            raise unittest.SkipTest("FFTA_ROM must reference the approved ROM")
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="division_function_literal_", dir=scratch)
        cls.base = Path(cls.temporary.name)
        cls.owners = {name: cls.fixture(name, source) for name, (source, *_) in OWNERS.items()}

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    @classmethod
    def fixture(cls, name, source):
        return base.build(cls.base / name, source, CALLEES, runtime=cls.runtime)

    def test_literal_owners_are_admitted_on_the_function_literal_buffer_proofs(self):
        for name, (source, schema, exclusion, sites, manifest) in OWNERS.items():
            root = self.owners[name]
            with self.subTest(owner=name):
                code, output, report = base.run(root)
                self.assertEqual(code, 0, output)
                self.assertIn("verdict MATCH - byte identical", output)
                self.assertEqual(data_calls.verification(report), schema)
                lines = [line[len(leaf.DIVISION_LINE):] for line in report.splitlines()
                         if line.startswith(leaf.DIVISION_LINE)]
                self.assertTrue(lines[0].startswith(f"`{leaf.DIVISION_SUMMARY_SCHEMA}` "), lines)
                self.assertEqual(lines[1:], list(sites))
                # Each summarised site keeps its compiler name in the manifest.
                self.assertIn(manifest, report.splitlines())
                code, output, _ = base.run(root, "--check-report", "--no-write")
                self.assertEqual(code, 0, output)
                self.assertIn("identical to the saved docs/match/08000200.md", output)
                forged = report.replace(sites[0], sites[0].replace("divisor ", "divisor 1", 1))
                self.assertNotEqual(forged, report)
                with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
                    self.assertTrue(evidence.report_matches(report, str(root), A))
                    self.assertFalse(evidence.report_matches(forged, str(root), A))
                    # Without the host the report does not replay.
                    with patch.object(leaf.LITERALS, "enabled", False):
                        self.assertFalse(evidence.report_matches(report, str(root), A))

    def test_the_disabled_host_restores_the_exclusion(self):
        for name, (source, schema, exclusion, sites, manifest) in OWNERS.items():
            with self.subTest(owner=name), patch.object(leaf.LITERALS, "enabled", False):
                code, output = base.cli(self.owners[name])
                self.assertEqual(code, f"compile failed:\n{exclusion}{leaf.DIVISION_RETRY}{OLD}")

    def test_a_site_without_a_numeric_record_refuses(self):
        # The frameless proof refuses first (it binds no runtime); the function-buffer proof then refuses the
        # variable divisor.
        root = self.fixture("variable", VARIABLE)
        refusal = "compile failed:\ndivision evidence excludes literal, switch and thunk combinations" \
                  f"{leaf.DIVISION_RETRY}division runtime requires its canonical versioned proof; " \
                  "function-buffer proof: unsigned division leaf requires a CFG-proven nonzero constant in r1 at 08000220"
        with patch.object(leaf.premise.POLICY, "enabled", False):
            code, output = base.cli(root)
        self.assertEqual(code, refusal, output)
        # With reviewed reasons on, the same refusal asks for one (test_division_premises).
        code, output = base.cli(root)
        self.assertTrue(code.startswith(f"{refusal}{leaf.premise.RETRY}0x08000200 is admitted, "), code)

    def test_a_table_beside_literals_stays_refused(self):
        # The retry's link relinks the literals beside the table (owner_switch_literal_profile), and the
        # function-literal schema then refuses an owner without a typed object.
        code, output = base.cli(self.fixture("switch", SWITCH))
        self.assertEqual(code, "compile failed:\ndivision evidence excludes literal, switch and thunk combinations"
                               f"{leaf.DIVISION_RETRY}switch evidence excludes object, callback and runtime-thunk "
                               "bindings; owner-switch function literals: data-buffer evidence requires typed named "
                               "object relocations")

    @staticmethod
    def owner(root):
        """(ROM, the owner's indexed bytes, the function mapping) of a built tree."""
        rom = (root / "baserom.bin").read_bytes()
        mapping = (root / "config/functions.json").read_bytes()
        (owner,) = [entry for entry in json.loads(mapping) if int(entry["rom"], 16) == A]
        return rom, rom[A - match.ROM_BASE:int(owner["end"], 16) - match.ROM_BASE], mapping

    def bindings(self, root, calls, functions=(), **options):
        rom, span, mapping = self.owner(root)
        manifest = {"calls": [list(record) for record in calls], "data": [],
                    "functions": [list(record) for record in functions]}
        return match.function_address_bindings(span, A, rom, mapping, None, manifest, **options)

    def test_a_runtime_name_binds_only_on_the_host_inside_the_retry(self):
        root = self.owners["udiv"]
        calls = ((12, "func_08000400"), (18, "func_08000500"), (32, "__udivsi3"))
        functions = ((48, "func_08000600"),)
        with self.assertRaisesRegex(ValueError, "^function address requires a canonical addressed function$"):
            self.bindings(root, calls, functions, allow_call_thunks=True)
        with self.assertRaisesRegex(ValueError, "^leaf runtime bindings require the division leaf retry's"):
            self.bindings(root, calls, functions, allow_call_thunks=True, leaf_runtimes=True)
        with leaf.activated():
            bound, literals = self.bindings(root, calls, functions, allow_call_thunks=True, leaf_runtimes=True)
            self.assertEqual(bound[A + 32], leaf.ENTRIES["__udivsi3"])
            self.assertEqual(literals, {48: ("func_08000600", 0x08000601)})
            # The addressed spelling, and a literal word naming a runtime, still refuse.
            with self.assertRaisesRegex(ValueError, "^division runtime requires its canonical versioned proof$"):
                self.bindings(root, calls[:2] + ((32, "func_08142AB0"),), functions,
                              allow_call_thunks=True, leaf_runtimes=True)
            with self.assertRaisesRegex(ValueError, "^division runtime requires its canonical versioned proof$"):
                self.bindings(root, calls, ((48, "func_08142AB0"),), allow_call_thunks=True, leaf_runtimes=True)
            with patch.object(leaf.LITERALS, "enabled", False), \
                    self.assertRaisesRegex(ValueError, "^leaf runtime bindings require"):
                self.bindings(root, calls, functions, allow_call_thunks=True, leaf_runtimes=True)
            with self.assertRaisesRegex(ValueError, "leaf runtime bindings require"):
                self.bindings(root, calls, functions, allow_call_thunks=True, leaf_runtimes=1)

    def test_the_frameless_proof_binds_no_runtime(self):
        rom, span, mapping = self.owner(self.owners["udiv"])
        with leaf.activated():
            for name, refusal in (("__udivsi3", "function address requires a canonical addressed function"),
                                  ("func_08142AB0", "division runtime requires its canonical versioned proof")):
                manifest = {"calls": [[12, "func_08000400"], [18, "func_08000500"], [32, name]], "data": [],
                            "functions": [[48, "func_08000600"]]}
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, f"^{refusal}$"):
                    match.verify_function_addresses(span, A, rom, mapping, None, manifest)

    def test_a_summary_needs_a_direct_bl_to_the_exact_entry(self):
        entry = leaf.ENTRIES["__udivsi3"]
        rom = bytearray(0x100)
        rom[0x10:0x14] = bl(0x08000010, entry)
        rom[0x20:0x24] = bl(0x08000020, entry + 2)
        rom[0x30:0x34] = bl(0x08000030, 0x08000000)
        rom[0x40:0x44] = struct.pack("<HH", 0x4718, 0x46C0)
        # A BL prefix followed by a BLX suffix (0xE800) carrying the right low bits: only the suffix test refuses it.
        prefix, suffix = struct.unpack("<HH", bl(0x08000050, entry))
        rom[0x50:0x54] = struct.pack("<HH", prefix, suffix & 0x07FF | 0xE800)
        rom = bytes(rom)
        self.assertTrue(leaf.direct_call(rom, 0x08000010, entry))
        self.assertTrue(leaf.direct_call(rom, 0x08000030, 0x08000000))
        for site, target in ((0x08000020, entry), (0x08000010, entry + 2), (0x08000040, entry),
                             (0x08000050, entry), (0x080000FE, entry), (0x07FFFFFE, entry), (None, entry)):
            with self.subTest(site=site, target=target):
                self.assertFalse(leaf.direct_call(rom, site, target))
        with leaf.activated():
            summaries = leaf.summaries(rom, b"[]", b"")
        with patch.object(runtime_summary.RuntimeSummaries, "call", return_value="summarised") as call:
            self.assertEqual(summaries.call(None, entry, {}, None, {}, (), site=0x08000010), "summarised")
            self.assertEqual(call.call_count, 1)
            for site in (0x08000020, 0x08000040):
                with self.subTest(site=site), self.assertRaisesRegex(
                        ValueError, "^runtime summary requires a direct BL to the exact runtime entry$"):
                    summaries.call(None, entry, {}, None, {}, (), site=site)
            self.assertEqual(call.call_count, 1)

    def test_a_leaf_index_is_the_function_literal_proof_s_inside_the_retry(self):
        rom, _, mapping = self.owner(self.owners["udiv"])
        index = (self.owners["udiv"] / "symbols/functions.txt").read_bytes()
        refusal = "^a leaf runtime index is the function-literal buffer proof's, inside the leaf retry$"
        with self.assertRaisesRegex(ValueError, refusal):
            match.FunctionBufferCallProof(rom, mapping, stack_arguments=True, leaf_index=index)
        with leaf.activated():
            proof = match.FunctionBufferCallProof(rom, mapping, stack_arguments=True, leaf_index=index)
            self.assertTrue(leaf.is_summaries(proof.runtime_summaries))
            for make in (lambda: match.BufferCallProof(rom, mapping, stack_arguments=True, leaf_index=index),
                         lambda: match.FunctionBufferCallProof(rom, mapping, stack_arguments=True, leaf_index=index,
                                                               copy_helper_index=index)):
                with self.assertRaisesRegex(ValueError, refusal):
                    make()
            with patch.object(leaf.LITERALS, "enabled", False), self.assertRaisesRegex(ValueError, refusal):
                match.FunctionBufferCallProof(rom, mapping, stack_arguments=True, leaf_index=index)

    def test_the_replay_schemas(self):
        for schema, expected in ((evidence.FUNCTION_BUFFER_SCHEMA, True), (data_buffer.FUNCTION_SCHEMA, True),
                                 (evidence.STACK_BUFFER_SCHEMA, True), (data_buffer.SCHEMA, True),
                                 (evidence.SCHEMA, False)):
            report = f"* verification: `{schema}`\n"
            with self.subTest(schema=schema):
                self.assertEqual(leaf.replayable(report), expected)
                with patch.object(leaf.LITERALS, "enabled", False):
                    self.assertEqual(leaf.replayable(report),
                                     expected and schema in (evidence.STACK_BUFFER_SCHEMA, data_buffer.SCHEMA))
                with patch.object(leaf.POLICY, "enabled", False):
                    self.assertFalse(leaf.replayable(report))


if __name__ == "__main__":
    unittest.main()
