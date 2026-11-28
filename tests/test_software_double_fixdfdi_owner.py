"""Double to signed 64-bit conversion: caller entry, authored owner and the two-word ABI."""

import copy
from contextlib import redirect_stdout
import hashlib
import io
import json
import math
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import unittest
from unittest.mock import patch

import report_fixtures
import test_software_double_profile as fixture
from test_unit_double_add_parts import OriginalCPU

BASE, match, profile = fixture.BASE, fixture.match, fixture.profile
START, END, COUNT, SHA = profile.SIGNED_WIDE_OWNER
NAMES = profile.SIGNED_WIDE_BINDINGS
CALLER = """long long func_08000000(double start, double step)
{
    return (long long)(start + step);
}
"""
OWNER = """extern long long __fixunsdfdi(double value);

long long func_08142750(double value)
{
    if (value < 0)
        return -__fixunsdfdi(-value);
    return __fixunsdfdi(value);
}
"""


class SignedWideConversionTests(unittest.TestCase):
    setUpClass = classmethod(fixture.SoftwareDoubleTests.setUpClass.__func__)
    setUp = fixture.SoftwareDoubleTests.setUp
    indexes = fixture.SoftwareDoubleTests.indexes
    verify = fixture.SoftwareDoubleTests.verify
    binding = fixture.SoftwareDoubleTests.binding
    patched_rom = fixture.SoftwareDoubleTests.patched_rom
    native_report = fixture.SoftwareDoubleTests.native_report
    fixture = fixture.SoftwareDoubleTests.fixture

    def owner_index(self):
        self.indexes(2, 1)
        (self.root / "config/functions.json").write_bytes(self.mapping)
        (self.root / "symbols/functions.txt").write_bytes(self.index)

    def owner_report(self, source):
        (self.root / "src/08142750.c").write_text(source)
        argv = ["match.py", "--root", str(self.root), "--software-double-profile", profile.SELECTOR,
                f"0x{START:08X}"]
        with patch.object(sys, "argv", argv), patch.object(match, "ROOT", match.ROOT), \
                redirect_stdout(io.StringIO()):
            self.assertEqual(match.main(), 0)
        return (self.root / "docs/match/08142750.md").read_text()

    def test_compiler_generated_caller_binds_the_pinned_entry(self):
        self.fixture(CALLER)
        self.assertEqual(profile.OPERATIONS["__fixdfdi"], START)
        self.assertEqual(profile.call_target("__fixdfdi"), START)
        self.assertEqual(sorted(self.bindings.values()), ["__adddf3", "__fixdfdi"])
        site = next(site for site, name in self.bindings.items() if name == "__fixdfdi")
        self.assertEqual(self.calls[site], START)
        self.assertEqual(len(self.verify()), len(self.instructions))
        report = self.native_report()
        self.assertIn(profile.RUNTIME, report)
        opening, reading = self.patched_rom()
        with opening, reading:
            # the profile's own replay reads the report without the standing frame premise line
            plain = report_fixtures.uncarried(report)
            self.assertTrue(profile.report_matches(plain, self.root, BASE))
            self.assertFalse(profile.report_matches(plain.replace('"__fixdfdi"', '"__fixunsdfdi"'),
                                                    self.root, BASE))

    def test_caller_aliases_symbols_addends_and_forged_links_are_refused(self):
        self.fixture(CALLER)
        for name in ("func_08142750", "func_08142751", "func_08142752", "__fixdfdi_alias"):
            original = copy.deepcopy(self.original)
            next(s for s in original["symbols"] if s["name"] == "__fixdfdi")["name"] = name
            with self.subTest(alias=name), self.assertRaises(ValueError):
                self.binding(original)
        for key, value in (("section", 1), ("bind", 2), ("type", 1), ("value", 2)):
            original = copy.deepcopy(self.original)
            next(s for s in original["symbols"] if s["name"] == "__fixdfdi")[key] = value
            with self.subTest(symbol=key), self.assertRaises(ValueError):
                self.binding(original)
        for target in (START, START | 1, START + 2, END - 2):
            with self.subTest(target=target), self.assertRaises(ValueError):
                match.function_address_target(f"func_{target:08X}", json.loads(self.mapping),
                                              BASE, len(self.body), len(self.rom))
        site = next(site for site, name in self.bindings.items() if name == "__fixdfdi")
        altered = copy.deepcopy(self.linked)
        raw = bytearray(altered["text"])
        wrong = START + 2
        displacement = wrong - site - 4
        struct.pack_into("<HH", raw, site - BASE, 0xF000 | ((displacement >> 12) & 0x7FF),
                         0xF800 | ((displacement >> 1) & 0x7FF))
        altered["text"] = bytes(raw)
        next(s for s in altered["symbols"] if s["name"] == "__fixdfdi")["value"] = wrong | 1
        targets = {name: profile.OPERATIONS[name] for name in self.bindings.values()}
        with self.assertRaises(ValueError):
            match.linked_function_bytes(self.original, altered, "func_08000000", BASE,
                                        self.calls, targets, {}, double_bindings=self.bindings)
        with self.assertRaisesRegex(ValueError, "noncanonical addend"):
            self.fixture(assembly="push {lr}\nbl __fixdfdi+2\npop {r2}\nbx r2")

    def test_stale_runtime_or_missing_dependency_cannot_assert_the_entry(self):
        self.fixture(CALLER)
        stale = profile.RUNTIME.replace("fixunsdi-fixdi-mod-s16-closure-v10", "fixunsdi-mod-s16-closure-v9")
        self.assertNotEqual(stale, profile.RUNTIME)
        for key, value in (("runtime", stale),
                           ("dependencies", [row for row in self.manifest["dependencies"] if row[0] != START]),
                           ("calls", [record for record in self.manifest["calls"] if record[1] != "__fixdfdi"])):
            manifest = copy.deepcopy(self.manifest)
            manifest[key] = value
            with self.subTest(proof=key), self.assertRaises(ValueError):
                self.verify(manifest)

    def test_owner_identity_closure_and_restoring_abi(self):
        self.fixture(CALLER)
        body = self.rom[START-BASE:END-BASE]
        self.assertEqual((len(body), COUNT), (58, 20))
        self.assertEqual(hashlib.sha256(body).hexdigest(), SHA)
        self.assertEqual(body[0x1C:0x24], bytes(8))
        self.assertEqual({site: target for site, target in profile.EDGES if START <= site < END},
                         {site: profile.OPERATIONS[name] for site, name in NAMES.items()})
        self.assertIn(START, profile.UNSIGNED_CONVERSION_CLOSURE)
        entries, owner = profile.validate_span(body, START, self.rom, self.mapping, self.index)
        proof = profile.prove_unsigned_conversion_closure(self.rom, entries)[START]
        self.assertEqual(owner["instrs"], COUNT)
        self.assertEqual(proof["layout"]["instrs"], COUNT)
        self.assertEqual(proof["returns"], [END - 2])
        self.assertFalse(proof["writes"])
        self.assertFalse(proof["stack_reads"])
        calls = {site: profile.OPERATIONS[name] for site, name in NAMES.items()}
        instructions = match.verify_leaf_instructions(body, START, True, calls,
            double_context=(self.rom, self.mapping, self.index, NAMES))
        self.assertEqual(len(instructions), COUNT)
        manifest = profile.make_manifest(calls, START, NAMES, instructions)
        self.assertEqual(manifest["calls"], [[site - START, name] for site, name in sorted(NAMES.items())])
        self.assertEqual(len(profile.verify(body, START, self.rom, self.mapping, self.index, manifest)), COUNT)

    def test_closure_refuses_a_defective_body_pinned_under_its_own_hash(self):
        self.owner_index()
        for label, offset, old, new in (("callee-saved register", 0x34, b"\x30\xbc", b"\x50\xbc"),
                                        ("caller-memory write", 0x02, b"\x0d\x1c", b"\x01\x60"),
                                        ("unbalanced frame", 0x34, b"\x30\xbc", b"\x10\xbc")):
            rom = bytearray(self.runtime_rom)
            self.assertEqual(bytes(rom[START-BASE+offset:START-BASE+offset+2]), old)
            rom[START-BASE+offset:START-BASE+offset+2] = new
            rom = bytes(rom)
            owner = (START, END, COUNT, hashlib.sha256(rom[START-BASE:END-BASE]).hexdigest())
            identities = tuple(owner if row[0] == START else row for row in profile.IDENTITIES)
            with self.subTest(defect=label), patch.object(profile, "SIGNED_WIDE_OWNER", owner), \
                    patch.object(profile, "IDENTITIES", identities), self.assertRaises(ValueError):
                profile.verify_identity(rom, self.mapping, self.index)

    def test_owner_check_refuses_consistently_forged_calls_and_bindings(self):
        self.fixture(CALLER)
        body = self.rom[START-BASE:END-BASE]
        calls = {site: profile.OPERATIONS[name] for site, name in NAMES.items()}
        # Calls and bindings forged consistently with each other: every name resolves to its
        # call's target and every reserved target is bound, so the generic binding check
        # accepts each pair; the owner's five-binding check must still refuse it.
        forged = [({s: t for s, t in calls.items() if s != site}, {s: n for s, n in NAMES.items() if s != site})
                  for site in sorted(NAMES)]
        forged.append(({**calls, START+0x1C: profile.OPERATIONS["__negdi2"]}, {**NAMES, START+0x1C: "__negdi2"}))
        forged.append(({**calls, START+0x16: profile.OPERATIONS["__negdf2"], START+0x28: profile.OPERATIONS["__fixunsdfdi"]},
                       {**NAMES, START+0x16: "__negdf2", START+0x28: "__fixunsdfdi"}))
        forged.append(({**calls, START+0x1C: 0x08000200}, dict(NAMES)))
        for forged_calls, forged_names in forged:
            self.assertTrue(all(profile.call_target(n, START, s) == forged_calls[s] for s, n in forged_names.items()))
            self.assertEqual(set(forged_names), {s for s, t in forged_calls.items() if profile.reserved(t)})
            with self.subTest(forged=sorted(forged_calls.items())), self.assertRaises(ValueError):
                profile.verify_context(body, START, forged_calls, (self.rom, self.mapping, self.index, forged_names))

    def test_owner_bindings_spans_bodies_and_index_rows_are_pinned(self):
        self.fixture(CALLER)
        body = self.rom[START-BASE:END-BASE]
        calls = {site: profile.OPERATIONS[name] for site, name in NAMES.items()}
        for changed in ({START+0x28: "__negdi2"}, {START+0x16: "__fixunsdfsi"},
                        {START+0x16: "func_0814278C"}, {START+0x0A: "__gedf2"}):
            bindings = dict(NAMES)
            bindings.update(changed)
            with self.subTest(bindings=changed), self.assertRaisesRegex(ValueError, "five original"):
                profile.verify_context(body, START, calls, (self.rom, self.mapping, self.index, bindings))
        partial = dict(list(NAMES.items())[1:])
        with self.assertRaisesRegex(ValueError, "five original"):
            profile.verify_context(body, START, calls, (self.rom, self.mapping, self.index, partial))
        for lo, hi in ((START+2, END), (START, END-2), (START, END+2)):
            with self.subTest(span=(lo, hi)), self.assertRaises(ValueError):
                profile.validate_span(self.rom[lo-BASE:hi-BASE], lo, self.rom, self.mapping, self.index)
        for position in (0, 0x0B, 0x1C, len(body)-1):
            rom = bytearray(self.rom)
            rom[START-BASE+position] ^= 1
            with self.subTest(byte=position), self.assertRaises(ValueError):
                profile.validate_span(bytes(rom[START-BASE:END-BASE]), START, bytes(rom), self.mapping, self.index)
        entries = json.loads(self.mapping)
        for kind in ("count", "short", "mode", "duplicate", "overlap", "missing"):
            changed = copy.deepcopy(entries)
            row = next(e for e in changed if int(e["rom"], 16) == START)
            if kind == "count": row["instrs"] = 21
            elif kind == "short": row["end"] = f"0x{END-2:08X}"
            elif kind == "mode": row["mode"] = "arm"
            elif kind == "duplicate": changed.append(copy.deepcopy(row))
            elif kind == "overlap": changed.append(dict(row, rom=f"0x{START+2:08X}"))
            else: changed.remove(row)
            with self.subTest(index=kind), self.assertRaises(ValueError):
                profile.validate_span(body, START, self.rom, json.dumps(changed).encode(), self.index)
        for index in (self.index.replace(f"{END:08X} 58 20".encode(), f"{END:08X} 58 21".encode()),
                      self.index + f"{START:08X} {END:08X} 58 20 return\n".encode()):
            self.assertNotEqual(index, self.index)
            with self.assertRaises(ValueError):
                profile.validate_span(body, START, self.rom, self.mapping, index)

    def test_owner_report_source_replay_and_generated_helpers(self):
        self.owner_index()
        report = self.owner_report(OWNER)
        self.assertIn(f"{END-START}/{END-START} bytes", report)
        self.assertIn(profile.RUNTIME, report)
        # the profile's own replay reads the report without the standing frame premise line
        report = report_fixtures.uncarried(report)
        self.assertTrue(profile.report_matches(report, self.root, START))
        self.assertFalse(profile.report_matches(report.replace('"__negdf2"', '"__negdi2"'), self.root, START))
        runner = match.Runner(match.DEFAULT_CC, root=self.root, timeout=120)
        source = self.root / "src/08142750.c"
        explicit = OWNER.replace("extern long long __fixunsdfdi(double value);",
                                 "extern long long __fixunsdfdi(double value);\n"
                                 "extern long long __negdi2(long long value);").replace(
                                     "return -__fixunsdfdi(-value);", "return __negdi2(__fixunsdfdi(-value));")
        pasted = "#define CAT(a,b) a ## b\nextern int CAT(__lt,df2)(double,double);\n" + OWNER
        # Each of these links to the ROM body with the five original bindings; only the
        # generated-helper check refuses them.
        negated = OWNER.replace("extern long long __fixunsdfdi(double value);",
                                "extern long long __fixunsdfdi(double value);\n"
                                "extern double __negdf2(double value);").replace(
                                    "return -__fixunsdfdi(-value);", "return -__fixunsdfdi(__negdf2(value));")
        compared = OWNER.replace("extern long long __fixunsdfdi(double value);",
                                 "extern long long __fixunsdfdi(double value);\n"
                                 "extern int __ltdf2(double a, double b);").replace(
                                     "if (value < 0)", "if (__ltdf2(value, 0.0) < 0)")
        for label, text in (("calls __negdi2", explicit), ("declares a pasted __ltdf2", pasted),
                            ("calls __negdf2", negated), ("calls __ltdf2", compared)):
            source.write_text(text)
            with self.subTest(source=label):
                self.assertFalse(profile.report_matches(report, self.root, START))
                with runner.workspace() as work:
                    _, _, original = match.compile_object(runner, work, self.args, self.root, START,
                                                          "src/08142750.c")
                    with self.assertRaisesRegex(ValueError, "compiler-generated"):
                        profile.object_bytes(runner, work, self.args, original, START,
                                             self.mapping, self.runtime_rom, self.index)
        source.write_text(OWNER)
        with runner.workspace() as work:
            _, _, original = match.compile_object(runner, work, self.args, self.root, START, "src/08142750.c")
            renamed = copy.deepcopy(original)
            next(s for s in renamed["symbols"] if s["name"] == "__fixunsdfdi")["name"] = "__fixdfdi"
            with self.assertRaisesRegex(ValueError, "recursive or intra-function"):
                match.call_bindings(renamed, f"func_{START:08X}", START, self.mapping, len(self.runtime_rom),
                                    self.runtime_rom, double_bindings={}, double_index=self.index)

    def test_selected_upstream_member(self):
        cc = Path(os.path.expandvars(match.DEFAULT_CC))
        checkout = Path(os.environ.get("FFTA_AGBCC_SOURCE", cc.parents[1]))
        source = checkout / "libgcc/libgcc2.c"
        old_cc = cc.with_name("old_agbcc")
        if not source.is_file() or not old_cc.is_file():
            self.skipTest("FFTA_AGBCC_SOURCE and old_agbcc are required for the upstream build")
        runner = match.Runner(str(old_cc), root=self.root, timeout=120)
        with runner.workspace() as work:
            location = Path(work)
            for command in ((self.args.cpp, "-undef", "-nostdinc", "-I", checkout / "ginclude", "-DL_fixdfdi",
                             source, "-o", location / "f.i"),
                            (old_cc, *self.args.flags.split(), location / "f.i", "-o", location / "f.s"),
                            (self.args.assembler, "-mthumb-interwork", location / "f.s", "-o", location / "f.o")):
                subprocess.run(command, check=True, capture_output=True, timeout=120)
            original = match.elf_image((location / "f.o").read_bytes())
            sites = {}
            for table in original["relocations"]:
                symbols = original["symbol_tables"][original["sections"][table][6]]
                for offset, info in struct.iter_unpack("<II", original["section_data"][table]):
                    self.assertEqual(info & 255, 10)
                    sites[START + offset] = symbols[info >> 8]["name"]
            self.assertEqual(sites, NAMES)
            targets = {name: profile.OPERATIONS[name] for name in NAMES.values()}
            linked = match.link_typed_targets(runner, work, self.args, "__fixdfdi", START, targets, set())
        self.assertEqual(linked["text"][:END-START], self.runtime_rom[START-BASE:END-BASE])
        self.assertEqual(hashlib.sha256(linked["text"][:END-START]).hexdigest(), SHA)

    def test_two_word_argument_two_word_result_truncation_and_call_abi(self):
        from unicorn import UC_HOOK_CODE
        cpu = OriginalCPU(self, self.runtime_rom)
        values = {0.0, -0.0, 0.5, -0.5, 0.999999, -0.999999, 1.0, -1.0, 2.75, -2.75,
                  float(-(1 << 63)), math.nextafter(float(1 << 63), 0.0), math.nextafter(float(-(1 << 63)), 0.0)}
        for exponent in range(63):
            boundary = float(1 << exponent)
            for value in (boundary, math.nextafter(boundary, 0.0), math.nextafter(boundary, math.inf)):
                if value < float(1 << 63):
                    values.update((value, -value))
        # Low result words with the sign bit set, and results whose high word matters.
        values.update(sign * float((1 << 31) + change) for sign in (-1, 1) for change in (-1, 0, 1))
        values.update(sign * float((1 << 32) + change) for sign in (-1, 1) for change in (-1, 0, 1))
        rng = random.Random(START)
        values.update(rng.uniform(-1, 1) * 2.0 ** rng.randint(0, 62) for _ in range(256))
        visited = []
        def observe(machine, pc, size, site):
            visited.append(site)
        for site in NAMES:
            cpu.uc.hook_add(UC_HOOK_CODE, observe, user_data=site, begin=site, end=site)
        positive = [START+0x0A, START+0x16]
        negative = [START+0x0A, START+0x28, START+0x2C, START+0x30]
        for value in sorted(values):
            expected = math.trunc(value)
            self.assertTrue(-(1 << 63) <= expected < (1 << 63))
            bits, = struct.unpack(">Q", struct.pack(">d", value))
            with self.subTest(value=value):
                results = set()
                for spare, fill in (((0, 0), 0xa5), ((0xdeadbeef, 0x7ff80000), 0x5a)):
                    visited.clear()
                    lo, hi = cpu.invoke(START, (bits >> 32, bits & 0xffffffff, *spare), fill=fill)
                    results.add((hi << 32) | lo)
                    self.assertEqual(visited, negative if value < 0 else positive)
                self.assertEqual(results, {expected & ((1 << 64) - 1)})


if __name__ == "__main__":
    unittest.main()
