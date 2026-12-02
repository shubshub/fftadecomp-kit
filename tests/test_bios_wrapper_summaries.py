"""GBA BIOS SWI wrapper summaries in the plain bounded-buffer walk (#192).

Fixtures are assembled Thumb owners with the eight wrappers at their exact
ROM addresses; no game ROM is needed.
"""
import ast
import hashlib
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
sys.path.insert(0, str(ROOT / "tools"))
import match
import match_evidence as evidence
import bios_wrapper_summary_profile as bios

BASE = match.ROM_BASE
CALLEE = BASE + 0x100
INNER = BASE + 0x200
WRAPPERS = {
    0x08141860: "ArcTan2", 0x08141864: "BgAffineSet", 0x08141868: "CpuFastSet",
    0x0814186C: "CpuSet", 0x08141870: "Div", 0x08141874: "DivRem",
    0x0814187C: "DivArmRem", 0x08141898: "Sqrt",
}
BODIES = {
    "ArcTan2": "svc #0x0a\nbx lr", "BgAffineSet": "svc #0x0e\nbx lr",
    "CpuFastSet": "svc #0x0c\nbx lr", "CpuSet": "svc #0x0b\nbx lr",
    "Div": "svc #6\nbx lr", "DivRem": "svc #6\nadds r0, r1, #0\nbx lr",
    "DivArmRem": "svc #7\nadds r0, r1, #0\nbx lr", "Sqrt": "svc #8\nbx lr",
}
EPILOGUE = "add sp, #{frame}\npop {{r4, r5, r6}}\npop {{r1}}\nbx r1"
# The three premises, pinned verbatim: every report that applies a summary states them.
GBATEK_PREMISE = ("* buffer BIOS premise: GBATEK (BIOS Functions): each routine returns to its wrapper, "
                  "preserves SP, and reads and writes caller memory only through the spans its documented "
                  "arguments describe (so the caller frame at or above SP only through those spans)")
OUTPUTS_PREMISE = ("* buffer BIOS premise: no routine leaves an address of the caller frame in any register "
                   "except, for a memory routine, R0 or R1 when that register carried one in; GBATEK "
                   "documents no output register of the memory routines, so this is trusted, not proved")
TRUSTED_PREMISE = ("* buffer BIOS premise: R4-R11 are preserved across each summarised call; nothing of the "
                   "routine is inspected, so this is trusted, not proved")
PREMISE_LINES = [GBATEK_PREMISE, OUTPUTS_PREMISE, TRUSTED_PREMISE]
# The weaker outputs premise of a report with a non-argument register that carried a local address in.
OUTPUTS_NON_ARGUMENT_PREMISE = ("* buffer BIOS premise: no routine leaves an address of the caller frame in any "
                                "register except, for a memory routine, a register that carried one in (R0 or R1, "
                                "or a non-argument R3 or R12); GBATEK documents no output register of the memory "
                                "routines, so this is trusted, not proved")


def owner(body, frame=8, after="movs r0, #0"):
    """push, a local frame, the body, a kill of R0/R1, and a balanced return."""
    return (f"push {{r4, r5, r6, lr}}\nsub sp, #{frame}\nadds r4, r0, #0\nadds r5, r1, #0\n"
            f"{body}\n{after}\n" + EPILOGUE.format(frame=frame))


# The owner hands &local (entry-SP offset -16 of its 4-word frame) to the callee at 0x100.
OWNER_PASSES_LOCAL = ("push {r4, lr}\nsub sp, #8\nmov r0, sp\nbl callee\nmovs r0, #0\nadd sp, #8\npop {r4}\n"
                      "pop {r1}\nbx r1")


def own_fill(control="movs r2, #1\nlsls r2, r2, #24\nadds r2, #16", source="mov r0, sp\nmovs r1, #5\nstrh r1, [r0]\n"
             "movs r1, #6\nlsls r1, r1, #24\n", after="movs r0, #0", stored=True, tail=""):
    """A walked callee that (``stored``) writes the owner's halfword through R0 and then calls CpuSet with
    a halfword of its own 4-word frame (entry-SP offset -16) as the source and 0x06000000 as the destination."""
    store = "movs r1, #0\nstrh r1, [r0]\n" if stored else ""
    return (f"push {{r4, lr}}\nsub sp, #8\n{store}{source}{control}\nbl CpuSet\n{after}\n"
            f"{tail}add sp, #8\npop {{r4}}\npop {{r1}}\nbx r1")


def fill(control="movs r2, #1\nlsls r2, r2, #24\nadds r2, #16", source="mov r0, sp",
         target="CpuSet", after="movs r0, #0", frame=8, before=""):
    """The 0800DAB8 shape: a local fill value, an external destination in R5."""
    return owner(f"{before}\n{source}\nmovs r1, #0\nstrh r1, [r0]\nadds r1, r5, #0\n{control}\n"
                 f"bl {target}", frame=frame, after=after)


# rv-nbown's probes of a callee with a pending nested call while a later pass restores the ledgers (F1) and with
# two nested calls (F2).  The callee's own fill of 0x06000000 from its halfword at entry-SP -16, and a local copy
# of 16 halfwords (32 bytes) INTO its frame from -16: past its 8 allocated bytes, over its saved R4/LR and into
# the caller's frame.
NESTED_PROLOGUE = "push {r4, lr}\nsub sp, #8\nmovs r1, #0\nstrh r1, [r0]\n"
NESTED_EPILOGUE = "add sp, #8\npop {r4}\npop {r1}\nbx r1"
NESTED_GOOD_FILL = ("mov r0, sp\nmovs r1, #5\nstrh r1, [r0]\nmovs r1, #6\nlsls r1, r1, #24\nmovs r2, #1\n"
                    "lsls r2, r2, #24\nadds r2, #16\nbl CpuSet\nmovs r0, #0\n")
NESTED_BAD_COPY = "mov r1, sp\nmovs r0, #6\nlsls r0, r0, #24\nmovs r2, #16\nbl CpuSet\nmovs r0, #0\nmovs r1, #0\n"
# The callee then hands its own local to INNER.
NESTED_PASS_INNER = "mov r0, sp\nbl inner\nmovs r0, #0\n"
INNER_READS = "ldrh r1, [r0]\nbx lr"
# Overwrites R0 unread, then lets its own SP escape to memory: refused, then alias-free (the dead-register rule).
INNER_ESCAPES = "movs r0, #0\nmov r1, sp\nstr r1, [r4]\nbx lr"
OUTSIDE = "buffer access is unaligned or outside allocated local words"


# An owner-frame address handed down to a walked callee's memory-wrapper call (NESTED_OWNER_POLICY).  The owner
# passes R0 = 0x06000000 and R1 = &its halfwords at entry-SP -16 (8 allocated bytes, then its saved R4 and LR); its
# BL is at 0x0800000A and returns to 0x0800000E.  The two callees are 0813C0EC's, from the ROM: 0813EC64 copies 4
# halfwords INTO the owner's `u16 position[4]` and returns with R1 unwritten (`pop {r0}; bx r0`), the owner writing
# R1 at 0x0813C9FA; 0813EF38 copies them OUT of it (R0 <- R1) and its `pop {r0}` writes R0.
def owner_hands(after="movs r1, #0", before="", passes="mov r1, sp", epilogue="pop {r4}\npop {r1}\nbx r1"):
    return (f"push {{r4, lr}}\nsub sp, #8\n{before}movs r0, #6\nlsls r0, r0, #24\n{passes}\nbl callee\n{after}\n"
            f"movs r0, #0\nadd sp, #8\n{epilogue}")


HANDED_BL = BASE + 0xA
COPY_IN = "push {lr}\nmovs r2, #4\nbl CpuSet\npop {r0}\nbx r0"
COPY_OUT = ("push {lr}\nadds r2, r0, #0\nadds r0, r1, #0\nadds r2, #16\nadds r1, r2, #0\nmovs r2, #4\nbl CpuSet\n"
            "pop {r0}\nbx r0")
# The callee only hands R0 and R1 on to INNER, and returns.
PASSES_ON = "push {lr}\nbl inner\npop {r0}\nbx r0"
OWNER_READ = ("buffer callee 0x0814186C: R1 carried an owner-frame pointer into BIOS CpuSet and is not written before "
              "any read, call or return on every path from 0x0800000E in the owner 0x08000000")


def callee_read(start, function="0x08000100"):
    return (r"buffer callee 0x0814186C: R1 carried an owner-frame pointer into BIOS CpuSet and is not written "
            rf"before any read or call on every path from 0x{start:08X} in {function}")


def thumb_cfg(data, address):
    """(bytes, instructions, edges, returns) of straight-line Thumb ``data``: every `bx` is a return."""
    decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
    decoder.detail = True
    instructions = {item.address: item for item in decoder.disasm(data, address)}
    edges = {where: () if item.mnemonic == "bx" else (where + item.size,) for where, item in instructions.items()}
    return data, instructions, edges, frozenset(where for where, item in instructions.items()
                                                 if item.mnemonic == "bx")


class BiosWrapperSummaryTests(unittest.TestCase):
    def setUp(self):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix="bios_wrappers_", dir=scratch)
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        environment = patch.dict(os.environ, {"FFTA_ROM": str(self.root / "baserom.bin")})
        environment.start()
        self.addCleanup(environment.stop)

    def build(self, caller, callee="bx lr", bodies=None, rows=None, inner=None):
        """``inner``: a third function at 0x200 (INNER), for walks two callees deep."""
        bodies = dict(BODIES, **(bodies or {}))
        functions = ("caller", "callee") + (("inner",) if inner is not None else ())
        labels = [label for name in (*functions, *WRAPPERS.values()) for label in (name, name + "_end")]
        text = (".syntax unified\n.arch armv4t\n.thumb\n.text\n.global " + ", ".join(labels) + "\n"
                f"caller:\n{caller}\n.align 2\n.ltorg\ncaller_end:\n.org 0x100\ncallee:\n{callee}\ncallee_end:\n")
        if inner is not None:
            text += f".org 0x200\ninner:\n{inner}\ninner_end:\n"
        for address, name in sorted(WRAPPERS.items()):
            text += f".org 0x{address - BASE:x}\n{name}:\n{bodies[name]}\n{name}_end:\n"
        assembly = self.root / "fixture.s"
        assembly.write_text(text)
        for command in (
            ["arm-none-eabi-as", "-mthumb-interwork", str(assembly), "-o", str(self.root / "f.o")],
            ["arm-none-eabi-ld", "-Ttext=0x08000000", "-e", "caller", str(self.root / "f.o"),
             "-o", str(self.root / "f.elf")],
            ["arm-none-eabi-objcopy", "-O", "binary", "--only-section=.text",
             str(self.root / "f.elf"), str(self.root / "baserom.bin")],
        ):
            subprocess.run(command, check=True, capture_output=True)
        image = match.elf_image((self.root / "f.elf").read_bytes())
        symbols = {symbol["name"]: symbol["value"] for symbol in image["symbols"]}
        names = (*functions, *WRAPPERS.values())
        entries = rows if rows is not None else [
            {"rom": f"0x{symbols[name]:08X}", "end": f"0x{symbols[name + '_end']:08X}", "mode": "thumb"}
            for name in names]
        self.rom = (self.root / "baserom.bin").read_bytes()
        self.mapping = json.dumps(entries).encode()
        self.body = self.rom[:symbols["caller_end"] - BASE]
        return symbols

    def walk(self, caller, callee="bx lr", *, stack_arguments=False, bios_wrappers=True, **options):
        self.build(caller, callee, **options)
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=stack_arguments,
                                      loop_replay=True, bios_wrappers=bios_wrappers)
        match.verify_leaf_instructions(self.body, BASE, True, buffer_proof=proof,
                                       call_resolver=proof.target, incoming_narrow_reads=True)
        return proof

    def refused(self, pattern, caller, callee="bx lr", **options):
        with self.assertRaisesRegex(ValueError, pattern):
            self.walk(caller, callee, **options)

    def memory(self, proof):
        return proof.bios_summaries.manifest()["memory_sites"]

    # Admitted shapes -----------------------------------------------------------

    def test_cpuset_fill_from_a_local_halfword_records_its_site(self):
        proof = self.walk(fill())
        (site,) = self.memory(proof)
        self.assertEqual((site["routine"], site["source"], site["destination"], site["unit"],
                          site["count"], site["killed"]), ("CpuSet", [-24, 2], None, 2, None, [0]))
        self.assertEqual(site["control"], [0x01000010, 0xFFFFFFFF ^ 0x01000010])
        self.assertEqual(proof.dependencies, {0x0814186C: bytes.fromhex("0bdf7047")})
        summary, gbatek, outputs, trusted, manifest = proof.bios_summary_lines()
        self.assertTrue(summary.startswith("* buffer BIOS summaries: `gba-bios-swi-wrapper-summaries-v1` "))
        self.assertIn("spans from r2 bits proved over the owner CFG, with known bits in r4-r11 surviving calls "
                      "under the conditional ordinary returning ABI", summary)
        self.assertEqual([gbatek, outputs, trusted], PREMISE_LINES)
        self.assertEqual(proof.bios_summaries.manifest()["premises"],
                         [line.split(": ", 1)[1] for line in PREMISE_LINES])
        self.assertTrue(manifest.startswith("* buffer BIOS manifest: `"))
        self.assertEqual(json.loads(manifest.split("`")[1])["memory_sites"], [site])
        self.assertEqual(json.loads(manifest.split("`")[1])["wrappers"], [[0x0814186C, "CpuSet", 0x0B, "0bdf7047"]])
        self.assertEqual(proof.bios_summaries.manifest()["schema"], "gba-bios-swi-wrapper-summaries-v1")

    def test_unknown_width_needs_a_whole_aligned_word(self):
        unknown = "movs r3, #1\nlsls r3, r3, #24\nadds r2, r6, #0\norrs r2, r3"
        (site,) = self.memory(self.walk(fill(unknown)))
        self.assertEqual((site["source"], site["unit"]), ([-24, 4], 4))
        self.refused(r"buffer access is unaligned", fill(unknown, source="mov r0, sp\nadds r0, #2"))
        # Bit 26 known clear: a halfword unit at SP+2 is admitted.
        clear = fill(source="mov r0, sp\nadds r0, #2")
        self.assertEqual(self.memory(self.walk(clear))[0]["source"], [-22, 2])

    def test_zero_extended_byte_control_is_proved(self):
        control = "ldrb r2, [r4]\nmovs r3, #1\nlsls r3, r3, #24\norrs r2, r3"
        (site,) = self.memory(self.walk(fill(control)))
        self.assertEqual((site["unit"], site["control"][1] & (1 << 26)), (2, 1 << 26))
        proof = self.walk(fill(control))
        self.assertEqual(proof.bios_summaries.manifest()["bit_rules"], bios.cpuset.ZERO_EXTENSION_RULES)
        self.assertEqual(json.loads(proof.bios_summary_lines()[-1].split("`")[1])["bit_rules"],
                         bios.cpuset.ZERO_EXTENSION_RULES)

    def test_cpufastset_fill_source_is_one_word(self):
        (site,) = self.memory(self.walk(fill("ldr r2, =0x01001000", target="CpuFastSet")))
        self.assertEqual((site["routine"], site["source"], site["unit"]), ("CpuFastSet", [-24, 4], 4))

    def test_copy_into_and_out_of_a_local_area(self):
        # The 0812AAC8 shape: 10 halfwords into a 20-byte local, then back out.
        body = ("adds r0, r4, #0\nmov r1, sp\nmovs r2, #10\nbl CpuSet\n"
                "mov r0, sp\nadds r1, r5, #0\nmovs r2, #10\nbl CpuSet")
        sites = self.memory(self.walk(owner(body, frame=20)))
        self.assertEqual(sorted(((s["source"], s["destination"], s["count"], s["killed"]) for s in sites), key=repr),
                         [(None, [-36, 20], 10, [1]), ([-36, 20], None, 10, [0])])
        words = "adds r0, r4, #0\nmov r1, sp\nmovs r2, #1\nlsls r2, r2, #26\nadds r2, #5\nbl CpuSet\nmovs r1, #0"
        (site,) = self.memory(self.walk(owner(words, frame=20)))
        self.assertEqual((site["destination"], site["unit"]), ([-36, 20], 4))

    def test_cpufastset_local_destination_needs_blocks_of_eight(self):
        body = "adds r0, r4, #0\nmov r1, sp\nmovs r2, #{}\nbl CpuFastSet\nmovs r1, #0"
        (site,) = self.memory(self.walk(owner(body.format(8), frame=32)))
        self.assertEqual(site["destination"], [-48, 32])
        self.refused(r"not a multiple of eight", owner(body.format(4), frame=32))
        self.refused(r"outside allocated local words", owner(body.format(16), frame=32))
        # Bit 26 is CpuSet's width bit; in a CpuFastSet control it is reserved.
        wide = body.format(1).replace("movs r2, #1", "movs r2, #1\nlsls r2, r2, #26\nadds r2, #8")
        self.refused(r"BIOS control word sets a reserved bit", owner(wide, frame=32))

    def test_bgaffineset_external_source_local_destination(self):
        body = "adds r0, r4, #0\nmov r1, sp\nmovs r2, #1\nbl BgAffineSet\nmovs r1, #0"
        (site,) = self.memory(self.walk(owner(body, frame=16)))
        self.assertEqual((site["routine"], site["source"], site["destination"], site["count"]),
                         ("BgAffineSet", None, [-32, 16], 1))
        local = "mov r0, sp\nadd r1, sp, #20\nmovs r2, #1\nbl BgAffineSet\nmovs r1, #0"
        (site,) = self.memory(self.walk(owner(local, frame=36)))
        self.assertEqual((site["source"], site["destination"], site["killed"]), ([-52, 20], [-32, 16], [0, 1]))

    def test_register_alias_killed_through_a_branch_and_pop(self):
        # The 0801A320 shape: the branch reaches an epilogue whose POP writes R0.
        body = fill(after="b done\ndone:", frame=8)
        body = body.replace("pop {r4, r5, r6}\npop {r1}\nbx r1", "pop {r4, r5, r6}\npop {r0}\nbx r0")
        self.assertEqual(self.memory(self.walk(body))[0]["killed"], [0])

    def test_scalar_wrappers_with_pointer_words_in_a_walked_callee(self):
        # The 081227F8 shape: &local in the outgoing area makes the callee walked;
        # the callee calls each scalar wrapper with scalars only.
        caller = ("push {r4, lr}\nsub sp, #12\nadd r0, sp, #8\nstr r0, [sp]\nmovs r0, #1\n"
                  "bl callee\nadd sp, #12\npop {r4}\npop {r0}\nbx r0")
        callee = ("push {r4, lr}\nmovs r0, #4\nbl Sqrt\nmovs r1, #3\nbl Div\nmovs r1, #3\n"
                  "bl DivRem\nmovs r1, #3\nbl DivArmRem\nmovs r1, #3\nbl ArcTan2\npop {r4}\npop {r1}\nbx r1")
        proof = self.walk(caller, callee, stack_arguments=True)
        scalar = proof.bios_summaries.manifest()["scalar_sites"]
        self.assertEqual(sorted(site["routine"] for site in scalar),
                         ["ArcTan2", "Div", "Div remainder", "DivArm remainder", "Sqrt"])
        self.assertTrue(all(site["depth"] == 1 and site["untouched_incoming_slots"] == [[8, -12]] and
                            site["pointer_words"] == [-20] for site in scalar))
        self.assertIn(CALLEE, proof.dependencies)
        # Uninspected: R4-R11 survival across each wrapper is trusted, as for any uninspected call.
        self.assertEqual(proof.callee_trusted[CALLEE],
                         frozenset({0x08141898, 0x08141870, 0x08141874, 0x0814187C, 0x08141860}))
        self.assertFalse({0x08141898, 0x08141870} & proof.callee_clobbers.keys())

    def test_scalar_wrapper_at_the_owner_call_with_a_pointer_word(self):
        caller = ("push {r4, lr}\nsub sp, #12\nadd r0, sp, #8\nstr r0, [sp]\nmovs r0, #9\n"
                  "bl Sqrt\nadd sp, #12\npop {r4}\npop {r1}\nbx r1")
        proof = self.walk(caller, stack_arguments=True)
        (site,) = proof.bios_summaries.manifest()["scalar_sites"]
        self.assertEqual((site["depth"], site["untouched_incoming_slots"]), (0, [[0, -12]]))
        self.assertNotIn("bit_rules", json.loads(proof.bios_summary_lines()[-1].split("`")[1]))
        self.assertEqual(proof.bios_summary_lines()[1:4], PREMISE_LINES)

    def test_a_wrapper_without_a_live_pointer_stays_an_ordinary_call(self):
        caller = "push {r4, lr}\nmovs r0, #9\nbl Sqrt\nbl CpuSet\npop {r4}\npop {r1}\nbx r1"
        proof = self.walk(caller)
        self.assertFalse(proof.bios_summaries.observed())
        self.assertEqual((proof.dependencies, proof.bios_summary_lines()), ({}, []))

    def test_fingerprints_without_a_summary_are_unchanged(self):
        caller = owner("mov r0, sp\nbl callee", frame=8)
        callee = "movs r1, #0\nstrh r1, [r0]\nmovs r0, #0\nbx lr"
        plain = self.walk(caller, callee, bios_wrappers=False)
        summarised = self.walk(caller, callee)
        self.assertEqual(plain.fingerprint(), summarised.fingerprint())
        self.assertEqual(summarised.bios_summary_lines(), [])
        honest = self.walk(fill())
        fingerprint = honest.fingerprint()
        honest.bios_summaries.memory.clear()
        self.assertNotEqual(fingerprint, honest.fingerprint())

    # Refused shapes ------------------------------------------------------------

    def test_without_the_opt_in_the_wrapper_is_walked_and_refused(self):
        self.refused(r"buffer callee 0x0814186C: non-leaf calls and interrupts require linked CFG",
                     fill(), bios_wrappers=False)

    def test_wrapper_bytes_and_rows_must_be_exact(self):
        for body in ("svc #0x0c\nbx lr", "svc #0x0b\nbx r0", "movs r0, #0\nbx lr", "svc #0x0b\nbx r1"):
            with self.subTest(body=body):
                self.refused(r"buffer callee 0x0814186C: BIOS CpuSet summary requires the exact indexed "
                             r"wrapper bytes", fill(), bodies={"CpuSet": body})
        self.refused(r"Div remainder summary requires the exact", owner(
            "add r0, sp, #4\nstr r0, [sp]\nmovs r0, #9\nbl DivRem", frame=8),
            bodies={"DivRem": "svc #6\nbx lr\nmov r8, r8"}, stack_arguments=True)
        symbols = self.build(fill())
        rows = [{"rom": f"0x{symbols[n]:08X}", "end": f"0x{symbols[n + '_end']:08X}", "mode": "thumb"}
                for n in ("caller", "callee", *WRAPPERS.values())]
        overlapping = rows + [{"rom": "0x0814186E", "end": "0x08141870", "mode": "thumb"}]
        self.refused(r"overlaps another span", fill(), rows=overlapping)
        missing = [row for row in rows if row["rom"] != "0x0814186C"]
        self.refused(r"not unique aligned Thumb ROM code", fill(), rows=missing)

    def test_an_interior_address_is_not_a_wrapper(self):
        self.refused(r"^buffer call target is not unique aligned Thumb ROM code$",
                     fill().replace("bl CpuSet", "bl CpuSet + 2"))

    def test_scalar_wrappers_refuse_register_pointers(self):
        for register in ("r0", "r1", "r2", "r3"):
            with self.subTest(register=register):
                self.refused(r"buffer callee 0x08141898: scalar BIOS wrapper refuses a tracked local "
                             r"pointer in R0-R3, R12 or LR", owner(f"mov {register}, sp\nbl Sqrt", frame=8,
                                                                   after="movs r0, #0\nmovs r1, #0\nmovs r2, #0\nmovs r3, #0"))
        self.refused(r"scalar BIOS wrapper refuses", owner("mov r12, sp\nmovs r0, #1\nbl ArcTan2", frame=8))

    def test_memory_wrappers_refuse_pointers_outside_r0_r1(self):
        self.refused(r"BIOS memory wrapper refuses a local pointer outside R0, R1 and the non-argument R3 "
                     r"and R12", fill(control="mov r2, sp"))
        # R3 and R12 are no arguments: a local address there is admitted only when it is dead after the
        # call, and here it is still live at the return.
        for register in ("r3", "r12"):
            with self.subTest(register=register):
                self.refused(rf"buffer callee 0x0814186C: R{register[1:]} carried a local pointer into BIOS "
                             rf"CpuSet and is not written before any read, call or return",
                             fill(before=f"mov {register}, sp"))

    def test_memory_wrappers_are_summarised_only_at_the_owner_call(self):
        caller = owner("mov r0, sp\nbl callee", frame=8)
        callee = ("push {r4, lr}\nmovs r1, #0\nstrh r1, [r0]\nmovs r2, #1\nlsls r2, r2, #24\n"
                  "bl CpuSet\nmovs r0, #0\npop {r4}\npop {r1}\nbx r1")
        self.refused(r"buffer callee 0x08000100: buffer callee 0x0814186C: BIOS memory wrapper is "
                     r"summarised only at the owner's own call", caller, callee)

    # A walked callee's own memory-wrapper calls (NESTED_OWN_POLICY) -------------

    def test_a_walked_callees_own_fill_is_discharged_over_its_cfg(self):
        # The 0810EC04 shape: the owner hands &local to a callee, which writes it and then fills an
        # external destination from a halfword of its own frame.
        proof = self.walk(OWNER_PASSES_LOCAL, own_fill(), stack_arguments=True)
        (site,) = self.memory(proof)
        self.assertEqual((site["routine"], site["source"], site["destination"], site["unit"], site["count"],
                          site["killed"]), ("CpuSet", [-16, 2], None, 2, None, [0]))
        self.assertEqual(site["control"], [0x01000010, 0xFFFFFFFF ^ 0x01000010])
        self.assertEqual(site["nested"], dict(callee=CALLEE, end=CALLEE + len(self.callee_bytes()), depth=1))
        self.assertTrue(CALLEE < site["site"] < site["nested"]["end"])
        self.assertFalse(proof.bios_summaries.pending or proof.bios_summaries.nested_pending)
        self.assertEqual(proof.inspected_frames, [])
        summary, gbatek, outputs, trusted, manifest, nested = proof.bios_summary_lines()
        self.assertEqual([gbatek, outputs, trusted], PREMISE_LINES)
        self.assertEqual(summary, f"* buffer BIOS summaries: `{bios.SCHEMA}` {bios.CONTRACT}")
        self.assertEqual(json.loads(manifest.split("`")[1])["memory_sites"], [site])
        self.assertEqual(nested, f"* buffer BIOS nested call: CpuSet at 0x{site['site']:08X} is the own call of "
                                 f"walked callee 0x{CALLEE:08X} (span end 0x{site['nested']['end']:08X}, walk "
                                 "depth 1): every local address it receives is in that callee's own frame "
                                 "(offsets from its entry SP), and the call is discharged over that callee's "
                                 "complete CFG by the owner rule's control-word, span and kill proofs, with the "
                                 "callee as the owner of its frame")

    def callee_bytes(self):
        rows = {int(row["rom"], 16): int(row["end"], 16) for row in json.loads(self.mapping)}
        return self.rom[CALLEE - BASE:rows[CALLEE] - BASE]

    def test_an_owner_call_has_no_nested_key_or_line(self):
        proof = self.walk(fill())
        (site,) = self.memory(proof)
        self.assertNotIn("nested", site)
        self.assertFalse([line for line in proof.bios_summary_lines()
                          if line.startswith("* buffer BIOS nested call")])

    def test_a_callee_two_deep_is_the_owner_of_its_own_frame(self):
        # The owner's address goes through the callee to the inner function, which fills from its own halfword.
        callee = "push {r4, lr}\nbl inner\nmovs r0, #0\npop {r4}\npop {r1}\nbx r1"
        proof = self.walk(OWNER_PASSES_LOCAL, callee, inner=own_fill(), stack_arguments=True)
        (site,) = self.memory(proof)
        self.assertEqual((site["nested"]["callee"], site["nested"]["depth"], site["source"]), (INNER, 2, [-16, 2]))

    def test_an_owner_address_handed_down_is_not_the_callees_own_call(self):
        # The callee passes the owner's own address on as the CpuSet source: not the callee's own call, but
        # one with an owner-frame address (NESTED_OWNER_POLICY); with that policy off it keeps the refusal.
        callee = ("push {r4, lr}\nmovs r1, #6\nlsls r1, r1, #24\nmovs r2, #1\nlsls r2, r2, #24\nadds r2, #2\n"
                  "bl CpuSet\nmovs r0, #0\npop {r4}\npop {r1}\nbx r1")
        proof = self.walk(OWNER_PASSES_LOCAL, callee, stack_arguments=True)
        (site,) = self.memory(proof)
        self.assertEqual((site["source"], site["destination"], site["killed"], site["nested"]["frame"],
                          site["nested"]["walks"]), ([-16, 2], None, [0], "owner", [[0, [[CALLEE, site["site"] + 4]]]]))
        with patch.object(bios.NESTED_OWNER_POLICY, "enabled", False):
            self.refused(r"buffer callee 0x08000100: buffer callee 0x0814186C: BIOS memory wrapper is "
                         r"summarised only at the owner's own call", OWNER_PASSES_LOCAL, callee,
                         stack_arguments=True)

    def test_an_owner_address_inside_an_inner_walk_keeps_the_refusal(self):
        # The callee hands its OWN local to the inner function, whose CpuSet then receives an address of a
        # frame other than its own while the callee's frame walk is still running: still refused.
        callee = ("push {r4, lr}\nsub sp, #8\nmovs r1, #0\nstrh r1, [r0]\nmov r0, sp\nbl inner\nmovs r0, #0\n"
                  "add sp, #8\npop {r4}\npop {r1}\nbx r1")
        inner = ("push {r4, lr}\nmovs r1, #6\nlsls r1, r1, #24\nmovs r2, #1\nlsls r2, r2, #24\nadds r2, #2\n"
                 "bl CpuSet\nmovs r0, #0\npop {r4}\npop {r1}\nbx r1")
        self.refused(r"buffer callee 0x08000200: buffer callee 0x0814186C: BIOS memory wrapper is "
                     r"summarised only at the owner's own call", OWNER_PASSES_LOCAL, callee, inner=inner,
                     stack_arguments=True)

    def test_the_nested_frame_is_the_innermost_running_frame_walk(self):
        self.build(fill())
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True,
                                      bios_wrappers=True)
        summaries = proof.bios_summaries
        self.assertIsNone(summaries.nested_frame(proof, CALLEE + 4))
        proof.inspected_frames = [(BASE, BASE + 0x20), (CALLEE, CALLEE + 0x20)]
        self.assertEqual(summaries.nested_frame(proof, CALLEE + 4), (CALLEE, CALLEE + 0x20))
        for site in (CALLEE - 2, CALLEE + 0x20, BASE + 4):
            with self.subTest(site=site):
                self.assertIsNone(summaries.nested_frame(proof, site))
        with patch.object(bios.NESTED_OWN_POLICY, "enabled", False):
            self.assertIsNone(summaries.nested_frame(proof, CALLEE + 4))
        summaries.owner = (b"", BASE, {}, {})
        self.assertIsNone(summaries.nested_frame(proof, CALLEE + 4))
        # A proof built without the base constructor has no running frame walk.
        self.assertIsNone(bios.BiosWrapperSummaries().nested_frame(object(), CALLEE + 4))

    def test_the_policy_object_restores_the_nested_refusal(self):
        with patch.object(bios.NESTED_OWN_POLICY, "enabled", False):
            self.refused(r"buffer callee 0x08000100: buffer callee 0x0814186C: BIOS memory wrapper is "
                         r"summarised only at the owner's own call", OWNER_PASSES_LOCAL, own_fill(),
                         stack_arguments=True)
        # Without the stack-argument walk the callee's own frame is walked without the proof: unchanged.
        self.refused(r"buffer callee 0x08000100: stack aliases cannot cross calls in caller-clobbered registers",
                     OWNER_PASSES_LOCAL, own_fill())

    def test_nested_calls_keep_every_owner_obligation(self):
        # Each refusal is the owner rule's, raised when the callee's own frame walk ends.
        prefix = r"buffer callee 0x08000100: buffer callee 0x0814186C: "
        local_copy = "mov r1, sp\nmovs r0, #6\nlsls r0, r0, #24\n"
        for name, callee, pattern in (
                ("span past the callee's frame", own_fill(source=local_copy, control="movs r2, #16", stored=False),
                 "buffer access is unaligned or outside allocated local words"),
                ("unknown control", own_fill(source=local_copy, control="adds r2, r4, #0", stored=False),
                 "BIOS copy source or local destination requires the whole control word on every path"),
                ("carried register read", own_fill(after="adds r3, r0, #0\nmovs r0, #0\nmovs r3, #0"),
                 "R0 carried a local pointer into BIOS CpuSet and is not written before any read, call or "
                 "return"),
                ("local in R2", own_fill(control="mov r2, sp"),
                 "BIOS memory wrapper refuses a local pointer outside R0, R1 and the non-argument R3 and R12"),
                # The span checks the depth-0 test_spans_refuse_pointer_words_return_words_and_overlap makes, on
                # the callee's own frame (8 local bytes at entry-SP -16..-9, then its saved R4 and LR).
                ("source span past the callee's frame",
                 own_fill(source="mov r0, sp\nmovs r1, #6\nlsls r1, r1, #24\n", control="movs r2, #16",
                          stored=False), "buffer access is unaligned or outside allocated local words"),
                ("source span over a pointer-bearing word",
                 own_fill(source="add r0, sp, #4\nstr r0, [sp]\nmov r0, sp\nmovs r1, #6\nlsls r1, r1, #24\n",
                          stored=False), "BIOS source span overlaps a pointer-bearing local word"),
                ("destination over a pointer-bearing word",
                 own_fill(source="add r1, sp, #4\nstr r1, [sp]\nmovs r0, #6\nlsls r0, r0, #24\nmov r1, sp\n",
                          control="movs r2, #2", after="movs r1, #0", stored=False),
                 "BIOS destination span overlaps a pointer-bearing local word"),
                ("destination over a return-carrying word",
                 own_fill(source="mov r0, lr\nstr r0, [sp]\nmovs r0, #6\nlsls r0, r0, #24\nmov r1, sp\n",
                          control="movs r2, #2", after="movs r1, #0", stored=False),
                 "BIOS destination span overlaps a return-carrying local word"),
                ("source and destination overlap",
                 own_fill(source="mov r0, sp\nmov r1, sp\nadds r1, #2\n", control="movs r2, #2",
                          after="movs r0, #0\nmovs r1, #0", stored=False),
                 "BIOS local source and destination overlap")):
            with self.subTest(name=name):
                self.refused(prefix + pattern, OWNER_PASSES_LOCAL, callee, stack_arguments=True)

    def test_a_nested_call_that_stays_pending_refuses(self):
        self.build(OWNER_PASSES_LOCAL, own_fill())
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True,
                                      bios_wrappers=True)
        key = (CALLEE + 0x10, 0x0814186C, -16, None, ((False, False, True),) * 4, (), ())
        proof.bios_summaries.nested_pending[key] = (CALLEE, CALLEE + 0x30, 1)
        self.assertTrue(proof.bios_summaries.observed())
        for method in ("fingerprint", "bios_summary_lines"):
            with self.subTest(method=method), self.assertRaisesRegex(ValueError, "in a walked callee was not "
                                                                                 "discharged"):
                getattr(proof, method)()
        # Another function's walk does not discharge it, and the owner's finish leaves it pending.
        proof.bios_summaries.finish_nested(self.body, BASE, {}, {})
        proof.bios_summaries.finish(self.body, BASE, {}, {})
        self.assertIn(key, proof.bios_summaries.nested_pending)
        # Its own callee's walk with another span end refuses rather than discharge it.
        with self.assertRaisesRegex(ValueError, "BIOS nested call frame is not its callee's complete span"):
            proof.bios_summaries.finish_nested(b"\x00" * 0x20, CALLEE, {}, {})
        # A site that is not the callee's direct wrapper BL refuses in the callee's terms.
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        data = self.callee_bytes()
        instructions = {item.address: item for item in decoder.disasm(data, CALLEE)}
        edges = {address: (address + item.size,) if address + item.size in instructions else ()
                 for address, item in instructions.items()}
        proof.bios_summaries.nested_pending.clear()
        proof.bios_summaries.nested_pending[(CALLEE, 0x0814186C, -16, None, ((False, False, True),) * 4, (), ())] = \
            (CALLEE, CALLEE + len(data), 1)
        with self.assertRaisesRegex(ValueError, "BIOS CpuSet site is not its direct BL in the walked callee CFG"):
            proof.bios_summaries.finish_nested(data, CALLEE, instructions, edges)

    def test_an_aborted_pass_drops_its_nested_records(self):
        # Loop replay: a nested record made by the aborted joined pass never enters the evidence.
        self.build(OWNER_PASSES_LOCAL, own_fill())
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True,
                                      bios_wrappers=True)
        with self.assertRaisesRegex(ValueError, "snapshot of all five"):
            proof.bios_summaries.restore(proof.bios_summaries.copy()[:4])
        calls = []
        original = match.BufferCallProof._check_arguments

        def aborted(self, address, *args, replay, **context):
            # Only the walk of the callee is aborted once (its wrapper call takes no _check_arguments pass).
            calls.append((address, replay))
            if address == CALLEE and not replay:
                self.bios_summaries.nested_pending["stale"] = (CALLEE, CALLEE + 2, 1)
                raise match._LoopReplayRequired()
            return original(self, address, *args, replay=replay, **context)
        with patch.object(match.BufferCallProof, "_check_arguments", aborted):
            proof.check_arguments(CALLEE, {match.ARM_REG_R0: -8}, [(False, False, True)] * 2, {},
                                  frozenset(), site=BASE + 4)
        self.assertEqual([call for call in calls if call[0] == CALLEE], [(CALLEE, False), (CALLEE, True)])
        self.assertNotIn("stale", proof.bios_summaries.nested_pending)
        (site,) = self.memory(proof)
        self.assertEqual(site["nested"]["callee"], CALLEE)

    def test_a_refused_inspection_the_dead_register_rule_replaces_leaves_no_record(self):
        # The callee writes R0 (its own &local) before reading the owner's address, makes its nested CpuSet
        # call, and then lets its own frame address escape to memory: the inspection refuses after the nested
        # record, the dead-register rule turns the call into an alias-free one, and the record goes with it.
        escape = "mov r1, sp\nstr r1, [r4]\n"
        callee = own_fill(stored=False, tail=escape)
        self.build(OWNER_PASSES_LOCAL, callee)
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True,
                                      bios_wrappers=True, dead_registers=True)
        match.verify_leaf_instructions(self.body, BASE, True, buffer_proof=proof, call_resolver=proof.target,
                                       incoming_narrow_reads=True)
        self.assertTrue(proof.dead_registers.calls)
        self.assertFalse(proof.bios_summaries.observed())
        self.assertEqual(proof.bios_summary_lines(), [])
        proof.fingerprint()
        # Without the dead-register rule the same callee refuses outright.
        self.refused(r"buffer callee 0x08000100: unsupported stack-alias use or escape", OWNER_PASSES_LOCAL,
                     callee, stack_arguments=True)

    # A pending nested call across a restore of the ledgers (F1, rv-nbown) ------------------------

    def replayed_inner(self):
        """A patch that makes the first pass over INNER require a loop replay, and the calls it saw."""
        original = match.BufferCallProof._check_arguments
        seen = []

        def aborted(proof, address, *args, replay, **context):
            seen.append((address, replay))
            if address == INNER and not replay:
                raise match._LoopReplayRequired()
            return original(proof, address, *args, replay=replay, **context)
        return patch.object(match.BufferCallProof, "_check_arguments", aborted), seen

    def dead_register_walk(self, callee, inner):
        self.build(OWNER_PASSES_LOCAL, callee, inner=inner)
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True,
                                      bios_wrappers=True, dead_registers=True)
        match.verify_leaf_instructions(self.body, BASE, True, buffer_proof=proof, call_resolver=proof.target,
                                       incoming_narrow_reads=True)
        return proof

    def test_a_pending_nested_call_survives_a_loop_replay_restore(self):
        # The callee's own fill is pending when INNER's first pass restores the ledgers for its replay: the fill
        # is still discharged (and recorded) when the callee's walk ends, and a bad copy still refuses.
        patcher, seen = self.replayed_inner()
        with patcher:
            proof = self.walk(OWNER_PASSES_LOCAL, NESTED_PROLOGUE + NESTED_GOOD_FILL + NESTED_PASS_INNER +
                              NESTED_EPILOGUE, inner=INNER_READS, stack_arguments=True)
        self.assertIn((INNER, True), seen)
        (site,) = self.memory(proof)
        self.assertEqual(site["nested"]["callee"], CALLEE)
        patcher, seen = self.replayed_inner()
        with patcher, self.assertRaisesRegex(ValueError, OUTSIDE):
            self.walk(OWNER_PASSES_LOCAL, NESTED_PROLOGUE + NESTED_BAD_COPY + NESTED_PASS_INNER + NESTED_EPILOGUE,
                      inner=INNER_READS, stack_arguments=True)
        self.assertIn((INNER, True), seen)
        # Without the replay the same bad copy refuses too.
        self.refused(OUTSIDE, OWNER_PASSES_LOCAL, NESTED_PROLOGUE + NESTED_BAD_COPY + NESTED_PASS_INNER +
                     NESTED_EPILOGUE, inner=INNER_READS, stack_arguments=True)

    def test_a_pending_nested_call_survives_a_dead_register_restore(self):
        # No mock: INNER's refused inspection is replaced by the dead-register rule, which restores the ledgers to
        # the snapshot taken at that call; the callee's own pending CpuSet must survive it.
        proof = self.dead_register_walk(NESTED_PROLOGUE + NESTED_GOOD_FILL + NESTED_PASS_INNER + NESTED_EPILOGUE,
                                        INNER_ESCAPES)
        self.assertTrue(proof.dead_registers.calls)
        (site,) = self.memory(proof)
        self.assertEqual(site["nested"]["callee"], CALLEE)
        with self.assertRaisesRegex(ValueError, OUTSIDE):
            self.dead_register_walk(NESTED_PROLOGUE + NESTED_BAD_COPY + NESTED_PASS_INNER + NESTED_EPILOGUE,
                                    INNER_ESCAPES)

    # Two nested calls in one callee (F2, rv-nbown) ------------------------------------------------

    def test_every_nested_call_of_one_callee_is_discharged(self):
        proof = self.walk(OWNER_PASSES_LOCAL, NESTED_PROLOGUE + NESTED_GOOD_FILL + NESTED_GOOD_FILL +
                          NESTED_EPILOGUE, stack_arguments=True)
        sites = self.memory(proof)
        self.assertEqual(len(sites), 2)
        self.assertEqual(len({site["site"] for site in sites}), 2)
        self.assertEqual({site["nested"]["callee"] for site in sites}, {CALLEE})
        # A good fill then a copy past the frame: the second call is proved too, and refuses.
        self.refused(OUTSIDE, OWNER_PASSES_LOCAL, NESTED_PROLOGUE + NESTED_GOOD_FILL + NESTED_BAD_COPY +
                     NESTED_EPILOGUE, stack_arguments=True)
        # The bad copy first, then a good fill.
        self.refused(OUTSIDE, OWNER_PASSES_LOCAL, NESTED_PROLOGUE + NESTED_BAD_COPY + NESTED_GOOD_FILL +
                     NESTED_EPILOGUE, stack_arguments=True)

    def test_a_nested_call_inside_an_enclosing_frame_walk_belongs_to_the_innermost(self):
        # The callee hands its own local to INNER, which fills from ITS OWN halfword: the frame stack holds
        # [callee, inner] at the call, and the innermost is the owner of the call.
        inner = "push {r4, lr}\nsub sp, #8\nldrh r1, [r0]\n" + NESTED_GOOD_FILL + NESTED_EPILOGUE
        proof = self.walk(OWNER_PASSES_LOCAL, NESTED_PROLOGUE + NESTED_PASS_INNER + NESTED_EPILOGUE, inner=inner,
                          stack_arguments=True)
        (site,) = self.memory(proof)
        self.assertEqual((site["nested"]["callee"], site["nested"]["depth"]), (INNER, 2))

    def test_report_replay_binds_the_nested_call(self):
        proof = self.walk(OWNER_PASSES_LOCAL, own_fill(), stack_arguments=True)
        lines = proof.bios_summary_lines()
        nested = lines[-1]
        self.assertTrue(self.accepted(self.report(proof), stack_arguments=True))
        for name, edited in (("no nested line", lines[:-1]),
                             ("nested line twice", lines + [nested]),
                             ("depth edited", lines[:-1] + [nested.replace("walk depth 1", "walk depth 2")]),
                             ("callee edited", lines[:-1] + [nested.replace(f"0x{CALLEE:08X}", f"0x{INNER:08X}")]),
                             ("manifest without nested", lines[:4] + [lines[4].replace('"nested":', '"nest":')]
                              + lines[5:])):
            with self.subTest(edit=name):
                self.assertNotEqual(edited, lines)
                self.assertFalse(self.accepted(self.report(proof, lines=edited), stack_arguments=True))
        with patch.object(bios.NESTED_OWN_POLICY, "enabled", False):
            self.assertFalse(self.accepted(self.report(proof), stack_arguments=True))

    # An owner-frame address handed down to a walked callee's memory-wrapper call (NESTED_OWNER_POLICY) --------

    def owner_line(self, site, nested, walks):
        entered = " then ".join(f"0x{call:08X} to 0x{function:08X}" for function, call in nested["chain"])
        return (f"* buffer BIOS nested call: CpuSet at 0x{site:08X} in walked callee 0x{nested['callee']:08X} "
                f"(span end 0x{nested['end']:08X}, walk depth {nested['depth']}) receives addresses of the frame of "
                f"the owner 0x{BASE:08X} (offsets from its entry SP), handed down by the BLs {entered}: the control "
                "word is proved over that callee's complete CFG and the spans in the owner's allocated local words "
                f"by the owner rule's proofs, and {walks}, each return of a callee going on after the BL that "
                "entered it")

    def test_an_owner_frame_destination_is_proved_through_the_callee_return(self):
        # 0813EC64: R1 is still the owner's address when the callee returns; the owner writes it at once.
        proof = self.walk(owner_hands(), COPY_IN, stack_arguments=True)
        (site,) = self.memory(proof)
        end = CALLEE + len(self.callee_bytes())
        self.assertEqual((site["routine"], site["site"], site["source"], site["destination"], site["unit"],
                          site["count"], site["killed"]), ("CpuSet", CALLEE + 4, None, [-16, 8], 2, 4, [1]))
        self.assertEqual(site["control"], [4, 0xFFFFFFFF ^ 4])
        self.assertEqual(site["nested"], dict(frame="owner", callee=CALLEE, end=end, depth=1,
                                              chain=[[CALLEE, HANDED_BL]], owner=BASE,
                                              walks=[[1, [[CALLEE, CALLEE + 8], [BASE, HANDED_BL + 4]]]]))
        self.assertNotIn("call_kills", site)
        summaries = proof.bios_summaries
        self.assertFalse(summaries.pending or summaries.nested_pending or summaries.owner_pending or summaries.chain)
        summary, gbatek, outputs, trusted, manifest, nested = proof.bios_summary_lines()
        self.assertEqual([gbatek, outputs, trusted], PREMISE_LINES)
        self.assertEqual(json.loads(manifest.split("`")[1])["memory_sites"], [site])
        self.assertEqual(nested, self.owner_line(
            CALLEE + 4, site["nested"], "r1 is written before any read or call on every path from 0x08000108 in "
            "0x08000100 up to its returns, then from 0x0800000E in 0x08000000 with no return first"))

    def test_an_owner_frame_source_killed_in_the_callee_needs_no_owner_walk(self):
        # 0813EF38: the callee's `pop {r0}` writes R0 before its return.
        proof = self.walk(owner_hands(), COPY_OUT, stack_arguments=True)
        (site,) = self.memory(proof)
        self.assertEqual((site["site"], site["source"], site["destination"], site["count"], site["killed"]),
                         (CALLEE + 12, [-16, 8], None, 4, [0]))
        self.assertEqual((site["nested"]["owner"], site["nested"]["walks"]), (BASE, [[0, [[CALLEE, CALLEE + 16]]]]))
        self.assertEqual(proof.bios_summary_lines()[-1], self.owner_line(
            CALLEE + 12, site["nested"], "r0 is written before any read or call on every path from 0x08000110 in "
            "0x08000100 with no return first"))

    def test_a_two_deep_chain_walks_every_return_up_to_the_owner(self):
        proof = self.walk(owner_hands(), PASSES_ON, inner=COPY_IN, stack_arguments=True)
        (site,) = self.memory(proof)
        self.assertEqual((site["site"], site["destination"], site["nested"]["callee"], site["nested"]["depth"],
                          site["nested"]["chain"]), (INNER + 4, [-16, 8], INNER, 2,
                                                     [[CALLEE, HANDED_BL], [INNER, CALLEE + 2]]))
        self.assertEqual(site["nested"]["walks"], [[1, [[INNER, INNER + 8], [CALLEE, CALLEE + 6],
                                                        [BASE, HANDED_BL + 4]]]])
        self.assertTrue(proof.bios_summary_lines()[-1].endswith(
            "handed down by the BLs 0x0800000A to 0x08000100 then 0x08000102 to 0x08000200: the control word is "
            "proved over that callee's complete CFG and the spans in the owner's allocated local words by the owner "
            "rule's proofs, and r1 is written before any read or call on every path from 0x08000208 in 0x08000200 "
            "up to its returns, then from 0x08000106 in 0x08000100 up to its returns, then from 0x0800000E in "
            "0x08000000 with no return first, each return of a callee going on after the BL that entered it"))
        # The middle callee writes R1 itself: the walk stops there.
        proof = self.walk(owner_hands(), "push {lr}\nbl inner\nmovs r1, #0\npop {r0}\nbx r0", inner=COPY_IN,
                          stack_arguments=True)
        (site,) = self.memory(proof)
        self.assertEqual(site["nested"]["walks"], [[1, [[INNER, INNER + 8], [CALLEE, CALLEE + 6]]]])
        # ... or reads it: refused there.
        self.refused(r"buffer callee 0x08000100: buffer callee 0x08000200: " + callee_read(CALLEE + 6),
                     owner_hands(), "push {lr}\nbl inner\nadds r3, r1, #0\npop {r0}\nbx r0", inner=COPY_IN,
                     stack_arguments=True)

    def test_the_owner_must_write_the_carried_register_first(self):
        for name, options in (
                ("pointer read", dict(after="ldrh r2, [r1]\nmovs r1, #0")),
                ("scalar read", dict(after="adds r2, r1, #0\nmovs r1, #0")),
                ("conditional write", dict(after="cmp r0, #0\nbeq 1f\nmovs r1, #0\n1:\nadds r2, r1, #0")),
                ("return first", dict(after="", epilogue="pop {r4}\npop {r0}\nbx r0"))):
            with self.subTest(name=name):
                self.refused(OWNER_READ, owner_hands(**options), COPY_IN, stack_arguments=True)
        # A return with R1 dead (the owner's `pop {r1}` before `bx r1`) is a write.
        proof = self.walk(owner_hands(after=""), COPY_IN, stack_arguments=True)
        self.assertEqual(self.memory(proof)[0]["nested"]["walks"][0][1][-1], [BASE, HANDED_BL + 4])

    def test_a_call_kills_the_carried_register_only_if_its_callee_writes_it(self):
        self.refused(OWNER_READ, owner_hands(after="bl inner\nmovs r1, #0"), COPY_IN, inner="bx lr",
                     stack_arguments=True)
        proof = self.walk(owner_hands(after="bl inner"), COPY_IN, inner="movs r1, #0\nbx lr", stack_arguments=True)
        (site,) = self.memory(proof)
        (kill,) = site["call_kills"]
        self.assertEqual((kill["site"], kill["callee"], kill["register"], kill["kills"]),
                         (HANDED_BL + 4, INNER, 1, [[INNER, 1]]))
        # In the callee too.
        callee = "push {lr}\nmovs r2, #4\nbl CpuSet\nbl inner\npop {r0}\nbx r0"
        self.refused(r"buffer callee 0x08000100: " + callee_read(CALLEE + 8), owner_hands(), callee, inner="bx lr",
                     stack_arguments=True)
        proof = self.walk(owner_hands(), callee, inner="movs r1, #0\nbx lr", stack_arguments=True)
        (site,) = self.memory(proof)
        self.assertEqual((site["call_kills"][0]["site"], site["nested"]["walks"]),
                         (CALLEE + 8, [[1, [[CALLEE, CALLEE + 8]]]]))
        # A call that kills it on one path while another returns first: the callee proof needs its returns, and
        # the call is named once, by that proof (the first try, without the returns, failed).
        callee = "push {lr}\nmovs r2, #4\nbl CpuSet\ncmp r0, #0\nbeq 1f\nbl inner\n1:\npop {r0}\nbx r0"
        proof = self.walk(owner_hands(), callee, inner="movs r1, #0\nbx lr", stack_arguments=True)
        (site,) = self.memory(proof)
        self.assertEqual(([kill["site"] for kill in site["call_kills"]], site["nested"]["walks"]),
                         ([CALLEE + 12], [[1, [[CALLEE, CALLEE + 8], [BASE, HANDED_BL + 4]]]]))

    def test_the_callee_must_not_read_the_carried_register(self):
        for name, after in (("read", "adds r3, r1, #0"), ("store through it", "strh r2, [r1]"),
                            ("a jump on one path", "cmp r0, #0\nbeq 1f\nadds r3, r1, #0\n1:")):
            with self.subTest(name=name):
                callee = f"push {{lr}}\nmovs r2, #4\nbl CpuSet\n{after}\npop {{r0}}\nbx r0"
                self.refused(r"buffer callee 0x08000100: " + callee_read(CALLEE + 8), owner_hands(), callee,
                             stack_arguments=True)

    def test_owner_frame_spans_keep_every_owner_obligation(self):
        prefix = r"buffer callee 0x08000100: buffer callee 0x0814186C: "
        for name, caller, callee, pattern in (
                ("past the owner's frame", owner_hands(), COPY_IN.replace("#4", "#8"), OUTSIDE),
                ("over a pointer-bearing word", owner_hands(before="add r3, sp, #4\nstr r3, [sp]\nmovs r3, #0\n"),
                 COPY_IN, "BIOS destination span overlaps a pointer-bearing local word"),
                ("source over a pointer-bearing word",
                 owner_hands(before="add r3, sp, #4\nstr r3, [sp]\nmovs r3, #0\n"), COPY_OUT,
                 "BIOS source span overlaps a pointer-bearing local word"),
                ("over a return-carrying word", owner_hands(before="mov r3, lr\nstr r3, [sp]\nmovs r3, #0\n"),
                 COPY_IN, "BIOS destination span overlaps a return-carrying local word"),
                ("source and destination overlap", owner_hands(passes="mov r0, sp\nmov r1, sp\nadds r1, #2"),
                 "push {lr}\nmovs r2, #2\nbl CpuSet\nmovs r1, #0\npop {r0}\nbx r0",
                 "BIOS local source and destination overlap"),
                ("control unknown on one path", owner_hands(),
                 "push {lr}\nmovs r2, #4\ncmp r0, #0\nbeq 1f\nadds r2, r4, #0\n1:\nbl CpuSet\npop {r0}\nbx r0",
                 "BIOS copy source or local destination requires the whole control word on every path"),
                ("local in R2", owner_hands(passes="mov r1, sp\nmov r2, sp"), "push {lr}\nbl CpuSet\npop {r0}\nbx r0",
                 "BIOS memory wrapper refuses a local pointer outside R0, R1 and the non-argument R3 and R12")):
            with self.subTest(name=name):
                self.refused(prefix + pattern, caller, callee, stack_arguments=True)

    def test_the_rule_applies_only_where_its_identity_holds(self):
        old = (r"buffer callee 0x08000100: buffer callee 0x0814186C: BIOS memory wrapper is summarised only at the "
               r"owner's own call")
        with patch.object(bios.NESTED_OWNER_POLICY, "enabled", False):
            self.refused(old, owner_hands(), COPY_IN, stack_arguments=True)
        # A callee walked without the stack-argument proof has no verified CFG.
        self.refused(old, owner_hands(), COPY_IN)
        # NESTED_OWN_POLICY off does not hand a callee's own call to this rule: its own frame walk is running.
        with patch.object(bios.NESTED_OWN_POLICY, "enabled", False):
            self.refused(old, OWNER_PASSES_LOCAL, own_fill(), stack_arguments=True)

    def test_the_owner_chain_and_its_refusals(self):
        self.build(owner_hands(), COPY_IN)
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True,
                                      bios_wrappers=True)
        summaries = proof.bios_summaries
        cfg = thumb_cfg(self.callee_bytes(), CALLEE)
        summaries.enter(proof, CALLEE, HANDED_BL)
        self.assertEqual(summaries.chain, [[CALLEE, HANDED_BL, 0, None]])
        self.assertIsNone(summaries.owner_chain(proof, 1))        # walked without its verified CFG
        summaries.chain[0][3] = cfg
        self.assertEqual(summaries.owner_chain(proof, 1), [(CALLEE, HANDED_BL, 0, cfg)])
        for name, change, pattern in (
                ("depth", lambda: None, 2), ("site", lambda: summaries.chain[0].__setitem__(1, None), 1),
                ("level", lambda: summaries.chain[0].__setitem__(2, 1), 1)):
            with self.subTest(name=name):
                saved = list(summaries.chain[0])
                change()
                with self.assertRaisesRegex(ValueError, "BIOS owner-frame call chain is not the exact walk from the "
                                                        "owner"):
                    summaries.owner_chain(proof, pattern)
                summaries.chain[0] = saved
        proof.inspected_frames = [(INNER, INNER + 4)]
        self.assertIsNone(summaries.owner_chain(proof, 1))
        proof.inspected_frames = []
        with patch.object(bios.NESTED_OWNER_POLICY, "enabled", False):
            self.assertIsNone(summaries.owner_chain(proof, 1))
        summaries.owner = (b"", BASE, {}, {})
        self.assertIsNone(summaries.owner_chain(proof, 1))
        summaries.owner = None
        summaries.leave(INNER)                                    # not the innermost walk: nothing leaves
        self.assertEqual(len(summaries.chain), 1)
        summaries.leave(CALLEE)
        self.assertEqual(summaries.chain, [])

    def test_a_cfg_joins_only_its_own_walk(self):
        self.build(owner_hands(), COPY_IN)
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True,
                                      bios_wrappers=True)
        summaries = proof.bios_summaries
        data, instructions, edges, returns = thumb_cfg(self.callee_bytes(), CALLEE)
        listed = [instructions[where] for where in sorted(instructions)]
        # A CFG kept from an earlier walk is dropped when the next walk of that callee starts.
        summaries.finish_nested(data, CALLEE, instructions, edges, returns=returns)
        summaries.enter(proof, CALLEE, HANDED_BL)
        summaries.inspected(CALLEE, data, listed)
        self.assertIsNone(summaries.chain[-1][3])
        for name, kept, given, items in (("other bytes", data[:-2] + b"\x00\x00", data, listed),
                                         ("other instructions", data, data, listed[:-1])):
            with self.subTest(name=name):
                summaries.finish_nested(kept, CALLEE, instructions, edges, returns=returns)
                summaries.inspected(CALLEE, given, items)
                self.assertIsNone(summaries.chain[-1][3])
                self.assertNotIn(CALLEE, summaries.cfgs)
        # Another callee's walk ending does not bind to this walk's entry.
        summaries.finish_nested(data, INNER, instructions, edges, returns=returns)
        summaries.inspected(INNER, data, listed)
        self.assertIsNone(summaries.chain[-1][3])
        summaries.finish_nested(data, CALLEE, instructions, edges, returns=returns)
        summaries.inspected(CALLEE, data, listed)
        self.assertEqual(summaries.chain[-1][3], (data, instructions, edges, returns))
        self.assertNotIn(CALLEE, summaries.cfgs)
        # A bound entry keeps its CFG.
        summaries.finish_nested(data, CALLEE, instructions, {}, returns=returns)
        summaries.inspected(CALLEE, data, listed)
        self.assertIs(summaries.chain[-1][3][2], edges)
        # Without its proved returns a walk keeps no CFG.
        summaries.finish_nested(data, CALLEE, instructions, edges)
        self.assertNotIn(CALLEE, summaries.cfgs)

    def test_a_chain_link_must_enter_at_a_bl_of_its_caller(self):
        self.build(owner_hands(), PASSES_ON, inner=COPY_IN)
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True,
                                      bios_wrappers=True)
        rows = {int(row["rom"], 16): int(row["end"], 16) for row in json.loads(self.mapping)}
        outer = thumb_cfg(self.callee_bytes(), CALLEE)
        inner = thumb_cfg(self.rom[INNER - BASE:rows[INNER] - BASE], INNER)
        stack = ((False, False, True),) * 2 + ((False, True, False), (True, True, False))
        key = (INNER + 4, 0x0814186C, None, -16, stack, (), ())
        proof.bios_summaries._owner_call(key, [(CALLEE, HANDED_BL, 0, outer), (INNER, CALLEE + 2, 0, inner)])
        ((record, links, walks, _),) = proof.bios_summaries.owner_pending.values()
        self.assertEqual((links, walks), ([[1, HANDED_BL + 4]], [[1, INNER, INNER + 8], [1, CALLEE, CALLEE + 6]]))
        # Entered at the callee's `pop {r0}`, not at its BL.
        with self.assertRaisesRegex(ValueError, "BIOS owner-frame call chain enters a callee at no BL of its caller"):
            proof.bios_summaries._owner_call(key, [(CALLEE, HANDED_BL, 0, outer), (INNER, CALLEE + 6, 0, inner)])

    def test_the_owner_link_and_its_refusals(self):
        proof = self.walk(owner_hands(), COPY_IN, stack_arguments=True)
        summaries = proof.bios_summaries
        (record,) = summaries.memory.values()
        pending = (dict(record, nested={key: value for key, value in record["nested"].items()
                                        if key in ("frame", "callee", "end", "depth", "chain")}),
                   [[1, HANDED_BL + 4]], [[1, CALLEE, CALLEE + 8]], [])
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        instructions = {item.address: item for item in decoder.disasm(self.body, BASE)}
        summaries.memory.clear()
        summaries.owner_pending["key"] = pending
        self.assertTrue(summaries.observed())
        for method in ("fingerprint", "bios_summary_lines"):
            with self.subTest(method=method), self.assertRaisesRegex(ValueError, "with an owner-frame address was "
                                                                                 "not discharged in the owner"):
                getattr(proof, method)()
        # Another owner's walk leaves it pending; a nested callee's walk does not discharge it.
        summaries.finish(self.body, BASE, {where: item for where, item in instructions.items()
                                           if where != HANDED_BL}, {})
        summaries.finish_nested(self.body, BASE, instructions, {})
        self.assertIn("key", summaries.owner_pending)
        summaries.finish(self.body, BASE, instructions, {})
        self.assertEqual(list(summaries.memory.values()), [record])
        self.assertFalse(summaries.owner_pending)
        # The chain must enter at a BL of the owner.
        summaries.memory.clear()
        moved = dict(pending[0], nested=dict(pending[0]["nested"], chain=[[CALLEE, HANDED_BL - 2]]))
        summaries.owner_pending["key"] = (moved, *pending[1:])
        with self.assertRaisesRegex(ValueError, "buffer callee 0x0814186C: BIOS owner-frame call chain does not "
                                                "enter at a BL of the owner"):
            summaries.finish(self.body, BASE, instructions, {})
        self.assertFalse(summaries.memory)
        # Nor are the summaries bound to a restoring owner while one is pending.
        self.assertTrue(summaries.owner_pending)
        with self.assertRaisesRegex(ValueError, "bind one complete owner CFG before any call"):
            summaries.bind_owner(self.body, BASE, {BASE: None}, {BASE: ()})
        summaries.owner_pending.clear()
        summaries.bind_owner(self.body, BASE, {BASE: None}, {BASE: ()})
        self.assertEqual(summaries.owner, (self.body, BASE, {BASE: None}, {BASE: ()}))

    def test_an_aborted_pass_drops_its_owner_frame_records(self):
        self.build(owner_hands(), COPY_IN)
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True,
                                      bios_wrappers=True)
        calls = []
        original = match.BufferCallProof._check_arguments

        def aborted(self, address, *args, replay, **context):
            calls.append((address, replay))
            if address == CALLEE and not replay:
                self.bios_summaries.owner_pending["stale"] = ({}, [], [], [])
                raise match._LoopReplayRequired()
            return original(self, address, *args, replay=replay, **context)
        with patch.object(match.BufferCallProof, "_check_arguments", aborted):
            match.verify_leaf_instructions(self.body, BASE, True, buffer_proof=proof, call_resolver=proof.target,
                                           incoming_narrow_reads=True)
        self.assertEqual(calls, [(CALLEE, False), (CALLEE, True)])
        self.assertNotIn("stale", proof.bios_summaries.owner_pending)
        (site,) = self.memory(proof)
        self.assertEqual(site["nested"]["chain"], [[CALLEE, HANDED_BL]])
        self.assertEqual(proof.bios_summaries.chain, [])

    def test_a_pending_owner_frame_call_survives_a_dead_register_restore(self):
        # After the copy, the owner hands its own address to INNER, whose refused inspection the dead-register
        # rule replaces, restoring the ledgers to the snapshot at that call: the pending copy is still in it.
        after = "movs r1, #0\nmov r0, sp\nbl inner"
        self.build(owner_hands(after=after), COPY_IN, inner=INNER_ESCAPES)
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True,
                                      bios_wrappers=True, dead_registers=True)
        match.verify_leaf_instructions(self.body, BASE, True, buffer_proof=proof, call_resolver=proof.target,
                                       incoming_narrow_reads=True)
        self.assertTrue(proof.dead_registers.calls)
        (site,) = self.memory(proof)
        self.assertEqual(site["nested"]["walks"], [[1, [[CALLEE, CALLEE + 8], [BASE, HANDED_BL + 4]]]])
        # The owner then reads R1 instead: still refused after the restore.
        self.build(owner_hands(after="adds r2, r1, #0\nmov r0, sp\nbl inner"), COPY_IN, inner=INNER_ESCAPES)
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True,
                                      bios_wrappers=True, dead_registers=True)
        with self.assertRaisesRegex(ValueError, OWNER_READ):
            match.verify_leaf_instructions(self.body, BASE, True, buffer_proof=proof, call_resolver=proof.target,
                                           incoming_narrow_reads=True)

    def test_report_replay_binds_the_owner_frame_call(self):
        proof = self.walk(owner_hands(), COPY_IN, stack_arguments=True)
        lines = proof.bios_summary_lines()
        nested = lines[-1]
        self.assertTrue(self.accepted(self.report(proof), stack_arguments=True))
        for name, edited in (("no nested line", lines[:-1]),
                             ("nested line twice", lines + [nested]),
                             ("owner edited", lines[:-1] + [nested.replace("owner 0x08000000", "owner 0x08000100")]),
                             ("walk edited", lines[:-1] + [nested.replace("from 0x0800000E", "from 0x08000010")]),
                             ("chain edited", lines[:-1] + [nested.replace("BLs 0x0800000A", "BLs 0x0800000C")]),
                             ("record edited", lines[:4] + [lines[4].replace('"frame":"owner"', '"frame":"own"')]
                              + lines[5:])):
            with self.subTest(edit=name):
                self.assertNotEqual(edited, lines)
                self.assertFalse(self.accepted(self.report(proof, lines=edited), stack_arguments=True))
        with patch.object(bios.NESTED_OWNER_POLICY, "enabled", False):
            self.assertFalse(self.accepted(self.report(proof), stack_arguments=True))

    def test_unproved_or_invalid_controls_refuse(self):
        unknown = "adds r2, r6, #0"
        self.refused(r"copy source or local destination requires the whole control word", fill(unknown))
        no_fill = "movs r2, #16"
        self.assertEqual(self.memory(self.walk(fill(no_fill, frame=32)))[0]["source"], [-48, 32])
        self.refused(r"outside allocated local words", fill(no_fill, frame=8))
        destination = "adds r0, r4, #0\nmov r1, sp\n{}\nbl CpuSet\nmovs r1, #0"
        for control, pattern in (("adds r2, r6, #0", "requires the whole control word"),
                                 ("movs r2, #0", "count is zero"),
                                 ("movs r2, #1\nlsls r2, r2, #25\nadds r2, #4", "reserved bit"),
                                 ("movs r2, #1\nlsls r2, r2, #31\nadds r2, #4", "reserved bit"),
                                 ("movs r2, #12", "outside allocated local words"),
                                 # Count bits 16-20 are count, not reserved bits.
                                 ("movs r2, #1\nlsls r2, r2, #20\nadds r2, #4", "outside allocated local words")):
            with self.subTest(control=control):
                self.refused(pattern, owner(destination.format(control), frame=20))

    def test_fill_into_a_local_destination_bounds_both_spans(self):
        # A local fill value and a local destination: one source unit, count units written.
        body = ("mov r0, sp\nmovs r1, #0\nstrh r1, [r0]\nadd r1, sp, #4\nmovs r2, #1\nlsls r2, r2, #24\n"
                "adds r2, #{}\nbl CpuSet\nmovs r1, #0")
        (site,) = self.memory(self.walk(owner(body.format(4), frame=12)))
        self.assertEqual((site["source"], site["destination"], site["count"], site["killed"]),
                         ([-28, 2], [-24, 8], 4, [0, 1]))
        self.refused(r"outside allocated local words", owner(body.format(6), frame=12))
        unknown = body.format(4).replace("adds r2, #4", "orrs r2, r6")
        self.refused(r"requires the whole control word", owner(unknown, frame=12))

    def test_bgaffineset_count_and_alignment(self):
        body = "adds r0, r4, #0\nmov r1, sp\n{}\nbl BgAffineSet\nmovs r1, #0"
        for control, frame, pattern in (("adds r2, r6, #0", 16, "count is not a proven constant"),
                                        ("ldrb r2, [r4]\nmovs r3, #1\norrs r2, r3", 16,
                                         "count is not a proven constant"),
                                        ("movs r2, #0", 16, "count is not a proven constant"),
                                        ("movs r2, #2", 16, "outside allocated local words"),
                                        ("movs r2, #1\nlsls r2, r2, #8", 16, "count is not a proven constant")):
            with self.subTest(control=control):
                self.refused(pattern, owner(body.format(control), frame=frame))
        self.refused(r"unaligned", owner(body.format("movs r2, #1").replace("mov r1, sp", "add r1, sp, #2"),
                                         frame=20).replace("add r1, sp, #2", "mov r1, sp\nadds r1, #2"))

    def test_spans_refuse_pointer_words_return_words_and_overlap(self):
        # Destination over a pointer-bearing word.
        over_pointer = ("add r0, sp, #16\nstr r0, [sp, #4]\nadds r0, r4, #0\nmov r1, sp\nmovs r2, #4\n"
                        "bl CpuSet\nmovs r1, #0")
        self.refused(r"destination span overlaps a pointer-bearing local word",
                     owner(over_pointer, frame=20), stack_arguments=True)
        # A fill source that is a pointer-bearing word.
        source = ("add r0, sp, #8\nstr r0, [sp]\nmov r0, sp\nadds r1, r5, #0\nmovs r2, #1\n"
                  "lsls r2, r2, #24\nbl CpuSet")
        self.refused(r"source span overlaps a pointer-bearing local word", owner(source, frame=12),
                     stack_arguments=True)
        # Destination over a word that carries the return address.
        returned = ("mov r0, lr\nstr r0, [sp]\nadds r0, r4, #0\nmov r1, sp\nmovs r2, #2\nbl CpuSet\nmovs r1, #0")
        self.refused(r"return-carrying local word", owner(returned, frame=8))
        later = returned.replace("str r0, [sp]", "str r0, [sp, #4]").replace("movs r2, #2", "movs r2, #4")
        self.refused(r"return-carrying local word", owner(later, frame=8))
        self.assertEqual(self.memory(self.walk(owner(later.replace("movs r2, #4", "movs r2, #2"), frame=8)))[0]
                         ["destination"], [-24, 4])
        # Source and destination overlap.
        overlap = "mov r0, sp\nadd r1, sp, #4\nmovs r2, #4\nbl CpuSet\nmovs r1, #0"
        self.refused(r"source and destination overlap", owner(overlap, frame=16))

    def test_alias_registers_must_be_killed_before_use(self):
        for after in ("adds r4, r0, #0\nmovs r0, #0", "bl callee\nmovs r0, #0", "push {r0}\npop {r0}\nmovs r0, #0",
                      "cmp r0, #0\nmovs r0, #0"):
            with self.subTest(after=after):
                self.refused(r"R0 carried a local pointer into BIOS CpuSet and is not written before any "
                             r"read, call or return", fill(after=after))
        returning = fill(after="").replace("pop {r1}\nbx r1", "pop {r1}\nbx r1")
        self.refused(r"R0 carried a local pointer", returning)
        conditional = fill(after="cmp r4, #0\nbeq skip\nmovs r0, #0\nskip:")
        self.refused(r"R0 carried a local pointer", conditional)
        destination = "adds r0, r4, #0\nmov r1, sp\nmovs r2, #4\nbl CpuSet\n{}"
        self.refused(r"R1 carried a local pointer", owner(destination.format("adds r6, r1, #0\nmovs r1, #0"), frame=8))
        self.refused(r"R1 carried a local pointer", owner(destination.format("bl callee\nmovs r1, #0"), frame=8))

    # A local address in a register that is no argument (R3, R12) ----------------

    def non_argument(self, before="mov r3, sp", after="movs r3, #0", callee="bx lr", frame=8, **options):
        """The 080E0824 shape: external source and destination, a stale local address in R3."""
        return self.walk(owner(f"{before}\nadds r0, r4, #0\nadds r1, r5, #0\nmovs r2, #4\nbl CpuSet\n{after}",
                               frame=frame, after="movs r0, #0"), callee, **options)

    def test_a_dead_local_in_r3_at_a_memory_wrapper_is_admitted(self):
        proof = self.non_argument()
        (site,) = self.memory(proof)
        self.assertEqual((site["routine"], site["source"], site["destination"], site["killed"],
                          site["non_argument"]), ("CpuSet", None, None, [3], [[3, -24]]))
        self.assertNotIn("call_kills", site)
        summary, gbatek, outputs, trusted, manifest, stated = proof.bios_summary_lines()
        self.assertEqual([gbatek, outputs, trusted], [GBATEK_PREMISE, OUTPUTS_NON_ARGUMENT_PREMISE, TRUSTED_PREMISE])
        self.assertEqual(proof.bios_summaries.manifest()["premises"], list(bios.PREMISES_NON_ARGUMENT))
        self.assertEqual(stated, f"* buffer BIOS non-argument register: r3 carried local -24 into CpuSet at "
                                 f"0x{site['site']:08X}; no memory routine takes r3 as an argument (GBATEK: R0-R2), "
                                 f"so under the GBATEK premise it gives the routine no access, and it is written "
                                 f"before any read, call, interrupt or return on every path from the call, so "
                                 f"nothing the routine leaves in it is observed")
        self.assertEqual(proof.dependencies, {0x0814186C: bytes.fromhex("0bdf7047")})
        # Beside a local source in R0 the records of both registers are kept, R0's spans unchanged.
        proof = self.walk(fill(before="add r3, sp, #4", after="movs r0, #0\nmovs r3, #0"))
        (site,) = self.memory(proof)
        self.assertEqual((site["source"], site["killed"], site["non_argument"]), ([-24, 2], [0, 3], [[3, -20]]))

    def test_a_dead_local_in_r12_and_on_every_path(self):
        (site,) = self.memory(self.non_argument("mov r12, sp", "mov r12, r4"))
        self.assertEqual((site["killed"], site["non_argument"]), ([12], [[12, -24]]))
        # The 080E0824 exit: both paths from the call write R3 before reading it.
        both = "cmp r4, #0\nbeq other\nldrb r3, [r4, #9]\nb join\nother:\nmovs r3, #0\njoin:\nadds r3, #1"
        self.assertEqual(self.memory(self.non_argument(after=both))[0]["killed"], [3])

    def test_r3_may_be_killed_by_a_callee_that_writes_it_first(self):
        proof = self.non_argument(after="bl callee", callee="movs r3, #0\nbx lr")
        (site,) = self.memory(proof)
        (kill,) = site["call_kills"]
        self.assertEqual((site["killed"], kill["register"], kill["kills"]), ([3], 3, [[CALLEE, 3]]))
        lines = proof.bios_summary_lines()
        self.assertTrue(lines[5].startswith("* buffer BIOS non-argument register: r3 carried local -24 "))
        self.assertIn("it is written before any read, call, interrupt or return, a call on its call-kill line "
                      "counting as the write, on every path", lines[5])
        self.assertTrue(lines[6].startswith(f"* buffer BIOS call kill: call 0x{kill['site']:08X} to "
                                            f"0x{CALLEE:08X} kills r3 (left by CpuSet at "))
        self.assertEqual(len(lines), 7)

    def test_a_non_argument_local_must_be_dead_after_the_call(self):
        message = r"R3 carried a local pointer into BIOS CpuSet and is not written before any read, call or return"
        for after in ("adds r6, r3, #0\nmovs r3, #0", "push {r3}\npop {r3}\nmovs r3, #0", "cmp r3, #0\nmovs r3, #0",
                      "cmp r4, #0\nbeq skip\nmovs r3, #0\nskip:"):
            with self.subTest(after=after):
                self.refused(message, owner(f"mov r3, sp\nadds r0, r4, #0\nadds r1, r5, #0\nmovs r2, #4\n"
                                            f"bl CpuSet\n{after}", frame=8))
        # A later call before the write, whose callee reads R3 first.
        with self.assertRaisesRegex(ValueError, message):
            self.non_argument(after="bl callee\nmovs r3, #0", callee="adds r0, r3, #0\nbx lr")
        # R12 is never killed by a call: the callee proof covers R0-R3 only.
        with self.assertRaisesRegex(ValueError, r"R12 carried a local pointer into BIOS CpuSet"):
            self.non_argument("mov r12, sp", "bl callee\nmov r12, r4", callee="mov r12, r0\nbx lr")

    def test_the_policy_object_restores_the_refusal(self):
        with patch.object(bios.NON_ARGUMENT_POLICY, "enabled", False):
            for before, after in (("mov r3, sp", "movs r3, #0"), ("mov r12, sp", "mov r12, r4")):
                with self.subTest(register=before):
                    with self.assertRaisesRegex(ValueError, r"buffer callee 0x0814186C: BIOS memory wrapper refuses "
                                                            r"a local pointer outside R0 and R1$"):
                        self.non_argument(before, after)
            # R0 and R1 alone are unchanged.
            self.assertEqual(self.memory(self.walk(fill()))[0]["killed"], [0])
        self.assertTrue(bios.NON_ARGUMENT_POLICY.enabled)
        self.assertEqual(self.memory(self.non_argument())[0]["killed"], [3])

    def test_non_argument_locals_keep_the_other_refusals(self):
        # Depth 1 and a scalar wrapper are unchanged.
        caller = owner("mov r0, sp\nbl callee", frame=8)
        callee = ("push {r4, lr}\nadds r3, r0, #0\nmovs r0, #0\nmovs r1, #0\nmovs r2, #4\nbl CpuSet\n"
                  "movs r3, #0\npop {r4}\npop {r1}\nbx r1")
        self.refused(r"buffer callee 0x08000100: buffer callee 0x0814186C: BIOS memory wrapper is summarised "
                     r"only at the owner's own call", caller, callee)
        self.refused(r"scalar BIOS wrapper refuses a tracked local pointer",
                     owner("mov r3, sp\nmovs r0, #9\nbl Sqrt\nmovs r3, #0", frame=8))

    def test_non_argument_records_are_bound_into_the_report(self):
        proof = self.non_argument()
        lines = proof.bios_summary_lines()
        summary, gbatek, outputs, trusted, manifest, stated = lines
        self.assertTrue(self.accepted(self.report(proof)))
        plain_outputs = OUTPUTS_PREMISE
        for name, edited in (("no non-argument line", [summary, gbatek, outputs, trusted, manifest]),
                             ("line edited", [summary, gbatek, outputs, trusted, manifest,
                                              stated.replace("local -24", "local -20")]),
                             ("line twice", lines + [stated]),
                             ("line first", [stated, summary, gbatek, outputs, trusted, manifest]),
                             ("stronger outputs premise", [summary, gbatek, plain_outputs, trusted, manifest,
                                                           stated])):
            with self.subTest(edit=name):
                self.assertNotEqual(edited, lines)
                self.assertFalse(self.accepted(self.report(proof, lines=edited)))

        def edited(change):
            value = json.loads(manifest.split("`")[1])
            change(value["memory_sites"][0])
            return f"* buffer BIOS manifest: `{bios.canonical(value)}`"

        for name, change in (("no record", lambda site: site.pop("non_argument")),
                             ("offset", lambda site: site.update(non_argument=[[3, -20]])),
                             ("register", lambda site: site.update(non_argument=[[12, -24]])),
                             ("no kill", lambda site: site.update(killed=[]))):
            with self.subTest(edit=name):
                line = edited(change)
                self.assertNotEqual(line, manifest)
                self.assertFalse(self.accepted(self.report(proof, lines=[summary, gbatek, outputs, trusted, line,
                                                                         stated])))
        # The same lines on an owner that reads R3 after the call do not replay: its walk refuses.
        self.build(owner("mov r3, sp\nadds r0, r4, #0\nadds r1, r5, #0\nmovs r2, #4\nbl CpuSet\n"
                         "adds r6, r3, #0", frame=8, after="movs r0, #0"))
        self.assertFalse(self.accepted(self.report(proof)))
        # The fingerprint binds the record.
        fingerprint = proof.fingerprint()
        (key,) = proof.bios_summaries.memory
        proof.bios_summaries.memory[key] = {k: v for k, v in proof.bios_summaries.memory[key].items()
                                            if k != "non_argument"}
        self.assertNotEqual(fingerprint, proof.fingerprint())

    # A call whose callee writes the carried register first -----------------------

    def kills(self, proof):
        (site,) = self.memory(proof)
        return site["killed"], site.get("call_kills")

    def test_a_callee_that_writes_the_carried_register_first_kills_it(self):
        proof = self.walk(fill(after="bl callee"), "movs r0, #0\nbx lr")
        symbols = self.build(fill(after="bl callee"), "movs r0, #0\nbx lr")
        killed, (kill,) = self.kills(proof)
        callee = self.rom[CALLEE - BASE:symbols["callee_end"] - BASE]
        self.assertEqual(killed, [0])
        self.assertEqual(kill, dict(site=kill["site"], register=0, callee=CALLEE, end=symbols["callee_end"],
                                    body_sha256=hashlib.sha256(callee).hexdigest(), states=1,
                                    kills=[[CALLEE, 0]]))
        # The register is written by a later instruction of the callee, past a branch and other writes.
        proof = self.walk(fill(after="bl callee"), "movs r1, #1\nb next\nnext:\nmovs r2, #0\nadds r0, r1, r2\nbx lr")
        self.assertEqual(self.kills(proof)[1][0]["kills"], [[CALLEE + 6, 0]])
        # R1, a local destination, killed the same way.
        destination = owner("adds r0, r4, #0\nmov r1, sp\nmovs r2, #4\nbl CpuSet\nbl callee", frame=8)
        killed, (kill,) = self.kills(self.walk(destination, "movs r1, #0\nbx lr"))
        self.assertEqual((killed, kill["register"], kill["kills"]), ([1], 1, [[CALLEE, 1]]))

    def test_each_carried_register_needs_its_own_callee_proof(self):
        copy = owner("add r0, sp, #8\nmov r1, sp\nmovs r2, #4\nbl CpuSet\nbl callee", frame=16)
        killed, kills = self.kills(self.walk(copy, "movs r0, #0\nmovs r1, #0\nbx lr"))
        self.assertEqual((killed, [(kill["register"], kill["kills"]) for kill in kills]),
                         ([0, 1], [(0, [[CALLEE, 0]]), (1, [[CALLEE + 2, 1]])]))
        # The callee writes R0 first but reads R1 first: R0 is killed, R1 is not.
        self.refused(r"R1 carried a local pointer into BIOS CpuSet and is not written before any read, call or return",
                     copy, "movs r0, #0\nadds r2, r1, #0\nmovs r1, #0\nbx lr")

    def test_a_callee_kill_needs_every_path_of_the_callee(self):
        message = r"R0 carried a local pointer into BIOS CpuSet and is not written before any read, call or return"
        for name, callee in (
                ("reads it first", "adds r1, r0, #0\nmovs r0, #0\nbx lr"),
                ("compares it first", "cmp r0, #0\nmovs r0, #0\nbx lr"),
                ("saves it first", "push {r0}\nmovs r0, #0\npop {r1}\nbx lr"),
                ("returns first", "bx lr"),
                ("one path skips the write", "cmp r1, #0\nbeq out\nmovs r0, #0\nout:\nbx lr"),
                ("calls first", "push {lr}\nbl CpuSet\nmovs r0, #0\npop {r1}\nbx r1"),
                ("interrupt first", "svc #0\nmovs r0, #0\nbx lr"),
                ("a cycle can avoid the write", "loop:\ncmp r1, #0\nbne loop\nmovs r0, #0\nbx lr"),
                ("an endless loop", "loop:\nb loop"),
                ("indirect transfer first", "bx r1"),
                ("leaves its span first", "b caller")):
            with self.subTest(callee=name):
                self.refused(message, fill(after="bl callee"), callee)

    def test_a_callee_kill_needs_an_exact_mapped_direct_call(self):
        symbols = self.build(fill(after="bl callee"), "movs r0, #0\nbx lr")
        rows = [{"rom": f"0x{symbols[name]:08X}", "end": f"0x{symbols[name + '_end']:08X}", "mode": "thumb"}
                for name in ("caller", *WRAPPERS.values())]
        exact = {"rom": f"0x{CALLEE:08X}", "end": f"0x{symbols['callee_end']:08X}", "mode": "thumb"}

        def entry(entries, callee=CALLEE, register=match.ARM_REG_R0):
            summaries = bios.BiosWrapperSummaries()
            summaries.span = match.BufferCallProof(self.rom, json.dumps(entries).encode()).span
            return summaries.callee_entry(callee, register)

        self.assertEqual(entry(rows + [exact])["kills"], [[CALLEE, 0]])
        # No row, an interior row, a row that overlaps another, an interior target, or no span reader.
        self.assertIsNone(entry(rows))
        self.assertIsNone(entry(rows + [dict(exact, rom=f"0x{CALLEE + 2:08X}")]))
        self.assertIsNone(entry(rows + [exact, {"rom": f"0x{CALLEE + 2:08X}", "end": f"0x{CALLEE + 4:08X}",
                                                "mode": "thumb"}]))
        self.assertIsNone(entry(rows + [exact], CALLEE + 2))
        self.assertIsNone(bios.BiosWrapperSummaries().callee_entry(CALLEE, match.ARM_REG_R0))
        # Only R0-R3: a callee that writes R12 first is not a kill of R12 here.
        symbols = self.build(fill(after="bl callee"), "mov ip, r1\nmovs r0, #0\nbx lr")
        exact = {"rom": f"0x{CALLEE:08X}", "end": f"0x{symbols['callee_end']:08X}", "mode": "thumb"}
        self.assertEqual(entry(rows + [exact])["kills"], [[CALLEE + 2, 0]])
        self.assertIsNone(entry(rows + [exact], register=match.ARM_REG_R12))
        # A wrapper is not a callee that writes R0: its SVC comes first.
        self.refused(r"R0 carried a local pointer into BIOS CpuSet and is not written before any read, "
                     r"call or return", fill(after="bl CpuSet"))

    def test_the_call_kill_hook_is_opt_in(self):
        self.build(fill(after="bl callee"), "movs r0, #0\nbx lr")
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        (site,) = [instruction.address for instruction in decoder.disasm(self.body, BASE)
                   if instruction.mnemonic == "bl" and instruction.operands[0].imm == CALLEE]
        seen = []

        def policy(answer):
            return lambda call, target, register: seen.append((call, target, register)) or answer

        self.assertFalse(match.stack_alias_overwritten_before_use(self.body, BASE, site, match.ARM_REG_R0, decoder))
        self.assertFalse(match.stack_alias_overwritten_before_use(self.body, BASE, site, match.ARM_REG_R0, decoder,
                                                                  call_kill=policy(False)))
        self.assertTrue(match.stack_alias_overwritten_before_use(self.body, BASE, site, match.ARM_REG_R0, decoder,
                                                                 call_kill=policy(True)))
        self.assertEqual(seen, [(site, CALLEE, match.ARM_REG_R0)] * 2)

    def test_a_four_byte_bl_that_is_not_an_armv4t_pair_is_never_offered(self):
        # F000 D001: Capstone decodes a Thumb-2 BL (J1 = J2 = 0); the ARM7TDMI runs a BL prefix and then a
        # BEQ, falling through with R0 live. Even an always-true policy must not make it a killing call.
        address = 0x08900000
        data = bytes.fromhex("00f001d0011c0020011c7047")
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        item = next(decoder.disasm(data[:4], address, count=1))
        self.assertEqual((item.mnemonic, item.size), ("bl", 4))
        seen = []
        self.assertFalse(match.stack_alias_overwritten_before_use(
            data, address, address, match.ARM_REG_R0, decoder,
            call_kill=lambda call, target, register: seen.append(call) or True))
        self.assertEqual(seen, [])

    def test_a_call_kill_is_stated_on_its_own_line(self):
        proof = self.walk(fill(after="bl callee"), "movs r0, #0\nbx lr")
        (site,) = self.memory(proof)
        (kill,) = site["call_kills"]
        lines = proof.bios_summary_lines()
        self.assertEqual(lines[-1], f"* buffer BIOS call kill: call 0x{kill['site']:08X} to 0x{CALLEE:08X} kills r0 "
                                    f"(left by CpuSet at 0x{site['site']:08X}): the callee writes r0@0x{CALLEE:08X} "
                                    f"before any read, call, interrupt, return or cycle on every path from its entry "
                                    f"(1 states)")
        self.assertEqual(len(lines), 6)
        # A site without a call kill keeps the five lines.
        self.assertEqual(len(self.walk(fill()).bios_summary_lines()), 5)
        self.assertEqual(bios.call_kill_lines({"memory_sites": [dict(site, call_kills=[])]}), [])

    def test_call_kills_are_bound_into_the_report(self):
        proof = self.walk(fill(after="bl callee"), "movs r0, #0\nbx lr")
        lines = proof.bios_summary_lines()
        summary, gbatek, outputs, trusted, manifest, kill_line = lines
        self.assertTrue(self.accepted(self.report(proof)))
        for name, edited in (("no kill line", [summary, gbatek, outputs, trusted, manifest]),
                             ("kill line edited", [summary, gbatek, outputs, trusted, manifest,
                                                   kill_line.replace("(1 states)", "(2 states)")]),
                             ("kill line twice", lines + [kill_line]),
                             ("kill line first", [kill_line, summary, gbatek, outputs, trusted, manifest])):
            with self.subTest(edit=name):
                self.assertFalse(self.accepted(self.report(proof, lines=edited)))

        def edited(change):
            value = json.loads(manifest.split("`")[1])
            change(value["memory_sites"][0])
            return f"* buffer BIOS manifest: `{bios.canonical(value)}`"

        for name, change in (("no call kills", lambda site: site.pop("call_kills")),
                             ("callee hash", lambda site: site["call_kills"][0].update(body_sha256="0" * 64)),
                             ("states", lambda site: site["call_kills"][0].update(states=2)),
                             ("killing write", lambda site: site["call_kills"][0].update(kills=[[CALLEE + 2, 0]])),
                             ("call site", lambda site: site["call_kills"][0].update(site=site["site"])),
                             ("no kill", lambda site: site.update(killed=[]))):
            with self.subTest(edit=name):
                line = edited(change)
                self.assertNotEqual(line, manifest)
                self.assertFalse(self.accepted(self.report(proof, lines=[summary, gbatek, outputs, trusted, line,
                                                                         kill_line])))
        # The same report beside a callee of the same size that reads R0 first does not replay.
        self.build(fill(after="bl callee"), "adds r1, r0, #0\nbx lr")
        self.assertFalse(self.accepted(self.report(proof)))

    def test_joined_controls_are_intersected(self):
        # R2 is proved over the owner CFG with joins intersected, not read off one path.
        fill_or_copy = ("mov r0, sp\nmovs r1, #0\nstrh r1, [r0]\nadds r1, r5, #0\ncmp r4, #0\nbeq copy\n"
                        "movs r2, #1\nlsls r2, r2, #24\nadds r2, #4\nb call\ncopy:\nmovs r2, #4\ncall:\nbl CpuSet")
        self.refused(r"requires the whole control word", owner(fill_or_copy, frame=8))
        two_fills = fill_or_copy.replace("copy:\nmovs r2, #4", "copy:\nmovs r2, #1\nlsls r2, r2, #24\nadds r2, #8")
        (site,) = self.memory(self.walk(owner(two_fills, frame=8)))
        self.assertEqual((site["source"], site["unit"], site["control"][0]), ([-24, 2], 2, 1 << 24))
        two_counts = ("adds r0, r4, #0\nmov r1, sp\ncmp r5, #0\nbeq two\nmovs r2, #4\nb call\n"
                      "two:\nmovs r2, #2\ncall:\nbl CpuSet\nmovs r1, #0")
        self.refused(r"requires the whole control word", owner(two_counts, frame=8))

    def test_local_copy_sources_need_the_destination_rules(self):
        # A local copy source with an external destination gets the same control rules
        # as a local destination: CpuFastSet blocks of eight, reserved bits, BgAffineSet count.
        fast = "mov r0, sp\nadds r1, r5, #0\nmovs r2, #{}\nbl CpuFastSet"
        self.refused(r"not a multiple of eight", owner(fast.format(4), frame=32))
        self.assertEqual(self.memory(self.walk(owner(fast.format(8), frame=32)))[0]["source"], [-48, 32])
        reserved = "mov r0, sp\nadds r1, r5, #0\nmovs r2, #1\nlsls r2, r2, #25\nadds r2, #2\nbl CpuSet"
        self.refused(r"reserved bit", owner(reserved, frame=8))
        affine = "mov r0, sp\nadds r1, r5, #0\n{}\nbl BgAffineSet"
        for control in ("adds r2, r6, #0", "movs r2, #0"):
            with self.subTest(control=control):
                self.refused(r"count is not a proven constant", owner(affine.format(control), frame=20))
        self.assertEqual(self.memory(self.walk(owner(affine.format("movs r2, #1"), frame=20)))[0]["source"],
                         [-36, 20])

    def test_both_local_with_the_source_above_the_destination(self):
        body = "add r0, sp, #8\nmov r1, sp\nmovs r2, #4\nbl CpuSet\nmovs r1, #0"
        (site,) = self.memory(self.walk(owner(body, frame=16)))
        self.assertEqual((site["source"], site["destination"], site["killed"]), ([-24, 8], [-32, 8], [0, 1]))
        self.refused(r"source and destination overlap", owner(body.replace("add r0, sp, #8", "add r0, sp, #4"),
                                                                frame=16))

    def test_scalar_wrapper_in_a_callee_refuses_a_pointer_argument(self):
        caller = ("push {r4, lr}\nsub sp, #12\nadd r0, sp, #8\nstr r0, [sp]\nmovs r0, #1\n"
                  "bl callee\nadd sp, #12\npop {r4}\npop {r0}\nbx r0")
        callee = "push {r4, lr}\nldr r0, [sp, #8]\nbl Sqrt\npop {r4}\npop {r1}\nbx r1"
        self.refused(r"buffer callee 0x08000100: buffer callee 0x08141898: scalar BIOS wrapper refuses",
                     caller, callee, stack_arguments=True)

    def test_spans_reaching_pointer_words_past_their_first_unit(self):
        # A 3-word copy source whose last word is a pointer word; a halfword destination
        # in the upper half of one.
        source = ("add r0, sp, #0\nstr r0, [sp, #12]\nadd r0, sp, #4\nadds r1, r5, #0\n"
                  "movs r2, #1\nlsls r2, r2, #26\nadds r2, #{}\nbl CpuSet")
        self.refused(r"source span overlaps a pointer-bearing local word", owner(source.format(3), frame=16),
                     stack_arguments=True)
        self.assertEqual(self.memory(self.walk(owner(source.format(2), frame=16), stack_arguments=True))[0]
                         ["source"], [-28, 8])
        half = ("add r0, sp, #8\nstr r0, [sp, #4]\nadds r0, r4, #0\nadd r1, sp, #4\nadds r1, #2\nmovs r2, #1\n"
                "bl CpuSet\nmovs r1, #0")
        self.refused(r"destination span overlaps a pointer-bearing local word", owner(half, frame=12),
                     stack_arguments=True)

    def test_a_killed_alias_in_a_loop_back_to_the_call(self):
        body = ("movs r6, #3\nloop:\nmov r0, sp\nmovs r1, #0\nstrh r1, [r0]\nadds r1, r5, #0\n"
                "movs r2, #1\nlsls r2, r2, #24\nadds r2, #4\nbl CpuSet\nsubs r6, #1\nbne loop")
        self.assertEqual(self.memory(self.walk(owner(body, frame=8)))[0]["killed"], [0])
        self.refused(r"R0 carried a local pointer",
                     owner(body.replace("loop:\nmov r0, sp", "loop:\nadds r3, r0, #0\nmov r0, sp"), frame=8))

    def test_memory_call_with_only_external_pointers_and_a_live_pointer_word(self):
        caller = ("push {r4, lr}\nsub sp, #8\nadd r3, sp, #4\nstr r3, [sp]\nmovs r3, #0\nmovs r2, #4\n"
                  "bl CpuSet\nadd sp, #8\npop {r4}\npop {r1}\nbx r1")
        (site,) = self.memory(self.walk(caller, stack_arguments=True))
        self.assertEqual((site["source"], site["destination"], site["killed"], site["pointer_words"]),
                         (None, None, [], [-16]))
        self.assertEqual(site["control"], [4, 0xFFFFFFFB])

    def test_a_pending_site_must_be_its_direct_call(self):
        self.build(fill())
        proof = match.BufferCallProof(self.rom, self.mapping, loop_replay=True, bios_wrappers=True)
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        instructions = {item.address: item for item in decoder.disasm(self.body[:16], BASE)}
        edges = {address: (address + item.size,) if address + item.size in instructions else ()
                 for address, item in instructions.items()}
        proof.bios_summaries.pending[(BASE + 4, 0x0814186C, None, None, (), (), ())] = None
        with self.assertRaisesRegex(ValueError, "BIOS CpuSet site is not its direct BL in the owner CFG"):
            proof.bios_summaries.finish(self.body, BASE, instructions, edges)
        # The owner's real CpuSet BL, recorded against another wrapper.
        proof = self.walk(fill())
        ((key, record),) = proof.bios_summaries.memory.items()
        decoded = {item.address: item for item in decoder.disasm(self.body, BASE)}
        site = record["site"]
        self.assertEqual(decoded[site].operands[0].imm, 0x0814186C)
        proof.bios_summaries.pending[(site, 0x08141868, -24, None, (), (), ())] = None
        with self.assertRaisesRegex(ValueError, "BIOS CpuFastSet site is not its direct BL in the owner CFG"):
            proof.bios_summaries.finish(self.body, BASE, {BASE: decoded[BASE], site: decoded[site]},
                                        {BASE: (site,), site: ()})

    def test_pending_memory_sites_must_be_discharged(self):
        self.build(fill())
        proof = match.BufferCallProof(self.rom, self.mapping, loop_replay=True, bios_wrappers=True)
        stack = [(False, False, True)] * 2
        proof.check_arguments(0x0814186C, {match.ARM_REG_R0: -8}, stack, {}, frozenset(), site=BASE + 0x20)
        with self.assertRaisesRegex(ValueError, "not discharged"):
            proof.fingerprint()
        with self.assertRaisesRegex(ValueError, "not discharged"):
            proof.bios_summary_lines()
        # Another function's CFG does not discharge it.
        proof.bios_summaries.finish(self.body, BASE, {}, {})
        self.assertTrue(proof.bios_summaries.pending)

    def test_aborted_loop_replay_records_are_restored(self):
        self.build(fill(), "movs r0, #0\nbx lr")
        proof = match.BufferCallProof(self.rom, self.mapping, loop_replay=True, bios_wrappers=True)
        state = proof.bios_summaries.copy()
        proof.check_arguments(0x08141898, {}, [(False, False, True)] * 2, {4: -8}, frozenset({-8}),
                              site=BASE + 0x30)
        self.assertTrue(proof.bios_summaries.scalar)
        proof.bios_summaries.restore(state)
        self.assertFalse(proof.bios_summaries.observed())
        calls = []
        original = match.BufferCallProof._check_arguments

        def aborted(self, address, *args, replay, **context):
            calls.append(replay)
            if not replay:
                self.bios_summaries.scalar["stale"] = {}
                raise match._LoopReplayRequired()
            return original(self, address, *args, replay=replay, **context)
        # A record made before the aborted pass survives it; the aborted pass's record does not.
        proof.check_arguments(0x08141898, {}, [(False, False, True)] * 2, {4: -8}, frozenset({-8}),
                              site=BASE + 0x30)
        before = dict(proof.bios_summaries.scalar)
        self.assertEqual(len(before), 1)
        with patch.object(match.BufferCallProof, "_check_arguments", aborted):
            proof.check_arguments(CALLEE, {match.ARM_REG_R0: -8}, [(False, False, True)] * 2, {},
                                  frozenset(), site=BASE + 0x40)
        self.assertEqual(calls, [False, True])
        self.assertEqual(proof.bios_summaries.scalar, before)

    def test_context_and_construction_guards(self):
        self.build(fill())
        for options in (dict(bios_wrappers=1), dict(bios_wrappers=True, stack_arguments=True,
                                                    discarded_exit_scratch={})):
            with self.subTest(options=options), self.assertRaises(ValueError):
                match.BufferCallProof(self.rom, self.mapping, **options)
        # The function-literal twin takes them (data_buffer_profile's FUNCTION_SCHEMA path); any
        # other subclass refuses.
        self.assertIsNotNone(match.FunctionBufferCallProof(self.rom, self.mapping, bios_wrappers=True).bios_summaries)

        class Other(match.BufferCallProof):
            pass
        with self.assertRaisesRegex(ValueError, "require the plain or function-literal buffer proof"):
            Other(self.rom, self.mapping, bios_wrappers=True)
        import local_long_branch_profile as scratch
        policy = dict(schema=scratch.DISCARDED_SCRATCH_SCHEMA, registers=[2, 3])
        match.BufferCallProof(self.rom, self.mapping, discarded_exit_scratch=policy)
        with self.assertRaisesRegex(ValueError, "require the plain or function-literal buffer proof"):
            match.BufferCallProof(self.rom, self.mapping, discarded_exit_scratch=policy, bios_wrappers=True)
        import bios_cpuset_fill_profile as fill_profile
        # A fill proof the base constructor accepts (its owner graph is not needed here).
        fill_proof = object.__new__(fill_profile.BiosFillProof)
        fill_proof.rom, fill_proof.mapping = self.rom, self.mapping
        match.BufferCallProof(self.rom, self.mapping, bios_fill_proof=fill_proof)
        with self.assertRaisesRegex(ValueError, "require the plain or function-literal buffer proof"):
            match.BufferCallProof(self.rom, self.mapping, bios_fill_proof=fill_proof, bios_wrappers=True)
        proof = match.BufferCallProof(self.rom, self.mapping, bios_wrappers=True)
        stack = [(False, False, True)] * 2
        for context, pattern in ((dict(site=None), "actual direct call site"),
                                 (dict(site=BASE, words={-8: ("constant", 1)}), "exclude word-provenance"),
                                 (dict(site=BASE, watched=(match.ARM_REG_R0 + 4,)), "exclude word-provenance"),
                                 (dict(site=BASE, frame_base=-8), "exclude word-provenance")):
            with self.subTest(context=context), self.assertRaisesRegex(ValueError, pattern):
                proof.check_arguments(0x08141898, {}, stack, {4: -8}, frozenset({-8}), **context)
        with self.assertRaisesRegex(ValueError, "link register"):
            proof.check_arguments(0x08141898, {match.ARM_REG_LR: -8}, stack, {}, frozenset(), site=BASE)
        with self.assertRaisesRegex(ValueError, "unaligned or outside"):
            proof.check_arguments(0x08141898, {}, stack, {4: -12}, frozenset({-8}), site=BASE)
        for attribute in ("word_provenance", "callee_frames", "single_word_stores", "forwarded_stack_arguments"):
            with self.subTest(attribute=attribute), patch.object(proof, attribute, True), \
                    self.assertRaisesRegex(ValueError, "exclude word-provenance"):
                proof.check_arguments(0x08141898, {}, stack, {4: -8}, frozenset({-8}), site=BASE)
        # Only the calls the walk would inspect are summarised.
        self.assertEqual(proof.check_arguments(0x08141898, {}, stack, {}, frozenset(), site=BASE), {})
        self.assertFalse(proof.bios_summaries.observed())

    # Evidence ------------------------------------------------------------------

    def report(self, proof, *extra, lines=None, fingerprint=None):
        summary = evidence.STACK_BUFFER_SUMMARY if proof.stack_arguments else evidence.BUFFER_SUMMARY
        return [f"* compiled : `{self.body.hex()}`", f"* buffer calls: {summary}",
                f"* buffer proof SHA-256: `{fingerprint or proof.fingerprint()}`",
                *(proof.loop_replay_lines() + proof.bios_summary_lines() if lines is None else lines), *extra,
                f"**MATCH - byte identical** - {len(self.body)}/{len(self.body)} bytes"]

    def accepted(self, lines, stack_arguments=False):
        return evidence.buffer_report_matches(lines, self.root, BASE, self.mapping,
                                              stack_arguments=stack_arguments)

    def test_report_replay_binds_the_summary(self):
        proof = self.walk(fill())
        lines = proof.bios_summary_lines()
        summary, gbatek, outputs, trusted, manifest = lines
        self.assertTrue(self.accepted(self.report(proof)))
        for name, edited in (("no summary", [gbatek, outputs, trusted, manifest]),
                             ("no GBATEK premise", [summary, outputs, trusted, manifest]),
                             ("no outputs premise", [summary, gbatek, trusted, manifest]),
                             ("no trust premise", [summary, gbatek, outputs, manifest]),
                             ("no premises", [summary, manifest]),
                             ("premises swapped", [summary, trusted, outputs, gbatek, manifest]),
                             ("no manifest", [summary, gbatek, outputs, trusted]),
                             ("none", []),
                             ("duplicated manifest", lines + [manifest]),
                             ("duplicated premise", [summary, gbatek, gbatek, outputs, trusted, manifest]),
                             ("indented", [" " + summary, gbatek, outputs, trusted, manifest]),
                             ("trust edited", [summary, gbatek, outputs, trusted.replace("not proved", "proved"), manifest]),
                             ("outputs edited", [summary, gbatek, outputs.replace("R0 or R1", "R0, R1 or R3"), trusted, manifest]),
                             ("GBATEK edited", [summary, gbatek.replace("preserves SP, ", ""), outputs, trusted, manifest]),
                             ("killed edited", [summary, gbatek, outputs, trusted, manifest.replace('"killed":[0]', '"killed":[]')])):
            with self.subTest(edit=name):
                self.assertNotEqual(edited, lines)
                self.assertFalse(self.accepted(self.report(proof, lines=edited)))
        self.assertFalse(self.accepted(self.report(proof, fingerprint="0" * 64)))
        self.assertFalse(self.accepted(self.report(proof), stack_arguments=True))
        # The same lines on an owner that applies no summary.
        plain = self.walk(owner("mov r0, sp\nbl callee", frame=8), "movs r1, #0\nstrh r1, [r0]\nmovs r0, #0\nbx lr")
        self.assertTrue(self.accepted(self.report(plain)))
        self.assertFalse(self.accepted(self.report(plain, *lines)))

    def test_report_replay_of_a_scalar_summary(self):
        caller = ("push {r4, lr}\nsub sp, #12\nadd r0, sp, #8\nstr r0, [sp]\nmovs r0, #1\n"
                  "bl callee\nadd sp, #12\npop {r4}\npop {r0}\nbx r0")
        proof = self.walk(caller, "push {r4, lr}\nmovs r0, #4\nbl Sqrt\npop {r4}\npop {r1}\nbx r1",
                          stack_arguments=True)
        self.assertTrue(self.accepted(self.report(proof), stack_arguments=True))
        self.assertFalse(self.accepted(self.report(proof, lines=[]), stack_arguments=True))

    def test_foreign_report_validators_refuse_the_lines(self):
        # A report check without buffer evidence refuses every line that starts with evidence.BUFFER_LINES, and
        # one with it compares every such line with the recomputed proof
        # (test_closed_report_replay.BufferLineTests replays each check).  The three summary lines, the
        # non-argument line, the call-kill line and the nested-call line are such lines.
        tree = ast.parse((ROOT / "tools" / "bios_wrapper_summary_profile.py").read_text())
        written = [node.value for node in ast.walk(tree) if isinstance(node, ast.Constant)
                   and isinstance(node.value, str) and node.value.startswith("* ")]
        self.assertEqual(len(written), 7)
        for line in written:
            with self.subTest(line=line):
                self.assertTrue(line.startswith(evidence.BUFFER_LINES))

    def test_the_data_buffer_and_restoring_owner_checks_admit_every_line(self):
        # A summary applied inside the data-buffer proof (080E0824) or by the restoring owner writes these
        # lines into its report; each check names the line kinds it admits.
        import data_buffer_profile
        tree = ast.parse((ROOT / "tools" / "bios_wrapper_summary_profile.py").read_text())
        kinds = sorted(node.value.split(":")[0] for node in ast.walk(tree) if isinstance(node, ast.Constant)
                       and isinstance(node.value, str) and node.value.startswith("* "))
        self.assertEqual(kinds, ["* buffer BIOS call kill", "* buffer BIOS manifest",
                                 "* buffer BIOS nested call", "* buffer BIOS nested call",
                                 "* buffer BIOS non-argument register", "* buffer BIOS premise",
                                 "* buffer BIOS summaries"])
        admission = (ROOT / "tools" / "owner_admission_profile.py").read_text()
        for kind in kinds:
            with self.subTest(kind=kind):
                self.assertIn(kind, data_buffer_profile.FIELDS)
                self.assertIn(f"'{kind}: '", admission)

    def test_only_the_plain_path_and_the_restoring_owner_opt_in(self):
        found = []
        for path in sorted((ROOT / "tools").glob("*.py")):
            tree = ast.parse(path.read_text())
            for function in ast.walk(tree):
                if not isinstance(function, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    continue
                for node in ast.walk(function):
                    if isinstance(node, ast.Call) and any(keyword.arg == "bios_wrappers"
                                                          for keyword in node.keywords):
                        (keyword,) = [k for k in node.keywords if k.arg == "bios_wrappers"]
                        self.assertIsInstance(keyword.value, ast.Constant)
                        name = getattr(node.func, "attr", getattr(node.func, "id", None))
                        found.append((path.name, function.name, name, keyword.value.value))
        self.assertEqual(sorted(found), [
            ("data_buffer_profile.py", "prove", "BufferCallProof", True),
            ("data_buffer_profile.py", "prove", "FunctionBufferCallProof", True),
            ("function_thunk_profile.py", "verify_source", "BufferCallProof", True),
            ("match.py", "main", "BufferCallProof", True), ("match.py", "main", "BufferCallProof", True),
            ("match_evidence.py", "buffer_report_matches", "BufferCallProof", True),
            ("match_evidence.py", "buffer_report_matches", "BufferCallProof", True),
            ("owner_runtime_profile.py", "verify", "BufferCallProof", True),
            # match.py's own plain root walk, re-run to re-derive the R12 exit join retry
            ("r12_exit_join_profile.py", "plain_refusal", "BufferCallProof", True)])


FILL_C = """typedef unsigned short u16;
typedef unsigned int u32;
extern void func_0814186C(const void *source, void *destination, u32 control);
void func_08000200(u16 *destination, u16 value)
{
    u16 fill;
    u16 *source = &fill;

    *source = value;
    func_0814186C(source, destination, %s);
}
"""
DATA_FILL_C = """typedef unsigned short u16;
typedef unsigned int u32;
extern u16 data_02000000[];
extern void func_0814186C(const void *source, void *destination, u32 control);
void func_08000200(u16 *destination, u16 value)
{
    u16 fill;
    u16 *source = &fill;

    *source = value;
    func_0814186C(source, destination, 0x01000010);
    data_02000000[0] = value;
}
"""
SQRT_C = """extern void func_08000400(int a, int b, int c, int d, int *e);
extern int func_08141898(int value);
int func_08000200(int value)
{
    int local;

    func_08000400(1, 2, 3, 4, &local);
    return func_08141898(value) + local;
}
"""
LITERAL_C = """extern void func_08000400(int *out, void (*callback)(void));
extern void func_08000500(void);
int func_08000200(void)
{
    int local;

    func_08000400(&local, func_08000500);
    return local;
}
"""
PLAIN_SQRT_C = """extern void func_08000400(int *out);
extern int func_08141898(int value);
int func_08000200(int value)
{
    int local;

    func_08000400(&local);
    return func_08141898(value) + local;
}
"""
# CpuSet fills a halfword from a local, and the next call's callee writes R0 before reading it.
CALL_KILL_C = """typedef unsigned short u16;
typedef unsigned int u32;
extern void func_0814186C(const void *source, void *destination, u32 control);
extern u32 func_08000400(void);
u32 func_08000200(u16 *destination, u16 value)
{
    u16 fill;
    u16 *source = &fill;

    *source = value;
    func_0814186C(source, destination, 0x01000010);
    return func_08000400();
}
"""
NATIVE = 0x08000200


def tools_present():
    import shutil
    return Path(os.path.expandvars(match.DEFAULT_CC)).is_file() and \
        all(shutil.which(tool) for tool in (match.DEFAULT_AS, match.DEFAULT_LD, match.DEFAULT_OBJCOPY))


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class BiosWrapperNativeTests(unittest.TestCase):
    """agbcc-compiled owners through match.py, replayed by report_matches."""

    def setUp(self):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix="bios_wrappers_native_", dir=scratch)
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def build(self, source, callee="bx lr", second="bx lr", objects=b"{}\n"):
        import argparse
        root = self.root
        for name in ("src", "include", "config", "symbols", "build"):
            (root / name).mkdir(parents=True, exist_ok=True)
        work = root / "build"
        text = (".syntax unified\n.arch armv4t\n.thumb\n.text\n.global callee, callee_end\n"
                f"callee:\n{callee}\ncallee_end:\n.org 0x100\nsecond:\n{second}\nsecond_end:\n")
        (work / "callee.s").write_text(text)
        for command in (
                [match.DEFAULT_AS, "-mthumb-interwork", str(work / "callee.s"), "-o", str(work / "callee.o")],
                [match.DEFAULT_LD, "-Ttext=0x08000400", "-e", "callee", str(work / "callee.o"),
                 "-o", str(work / "callee.elf")],
                [match.DEFAULT_OBJCOPY, "-O", "binary", "--only-section=.text", str(work / "callee.elf"),
                 str(work / "callee.bin")]):
            subprocess.run(command, check=True, capture_output=True)
        code = (work / "callee.bin").read_bytes()
        rom = bytearray(0x081418A0 - BASE)
        rom[0x400:0x400 + len(code)] = code
        image = match.elf_image((work / "callee.elf").read_bytes())
        symbols = {symbol["name"]: symbol["value"] for symbol in image["symbols"]}
        entries = [{"rom": f"0x{symbols[name]:08X}", "end": f"0x{symbols[name + '_end']:08X}", "mode": "thumb"}
                   for name in ("callee", "second")]
        for address, (_, _, wrapper) in sorted(bios.WRAPPERS.items()):
            rom[address - BASE:address - BASE + len(wrapper)] = wrapper
            entries.append({"rom": f"0x{address:08X}", "end": f"0x{address + len(wrapper):08X}", "mode": "thumb"})
        (root / "src/08000200.c").write_text(source)
        (root / "config/data_symbols.json").write_bytes(objects)
        args = argparse.Namespace(cc=match.DEFAULT_CC, cpp=match.DEFAULT_CPP, assembler=match.DEFAULT_AS,
                                  objcopy=match.DEFAULT_OBJCOPY, linker=match.DEFAULT_LD, flags=match.DEFAULT_FLAGS)
        runner = match.Runner(match.DEFAULT_CC, root=root, wsl_path=match.DEFAULT_WSL_PATH, timeout=120)
        with runner.workspace() as workspace:
            _, _, original = match.compile_object(runner, workspace, args, root, NATIVE, "src/08000200.c")
            symbol, _ = match.function_record(original, "func_08000200", NATIVE, True)
            entries.insert(0, {"rom": f"0x{NATIVE:08X}", "end": f"0x{NATIVE + symbol['size']:08X}", "mode": "thumb"})
            mapping = json.dumps(entries).encode()
            body, _, _ = match.link_calls(runner, workspace, args, original, NATIVE, mapping, len(rom),
                                          bytes(rom), objects, {})
        rom[NATIVE - BASE:NATIVE - BASE + len(body)] = body
        (root / "config/functions.json").write_bytes(mapping)
        (root / "symbols/functions.txt").write_text("".join(
            f"{int(e['rom'], 16):08X} {int(e['end'], 16):08X} {int(e['end'], 16) - int(e['rom'], 16)} 0 return\n"
            for e in entries))
        (root / "baserom.bin").write_bytes(bytes(rom))

    def run_match(self, disabled=False):
        """match.py on the owner; `disabled` runs it with no wrapper covered (the matcher before #192)."""
        report = self.root / "docs/match/08000200.md"
        if report.exists():
            report.unlink()
        environment = dict(os.environ, FFTA_ROM=str(self.root / "baserom.bin"), PYTHONDONTWRITEBYTECODE="1")
        command = [sys.executable, str(ROOT / "tools/match.py"), "--root", str(self.root), "0x08000200"]
        if disabled:
            command = [sys.executable, "-c",
                       "import runpy, sys; sys.path.insert(0, sys.argv[1]); import bios_wrapper_summary_profile as b; "
                       "b.BiosWrapperSummaries.covers = staticmethod(lambda address: False); "
                       "sys.argv = sys.argv[2:]; runpy.run_path(sys.argv[0], run_name='__main__')",
                       str(ROOT / "tools"), *command[1:]]
        result = subprocess.run(command, capture_output=True, text=True, env=environment, timeout=600)
        return result.returncode, result.stdout + result.stderr, report.read_text() if report.exists() else None

    def replays(self, report):
        with patch.dict(os.environ, FFTA_ROM=str(self.root / "baserom.bin")):
            return evidence.report_matches(report, self.root, NATIVE)

    def test_fill_owner_matches_and_its_report_replays(self):
        self.build(FILL_C % "0x01000010")
        code, output, report = self.run_match()
        self.assertEqual(code, 0, output)
        self.assertIn(f"* verification: `{evidence.BUFFER_SCHEMA}`", report.splitlines())
        (manifest,) = [line for line in report.splitlines() if line.startswith("* buffer BIOS manifest: ")]
        (site,) = json.loads(manifest.split("`")[1])["memory_sites"]
        self.assertEqual((site["routine"], site["source"][1], site["destination"], site["killed"]),
                         ("CpuSet", 2, None, [0]))
        self.assertTrue(self.replays(report))
        (summary,) = [line for line in report.splitlines() if line.startswith("* buffer BIOS summaries: ")]
        for premise in PREMISE_LINES:
            self.assertIn(premise, report.splitlines())
        for name, edited in (("summary", report.replace(summary + "\n", "")),
                             ("GBATEK premise", report.replace(GBATEK_PREMISE + "\n", "")),
                             ("outputs premise", report.replace(OUTPUTS_PREMISE + "\n", "")),
                             ("trust premise", report.replace(TRUSTED_PREMISE + "\n", "")),
                             ("manifest", report.replace(manifest + "\n", "")),
                             ("both", report.replace(summary + "\n", "").replace(manifest + "\n", "")),
                             ("control", report.replace(manifest, manifest.replace('"count":null', '"count":16'))),
                             ("schema", report.replace(evidence.BUFFER_SCHEMA, evidence.STACK_BUFFER_SCHEMA)),
                             ("linked", report.replace(evidence.BUFFER_SCHEMA, evidence.FRAMED_LINKED_SCHEMA))):
            with self.subTest(edit=name):
                self.assertNotEqual(edited, report)
                self.assertFalse(self.replays(edited))

    def test_fill_owner_beside_typed_data_composes_with_the_data_buffer_schema(self):
        import data_buffer_profile as data_buffer
        self.build(DATA_FILL_C, objects=b'{"data_02000000": "0x02000000"}\n')
        code, output, report = self.run_match()
        self.assertEqual(code, 0, output)
        lines = report.splitlines()
        self.assertIn(f"* verification: `{data_buffer.SCHEMA}`", lines)
        bios_lines = [line for line in lines if line.startswith("* buffer BIOS")]
        self.assertEqual(len(bios_lines), 5)
        self.assertEqual(bios_lines[1:4], PREMISE_LINES)
        self.assertTrue(self.replays(report))
        summary, gbatek, outputs, trusted, manifest = bios_lines
        for name, edited in (("summary", report.replace(summary + "\n", "")),
                             ("GBATEK premise", report.replace(gbatek + "\n", "")),
                             ("outputs premise", report.replace(outputs + "\n", "")),
                             ("trust premise", report.replace(trusted + "\n", "")),
                             ("manifest", report.replace(manifest + "\n", "")),
                             ("premises swapped", report.replace(outputs + "\n" + trusted, trusted + "\n" + outputs)),
                             ("outputs edited", report.replace(outputs, outputs.replace("not proved", "proved"))),
                             ("trust edited", report.replace(trusted, trusted.replace("not proved", "proved"))),
                             ("duplicated", report.replace(manifest, manifest + "\n" + manifest)),
                             ("all", "\n".join(line for line in lines if not line.startswith("* buffer BIOS")) + "\n")):
            with self.subTest(edit=name):
                self.assertNotEqual(edited, report)
                self.assertFalse(self.replays(edited))

    def test_copy_mode_fill_source_is_refused(self):
        self.build(FILL_C % "0x00000010")
        code, output, report = self.run_match()
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertIn("buffer callee 0x0814186C: buffer access is unaligned or outside allocated local words", output)

    def test_function_buffer_reports_refuse_the_lines(self):
        # The function-literal buffer proof applies no summary, so its reports carry no BIOS line.
        self.build(LITERAL_C, "movs r2, #0\nstr r2, [r0]\nmovs r0, #0\nmovs r1, #0\nbx lr")
        code, output, report = self.run_match()
        self.assertEqual(code, 0, output)
        self.assertIn(f"* verification: `{evidence.FUNCTION_BUFFER_SCHEMA}`", report.splitlines())
        self.assertTrue(self.replays(report))
        stray = "* buffer BIOS summaries: `gba-bios-swi-wrapper-summaries-v1` " + bios.CONTRACT
        self.assertFalse(self.replays(report.replace("* buffer calls:", stray + "\n* buffer calls:", 1)))

    def test_a_wrapper_call_with_no_live_pointer_leaves_the_report_unchanged(self):
        # The buffer callee receives &local; the later Sqrt call receives no pointer. The report
        # is byte for byte the report the matcher writes with every summary disabled.
        self.build(PLAIN_SQRT_C, "movs r1, #0\nstr r1, [r0]\nmovs r0, #0\nbx lr")
        code, output, report = self.run_match()
        self.assertEqual(code, 0, output)
        self.assertIn(f"* verification: `{evidence.BUFFER_SCHEMA}`", report.splitlines())
        self.assertIn("bl #0x8141898", report)
        self.assertFalse([line for line in report.splitlines() if line.startswith("* buffer BIOS")])
        code, output, disabled = self.run_match(disabled=True)
        self.assertEqual(code, 0, output)
        self.assertEqual(report, disabled)
        self.assertTrue(self.replays(report))

    def test_a_following_call_whose_callee_writes_r0_first_matches_and_replays(self):
        self.build(CALL_KILL_C, "movs r0, #7\nbx lr")
        code, output, report = self.run_match()
        self.assertEqual(code, 0, output)
        self.assertIn(f"* verification: `{evidence.BUFFER_SCHEMA}`", report.splitlines())
        (manifest,) = [line for line in report.splitlines() if line.startswith("* buffer BIOS manifest: ")]
        (site,) = json.loads(manifest.split("`")[1])["memory_sites"]
        (kill,) = site["call_kills"]
        self.assertEqual((site["killed"], kill["callee"], kill["register"], kill["kills"]),
                         ([0], 0x08000400, 0, [[0x08000400, 0]]))
        self.assertEqual(kill["site"], site["site"] + 4)
        (kill_line,) = [line for line in report.splitlines() if line.startswith("* buffer BIOS call kill: ")]
        self.assertEqual(report.splitlines()[report.splitlines().index(manifest) + 1], kill_line)
        self.assertTrue(self.replays(report))
        states = kill_line[kill_line.rindex("("):]
        for edited in (report.replace(kill_line + "\n", ""),
                       report.replace(kill_line, kill_line.replace(states, "(%d states)" % (kill["states"] + 1))),
                       report.replace(kill_line, kill_line.replace("kills r0", "kills r1")),
                       report.replace(kill_line, kill_line + "\n" + kill_line)):
            with self.subTest(edited=edited.count("* buffer BIOS call kill: ")):
                self.assertFalse(self.replays(edited))
        self.assertFalse(self.replays(report.replace(manifest, manifest.replace(
            kill["body_sha256"], "0" * 64))))
        # A callee that reads R0 first: the carried address may be observed, so the call refuses.
        self.build(CALL_KILL_C, "adds r0, #7\nbx lr")
        code, output, report = self.run_match()
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertIn("buffer callee 0x0814186C: R0 carried a local pointer into BIOS CpuSet and is not "
                      "written before any read, call or return", output)

    def test_scalar_wrapper_beside_a_pointer_word_matches_and_replays(self):
        self.build(SQRT_C, "ldr r0, [sp]\nmovs r1, #0\nstr r1, [r0]\nmovs r0, #0\nbx lr")
        code, output, report = self.run_match()
        self.assertEqual(code, 0, output)
        self.assertIn(f"* verification: `{evidence.STACK_BUFFER_SCHEMA}`", report.splitlines())
        (manifest,) = [line for line in report.splitlines() if line.startswith("* buffer BIOS manifest: ")]
        (site,) = json.loads(manifest.split("`")[1])["scalar_sites"]
        self.assertEqual((site["routine"], site["depth"]), ("Sqrt", 0))
        self.assertTrue(self.replays(report))
        self.assertFalse(self.replays(report.replace(manifest + "\n", "")))


# ---- the non-argument route through match.py, which issues the report as __main__ ----------------
# func_08000400 leaves the address of `source` in R3 for func_0814186C (the CpuSet wrapper), which takes
# only R0-R2; the optional later call writes R3 before anything reads it.
NON_ARGUMENT_C = """typedef unsigned short u16;
typedef unsigned int u32;
extern void func_08000400(u32 *count, u32 *x, u32 *y, const u16 **source);
extern void func_08000500(u32 a, u32 b, u32 c, u32 d);
extern void func_0814186C(const void *source, void *destination, u32 control);
void func_08000200(u16 *destination)
{
    u32 count, x, y;
    const u16 *source;

    func_08000400(&count, &x, &y, &source);
    func_0814186C(source, destination, count);
%s}
"""
LATER_CALL = "    func_08000500(x, y, count, 7);\n"


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class NonArgumentNativeTests(unittest.TestCase):
    setUp = BiosWrapperNativeTests.setUp
    build = BiosWrapperNativeTests.build
    run_match = BiosWrapperNativeTests.run_match
    replays = BiosWrapperNativeTests.replays

    def test_a_dead_r3_is_issued_and_replayed_with_its_line(self):
        self.build(NON_ARGUMENT_C % LATER_CALL)
        code, output, report = self.run_match()
        self.assertEqual(code, 0, output)
        lines = report.splitlines()
        stated = [line for line in lines if line.startswith("* buffer BIOS non-argument register: ")]
        self.assertEqual(len(stated), 1, output)
        self.assertTrue(stated[0].startswith("* buffer BIOS non-argument register: r3 carried local "), stated)
        self.assertIn(f"* buffer BIOS premise: {bios.OUTPUTS_NON_ARGUMENT}", lines)
        self.assertNotIn(f"* buffer BIOS premise: {bios.OUTPUTS}", lines)
        self.assertTrue(self.replays(report))
        self.assertFalse(self.replays(report.replace(stated[0] + "\n", "")))
        with patch.object(bios.NON_ARGUMENT_POLICY, "enabled", False):
            self.assertFalse(self.replays(report))

    def test_an_r3_live_at_the_return_refuses_at_issue(self):
        self.build(NON_ARGUMENT_C % "")
        code, output, report = self.run_match()
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertIn("R3 carried a local pointer into BIOS CpuSet and is not written before any read, call or "
                      "return", output)



# ---- a walked callee's own CpuSet call through match.py (NESTED_OWN_POLICY) ----------------------------
# The owner hands &local to func_08000400, which stores through it and then fills an external destination
# from a halfword of its own frame (agbcc's CpuFill16 shape; 0810EC04 in the ROM).
NESTED_C = """typedef unsigned int u32;
extern void func_08000400(u32 *out);
u32 func_08000200(void)
{
    u32 local;

    func_08000400(&local);
    return local;
}
"""
NESTED_CALLEE = (".set CpuSet, 0x0814186C\npush {r4, lr}\nsub sp, #8\nmovs r1, #0\nstr r1, [r0]\nmov r0, sp\n"
                 "movs r1, #5\nstrh r1, [r0]\nmovs r1, #6\nlsls r1, r1, #24\nmovs r2, #1\nlsls r2, r2, #24\n"
                 "adds r2, #16\nbl CpuSet\nmovs r0, #0\nadd sp, #8\npop {r4}\npop {r1}\nbx r1")


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class NestedOwnNativeTests(unittest.TestCase):
    setUp = BiosWrapperNativeTests.setUp
    build = BiosWrapperNativeTests.build
    run_match = BiosWrapperNativeTests.run_match
    replays = BiosWrapperNativeTests.replays

    def run_policy_off(self):
        """match.py on the owner with NESTED_OWN_POLICY disabled (the matcher before the rule)."""
        environment = dict(os.environ, FFTA_ROM=str(self.root / "baserom.bin"), PYTHONDONTWRITEBYTECODE="1")
        command = [sys.executable, "-c",
                   "import runpy, sys; sys.path.insert(0, sys.argv[1]); import bios_wrapper_summary_profile as b; "
                   "b.NESTED_OWN_POLICY.enabled = False; "
                   "sys.argv = sys.argv[2:]; runpy.run_path(sys.argv[0], run_name='__main__')",
                   str(ROOT / "tools"), str(ROOT / "tools/match.py"), "--root", str(self.root), "0x08000200"]
        result = subprocess.run(command, capture_output=True, text=True, env=environment, timeout=600)
        report = self.root / "docs/match/08000200.md"
        return result.returncode, result.stdout + result.stderr, report.read_text() if report.exists() else None

    def test_a_callees_own_fill_is_issued_and_replayed_with_its_line(self):
        self.build(NESTED_C, NESTED_CALLEE)
        code, output, report = self.run_match()
        self.assertEqual(code, 0, output)
        lines = report.splitlines()
        self.assertIn(f"* verification: `{evidence.STACK_BUFFER_SCHEMA}`", lines)
        (manifest,) = [line for line in lines if line.startswith("* buffer BIOS manifest: ")]
        (site,) = json.loads(manifest.split("`")[1])["memory_sites"]
        self.assertEqual((site["routine"], site["source"], site["destination"], site["killed"]),
                         ("CpuSet", [-16, 2], None, [0]))
        self.assertEqual((site["nested"]["callee"], site["nested"]["depth"]), (0x08000400, 1))
        self.assertTrue(0x08000400 < site["site"] < site["nested"]["end"])
        (nested,) = [line for line in lines if line.startswith("* buffer BIOS nested call: ")]
        self.assertEqual(lines[lines.index(manifest) + 1], nested)
        self.assertTrue(nested.startswith(f"* buffer BIOS nested call: CpuSet at 0x{site['site']:08X} is the own "
                                          "call of walked callee 0x08000400 "), nested)
        self.assertTrue(self.replays(report))
        for name, edited in (("no nested line", report.replace(nested + "\n", "")),
                             ("nested line twice", report.replace(nested, nested + "\n" + nested)),
                             ("depth edited", report.replace(nested, nested.replace("walk depth 1", "walk depth 0"))),
                             ("record edited", report.replace(manifest, manifest.replace('"depth":1', '"depth":2')))):
            with self.subTest(edit=name):
                self.assertNotEqual(edited, report)
                self.assertFalse(self.replays(edited))
        with patch.object(bios.NESTED_OWN_POLICY, "enabled", False):
            self.assertFalse(self.replays(report))

    def test_with_the_policy_off_the_owner_is_refused_at_issue(self):
        self.build(NESTED_C, NESTED_CALLEE)
        code, output, report = self.run_policy_off()
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertIn("buffer callee 0x08000400: buffer callee 0x0814186C: BIOS memory wrapper is summarised only "
                      "at the owner's own call", output)


# ---- an owner-frame address handed down to a callee's CpuSet call through match.py (NESTED_OWNER_POLICY) ------
# The owner hands its `u16 position[4]` to func_08000400, which copies 4 halfwords from 0x06000000 into it and
# returns with R1 unwritten (0813EC64's bytes, with 0813C0EC as the owner in the ROM).
OWNER_C = """typedef unsigned short u16;
extern void func_08000400(const void *source, u16 *position);
u16 func_08000200(void)
{
    u16 position[4];

    func_08000400((const void *)0x06000000, position);
    return position[0] + position[3];
}
"""
OWNER_CALLEE = ".set CpuSet, 0x0814186C\npush {lr}\nmovs r2, #4\nbl CpuSet\npop {r0}\nbx r0"


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class NestedOwnerNativeTests(unittest.TestCase):
    setUp = BiosWrapperNativeTests.setUp
    build = BiosWrapperNativeTests.build
    run_match = BiosWrapperNativeTests.run_match
    replays = BiosWrapperNativeTests.replays

    def run_policy_off(self):
        """match.py on the owner with NESTED_OWNER_POLICY disabled (the matcher before the rule)."""
        environment = dict(os.environ, FFTA_ROM=str(self.root / "baserom.bin"), PYTHONDONTWRITEBYTECODE="1")
        command = [sys.executable, "-c",
                   "import runpy, sys; sys.path.insert(0, sys.argv[1]); import bios_wrapper_summary_profile as b; "
                   "b.NESTED_OWNER_POLICY.enabled = False; "
                   "sys.argv = sys.argv[2:]; runpy.run_path(sys.argv[0], run_name='__main__')",
                   str(ROOT / "tools"), str(ROOT / "tools/match.py"), "--root", str(self.root), "0x08000200"]
        result = subprocess.run(command, capture_output=True, text=True, env=environment, timeout=600)
        report = self.root / "docs/match/08000200.md"
        return result.returncode, result.stdout + result.stderr, report.read_text() if report.exists() else None

    def test_an_owner_frame_copy_is_issued_and_replayed_with_its_line(self):
        self.build(OWNER_C, OWNER_CALLEE)
        code, output, report = self.run_match()
        self.assertEqual(code, 0, output)
        lines = report.splitlines()
        self.assertIn(f"* verification: `{evidence.STACK_BUFFER_SCHEMA}`", lines)
        (manifest,) = [line for line in lines if line.startswith("* buffer BIOS manifest: ")]
        (site,) = json.loads(manifest.split("`")[1])["memory_sites"]
        self.assertEqual((site["routine"], site["site"], site["source"], site["destination"][1], site["killed"]),
                         ("CpuSet", 0x08000404, None, 8, [1]))
        nested = site["nested"]
        self.assertEqual((nested["frame"], nested["callee"], nested["depth"], nested["owner"]),
                         ("owner", 0x08000400, 1, NATIVE))
        ((entered_by, entered_at),) = nested["chain"]
        self.assertEqual(entered_by, 0x08000400)
        ((register, walks),) = nested["walks"]
        self.assertEqual((register, walks[0], walks[-1][0]), (1, [0x08000400, 0x08000408], NATIVE))
        self.assertEqual(walks[-1][1], entered_at + 4)
        (line,) = [line for line in lines if line.startswith("* buffer BIOS nested call: ")]
        self.assertEqual(lines[lines.index(manifest) + 1], line)
        self.assertTrue(line.startswith("* buffer BIOS nested call: CpuSet at 0x08000404 in walked callee "
                                        "0x08000400 "), line)
        self.assertTrue(self.replays(report))
        for name, edited in (("no nested line", report.replace(line + "\n", "")),
                             ("nested line twice", report.replace(line, line + "\n" + line)),
                             ("walk edited", report.replace(line, line.replace("from 0x08000408", "from 0x0800040A"))),
                             ("record edited", report.replace(manifest, manifest.replace('"depth":1', '"depth":2')))):
            with self.subTest(edit=name):
                self.assertNotEqual(edited, report)
                self.assertFalse(self.replays(edited))
        with patch.object(bios.NESTED_OWNER_POLICY, "enabled", False):
            self.assertFalse(self.replays(report))

    def test_with_the_policy_off_the_owner_is_refused_at_issue(self):
        self.build(OWNER_C, OWNER_CALLEE)
        code, output, report = self.run_policy_off()
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertIn("buffer callee 0x08000400: buffer callee 0x0814186C: BIOS memory wrapper is summarised only "
                      "at the owner's own call", output)


if __name__ == "__main__":
    unittest.main()
