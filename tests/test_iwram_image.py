"""Call-via calls into the boot IWRAM code image (iwram_image_profile).

The fixture is one assembled image linked at 0x08000000 with the boot path at its pinned addresses:
the entry branch, the ARM reset code, MAIN, BOOT, the copier and its CpuSet call, the CpuSet wrapper
and agbcc's call-via thunks, and a small image (a clear and three probes) the copier copies to
0x03005E78.  No game ROM is needed.
"""
import collections
import contextlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import match
import callee_restores
import iwram_image_profile as iwram
import call_via_target_profile as call_via

BASE = match.ROM_BASE
R2 = match.RUNTIME_HELPERS["_call_via_r2"]
R3 = match.RUNTIME_HELPERS["_call_via_r3"]
DESTINATION = 0x03005E78
OWNER = 0x08010000
TABLE = 0x08020000
SOURCE = 0x08003000

# The image: a byte clear (the shape the game's clear has), a routine that writes through R3 past
# the owner's local, one that clobbers R4, and one that leaves R4 alone.
IMAGE = """img_start:
img_clear:
    push {lr}
    adds r2, r0, #0
    cmp r1, #0
    ble 2f
1:  movs r0, #0
    strb r0, [r2]
    adds r2, #1
    subs r1, #1
    bgt 1b
2:  pop {r0}
    bx r0
img_far:
    movs r0, #0
    str r0, [r3, #64]
    bx lr
img_r4:
    movs r4, #1
    bx lr
img_quiet:
    movs r0, #0
    bx lr
    .balign 4
img_end:
"""
ENTRIES = ("img_clear", "img_far", "img_r4", "img_quiet")
# A routine that returns its own frame address in R2 (released_scratch_profile), placed before img_quiet.
REL = "img_rel:\n    push {lr}\n    sub sp, #8\n    mov r2, sp\n    add sp, #8\n    pop {r0}\n    bx r0\n"
# E: called with a released address in R0, it stores R1 over its own saved LR.
E_BODY = "push {lr}\nstr r1, [r0, #8]\npop {r0}\nbx r0"


def released_shape(site_a, after_a, rel, word=None):
    """rv-137's E7 shape: site A (`site_a`, passing no stack address, so it is not resolved) leaves R2
    to its caller, which hands it to func_E as E's saved LR (`after_a` runs first); site B then passes
    the caller's frame to img_rel (canonical address `rel`) through _call_via_r3, so img_rel is walked
    and its release recorded.  Sound: the read of R2 after site A refuses, whatever the walk's order,
    because site A's call is keyed by the routine its value names (released_scratch_profile.call_key).
    `rel_word`, an aligned word site A may read its target from, holds `word` (default `rel`)."""
    return (f"push {{r4, lr}}\nsub sp, #8\nmovs r1, #0\n{site_a}\n{after_a}adds r0, r2, #0\nmovs r1, #0\n"
            f"bl func_E\nmov r0, sp\nldr r3, ={rel}\nbl 0x{R3:08X}\nmovs r2, #0\nadd sp, #8\npop {{r4}}\n"
            f"pop {{r0}}\nbx r0\n.ltorg\n.balign 4\nrel_word:\n.word {rel if word is None else word}\n")


def owner(entry="img_clear", *, held="r3", after="movs r3, #0\nstr r3, [sp]", load="table"):
    """The 0x08005954 shape: a frame address live in `held` across a call through _call_via_r2 whose
    R2 is read from a ROM table word (or a literal) holding an image routine's Thumb address."""
    index = ENTRIES.index(entry) if entry in ENTRIES else 0
    fetch = (f"ldr r0, =0x{TABLE:08X}\nldr r2, [r0, #{4 * index}]" if load == "table" else
             f"ldr r2, ={load}")
    return (f"push {{r4, lr}}\nsub sp, #8\nmov {held}, sp\n" + ("mov r3, sp\n" if held != "r3" else "") +
            f"{fetch}\nldr r0, =0x02000000\nmovs r1, #8\nbl 0x{R2:08X}\n{after}\n"
            "add sp, #8\npop {r4}\npop {r0}\nbx r0\n.ltorg")


def assembly(owner_body, *, control="((img_end - img_start) / 2)", destination=f"0x{DESTINATION:08X}"):
    table = "".join(f".word 0x{DESTINATION:08X} + ({name} - img_start) + 1\n" for name in ENTRIES)
    return f""".syntax unified
.arch armv4t
.text
.global owner, owner_end, img_start, img_end, leaf, boot, copier
.arm
entry:
    b reset
.org 0xC0
reset:
    mov r0, #0x12
    ldr r1, =0x08000255
    mov lr, pc
    bx r1
    b reset
    .ltorg
.thumb
.org 0x254
main:
    push {{lr}}
    bl leaf
.org 0x276
    bl boot
    pop {{r0}}
    bx r0
.org 0x300
leaf:
    movs r0, #0
    bx lr
.org 0x2710
boot:
    push {{lr}}
    ldr r0, =0x03000930
    ldr r1, [r0]
    cmp r1, #0
    bne 1f
    movs r1, #1
1:  str r1, [r0]
.org 0x2742
    bl copier
    pop {{r0}}
    bx r0
    .ltorg
.org 0x2768
copier:
    push {{lr}}
.org 0x2790
    ldr r0, =img_start
    ldr r1, ={destination}
    ldr r2, copy_control
    bl cpuset
    pop {{r0}}
    bx r0
    .ltorg
    .balign 4
copy_control:
    .word {control}
.org 0x{SOURCE - BASE:x}
{IMAGE}
.org 0x{OWNER - BASE:x}
owner:
{owner_body}
owner_end:
.org 0x{TABLE - BASE:x}
{table}
.org 0x14186C
cpuset:
    svc #0x0b
    bx lr
.org 0x{R2 - BASE - 8:x}
    bx r0
    nop
    bx r1
    nop
    bx r2
    nop
    bx r3
    nop
"""


@unittest.skipUnless(all(subprocess.run(["which", tool], capture_output=True).returncode == 0
                         for tool in ("arm-none-eabi-as", "arm-none-eabi-ld", "arm-none-eabi-objcopy")),
                     "ARM binutils required")
class IwramImageTests(unittest.TestCase):
    def setUp(self):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix="iwram_image_", dir=scratch)
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        iwram._CACHE.clear()
        self.addCleanup(iwram._CACHE.clear)

    def build(self, owner_body, **options):
        (self.root / "f.s").write_text(assembly(owner_body, **options))
        self.build_text()

    def build_text(self):
        for command in (
                ["arm-none-eabi-as", "-mthumb-interwork", str(self.root / "f.s"), "-o", str(self.root / "f.o")],
                ["arm-none-eabi-ld", "-Ttext=0x08000000", "-e", "owner", str(self.root / "f.o"),
                 "-o", str(self.root / "f.elf")],
                ["arm-none-eabi-objcopy", "-O", "binary", "--only-section=.text", str(self.root / "f.elf"),
                 str(self.root / "f.bin")]):
            subprocess.run(command, check=True, capture_output=True)
        image = match.elf_image((self.root / "f.elf").read_bytes())
        self.symbols = {symbol["name"]: symbol["value"] for symbol in image["symbols"]}
        self.rom = bytearray((self.root / "f.bin").read_bytes())
        self.entries = [
            {"rom": f"0x{OWNER:08X}", "end": f"0x{self.symbols['owner_end']:08X}", "mode": "thumb"},
            {"rom": f"0x{self.symbols['leaf']:08X}", "end": f"0x{self.symbols['leaf'] + 4:08X}", "mode": "thumb"},
            {"rom": f"0x{self.symbols['boot']:08X}", "end": "0x08002768", "mode": "thumb"},
            {"rom": "0x08002768", "end": "0x080027B0", "mode": "thumb"},
            {"rom": f"0x{iwram.CPUSET:08X}", "end": f"0x{iwram.CPUSET + 4:08X}", "mode": "thumb"}] + [
            {"rom": f"0x{R2 + 4 * (n - 2):08X}", "end": f"0x{R2 + 4 * (n - 2) + 2:08X}", "mode": "thumb"}
            for n in range(4)]

    def prove(self, *, kind=match.BufferCallProof):
        rom, mapping = bytes(self.rom), json.dumps(self.entries).encode()
        body = rom[OWNER - BASE:self.symbols["owner_end"] - BASE]
        proof = kind(rom, mapping, stack_arguments=True, loop_replay=True, bios_wrappers=True,
                     dead_registers=True, call_via_targets=True)
        match.verify_leaf_instructions(body, OWNER, True, buffer_proof=proof, call_resolver=proof.target,
                                       incoming_narrow_reads=True)
        return proof

    def walk(self, owner_body, **options):
        self.build(owner_body, **options)
        return self.prove()

    def refused(self, pattern, owner_body=None, **options):
        if owner_body is not None:
            self.build(owner_body, **options)
        with self.assertRaisesRegex(ValueError, pattern):
            self.prove()

    def site(self):
        """The owner's `bl _call_via_r2`."""
        from capstone import Cs, CS_ARCH_ARM, CS_MODE_THUMB
        body = bytes(self.rom[OWNER - BASE:self.symbols["owner_end"] - BASE])
        (site,) = [instruction.address for instruction in Cs(CS_ARCH_ARM, CS_MODE_THUMB).disasm(body, OWNER)
                   if instruction.mnemonic == "bl" and instruction.op_str == f"#0x{R2:x}"]
        return site

    # The derivation ------------------------------------------------------------

    def test_the_boot_copy_is_derived_from_the_rom(self):
        self.build(owner())
        image = iwram.derive(bytes(self.rom), self.entries)
        length = self.symbols["img_end"] - self.symbols["img_start"]
        self.assertEqual((image.destination, image.source, image.length, image.evidence["unit"]),
                         (DESTINATION, SOURCE, length, 2))
        words = [value for _, value in image.evidence["words"]]
        self.assertIn(DESTINATION, words)
        self.assertEqual(sorted(value for value in words if value & 1),
                         sorted(DESTINATION + self.symbols[name] - SOURCE + 1 for name in ENTRIES))

    def test_every_link_of_the_boot_path_is_checked(self):
        self.build(owner())
        cases = {
            "entry branch": (0, struct.pack("<I", 0xEA00002F)),
            "reset target": (self.symbols["leaf"] - BASE, b""),
            "MAIN calls a non-leaf": (self.symbols["leaf"] - BASE, struct.pack("<H", 0xE7FE)),
            "BOOT returns first": (0x2720, struct.pack("<H", 0x4770)),
            "copier calls first": (0x2780, struct.pack("<HH", 0xF000, 0xF800)),
            "CpuSet bytes": (iwram.CPUSET - BASE, struct.pack("<H", 0xDF0C)),
            # The copier still runs straight to its copy site, which no longer calls CpuSet.
            "copy site": (iwram.COPY_SITE - BASE, struct.pack("<HH", 0x46C0, 0x46C0)),
        }
        reset_literal = next(offset for offset in range(0xC0, 0x100, 4)
                             if struct.unpack_from("<I", self.rom, offset)[0] == 0x08000255)
        cases["reset target"] = (reset_literal, struct.pack("<I", 0x08000257))
        for name, (offset, patch_bytes) in cases.items():
            with self.subTest(name=name):
                rom = bytearray(self.rom)
                rom[offset:offset + len(patch_bytes)] = patch_bytes
                with self.assertRaises(ValueError):
                    iwram.derive(bytes(rom), self.entries)
        # Each straight run, and BOOT's paths, are checked instruction by instruction: a branch inside
        # MAIN's run (after its leaf call) or the copier's, a return on the fallthrough of BOOT's bne,
        # and a conditional instruction in the ARM reset code each refuse.
        reset = struct.unpack_from("<I", self.rom, 0xC0)[0]
        self.assertEqual(reset >> 28, 0xE)
        for name, (offset, patch_bytes, pattern) in {
                "a branch in MAIN's run": (0x25A, struct.pack("<H", 0xE000), "does not run straight"),
                "a branch in the copier's run": (0x276A, struct.pack("<H", 0xE000), "does not run straight"),
                "a return on BOOT's fallthrough": (0x271A, struct.pack("<H", 0x4770), "before the copier"),
                "a conditional reset instruction": (0xC0, struct.pack("<I", reset & 0x0FFFFFFF | 0x10000000),
                                                    "reset code does not run straight")}.items():
            with self.subTest(name=name):
                rom = bytearray(self.rom)
                rom[offset:offset + len(patch_bytes)] = patch_bytes
                with self.assertRaisesRegex(ValueError, pattern):
                    iwram.derive(bytes(rom), self.entries)
        with self.assertRaisesRegex(ValueError, "exact indexed CpuSet wrapper"):
            iwram.derive(bytes(self.rom), self.entries[:4])

    def test_no_copy_argument_is_carried_across_a_call(self):
        # The source address held in R4 across the first fill call is not trusted to survive it.
        self.build(owner())
        text = (self.root / "f.s").read_text().replace(
            "copier:\n    push {lr}\n", "copier:\n    push {lr}\n    ldr r4, =img_start\n    bl cpuset\n").replace(
            "    ldr r0, =img_start\n    ldr r1,", "    adds r0, r4, #0\n    ldr r1,")
        (self.root / "f.s").write_text(text)
        self.build_text()
        with self.assertRaisesRegex(ValueError, "not the copier's literal constants"):
            iwram.derive(bytes(self.rom), self.entries)

    def test_the_copy_must_be_a_plain_copy_from_rom_into_iwram(self):
        for options, pattern in ((dict(control="0x01000058"), "not a plain copy"),
                                 (dict(control="0x80000058"), "not a plain copy"),
                                 (dict(destination="0x02005E78"), "ROM source and an IWRAM destination"),
                                 (dict(destination="0x03007FF0"), "ROM source and an IWRAM destination")):
            with self.subTest(options=options):
                self.build(owner(), **options)
                with self.assertRaisesRegex(ValueError, pattern):
                    iwram.derive(bytes(self.rom), self.entries)

    # The rule --------------------------------------------------------------------

    def test_a_call_into_the_image_is_walked_over_its_bytes(self):
        proof = self.walk(owner())
        self.assertEqual(proof.iwram_image_calls, {(self.site(), DESTINATION)})
        length = self.symbols["img_end"] - self.symbols["img_start"]
        self.assertEqual(proof.dependencies[DESTINATION], bytes(self.rom[SOURCE - BASE:SOURCE - BASE + length]))
        line, = iwram.lines(proof)
        self.assertTrue(line.startswith(f"{iwram.FIELD}: `{iwram.POLICY_NAME}` 0x{DESTINATION:08X}-"
                                        f"0x{DESTINATION + length:08X} = ROM 0x{SOURCE:08X} ({length} bytes"), line)
        self.assertIn(f"calls 0x{self.site():08X} -> 0x{DESTINATION:08X}", line)
        self.assertTrue(line.endswith(f"premise: {iwram.PREMISE}"), line)
        self.assertIn(line, proof.loop_replay_lines())
        via, = call_via.lines(proof)
        self.assertIn(f"_call_via_r2 = 0x{DESTINATION + 1:08X} -> 0x{DESTINATION:08X}", via)

    def test_a_literal_target_resolves_the_same_way(self):
        proof = self.walk(owner(load=f"0x{DESTINATION + 1:08X}"))
        self.assertEqual(proof.iwram_image_calls, {(self.site(), DESTINATION)})

    def test_the_fingerprint_binds_the_evidence(self):
        proof = self.walk(owner())
        bound = proof.fingerprint()
        evidence = proof.iwram_image.evidence
        for key, value in (("sha256", "0" * 64), ("words", []), ("source", SOURCE + 2)):
            with self.subTest(key=key), patch.dict(evidence, {key: value}):
                self.assertNotEqual(proof.fingerprint(), bound)
        with patch.object(iwram, "PREMISE", iwram.PREMISE + "."):
            self.assertNotEqual(proof.fingerprint(), bound)
        calls = set(proof.iwram_image_calls)
        proof.iwram_image_calls.clear()
        self.assertIsNone(iwram.fingerprint_payload(proof))
        self.assertEqual(iwram.lines(proof), [])
        proof.iwram_image_calls.update(calls)
        self.assertEqual(proof.fingerprint(), bound)

    def test_the_image_bytes_are_walked_by_the_buffer_rules(self):
        self.refused("outside allocated local words", owner("img_far"))

    def test_the_callee_saved_walk_sees_the_image_bytes(self):
        # R4 holds a frame address across the call: a routine that writes it refuses, one that
        # leaves it alone is admitted.
        self.refused(r"R4|r4|watched", owner("img_r4", held="r4", after="movs r3, #0\nstr r3, [r4]"))
        proof = self.walk(owner("img_quiet", held="r4", after="movs r3, #0\nstr r3, [r4]"))
        self.assertEqual({target for _, target in proof.iwram_image_calls},
                         {DESTINATION + self.symbols["img_quiet"] - SOURCE})

    def with_inner_call(self, entry, fetch=None):
        """The 0x08005B6C -> 0x08005954 shape: the owner keeps its frame in R4 across a call that
        passes no stack address, so only the callee-saved walk follows it; the callee copies R4 into
        R3 and calls an image routine through _call_via_r2 with R2 read from the ROM table."""
        body = ("push {r4, lr}\nsub sp, #8\nmov r4, sp\nbl func_f\nmovs r3, #0\nstr r3, [r4]\n"
                "add sp, #8\npop {r4}\npop {r0}\nbx r0\n.ltorg")
        fetch = fetch or f"ldr r0, =0x{TABLE:08X}\nldr r2, [r0, #{4 * ENTRIES.index(entry)}]"
        inner = (f"push {{lr}}\nadds r3, r4, #0\n{fetch}\n"
                 f"ldr r0, =0x02000000\nmovs r1, #8\nbl 0x{R2:08X}\nmovs r3, #0\npop {{r0}}\nbx r0\n.ltorg")
        text = assembly(body).replace(
            "owner_end:\n", f"owner_end:\n.balign 4\n.global func_f, func_f_end\nfunc_f:\n{inner}\nfunc_f_end:\n", 1)
        (self.root / "f.s").write_text(text)
        self.build_text()
        self.entries.append({"rom": f"0x{self.symbols['func_f']:08X}", "end": f"0x{self.symbols['func_f_end']:08X}",
                             "mode": "thumb"})
        from capstone import Cs, CS_ARCH_ARM, CS_MODE_THUMB
        start, end = self.symbols["func_f"], self.symbols["func_f_end"]
        (site,) = [instruction.address for instruction in Cs(CS_ARCH_ARM, CS_MODE_THUMB).disasm(
            bytes(self.rom[start - BASE:end - BASE]), start) if instruction.op_str == f"#0x{R2:x}"]
        return site

    def test_the_callee_saved_walk_resolves_a_call_into_the_image(self):
        site = self.with_inner_call("img_clear")
        proof = self.prove()
        self.assertEqual(proof.iwram_image_calls, set())            # the buffer walks never met the call
        self.assertEqual(iwram.calls(proof), {(site, DESTINATION)})
        line, = iwram.lines(proof)
        self.assertIn(f"calls 0x{site:08X} -> 0x{DESTINATION:08X}", line)
        self.assertIn(line, proof.loop_replay_lines())
        # It is walked over the image bytes: a routine that writes through R3 or clobbers R4 refuses.
        for entry in ("img_far", "img_r4"):
            with self.subTest(entry=entry):
                self.with_inner_call(entry)
                with self.assertRaises(ValueError):
                    self.prove()
        # An even value or one outside the image is not resolved: the call keeps its refusal.
        for value in (DESTINATION, DESTINATION + 0x1001):
            with self.subTest(value=hex(value)):
                self.with_inner_call("img_clear", fetch=f"ldr r2, =0x{value:08X}")
                with self.assertRaisesRegex(ValueError, "receives an owner stack address in R3"):
                    self.prove()
        # Without the hook the call stays an indirect call that receives an owner stack address.
        self.with_inner_call("img_clear")
        with patch.object(iwram, "watch_target", lambda proof: None), \
                self.assertRaisesRegex(ValueError, "receives an owner stack address in R3"):
            self.prove()

    def test_callee_restores_follows_the_image_only_when_asked_and_then_names_it(self):
        def ask(image, kind=match.BufferCallProof, before=lambda proof: None):
            proof = kind(bytes(self.rom), json.dumps(self.entries).encode())
            before(proof)
            answer = callee_restores.survival(proof, self.symbols["func_f"], image=image)
            self.assertEqual(callee_restores.survival(proof, self.symbols["func_f"], image=image), answer)
            self.assertEqual(proof.iwram_image_calls, set())         # the caller records what it relies on
            return answer

        def refused(answer):
            self.assertEqual((answer.changed, answer.swis, answer.image), (callee_restores.REGISTERS, frozenset(), frozenset()))
            self.assertRegex(answer.reason, "which is not in the ROM")

        for entry, changed in (("img_clear", ()), ("img_quiet", ()), ("img_r4", (4,))):
            with self.subTest(entry=entry):
                site = self.with_inner_call(entry)
                routine = DESTINATION + self.symbols[entry] - SOURCE
                refused(ask(False))
                expected = callee_restores.Survival(frozenset(changed), None, frozenset(), frozenset({(site, routine)}))
                self.assertEqual(ask(True), expected)
                # Neither answer depends on the other having been asked for first.
                asked = lambda image: lambda proof: callee_restores.survival(proof, self.symbols["func_f"], image=image)
                self.assertEqual(ask(True, before=asked(False)), expected)
                refused(ask(False, before=asked(True)))
        # A function that never calls into the image does not name it.
        self.with_inner_call("img_clear", fetch=f"ldr r2, =0x{self.symbols['leaf'] | 1:08X}")
        self.assertEqual(ask(True), callee_restores.Survival(frozenset(), None, frozenset()))
        # Outside the image, and where the proof, the policy or the boot code gives none.
        self.with_inner_call("img_clear", fetch=f"ldr r2, =0x{DESTINATION + 0x1001:08X}")
        refused(ask(True))
        self.with_inner_call("img_clear")
        refused(ask(True, kind=type("Other", (match.BufferCallProof,), {})))
        with patch.object(iwram.POLICY, "enabled", False):
            refused(ask(True))
        self.rom[0] ^= 1
        refused(ask(True))

    def crossed_image_call(self, callee="img_clear"):
        """The call-via target rule's crossing check: the callback's fact in R4 crosses an image call
        the buffer walks do not inspect and is then called with the owner's frame.  The crossed call
        is checked by a callee-saved walk of its own (call_via_target_profile.crossing_premises)."""
        r3 = match.RUNTIME_HELPERS["_call_via_r3"]
        load = f"ldr r0, =0x{TABLE:08X}\nldr r2, [r0, #{4 * ENTRIES.index(callee)}]"
        body = (f"push {{r4, lr}}\nsub sp, #8\nldr r4, =callback + 1\nadds r3, r4, #0\n{load}\n"
                f"ldr r0, =0x02000000\nmovs r1, #8\nbl 0x{R2:08X}\nmov r0, sp\nadds r3, r4, #0\n"
                f"bl 0x{r3:08X}\nadd sp, #8\npop {{r4}}\npop {{r0}}\nbx r0\n.ltorg")
        text = assembly(body).replace("owner_end:\n", "owner_end:\n.balign 4\n.global callback, callback_end\n"
                                      "callback:\nmovs r1, #1\nstrh r1, [r0]\nbx lr\ncallback_end:\n", 1)
        (self.root / "f.s").write_text(text)
        self.build_text()
        self.entries.append({"rom": f"0x{self.symbols['callback']:08X}",
                             "end": f"0x{self.symbols['callback_end']:08X}", "mode": "thumb"})
        return self.site()

    def test_a_crossed_image_call_admitted_unresolved_keeps_its_premise(self):
        # The crossed call passes no watched value, so the crossing check admits it unresolved
        # under its call premise, as before: the image rule only turns a refusal into a walk, so
        # the call is neither walked nor stated as an image call.
        site = self.crossed_image_call()
        proof = self.prove()
        self.assertEqual(iwram.calls(proof), set())
        self.assertIn(self.symbols["callback"], proof.dependencies)
        premised = [line for line in call_via.lines(proof) if line.startswith(call_via.PREMISE_LINE)]
        self.assertTrue([line for line in premised if f"call at 0x{site:08X}" in line], premised)
        # A routine that clobbers the callback register is not walked either: still the premise.
        site = self.crossed_image_call("img_r4")
        proof = self.prove()
        self.assertEqual(iwram.calls(proof), set())

    def test_an_image_call_the_callee_saved_walk_admits_is_not_walked(self):
        # The owner keeps its frame in R4 across func_f, which calls img_r4 (it clobbers R4) through
        # _call_via_r2 with no owner address in R0-R3 or R12.  Unresolved, the walk admits that call
        # under its ABI premise; walking img_r4 would refuse.  The admitted treatment is kept.
        body = ("push {r4, lr}\nsub sp, #8\nmov r4, sp\nbl func_f\nmovs r3, #0\nstr r3, [r4]\n"
                "add sp, #8\npop {r4}\npop {r0}\nbx r0\n.ltorg")
        inner = (f"push {{lr}}\nldr r0, =0x{TABLE:08X}\nldr r2, [r0, #{4 * ENTRIES.index('img_r4')}]\n"
                 f"ldr r0, =0x02000000\nmovs r1, #8\nbl 0x{R2:08X}\nmovs r3, #0\npop {{r0}}\nbx r0\n.ltorg")
        text = assembly(body).replace(
            "owner_end:\n", f"owner_end:\n.balign 4\n.global func_f, func_f_end\nfunc_f:\n{inner}\nfunc_f_end:\n", 1)
        (self.root / "f.s").write_text(text)
        self.build_text()
        self.entries.append({"rom": f"0x{self.symbols['func_f']:08X}", "end": f"0x{self.symbols['func_f_end']:08X}",
                             "mode": "thumb"})
        proof = self.prove()
        self.assertEqual(iwram.calls(proof), set())
        # The same call with the owner's address copied into R3 is refused unresolved, so it is
        # walked, and img_r4's write of R4 refuses.
        (self.root / "f.s").write_text(text.replace("push {lr}\nldr r0, =0x", "push {lr}\nadds r3, r4, #0\nldr r0, =0x", 1))
        self.build_text()
        self.entries.append({"rom": f"0x{self.symbols['func_f']:08X}", "end": f"0x{self.symbols['func_f_end']:08X}",
                             "mode": "thumb"})
        with self.assertRaises(ValueError):
            self.prove()

    def repeated_check(self, inner, callback="bx lr"):
        """The owner keeps its frame in R4 across func_f (`inner`, with the label `first` on its call
        through _call_via_r2), which may call func_cb; returns (that site, img_quiet's address)."""
        body = ("push {r4, lr}\nsub sp, #8\nmov r4, sp\nbl func_f\nmovs r3, #0\nstr r3, [r4]\n"
                "add sp, #8\npop {r4}\npop {r0}\nbx r0\n.ltorg")
        text = assembly(body).replace(".global owner,", ".global img_quiet\n.global owner,", 1).replace(
            "owner_end:\n", "owner_end:\n.balign 4\n.global func_f, func_f_end, func_cb, func_cb_end, first\n"
            f"func_f:\n{inner}\nfunc_f_end:\n.balign 4\nfunc_cb:\n{callback}\nfunc_cb_end:\n", 1)
        (self.root / "f.s").write_text(text)
        self.build_text()
        for name in ("func_f", "func_cb"):
            self.entries.append({"rom": f"0x{self.symbols[name]:08X}", "end": f"0x{self.symbols[name + '_end']:08X}",
                                 "mode": "thumb"})
        return (self.symbols["first"], DESTINATION + self.symbols["img_quiet"] - self.symbols["img_start"])

    def prove_in(self, mode):
        """prove() with the callee-saved check in one image mode only: "premise" (an image call is walked
        only where leaving it unresolved would refuse) or "walk" (every image call walked)."""
        import callee_saved_watch as watch
        def walking(checker, *args, **kwargs):
            checker._image_mode(True)
            try:
                return watch.Checker._call(checker, *args, **kwargs)
            finally:
                checker._image_mode(False)
        with patch.object(watch.Checker, "call", watch.Checker._call if mode == "premise" else walking):
            return self.prove()

    # func_f keeps func_cb's address in its frame word sp+8, gives img_quiet the address of the word
    # below it, then calls the word's value through _call_via_r3 with the owner's address in R0.
    # Left unresolved, the image call may write the object it is given, so the stored callback is
    # forgotten and the second call is refused; walked, img_quiet writes nothing and the second call
    # is func_cb, walked.
    FORGOTTEN_CALLBACK = (f"push {{lr}}\nsub sp, #16\nldr r0, =func_cb + 1\nstr r0, [sp, #8]\nadd r0, sp, #4\n"
                          f"ldr r2, =0x{DESTINATION:08X} + (img_quiet - img_start) + 1\nfirst:\nbl 0x{R2:08X}\n"
                          f"ldr r3, [sp, #8]\nadds r0, r4, #0\nbl 0x{R3:08X}\nadd sp, #16\npop {{r0}}\nbx r0\n.ltorg")

    def test_a_check_the_first_mode_refuses_is_repeated_with_every_image_call_walked(self):
        import callee_saved_watch as watch
        call = self.repeated_check(self.FORGOTTEN_CALLBACK)
        with self.assertRaisesRegex(ValueError, "the call-via thunk branches to the watched R3"):
            self.prove_in("premise")
        proof = self.prove()
        self.assertIn(call, iwram.calls(proof))
        # The repeat starts from the state before the check: the first mode's premise for the image
        # call it left unresolved is not kept.
        self.assertFalse([record for record in watch.checker_for(proof).premises if call[0] in record])

    def test_a_check_both_modes_refuse_keeps_the_first_refusal_and_no_record(self):
        # func_cb publishes the owner's address, so the repeat refuses too: the first mode's refusal
        # stands, and the image call the repeat walked is not recorded.
        self.repeated_check(self.FORGOTTEN_CALLBACK, "ldr r1, =0x02000020\nstr r0, [r1]\nbx lr\n.ltorg")
        with self.assertRaises(ValueError) as first:
            self.prove_in("premise")
        with self.assertRaises(ValueError) as walked:
            self.prove_in("walk")
        self.assertNotEqual(str(walked.exception), str(first.exception))
        proof = match.BufferCallProof(bytes(self.rom), json.dumps(self.entries).encode(), stack_arguments=True,
                                      loop_replay=True, bios_wrappers=True, dead_registers=True, call_via_targets=True)
        body = bytes(self.rom[OWNER - BASE:self.symbols["owner_end"] - BASE])
        with self.assertRaises(ValueError) as caught:
            match.verify_leaf_instructions(body, OWNER, True, buffer_proof=proof, call_resolver=proof.target,
                                           incoming_narrow_reads=True)
        self.assertEqual(str(caught.exception), str(first.exception))
        self.assertEqual(iwram.calls(proof), set())

    def build_functions(self, owner_body, functions):
        """The owner and `functions` ({name: body}, each mapped), with img_quiet's symbol global."""
        labels = [label for name in functions for label in (name, name + "_end")]
        text = assembly(owner_body).replace(".global owner,", ".global img_quiet\n.global owner,", 1)
        text = text.replace("owner_end:\n", ".global " + ", ".join(labels) + "\nowner_end:\n" + "".join(
            f".balign 4\n{name}:\n{body}\n{name}_end:\n" for name, body in functions.items()), 1)
        (self.root / "f.s").write_text(text)
        self.build_text()
        for name in functions:
            self.entries.append({"rom": f"0x{self.symbols[name]:08X}", "end": f"0x{self.symbols[name + '_end']:08X}",
                                 "mode": "thumb"})

    def test_a_check_both_modes_refuse_leaves_no_cached_result(self):
        # rv-137-2's P1.  func_c (inspected: the owner passes it its frame in R1, which it overwrites
        # unread) keeps its own frame in R4 across func_t, whose call through _call_via_r3 (a target
        # loaded from memory) is premised, and publishes the copy of R4 func_t hands back: its check
        # refuses in both modes, and the dead-register fallback admits the call alias-free.  The
        # owner then keeps its frame in R4 across func_t.  That check must compute func_t again and
        # state its premise: the refused check leaves neither the premise nor the cached result.
        import callee_saved_watch as watch
        zero = "movs r0, #0\nmovs r1, #0\nmovs r2, #0\nmovs r3, #0\n"
        func_t = (f"push {{lr}}\nldr r3, =0x02000050\nldr r3, [r3]\nt_call:\nbl 0x{R3:08X}\nadds r0, r4, #0\n"
                  "pop {r1}\nbx r1\n.ltorg")
        func_c = (f"push {{r4, lr}}\nsub sp, #8\nmovs r1, #0\nmov r4, sp\n{zero}bl func_t\nldr r1, =0x02000040\n"
                  "str r0, [r1]\nadd sp, #8\npop {r4}\npop {r0}\nbx r0\n.ltorg")
        owner = (f"push {{r4, lr}}\nsub sp, #8\nmov r1, sp\nmovs r0, #0\nbl func_c\nmov r4, sp\n{zero}bl func_t\n"
                 "movs r0, #0\nmovs r1, #1\nstrh r1, [r4]\nadd sp, #8\npop {r4}\npop {r0}\nbx r0\n.ltorg")
        self.build_functions(owner, {"func_t": func_t + "\n.global t_call", "func_c": func_c})
        proof = self.prove()
        site = self.symbols["t_call"]
        self.assertTrue([record for record in watch.checker_for(proof).premises if site in record],
                        "admitted without the premise func_t's unresolved call needs")

    ZERO = "movs r0, #0\nmovs r1, #0\nmovs r2, #0\nmovs r3, #0\n"
    QUIET = f"0x{DESTINATION:08X} + (img_quiet - img_start) + 1"

    def keeping_frame_across(self, *callees):
        """An owner that keeps its frame in R4 across a call to each of `callees` in turn."""
        return ("push {r4, lr}\nsub sp, #8\nmov r4, sp\n" + "".join(f"{self.ZERO}bl {name}\n" for name in callees) +
                "movs r3, #0\nstr r3, [r4]\nadd sp, #8\npop {r4}\npop {r0}\nbx r0\n.ltorg")

    def test_a_repeated_check_does_not_use_the_first_mode_summaries(self):
        # func_s calls img_quiet through _call_via_r2.  func_a and func_b each save the owner's R4,
        # clear it and call func_s, so func_s is summarised there, not walked.  func_a's check admits
        # in the first mode, whose summary of func_s leaves the image call unresolved under a premise.
        # func_b first makes FORGOTTEN_CALLBACK's two calls, so its check is refused in the first mode
        # and repeated, and the repeat summarises func_s again with img_quiet walked.  Each mode has
        # its own summaries, so a check's records do not depend on which checks ran before it.
        import callee_saved_watch as watch
        func_s = f"push {{lr}}\nldr r2, ={self.QUIET}\ns_call:\nbl 0x{R2:08X}\npop {{r0}}\nbx r0\n.ltorg"
        func_a = "push {r4, lr}\nmovs r4, #0\nmovs r0, #0\nbl func_s\npop {r4}\npop {r0}\nbx r0"
        func_b = ("push {r4, lr}\nsub sp, #16\nldr r0, =func_cb + 1\nstr r0, [sp, #8]\nadd r0, sp, #4\n"
                  f"ldr r2, ={self.QUIET}\nfirst:\nbl 0x{R2:08X}\nldr r3, [sp, #8]\nadds r0, r4, #0\n"
                  f"bl 0x{R3:08X}\nmovs r4, #0\nmovs r0, #0\nbl func_s\nadd sp, #16\npop {{r4}}\npop {{r0}}\n"
                  "bx r0\n.ltorg")
        functions = {"func_s": func_s + "\n.global s_call", "func_a": func_a, "func_b": func_b, "func_cb": "bx lr"}

        def run(*callees):
            """The premises and image calls of func_s's call site, its addresses named (the owner's
            length moves them)."""
            self.build_functions(self.keeping_frame_across(*callees), functions)
            proof = self.prove()
            names = {self.symbols[name]: name for name in ("func_s", "s_call")}
            site = self.symbols["s_call"]
            return ({tuple(names.get(item, item) for item in record)
                     for record in watch.checker_for(proof).premises if site in record},
                    {("s_call", call[1]) for call in iwram.calls(proof) if call[0] == site})

        self.build_functions(self.keeping_frame_across("func_b"), functions)
        with self.assertRaisesRegex(ValueError, "the call-via thunk branches to the watched R3"):
            self.prove_in("premise")
        alone_a, alone_a_calls = run("func_a")
        alone_b, alone_b_calls = run("func_b")
        self.assertTrue(alone_a)
        self.assertEqual(alone_a_calls, set())
        self.assertEqual(alone_b, set())
        self.assertTrue(alone_b_calls)
        self.assertEqual(run("func_a", "func_b"), (alone_a, alone_b_calls))
        self.assertEqual(run("func_b", "func_a"), (alone_a, alone_b_calls))

    def test_a_repeated_check_has_the_probe_budget_of_a_fresh_check(self):
        # func_r saves the owner's R4, clears it and calls func_rec, which recurses on a value read
        # from memory: summarised, it is checked; walked instead, it nests too deeply.  func_r then
        # reloads R4 and makes FORGOTTEN_CALLBACK's two calls, so its check is refused in the first
        # mode and repeated.  The refused attempt's probe work is rolled back with it: under a budget
        # of exactly what the check needs in the repeat's mode alone, the repeat still summarises
        # func_rec.  One step less, and it cannot.
        import callee_saved_watch as watch
        func_rec = "push {lr}\ncmp r0, #0\nbeq 1f\nsubs r0, #1\nbl func_rec\n1:\npop {r1}\nbx r1"
        func_r = ("push {r4, lr}\nsub sp, #16\nldr r1, =0x02000060\nldr r0, [r1]\nmovs r4, #0\nbl func_rec\n"
                  "ldr r4, [sp, #16]\nldr r0, =func_cb + 1\nstr r0, [sp, #8]\nadd r0, sp, #4\n"
                  f"ldr r2, ={self.QUIET}\nfirst:\nbl 0x{R2:08X}\nldr r3, [sp, #8]\nadds r0, r4, #0\n"
                  f"bl 0x{R3:08X}\nadd sp, #16\npop {{r4}}\npop {{r0}}\nbx r0\n.ltorg")
        self.build_functions(self.keeping_frame_across("func_r"),
                             {"func_rec": func_rec, "func_r": func_r, "func_cb": "bx lr"})
        with self.assertRaisesRegex(ValueError, "the call-via thunk branches to the watched R3"):
            self.prove_in("premise")
        work = watch.checker_for(self.prove_in("walk")).probe_work
        self.assertGreater(work, 0)
        with patch.object(watch, "PROBE_BUDGET", work):
            self.assertIn(self.symbols["first"], {call[0] for call in iwram.calls(self.prove())})
        with patch.object(watch, "PROBE_BUDGET", work - 1):
            with self.assertRaises(ValueError):
                self.prove()

    @contextlib.contextmanager
    def counted(self):
        """Count, while the block runs, the callee-saved checker's repeats (each entry into the mode that walks
        every image call), its walks (``run``, any mode), its walks per mode, and its summary probes per probed
        callee (``run`` in PROBE mode: one per round of a summary's fixpoint)."""
        import callee_saved_watch as watch
        counts = {"repeats": 0, "runs": 0, "modes": collections.Counter(), "probes": collections.Counter()}
        image_mode, run = watch.Checker._image_mode, watch.Checker.run

        def entering(checker, walk):
            if walk and not checker.walk_images:
                counts["repeats"] += 1
            return image_mode(checker, walk)

        def running(checker, root, start, mode, *args, **kwargs):
            counts["runs"] += 1
            counts["modes"][mode] += 1
            if mode == watch.PROBE:
                counts["probes"][root] += 1
            return run(checker, root, start, mode, *args, **kwargs)

        with patch.object(watch.Checker, "_image_mode", entering), patch.object(watch.Checker, "run", running):
            yield counts

    def test_a_rolled_back_check_restores_the_other_modes_results(self):
        # dead_register rolls the checker back to a snapshot it took in the first mode, across checks that may
        # have been repeated in the mode that walks every image call.  That mode's summaries rest on the image
        # calls it resolved, which the rollback drops from the proof: they go too.  Here func_a (which saves
        # and clears R4 and calls func_s, img_quiet through _call_via_r2) is checked in that mode after the
        # snapshot; after the rollback the same check summarises func_s again and resolves its image call
        # again.
        import callee_saved_watch as watch
        func_s = f"push {{lr}}\nldr r2, ={self.QUIET}\ns_call:\nbl 0x{R2:08X}\npop {{r0}}\nbx r0\n.ltorg\n.global s_call"
        func_a = "push {r4, lr}\nmovs r4, #0\nmovs r0, #0\nbl func_s\npop {r4}\npop {r0}\nbx r0"
        self.build_functions(self.keeping_frame_across("func_a"), {"func_s": func_s, "func_a": func_a})
        proof = self.prove()
        checker = watch.checker_for(proof)

        def walked_check():
            checker._image_mode(True)
            try:
                watch.Checker._call(checker, self.symbols["func_a"], frozenset({4}))
            finally:
                checker._image_mode(False)

        saved = checker._snapshot()
        walked_check()
        self.assertIn(self.symbols["s_call"], {call[0] for call in iwram.calls(proof)})
        checker._rollback(saved)
        self.assertNotIn(self.symbols["s_call"], {call[0] for call in iwram.calls(proof)})
        with self.counted() as counts:
            walked_check()
        self.assertEqual(counts["probes"][self.symbols["func_s"]], 1)
        self.assertIn(self.symbols["s_call"], {call[0] for call in iwram.calls(proof)})

    def test_a_rollback_keeps_the_other_modes_results_from_before_its_snapshot(self):
        # func_a's check (func_s: img_quiet through _call_via_r2) is made in the mode that walks every image
        # call before the snapshot, func_b's (func_t: the same) after it.  The rollback returns that mode's
        # caches to the snapshot: func_a's result stays, and its check walks nothing; func_b's goes, and its
        # check summarises func_t and resolves its image call again, after each rollback to the snapshot.
        import callee_saved_watch as watch

        def calling(name, label):
            return (f"push {{lr}}\nldr r2, ={self.QUIET}\n{label}:\nbl 0x{R2:08X}\npop {{r0}}\nbx r0\n.ltorg\n"
                    f".global {label}")
        def holding(callee):
            return f"push {{r4, lr}}\nmovs r4, #0\nmovs r0, #0\nbl {callee}\npop {{r4}}\npop {{r0}}\nbx r0"
        self.build_functions(self.keeping_frame_across("func_a"),
                             {"func_s": calling("func_s", "s_call"), "func_a": holding("func_s"),
                              "func_t": calling("func_t", "t_call"), "func_b": holding("func_t")})
        proof = self.prove()
        checker = watch.checker_for(proof)

        def walked_check(name):
            checker._image_mode(True)
            try:
                watch.Checker._call(checker, self.symbols[name], frozenset({4}))
            finally:
                checker._image_mode(False)

        def resolved():
            return {call[0] for call in iwram.calls(proof)}

        walked_check("func_a")
        saved = checker._snapshot()
        walked_check("func_b")
        self.assertIn(self.symbols["t_call"], resolved())
        checker._rollback(saved)
        self.assertNotIn(self.symbols["t_call"], resolved())
        self.assertIn(self.symbols["s_call"], resolved())
        with self.counted() as counts:
            walked_check("func_a")
        self.assertEqual(counts["runs"], 0)
        with self.counted() as counts:
            walked_check("func_b")
        self.assertEqual(counts["probes"][self.symbols["func_t"]], 1)
        self.assertIn(self.symbols["t_call"], resolved())
        # The snapshot is unchanged by what followed it: a second rollback to it drops func_b's result again.
        checker._rollback(saved)
        self.assertNotIn(self.symbols["t_call"], resolved())
        with self.counted() as counts:
            walked_check("func_b")
        self.assertEqual(counts["probes"][self.symbols["func_t"]], 1)

    def test_a_rollback_drops_a_continuation_the_other_mode_proved(self):
        # func_k hands back the watched R4 in R0, so a check of the call to it at k_call in func_h goes on to
        # prove func_h's code after the call (a continuation): func_h passes that R0 to img_quiet through
        # _call_via_r2 at tail_call, which the mode that walks every image call walks.  A check of func_k alone
        # is made in that mode before the snapshot (so the snapshot holds that mode's caches), the check of the
        # call after it; after the rollback the continuation is walked again and resolves its image call again:
        # a continuation the rollback left in that mode's cache would skip both.
        import callee_saved_watch as watch
        func_k = "adds r0, r4, #0\nbx lr"
        func_h = (f"push {{r4, lr}}\nmovs r4, #0\nk_call:\nbl func_k\nldr r2, ={self.QUIET}\ntail_call:\n"
                  f"bl 0x{R2:08X}\npop {{r4}}\npop {{r0}}\nbx r0\n.ltorg\n.global k_call\n.global tail_call")
        self.build_functions(self.keeping_frame_across("func_h"), {"func_k": func_k, "func_h": func_h})
        proof = self.prove()
        checker = watch.checker_for(proof)

        def walked_check(**call):
            checker._image_mode(True)
            try:
                return watch.Checker._call(checker, self.symbols["func_k"], frozenset({4}), **call)
            finally:
                checker._image_mode(False)
        at_k_call = dict(caller=self.symbols["func_h"], site=self.symbols["k_call"])

        def resolved():
            return {call[0] for call in iwram.calls(proof)}

        self.assertEqual(walked_check(), {0: 4})
        self.assertNotIn(self.symbols["tail_call"], resolved())
        self.assertIsNotNone(checker._other_caches)              # the snapshot below holds that mode's caches
        saved = checker._snapshot()
        with self.counted() as first:
            self.assertEqual(walked_check(**at_k_call), {0: 4})
        self.assertEqual(first["modes"][watch.CONT], 1)
        self.assertIn(self.symbols["tail_call"], resolved())
        checker._rollback(saved)
        self.assertNotIn(self.symbols["tail_call"], resolved())
        with self.counted() as again:
            self.assertEqual(walked_check(**at_k_call), {0: 4})
        self.assertEqual(again["modes"][watch.CONT], 1)
        self.assertIn(self.symbols["tail_call"], resolved())

    def test_a_replaced_inspection_leaves_no_result_of_the_other_mode_behind(self):
        # func_b is FORGOTTEN_CALLBACK: a check of it with R4 watched is refused in the first mode and admitted
        # repeated with img_quiet walked.  The owner first hands its frame to func_e, which writes it (the
        # proof's evidence of a buffer call).  func_c (inspected: the owner passes it its frame in R1, which
        # it overwrites unread) keeps its own frame in R4 across func_b, so its inspection makes that check
        # and resolves the image call; the dead-register fallback then replaces the inspection and rolls the
        # checker back, dropping the image call from the proof.  The owner then keeps its frame in R4 across
        # func_b, the same check.  Its repeat must walk img_quiet again and state the image call: a result the
        # rolled-back inspection left in the other mode's cache would admit it without either.
        func_b = self.FORGOTTEN_CALLBACK.replace("first:\n", "first:\n.global first\n", 1)
        func_c = (f"push {{r4, lr}}\nsub sp, #8\nmovs r1, #0\nmov r4, sp\n{self.ZERO}bl func_b\nadd sp, #8\n"
                  "pop {r4}\npop {r0}\nbx r0")

        def run(with_c):
            calls = "mov r0, sp\nbl func_e\n" + ("mov r1, sp\nmovs r0, #0\nbl func_c\n" if with_c else "")
            owner = (f"push {{r4, lr}}\nsub sp, #8\n{calls}mov r4, sp\n{self.ZERO}bl func_b\nmovs r0, #0\n"
                     "movs r1, #1\nstrh r1, [r4]\nadd sp, #8\npop {r4}\npop {r0}\nbx r0\n.ltorg")
            self.build_functions(owner, {"func_b": func_b, "func_c": func_c, "func_cb": "bx lr",
                                         "func_e": "movs r1, #0\nstr r1, [r0]\nbx lr"})
            with self.counted() as counts:
                proof = self.prove()
            return {call[0] for call in iwram.calls(proof)}, counts

        alone, _ = run(False)
        self.assertIn(self.symbols["first"], alone)
        after, counts = run(True)
        self.assertEqual(counts["repeats"], 2)
        self.assertIn(self.symbols["first"], after)

    def test_a_check_the_first_mode_admits_is_not_repeated(self):
        # The 0x08019A8C shape: func_f overwrites the low half of a frame word holding a frame address,
        # gives img_quiet that word's address and stores the word's low half to memory.  Left
        # unresolved under its premise the check admits; walking img_quiet would refuse (the word is
        # of unknown provenance).  The first mode's admission is kept and nothing is walked.
        inner = ("push {lr}\nsub sp, #16\nmov r0, sp\nstr r0, [sp, #8]\nadd r1, sp, #8\nmovs r2, #5\n"
                 f"strh r2, [r1]\nadds r0, r1, #0\nldr r2, =0x{DESTINATION:08X} + (img_quiet - img_start) + 1\n"
                 f"first:\nbl 0x{R2:08X}\nldr r0, [sp, #8]\nbl func_cb\nadd sp, #16\npop {{r0}}\nbx r0\n.ltorg")
        self.repeated_check(inner, "ldr r2, =0x02000030\nstrh r0, [r2]\nbx lr\n.ltorg")
        with self.assertRaisesRegex(ValueError, "of unknown provenance"):
            self.prove_in("walk")
        self.assertEqual(iwram.calls(self.prove()), set())

    def test_an_image_call_refused_through_a_frame_word_is_walked_with_its_flags(self):
        # func_f saves the owner's address held in R4 to its own frame, makes the flags depend on it
        # (adds r1, r4, #0) and clears R1 and R4 without touching them (mov from r8), then calls img_flag with that
        # frame word's address in R0: refused unresolved ("the address of a frame word that may hold an
        # owner stack address"), so it is resolved into the image.  No register holds the owner's
        # address, only the flags depend on it, and img_flag branches on them first: it is walked, as a
        # ROM callee would be, and the branch refuses; its summary would not see the flags.
        image = IMAGE.replace("img_quiet:\n", "img_flag:\n    beq 1f\n    movs r0, #0\n1:  bx lr\nimg_quiet:\n")
        body = ("push {r4, lr}\nsub sp, #8\nmov r4, sp\nbl func_f\nmovs r3, #0\nstr r3, [r4]\n"
                "add sp, #8\npop {r4}\npop {r0}\nbx r0\n.ltorg")
        target = f"0x{DESTINATION:08X} + (img_flag - img_start) + 1"
        inner = (f"push {{r4, lr}}\nldr r2, ={target}\nadds r1, r4, #0\nmov r1, r8\nmov r4, r8\nmov r0, sp\nbl 0x{R2:08X}\n"
                 "pop {r4}\npop {r0}\nbx r0\n.ltorg")
        with patch(f"{__name__}.IMAGE", image):
            text = assembly(body)
        text = text.replace("owner_end:\n", f"owner_end:\n.balign 4\n.global func_f, func_f_end\nfunc_f:\n{inner}\n"
                            "func_f_end:\n", 1)
        (self.root / "f.s").write_text(text)
        self.build_text()
        self.entries.append({"rom": f"0x{self.symbols['func_f']:08X}", "end": f"0x{self.symbols['func_f_end']:08X}",
                             "mode": "thumb"})
        with self.assertRaisesRegex(ValueError, "a conditional branch at 0x[0-9A-F]{8} tests flags set from a "
                                                "watched callee-saved register's value"):
            self.prove()

    def test_a_crossing_continuation_walks_an_image_call(self):
        # The real path (0x08005954): the callback's fact in R4 crosses a call whose callee hands back a
        # copy of R4 in R3, so the crossing check's own callee-saved walk continues in the caller and
        # meets an image call with R3 holding that copy.  With the image that call is walked; without
        # it the copy reaches an unresolved indirect call and the crossing refuses.
        body = (f"push {{r4, lr}}\nldr r4, =callback + 1\ncrossed:\nbl func_cp\nldr r0, =0x{TABLE:08X}\n"
                f"ldr r2, [r0]\nldr r0, =0x02000000\nmovs r1, #8\nbl 0x{R2:08X}\nmovs r3, #0\npop {{r4, pc}}\n.ltorg")
        text = assembly(body).replace("owner_end:\n", "owner_end:\n.balign 4\n.global callback, func_cp, func_cp_end, crossed\n"
                                      "callback:\nbx lr\nfunc_cp:\nadds r3, r4, #0\nbx lr\nfunc_cp_end:\n", 1)
        (self.root / "f.s").write_text(text)
        self.build_text()
        self.entries.append({"rom": f"0x{self.symbols['func_cp']:08X}", "end": f"0x{self.symbols['func_cp_end']:08X}",
                             "mode": "thumb"})
        rom, mapping = bytes(self.rom), json.dumps(self.entries).encode()
        crossed, image_site = self.symbols["crossed"], self.site()

        def crossing():
            proof = match.BufferCallProof(rom, mapping, stack_arguments=True, call_via_targets=True)
            records = call_via.crossing_premises(proof, call_via.function_of(proof, crossed), crossed,
                                                 self.symbols["func_cp"], 4)
            return proof, records
        proof, records = crossing()
        self.assertEqual(proof.iwram_image_watch_calls, {(image_site, DESTINATION)})
        self.assertFalse([record for record in records if record[0] == "call" and record[2] == image_site], records)
        with patch.object(iwram, "watch_target", lambda proof: None), \
                self.assertRaisesRegex(ValueError, f"indirect call at 0x{image_site:08X} receives an owner stack "
                                                   "address in R3"):
            crossing()

    def test_a_crossing_continuation_does_not_walk_a_stale_frame_word_target(self):
        # rv-137 CX1, a composition regression: the image walk in a crossing check's continuation needs
        # the callee-saved watch's forgetting of frame words an escaped address may write (kit main's
        # #578/#580) underneath.  The owner hands &frame[4] to a global before the crossed call, so the
        # continuation cannot see that escape.  After the crossed call it stores img_quiet's address to
        # frame[4] and calls img_w (walked over the image), which rewrites frame[4] through the global
        # with img_setfar (which clobbers R4).  The next call takes its destination from frame[4].
        # Sound: that destination is unknown (refused or stated), never img_quiet walked as the callee.
        code = ("img_setfar:\n    ldr r4, w_far\n    bx lr\nimg_w:\n    ldr r1, w_global\n    ldr r1, [r1]\n"
                "    ldr r0, w_setfar\n    str r0, [r1]\n    bx lr\n")
        data = (f"w_far:\n    .word 0x{DESTINATION:08X} + (img_far - img_start) + 1\nw_global:\n    .word 0x02000010\n"
                f"w_setfar:\n    .word 0x{DESTINATION:08X} + (img_setfar - img_start) + 1\n")
        image = IMAGE.replace("img_quiet:\n", code + "img_quiet:\n").replace(
            "    .balign 4\nimg_end:", "    .balign 4\n" + data + "img_end:")
        quiet = f"0x{DESTINATION:08X} + (img_quiet - img_start) + 1"
        written = f"0x{DESTINATION:08X} + (img_w - img_start) + 1"
        body = (f"push {{r4, lr}}\nsub sp, #8\nadd r0, sp, #4\nldr r1, =0x02000010\nstr r0, [r1]\n"
                f"ldr r4, =callback + 1\ncrossed:\nbl func_cp\nldr r0, ={quiet}\nstr r0, [sp, #4]\n"
                f"ldr r2, ={written}\nmovs r0, #0\nbl 0x{R2:08X}\nldr r2, [sp, #4]\nsite2:\nbl 0x{R2:08X}\n"
                f"movs r3, #0\nadd sp, #8\npop {{r4, pc}}\n.ltorg")
        with patch(f"{__name__}.IMAGE", image):
            text = assembly(body)
        text = text.replace(".global owner,", ".global img_quiet\n.global owner,", 1).replace(
            "owner_end:\n", "owner_end:\n.balign 4\n.global callback, func_cp, func_cp_end, crossed, site2\n"
            "callback:\nbx lr\nfunc_cp:\nadds r3, r4, #0\nbx lr\nfunc_cp_end:\n", 1)
        (self.root / "f.s").write_text(text)
        self.build_text()
        self.entries.append({"rom": f"0x{self.symbols['func_cp']:08X}", "end": f"0x{self.symbols['func_cp_end']:08X}",
                             "mode": "thumb"})
        proof = match.BufferCallProof(bytes(self.rom), json.dumps(self.entries).encode(), stack_arguments=True,
                                      call_via_targets=True)
        crossed, site2 = self.symbols["crossed"], self.symbols["site2"]
        stale = (site2, DESTINATION + self.symbols["img_quiet"] - self.symbols["img_start"])
        try:
            call_via.crossing_premises(proof, call_via.function_of(proof, crossed), crossed, self.symbols["func_cp"], 4)
        except ValueError as error:
            self.assertIn(f"indirect call at 0x{site2:08X}", str(error))
        self.assertNotIn(stale, proof.iwram_image_watch_calls,
                         "the continuation walked a stale frame-word destination as the image routine")

    def test_a_release_by_an_image_routine_marks_its_caller(self):
        # A routine of the image that returns its own frame in R2 (released_scratch_profile): the
        # marker is keyed by the routine the call resolved to.
        image = IMAGE.replace("img_quiet:\n", REL + "img_quiet:\n")
        load = f"0x{DESTINATION:08X} + (img_rel - img_start) + 1"
        with patch(f"{__name__}.IMAGE", image):
            self.refused("released callee frame address in r2 is read",
                         owner(load=load, after="adds r0, r2, #0\nmovs r3, #0\nstr r3, [sp]"))
            proof = self.walk(owner(load=load, after="movs r2, #0\nmovs r3, #0\nstr r3, [sp]"))
        self.assertEqual({row[2] for row in proof.released_scratch}, {2})

    # An image routine reached by a call the walk does not resolve (rv-137 E7, E8, E10, E11) -------

    def released_case(self, site_a, *, after_a="", extra=(), named="img_rel"):
        """Build released_shape as the owner (the functions in `extra` and func_E at 0x08030000) and
        prove it.  Site B calls img_rel; REL and MIRROR in site A, in `extra` and in rel_word are the
        canonical address of the routine `named` and an IWRAM mirror of it."""
        rel = f"0x{DESTINATION:08X} + (img_rel - img_start) + 1"
        target = f"0x{DESTINATION:08X} + ({named} - img_start) + 1"
        mirror = f"0x{DESTINATION + 0x8000:08X} + ({named} - img_start) + 1"
        functions = dict(func_E=E_BODY, **dict(extra))
        insertion = ".global " + ", ".join(f"{name}, {name}_end" for name in functions) + "\n" + "".join(
            f".org 0x{0x30000 + 0x100 * index:x}\n{name}:\n{body}\n.ltorg\n{name}_end:\n"
            for index, (name, body) in enumerate(functions.items()))
        with patch(f"{__name__}.IMAGE", IMAGE.replace("img_quiet:\n", REL + "img_quiet:\n")):
            text = assembly(released_shape(site_a, after_a, rel, word="REL"))
        text = text.replace(".org 0x14186C", insertion + ".org 0x14186C").replace("REL", target)
        text = text.replace("MIRROR", mirror).replace(".global owner,", ".global img_rel\n.global owner,", 1)
        (self.root / "f.s").write_text(text)
        self.build_text()
        for name in functions:
            self.entries.append({"rom": f"0x{self.symbols[name]:08X}", "end": f"0x{self.symbols[name + '_end']:08X}",
                                 "mode": "thumb"})
        return self.prove()

    def released_refused(self, site_a, **options):
        """The owner root's walk notes site A's call under img_rel's canonical address, so the release
        site B's walk records refuses (rule 6) and names that address.  The control: with site A
        naming img_quiet, which releases nothing, the same walk is admitted and img_rel's release
        recorded."""
        with self.assertRaises(ValueError) as caught:
            self.released_case(site_a, **options)
        address = DESTINATION + self.symbols["img_rel"] - self.symbols["img_start"]
        self.assertIn(f"released callee frame address in r2: an earlier call to 0x{address:08X} took no marker",
                      str(caught.exception))
        proof = self.released_case(site_a, named="img_quiet", **options)
        self.assertEqual({(row[0], row[2]) for row in proof.released_scratch}, {(address, 2)})
        return proof

    def test_an_unresolved_call_naming_an_image_routine_is_keyed_by_it(self):
        # E7: site A calls img_rel by its literal with nothing passed, so T2 does not resolve it.
        self.released_refused(f"ldr r3, =REL\nbl 0x{R3:08X}")

    def test_an_iwram_mirror_names_the_same_routine(self):
        # E8: 0x03000000-0x03007FFF repeats every 0x8000; DESTINATION + 0x8000 runs the same bytes.
        self.released_refused(f"ldr r3, =MIRROR\nbl 0x{R3:08X}")

    def test_an_unresolved_image_call_in_a_walked_callee_is_keyed_by_it(self):
        # E10: func_C is walked (it gets the owner's frame) but clears R0, so its call of img_rel is not
        # resolved; func_C returns with img_rel's released R2.
        func_c = f"push {{lr}}\nmovs r1, #1\nstrh r1, [r0]\nmovs r0, #0\nldr r3, =REL\nbl 0x{R3:08X}\npop {{r0}}\nbx r0"
        self.released_refused("mov r0, sp\nbl func_C", extra=dict(func_C=func_c))

    def test_a_rom_word_naming_an_image_routine_keys_the_call(self):
        # E11: site A's target is read from an aligned ROM word holding img_rel's address.
        self.released_refused(f"ldr r0, =rel_word\nldr r3, [r0]\nbl 0x{R3:08X}")

    def test_a_call_through_an_iwram_mirror_is_walked_as_the_routine(self):
        # A mirror (every 0x8000 up to 0x03FFFFFF) is folded to the canonical address everywhere the
        # rule keys or tests one: the call is resolved, recorded and walked as that routine.
        for mirror in (DESTINATION + 0x8000, DESTINATION | 0x00FF8000):
            with self.subTest(mirror=hex(mirror)):
                proof = self.walk(owner(load=f"0x{mirror + 1:08X}"))
                self.assertEqual(proof.iwram_image_calls, {(self.site(), DESTINATION)})
                self.assertEqual(iwram.name(proof, mirror + 1), DESTINATION)
                self.assertTrue(proof.iwram_image.contains(mirror))
                self.assertEqual(proof.target(mirror)["rom"], f"0x{DESTINATION:08X}")
                # The literal word is listed with the ROM words whose values lie inside the image.
                self.assertIn(mirror + 1, [value for _, value in proof.iwram_image.evidence["words"]])
                # The mirror of a routine that writes past the owner's local is walked over its bytes.
                self.refused("", owner(load=f"0x{mirror:08X} + (img_far - img_start) + 1"))
        for value in (DESTINATION + 0x8000, 0x02005E79, 0x04005E79):
            with self.subTest(value=hex(value)):
                self.build(owner(load=f"0x{value:08X}"))
                with self.assertRaises(ValueError):
                    self.prove()

    def test_values_outside_the_image_or_even_keep_the_refusal(self):
        for value in (DESTINATION, DESTINATION - 1, DESTINATION + 0x1001, 0x03007001):
            with self.subTest(value=hex(value)):
                self.build(owner(load=f"0x{value:08X}"))
                with self.assertRaises(ValueError):
                    self.prove()

    def test_an_unproved_boot_copy_keeps_the_refusal(self):
        self.build(owner())
        self.rom[0:4] = struct.pack("<I", 0xEA00002F)
        with self.assertRaises(ValueError):
            self.prove()

    def test_only_the_two_default_buffer_proofs_take_the_resolver(self):
        self.build(owner())

        class Other(match.BufferCallProof):
            pass
        rom, mapping = bytes(self.rom), json.dumps(self.entries).encode()
        self.assertEqual(Other(rom, mapping, stack_arguments=True).call_via_resolvers, ())
        self.assertEqual(match.FunctionBufferCallProof(rom, mapping, stack_arguments=True).call_via_resolvers,
                         (iwram.resolver,))
        self.assertIsNone(iwram.resolver(Other(rom, mapping, stack_arguments=True), OWNER, 2, DESTINATION + 1))

    def test_the_policy_switch_restores_the_refusal(self):
        self.build(owner())
        with patch.object(iwram.POLICY, "enabled", False), self.assertRaises(ValueError):
            self.prove()

    def test_an_image_address_is_a_target_only_once_resolved(self):
        self.build(owner())
        rom, mapping = bytes(self.rom), json.dumps(self.entries).encode()
        proof = match.BufferCallProof(rom, mapping, stack_arguments=True)
        with self.assertRaisesRegex(ValueError, "not unique aligned Thumb ROM code"):
            proof.target(DESTINATION)
        self.assertEqual(iwram.resolver(proof, OWNER, 2, DESTINATION + 1), DESTINATION)
        self.assertEqual(proof.target(DESTINATION)["end"], f"0x{proof.iwram_image.end:08X}")
        with self.assertRaisesRegex(ValueError, "not unique aligned Thumb ROM code"):
            proof.target(DESTINATION + 2)

    def test_an_aborted_pass_leaves_no_call(self):
        self.build(owner())
        rom, mapping = bytes(self.rom), json.dumps(self.entries).encode()
        proof = match.BufferCallProof(rom, mapping, stack_arguments=True)
        saved = proof._snapshot_ledgers()
        iwram.resolver(proof, OWNER, 2, DESTINATION + 1)
        proof._restore_ledgers(saved)
        self.assertEqual(proof.iwram_image_calls, set())


BUFFER_ONLY = """typedef unsigned short u16;
extern void func_08000400(u16 value, u16 *out);
u16 func_08000200(u16 value)
{
    u16 buffer[4];

    func_08000400(value, buffer);
    return buffer[0] + buffer[3];
}
"""
# The callee keeps the owner's buffer in R3 across a call of the image's clear through _call_via_r2,
# with R2 read from the ROM table: the 0x08005954 shape, reached from natural C.
IMAGE_CALLER = (f"push {{lr}}\nadds r3, r1, #0\nldr r0, =0x{TABLE:08X}\nldr r2, [r0]\nldr r0, =0x02000000\n"
                f"movs r1, #8\nbl 0x{R2:08X}\nmovs r3, #0\npop {{r0}}\nbx r0\n.align 2\n.ltorg")

try:
    from test_data_buffer_calls import A, build as data_buffer_tree, run as run_match, tools_present
    from test_call_via_targets import index_thunks
    import match_evidence
except ImportError:            # pragma: no cover - the sibling fixtures are part of the suite
    tools_present = lambda: False


def image_tree(directory, callees, *, image_text=None, labels=()):
    """A natural-C tree (test_data_buffer_calls.build: BUFFER_ONLY's owner at A, `callees` from
    0x08000400) with the fixture's boot path, copier, image source (`image_text`, default IMAGE) and
    ROM table laid in, and the image fixture's symbols (`labels` made global first)."""
    image = IwramImageTests("test_the_boot_copy_is_derived_from_the_rom")
    image.root = directory / "image"
    image.root.mkdir(parents=True)
    with patch(f"{__name__}.IMAGE", IMAGE if image_text is None else image_text):
        text = assembly("bx lr")
    (image.root / "f.s").write_text(text.replace(".global owner,", "".join(f".global {label}\n" for label in labels) +
                                                 ".global owner,", 1))
    image.build_text()
    root = index_thunks(data_buffer_tree(directory / "tree", BUFFER_ONLY, callees, large=True))
    rom = bytearray((root / "baserom.bin").read_bytes())
    entries = json.loads((root / "config/functions.json").read_text())
    owner_end = max(int(entry["end"], 16) for entry in entries if int(entry["rom"], 16) == A)
    # The boot path, the copier and the image source, and the ROM table, from the fixture.
    for low, high in ((0, A - BASE), (owner_end - BASE, 0x400), (0x2700, SOURCE - BASE + 0x200),
                      (TABLE - BASE, TABLE - BASE + 0x10)):
        rom[low:high] = image.rom[low:high]
    (root / "baserom.bin").write_bytes(bytes(rom))
    entries += [{"rom": f"0x{image.symbols['leaf']:08X}", "end": f"0x{image.symbols['leaf'] + 4:08X}",
                 "mode": "thumb"},
                {"rom": f"0x{image.symbols['boot']:08X}", "end": "0x08002768", "mode": "thumb"},
                {"rom": "0x08002768", "end": "0x080027B0", "mode": "thumb"}]
    (root / "config/functions.json").write_text(json.dumps(entries))
    (root / "symbols/functions.txt").write_text("".join(
        f"{int(e['rom'], 16):08X} {int(e['end'], 16):08X} {int(e['end'], 16) - int(e['rom'], 16)} 0 return\n"
        for e in entries))
    assert iwram.derive(bytes(rom), entries) is not None
    return root, image.symbols


def scratch_directory(prefix):
    scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
    scratch.mkdir(parents=True, exist_ok=True)
    return tempfile.TemporaryDirectory(prefix=prefix, dir=scratch)


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class SubprocessTests(unittest.TestCase):
    def test_the_rule_applies_at_issuance_and_in_replay(self):
        # match.py as a subprocess issues the report as __main__ and the replay rebuilds the proof:
        # the report states the image and replays, and fails to replay without that line.
        with scratch_directory("iwram_image_sub_") as directory:
            root, _ = image_tree(Path(directory), [("func_08000400", IMAGE_CALLER)])
            code, output, text = run_match(root)
            self.assertEqual(code, 0, output[-2000:])
            lines = [line for line in text.splitlines() if line.startswith(iwram.FIELD + ":")]
            self.assertEqual(len(lines), 1, text)
            self.assertIn(f"-> 0x{DESTINATION:08X}", lines[0])
            with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
                self.assertTrue(match_evidence.report_matches(text, root, A))
                edited = "".join(line + "\n" for line in text.splitlines() if not line.startswith(iwram.FIELD))
                self.assertFalse(match_evidence.report_matches(edited, root, A))


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class RepeatedCheckSubprocessTests(unittest.TestCase):
    def test_a_repeated_check_at_issuance_and_in_replay(self):
        # BUFFER_ONLY's natural-C owner passes its buffer to func_08000400, which keeps it in R4 (and in
        # no argument register) across its call of func_08000500 (FORGOTTEN_CALLBACK, func_cb at
        # 0x08000600).  The callee-saved check of that call refuses in its first mode and admits
        # repeated with every image call walked.
        # match.py, issuing as __main__, states the walked image call; the report replays, and does not
        # replay with the first mode alone.
        import callee_saved_watch as watch
        with scratch_directory("iwram_image_repeat_") as directory:
            probe = IwramImageTests("test_the_boot_copy_is_derived_from_the_rom")
            probe.root = Path(directory) / "probe"
            probe.root.mkdir()
            (probe.root / "f.s").write_text(
                assembly("bx lr").replace(".global owner,", ".global img_quiet\n.global owner,", 1))
            probe.build_text()
            quiet = DESTINATION + probe.symbols["img_quiet"] - probe.symbols["img_start"]
            inner = IwramImageTests.FORGOTTEN_CALLBACK.replace("func_cb + 1", "0x08000601").replace(
                f"0x{DESTINATION:08X} + (img_quiet - img_start) + 1", f"0x{quiet + 1:08X}").replace("first:\n", "")
            holder = ("push {r4, lr}\nadds r4, r1, #0\nmovs r1, #0\nbl 0x08000500\nmovs r0, #1\nstrh r0, [r4]\n"
                      "pop {r4}\npop {r0}\nbx r0")
            root, symbols = image_tree(Path(directory) / "tree", [("func_08000400", holder), ("func_08000500", inner),
                                                                   ("func_08000600", "bx lr")], labels=("img_quiet",))
            self.assertEqual(DESTINATION + symbols["img_quiet"] - symbols["img_start"], quiet)
            code, output, text = run_match(root)
            self.assertEqual(code, 0, output[-2000:])
            lines = [line for line in text.splitlines() if line.startswith(iwram.FIELD + ":")]
            self.assertEqual(len(lines), 1, text)
            self.assertIn(f"-> 0x{quiet:08X}", lines[0])
            with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
                self.assertTrue(match_evidence.report_matches(text, root, A))
                with patch.object(watch.Checker, "call", watch.Checker._call):
                    self.assertFalse(match_evidence.report_matches(text, root, A))


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class ReleasedImageSubprocessTests(unittest.TestCase):
    """rv-137 E7, E8, E10 and E11 through match.py (issuing as __main__): released_shape is the
    callee func_08000400 of BUFFER_ONLY's natural-C owner, walked because the owner passes it its
    buffer; func_E is func_08000500 and func_C func_08000600.  Each refuses with this rule's
    refusal, and the control (R2 cleared after site A) is admitted with img_rel's release stated."""

    @classmethod
    def setUpClass(cls):
        cls.temporary = scratch_directory("iwram_image_released_")
        cls.base = Path(cls.temporary.name)

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def run_case(self, name, site_a, *, after_a="", func_c=None):
        rel = None
        image_text = IMAGE.replace("img_quiet:\n", REL + "img_quiet:\n")
        # img_rel's address is read off the image fixture before the callees are assembled.
        probe = IwramImageTests("test_the_boot_copy_is_derived_from_the_rom")
        probe.root = self.base / f"{name}-probe"
        probe.root.mkdir()
        with patch(f"{__name__}.IMAGE", image_text):
            text = assembly("bx lr")
        (probe.root / "f.s").write_text(text.replace(".global owner,", ".global img_rel\n.global owner,", 1))
        probe.build_text()
        rel = DESTINATION + probe.symbols["img_rel"] - probe.symbols["img_start"] + 1
        values = dict(REL=f"0x{rel:08X}", MIRROR=f"0x{rel + 0x8000:08X}")

        def fill(body):
            for token, value in values.items():
                body = body.replace(token, value)
            return body.replace("func_E", "func_08000500").replace("func_C", "func_08000600")
        callees = [("func_08000400", fill(released_shape(site_a, after_a, "REL"))), ("func_08000500", E_BODY)]
        if func_c is not None:
            callees.append(("func_08000600", fill(func_c)))
        root, symbols = image_tree(self.base / name, callees, image_text=image_text, labels=("img_rel",))
        self.assertEqual(DESTINATION + symbols["img_rel"] - symbols["img_start"] + 1, rel)
        return run_match(root)

    def refused(self, name, site_a, **options):
        code, output, text = self.run_case(name, site_a, **options)
        self.assertNotEqual(code, 0, output[-2000:])
        self.assertIn("released callee frame address in r2", output, output[-2000:])

    def test_the_control_is_admitted_and_states_the_release(self):
        code, output, text = self.run_case("control", f"ldr r3, =REL\nbl 0x{R3:08X}", after_a="movs r2, #0\n")
        self.assertEqual(code, 0, output[-2000:])
        fields = [line.split(":")[0] for line in text.splitlines()]
        self.assertIn(iwram.FIELD, fields)
        self.assertIn("* buffer released scratch", fields)

    def test_e7_an_unresolved_call_naming_an_image_routine(self):
        self.refused("e7", f"ldr r3, =REL\nbl 0x{R3:08X}")

    def test_e8_an_iwram_mirror_of_the_routine(self):
        self.refused("e8", f"ldr r3, =MIRROR\nbl 0x{R3:08X}")

    def test_e10_an_unresolved_image_call_in_a_walked_callee(self):
        self.refused("e10", "mov r0, sp\nbl func_C",
                     func_c=f"push {{lr}}\nmovs r1, #1\nstrh r1, [r0]\nmovs r0, #0\nldr r3, =REL\nbl 0x{R3:08X}\n"
                            "pop {r0}\nbx r0\n.ltorg")

    def test_e11_a_rom_word_naming_the_routine(self):
        self.refused("e11", f"ldr r0, =rel_word\nldr r3, [r0]\nbl 0x{R3:08X}")


class IssuingCopyTests(unittest.TestCase):
    def test_proofs_of_the_issuing_copy_of_match_take_the_rule(self):
        # match.py issues reports as __main__ loaded from its own file and replays them as the imported
        # match: proofs of both count (call_via_target_profile.kit_match).  Only the definitions are run.
        import types
        main = sys.modules["__main__"]
        copy = types.ModuleType("__main__")
        copy.__file__ = match.__file__
        source = Path(match.__file__).read_text().replace('if __name__ == "__main__":', "if False:")
        sys.modules["__main__"] = copy
        try:
            exec(compile(source, match.__file__, "exec"), copy.__dict__)
            for kind in ("BufferCallProof", "FunctionBufferCallProof"):
                with self.subTest(kind):
                    proof = getattr(copy, kind)(bytes(0x1000), "[]", stack_arguments=True, call_via_targets=True)
                    self.assertTrue(iwram.applies(proof))
                    self.assertEqual(proof.call_via_resolvers, (iwram.resolver,))
            derived = type("Derived", (copy.BufferCallProof,), {})
            self.assertEqual(derived(bytes(0x1000), "[]", stack_arguments=True).call_via_resolvers, ())
        finally:
            sys.modules["__main__"] = main

if __name__ == "__main__":
    unittest.main()
