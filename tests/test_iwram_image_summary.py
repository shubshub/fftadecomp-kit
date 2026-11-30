"""The boot IWRAM image's clear and copy summarised in the default buffer walk (iwram_image_summary_profile),
and the image function-table fact that resolves their call-via targets (call_via_target_profile.TABLES).

The walk tests reuse test_iwram_image's assembled boot path (entry branch, reset, MAIN, BOOT, the copier and
its CpuSet call, the thunks) with an image that holds the game's clear at 0x03005E78 and copy at 0x03005EE8,
byte for byte as pinned, and a fill-shaped probe between them.  No game ROM is needed.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "tests"))
import match
import call_via_target_profile as call_via
import copy_helper_summary_profile as engine
import iwram_image_profile as iwram
import iwram_image_summary_profile as image
import owner_switch_thunk_profile as owner_thunks
# Modules, not their classes: importing a TestCase class would make it run here again.
import test_iwram_image as fixture

BASE = match.ROM_BASE
R0, R1, R2, R3, R12, LR = (match.ARM_REG_R0, match.ARM_REG_R0 + 1, match.ARM_REG_R0 + 2, match.ARM_REG_R0 + 3,
                           match.ARM_REG_R12, match.ARM_REG_LR)
OWNER, TABLE = fixture.OWNER, fixture.TABLE
VIA2, VIA3 = fixture.R2, fixture.R3
CLEAR, COPY = 0x03005E78, 0x03005EE8
# The game's routines, halfword by halfword (ROM 0x08A38A2C and 0x08A38A9C, copied to IWRAM at boot).
CLEAR_WORDS = (0xb500, 0x1c02, 0x2900, 0xdd12, 0x2903, 0xd90a, 0x2003, 0x4010, 0x2800, 0xd106, 0x2000, 0xc201,
               0x3904, 0x2903, 0xd8fb, 0x2900, 0xdd05, 0x2000, 0x7010, 0x3201, 0x3901, 0x2900, 0xdcfa, 0xbc01,
               0x4700)
COPY_WORDS = (0xb510, 0x1c03, 0x2a00, 0xdd17, 0x2a03, 0xd90e, 0x2403, 0x4020, 0x2800, 0xd10a, 0x1c08, 0x4020,
              0x2800, 0xd106, 0xc901, 0xc301, 0x3a04, 0x2a03, 0xd8fa, 0x2a00, 0xdd06, 0x7808, 0x7018, 0x3101,
              0x3301, 0x3a01, 0x2a00, 0xdcf8, 0xbc10, 0xbc01, 0x4700)
CLEAR_BODY = struct.pack(f"<{len(CLEAR_WORDS)}H", *CLEAR_WORDS)
COPY_BODY = struct.pack(f"<{len(COPY_WORDS)}H", *COPY_WORDS)
CLEAR_ROUTINE, COPY_ROUTINE = image.ROUTINES[CLEAR], image.ROUTINES[COPY]


def hwords(words):
    return "".join(f"    .hword 0x{word:04x}\n" for word in words)


# The image: clear at offset 0, a fill-shaped probe (it tests the destination's alignment, as the game's fill
# does) at 0x34, copy at 0x70 -- the game's offsets.
IMAGE = ("img_start:\nimg_clear:\n" + hwords(CLEAR_WORDS) + "    .hword 0\n"
         "img_fill:\n    movs r3, #3\n    ands r3, r0\n    bx lr\n"
         "    .space 0x70 - (. - img_start)\n"
         "img_copy:\n" + hwords(COPY_WORDS) + "    .hword 0\n    .balign 4\nimg_end:\n")
ENTRIES = ("img_clear", "img_copy", "img_fill")      # the table: clear, copy, fill
STORE_REFUSAL = r"^stack-alias store overlaps a saved register or return-address word$"
TOOLS = all(subprocess.run(["which", tool], capture_output=True).returncode == 0
            for tool in ("arm-none-eabi-as", "arm-none-eabi-ld", "arm-none-eabi-objcopy"))


def owner(body, *, frame=16):
    """push {r4, lr}; sub sp, #frame; <body>; the epilogue.  Entry-SP offsets: sp is -(frame + 8)."""
    return (f"push {{r4, lr}}\nsub sp, #{frame}\n{body}\nadd sp, #{frame}\npop {{r4}}\npop {{r0}}\nbx r0\n"
            ".ltorg")


def clear(destination="mov r0, sp", count="movs r1, #16", load=f"ldr r0, =0x{TABLE:08X}\nldr r2, [r0]"):
    """clear(destination, count) through _call_via_r2 with R2 read from the table's word 0."""
    return f"{load}\n{destination}\n{count}\nbl 0x{VIA2:08X}"


def copy(destination, source, count="movs r2, #8", load=f"ldr r3, =0x{TABLE:08X}\nldr r3, [r3, #4]"):
    """copy(destination, source, count) through _call_via_r3 with R3 read from the table's word 1."""
    return f"{load}\n{destination}\n{source}\n{count}\nbl 0x{VIA3:08X}"


# An owner that summarises one clear and one copy of its frame (8 bytes at sp, from an entry SP 24 above).
BOTH = owner(clear() + "\nmovs r2, #0\n" + copy("mov r0, sp", "ldr r1, =0x02000000") + "\nmovs r1, #0\nmovs r3, #0")


# An independent concrete Thumb executor for exactly the routines' encodings (no shared code with the engine).
CONCRETE_SP = 0x03007F00


def concrete(body, registers, data):
    mask = 0xFFFFFFFF
    regs = list(registers)
    regs[13], regs[14] = CONCRETE_SP, 0x08012345
    memory = dict(data)
    reads, writes = [], []
    n = z = c = v = False

    def load(address, size):
        reads.append((address, size))
        return int.from_bytes(bytes(memory[address + i] for i in range(size)), "little")

    def store(address, value, size):
        writes.append((address, size))
        for i in range(size):
            memory[address + i] = value >> (8 * i) & 255

    def subtract(a, b):
        result = (a - b) & mask
        return result, bool(result >> 31), result == 0, a >= b, bool((a ^ b) & (a ^ result) & 0x80000000)

    conditions = {0x0: lambda: z, 0x1: lambda: not z, 0x8: lambda: c and not z, 0x9: lambda: not c or z,
                  0xC: lambda: not z and n == v, 0xD: lambda: z or n != v}
    pc = 0
    for _ in range(20000):
        w = struct.unpack_from("<H", body, pc)[0]
        following = pc + 2
        if w & 0xFE00 == 0xB400:                                  # push {rlist, lr}
            listed = [i for i in range(8) if w >> i & 1] + ([14] if w & 0x100 else [])
            regs[13] -= 4 * len(listed)
            for i, register in enumerate(listed):
                store(regs[13] + 4 * i, regs[register], 4)
        elif w & 0xFE00 == 0xBC00:                                # pop {rlist}
            listed = [i for i in range(8) if w >> i & 1]
            for i, register in enumerate(listed):
                regs[register] = load(regs[13] + 4 * i, 4)
            regs[13] += 4 * len(listed)
        elif w & 0xFF87 == 0x4700:                                # bx rm
            return regs, memory, reads, writes
        elif w & 0xFE00 == 0x1C00:                                # adds rd, rn, #imm3
            value = regs[w >> 3 & 7] + (w >> 6 & 7)
            regs[w & 7] = value & mask
            n, z = bool(regs[w & 7] >> 31), regs[w & 7] == 0
        elif w & 0xF800 == 0x2000:                                # movs rd, #imm8
            regs[w >> 8 & 7] = w & 255
            n, z = False, (w & 255) == 0
        elif w & 0xF800 == 0x2800:                                # cmp rn, #imm8
            _, n, z, c, v = subtract(regs[w >> 8 & 7], w & 255)
        elif w & 0xF800 == 0x3000:                                # adds rd, #imm8
            a, b = regs[w >> 8 & 7], w & 255
            result = (a + b) & mask
            n, z, c, v = bool(result >> 31), result == 0, a + b > mask, bool((a ^ result) & (b ^ result) & 0x80000000)
            regs[w >> 8 & 7] = result
        elif w & 0xF800 == 0x3800:                                # subs rd, #imm8
            regs[w >> 8 & 7], n, z, c, v = subtract(regs[w >> 8 & 7], w & 255)
        elif w & 0xFFC0 == 0x4000:                                # ands rd, rm
            regs[w & 7] &= regs[w >> 3 & 7]
            n, z = bool(regs[w & 7] >> 31), regs[w & 7] == 0
        elif w & 0xF000 == 0xD000:                                # b<cond>
            if conditions[w >> 8 & 15]():
                offset = (w & 255) << 1
                following = pc + 4 + (offset - 0x200 if offset & 0x100 else offset)
        elif w & 0xF800 == 0xC000 and bin(w & 255).count("1") == 1:   # stmia rn!, {rd}
            register = (w & 255).bit_length() - 1
            store(regs[w >> 8 & 7], regs[register], 4)
            regs[w >> 8 & 7] += 4
        elif w & 0xF800 == 0xC800 and bin(w & 255).count("1") == 1:   # ldmia rn!, {rd}
            register = (w & 255).bit_length() - 1
            regs[register] = load(regs[w >> 8 & 7], 4)
            regs[w >> 8 & 7] += 4
        elif w & 0xF800 == 0x7000:                                # strb rd, [rn, #imm5]
            store(regs[w >> 3 & 7] + (w >> 6 & 31), regs[w & 7] & 255, 1)
        elif w & 0xF800 == 0x7800:                                # ldrb rd, [rn, #imm5]
            regs[w & 7] = load(regs[w >> 3 & 7] + (w >> 6 & 31), 1)
        else:
            raise AssertionError(f"unmodelled {w:04X}")
        pc = following
    raise AssertionError("no return")


class EngineTests(unittest.TestCase):
    """The pinned bytes, their symbolic runs, and the runs against the concrete executor."""

    def test_the_pins_are_the_game_s_bytes(self):
        self.assertEqual(hashlib.sha256(CLEAR_BODY).hexdigest(), CLEAR_ROUTINE.sha256)
        self.assertEqual(hashlib.sha256(COPY_BODY).hexdigest(), COPY_ROUTINE.sha256)
        self.assertEqual((CLEAR_ROUTINE.size, COPY_ROUTINE.size), (len(CLEAR_BODY), len(COPY_BODY)))
        self.assertEqual((CLEAR_ROUTINE.count_register, COPY_ROUTINE.count_register), (R1, R2))

    def test_every_clear_count_and_alignment_matches_the_concrete_run(self):
        for count in [*range(1, 33), 63, 255, 256]:
            for alignment in range(4):
                with self.subTest(count=count, alignment=alignment):
                    case = image.run(CLEAR_ROUTINE, CLEAR_BODY, count, alignment)
                    destination = 0x02000100 + alignment
                    seed = {destination + i: 0xA5 for i in range(-8, count + 8)}
                    entry = [0x11110000 + i for i in range(16)]
                    entry[0], entry[1] = destination, count
                    regs, memory, _, writes = concrete(CLEAR_BODY, entry, seed)
                    self.assertEqual([memory[destination + i] for i in range(count)], [0] * count)
                    self.assertEqual([memory[destination + i] for i in range(-8, 0)], [0xA5] * 8)
                    self.assertEqual([memory[destination + count + i] for i in range(8)], [0xA5] * 8)
                    self.assertEqual((regs[0], regs[1], regs[2], regs[3], regs[12]),
                                     (0x08012345, 0, destination + count, entry[3], entry[12]))
                    self.assertEqual(regs[4:12], entry[4:12])
                    # The symbolic writes are the concrete ones, relative to their region.
                    concrete_writes = sorted((address - destination, size) for address, size in writes
                                             if not CONCRETE_SP - 16 <= address < CONCRETE_SP)
                    symbolic_writes = sorted((offset, size) for region, offset, size in case["writes"]
                                             if region == "destination")
                    self.assertEqual(concrete_writes, symbolic_writes)
                    # The word path runs only when the destination is aligned and more than 3 bytes remain.
                    self.assertEqual(any(size == 4 for _, size in symbolic_writes), alignment == 0 and count > 3)

    def test_every_copy_count_and_alignment_matches_the_concrete_run(self):
        for count in [*range(1, 25), 64, 255, 256]:
            for d in range(4):
                for s in range(4):
                    with self.subTest(count=count, d=d, s=s):
                        case = image.run(COPY_ROUTINE, COPY_BODY, count, d, s)
                        destination, source = 0x02000100 + d, 0x02001100 + s
                        data = {source + i: (i * 37 + 11) & 255 for i in range(count)}
                        data.update({destination + i: 0x5A for i in range(-8, count + 8)})
                        entry = [0x22220000 + i for i in range(16)]
                        entry[0], entry[1], entry[2] = destination, source, count
                        regs, memory, reads, writes = concrete(COPY_BODY, entry, data)
                        self.assertEqual([memory[destination + i] for i in range(count)],
                                         [(i * 37 + 11) & 255 for i in range(count)])
                        self.assertEqual([memory[destination + count + i] for i in range(8)], [0x5A] * 8)
                        self.assertEqual((regs[0], regs[1], regs[2], regs[3], regs[12]),
                                         (0x08012345, source + count, 0, destination + count, entry[12]))
                        self.assertEqual(regs[4:12], entry[4:12])
                        self.assertTrue(all(source <= address and address + size <= source + count
                                            for address, size in reads
                                            if not CONCRETE_SP - 16 <= address < CONCRETE_SP))
                        self.assertEqual(sorted((address - source, size) for address, size in reads
                                                if not CONCRETE_SP - 16 <= address < CONCRETE_SP),
                                         sorted((offset, size) for region, offset, size in case["reads"]
                                                if region == "source"))
                        self.assertEqual(any(size == 4 for _, size in
                                             ((o, w) for r, o, w in case["writes"] if r == "destination")),
                                         d == 0 and s == 0 and count > 3)

    def test_contracts_are_count_specific_and_cover_every_case(self):
        clear4 = image.contract(CLEAR_ROUTINE, CLEAR_BODY, 4)
        self.assertEqual(clear4["cases"], 4)
        self.assertEqual(image.contract(COPY_ROUTINE, COPY_BODY, 4)["cases"], 16)
        self.assertNotEqual(clear4["execution_sha256"], image.contract(CLEAR_ROUTINE, CLEAR_BODY, 5)["execution_sha256"])
        cases = [image.run(CLEAR_ROUTINE, CLEAR_BODY, 4, d) for d in range(4)]
        self.assertEqual(clear4["execution_sha256"],
                         hashlib.sha256(json.dumps(cases, separators=(",", ":")).encode()).hexdigest())

    def test_inputs_are_bounded(self):
        for count in (0, 257, -1, True, 4.0):
            with self.subTest(count=count):
                with self.assertRaisesRegex(ValueError, "exact bounded inputs"):
                    image.run(CLEAR_ROUTINE, CLEAR_BODY, count, 0)
        with self.assertRaisesRegex(ValueError, "exact bounded inputs"):
            image.run(CLEAR_ROUTINE, CLEAR_BODY, 4, 0, 1)        # a clear has no source
        with self.assertRaisesRegex(ValueError, "exact bounded inputs"):
            image.run(CLEAR_ROUTINE, COPY_BODY, 4, 0)            # the other routine's bytes
        with self.assertRaisesRegex(ValueError, "exact bounded inputs"):
            image.run(engine, CLEAR_BODY, 4, 0)

    def mutated(self, words, at, new):
        changed = list(words)
        changed[at] = new
        return struct.pack(f"<{len(changed)}H", *changed)

    def test_mutated_clears_are_refused(self):
        # Each refusal is the exact check the mutation breaks (count 7 and 8: the word path and the byte path).
        cases = {
            "byte store one past": (18, 0x7050, "access leaves the source and destination ranges"),  # strb r0, [r2, #1]
            "byte count step 2": (20, 0x3902, "return registers differ from R0 = LR, R1 = 0, R2 = dst+n, "
                                              "R3 = the entry R3"),                             # subs r1, #2
            "stores the count": (18, 0x7011, "writes a value other than zero to the destination"),  # strb r1, [r2]
            "word store of the count": (11, 0xc202, "writes a value other than zero to the destination"),
            "skips the byte store": (18, 0x2000, "does not write every destination byte with its value"),
            "returns through r1": (24, 0x4708, "returns other than to its entry LR"),
            "pushes r4 and pops it as the return": (0, 0xb510, "returns other than to its entry LR"),
            "reads the entry r3 into r2": (1, 0x1c1a, "computes with an opaque value"),         # adds r2, r3, #0
        }
        for name, (at, new, message) in cases.items():
            for count in (7, 8):
                with self.subTest(name=name, count=count):
                    with self.assertRaisesRegex(ValueError, "^" + re.escape(f"image clear routine {message}") + "$"):
                        image.contract(CLEAR_ROUTINE, self.mutated(CLEAR_WORDS, at, new), count)

    def test_mutated_copies_are_refused(self):
        cases = {
            "byte store one past": (22, 0x7058, "writes a value other than the source byte at its own offset to "
                                                "the destination"),                               # strb r0, [r3, #1]
            "copies the next byte": (21, 0x7848, "writes a value other than the source byte at its own offset to "
                                                 "the destination"),                              # ldrb r0, [r1, #1]
            "word path ignores the source alignment": (13, 0xe000, "writes a value other than the source byte at "
                                                                   "its own offset to the destination"),
            "skips the byte store": (22, 0x2000, "does not write every destination byte with its value"),
            "byte count step 2": (25, 0x3a02, "return registers differ from R0 = LR, R1 = src+n, R2 = 0, "
                                              "R3 = dst+n"),                                     # subs r2, #2
            "reads the entry r3": (1, 0x1c1b, "computes with an opaque value"),               # adds r3, r3, #0
            "pops r4 into r1": (28, 0xbc02, "does not restore SP, LR and R4-R12"),
            "loads into its base": (14, 0xc902, "block transfer list is ambiguous"),            # ldmia r1!, {r1}
        }
        for name, (at, new, message) in cases.items():
            for count in (7, 8):
                with self.subTest(name=name, count=count):
                    with self.assertRaisesRegex(ValueError, "^" + re.escape(f"image copy routine {message}") + "$"):
                        image.contract(COPY_ROUTINE, self.mutated(COPY_WORDS, at, new), count)

    def test_a_read_of_the_entry_r3_is_refused(self):
        # A synthetic one-byte clear that saves and restores r3 is a correct clear in every other respect, so the
        # read alone refuses; the same body saving r1 instead is admitted.  No modelled encoding reads r12.
        def body(saved):
            words = [0xb500, 0xb400 | saved, 0xbc00 | saved, 0x1c02, 0x2000, 0x7010, 0x3201, 0x2100, 0xbc01, 0x4700]
            return struct.pack("<25H", *words, *[0] * (25 - len(words)))
        for alignment in range(4):
            with self.subTest(alignment=alignment):
                image.run(CLEAR_ROUTINE, body(1 << 1), 1, alignment)
                with self.assertRaisesRegex(ValueError, "^image clear routine reads the entry R3 or R12$"):
                    image.run(CLEAR_ROUTINE, body(1 << 3), 1, alignment)
        # The same one-byte clear writing r3 returns another R3.
        words = [0xb500, 0x2300, 0x1c02, 0x2000, 0x7010, 0x3201, 0x2100, 0xbc01, 0x4700]     # movs r3, #0
        with self.assertRaisesRegex(ValueError, "^image clear routine return registers differ from R0 = LR, R1 = 0, "
                                                "R2 = dst\\+n, R3 = the entry R3$"):
            image.run(CLEAR_ROUTINE, struct.pack("<25H", *words, *[0] * (25 - len(words))), 1, 0)
        # An SP left 4 bytes low (push {r1}; push {lr} ... pop {r0}).
        words = [0xb402, 0xb500, 0x1c02, 0x2000, 0x7010, 0x3201, 0x2100, 0xbc01, 0x4700]
        with self.assertRaisesRegex(ValueError, "^image clear routine does not restore SP, LR and R4-R12$"):
            image.run(CLEAR_ROUTINE, struct.pack("<25H", *words, *[0] * (25 - len(words))), 1, 0)
        with self.assertRaisesRegex(ValueError, "^image clear routine reached no return within its step budget$"):
            image.run(CLEAR_ROUTINE, struct.pack("<25H", 0xb500, 0xe7fe, *[0] * 23), 1, 0)

    def test_one_byte_copies_return_each_register_as_the_routine_does(self):
        # push {r4, lr}; adds r3, r0, #0; ldrb r0, [r1]; strb r0, [r3]; adds r1, #1; adds r3, #1; subs r2, #1;
        # pop {r4}; pop {r0}; bx r0 -- a correct one-byte copy.  Without each step one return register differs.
        steps = [0xb510, 0x1c03, 0x7808, 0x7018, 0x3101, 0x3301, 0x3a01, 0xbc10, 0xbc01, 0x4700]

        def body(words):
            return struct.pack("<31H", *words, *[0] * (31 - len(words)))
        for d in range(4):
            for s in range(4):
                image.run(COPY_ROUTINE, body(steps), 1, d, s)
        message = "^image copy routine return registers differ from R0 = LR, R1 = src\\+n, R2 = 0, R3 = dst\\+n$"
        for name, dropped in (("R1", 0x3101), ("R2", 0x3a01), ("R3", 0x3301)):
            with self.subTest(register=name):
                with self.assertRaisesRegex(ValueError, message):
                    image.run(COPY_ROUTINE, body([word for word in steps if word != dropped]), 1, 0, 0)

    def test_every_routine_instruction_is_modelled_and_sp_is_push_pop_only(self):
        self.assertTrue(image.stack_plain(CLEAR_BODY, CLEAR))
        self.assertTrue(image.stack_plain(COPY_BODY, COPY))
        self.assertFalse(image.stack_plain(self.mutated(CLEAR_WORDS, 1, 0x4668), CLEAR))   # mov r0, sp
        self.assertFalse(image.stack_plain(self.mutated(CLEAR_WORDS, 1, 0xb082), CLEAR))   # sub sp, #8
        # Bytes the decoder cannot finish (a lone BL prefix at the end) are not proved plain.
        self.assertFalse(image.stack_plain(CLEAR_BODY[:-2] + b"\x00\xf0", CLEAR))

    def test_the_copy_helper_contracts_are_unchanged(self):
        # The engine was factored out of copy_helper_summary_profile.run; the helper's contracts, bound into
        # reports, must not move.  Digest of contract(BODY, n) for n = 1..64, computed at kit 6c34fba76.
        import test_copy_helper_summary as helper_fixture
        digests = [engine.contract(helper_fixture.BODY, count)["execution_sha256"] for count in range(1, 65)]
        self.assertEqual(hashlib.sha256("".join(digests).encode()).hexdigest(), HELPER_CONTRACTS_6C34)


# sha256 of the concatenated execution_sha256 of copy_helper_summary_profile.contract(BODY, n), n = 1..64, at
# kit main 6c34fba76 (before the engine was factored out).
HELPER_CONTRACTS_6C34 = "b021ccc68aff683cc6a76c4dee8a77808f7da178bd05268a4a05fd86817d84a2"


@unittest.skipUnless(TOOLS, "ARM binutils required")
class WalkTests(unittest.TestCase):
    def setUp(self):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix="iwram_image_summary_", dir=scratch)
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        iwram._CACHE.clear()
        self.addCleanup(iwram._CACHE.clear)

    def build(self, owner_body, *, image_text=IMAGE, leaf="movs r0, #0", after_owner="", after_table=""):
        with patch.object(fixture, "IMAGE", image_text), patch.object(fixture, "ENTRIES", ENTRIES):
            text = fixture.assembly(owner_body)
        # The fixture's call-free leaf (MAIN calls it too): one instruction and its return.
        self.assertEqual(text.count("leaf:\n    movs r0, #0\n    bx lr\n"), 1)
        self.assertEqual(text.count("owner_end:\n"), 1)
        text = text.replace("leaf:\n    movs r0, #0\n", f"leaf:\n    {leaf}\n")
        last = f".word 0x{fixture.DESTINATION:08X} + (img_fill - img_start) + 1\n"
        self.assertEqual(text.count(last), 1)
        text = text.replace(last, last + after_table)
        (self.root / "f.s").write_text(text.replace("owner_end:\n", "owner_end:\n" + after_owner))
        self.rebuild()

    def rebuild(self):
        for command in (
                ["arm-none-eabi-as", "-mthumb-interwork", str(self.root / "f.s"), "-o", str(self.root / "f.o")],
                ["arm-none-eabi-ld", "-Ttext=0x08000000", "-e", "owner", str(self.root / "f.o"),
                 "-o", str(self.root / "f.elf")],
                ["arm-none-eabi-objcopy", "-O", "binary", "--only-section=.text", str(self.root / "f.elf"),
                 str(self.root / "f.bin")]):
            subprocess.run(command, check=True, capture_output=True)
        elf = match.elf_image((self.root / "f.elf").read_bytes())
        self.symbols = {symbol["name"]: symbol["value"] for symbol in elf["symbols"]}
        self.rom = bytearray((self.root / "f.bin").read_bytes())
        self.entries = [
            {"rom": f"0x{OWNER:08X}", "end": f"0x{self.symbols['owner_end']:08X}", "mode": "thumb"},
            {"rom": f"0x{self.symbols['leaf']:08X}", "end": f"0x{self.symbols['leaf'] + 4:08X}", "mode": "thumb"},
            {"rom": f"0x{self.symbols['boot']:08X}", "end": "0x08002768", "mode": "thumb"},
            {"rom": "0x08002768", "end": "0x080027B0", "mode": "thumb"},
            {"rom": f"0x{iwram.CPUSET:08X}", "end": f"0x{iwram.CPUSET + 4:08X}", "mode": "thumb"}] + [
            {"rom": f"0x{VIA2 + 4 * (n - 2):08X}", "end": f"0x{VIA2 + 4 * (n - 2) + 2:08X}", "mode": "thumb"}
            for n in range(4)]

    def proof(self, *, index=b""):
        rom, mapping = bytes(self.rom), json.dumps(self.entries).encode()
        return match.BufferCallProof(rom, mapping, stack_arguments=True, loop_replay=True, bios_wrappers=True,
                                     copy_helper_index=index, dead_registers=True, call_via_targets=True,
                                     forward_slots=True)

    def walk(self, owner_body, **options):
        self.build(owner_body, **options)
        return self.walk_built()

    def walk_built(self):
        proof = self.proof()
        body = bytes(self.rom[OWNER - BASE:self.symbols["owner_end"] - BASE])
        match.verify_leaf_instructions(body, OWNER, True, buffer_proof=proof, call_resolver=proof.target,
                                       incoming_narrow_reads=True)
        return proof

    def refused(self, pattern, owner_body, **options):
        with self.assertRaisesRegex(ValueError, pattern):
            self.walk(owner_body, **options)

    def sites(self, thunk):
        from capstone import Cs, CS_ARCH_ARM, CS_MODE_THUMB
        body = bytes(self.rom[OWNER - BASE:self.symbols["owner_end"] - BASE])
        return [instruction.address for instruction in Cs(CS_ARCH_ARM, CS_MODE_THUMB).disasm(body, OWNER)
                if instruction.mnemonic == "bl" and instruction.op_str == f"#0x{thunk:x}"]

    def records(self, proof):
        return sorted(proof.image_summaries.observations.values(), key=lambda record: record["site"])

    def captured(self):
        """Walk BOTH and return the proof and each summarised call's inputs by routine name, so a test can
        call the summary again with one input changed."""
        calls = {}
        original = image.ImageSummaries.call

        def record(summaries, proof, address, arguments, stack, incoming, protected, **context):
            calls[image.ROUTINES[iwram.canonical(address)].name] = dict(
                address=address, arguments=dict(arguments), stack=list(stack), site=context["site"])
            return original(summaries, proof, address, arguments, stack, incoming, protected, **context)
        with patch.object(image.ImageSummaries, "call", record):
            proof = self.walk(BOTH)
        self.assertEqual(sorted(calls), ["clear", "copy"])
        self.assertEqual([calls["clear"]["arguments"], calls["copy"]["arguments"]], [{R0: -24}, {R0: -24}])
        return proof, calls

    def again(self, proof, calls, name, arguments, *, count=8, stack=None, protected=frozenset(), words=None,
              site=0):
        call = calls[name]
        return proof.image_summaries.call(
            proof, call["address"], arguments, call["stack"] if stack is None else stack, {}, protected,
            constants={image.ROUTINES[iwram.canonical(call["address"])].count_register: count},
            site=call["site"] if site == 0 else site, words={} if words is None else words)

    # Admitted ------------------------------------------------------------------------------------

    def test_a_local_clear_is_summarised_and_r2_comes_back_one_past_it(self):
        proof = self.walk(owner(clear() + "\nmovs r2, #0"))
        record, = self.records(proof)
        site, = self.sites(VIA2)
        self.assertEqual((record["routine"], record["address"], record["site"], record["count"],
                          record["destination"], record["source"], record["returned"], record["kept"],
                          record["dropped"]),
                         ("clear", CLEAR, site, 16, -24, None, [[2, -8]], [], [[0, -24]]))
        line, = proof.image_summaries.lines()
        digest = image.contract(CLEAR_ROUTINE, CLEAR_BODY, 16)["execution_sha256"][:16]
        self.assertEqual(line, f"* buffer image routine summary: `iwram-image-routine-summary-v1` clear "
                               f"0x03005E78 at 0x{site:08X}: count 16, destination sp+0; returns r2=sp+16; "
                               f"keeps none; drops r0=sp+0; pointer words 0; contract 4 cases {digest}")
        self.assertIn(line, proof.loop_replay_lines())
        # The image rule's line and premise stay; the routine's bytes are a dependency, as a walked callee's are.
        self.assertTrue(any(text.startswith(iwram.FIELD) for text in iwram.lines(proof)))
        self.assertEqual(proof.dependencies[CLEAR], bytes(proof.span(CLEAR)))
        self.assertEqual(proof.iwram_image_calls, {(site, CLEAR)})
        # The owner switch's link-register proof reads the summarised sites from here.
        self.assertEqual(image.sites(proof), {site: "clear"})
        self.assertEqual(image.sites(self.walk(owner(clear(destination="ldr r0, =0x02000000") + "\nmovs r2, #0"))), {})
        self.assertEqual(image.sites(object()), {})

    def test_an_unaligned_clear_and_each_local_copy_shape_are_summarised(self):
        proof = self.walk(owner(clear(destination="add r0, sp, #4\nadds r0, #1", count="movs r1, #7") +
                                "\nmovs r2, #0"))
        self.assertEqual([(r["destination"], r["count"], r["returned"]) for r in self.records(proof)],
                         [(-19, 7, [[2, -12]])])
        shapes = {
            "local to external": ("mov r0, sp", "ldr r1, =0x02000000", [[3, -16]], -24, None),
            "external to local": ("ldr r0, =0x02000000", "mov r1, sp", [[1, -16]], None, -24),
            "local to local": ("mov r0, sp", "add r1, sp, #8", [[1, -8], [3, -16]], -24, -16),
        }
        for name, (destination, source, returned, d, s) in shapes.items():
            with self.subTest(name=name):
                proof = self.walk(owner(copy(destination, source) + "\nmovs r1, #0\nmovs r3, #0"))
                record, = self.records(proof)
                self.assertEqual((record["routine"], record["destination"], record["source"], record["returned"]),
                                 ("copy", d, s, returned))

    def test_the_table_address_resolves_across_a_call_held_in_r4(self):
        # The strict walk forgets r4 at the leaf call; the table fact crosses it, checked by the callee-saved walk.
        body = (f"ldr r4, =0x{TABLE:08X}\nbl leaf\nldr r2, [r4]\nmov r0, sp\nmovs r1, #8\nbl 0x{VIA2:08X}\n"
                "movs r2, #0")
        proof = self.walk(owner(body))
        site, = self.sites(VIA2)
        record, = call_via.lines(proof)[:1]
        self.assertIn(f"_call_via_r2 = 0x{CLEAR + 1:08X} -> 0x{CLEAR:08X} (fact; origins pool 0x", record)
        self.assertIn(f"rom 0x{TABLE:08X}", record)
        self.assertRegex(record, rf"crossed 0x[0-9A-F]{{8}}->0x{self.symbols['leaf']:08X}:r4\)$")
        self.assertEqual([r["site"] for r in self.records(proof)], [site])
        # Without the table fact the strict walk cannot see r2 there, and the call is refused as before.
        with patch.object(call_via.TABLES, "enabled", False):
            self.refused("non-leaf indirect control flow requires linked CFG verification", owner(body))

    def test_the_table_fact_resolves_where_the_strict_walk_gives_up(self):
        # The strict walk gives no value in a function with a switch (G1); the table fact is the walk's own.
        body = f"ldr r0, =0x{TABLE:08X}\nldr r2, [r0]\nmov r0, sp\nmovs r1, #8\nbl 0x{VIA2:08X}\nmovs r2, #0"
        with patch.object(call_via, "strict_known", lambda proof, caller, site: {}):
            proof = self.walk(owner(body))
            self.assertEqual([r["routine"] for r in self.records(proof)], ["clear"])
            self.assertIn("(fact; origins pool 0x", call_via.lines(proof)[0])
            with patch.object(call_via.TABLES, "enabled", False):
                self.refused("non-leaf indirect control flow requires linked CFG verification", owner(body))

    def test_a_table_address_held_in_r9_crosses_a_call(self):
        body = (f"ldr r4, =0x{TABLE:08X}\nmov r9, r4\nmovs r4, #0\nbl leaf\nmov r3, r9\nldr r2, [r3]\n"
                f"mov r0, sp\nmovs r1, #8\nbl 0x{VIA2:08X}\nmovs r2, #0\nmov r9, r2")
        proof = self.walk(owner(body))
        line = call_via.lines(proof)[0]
        self.assertRegex(line, rf"crossed 0x[0-9A-F]{{8}}->0x{self.symbols['leaf']:08X}:r9\)$")
        # The leaf only returns: the crossing states no premise.
        self.assertEqual([text for text in call_via.lines(proof) if text.startswith(call_via.PREMISE_LINE)], [])
        self.assertEqual(len(call_via.lines(proof)), 1)

    def test_a_crossed_call_that_writes_the_held_register_refuses(self):
        body = (f"ldr r4, =0x{TABLE:08X}\nbl leaf\nldr r2, [r4]\nmov r0, sp\nmovs r1, #8\nbl 0x{VIA2:08X}\n"
                "movs r2, #0")
        self.walk(owner(body), leaf="movs r0, #0")
        self.build(owner(body), leaf="movs r4, #0")
        with self.assertRaisesRegex(ValueError, r"R4 does not hold its value at the return"):
            proof = self.proof()
            match.verify_leaf_instructions(bytes(self.rom[OWNER - BASE:self.symbols["owner_end"] - BASE]), OWNER,
                                           True, buffer_proof=proof, call_resolver=proof.target,
                                           incoming_narrow_reads=True)

    def test_a_table_load_at_an_offset_names_the_copy(self):
        # A zero-offset copy keeps the fact (the walk copies only `mov` values by itself).
        body = (f"ldr r4, =0x{TABLE:08X}\nbl leaf\nadds r3, r4, #0\nldr r3, [r3, #4]\nmov r0, sp\n"
                f"ldr r1, =0x02000000\nmovs r2, #8\nbl 0x{VIA3:08X}\nmovs r3, #0")
        proof = self.walk(owner(body))
        self.assertEqual([(r["routine"], r["returned"]) for r in self.records(proof)], [("copy", [[3, -16]])])

    # The table fact's limits -------------------------------------------------------------------------

    def test_table_facts_are_exact_or_absent(self):
        pattern = "non-leaf indirect control flow requires linked CFG verification"
        cases = {
            # a register offset into the table
            "register offset": f"ldr r4, =0x{TABLE:08X}\nbl leaf\nmovs r1, #0\nldr r2, [r4, r1]",
            # the table address killed in a caller-clobbered register at the call
            "clobbered": f"ldr r3, =0x{TABLE:08X}\nbl leaf\nldr r2, [r3]",
            # a word past the table's three entries
            "past the table": f"ldr r4, =0x{TABLE:08X}\nbl leaf\nldr r2, [r4, #12]",
            # two table addresses joined at a merge
            "joined": (f"ldr r4, =0x{TABLE:08X}\ncmp r0, #0\nbeq 1f\nldr r4, =0x{TABLE + 4:08X}\n"
                       "1: bl leaf\nldr r2, [r4]"),
        }
        for name, load in cases.items():
            with self.subTest(name=name):
                self.refused(pattern, owner(f"{load}\nmov r0, sp\nmovs r1, #8\nbl 0x{VIA2:08X}\nmovs r2, #0"))

    def test_a_rom_table_of_other_function_pointers_is_not_a_fact(self):
        # A ROM word naming an indexed function (leaf), not an image routine: no table fact, so the strict walk,
        # which forgets r4 at the call, gives no value and the call refuses as before.
        body = (f"ldr r4, =rom_table\nbl leaf\nldr r2, [r4]\nmov r0, sp\nmovs r1, #8\nbl 0x{VIA2:08X}\n"
                "movs r2, #0")
        self.build(owner(body), after_owner=".balign 4\n.global rom_table\nrom_table:\n    .word leaf + 1\n")
        self.assertEqual(struct.unpack_from("<I", self.rom, self.symbols["rom_table"] - BASE)[0],
                         self.symbols["leaf"] + 1)
        self.assertIsNone(call_via.table_word(self.proof(), self.symbols["rom_table"]))
        with self.assertRaisesRegex(ValueError, "non-leaf indirect control flow requires linked CFG verification"):
            self.walk_built()

    def test_only_image_routine_words_are_loaded_through_a_table_address(self):
        # The word after the table's three entries names an indexed ROM function (leaf), not an image routine:
        # a load of it through the table address gives no fact, and the strict walk, which forgets r4 at the
        # call, gives no value either.
        body = (f"ldr r4, =0x{TABLE:08X}\nbl leaf\nldr r2, [r4, #12]\nmov r0, sp\nmovs r1, #8\nbl 0x{VIA2:08X}\n"
                "movs r2, #0")
        self.build(owner(body), after_table=".word leaf + 1\n")
        self.assertEqual(struct.unpack_from("<I", self.rom, TABLE + 12 - BASE)[0], self.symbols["leaf"] + 1)
        self.assertIsNone(call_via.table_word(self.proof(), TABLE + 12))
        with self.assertRaisesRegex(ValueError, "non-leaf indirect control flow requires linked CFG verification"):
            self.walk_built()

    def test_an_unaligned_address_is_not_a_table_word(self):
        # Bytes 2..5 of a ROM data run spell the clear's Thumb address; an ldr there would read the aligned word
        # (ARMv4T rotates), so the address is no table word.
        self.build(owner(clear() + "\nmovs r2, #0"),
                   after_owner=".balign 4\n.global unaligned\nunaligned:\n    .hword 0, 0x5E79, 0x0300, 0\n")
        address = self.symbols["unaligned"] + 2
        self.assertEqual(struct.unpack_from("<I", self.rom, address - BASE)[0], CLEAR + 1)
        self.assertIsNone(call_via.table_word(self.proof(), address))
        self.assertEqual(call_via.table_word(self.proof(), TABLE), CLEAR + 1)

    def test_a_table_inside_an_indexed_span_is_not_a_fact(self):
        self.build(owner(f"ldr r4, =0x{TABLE:08X}\nbl leaf\nldr r2, [r4]\nmov r0, sp\nmovs r1, #8\n"
                         f"bl 0x{VIA2:08X}\nmovs r2, #0"))
        proof = self.proof()
        self.assertIsNotNone(call_via.table_word(proof, TABLE))
        self.entries.append({"rom": f"0x{TABLE:08X}", "end": f"0x{TABLE + 16:08X}", "mode": "thumb"})
        self.assertIsNone(call_via.table_word(self.proof(), TABLE))
        self.assertIsNone(call_via.table_word(proof, TABLE + 2))       # unaligned
        self.assertIsNone(call_via.table_word(proof, OWNER))           # inside the owner
        with patch.object(call_via.TABLES, "enabled", False):
            self.assertIsNone(call_via.table_word(proof, TABLE))

    def test_the_fact_joins_and_crosses_like_a_call_target(self):
        a = call_via.TableAddress(TABLE, {("pool", 1)}, {(2, 3, 4)})
        b = call_via.TableAddress(TABLE, {("pool", 5)})
        joined = call_via.join(a, b)
        self.assertIs(type(joined), call_via.TableAddress)
        self.assertEqual((int(joined), joined.origins, joined.crossed), (TABLE, {("pool", 1), ("pool", 5)}, {(2, 3, 4)}))
        self.assertIsNone(call_via.join(a, call_via.TableAddress(TABLE + 4)))
        self.assertIsNone(call_via.join(a, TABLE))                              # a fact and a plain value
        self.assertIsNone(call_via.join(a, call_via.CallTarget(TABLE)))         # facts of two kinds
        self.assertNotEqual(a, b)
        constants = {R0 + 4: a, R0 + 2: call_via.TableAddress(TABLE)}
        call_via.cross(constants, 0x100, 0x200)
        self.assertEqual(constants[R0 + 4].crossed, {(2, 3, 4), (0x100, 0x200, 4)})
        self.assertEqual(constants[R0 + 2].crossed, frozenset())               # r2 is not callee-saved

    # Refused -------------------------------------------------------------------------------------

    def test_the_count_must_be_an_exact_bounded_constant(self):
        self.refused(r"buffer callee 0x03005E78: image summary count must be an exact constant from 1 to 256",
                     owner(clear(count="ldr r1, =0x02000000\nldr r1, [r1]") + "\nmovs r2, #0"))
        self.refused(r"image summary count must be an exact constant",
                     owner(clear(count="movs r1, #0") + "\nmovs r2, #0"))
        proof, calls = self.captured()
        for name in ("clear", "copy"):
            for count in (257, 0x0836D4B8, call_via.TableAddress(TABLE), -1, None, True):
                with self.subTest(name=name, count=count):
                    with self.assertRaisesRegex(ValueError, "count must be an exact constant from 1 to 256"):
                        self.again(proof, calls, name, {R0: -24}, count=count)
            self.again(proof, calls, name, {R0: -24}, count=1)

    def test_pointers_in_the_count_register_or_lr_are_refused(self):
        self.refused(r"image summary refuses a local pointer in the count register or LR",
                     owner(clear(count="add r1, sp, #4") + "\nmovs r1, #0\nmovs r2, #0"))
        proof, calls = self.captured()
        for name, arguments in (("clear", {R0: -24, LR: -20}), ("clear", {R0: -24, R1: -16}),
                                ("copy", {R0: -24, LR: -20}), ("copy", {R0: -24, R2: -16})):
            with self.subTest(name=name, arguments=arguments):
                with self.assertRaisesRegex(ValueError, "count register or LR"):
                    self.again(proof, calls, name, arguments)
        # The clear's R2 and the copy's R1 are not count registers.
        self.again(proof, calls, "clear", {R0: -24, R2: -12})
        self.again(proof, calls, "copy", {R0: -24, R1: -12}, count=4)

    def test_ranges_must_stay_in_allocated_local_words(self):
        # 17 bytes from sp in a 16-byte frame reach the saved r4 by one byte; 16 do not.
        self.refused(r"^buffer callee 0x03005E78: buffer access is unaligned or outside allocated local words$",
                     owner(clear(count="movs r1, #17") + "\nmovs r2, #0"))
        self.walk(owner(clear(count="movs r1, #16") + "\nmovs r2, #0"))
        self.refused(r"^buffer callee 0x03005EE8: buffer access is unaligned or outside allocated local words$",
                     owner(copy("ldr r0, =0x02000000", "add r1, sp, #8", count="movs r2, #9") +
                           "\nmovs r1, #0\nmovs r3, #0"))
        self.walk(owner(copy("ldr r0, =0x02000000", "add r1, sp, #8", count="movs r2, #8") +
                        "\nmovs r1, #0\nmovs r3, #0"))
        self.refused(r"^buffer callee 0x03005EE8: buffer access is unaligned or outside allocated local words$",
                     owner(copy("add r0, sp, #4", "ldr r1, =0x02000000", count="movs r2, #13") +
                           "\nmovs r1, #0\nmovs r3, #0"))
        # Every pointer the routine is handed is checked, not only its ranges: an R3 alias at the saved r4.
        proof, calls = self.captured()
        with self.assertRaisesRegex(ValueError, "^buffer callee 0x03005E78: buffer access is unaligned or outside "
                                                "allocated local words$"):
            self.again(proof, calls, "clear", {R0: -24, R3: -8})
        self.again(proof, calls, "clear", {R0: -24, R3: -12})

    def test_pointer_words_and_return_words_are_never_covered(self):
        proof, calls = self.captured()
        stack = calls["clear"]["stack"]
        self.assertEqual([word[2] for word in stack], [True] * 4 + [False] * 2)
        for name in ("clear", "copy"):
            with self.subTest(name=name):
                with self.assertRaisesRegex(ValueError, "destination overlaps a pointer-bearing or return-carrying word"):
                    self.again(proof, calls, name, {R0: -24}, count=16, protected=frozenset({-12}))
                # A return-carrying local word (the walk marks one when a local word holds a return address).
                marked = list(stack)
                marked[3] = (True,) + tuple(marked[3][1:])
                with self.assertRaisesRegex(ValueError, "destination overlaps a pointer-bearing or return-carrying word"):
                    self.again(proof, calls, name, {R0: -24}, count=13, stack=marked)
                # The same ranges one byte short pass.
                self.again(proof, calls, name, {R0: -24}, count=12, protected=frozenset({-12}))
                self.again(proof, calls, name, {R0: -24}, count=12, stack=marked)
        with self.assertRaisesRegex(ValueError, "source overlaps a pointer-bearing word"):
            self.again(proof, calls, "copy", {R1: -24}, count=9, protected=frozenset({-16}))
        self.again(proof, calls, "copy", {R1: -24}, count=8, protected=frozenset({-16}))
        # A source may cover a return-carrying word (it is only read).
        marked = list(stack)
        marked[0] = (True,) + tuple(marked[0][1:])
        self.again(proof, calls, "copy", {R1: -24}, count=8, stack=marked)

    def test_local_source_and_destination_must_be_disjoint(self):
        self.refused(r"buffer callee 0x03005EE8: image routine source and destination overlap",
                     owner(copy("mov r0, sp", "add r1, sp, #4") + "\nmovs r1, #0\nmovs r3, #0"))

    def test_changed_routine_bytes_are_refused(self):
        changed = IMAGE.replace("0x2903, 0xd90a".replace(", ", "\n    .hword "),
                                "0x2904, 0xd90a".replace(", ", "\n    .hword "))
        self.assertNotEqual(changed, IMAGE)
        self.refused(r"buffer callee 0x03005E78: mapped image routine differs from the pinned routine",
                     owner(clear() + "\nmovs r2, #0"), image_text=changed)

    def test_the_fill_is_walked_and_refused_as_before(self):
        body = (f"ldr r3, =0x{TABLE:08X}\nldr r3, [r3, #8]\nmov r0, sp\nmovs r1, #8\nmovs r2, #0\n"
                f"bl 0x{VIA3:08X}\nmovs r3, #0")
        self.refused(r"buffer callee 0x03005EAC: unsupported buffer pointer use or escape", owner(body))

    def test_a_call_without_a_local_destination_is_an_ordinary_call(self):
        proof = self.walk(owner(clear(destination="ldr r0, =0x02000000") + "\nmovs r2, #0"))
        self.assertEqual(self.records(proof), [])

    def test_word_and_callee_frame_contexts_are_refused(self):
        proof, calls = self.captured()
        excluded = "^buffer callee 0x03005E78: image summary excludes word-provenance, callee-frame and other summary contexts$"
        for name, value in (("word_provenance", True), ("callee_frames", True), ("single_word_stores", True),
                            ("exact_alias_state_budget", 4), ("bios_fill_proof", object()),
                            ("discarded_exit_scratch", object()), ("stack_arguments", False)):
            with self.subTest(name=name):
                with patch.object(proof, name, value):
                    with self.assertRaisesRegex(ValueError, excluded):
                        self.again(proof, calls, "clear", {R0: -24})
        with patch.object(proof, "forwarded_stack_arguments", True), patch.object(proof, "default_forwarding", False):
            with self.assertRaisesRegex(ValueError, excluded):
                self.again(proof, calls, "clear", {R0: -24})
        with self.assertRaisesRegex(ValueError, excluded):
            self.again(proof, calls, "clear", {R0: -24}, words={-24: ("constant", 0)})
        # The summaries must be this proof's own.
        other = image.ImageSummaries(proof.rom)
        with self.assertRaisesRegex(ValueError, excluded):
            other.call(proof, CLEAR, {R0: -24}, calls["clear"]["stack"], {}, frozenset(), constants={R1: 8},
                       site=calls["clear"]["site"], words={})
        self.assertEqual(other.observations, {})
        # The division leaf retry's runtime summaries are the one summary context allowed beside it.
        sentinel = object()
        with patch.object(proof, "runtime_summaries", sentinel):
            with self.assertRaisesRegex(ValueError, excluded):
                self.again(proof, calls, "clear", {R0: -24})
            with patch("signed_remainder_leaf_profile.is_summaries", lambda value: value is sentinel):
                result = self.again(proof, calls, "clear", {R0: -24})
        self.assertEqual(result, {R2: -16})
        with self.assertRaisesRegex(ValueError, "^buffer callee 0x03005E78: image summary requires an actual call site$"):
            self.again(proof, calls, "clear", {R0: -24}, site=None)

    def test_released_forwarded_words_are_handed_back_unchanged(self):
        proof, calls = self.captured()
        key = match.FORWARD_STALE_BASE - 32           # a released word 32 bytes below the entry SP
        self.assertEqual(match.stale_words({key: -24}), {-32: key})
        self.assertTrue(proof.default_forwarding)
        result = self.again(proof, calls, "clear", {R0: -24, key: -20})
        self.assertEqual(dict(result), {R2: -16, key: -20})
        # A proof without the default forwarding (and so without forwarded stack arguments, which the context
        # check refuses first) never hands a released word on.
        with patch.object(proof, "default_forwarding", False), patch.object(proof, "forwarded_stack_arguments", False):
            with self.assertRaisesRegex(ValueError, "released forwarded words reach only the default forwarding "
                                                    "proofs"):
                self.again(proof, calls, "clear", {R0: -24, key: -20})
        with patch.object(image, "stack_plain", lambda body, address: False):
            with self.assertRaisesRegex(ValueError, "image routine must use SP only by PUSH and POP beside released "
                                                    "forwarded words"):
                self.again(proof, calls, "copy", {R0: -24, key: -20})
            # Without released words the routine's stack use is the run's own business.
            self.again(proof, calls, "copy", {R0: -24})

    def test_an_aborted_inspection_leaves_no_summary(self):
        proof, calls = self.captured()
        saved = proof._snapshot_ledgers()
        observations, contracts = dict(proof.image_summaries.observations), dict(proof.image_summaries.contracts)
        self.assertEqual(proof._premised_since(saved), [])
        self.again(proof, calls, "clear", {R0: -24}, count=4)
        self.assertEqual(len(proof.image_summaries.observations), len(observations) + 1)
        self.assertEqual(proof._premised_since(saved), ["image_summaries"])
        proof._restore_ledgers(saved)
        self.assertEqual((proof.image_summaries.observations, proof.image_summaries.contracts),
                         (observations, contracts))
        self.assertEqual(proof._premised_since(saved), [])

    def test_the_fingerprint_binds_the_summary(self):
        proof, calls = self.captured()
        before = proof.fingerprint()
        self.again(proof, calls, "clear", {R0: -24}, count=4)
        self.assertNotEqual(proof.fingerprint(), before)
        # Without a summarised call the fingerprint is the one the proof had before the rule.
        external = owner(clear(destination="ldr r0, =0x02000000") + "\nmovs r2, #0")
        with_rule = self.walk(external).fingerprint()
        with patch.object(image.POLICY, "enabled", False):
            self.assertEqual(self.walk(external).fingerprint(), with_rule)

    def test_the_policy_restores_the_walk(self):
        with patch.object(image.POLICY, "enabled", False):
            self.refused(r"buffer callee 0x03005E78: unsupported buffer pointer use or escape",
                         owner(clear() + "\nmovs r2, #0"))
        # Without a copy-helper index the proof has no summaries, and the walk refuses as before.
        self.build(owner(clear() + "\nmovs r2, #0"))
        proof = self.proof(index=None)
        self.assertIsNone(proof.image_summaries)

    def test_only_the_exact_plain_and_function_literal_proofs_take_summaries(self):
        self.build(owner(clear() + "\nmovs r2, #0"))
        rom, mapping = bytes(self.rom), json.dumps(self.entries).encode()

        class Derived(match.BufferCallProof):
            pass
        with self.assertRaisesRegex(ValueError, "copy summaries require"):
            Derived(rom, mapping, stack_arguments=True, copy_helper_index=b"")
        self.assertIsNotNone(match.FunctionBufferCallProof(rom, mapping, stack_arguments=True,
                                                           copy_helper_index=b"").image_summaries)

    # The alias requirement: every frame address the routine leaves is tracked ---------------------------

    def test_a_store_through_the_clear_s_r2_is_checked(self):
        # R2 = sp+16 after clearing [sp, sp+16): the saved r4.  A store there must be refused; a store one
        # word lower (sp+12, a local word) passes, so the offset is exact.
        self.refused(r"^stack-alias store overlaps a saved register or return-address word$",
                     owner(clear() + "\nmovs r1, #0\nstr r1, [r2]\nmovs r2, #0"))
        self.walk(owner(clear() + "\nmovs r1, #0\nsubs r2, #4\nstr r1, [r2]\nmovs r2, #0"))

    def test_stores_through_the_copy_s_r1_and_r3_are_checked(self):
        # copy(sp, external, 16): R3 = sp+16; copy(external, sp, 16): R1 = sp+16 -- the saved r4 either way.
        self.refused(r"^stack-alias store overlaps a saved register or return-address word$",
                     owner(copy("mov r0, sp", "ldr r1, =0x02000000", count="movs r2, #16") +
                           "\nmovs r1, #0\nstr r1, [r3]\nmovs r3, #0"))
        self.refused(r"^stack-alias store overlaps a saved register or return-address word$",
                     owner(copy("ldr r0, =0x02000000", "mov r1, sp", count="movs r2, #16") +
                           "\nmovs r0, #0\nstr r0, [r1]\nmovs r1, #0\nmovs r3, #0"))
        self.walk(owner(copy("mov r0, sp", "ldr r1, =0x02000000", count="movs r2, #16") +
                        "\nmovs r1, #0\nsubs r3, #4\nstr r1, [r3]\nmovs r3, #0"))
        self.walk(owner(copy("ldr r0, =0x02000000", "mov r1, sp", count="movs r2, #16") +
                        "\nmovs r0, #0\nsubs r1, #4\nstr r0, [r1]\nmovs r1, #0\nmovs r3, #0"))

    def test_the_clear_keeps_an_r3_alias(self):
        # clear never touches r3: a frame address there before the call is still one after it.
        self.refused(r"^stack-alias store overlaps a saved register or return-address word$", owner("mov r3, sp\n" + clear(count="movs r1, #8") +
                                    "\nmovs r1, #0\nstr r1, [r3, #16]\nmovs r2, #0\nmovs r3, #0"))
        proof = self.walk(owner("mov r3, sp\n" + clear(count="movs r1, #8") +
                                "\nmovs r1, #0\nstr r1, [r3, #12]\nmovs r2, #0\nmovs r3, #0"))
        record, = self.records(proof)
        self.assertEqual(record["kept"], [[3, -24]])
        self.assertIn("keeps r3=sp+0", proof.image_summaries.lines()[0])

    def test_an_r2_returned_past_the_buffer_reaches_the_next_call(self):
        # The 080B41CC shape: after clearing [sp, sp+16), R2 = sp+16 points at the saved r4 and is still live
        # at the next call, which receives it as a pointer outside the local words (080B41CC's call of
        # 080C8240 in the ROM).  Cleared 12 bytes, R2 = sp+12 is a local word and the call is admitted; R2
        # killed first, the call receives nothing.
        self.refused(r"^buffer access is unaligned or outside allocated local words$",
                     owner(clear() + "\nmovs r0, #0\nbl leaf\nmovs r2, #0"))
        self.walk(owner(clear(count="movs r1, #12") + "\nmovs r0, #0\nbl leaf\nmovs r2, #0"))
        self.walk(owner(clear() + "\nmovs r2, #0\nmovs r0, #0\nbl leaf"))

    def test_the_copy_keeps_an_r12_alias(self):
        body = ("mov r0, sp\nmov r12, r0\n" + copy("mov r0, sp", "ldr r1, =0x02000000", count="movs r2, #4") +
                "\nmovs r1, #0\nmovs r3, #0\nmov r3, r12\n")
        self.refused(STORE_REFUSAL, owner(body + "movs r1, #0\nstr r1, [r3, #16]\nmovs r3, #0\nmov r12, r3"))
        proof = self.walk(owner(body + "movs r1, #0\nstr r1, [r3, #12]\nmovs r3, #0\nmov r12, r3"))
        record, = self.records(proof)
        self.assertEqual((record["kept"], record["returned"]), ([[12, -24]], [[3, -20]]))

    def test_the_clear_keeps_an_r12_alias(self):
        body = "mov r0, sp\nmov r12, r0\n" + clear(count="movs r1, #8") + "\nmovs r2, #0\nmov r3, r12\n"
        self.refused(STORE_REFUSAL, owner(body + "movs r1, #0\nstr r1, [r3, #16]\nmovs r3, #0\nmov r12, r3"))
        proof = self.walk(owner(body + "movs r1, #0\nstr r1, [r3, #12]\nmovs r3, #0\nmov r12, r3"))
        record, = self.records(proof)
        self.assertEqual(record["kept"], [[12, -24]])


@unittest.skipUnless(TOOLS, "ARM binutils required")
class BoundaryTests(unittest.TestCase):
    """Exact boundaries of the caller checks and of the table fact's revisits (from the independent review)."""
    setUp = WalkTests.setUp
    build = WalkTests.build
    rebuild = WalkTests.rebuild
    proof = WalkTests.proof
    walk = WalkTests.walk
    walk_built = WalkTests.walk_built
    refused = WalkTests.refused
    sites = WalkTests.sites
    records = WalkTests.records
    captured = WalkTests.captured
    again = WalkTests.again

    def test_a_range_starting_in_the_last_byte_of_a_pointer_word_refuses(self):
        proof, calls = self.captured()
        for name in ("clear", "copy"):
            with self.subTest(name=name):
                with self.assertRaisesRegex(ValueError, "destination overlaps a pointer-bearing"):
                    self.again(proof, calls, name, {R0: -21}, count=4, protected=frozenset({-24}))
                self.assertEqual(dict(self.again(proof, calls, name, {R0: -20}, count=4,
                                                 protected=frozenset({-24}))),
                                 {R2: -16} if name == "clear" else {R3: -16})
        with self.assertRaisesRegex(ValueError, "source overlaps a pointer-bearing word"):
            self.again(proof, calls, "copy", {R1: -21}, count=4, protected=frozenset({-24}))
        self.assertEqual(dict(self.again(proof, calls, "copy", {R1: -20}, count=4, protected=frozenset({-24}))),
                         {R1: -16})

    def test_a_return_carrying_first_word_is_never_written(self):
        proof, calls = self.captured()
        marked = list(calls["clear"]["stack"])
        marked[0] = (True,) + tuple(marked[0][1:])
        for name in ("clear", "copy"):
            with self.subTest(name=name):
                with self.assertRaisesRegex(ValueError, "destination overlaps a pointer-bearing or return-carrying"):
                    self.again(proof, calls, name, {R0: -24}, count=1, stack=marked)
                self.again(proof, calls, name, {R0: -20}, count=4, stack=marked)

    def test_one_byte_overlaps_refuse_and_adjacent_ranges_pass(self):
        proof, calls = self.captured()
        for destination, source in ((-24, -17), (-17, -24)):
            with self.subTest(destination=destination, source=source):
                with self.assertRaisesRegex(ValueError, "image routine source and destination overlap"):
                    self.again(proof, calls, "copy", {R0: destination, R1: source}, count=8)
        self.assertEqual(dict(self.again(proof, calls, "copy", {R0: -24, R1: -16}, count=8)), {R1: -8, R3: -16})
        self.assertEqual(dict(self.again(proof, calls, "copy", {R0: -16, R1: -24}, count=8)), {R1: -16, R3: -8})

    def test_an_entry_alias_in_an_overwritten_register_is_replaced_not_kept(self):
        proof, calls = self.captured()
        # The clear writes R2 = dst before any read: an R2 alias at the call is not handed back.
        self.assertEqual(dict(self.again(proof, calls, "clear", {R0: -24, R2: -12}, count=8)), {R2: -16})
        # The copy writes R3 = dst before any read.
        self.assertEqual(dict(self.again(proof, calls, "copy", {R1: -24, R3: -12}, count=8)), {R1: -16})
        self.assertEqual(dict(self.again(proof, calls, "copy", {R0: -24, R3: -12}, count=8)), {R3: -16})
        record = [r for r in proof.image_summaries.observations.values()
                  if r["routine"] == "copy" and r["source"] == -24 and r["count"] == 8 and r["destination"] is None]
        self.assertEqual(record[-1]["dropped"], [[3, -12]])

    def test_every_offset_and_count_returns_the_exact_end(self):
        proof, calls = self.captured()
        for start in range(-24, -8):
            for count in range(1, -8 - start + 2):
                fits = start + count <= -8
                for name, register, key in (("clear", R0, R2), ("copy", R0, R3), ("copy", R1, R1)):
                    with self.subTest(name=name, start=start, count=count, register=register):
                        if fits:
                            self.assertEqual(dict(self.again(proof, calls, name, {register: start}, count=count)),
                                             {key: start + count})
                        else:
                            with self.assertRaisesRegex(ValueError, "outside allocated local words"):
                                self.again(proof, calls, name, {register: start}, count=count)

    LOOP = (f"ldr r4, =0x{TABLE:08X}\n"
            f"1: ldr r2, [r4]\nmov r0, sp\nmovs r1, #8\nbl 0x{VIA2:08X}\nmovs r2, #0\n"
            "bl leaf\ncmp r0, #0\nbne 1b")

    def test_a_crossing_that_reaches_the_load_only_round_a_loop_is_checked(self):
        # On the first visit of the loop head R4's table address has crossed nothing; the back edge brings the
        # clear's and the leaf's crossings.  The join must grow the fact and the walk revisit, so the leaf is
        # walked with R4 watched: one that writes R4 is refused, one that does not is named on the line.
        proof = self.walk(owner(self.LOOP))
        line = call_via.lines(proof)[0]
        self.assertRegex(line, rf"crossed .*->0x{self.symbols['leaf']:08X}:r4")
        self.assertRegex(line, r"crossed .*->0x03005E78:r4")
        with self.assertRaisesRegex(ValueError, r"R4 does not hold its value at the return"):
            self.walk(owner(self.LOOP), leaf="movs r4, #0")

    # The same, with a clear before the loop, so LR, R0-R3 and the frame are in the same state at the loop head
    # on its first visit and on the back edge: only the table address's crossings grow there.
    ONLY_CROSSINGS = (f"ldr r4, =0x{TABLE:08X}\n"
                      f"ldr r2, [r4]\nmov r0, sp\nmovs r1, #8\nbl 0x{VIA2:08X}\nmovs r2, #0\n"
                      f"1: ldr r2, [r4]\nmov r0, sp\nmovs r1, #8\nbl 0x{VIA2:08X}\nmovs r2, #0\n"
                      "bl leaf\nmovs r2, #0\ncmp r0, #0\nbne 1b")

    def test_a_join_that_grows_only_the_crossings_is_revisited(self):
        proof = self.walk(owner(self.ONLY_CROSSINGS))
        loop_site = self.sites(VIA2)[1]
        line = next(text for text in call_via.lines(proof) if f"0x{loop_site:08X} in" in text)
        self.assertRegex(line, rf"crossed .*->0x{self.symbols['leaf']:08X}:r4")
        with self.assertRaisesRegex(ValueError, r"R4 does not hold its value at the return"):
            self.walk(owner(self.ONLY_CROSSINGS), leaf="movs r4, #0")


@unittest.skipUnless(TOOLS, "ARM binutils required")
class TableScopeTests(unittest.TestCase):
    """A table address only for the image's three routine entries as its table names them."""
    setUp = WalkTests.setUp
    build = WalkTests.build
    rebuild = WalkTests.rebuild
    proof = WalkTests.proof
    walk = WalkTests.walk
    walk_built = WalkTests.walk_built
    records = WalkTests.records

    STRAY = ".balign 4\n.global stray\nstray:\n    .word 0x03005EE9\n    .word 0x0300DEE9\n    .word 0x03005E91\n"

    def stray(self):
        self.build(owner(clear() + "\nmovs r2, #0"), after_owner=self.STRAY)
        proof = self.proof()
        stray = self.symbols["stray"]
        # The words are where the fixture put them, outside every indexed span, and an exact routine entry
        # there is a table word, so a None below is the word's value, not its location.
        self.assertEqual([int.from_bytes(self.rom[stray - BASE + 4 * i:stray - BASE + 4 * i + 4], "little")
                          for i in range(3)], [0x03005EE9, 0x0300DEE9, 0x03005E91])
        self.assertTrue(all(call_via.function_of(proof, stray + 4 * i) is None for i in range(3)))
        self.assertEqual(call_via.table_word(proof, stray), 0x03005EE9)
        self.assertEqual(call_via.table_word(proof, TABLE), 0x03005E79)
        return proof, stray

    def test_a_word_naming_an_address_inside_a_routine_is_not_a_table_word(self):
        proof, stray = self.stray()
        self.assertIsNone(call_via.table_word(proof, stray + 8), "0x03005E91 is inside the clear, not a routine")

    def test_a_mirror_word_outside_the_table_is_not_a_table_word(self):
        proof, stray = self.stray()
        self.assertIsNone(call_via.table_word(proof, stray + 4), "0x0300DEE9 is a mirror, not the table's word")

    def test_a_non_table_word_held_across_a_call_does_not_resolve(self):
        # strict_known forgets r4 at the leaf call; only a TableAddress fact on `stray` could resolve the thunk.
        body = (f"ldr r4, =stray\nbl leaf\nldr r3, [r4]\nmov r0, sp\nldr r1, =0x02000000\nmovs r2, #8\n"
                f"bl 0x{VIA3:08X}\nmovs r3, #0")
        self.build(owner(body), after_owner=".balign 4\n.global stray\nstray:\n    .word 0x0300DEE9\n")
        self.assertIsNone(call_via.function_of(self.proof(), self.symbols["stray"]))
        with self.assertRaisesRegex(ValueError, "non-leaf indirect control flow requires linked CFG verification"):
            self.walk_built()

    def test_a_table_word_needs_the_derived_image_and_an_exact_proof(self):
        self.build(owner(clear() + "\nmovs r2, #0"))
        self.assertEqual(call_via.table_word(self.proof(), TABLE), CLEAR + 1)
        # The cartridge entry branch no longer reaches the reset code: no derived image, no table word.
        self.rom[0:4] = struct.pack("<I", 0xEA00002F)
        with self.assertRaises(ValueError):
            iwram.derive(bytes(self.rom), self.entries)
        self.assertIsNone(call_via.table_word(self.proof(), TABLE))

    def test_the_pool_rule_makes_a_fact_only_of_a_table_word(self):
        # extra_constant itself: a pool word naming the table is a table address; one naming a ROM word that is
        # not an image routine entry (here leaf + 1, an indexed function) is no fact at all.
        from capstone import Cs, CS_ARCH_ARM, CS_MODE_THUMB
        body = (f"ldr r4, =0x{TABLE:08X}\nldr r5, =rom_table\nbl leaf\nmovs r4, #0\nmovs r5, #0")
        self.build(owner(body), after_owner=".balign 4\n.global rom_table\nrom_table:\n    .word leaf + 1\n")
        proof = self.proof()
        data = bytes(self.rom[OWNER - BASE:self.symbols["owner_end"] - BASE])
        decoder = Cs(CS_ARCH_ARM, CS_MODE_THUMB)
        decoder.detail = True
        loads = [instruction for instruction in decoder.disasm(data, OWNER)
                 if instruction.mnemonic == "ldr" and instruction.op_str.startswith(("r4, [pc", "r5, [pc"))]
        self.assertEqual(len(loads), 2)
        table, other = (call_via.extra_constant(proof, load, data, OWNER, {}) for load in loads)
        self.assertIs(type(table), call_via.TableAddress)
        self.assertEqual(int(table), TABLE)
        self.assertEqual(len(table.origins), 1)
        self.assertIsNone(other)
        self.assertIsNone(call_via.table_word(proof, self.symbols["rom_table"]))


class RetailRomTests(unittest.TestCase):
    """On the approved ROM, exactly the image table's three words hold the image's routine entries."""

    def test_only_the_table_names_the_image_routines(self):
        selected = os.environ.get("FFTA_ROM")
        if not selected or not Path(selected).is_file():
            raise unittest.SkipTest("FFTA_ROM must reference the approved ROM")
        rom = Path(selected).read_bytes()
        if hashlib.sha256(rom).hexdigest() != "43fc8204c6dceee58828aebc7af0c72eb807e99f35ad641c8bb0a4fa8b6edc19":
            raise unittest.SkipTest("FFTA_ROM must reference the approved ROM")
        hits = []
        for value in call_via.IMAGE_ENTRIES:            # every occurrence, aligned or not
            needle, at = struct.pack("<I", value), rom.find(struct.pack("<I", value))
            while at != -1:
                hits.append(BASE + at)
                at = rom.find(needle, at + 1)
        hits.sort()
        self.assertEqual(hits, [0x0836D4B8, 0x0836D4BC, 0x0836D4C0])
        self.assertEqual([struct.unpack_from("<I", rom, address - BASE)[0] for address in hits],
                         [0x03005E79, 0x03005EE9, 0x03005EAD])
        # The pinned routine bytes are the image's, at the ROM offsets the boot copy maps.
        self.assertEqual(rom[0x08A38A2C - BASE:0x08A38A2C - BASE + 50], CLEAR_BODY)
        self.assertEqual(rom[0x08A38A9C - BASE:0x08A38A9C - BASE + 62], COPY_BODY)


class WiringTests(unittest.TestCase):
    def test_data_buffer_reports_accept_the_summary_line_and_replay_compares_it(self):
        import ast
        import data_buffer_profile as data_buffer
        import match_evidence as evidence
        self.assertIn(image.FIELD, data_buffer.FIELDS)
        tree = ast.parse((ROOT / "tools" / "iwram_image_summary_profile.py").read_text())
        written = [node.value for node in ast.walk(tree) if isinstance(node, ast.Constant) and
                   isinstance(node.value, str) and node.value.startswith("* ")]
        self.assertEqual(written, [image.FIELD])
        # A report check holds every line starting with BUFFER_LINES to the recomputed proof.
        self.assertTrue(image.FIELD.startswith(evidence.BUFFER_LINES))
        self.assertFalse(any(field != image.FIELD and (field.startswith(image.FIELD) or image.FIELD.startswith(field))
                             for field in data_buffer.FIELDS))

    def test_image_summaries_are_only_assigned_in_the_constructor(self):
        import ast
        found = []
        for path in sorted((ROOT / "tools").glob("*.py")):
            for function in ast.walk(ast.parse(path.read_text())):
                if isinstance(function, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    for node in ast.walk(function):
                        if isinstance(node, (ast.Assign, ast.AugAssign, ast.AnnAssign)):
                            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
                            found += [(path.name, function.name) for target in targets
                                      if isinstance(target, ast.Attribute) and target.attr == "image_summaries"]
        self.assertEqual(found, [("match.py", "__init__")])

    def test_frame_words_join_table_facts_as_registers_do(self):
        a = call_via.TableAddress(TABLE, {("pool", 1)})
        b = call_via.TableAddress(TABLE, {("pool", 2)}, {(3, 4, 5)})
        kind, joined = match.join_word(("constant", a), ("constant", b))
        self.assertEqual((kind, type(joined), joined.origins, joined.crossed),
                         ("constant", call_via.TableAddress, {("pool", 1), ("pool", 2)}, {(3, 4, 5)}))
        self.assertIsNone(match.join_word(("constant", a), ("constant", TABLE)))
        self.assertIsNone(match.join_word(("constant", TABLE), ("constant", a)))

    def test_the_ledger_is_a_premise_ledger_restored_with_the_others(self):
        self.assertEqual(match.LEDGER_KINDS["image_summaries"], "premise")
        self.assertIn("image_summaries", match.Ledgers._fields)


@unittest.skipUnless(TOOLS, "ARM binutils required")
class LinkRegisterTests(unittest.TestCase):
    """owner_switch_thunk_profile: r0 after a summarised image call is the link register."""

    def test_r0_after_a_summarised_call_is_the_link_register(self):
        import test_owner_switch_thunks as switch_fixture
        case = switch_fixture.AssembledProvenanceTests("test_clean_flows_are_admitted")
        case.setUp()
        self.addCleanup(case.doCleanups)
        clean = "movs r0, #0\nmovs r1, #0\nldr r3, [r4]\nbl via3\n"
        f = case.fixture(case1=clean + "adds r3, r0, #0\nmovs r0, #0\nmovs r1, #0\nbl via3")
        proof = case.walk(f)
        instructions, edges = proof.owner_switch.graph
        layout = [proof.owner_switch.record["switch"]]
        sites = {site: register for site, register in proof.owner_switch.record["thunks"]["sites"]}
        first, second = sorted(sites)          # case1's two `bl via3`
        # Without the mark r0 after the first thunk call is an unknown value; with it, the link register.
        owner_thunks.prove(f["data"], switch_fixture.A, instructions, edges, layout, sites)
        with self.assertRaisesRegex(ValueError, rf"thunk register may hold a code address of the owner at "
                                                rf"0x{second:08X} \(r3\)"):
            owner_thunks.prove(f["data"], switch_fixture.A, instructions, edges, layout, sites,
                               linked=frozenset({first}))
        # The provenance proof asks the image summaries for the sites.
        with patch.object(image, "sites", lambda proof: {first: "clear"}):
            with self.assertRaisesRegex(ValueError, r"thunk register may hold a code address"):
                case.walk(f)


if __name__ == "__main__":
    unittest.main()
