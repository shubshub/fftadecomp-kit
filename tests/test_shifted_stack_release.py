"""MOVS/LSLS/ADD SP releases a large fixed frame; nothing else about SP changes."""
import unittest

import test_dead_stack_registers as walks
import test_stack_alias_join_lifetime as fixtures

match = fixtures.match
BASE = fixtures.BASE
OWNER, CALLEE = walks.OWNER, 0x08011000


def release(value, register="r3"):
    """The agbcc sequence for ``value`` bytes: MOVS of the odd part, LSLS, ADD SP."""
    shift = (value & -value).bit_length() - 1
    while value >> shift < 128 and shift:         # agbcc keeps the byte's top bit set
        shift -= 1
    assert value >> shift <= 255, value
    return f"movs {register}, #{value >> shift}\nlsls {register}, {register}, #{shift}\nadd sp, {register}\n"


class ShiftedStackReleaseTests(unittest.TestCase):
    setUp = fixtures.StackAliasJoinLifetimeTests.setUp
    body = fixtures.StackAliasJoinLifetimeTests.body

    def frame(self, middle="", allocate=832, end=None, before_release=""):
        return (f"push {{lr}}\nldr r2, allocation\nadd sp, r2\n{middle}\n{before_release}" +
                (release(allocate) if end is None else end) +
                f"pop {{r1}}\nbx r1\n.balign 4\nallocation:\n.word -{allocate}\n")

    def verify(self, source):
        return match.verify_leaf_instructions(self.body(source), BASE, True)

    def releases(self, source):
        data = self.body(source)
        return [match.thumb_shifted_stack_release(ins, data, BASE)
                for ins in match.verify_leaf_instructions(data, BASE, True)
                if match.thumb_shifted_stack_release(ins, data, BASE) is not None]

    def test_every_low_register_and_the_sizes_agbcc_uses(self):
        for register in range(8):
            for size in (512, 832, 880, 1056, 4080):
                with self.subTest(register=register, size=size):
                    source = self.frame("str r0, [sp]\nldr r0, [sp]", size, release(size, f"r{register}"))
                    self.assertEqual(self.releases(source), [size // 4])

    def test_other_sequences_are_refused(self):
        exact = release(832)
        for what, end in (("no shift", "movs r3, #208\nadd sp, r3\n"),
                          ("another shifted register", exact.replace("lsls r3, r3", "lsls r3, r2")),
                          ("another destination", exact.replace("lsls r3, r3", "lsls r2, r3")),
                          ("another moved register", exact.replace("movs r3", "movs r2")),
                          ("another added register", exact.replace("add sp, r3", "add sp, r2")),
                          ("a right shift", exact.replace("lsls", "lsrs")),
                          ("an instruction between", exact.replace("add sp", "movs r2, #0\nadd sp")),
                          ("an addition between", exact.replace("add sp", "adds r3, #4\nadd sp")),
                          ("a high register", "movs r3, #208\nlsls r3, r3, #2\nmov r8, r3\nadd sp, r8\n"),
                          ("a high register with the low one's number", release(832, "r0").replace("add sp, r0", "add sp, r8")),
                          ("a value that is not a constant", "ldrb r3, [r0]\nlsls r3, r3, #2\nadd sp, r3\n")):
            with self.subTest(what), self.assertRaisesRegex(ValueError, "stack-pointer adjustment"):
                self.verify(self.frame(end=end))

    def test_only_a_bounded_aligned_displacement(self):
        for what, value in (("zero", "movs r3, #0\nlsls r3, r3, #2\n"), ("unaligned", "movs r3, #1\nlsls r3, r3, #1\n"),
                            ("too large", "movs r3, #255\nlsls r3, r3, #5\n")):
            with self.subTest(what), self.assertRaisesRegex(ValueError, "not a bounded aligned displacement"):
                self.verify(self.frame(end=value + "add sp, r3\n"))

    def test_the_release_is_checked_against_the_tracked_frame(self):
        with self.assertRaisesRegex(ValueError, "leaves the tracked frame"):
            self.verify(self.frame(end=release(1024)))
        with self.assertRaisesRegex(ValueError, "balance|outside the saved|indirect control flow"):
            self.verify(self.frame(end=release(816)))
        self.verify(self.frame(end=release(512) + release(320)))
        # The saved LR above the frame stays protected.
        with self.assertRaisesRegex(ValueError, "store overlaps a saved register or return-address word"):
            self.verify(self.frame("add r1, sp, #1020\nadds r1, #4\nstr r0, [r1]", 1024))

    def test_another_way_into_the_sequence_is_refused(self):
        for what, end in (("before the shift", release(832).replace("lsls", "inside:\nlsls")),
                          ("before the addition", release(832).replace("add sp", "inside:\nadd sp"))):
            with self.subTest(what), self.assertRaisesRegex(ValueError, "shifted stack release is bypassed"):
                self.verify(self.frame(end=end, before_release="movs r3, #104\ncmp r0, #0\nbeq inside\n"))
        self.verify(self.frame(end="start:\n" + release(832), before_release="cmp r0, #0\nbeq start\nmovs r0, #1\n"))

    def callee_walk(self, callee, setup):
        """The default buffer walk of an owner that gives ``callee`` its local (``setup``) and returns 0."""
        code = [0xB510, 0xB084, *setup, CALLEE, 0x2000, 0x2400, 0xB004, 0xBC10, 0xBC02, 0x4708]
        raw = self.body(callee)
        rom, mapping = walks.build({OWNER: code})
        rom = bytearray(rom)
        rom[CALLEE - match.ROM_BASE:CALLEE - match.ROM_BASE + len(raw)] = raw
        rows = match.json.loads(mapping) + [dict(rom=f"0x{CALLEE:08X}", end=f"0x{CALLEE + len(raw):08X}", mode="thumb", instrs=0)]
        proof = match.BufferCallProof(bytes(rom), match.json.dumps(rows).encode(), stack_arguments=True, loop_replay=True,
                                      bios_wrappers=True, dead_registers=True, forward_slots=True)
        match.verify_leaf_instructions(walks.assemble(OWNER, code), OWNER, True, walks.calls_of(OWNER, code), buffer_proof=proof)
        return proof

    # push {r4, lr}; a frame of 832 bytes; r4 = the r0 it was given, or 0; store through it; release; return 0
    CALLEE_BODY = ("push {{r4, lr}}\nldr r2, allocation\nadd sp, r2\n{first}\n" + release(832) +
                   "pop {{r4}}\npop {{r1}}\nbx r1\n.balign 4\nallocation:\n.word -832\n")

    def test_in_a_walked_callee(self):
        body = self.CALLEE_BODY.format(first="movs r4, #0\nstr r4, [r0, #12]\nmovs r0, #0")
        self.assertIn(CALLEE, self.callee_walk(body, [0x4668]).dependencies)                    # mov r0, sp
        # The owner's frame is still the callee's limit: sp+16 is the owner's saved r4.
        with self.assertRaisesRegex(ValueError, "outside allocated local words"):
            self.callee_walk(body.replace("#12", "#16"), [0x4668])
        # A pointer kept in the large frame is a released word once that frame is gone.
        kept = self.CALLEE_BODY.format(first="str r0, [sp, #1000]\nmovs r0, #0".replace("1000", "820"))
        proof = self.callee_walk(kept, [0x4668])
        self.assertTrue(proof.forward_callee_releases)

    def test_in_the_callee_saved_watch(self):
        # r4 = sp across the call: the watch walks the callee, whose large frame must balance for r4 to be restored.
        body = self.CALLEE_BODY.format(first="movs r4, #0\nmovs r0, #0")
        self.callee_walk(body, [0x466C])                                                        # mov r4, sp
        with self.assertRaisesRegex(ValueError, "callee 0x08011000: a branch at 0x[0-9A-F]+ targets a frame address"):
            self.callee_walk(body.replace("movs r3, #208", "movs r3, #204"), [0x466C])


if __name__ == "__main__":
    unittest.main()
