"""SP never moves down after a call: a callee's push of R4-R11 may have left a frame address in those words."""
import unittest

import test_dead_stack_registers as walks
import test_far_jumps as far

match = walks.match
OWNER = walks.OWNER
SAVER, SPILLER, HOLDER, READER = (0x08011000 + 0x1000 * n for n in range(4))
MOVED = "SP moves down after a call"
CALLEES = {
    SAVER: [0xB510, 0x2400, 0x2000, 0xBC10, 0xBC02, 0x4708],               # push {r4, lr}; r4 = r0 = 0; pop {r4}; return
    SPILLER: [0xB500, 0xB081, 0x9000, 0x2000, 0xB001, 0xBC02, 0x4708],     # str r0, [sp] in a word of its own
    # push {r4, lr}; r4 = r0; bl SAVER; sub sp, #8; ldr r0, [sp]; add sp, #8; r0 = 0; pop {r4}; return
    HOLDER: [0xB510, 0x1C04, SAVER, 0xB082, 0x9800, 0xB002, 0x2000, 0xBC10, 0xBC02, 0x4708],
    READER: [0xB082, 0x9800, 0xB002, 0x2000, 0x4770],                      # reads its own unwritten local
}
PUSHED = [0x466C, SAVER]                    # mov r4, sp; bl SAVER
DOWN, UP = 0xB082, 0xB002                   # sub sp, #8 / add sp, #8


def owner(*middle):
    """push {r4, lr}; sub sp, #0x10; middle; add sp, #0x10; pop {r4}; pop {r1}; bx r1"""
    return [0xB510, 0xB084, *middle, 0xB004, 0xBC10, 0xBC02, 0x4708]


def walk(code, buffer=True):
    rom, mapping = walks.build({**CALLEES, OWNER: code})
    proof = match.BufferCallProof(rom, mapping, stack_arguments=True, loop_replay=True, bios_wrappers=True,
                                  dead_registers=True, forward_slots=True) if buffer else None
    match.verify_leaf_instructions(walks.assemble(OWNER, code), OWNER, True, walks.calls_of(OWNER, code), buffer_proof=proof)
    return proof


class StackReallocationTests(unittest.TestCase):
    def refuses(self, code, message=MOVED, **options):
        with self.assertRaisesRegex(ValueError, message):
            walk(code, **options)

    def test_every_use_of_the_word_a_push_left(self):
        for what, use in (("returned", [0x9800, UP]), ("stored to a global", [0x9800, UP, 0x2102, 0x0609, 0x6008, 0x2000]),
                          ("written through", [0x9800, UP, 0x2100, 0x6141, 0x2000]),
                          ("passed on", [0x9800, SAVER, UP]), ("a stack argument", [SAVER, UP])):
            with self.subTest(what):
                self.refuses(owner(*PUSHED, DOWN, *use))

    def test_without_a_buffer_proof(self):
        self.refuses(owner(0x2000, SAVER, DOWN, 0x9800, UP), buffer=False)
        walk(owner(0x2000, SAVER), buffer=False)

    def test_in_a_walked_callee(self):
        self.refuses(owner(0x4668, HOLDER), "buffer callee 0x08013000: " + MOVED)                  # mov r0, sp

    def test_a_tracked_word_keeps_its_own_refusal(self):
        self.refuses(owner(0x4668, SPILLER, DOWN, 0x9800, UP), "the owner moves SP down after a callee released")

    def test_on_one_path_or_around_a_loop(self):
        # cmp r0, #0; beq over the call; bl SAVER; sub sp, #8; add sp, #8
        self.refuses(owner(0x2800, 0xD001, SAVER, DOWN, UP, 0x2000))
        # sub sp, #8; bl SAVER; add sp, #8; cmp r0, #0; beq back to the sub: the second pass allocates after the call
        self.refuses(owner(DOWN, SAVER, UP, 0x2800, 0xD0F9, 0x2000))

    def test_what_stays_admitted(self):
        walk(owner(DOWN, 0x9000, UP, *PUSHED, 0x2000))                                             # down before the call
        walk(owner(*PUSHED, 0xB403, 0xBC03, 0x2000))                                               # push writes its words
        # cmp r0, #0; beq to the sub; bl SAVER; b past it; sub sp, #8; add sp, #8: no path has both
        walk(owner(0x2800, 0xD002, SAVER, 0xE001, DOWN, UP, 0x2000))

    def test_a_large_allocation_after_a_call(self):
        # mov r4, sp; bl SAVER; ldr r2, =-512; add sp, r2; ldr r2, =512; add sp, r2: a frame built from literals.
        head = [0xB510, 0xB084, *PUSHED, 0x4A04, 0x4495, 0x4A04, 0x4495, 0x2000, 0xB004, 0xBC10, 0xBC02, 0x4708]
        self.assertEqual(len(walks.assemble(OWNER, head)), 28)      # the two literals are aligned
        self.refuses([*head, 0xFE00, 0xFFFF, 0x0200, 0x0000])

    def test_a_far_jump_is_not_a_call(self):
        # agbcc's BL inside a function goes to its target and calls nothing: sub sp, #8; add sp, #8 after it is admitted.
        far.walk(far.jump(tail=far.half(0xB082, 0xB002, 0xBC02, 0x4708)))

    def test_a_later_callee_that_reads_its_own_unwritten_word_is_still_admitted(self):
        # Known limit, stated in the README: nothing here moves the owner's SP.
        walk(owner(*PUSHED, 0x2000, READER))


if __name__ == "__main__":
    unittest.main()
