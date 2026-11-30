"""Reserved forwarded words: a forwarder that also forms its own frame addresses (no ROM, compiler or game C).

forwarded_slot_profile.RESERVED_RECHECK: a callee with non-immediate SP uses may store a forwarded slot,
or re-cover a released word, when its core walk, re-run with the word reserved, reaches the word through
none of its own frame addresses (match.BufferCallProof.check_reserved_words).
"""
from pathlib import Path
import argparse
import json
import os
import sys
import tempfile
import unittest
import unittest.mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_dead_stack_registers as base
import test_default_forwarded_slots as fwd
import match
import forwarded_slot_profile as forwarded
import match_evidence as evidence
import test_dma_fill as dma_tests

OWNER, FWD, LEAF, OTHER = fwd.OWNER, fwd.FWD, fwd.LEAF, fwd.OTHER
R0, R2 = base.R0, base.R2
D, E = OTHER + 0x200, OTHER + 0x400

# Thumb halfwords.
PUSH_LR, SUB4, SUB8, ADD4, ADD8, POP_R0, BX_R0, BX_LR = 0xb500, 0xb081, 0xb082, 0xb001, 0xb002, 0xbc01, 0x4700, 0x4770
STR_R1_SP0, STR_R1_SP4, STR_R2_SP0 = 0x9100, 0x9101, 0x9200
MOV_R0_SP, MOV_R1_SP, MOV_R2_SP = 0x4668, 0x4669, 0x466a
ADD_R2_SP4 = 0xaa01                     # add r2, sp, #4
LDR_R2_R2 = 0x6812                      # ldr r2, [r2, #0]
LDR_R3_R2 = 0x6813                      # ldr r3, [r2, #0]
LDR_R3_R0 = 0x6803                      # ldr r3, [r0, #0]
LDR_R2_R1 = 0x680a                      # ldr r2, [r1, #0]
LDR_R0_R1 = 0x6808                      # ldr r0, [r1, #0]
LDR_R1_SP0 = 0x9900                     # ldr r1, [sp, #0]
LDRH_R2_R2_2, LDRH_R2_R2_4 = 0x8852, 0x8892     # ldrh r2, [r2, #2] / [r2, #4]
LDRB_R2_R2_3 = 0x78d2                   # ldrb r2, [r2, #3]
STRH_R0_R2_2 = 0x8050                   # strh r0, [r2, #2]
STMIA_R2_R3, LDMIA_R2_R3 = 0xc208, 0xca08       # stmia r2!, {r3} / ldmia r2!, {r3}
LDMIA_R2_R0_R3 = 0xca09                 # ldmia r2!, {r0, r3}
MOVS_R0_0, MOVS_R1_0, MOVS_R2_0, MOVS_R3_0 = 0x2000, 0x2100, 0x2200, 0x2300

REACHABLE = "core walk re-run with reserved forwarded words refused: "
SYNTACTIC = "forwarded buffer pointer slot needs a callee with only immediate SP uses"
RE_COVERED = "released forwarded pointer word is re-covered by a callee with non-immediate SP uses"


def forwarder(middle, frame=SUB4, release=ADD4, store=STR_R1_SP0, after=()):
    """FWD(r0, r1): push {lr}; sub sp; str r1,[sp,#k] (the slot); <middle>; bl LEAF; <after>; add sp; pop {r0}; bx r0"""
    return [PUSH_LR, frame, store, *middle, LEAF, *after, release, POP_R0, BX_R0]


def reach(width, position, what):
    """The refusal, through any number of walked callees between the forwarder and the access."""
    return REACHABLE + "(buffer callee 0x[0-9A-F]{8}: )*" + \
        f"{what} reaches a reserved forwarded pointer word \\({width} bytes at entry_SP-0x{-position:X}\\)$"


def walk(fwd_code, extra=None, after=()):
    code = fwd.bodies(fwd=fwd_code, after=after)
    code.update(extra or {})
    return fwd.walk(code)


SLOT_8 = {(FWD, FWD + 4, -8, -8)}       # FWD's store at FWD+4 of the owner's entry_SP-8 into its entry_SP-8
NESTED = "an access through the forwarder's own frame address"


def counted_reader(words):
    """D(r2 = the forwarder's mov r2, sp): movs r3,#0; L: ldr r0,[r2]; adds r2,#4; adds r3,#1; cmp r3,#N; bne L;
    movs r0,#0; movs r2,#0; bx lr - reads N words in a counted loop (cmp, not subs, sets the replay's flags)."""
    return [0x2300, 0x6810, 0x3204, 0x3301, 0x2b00 | words, 0xd1fa, 0x2000, 0x2200, BX_LR]


class AdmittedTests(unittest.TestCase):
    def test_an_own_address_passed_to_a_callee_that_never_uses_it(self):
        # 080D8C58's shape: mov r2, sp (the address of the slot word itself) goes to LEAF in R2; LEAF never reads R2.
        proof = walk(forwarder([MOV_R2_SP], after=(MOVS_R2_0,)))
        self.assertEqual(proof.forward_slot_records, SLOT_8)
        self.assertEqual(proof.forward_reserved_records, {(FWD, (-8,))})
        (line,) = [line for line in forwarded.lines(proof) if line.startswith(forwarded.SLOTS_FIELD)]
        self.assertTrue(line.endswith("; words entry_SP-0x8 of 0x08011000 checked against its own frame addresses"),
                        line)
        self.assertEqual(json.loads(forwarded.fingerprint_payload(proof))["reserved"], [[FWD, [-8]]])

    def test_a_forwarder_with_only_immediate_sp_uses_reserves_nothing(self):
        # The plain forwarder: no re-run, no record, and the report line and payload are as before the rule.
        proof = walk(fwd.FWD_CODE)
        self.assertEqual((proof.forward_slot_records, proof.forward_reserved_records), (SLOT_8, set()))
        self.assertNotIn("checked against its own frame addresses", "".join(forwarded.lines(proof)))
        self.assertNotIn("reserved", json.loads(forwarded.fingerprint_payload(proof)))

    def test_a_sub_word_read_of_another_local(self):
        # 0803CEF8's shape: mov r2, sp; ldrh r2, [r2, #4] reads the local beside the slot (entry_SP-0x8), the
        # slot being entry_SP-0xC.
        proof = walk(forwarder([MOV_R2_SP, LDRH_R2_R2_4], frame=SUB8, release=ADD8))
        self.assertEqual(proof.forward_slot_records, {(FWD, FWD + 4, -12, -8)})
        self.assertEqual(proof.forward_reserved_records, {(FWD, (-12,))})

    def test_a_callee_given_another_own_word_through_a_stack_argument(self):
        # 12-byte frame: the slot is [sp,#0] (entry_SP-0x10, D's fifth argument); add r2, sp, #8 (entry_SP-0x8)
        # is written to [sp,#4] (D's sixth), and D reads through it the word that is not reserved.
        reader = [0x9901, LDR_R0_R1, MOVS_R1_0, BX_LR]          # ldr r1, [sp, #4]; ldr r0, [r1]; movs r1, #0; bx lr
        fwd_code = [PUSH_LR, 0xb083, STR_R1_SP0, 0xaa02, 0x9201, MOVS_R2_0, D, 0xb003, POP_R0, BX_R0]
        proof = walk(fwd_code, {D: reader})
        self.assertEqual(proof.forward_slot_records, {(FWD, FWD + 4, -16, -8)})

    def test_a_replayed_loop_beside_the_slot(self):
        # 8-byte frame, slot [sp,#4] (entry_SP-0x8); D reads one word from mov r2, sp (entry_SP-0xC) in a counted
        # loop, a bounded loop replay that never reaches the slot.
        proof = walk(forwarder([MOV_R2_SP, D, MOVS_R2_0], frame=SUB8, release=ADD8, store=STR_R1_SP4),
                     {D: counted_reader(1)})
        self.assertEqual(proof.forward_reserved_records, {(FWD, (-8,))})

    def test_a_nested_callee_reading_its_own_frame_at_the_reserved_offset(self):
        # D gets FWD's own address in R2 and never uses it, but passes its OWN entry_SP-0x8 to E, which reads it:
        # that word is D's, not FWD's reserved entry_SP-0x8, so it does not refuse.
        d_code = [PUSH_LR, SUB4, MOV_R0_SP, E, ADD4, POP_R0, BX_R0]
        e_code = [LDR_R3_R0, MOVS_R0_0, BX_LR]
        proof = walk(forwarder([MOV_R2_SP, D, MOVS_R2_0]), {D: d_code, E: e_code})
        self.assertEqual(proof.forward_slot_records, SLOT_8)

    def test_a_re_covered_released_word_beside_an_own_read(self):
        # READER re-covers the owner's released word (its entry_SP-0x8) with sub sp,#8 and reads only its
        # entry_SP-0xC through mov r1, sp.
        reader = OTHER + 0x600
        code = fwd.bodies(after=(0xa800, reader))
        code[reader] = [PUSH_LR, SUB8, MOV_R1_SP, LDR_R2_R1, MOVS_R0_0, MOVS_R1_0, MOVS_R2_0, ADD8, POP_R0, BX_R0]
        proof = fwd.walk(code)
        self.assertEqual(proof.forward_slot_records, {(FWD, fwd.STORE, -8, -8)})
        self.assertEqual(proof.forward_reserved_records, {(reader, (-8,))})


class RefusedTests(unittest.TestCase):
    def refuses(self, fwd_code, pattern, extra=None):
        with self.assertRaisesRegex(ValueError, pattern):
            walk(fwd_code, extra)

    def test_an_own_word_load_of_the_slot(self):
        self.refuses(forwarder([MOV_R2_SP, LDR_R2_R2]), reach(4, -8, "an own frame address ldr"))

    def test_an_own_halfword_load_inside_the_slot(self):
        self.refuses(forwarder([MOV_R2_SP, LDRH_R2_R2_2]), reach(2, -6, "an own frame address ldrh"))

    def test_an_own_byte_load_of_the_slot_s_last_byte(self):
        self.refuses(forwarder([MOV_R2_SP, LDRB_R2_R2_3]), reach(1, -5, "an own frame address ldrb"))

    def test_an_own_halfword_store_inside_the_slot(self):
        self.refuses(forwarder([MOV_R2_SP, MOVS_R0_0, STRH_R0_R2_2, MOVS_R2_0]),
                     reach(2, -6, "an own frame address strh"))

    def test_an_own_address_formed_by_add_sp_imm(self):
        # 8-byte frame, slot at [sp,#4] (entry_SP-0x8): add r2, sp, #4; ldr r2, [r2]
        self.refuses(forwarder([ADD_R2_SP4, LDR_R2_R2], frame=SUB8, release=ADD8, store=STR_R1_SP4),
                     reach(4, -8, "an own frame address ldr"))

    def test_an_own_stm_over_the_slot(self):
        self.refuses(forwarder([MOV_R2_SP, MOVS_R3_0, STMIA_R2_R3, MOVS_R2_0]), reach(4, -8, "an own frame address STM"))

    def test_an_own_two_word_stm_whose_second_word_is_the_slot(self):
        # 8-byte frame, slot at [sp,#4] (entry_SP-0x8): stmia r2!, {r0, r3} from mov r2, sp writes entry_SP-0xC and
        # then the slot.
        self.refuses(forwarder([MOV_R2_SP, MOVS_R3_0, 0xc209, MOVS_R2_0], frame=SUB8, release=ADD8, store=STR_R1_SP4),
                     reach(8, -12, "an own frame address STM"))

    def test_an_own_ldm_of_the_slot(self):
        self.refuses(forwarder([MOV_R2_SP, LDMIA_R2_R3, MOVS_R2_0, MOVS_R3_0]), reach(4, -8, "an own frame address LDM"))

    def test_a_callee_given_the_own_address_in_a_register(self):
        reader = [LDR_R3_R2, BX_LR]
        self.refuses(forwarder([MOV_R2_SP, D, MOVS_R2_0]), reach(4, -8, "an access through the forwarder's own "
                     "frame address"), {D: reader})

    def test_a_callee_given_the_own_address_in_a_stack_argument(self):
        # The slot is [sp,#4] (entry_SP-0x8); add r2, sp, #4 is written to [sp,#0], the callee's fifth argument,
        # which reads through it.
        reader = [LDR_R1_SP0, LDR_R0_R1, MOVS_R1_0, BX_LR]
        fwd_code = [PUSH_LR, SUB8, STR_R1_SP4, ADD_R2_SP4, STR_R2_SP0, MOVS_R2_0, D, ADD8, POP_R0, BX_R0]
        self.refuses(fwd_code, reach(4, -8, "an access through the forwarder's own frame address"), {D: reader})

    def test_a_callee_s_ldm_through_the_own_address(self):
        # 8-byte frame, slot at [sp,#4] (entry_SP-0x8): D's ldmia r2!, {r0, r3} from mov r2, sp reads entry_SP-0xC
        # and then the slot.
        reader = [LDMIA_R2_R0_R3, MOVS_R0_0, MOVS_R2_0, MOVS_R3_0, BX_LR]
        self.refuses(forwarder([MOV_R2_SP, D, MOVS_R2_0], frame=SUB8, release=ADD8, store=STR_R1_SP4),
                     reach(4, -8, "an access through the forwarder's own frame address"), {D: reader})

    def test_a_callee_two_calls_down_through_a_callee_that_only_passes_it_on(self):
        # D receives FWD's address in R2 and hands it to E untouched; E reads the slot through it.  D's own core
        # walk (whose frame is not FWD's) runs in between: the reserved words come back in scope for E.
        d_code = [PUSH_LR, E, POP_R0, BX_R0]
        e_code = [LDR_R3_R2, BX_LR]
        self.refuses(forwarder([MOV_R2_SP, D, MOVS_R2_0]), reach(4, -8, "an access through the forwarder's own "
                     "frame address"), {D: d_code, E: e_code})

    def test_a_callee_store_through_the_own_address_into_the_slot(self):
        # D gets mov r2, sp (the slot word) and stores through it: movs r0,#0; str r0,[r2]; bx lr.  LEAF would then
        # read zero as its fifth argument, not the owner's pointer the alias walk tracks.
        self.refuses(forwarder([MOV_R2_SP, D, MOVS_R2_0]), reach(4, -8, NESTED), {D: [MOVS_R0_0, 0x6010, BX_LR]})

    def test_a_replayed_callee_loop_through_the_own_address_reaches_the_slot(self):
        # As test_a_replayed_loop_beside_the_slot, but two words: the replay's second read is the slot.
        pattern = REACHABLE + ".*bounded loop replay.*" + NESTED + \
            r" reaches a reserved forwarded pointer word \(4 bytes at entry_SP-0x8\)$"
        self.refuses(forwarder([MOV_R2_SP, D, MOVS_R2_0], frame=SUB8, release=ADD8, store=STR_R1_SP4), pattern,
                     {D: counted_reader(2)})

    def test_two_reserved_words_an_own_read_of_one(self):
        # Two slots (str r1,[sp] and str r1,[sp,#4]: entry_SP-0xC and -0x8); mov r2,sp; ldr r2,[r2] reads -0xC only.
        code = [PUSH_LR, SUB8, STR_R1_SP0, STR_R1_SP4, MOV_R2_SP, LDR_R2_R2, LEAF, MOVS_R2_0, ADD8, POP_R0, BX_R0]
        self.refuses(code, reach(4, -12, "an own frame address ldr"))

    def test_an_own_read_before_a_scalar_store_ends_the_slot(self):
        # The slot is read through mov r2, sp while it holds the owner's pointer, then a scalar store ends it
        # (movs r3,#0; str r3,[sp]) and the read value is written through (str r3,[r2]): the word stays reserved
        # for the whole walk.
        code = [PUSH_LR, SUB4, STR_R1_SP0, MOV_R2_SP, LDR_R2_R2, MOVS_R3_0, 0x9300, 0x6013, MOVS_R1_0, MOVS_R2_0,
                ADD4, POP_R0, BX_R0]
        self.refuses(code, reach(4, -8, "an own frame address ldr"))

    def test_two_re_covered_released_words_an_own_read_of_the_lower(self):
        # FWD forwards the owner's pointer in two plain slots and releases both; READER inherits them at its
        # entry_SP-0xC and -0x8, re-covers both with sub sp,#8 and reads -0xC through mov r1, sp, then writes through
        # what it read.
        reader = OTHER + 0x600
        two_slots = [PUSH_LR, SUB8, STR_R1_SP0, STR_R1_SP4, LEAF, ADD8, POP_R0, BX_R0]
        code = fwd.bodies(after=(0xa800, reader), fwd=two_slots)
        code[reader] = [PUSH_LR, SUB8, MOV_R1_SP, LDR_R2_R1, MOVS_R0_0, 0x6010, MOVS_R1_0, MOVS_R2_0, ADD8,
                        POP_R0, BX_R0]
        with self.assertRaisesRegex(ValueError, reach(4, -12, "an own frame address ldr")):
            fwd.walk(code)

    def test_a_callee_reading_the_slot_through_an_own_address_in_r4(self):
        # FWD keeps mov r4, sp (the slot's own address, entry_SP-0xC) across bl D; D is not walked with it (R4 is
        # callee-saved), but the callee-saved watch (kit #350) refuses D's use of the value, read or write.
        fwd_code = [0xb510, SUB4, STR_R1_SP0, 0x466c, D, ADD4, 0xbc10, POP_R0, BX_R0]
        for reader in ([0x6820, MOVS_R0_0, MOVS_R1_0, BX_LR], [MOVS_R0_0, 0x6020, MOVS_R1_0, BX_LR]):
            with self.subTest(reader=reader), self.assertRaisesRegex(
                    ValueError, "^buffer callee 0x08011000: callee 0x08013200: a memory access base at 0x0801320[02] "
                                "uses a watched callee-saved register's value$"):
                walk(fwd_code, {D: reader})
        # The same forwarder with D leaving R4 alone is admitted, its slot checked.
        proof = walk(fwd_code, {D: [MOVS_R0_0, MOVS_R1_0, BX_LR]})
        self.assertEqual(proof.forward_reserved_records, {(FWD, (-12,))})

    def test_an_own_read_of_a_re_covered_released_word(self):
        # READER re-covers the owner's released word (its entry_SP-0x8) and reads it through mov r1, sp (the
        # switched-off refusal is test_default_forwarded_slots' re-cover test).
        reader = OTHER + 0x600
        code = fwd.bodies(after=(0xa800, reader))
        code[reader] = [PUSH_LR, SUB4, MOV_R1_SP, LDR_R2_R1, MOVS_R0_0, 0x6010, MOVS_R1_0, MOVS_R2_0, ADD4,
                        POP_R0, BX_R0]
        with self.assertRaisesRegex(ValueError, reach(4, -8, "an own frame address ldr")):
            fwd.walk(code)


class SwitchedOffTests(unittest.TestCase):
    """RESERVED_RECHECK False: the two syntactic refusals as before."""

    def test_the_slot_store(self):
        with unittest.mock.patch.object(forwarded, "RESERVED_RECHECK", False), \
                self.assertRaisesRegex(ValueError, SYNTACTIC):
            walk(forwarder([MOV_R2_SP], after=(MOVS_R2_0,)))

    def test_the_re_cover(self):
        reader = OTHER + 0x600
        code = fwd.bodies(after=(0xa800, reader))
        code[reader] = [PUSH_LR, SUB8, MOV_R1_SP, LDR_R2_R1, MOVS_R0_0, MOVS_R1_0, MOVS_R2_0, ADD8, POP_R0, BX_R0]
        with unittest.mock.patch.object(forwarded, "RESERVED_RECHECK", False), \
                self.assertRaisesRegex(ValueError, RE_COVERED):
            fwd.walk(code)

    def test_a_proof_without_default_forwarding_keeps_the_refusal(self):
        # The opt-in forwarding class (forwarded_stack_arguments without forward_slots) never reserves.
        class Forwarding(match.BufferCallProof):
            forwarded_stack_arguments = True
        rom, mapping = base.build(fwd.bodies(fwd=forwarder([MOV_R2_SP], after=(MOVS_R2_0,))))
        proof = Forwarding(rom, mapping, stack_arguments=True)
        data = base.assemble(OWNER, fwd.owner())
        with self.assertRaisesRegex(ValueError, SYNTACTIC):
            match.verify_leaf_instructions(data, OWNER, True, base.calls_of(OWNER, fwd.owner()), buffer_proof=proof)


def proof_of(code=None):
    rom, mapping = base.build(code or fwd.bodies())
    return match.BufferCallProof(rom, mapping, stack_arguments=True, loop_replay=True, bios_wrappers=True,
                                 dead_registers=True, forward_slots=True)


class MechanismTests(unittest.TestCase):
    def test_the_re_run_leaves_no_record(self):
        proof = proof_of()
        before = proof._snapshot_ledgers()

        def records(address, data, entry_constants=None, reserved=None):
            self.assertEqual(reserved, frozenset({-8}))
            proof.callee_clobbers[address] = frozenset({base.R0})
            proof.forward_slot_records.add((address, 0, -8, -8))
            proof.loop_replay_states += 5
            return [], {}

        with unittest.mock.patch.object(proof, "inspect", records):
            proof.check_reserved_words(FWD, b"", {}, {-8})
        self.assertEqual(proof._snapshot_ledgers(), before._replace(forward_reserved_records={(FWD, (-8,))}))
        self.assertEqual(proof.loop_replay_states, 0)

    def test_the_record_is_premise_free_evidence(self):
        # A replaced inspection drops it with the other evidence (match.LEDGER_KINDS); it is no premise.
        proof = proof_of()
        saved = proof._snapshot_ledgers()
        proof.forward_reserved_records.add((FWD, (-8,)))
        self.assertEqual((proof._premised_since(saved), proof._unclassified_since(saved)), ([], []))
        proof._restore_ledgers(saved)
        self.assertEqual(proof.forward_reserved_records, set())

    def test_a_refused_re_run_leaves_no_record_either(self):
        proof = proof_of()
        before = proof._snapshot_ledgers()

        def refuses(address, data, entry_constants=None, reserved=None):
            proof.callee_clobbers[address] = frozenset({base.R0})
            proof.loop_replay_states += 5
            raise ValueError("inner")

        with unittest.mock.patch.object(proof, "inspect", refuses), \
                self.assertRaisesRegex(ValueError, "^" + REACHABLE + "inner$"):
            proof.check_reserved_words(FWD, b"", {}, {-8})
        self.assertEqual(proof._snapshot_ledgers(), before)
        self.assertEqual(proof.loop_replay_states, 0)

    def test_the_entry_facts_reach_the_re_run(self):
        proof = proof_of()
        seen = []
        with unittest.mock.patch.object(proof, "inspect", lambda *a, **k: seen.append(k) or ([], {})):
            proof.check_reserved_words(FWD, b"", {"entry_constants": {R0: 1}}, {-8, -12})
        self.assertEqual(seen, [{"entry_constants": {R0: 1}, "reserved": frozenset({-8, -12})}])

    def test_reserve_needs_an_open_walk_of_that_function(self):
        proof = proof_of()
        self.assertFalse(proof.reserve_forwarded_word(FWD, -8))
        self.assertFalse(proof.reserve_forwarded_word(None, -8))
        proof.forward_reserved[FWD] = set()
        self.assertTrue(proof.reserve_forwarded_word(FWD, -8))
        self.assertEqual(proof.forward_reserved, {FWD: {-8}})
        with unittest.mock.patch.object(forwarded, "RESERVED_RECHECK", False):
            self.assertFalse(proof.reserve_forwarded_word(FWD, -12))
        self.assertEqual(proof.forward_reserved, {FWD: {-8}})

    def test_a_walk_closes_its_set_whatever_its_end(self):
        proof = walk(forwarder([MOV_R2_SP], after=(MOVS_R2_0,)))
        self.assertEqual(proof.forward_reserved, {})
        proof = proof_of(fwd.bodies(fwd=forwarder([MOV_R2_SP, LDR_R2_R2])))
        data = base.assemble(OWNER, fwd.owner())
        with self.assertRaisesRegex(ValueError, REACHABLE):
            match.verify_leaf_instructions(data, OWNER, True, base.calls_of(OWNER, fwd.owner()), buffer_proof=proof)
        self.assertEqual(proof.forward_reserved, {})
        self.assertIsNone(proof.forward_reserved_scope)

    def test_reach_overlap_bounds(self):
        proof = proof_of()
        proof.forward_reserved_scope = frozenset({-8})
        for offset, width in ((-12, 4), (-4, 4), (-9, 1), (-4, 1), (-10, 2), (-16, 4)):
            proof.reach_reserved(offset, width)             # beside the word: no refusal
        for offset, width in ((-8, 4), (-8, 1), (-5, 1), (-6, 2), (-9, 2), (-11, 4)):
            with self.subTest(offset=offset, width=width), self.assertRaises(ValueError):
                proof.reach_reserved(offset, width)
        proof.forward_reserved_scope = None
        proof.reach_reserved(-8, 4)

    def test_check_call_opens_the_scope_only_for_its_call(self):
        proof = proof_of()
        seen = []

        def inner(*args, **kwargs):
            seen.append(proof.forward_reserved_scope)
            raise ValueError("inner")

        with unittest.mock.patch.object(proof, "check_arguments", inner), self.assertRaisesRegex(ValueError, "inner"):
            proof.check_call(LEAF, {R2: -8}, [(False, False, True)] * 2, forwarded_reserved={-8})
        self.assertEqual(seen, [frozenset({-8})])
        self.assertIsNone(proof.forward_reserved_scope)
        with unittest.mock.patch.object(proof, "check_arguments", inner), self.assertRaisesRegex(ValueError, "inner"):
            proof.check_call(LEAF, {R2: -8}, [(False, False, True)] * 2)
        self.assertEqual(seen, [frozenset({-8}), None])

    def test_inspect_closes_the_scope_and_restores_it(self):
        proof = proof_of()
        proof.forward_reserved_scope = frozenset({-8})
        seen = []
        real = match.verify_leaf_instructions

        def leaf(*args, **kwargs):
            seen.append((proof.forward_reserved_scope, kwargs.get("forwarded_reserved")))
            return real(*args, **kwargs)

        with unittest.mock.patch.object(match, "verify_leaf_instructions", leaf):
            proof.inspect(LEAF, base.assemble(LEAF, fwd.LEAF_CODE))
            proof.inspect(LEAF, base.assemble(LEAF, fwd.LEAF_CODE), reserved=frozenset({-4}))
        self.assertEqual(seen, [(None, None), (None, frozenset({-4}))])
        self.assertEqual(proof.forward_reserved_scope, frozenset({-8}))

    def test_a_jump_table_callee_refuses_in_the_re_run(self):
        proof = proof_of()
        proof.switch_callees = unittest.mock.Mock()
        proof.switch_callees.inspect.return_value = ([], {})
        proof.forward_reserved_scope = frozenset({-12})
        self.assertEqual(proof.inspect(LEAF, b""), ([], {}))
        with self.assertRaisesRegex(ValueError, "a jump-table callee is not walked against reserved forwarded words"):
            proof.inspect(LEAF, b"", reserved=frozenset({-8}))
        self.assertEqual(proof.forward_reserved_scope, frozenset({-12}))

    def test_the_core_walk_takes_reserved_words_only_on_the_default_forwarding_walk(self):
        data = base.assemble(LEAF, fwd.LEAF_CODE)
        message = "reserved forwarded words are checked only on the default forwarding core walk"
        with self.assertRaisesRegex(ValueError, message):
            match.verify_leaf_instructions(data, LEAF, True, forwarded_reserved=frozenset({-8}))
        rom, mapping = base.build(fwd.bodies())
        plain = match.BufferCallProof(rom, mapping, stack_arguments=True)
        with self.assertRaisesRegex(ValueError, message):
            match.verify_leaf_instructions(data, LEAF, True, buffer_proof=plain, forwarded_reserved=frozenset({-8}))
        proof = proof_of()
        for words in ({-8}, frozenset(), [-8]):
            with self.subTest(words=words), self.assertRaisesRegex(ValueError, message):
                match.verify_leaf_instructions(data, LEAF, True, buffer_proof=proof, forwarded_reserved=words)
        with self.assertRaisesRegex(ValueError, message):
            match.verify_leaf_instructions(data, LEAF, False, buffer_proof=proof, forwarded_reserved=frozenset({-8}))
        # Any parameter BufferCallProof.inspect does not set: these two walk own frame addresses their own way.
        for option, value in (("validated_calls", {}), ("incoming_narrow_reads", True), ("dma_fills", object()),
                              ("stack_pointer_compare_profile", object())):
            with self.subTest(option=option), self.assertRaisesRegex(ValueError, message):
                match.verify_leaf_instructions(data, LEAF, True, buffer_proof=proof,
                                               forwarded_reserved=frozenset({-8}), **{option: value})
        proof.index_policy = unittest.mock.Mock()
        proof.index_policy.applies.return_value = True
        with self.assertRaisesRegex(ValueError, "a variable stack index in the forwarder excludes reserved"):
            match.verify_leaf_instructions(data, LEAF, True, buffer_proof=proof, forwarded_reserved=frozenset({-8}))
        proof.index_policy.applies.return_value = False
        match.verify_leaf_instructions(data, LEAF, True, buffer_proof=proof, forwarded_reserved=frozenset({-8}))


class SummaryTests(unittest.TestCase):
    """Summaries prove no extent against reserved words: refused while the scope is open, as before otherwise."""

    STACK = [(False, False, True)] * 3

    def summary(self):
        mock = unittest.mock.Mock()
        mock.covers.return_value = True
        mock.call.return_value = {}
        return mock

    def test_copy_motion_and_image_summaries(self):
        for name, kind in (("copy_summaries", "a copy helper"), ("motion_summaries", "a motion wrapper"),
                           ("image_summaries", "an image routine")):
            with self.subTest(name=name):
                proof = proof_of()
                setattr(proof, name, self.summary())
                with self.assertRaisesRegex(ValueError, f"^{kind} summary takes the forwarder's own frame address"):
                    proof.check_call(LEAF, {R2: -8}, self.STACK, forwarded_reserved={-12})
                getattr(proof, name).call.assert_not_called()
                self.assertIsNone(proof.forward_reserved_scope)
                proof.check_call(LEAF, {R2: -8}, self.STACK)
                getattr(proof, name).call.assert_called_once()

    def test_bios_fill(self):
        proof = proof_of()
        proof.bios_fill_proof = unittest.mock.Mock(calls={0x100: 0x0814186C})
        proof.bios_fill_proof.check_call.return_value = {}
        with self.assertRaisesRegex(ValueError, "^a BIOS fill summary takes"):
            proof.check_call(0x0814186C, {R0: -8}, self.STACK, site=0x100, forwarded_reserved={-12})
        proof.bios_fill_proof.check_call.assert_not_called()
        proof.check_call(0x0814186C, {R0: -8}, self.STACK, site=0x100)
        proof.bios_fill_proof.check_call.assert_called_once()

    def test_runtime_and_bios_wrapper_summaries(self):
        for name, kind in (("runtime_summaries", "a runtime"), ("bios_summaries", "a BIOS wrapper")):
            with self.subTest(name=name):
                proof = proof_of()
                setattr(proof, name, self.summary())
                proof.forward_reserved_scope = frozenset({-12})
                with self.assertRaisesRegex(ValueError, f"^{kind} summary takes"):
                    proof._replayed_arguments(LEAF, {R2: -8}, self.STACK, {}, frozenset())
                with self.assertRaisesRegex(ValueError, f"^{kind} summary takes"):
                    proof._replayed_arguments(LEAF, {}, self.STACK, {4: -8}, frozenset())
                getattr(proof, name).call.assert_not_called()
                proof.forward_reserved_scope = None
                proof._replayed_arguments(LEAF, {R2: -8}, self.STACK, {}, frozenset())
                getattr(proof, name).call.assert_called_once()

    def test_a_runtime_summary_given_no_pointer_is_not_refused(self):
        proof = proof_of()
        proof.runtime_summaries = self.summary()
        proof.forward_reserved_scope = frozenset({-12})
        proof._replayed_arguments(LEAF, {}, self.STACK, {}, frozenset())
        proof.runtime_summaries.call.assert_called_once()

    def test_a_store_bound_walk(self):
        proof = proof_of()
        proof.store_bounds = unittest.mock.Mock()
        proof.store_bounds.sites.return_value = {LEAF: 3}
        proof.forward_reserved_scope = frozenset({-12})
        with self.assertRaisesRegex(ValueError, "a store-bound premise walk is not checked against reserved"):
            proof._check_arguments(LEAF, {R2: -8}, self.STACK, {}, frozenset(), replay=True)
        proof.forward_reserved_scope = None
        proof.store_bounds.call.return_value.step.return_value = True
        proof._check_arguments(LEAF, {R2: -8}, self.STACK, {}, frozenset(), replay=True)
        proof.store_bounds.call.return_value.finish.assert_called_once()


# Natural fixtures: the owner and the forwarder are compiled by the fixed compiler; the forwarder's own callees
# are hand-written leaves.
A, WRAPPER, CALLEE, PRODUCER = 0x08000200, 0x08000400, 0x08000500, 0x08000600
# CALLEE(a, b, c, d, s16 *out): ldr r1,[sp,#0]; movs r0,#7; strh r0,[r1]; movs r1,#0; bx lr
CALLEE_CODE = [0x9900, 0x2007, 0x8008, 0x2100, 0x4770]
# PRODUCER(s16 *value): movs r1,#3; strh r1,[r0]; bx lr
PRODUCER_CODE = [0x2103, 0x8001, 0x4770]
OWNER_C = """typedef short s16;
extern void func_08000400(s16 *out);

s16 func_08000200(void)
{
    s16 value;

    func_08000400(&value);
    return value;
}
"""
# The forwarder fills a local of its own through PRODUCER (its address in R0, as 0x080D8C58 passes its
# outputs), reads it back as a halfword (Thumb has no ldrh [sp,#imm]: the compiler forms the address, as
# 0x0803CEF8 does) and passes the owner's pointer on as CALLEE's fifth, stack, argument.
WRAPPER_C = """typedef short s16;
extern void func_08000600(s16 *value);
extern void func_08000500(int a, int b, int c, int d, s16 *out);

void func_08000400(s16 *out)
{
    s16 value;

    func_08000600(&value);
    func_08000500(value, 0, 0, 0, out);
}
"""


def compile_at(root, address, text, rom, spans):
    """The linked body of func_<address> compiled from ``text``, its calls bound to ``spans``."""
    root = Path(root)
    for name in ("src", "include", "config", "symbols", "build"):
        (root / name).mkdir(parents=True, exist_ok=True)
    name = f"{address:08X}"
    (root / f"src/{name}.c").write_text(text)
    (root / "config/data_symbols.json").write_bytes(b"{}")
    args = argparse.Namespace(cc=match.DEFAULT_CC, cpp=match.DEFAULT_CPP, assembler=match.DEFAULT_AS,
                              objcopy=match.DEFAULT_OBJCOPY, linker=match.DEFAULT_LD, flags=match.DEFAULT_FLAGS)
    runner = match.Runner(match.DEFAULT_CC, root=root, wsl_path=match.DEFAULT_WSL_PATH, timeout=120)
    with runner.workspace() as workspace:
        _, _, original = match.compile_object(runner, workspace, args, root, address, f"src/{name}.c")
        symbol, _ = match.function_record(original, f"func_{name}", address, True)
        entries = [{"rom": f"0x{address:08X}", "end": f"0x{address + symbol['size']:08X}", "mode": "thumb"}] + spans
        body, _, _ = match.link_calls(runner, workspace, args, original, address, json.dumps(entries).encode(),
                                      len(rom), bytes(rom), b"{}", {})
    return body


def place(rom, address, raw):
    rom[address - match.ROM_BASE:address - match.ROM_BASE + len(raw)] = raw
    return {"rom": f"0x{address:08X}", "end": f"0x{address + len(raw):08X}", "mode": "thumb"}


def build_natural(root):
    """A decomp root whose 0x08000200 calls the compiled forwarder; returns (root, forwarder body)."""
    root = Path(root)
    rom = bytearray(0x1000)
    leaves = [place(rom, CALLEE, base.assemble(CALLEE, CALLEE_CODE)),
              place(rom, PRODUCER, base.assemble(PRODUCER, PRODUCER_CODE))]
    wrapper = compile_at(root / "wrapper", WRAPPER, WRAPPER_C, rom, leaves)
    spans = [place(rom, WRAPPER, wrapper)] + leaves
    owner = compile_at(root, A, OWNER_C, rom, spans)
    entries = [place(rom, A, owner)] + spans
    (root / "config/functions.json").write_bytes(json.dumps(entries).encode())
    (root / "symbols/functions.txt").write_text("".join(
        f"{int(entry['rom'], 16):08X} {int(entry['end'], 16):08X} "
        f"{int(entry['end'], 16) - int(entry['rom'], 16)} 0 return\n" for entry in entries))
    (root / "baserom.bin").write_bytes(bytes(rom))
    return root, wrapper, owner


def thumb_instructions(raw, address):
    disassembler = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
    disassembler.detail = True
    return list(disassembler.disasm(raw, address))


@unittest.skipUnless(dma_tests.tools_present(), "fixed compiler and ARM tools required")
class NaturalForwarderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", dma_tests.ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="forwarded_reserved_", dir=scratch)
        cls.root, cls.wrapper, cls.owner = build_natural(Path(cls.temporary.name) / "natural")
        cls.code, cls.output, cls.report = dma_tests.run(cls.root)

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def own_frame_uses(self):
        return [instruction for instruction in thumb_instructions(self.wrapper, WRAPPER)
                if not match.plain_stack_use(instruction)]

    def slot_store(self):
        """The forwarder's `str rX, [sp, #0]` of the owner's pointer: CALLEE's fifth argument."""
        (store,) = [instruction for instruction in thumb_instructions(self.wrapper, WRAPPER)
                    if instruction.mnemonic == "str" and instruction.op_str.endswith("[sp]")]
        return store

    def test_the_compiled_forwarder_forms_its_own_frame_addresses(self):
        uses = self.own_frame_uses()
        self.assertTrue(any(instruction.mnemonic == "add" and "sp" in instruction.op_str for instruction in uses) or
                        any(instruction.mnemonic == "mov" and instruction.op_str.endswith("sp") for instruction in uses),
                        [f"{i.mnemonic} {i.op_str}" for i in uses])

    def test_it_matches_and_states_the_forwarded_slot(self):
        self.assertEqual(self.code, 0, self.output)
        self.assertIn("verdict MATCH - byte identical", self.output)
        (stated,) = [line for line in self.report.splitlines() if line.startswith(forwarded.SLOTS_FIELD)]
        self.assertIn(f"0x{WRAPPER:08X} store 0x{self.slot_store().address:08X} word entry_SP-0x", stated)
        position = stated.split(f"store 0x{self.slot_store().address:08X} word entry_SP")[1].split(" ")[0]
        self.assertTrue(stated.endswith(f"; words entry_SP{position} of 0x{WRAPPER:08X} checked against its own "
                                        f"frame addresses"), stated)

    def test_the_report_replays_and_its_slot_line_is_bound(self):
        with unittest.mock.patch.dict(os.environ, FFTA_ROM=str(self.root / "baserom.bin")):
            self.assertTrue(evidence.report_matches(self.report, self.root, A))
            (stated,) = [line for line in self.report.splitlines() if line.startswith(forwarded.SLOTS_FIELD)]
            self.assertFalse(evidence.report_matches(self.report.replace(stated + "\n", ""), self.root, A))
        code, output = dma_tests.check_report(self.root)
        self.assertEqual(code, 0, output)
        self.assertIn("report  identical to the saved", output)

    def walk(self):
        rom = (self.root / "baserom.bin").read_bytes()
        mapping = (self.root / "config/functions.json").read_bytes()
        proof = match.BufferCallProof(rom, mapping, stack_arguments=True, loop_replay=True, bios_wrappers=True,
                                      dead_registers=True, forward_slots=True)
        calls = {instruction.address: instruction.operands[0].imm
                 for instruction in thumb_instructions(self.owner, A) if instruction.mnemonic == "bl"}
        match.verify_leaf_instructions(self.owner, A, True, calls, buffer_proof=proof)
        return proof

    def test_the_same_walk_in_process_admits_and_refuses_without_the_rule(self):
        store = self.slot_store().address
        self.assertEqual({(callee, site) for callee, site, _, _ in self.walk().forward_slot_records},
                         {(WRAPPER, store)})
        with unittest.mock.patch.object(forwarded, "RESERVED_RECHECK", False), \
                self.assertRaisesRegex(ValueError, SYNTACTIC):
            self.walk()

    def test_a_producer_that_reads_back_through_the_forwarders_address_refuses(self):
        # PRODUCER receives the forwarder's own local and reads the word beside it, the forwarded slot when
        # the local is the slot's neighbour: the re-run refuses where the plain walk would have admitted.
        listing = thumb_instructions(self.wrapper, WRAPPER)
        (call,) = [index for index, instruction in enumerate(listing)
                   if instruction.mnemonic == "bl" and instruction.operands[0].imm == PRODUCER]
        own = listing[call - 1]               # add r0, sp, #k: the local PRODUCER fills
        self.assertEqual((own.mnemonic, own.op_str.split(",")[:2]), ("add", ["r0", " sp"]),
                         [f"{i.mnemonic} {i.op_str}" for i in listing])
        local = own.operands[2].imm           # the local's offset from the forwarder's SP at the call
        rom = bytearray((self.root / "baserom.bin").read_bytes())
        # ldr r1, [r0, #-local] cannot be encoded: subs r0, #local; ldr r1, [r0]; movs r0, #0; movs r1, #0; bx lr
        reader = [0x3800 | local, 0x6801, 0x2000, 0x2100, 0x4770]
        entries = [entry for entry in json.loads((self.root / "config/functions.json").read_bytes())
                   if entry["rom"] != f"0x{PRODUCER:08X}"] + [place(rom, PRODUCER, base.assemble(PRODUCER, reader))]
        proof = match.BufferCallProof(bytes(rom), json.dumps(entries).encode(), stack_arguments=True,
                                      loop_replay=True, bios_wrappers=True, dead_registers=True, forward_slots=True)
        calls = {instruction.address: instruction.operands[0].imm
                 for instruction in thumb_instructions(self.owner, A) if instruction.mnemonic == "bl"}
        ((_, _, position, _),) = self.walk().forward_slot_records
        with self.assertRaisesRegex(ValueError, reach(4, position, "an access through the forwarder's own frame address")):
            match.verify_leaf_instructions(self.owner, A, True, calls, buffer_proof=proof)


if __name__ == '__main__':
    unittest.main()
