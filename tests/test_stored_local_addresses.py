"""Local arrays that hold the addresses of other locals, read back in a counted loop (stored_address_profile).

The owner keeps two 4-byte tables t0 (sp+8) and t1 (sp+12) and their addresses in a[2] (sp+0, sp+4): a[0] by
`str r1, [sp]`, a[1] by `str r1, [r0, #4]` with r0 = sp.  A loop of two passes reads a[i][n].  Every attack stands
beside a control that differs in one point and is admitted.
"""
from pathlib import Path
import contextlib
import os
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'tools'), str(ROOT / 'tests')]
import default_stack_index_profile as default_index
import match
import match_evidence as evidence
import route_levels
import test_callee_stack_index as callee_tests
import test_data_buffer_calls as data_calls
import test_default_stack_index as default_tests
import test_stack_index_pass_partition as fixture
from test_stack_index_pass_partition import (add3, add_sp, ands, b, cmpi, label, ldr, ldrb, loop, lsls, movs,
                                             owner, str_sp, strb, NOP)

READS_R0 = 0x08014100                                           # ldr r0, [r0]; bx lr
HELD = 'index range overlaps a pointer-bearing local word'

STORED = 'stack aliases cannot be stored or spilled'
TABLES = (movs(1, 0), str_sp(1, 2), str_sp(1, 3))               # t0 and t1, zeroed by whole words


def str_imm(rd, rn, offset): return 0x6000 | (offset // 4) << 6 | rn << 3 | rd
def strh_imm(rd, rn, offset): return 0x8000 | (offset // 2) << 6 | rn << 3 | rd
def stm(rn, rd): return 0xc000 | rn << 8 | 1 << rd


FIRST = (add_sp(1, 2), str_sp(1, 0))                            # a[0] = t0
SECOND = (add_sp(1, 3), add_sp(0, 0), str_imm(1, 0, 4))         # a[1] = t1, through r0 = a
LOAD = (lsls(0, 2, 2), 0x4468, ldr(0, 0))                       # r0 = a[r2]


def index(mask=3): return (movs(3, mask), ands(3, 4))           # n = r4 & mask


def reads(*after, mask=3, last=1):
    """for (r2 = 0; r2 <= last; r2++) r0 = a[r2][r4 & mask]"""
    return loop(*LOAD, *index(mask), add3(0, 0, 3), ldrb(0, 0), *after, last=last)


def program(*middle, first=FIRST, second=SECOND, use=None, frame=24):
    return owner(*TABLES, *first, *second, *middle, *(reads() if use is None else use), movs(0, 0),
                 frame=frame)


def attempt(code, premises=None):
    """The owner walk at this rule's level: (evidence, proof), or its refusal raised."""
    with route_levels.switched(2), patch.dict(fixture.CALLEES, {READS_R0: [0x6800, 0x4770]}):
        return fixture.walk(code, premises=premises)


class StoredLocalAddressTests(unittest.TestCase):
    def admitted(self, code):
        evidence, _ = attempt(code)
        return evidence

    def refused(self, pattern, code):
        with self.assertRaisesRegex(ValueError, pattern):
            attempt(code)

    def test_two_tables_read_through_their_stored_addresses(self):
        with self.assertRaisesRegex(ValueError, f'^{STORED}'):
            fixture.walk(program())                             # today's path refuses, and keeps its text
        evidence, proof = attempt(program())
        self.assertEqual(evidence['preconditions'], [])         # n <= 3 is proved, no premise
        # Each reload is named with its word and the address it gave: a[0] = t0, a[1] = t1.
        site = evidence['frame_words']['reloads'][0][0]
        self.assertEqual(evidence['frame_words']['reloads'], [[site, -40, -32], [site, -36, -28]])
        self.assertIn(f'stored addresses read back through a ranged address: 0x{site:08X} entry_SP-0x28 holds '
                      f'entry_SP-0x20, 0x{site:08X} entry_SP-0x24 holds entry_SP-0x1c',
                      '\n'.join(default_index.lines(proof.stack_index_retry)))
        self.assertEqual(proof.loop_replay_lines().count(route_levels.line(2)), 1)

    def test_a1_only_a_whole_word_store_of_an_address_is_tracked(self):
        for name, store in (('strb', strb(1, 0, 4)), ('strh', strh_imm(1, 0, 4)), ('stm', stm(0, 1))):
            with self.subTest(store=name):
                self.refused(STORED, program(second=(add_sp(1, 3), add_sp(0, 1 if name == 'stm' else 0), store)))
        with self.subTest(store='a byte over a stored address'):
            self.refused('partial (store|access)', program(movs(3, 0), strb(3, 0, 4)))
        self.admitted(program(movs(3, 0), add_sp(0, 4), strb(3, 0)))        # the same byte in an unused word

    def test_a1_only_the_immediate_form_is_deferred(self):
        # str r1, [r0, r3] with r3 = 4 names the same word, but the core defers `str Rd, [Ra, #k]` only.
        self.refused(f'^{STORED}; default stack-index retry: {STORED}$',
                     program(second=(add_sp(1, 3), add_sp(0, 0), movs(3, 4), 0x5000 | 3 << 6 | 0 << 3 | 1)))

    def test_a_word_that_holds_its_own_address_is_tracked(self):
        itself = (add_sp(0, 4), str_imm(0, 0, 0), ldr(1, 0))    # sp+16 = &sp+16; r1 = it
        self.admitted(program(*itself, movs(1, 0)))
        self.refused('escapes to memory', program(*itself, str_imm(1, 4, 0)))

    def test_a2_an_address_never_goes_over_a_saved_register(self):
        # sp+24 holds the saved r4
        for name, offset in (('r4', 24), ('lr', 36)):
            with self.subTest(word=name):
                self.refused('stack-alias store overlaps a saved register or return-address word$',
                             program(str_imm(1, 0, offset)))
        self.refused('stack-alias access is unaligned or outside the tracked frame$', program(str_imm(1, 0, 40)))                 # above the saved registers
        self.admitted(program(str_imm(1, 0, 20)))                           # the last local word

    def test_a3_a_value_that_is_only_maybe_an_address_refuses(self):
        number = (cmpi(4, 0), b('eq', 'join'), add_sp(1, 3), label('join'), add_sp(0, 0), str_imm(1, 0, 4))
        self.refused('is not of an exact address through an exact one', program(second=(movs(1, 0), *number)))
        self.admitted(program(second=(add_sp(1, 3), *number)))              # t1 on both paths

    def test_a4_a_loop_one_pass_too_long_refuses(self):
        self.refused(HELD, program(use=reads(last=2)))                       # a[2] is t0, a number
        self.admitted(program(use=reads(last=0)))

    def test_a5_without_an_exact_pass_no_word_is_chosen(self):
        chosen = (movs(2, 1), ands(2, 4), *LOAD, *index(), add3(0, 0, 3), ldrb(0, 0))
        self.refused(HELD, program(use=chosen))                # a[r4 & 1]: one of two words
        self.admitted(program(use=(movs(2, 1), *chosen[2:])))               # a[1]

    def test_a6_another_value_on_one_path_refuses(self):
        for name, other in (('number', movs(1, 0)), ('address', add_sp(1, 4))):
            with self.subTest(other=name):
                self.refused(HELD, program(cmpi(4, 0), b('eq', 'join'), other, str_imm(1, 0, 4), label('join')))
        self.admitted(program(cmpi(4, 0), b('eq', 'join'), add_sp(1, 3), str_imm(1, 0, 4), label('join')))

    def test_a_word_with_a_ranged_address_is_not_reloaded(self):
        ranged = (*index(), add_sp(1, 3), add3(1, 1, 3), str_sp(1, 1))              # a[1] = &t1[n]
        self.refused(HELD, program(second=ranged))

    def test_a_site_reloads_on_every_pass_or_on_none(self):
        only = loop(*LOAD, movs(0, 0), last=1)                                      # the value is not used
        self.refused(HELD, program(second=(movs(1, 0), str_sp(1, 1)), use=only))    # a[1] is a number
        self.admitted(program(use=only))

    def test_a10_a_call_after_a_stored_address_was_released_refuses(self):
        body = (*TABLES, *FIRST, *SECOND, movs(2, 1), *LOAD, ldrb(0, 0))
        with self.assertRaisesRegex(ValueError, 'call after a pointer-bearing local word was released'):
            attempt(owner(0xb082, *body, 0xb002, add_sp(0, 4), 0x1c21, movs(2, 4), 0x081443fc, movs(0, 0), frame=24))
        attempt(owner(0xb082, *body, add_sp(0, 6), 0x1c21, movs(2, 4), 0x081443fc, 0xb002, movs(0, 0), frame=24))

    def test_a7_a_reloaded_address_does_not_escape(self):
        escapes = {'heap': ('escapes to memory', str_imm(0, 4, 0)), 'compared': ('reaches a comparison', cmpi(0, 0)),
                   'pushed': ('escapes through a push', 0xb401, 0xbc01), 'passed': ('receives a stack address in R0 while a local word holds one', READS_R0)}
        for name, (text, *use) in escapes.items():
            with self.subTest(escape=name):
                self.refused(text, program(use=(movs(2, 1), *LOAD, *use)))
        with self.subTest(escape='returned'):
            self.refused('escapes through a return register', owner(*TABLES, *FIRST, *SECOND, movs(2, 1), *LOAD, frame=24))
        self.admitted(program(use=(movs(2, 1), *LOAD, ldrb(0, 0))))
        self.admitted(program(use=(movs(2, 1), *LOAD, NOP)))                # a callee that never reads r0

    def test_a8_an_access_beyond_the_table_refuses(self):
        write = (movs(2, 1), *LOAD, *index(15), add3(0, 0, 3), movs(1, 0), strb(1, 0))
        # t1[n], n <= 15, reaches the saved r4
        self.refused('the store at 0x[0-9A-F]+ needs a runtime premise', program(use=write))
        self.admitted(program(use=(movs(2, 1), *LOAD, *index(), add3(0, 0, 3), movs(1, 0), strb(1, 0))))

    def test_a9_a_variable_store_over_the_array_refuses(self):
        def store(base): return (add_sp(0, base), *index(), add3(0, 0, 3), movs(1, 0), strb(1, 0))
        self.refused(HELD, program(*store(1)))                 # a byte of a[1]
        self.admitted(program(*store(4)))                                   # of the unused word sp+16


COPY = 0x081443fc                                               # the pinned copy helper


class CopyHelperTests(unittest.TestCase):
    """copy(r0, r1, 4) while a[0] and a[1] hold addresses.  The core and the analysis must name the same call."""

    @staticmethod
    def code(destination, source=(0x1c21,), before=(), count=(movs(2, 4),)):          # adds r1, r4, #0
        return program(*before, *source, *destination, *count, COPY)

    def refused(self, pattern, *arguments, **options):
        with self.assertRaisesRegex(ValueError, pattern):
            attempt(self.code(*arguments, **options))

    def test_a_copy_into_another_local_is_admitted(self):
        attempt(program(add_sp(0, 4), 0x1c21, movs(2, 4), COPY, ldrb(0, 0)))          # sp+16, and r0 is still it

    def test_a10_a_destination_over_the_array_refuses(self):
        self.refused('ROM copy destination overlaps a pointer-bearing local word', (add_sp(0, 1),))

    def test_a10_a_source_that_is_or_was_a_stack_address_refuses(self):
        receives = 'callee 0x081443FC receives a stack address in R[01]'
        self.refused(receives, (add_sp(0, 4),), source=(add_sp(1, 0),))               # the array itself
        # r1 = a[0], reloaded: the core has lost it and records an external source.
        self.refused(receives, (add_sp(0, 4),), source=(0x9900,))

    def test_a14_a_destination_only_the_analysis_knows_refuses(self):
        receives = 'callee 0x081443FC receives a stack address in R0'
        with self.subTest(over='the array'):                                          # sp+16 = &a[0]
            self.refused(receives, (0x9804,), before=(add_sp(1, 0), add_sp(0, 4), str_imm(1, 0, 0)))
        with self.subTest(over='ordinary locals'):                                    # r0 = a[0] = t0
            self.refused(receives, (0x9800,))

    def test_a_count_that_is_not_constant_refuses(self):
        self.refused('buffer callee 0x081443FC: copy summary', (add_sp(0, 4),), count=(movs(2, 3), ands(2, 4)))


# Callees that address a word of their own frame (sub sp, #4; mov r3, sp; str r2, [r3]), which the frame-words walk
# refuses, so the buffer proof is asked.  The owner's a[0] is their stack word [sp, #4], a[1] is [sp, #8].
# END: movs r0, #0; movs r3, #0; add sp, #4; bx lr.
OWN, END = (0xb081, 0x466b, 0x601a), (0x2000, 0x2300, 0xb001, 0x4770)
CALLED, NESTED, OTHER = 0x08014200, 0x08014300, 0x08014400
ASKED = 'asked with the stored addresses, the buffer proof refuses: '


class AskedCalleeTests(unittest.TestCase):
    """A call while a[0] and a[1] hold addresses, with no address in a register (stored_address_profile.question)."""

    def attempt(self, *callee, before=(), after=(), use=None, code=None, own=OWN, end=END,
                zero=(movs(0, 0), movs(1, 0), movs(2, 0))):
        with patch.dict(fixture.CALLEES, {CALLED: [*own, *callee, *end], NESTED: [0x4770]}):
            return attempt(program(*before, *zero, CALLED, *after, use=use) if code is None else code)

    def refused(self, pattern, *callee, **options):
        with self.assertRaisesRegex(ValueError, pattern):
            self.attempt(*callee, **options)

    def test_a_callee_that_leaves_the_words_alone_is_admitted_and_named(self):
        evidence, proof = self.attempt()
        ((site, target),) = evidence['frame_words']['asked']
        self.assertEqual(target, CALLED)
        self.assertNotIn(site, evidence['frame_words']['unwalked'])
        (line,) = [line for line in proof.loop_replay_lines() if 'stack index frame words' in line]
        self.assertIn(f'proved to hand back R4-R11 as they were: 0x{CALLED:08X} at 0x{site:08X}', line)
        self.assertEqual(proof.loop_replay_lines().count(route_levels.line(2)), 1)

    def test_the_question_is_asked_at_this_level_only(self):
        direct = program(movs(0, 0), movs(1, 0), movs(2, 0), CALLED, second=TodayTests.DIRECT, use=(
            movs(2, 1), ands(2, 4), add_sp(0, 4), lsls(2, 2, 2), add3(0, 0, 2), movs(1, 0), str_imm(1, 0, 0)))
        evidence, proof = self.attempt(code=direct)
        self.assertTrue(evidence['frame_words']['asked'])
        # The question is the only step of the rule here: it alone makes the report name the level.
        self.assertEqual(evidence['frame_words']['route_level'], 2)
        self.assertEqual(proof.loop_replay_lines().count(route_levels.line(2)), 1)
        with patch.dict(fixture.CALLEES, {CALLED: [*OWN, *END]}), self.assertRaisesRegex(
                ValueError, r'may reach the pointer-bearing local word at entry-SP-\d+ \([^;]*\)$'):
            fixture.walk(direct)

    # ---- numbers in R4-R11 over the call
    CHANGED = 'R4 not proved unchanged$'

    def test_a_number_in_a_register_the_callee_changes_refuses(self):
        # The owner keeps r4 = 4 for a store to sp[r4]; the callee returns r4 = 40, the owner's saved registers.
        exact = (movs(4, 4),)                               # for the core an exact access, which it never defers
        ranged = (movs(3, 4), ands(4, 3))                   # 0 or 4
        store = (movs(1, 0), add_sp(0, 2), 0x5501)          # strb r1, [r0, r4]
        for name, keep in (('constant', exact), ('range', ranged)):
            with self.subTest(number=name):
                self.attempt(before=keep, after=store)
                self.attempt(0xb410, 0x2428, 0xbc10, before=keep, after=store)      # push {r4}; r4 = 40; pop {r4}
                self.refused(ASKED + self.CHANGED, 0x2428, before=keep, after=store)

    def test_a_changed_register_refuses_whether_or_not_the_owner_uses_it(self):
        self.refused(ASKED + 'R7 not proved unchanged$', 0x2700)

    def test_a_callee_the_register_proof_cannot_follow_refuses_with_its_reason(self):
        # The callee hands its own frame address to a harmless function: the buffer proof admits that.
        own, end = (0xb500, *OWN), (0x2000, 0x2300, 0xb001, 0xbc02, 0x4708)
        self.attempt(0x2300, 0x2000, NESTED, own=own, end=end)
        self.refused(ASKED + 'R4, R5, R6, R7, R8, R9, R10, R11 not proved unchanged: callee 0x08014200 calls with an '
                     'address of its own frame$', 0x2300, 0x4668, NESTED, own=own, end=end)

    def test_an_address_in_a_callee_saved_register_stays_with_the_watch(self):
        # The question names no register.  r5 = &t0, or &t0[n], over the call: the callee-saved watch refuses a callee
        # that writes through it or stores it through a[0].  One that stores it over a[0] leaves its own frame.
        for name, keep in (('exact', (add_sp(5, 2),)), ('ranged', (*index(), add_sp(5, 2), 0x18ed))):       # adds r5, r5, r3
            def call(*callee):
                return self.attempt(*callee, before=keep, after=(ldrb(0, 5),))
            with self.subTest(address=name):
                call()
                call(0xb420, 0x2500, 0xbc20)                                        # push {r5}; r5 = 0; pop {r5}
                watched, outside = "uses a watched callee-saved register's value$", \
                    "writes the owner's frame above the checked callee's entry SP$|write is outside the tracked frame$"
                for callee, text in (((0x602a,), watched), ((0x9801, 0x6005), watched), ((0x9501,), outside)):
                    with self.assertRaisesRegex(ValueError, text):          # *r5 = r2; *a[0] = r5; str r5, [sp, #4]
                        call(*callee)

    # ---- the stored addresses
    def test_an_address_in_a_register_or_two_in_one_word_is_not_asked_about(self):
        self.refused('receives a stack address in R0 while a local word holds one$',
                     before=(movs(2, 1), *LOAD, movs(1, 0), movs(2, 0)), zero=())   # r0 = a[1]
        self.attempt(before=(movs(0, 1), 0x4684))                                   # mov r12, r0: a number
        self.refused('receives a stack address in R12 while a local word holds one$', before=(add_sp(0, 2), 0x4684))
        # This callee can be walked: it reads the word a[0] and never r1.  The question names no register, so it is
        # not asked while r1 holds an address.
        reads = dict(own=(), end=(0x9a00, 0x2200, 0x4770))                          # ldr r2, [sp]; movs r2, #0; bx lr
        self.attempt(**reads)
        self.refused('; a stack address may be in R0-R3 or R12$', before=(add_sp(1, 3),), zero=(movs(0, 0), movs(2, 0)),
                     **reads)
        ranged = (*index(), add_sp(0, 2), add3(0, 0, 3), str_sp(0, 5))              # sp+20 = &t0[n]
        self.refused('a local word may hold more than one stack address$', before=ranged)
        self.attempt(before=(*index(), add_sp(0, 2), str_sp(0, 5)))

    def test_a_write_beyond_the_locals_through_a_stored_address_refuses(self):
        self.attempt(0x9801, 0x300c, 0x6002)                                        # a[0] + 12: the last local
        self.refused(ASKED, 0x9801, 0x3010, 0x6002)                                 # a[0] + 16: the saved r4

    def test_a_callee_that_writes_a_stored_address_refuses(self):
        self.refused(ASKED, 0x9201)                                                 # str r2, [sp, #4]
        self.refused(ASKED, 0x9801, 0x3808, 0x6002)                                 # r0 = a[0] - 8 = a; str r2, [r0]

    def test_a_callee_that_hands_an_address_back_refuses(self):
        self.refused(ASKED, 0x9801, end=(0x2300, 0xb001, 0x4770))                   # ldr r0, [sp, #4]: returns a[0]
        self.refused(ASKED, end=(0x2000, 0xb001, 0x4770))                           # its own dead frame address, in r3

    def test_a_callee_that_reads_part_of_an_address_refuses(self):
        self.refused(ASKED, 0xa801, 0x8800)                                         # add r0, sp, #4; ldrh r0, [r0]
        self.refused(ASKED, 0xa801, 0x7840)                                         # ... ldrb r0, [r0, #1]

    def test_a_callee_that_keeps_an_address_refuses(self):
        self.refused(ASKED, 0x9801, 0x4902, 0x6008, end=(*END, 0x0000, 0x0200))     # *(0x02000000) = a[0]

    def test_every_call_is_asked_about_on_its_own(self):
        zero = (movs(0, 0), movs(1, 0), movs(2, 0))
        def two(second):
            with patch.dict(fixture.CALLEES, {OTHER: [*OWN, *second, *END]}):
                return self.attempt(code=program(*zero, CALLED, *zero, OTHER))
        evidence, proof = two(())
        self.assertEqual([target for _, target in evidence['frame_words']['asked']], [CALLED, OTHER])
        (line,) = [line for line in proof.loop_replay_lines() if 'stack index frame words' in line]
        self.assertRegex(line, f'as they were: 0x{CALLED:08X} at 0x[0-9A-F]+, 0x{OTHER:08X} at 0x[0-9A-F]+$')
        with self.assertRaisesRegex(ValueError, f'callee 0x{OTHER:08X} may reach .*{ASKED}'):
            two((0x9201,))                                                          # str r2, [sp, #4]: a[0]

    # ---- what the callee may have written
    def test_a_write_through_a_stored_address_ends_what_was_known(self):
        # The owner's word t0 holds 3 and bounds an index; the callee writes 255 there through a[0].
        three = (movs(1, 3), str_sp(1, 2))
        use = (0x9b02, add_sp(0, 4), add3(0, 0, 3), ldrb(0, 0))                     # r3 = t0; r0 = (sp+16)[r3]
        zero = (movs(1, 0), str_sp(1, 4), str_sp(1, 5))
        self.attempt(before=zero, after=three, use=use)                             # written after the call: 3
        with self.assertRaises(ValueError):
            self.attempt(0x9801, 0x21ff, 0x6001, before=(*zero, *three), use=use)
        with self.assertRaises(ValueError):                                         # nor when nothing writes it
            self.attempt(before=(*zero, *three), use=use)

    def test_a_register_that_mirrors_a_word_forgets_it(self):
        # r5 = t0 before the call, the callee writes t0, then r5 <= 3 says nothing about t0.
        zero = (movs(1, 0), str_sp(1, 4), str_sp(1, 5))
        use = (cmpi(5, 3), b('hi', 'out'), 0x9b02, add_sp(0, 4), add3(0, 0, 3), ldrb(0, 0), label('out'))
        self.attempt(0x9801, 0x21ff, 0x6001, before=zero, after=(0x9d02,), use=use)             # r5 read after it
        with self.assertRaises(ValueError):
            self.attempt(0x9801, 0x21ff, 0x6001, before=(*zero, 0x9d02), use=use)

    # ---- records
    def test_a_refused_question_leaves_no_record_and_an_admitted_one_leaves_them_all(self):
        import callee_restores
        import stored_address_profile as rule
        _, proof = self.attempt()
        self.assertIn(CALLED, proof.callee_clobbers)
        self.assertIn(CALLED, proof.callee_trusted)
        call = (match.ROM_BASE + 0x20, CALLED, ((-40, -32), (-36, -28)), 'SSSS' + 'L' * 6)
        image = frozenset({(0x080109C8, 0x03005EE8)})
        proof.callee_clobbers.clear()
        for changed, reason in ((frozenset(), None), (frozenset({4}), 'R4 not proved unchanged')):
            answer = callee_restores.Survival(changed, None, frozenset(), image)
            with patch.object(callee_restores, 'survival', lambda *_, **options: answer if options == {'image': True} else None):
                before = proof._snapshot_ledgers()
                self.assertEqual(rule.refusal(proof, call), reason)
                self.assertEqual(proof._snapshot_ledgers(), before)
                if reason is None:
                    rule.record(proof, {call})
                    self.assertEqual(proof.iwram_image_calls, set(image))           # the report states the image premise
                    self.assertIn(CALLED, proof.callee_clobbers)
                else:
                    with self.assertRaisesRegex(ValueError, reason):
                        rule.record(proof, {call})


    @unittest.skipUnless(data_calls.tools_present(), 'fixed compiler and ARM tools required')
    def test_real_image_question_restores_ledgers_then_retains_cached_premise(self):
        # Use the actual assembled boot copy and preservation walker, not a synthetic Survival answer.
        import json
        import callee_restores
        import iwram_image_profile as iwram
        import stored_address_profile as rule
        import test_iwram_image as boot

        image_fixture = boot.IwramImageTests()
        image_fixture.setUp()
        self.addCleanup(image_fixture.doCleanups)
        image_fixture.build(f"push {{r4, lr}}\nldr r2, =0x{boot.TABLE + 12:08X}\nldr r2, [r2]\n"
                            f"movs r0, #0\nbl 0x{boot.R2:08X}\npop {{r4}}\npop {{r0}}\nbx r0\n.ltorg")
        proof = match.BufferCallProof(bytes(image_fixture.rom), json.dumps(image_fixture.entries).encode(),
                                     stack_arguments=True, loop_replay=True, bios_wrappers=True,
                                     dead_registers=True, call_via_targets=True)
        call = (boot.OWNER - 4, boot.OWNER, ((-32, -24), (-28, -20)), 'SSSSLLLL')
        saved = proof._snapshot_ledgers()
        with route_levels.switched(2):
            self.assertIsNone(rule.refusal(proof, call))
            self.assertEqual(proof._snapshot_ledgers(), saved)
            self.assertFalse(proof.iwram_image_calls)
            # The image-enabled answer survives as a fixed-ROM query cache; its premise must return too.
            answer = callee_restores.survival(proof, boot.OWNER, image=True)
            self.assertFalse(answer.changed)
            self.assertTrue(answer.image)
            rule.record(proof, {call})
            self.assertEqual(proof.iwram_image_calls, set(answer.image))
            lines = iwram.lines(proof)
            self.assertEqual(len(lines), 1)
            self.assertIn(iwram.POLICY_NAME, lines[0])
            self.assertIn(iwram.PREMISE, lines[0])
            payload = iwram.fingerprint_payload(proof)
            self.assertIsNotNone(payload)
            proof._restore_ledgers(saved)
            self.assertFalse(iwram.lines(proof))
            self.assertIsNone(iwram.fingerprint_payload(proof))
            # Reuse the same memoized preservation answer after another restore.
            rule.record(proof, {call})
            self.assertEqual(iwram.lines(proof), lines)
            self.assertEqual(iwram.fingerprint_payload(proof), payload)
            self.assertIn(boot.OWNER, proof.callee_clobbers)
            self.assertIn(boot.OWNER, proof.callee_trusted)
            # A fresh, non-speculative check must publish exactly the same dependencies and premises.
            import callee_saved_watch as watch
            fresh = match.BufferCallProof(bytes(image_fixture.rom), json.dumps(image_fixture.entries).encode(),
                                          stack_arguments=True, loop_replay=True, bios_wrappers=True,
                                          dead_registers=True, call_via_targets=True)
            rule.record(fresh, {call})
            self.assertIn(boot.OWNER, proof.dependencies)
            self.assertEqual(proof.dependencies, fresh.dependencies)
            self.assertEqual(proof._snapshot_ledgers(), fresh._snapshot_ledgers())
            self.assertEqual(watch.premise_lines(proof), watch.premise_lines(fresh))
            self.assertEqual(proof.iwram_image_watch_calls, fresh.iwram_image_watch_calls)
            self.assertEqual(iwram.lines(proof), iwram.lines(fresh))
            self.assertEqual(iwram.fingerprint_payload(proof), iwram.fingerprint_payload(fresh))


class RowTests(unittest.TestCase):
    def test_the_copy_row_compares_both_views(self):
        # No program was found in which core and analysis name two different local destinations: compared here only.
        import helper_effects_profile as effects
        from types import SimpleNamespace as Space
        number, exact = ('S', 0, 0xffffffff, 0), ('A', -8, -8, 32, False, -8, None)
        good = {0: exact, 1: number, 2: ('S', 4, 4, 32), 3: number, 12: number}
        analysis = Space(copies={0x100: (-8, 4)})
        def row(**change):
            return effects.copy(analysis, Space(regs={**good, **{int(k[1:]): v for k, v in change.items()}}), 0x100)
        self.assertTrue(row())
        for change in (dict(r0=('A', -12, -12, 32, False, -12, None)), dict(r0=('A', -8, -4, 2, True, -8, None)),
                       dict(r0=('S', -8, -8, 32)), dict(r1=exact), dict(r2=('S', 4, 5, 0)), dict(r2=('S', 8, 8, 32)),
                       dict(r3=exact), dict(r12=exact)):
            with self.subTest(**change):
                self.assertFalse(row(**change))

    def test_a_deferred_store_needs_both_addresses_exact_in_every_state(self):
        import stack_index_precondition_profile as sip, stack_index_frame_words_profile as words
        exact, ranged = ('A', -16, -16, 32, False, -16, None), ('A', -16, -12, 2, True, -16, ('entry', 4))
        for base, value, admitted in ((exact, exact, True), (ranged, exact, False), (exact, ranged, False)):
            analysis = words.FrameWordsAnalysis(b'\x00' * 8, 0x08010000, frozenset(), frozenset(), {},
                                                spills=frozenset({0x08010002}))
            analysis.check = True
            state = words.WordState(('L',) * 4, 0, [sip.TOP] * 16, [None] * 16, None)
            state.regs[0], state.regs[1] = base, value
            with self.subTest(base=base, value=value):
                if admitted:
                    analysis.access(state, 0x08010002, 0, 4, None, 4, False, 1)
                else:
                    with self.assertRaisesRegex(ValueError, 'is not of an exact address through an exact one'):
                        analysis.access(state, 0x08010002, 0, 4, None, 4, False, 1)


class TodayTests(unittest.TestCase):
    """With the mode off the same analysis runs in today's retry and must not take any of the new steps."""

    DIRECT = (add_sp(1, 3), str_sp(1, 1))                       # a[1] = t1 by `str r1, [sp, #4]`, as today allows

    def today(self, pattern, code):
        with self.assertRaisesRegex(ValueError, pattern) as caught:
            fixture.walk(code)
        return caught.exception

    def test_no_reload_through_a_ranged_address(self):
        self.today(HELD, program(second=self.DIRECT))
        attempt(program(second=self.DIRECT))

    def test_no_helper_row(self):
        one = (movs(2, 1), ands(2, 4), add_sp(0, 4), lsls(2, 2, 2), add3(0, 0, 2), movs(1, 0), str_imm(1, 0, 0))
        copying = program(add_sp(0, 4), 0x1c21, movs(2, 4), COPY, second=self.DIRECT, use=one)
        self.today('callee 0x081443FC receives a stack address in R0', copying)
        attempt(copying)

    def test_an_owner_that_today_s_retry_admits_is_not_admitted_at_this_level(self):
        # So no report can name level 2 for it, and its proof at level 0 names no level.
        _, proof = fixture.walk(fixture.FILL)
        self.assertNotIn(route_levels.line(2), proof.loop_replay_lines())
        with route_levels.switched(2), self.assertRaisesRegex(ValueError, 'admitted without route level 2$'):
            fixture.walk(fixture.FILL)

    def test_a_frame_that_needs_both_levels_refuses_at_each(self):
        # Level 1 keeps no address stored through another one; level 2 has no loop that reads both words at once.
        both = program(use=(movs(2, 1), ands(2, 4), *LOAD, *index(), add3(0, 0, 3), ldrb(0, 0)))
        for level in (0, 1, 2):
            with self.subTest(level=level), route_levels.switched(level), self.assertRaises(ValueError):
                fixture.walk(both)

    def test_the_other_level_takes_none_of_the_steps(self):
        import stored_address_profile as rule
        for level, on in ((0, False), (1, False), (2, True)):
            with self.subTest(level=level), route_levels.switched(level):
                self.assertIs(rule.active(), on)
        with route_levels.switched(1), self.assertRaises(ValueError):
            fixture.walk(program())

    def test_frame_words_at_today_s_level_name_no_level(self):
        # Stored addresses that today's analysis tracks (`str r1, [sp, #k]`), beside a variable store elsewhere.
        store = (movs(2, 1), ands(2, 4), add_sp(0, 4), lsls(2, 2, 2), add3(0, 0, 2), movs(1, 0), str_imm(1, 0, 0))
        evidence, proof = fixture.walk(owner(*TABLES, *FIRST, *self.DIRECT, *store, movs(0, 0), frame=24))
        self.assertEqual(evidence['frame_words']['pointer_words'], [-40, -36])
        self.assertNotIn('route_level', evidence['frame_words'])
        self.assertNotIn(route_levels.line(2), proof.loop_replay_lines())

    def test_no_store_through_an_alias_in_a_retry_that_has_started(self):
        started = (movs(2, 1), ands(2, 4), add_sp(0, 4), lsls(2, 2, 2), add3(0, 0, 2), movs(1, 0), str_imm(1, 0, 0))
        self.today(f'retry: {STORED}$', owner(*TABLES, *started, *FIRST, *SECOND, movs(0, 0), frame=24))

    def test_no_row_over_two_arrays(self):
        import stored_address_profile as rule
        def row(low, **change):
            return {'site': 1, 'bound': 4, 'array_sp': [low, low + 4], 'array_entry_sp': [low - 40, low - 36], **change}
        self.assertEqual(rule.merge_rows([row(8), row(8)]), row(8))
        self.assertIsNone(rule.merge_rows([row(8), row(12)]))
        with route_levels.switched(2):
            merged = rule.merge_rows([row(12), row(8)])
            self.assertEqual(merged, row(8, arrays=[[[8, 12], [-32, -28]], [[12, 16], [-28, -24]]]))
            self.assertEqual(rule.merge_rows([row(8), row(8)]), row(8))
            self.assertIsNone(rule.merge_rows([row(8), row(12, bound=3)]))


class PremiseRowTests(unittest.TestCase):
    """a[i][n] with n = r4, which nothing bounds: one premise row that names both tables."""

    T0, T1 = [-32, -28], [-28, -24]                             # entry-SP ranges of the two tables

    @staticmethod
    def code(*middle, last=1):
        return program(*middle, use=loop(*LOAD, add3(0, 0, 4), ldrb(0, 0), last=last))

    def rows(self, code):
        with self.assertRaises(ValueError) as caught:
            attempt(code)
        return caught.exception.__cause__.entry['rows']

    def test_the_row_names_every_table_and_the_entry_repeats_them(self):
        (row,) = self.rows(self.code())
        self.assertEqual((row['bound'], row['arrays']), (4, [self.T0, self.T1]))
        evidence, proof = attempt(self.code(), default_tests.entry([row]))
        (stated,) = evidence['preconditions']
        self.assertEqual([entry for _, entry in stated['arrays']], [self.T0, self.T1])
        text = next(line for line in default_index.lines(proof.stack_index_retry) if 'stack index premise' in line)
        self.assertIn('array sp+0x8..+0xc (entry_SP-0x20..-0x1c) and sp+0xc..+0x10 (entry_SP-0x1c..-0x18) s=1', text)

    def test_an_entry_with_other_tables_refuses(self):
        (row,) = self.rows(self.code())
        for name, arrays in (('one', [self.T0]), ('a third', [self.T0, self.T1, [-24, -20]]),
                             ('another', [self.T0, [-24, -20]])):
            text = 'list arrays only when a site indexes several' if name == 'one' else 'the entry differs'
            with self.subTest(arrays=name), self.assertRaisesRegex(ValueError, text):
                attempt(self.code(), default_tests.entry([dict(row, arrays=arrays)]))
        without = {key: value for key, value in row.items() if key != 'arrays'}
        with self.assertRaisesRegex(ValueError, 'the entry differs'):
            attempt(self.code(), default_tests.entry([without]))

    def test_a_row_that_names_a_value_is_not_asked_for_at_this_level(self):
        # r3 = the byte t0[0], which has no derivation; r0 = (sp+16)[r3].  Today's analysis asks for a row that names it.
        named = (movs(1, 0), str_sp(1, 4), str_sp(1, 5), add_sp(0, 2), ldrb(3, 0), add_sp(0, 4), add3(0, 0, 3), ldrb(0, 0))
        with self.assertRaises(ValueError) as caught:
            fixture.walk(program(second=TodayTests.DIRECT, use=named))
        self.assertIn('u8[entry_SP-0x20]', caught.exception.__cause__.entry['rows'][0]['expression'])
        with self.assertRaisesRegex(ValueError, 'index has no defined source') as caught:
            attempt(program(use=named))
        self.assertFalse(hasattr(caught.exception.__cause__, 'entry'))

    def test_a_malformed_entry_is_not_hidden_behind_today_s_refusal(self):
        (row,) = self.rows(self.code())
        good = default_tests.entry([row])
        for name, premises in (('arrays', default_tests.entry([dict(row, arrays=[self.T0])])),
                               ('two of one key', good[:-1] + b', ' + good[1:]), ('no object', b'[]'),
                               ('key', good.replace(b'"0x08010000"', b'"0x8010000"'))):
            with self.subTest(malformed=name), self.assertRaisesRegex(ValueError, 'stack index premise') as caught:
                self.assertNotEqual(premises, good)
                attempt(self.code(), premises)
            self.assertRegex(route_levels.REFUSED + str(caught.exception), route_levels.ROWS)

    def test_one_table_keeps_today_s_row(self):
        (row,) = self.rows(self.code(last=0))
        self.assertEqual(set(row), {'site', 'expression', 'bound'})

    def test_tables_of_two_sizes_have_no_common_row(self):
        with self.assertRaisesRegex(ValueError, HELD):          # t1 is 8 initialised bytes long here
            attempt(self.code(movs(1, 0), str_sp(1, 4)))


# The same shape as a callee: the owner passes the address of a local in r1 and an index in r0.  The callee keeps two
# tables and their addresses in its own frame, reads a[i][r0 & 3] in two passes and stores each byte through r1.
CALLEE = '''push {r4, lr}
sub sp, #16
movs r2, #0
str r2, [sp, #8]
str r2, [sp, #12]
movs r4, #3
ands r4, r0
add r2, sp, #8
str r2, [sp]
@SECOND@
movs r3, #0
1: lsls r2, r3, #2
add r2, sp
ldr r2, [r2]
adds r2, r2, r4
ldrb r2, [r2]
strb r2, [r1]
adds r3, #1
cmp r3, #1
bls 1b
movs r2, #0
movs r3, #0
add sp, #16
pop {r4}
pop {r1}
bx r1'''


class WalkedCalleeTests(callee_tests.fixtures.Fixtures):
    """The rule in the retry of a walked callee (callee_stack_index_profile)."""

    def walked(self, second):
        with route_levels.switched(2):
            return self.walk(callee_tests.owner(), CALLEE.replace('@SECOND@', second))

    def test_a_callee_with_its_own_tables_is_admitted(self):
        proof = self.walked('add r2, sp, #12\nmov r3, sp\nstr r2, [r3, #4]')
        (key,) = proof.callee_index_retries
        self.assertIn(STORED, key)
        self.assertIn('"reloads":', key)
        self.assertEqual(proof.loop_replay_lines().count(route_levels.line(2)), 1)
        with self.assertRaisesRegex(ValueError, f'buffer callee 0x{callee_tests.CALLEE:08X}: {STORED}$'):
            self.walk(callee_tests.owner(), CALLEE.replace('@SECOND@', 'add r2, sp, #12\nmov r3, sp\nstr r2, [r3, #4]'))

    def routed(self, callee, level):
        """The owner's walk as match.py makes it (default_stack_index_profile.walk), at one route level."""
        self.build(callee_tests.owner(), callee)
        def make():
            return match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True, forward_slots=True,
                                         dead_registers=True)
        def run(proof):
            return match.verify_leaf_instructions(self.body, match.ROM_BASE, True, buffer_proof=proof,
                                                  call_resolver=proof.target, incoming_narrow_reads=True)
        with route_levels.switched(level):
            return default_index.walk(make, run, self.body, match.ROM_BASE, None)[1]

    def test_a_callee_admits_nothing_at_this_level_that_the_owner_does_not_need(self):
        second = 'add r2, sp, #12\nmov r3, sp\nstr r2, [r3, #4]'
        reads = CALLEE.replace('@SECOND@', second)
        self.assertEqual(self.routed(reads, 2).loop_replay_lines().count(route_levels.line(2)), 1)
        # This callee overwrites r1 unread: today's dead-register rule admits the call over the callee's refusal.
        unread = reads.replace('strb r2, [r1]', 'nop').replace('sub sp, #16', 'sub sp, #16\nmovs r1, #0')
        self.assertNotIn(route_levels.line(2), self.routed(unread, 0).loop_replay_lines())
        with self.assertRaisesRegex(ValueError, '^admitted without route level 2$'):
            self.routed(unread, 2)

    def test_the_check_without_the_level_includes_the_retry(self):
        # No program was found for this order; the walk and the retry are stand-ins.  At level 0 the walk stops at an
        # ordinary trigger, and the retry then admits, or not.
        import stored_address_profile as rule
        def run(proof):
            if route_levels.active() == 0:
                raise ValueError('unsupported stack-alias use or escape')
            return 'walked'
        def refuse(*arguments):
            raise ValueError('refused')
        named = patch.object(rule, 'lines', lambda proof: [route_levels.line(2)] if route_levels.active() == 2 else [])
        with named, route_levels.switched(2):
            with patch.object(default_index, 'retry', refuse):
                self.assertEqual(default_index.walk(object, run, b'', 0, None)[0], 'walked')
            with patch.object(default_index, 'retry', lambda *arguments: ('retried', object())), \
                    self.assertRaisesRegex(ValueError, '^admitted without route level 2$'):
                default_index.walk(object, run, b'', 0, None)

    def test_a12_the_caller_s_address_in_the_array_refuses(self):
        for name, second in (('through an alias', 'add r2, sp, #12\nmov r3, sp\nstr r2, [r3, #4]\nstr r1, [r3, #4]'),
                             ('directly', 'add r2, sp, #12\nmov r3, sp\nstr r2, [r3, #4]\nstr r1, [sp, #4]')):
            with self.subTest(store=name), self.assertRaisesRegex(
                    ValueError, f'callee stack-index retry: stack index: {HELD}'):
                self.walked(second)


class ModeTests(unittest.TestCase):
    def test_the_mode_ends_on_every_way_out(self):
        import stored_address_profile as rule
        first, second = program(), fixture.FILL
        plain = fixture.walk(second)[0]
        for order in ((first, second), (second, first)):
            with self.subTest(first=order[0] is first):
                with self.assertRaises(KeyError), route_levels.switched(2):
                    with contextlib.suppress(ValueError):
                        fixture.walk(order[0])
                    raise KeyError
                self.assertFalse(rule.active())
                for code in order:
                    if code is first:
                        with self.assertRaisesRegex(ValueError, f'^{STORED}$'):
                            fixture.walk(code)
                    else:
                        self.assertEqual(fixture.walk(code)[0], plain)

    def test_the_switched_off_rule_changes_nothing(self):
        import stored_address_profile as rule
        with patch.object(rule.POLICY, 'enabled', False), self.assertRaisesRegex(ValueError, f'^{STORED}$'):
            attempt(program())


SOURCE = '''typedef unsigned char u8;
typedef unsigned int u32;
extern void func_08000400(u32 value);
u32 func_08000200(u32 n)
{
    u8 first[4], second[4];
    u8 *tables[2];
    u32 sum;
    u8 i;                       /* a u8 counter keeps tables[i] an index; a u32 one becomes `ldmia r2!` */

    first[0] = 1; first[1] = 2; first[2] = 3; first[3] = 4;
    second[0] = 5; second[1] = 6; second[2] = 7; second[3] = 8;
    tables[0] = first;
    tables[1] = second;
    sum = 0;
    for (i = 0; i < 2; i++)
        sum += tables[i][n & 3];
    func_08000400(sum);
    return sum;
}
'''


@unittest.skipUnless(data_calls.tools_present(), 'fixed compiler and ARM tools required')
class NativeTests(unittest.TestCase):
    """Compiled C through match.py as a program: its report, --check-report, and the replay CI uses."""

    def setUp(self):
        scratch = Path(os.environ.get('FFTA_TEST_SCRATCH', ROOT / 'build'))
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix='stored_address_native_', dir=scratch)
        self.addCleanup(directory.cleanup)
        self.root = data_calls.build(Path(directory.name) / 'tables', SOURCE, [('func_08000400', 'bx lr')])

    def replays(self, report):
        with patch.dict(os.environ, FFTA_ROM=str(self.root / 'baserom.bin')):
            return evidence.report_matches(report, self.root, data_calls.A)

    def test_two_tables_match_check_and_replay_and_no_line_can_go(self):
        code, output, report = data_calls.run(self.root)
        self.assertEqual(code, 0, output)
        self.assertIn('verdict MATCH - byte identical', output)
        lines = report.splitlines()
        self.assertEqual(lines.count(route_levels.line(2)), 1)
        words, = (line for line in lines if 'stored addresses read back through a ranged address' in line)
        self.assertTrue(self.replays(report))
        checked = subprocess.run([sys.executable, str(ROOT / 'tools/match.py'), '--root', str(self.root), '--check-report',
                                  '0x08000200'], capture_output=True, text=True, timeout=600,
                                 env=dict(os.environ, FFTA_ROM=str(self.root / 'baserom.bin'), PYTHONDONTWRITEBYTECODE='1'))
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        for edited in (report.replace(route_levels.line(2) + '\n', ''), report.replace(words + '\n', ''),
                       report.replace(words, words.replace(' holds entry_SP-', ' holds entry_SP-0', 1)),
                       report.replace('route level: 2 ', 'route level: 1 ')):
            self.assertNotEqual(edited, report)
            self.assertFalse(self.replays(edited))


if __name__ == '__main__':
    unittest.main()
