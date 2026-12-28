"""A variable stack index that only loads, beside a local word that holds a stack address (route level 1).

The frame walk refuses a held stack address under a variable-index policy, because a store through the index could
overwrite it unseen.  Level 1 of the default route, tried only after the whole route refused, keeps the held address
when every variable access of the frame is a load clear of every word that ever held one.  Each attack here refuses at
every level; the control beside it is admitted at level 1 only."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
import threading
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'tests'), str(ROOT / 'tools')]
import bios_wrapper_summary_profile as bios
import division_premise_profile as division_premise
import match
import match_evidence as evidence
import resource_abort
import route_levels
import signed_remainder_leaf_profile as remainder_leaf
import stack_index_precondition_profile as stack_index
import test_copy_helper_summary as copy_tests
import test_data_buffer_calls as data_calls
import test_default_stack_index as retry_tests

EXCLUSION = 'variable stack indices exclude pointer-bearing or return-carrying local words'
# push {r4, r5, lr}; sub sp, #32; r4 = r0 (heap); r5 = r1 & 3; table at sp+8 and the words sp+12, sp+16 hold 5
ENTRY = (0xb530, 0xb088, 0x1c04, 0x2203, 0x400a, 0x1c15, 0x2305, 0x9302, 0x9303, 0x9304)
EXIT = (0x2000, 0x2100, 0x2200, 0x2300, 0xb008, 0xbc30, 0xbc02, 0x4708)
# A callee that addresses its own frame: the core inspects it, the frame-words walk of callees refuses it, so a word
# held across the call is what today's route refuses.
CALLEE = 0x08014000
CPUSET = 0x0814186C
OWN_FRAME = (0xb500, 0xb081, 0x2001, 0x4669, 0x6008, 0x6808, 0xb001, 0xbc02, 0x4708)
HOLD = (0xa904, 0x9105, CALLEE)                         # r1 = sp+16; str r1, [sp, #20]; bl: the held word
RELOAD = (0x9b05,)                                      # ldr r3, [sp, #20]
WORDS = (0x00ad,)                                       # lsls r5, r5, #2: a word index


def load(at, word=False):
    """r2 = sp + at; ldrb or ldr r0, [r2, r5]; str r0, [r4]"""
    return (0xaa00 | at // 4, 0x5950 if word else 0x5d50, 0x6020)


def store(at, word=False):
    """r2 = sp + at; strb or str r5, [r2, r5]"""
    return (0xaa00 | at // 4, 0x5155 if word else 0x5555)


def body(*middle):
    return [*ENTRY, *middle, *EXIT]


def loop(passes, *access):
    """r5 counts the passes and r3 follows it uncompared, so only the pass-by-pass analysis knows r3's range:
    r5 = r3 = 0; r2 = sp + 8; do { access; r3++; r5++; } while (r5 != passes)"""
    return (0x2500, 0x2300, 0xaa02, *access, 0x3301, 0x3501, 0x2d00 | passes, 0xd100 | -(len(access) + 5) & 0xff)




class RuleTests(unittest.TestCase):
    """the walk with level 1 switched on, against the walk as it is"""

    def setUp(self):
        self.enterContext(patch.dict(copy_tests.CALLEES, {CALLEE: OWN_FRAME}))

    def refusal(self, code, level):
        """the walk's refusal at a level, or None when it admits"""
        with route_levels.switched(level):
            try:
                retry_tests.walk(code)
            except ValueError as error:
                return str(error)
        return None

    def assert_level_one_only(self, code):
        self.assertIsNotNone(self.refusal(code, 0))
        self.assertIsNone(self.refusal(code, 1))

    def assert_never(self, code, text=None):
        for level in (0, 1):
            with self.subTest(level=level):
                found = self.refusal(code, level)
                self.assertIsNotNone(found)
                if level and text:
                    self.assertIn(text, found)

    def test_a_load_clear_of_the_held_word_is_admitted(self):
        self.assert_level_one_only(body(*HOLD, *load(8)))
        # up to the byte before the held word, and from the byte after it
        self.assert_level_one_only(body(*HOLD, *load(16)))
        self.assert_level_one_only(body(0x9306, *HOLD, *load(24)))

    def test_a_load_that_touches_the_held_word_refuses(self):
        self.assert_never(body(*HOLD, *load(20)), 'held')
        # sp+8 with a word index 0..3 reaches sp+8..sp+23: the held word is its last word
        self.assert_never(body(*HOLD, *WORDS, *load(8, word=True)), 'held')

    def test_one_shared_byte_is_enough(self):
        # r2 = sp + 17 or sp + 23: the last byte read is the held word's first, the first byte read is its last
        for at, last in ((16, 1), (20, 3)):
            with self.subTest(at=at):
                self.assert_never(body(0x9306, *HOLD, 0xaa00 | at // 4, 0x3200 | last, 0x5d50, 0x6020),
                                  'which held a stack address')
        self.assert_level_one_only(body(0x9306, *HOLD, 0xaa05, 0x3204, 0x5d50, 0x6020))

    def test_a_word_that_held_an_address_only_earlier_or_later_still_counts(self):
        # sp+20 gets a number back before sp+12 gets an address
        self.assert_never(body(*HOLD, 0x2305, 0x9305, 0xa904, 0x9103, CALLEE, *load(20)), 'which held a stack address')
        self.assert_never(body(*HOLD, 0x2305, 0x9305, *load(20)), 'held')
        self.assert_never(body(0x9305, *load(20), *HOLD, *RELOAD), 'held')

    def test_a_variable_store_refuses_even_beside_the_held_word(self):
        # strictness: a byte store into the table cannot reach the held word, and is refused all the same
        self.assert_never(body(*HOLD, *store(8)), 'load')
        self.assert_never(body(*HOLD, *load(8), *store(8)), 'load')

    def test_a_reloaded_address_that_is_indexed_refuses_as_today(self):
        # adds r0, r3, r5; strb r5, [r0]: the core sees an address, the analysis a number
        found = self.refusal(body(*HOLD, *load(8), *RELOAD, 0x1958, 0x7005), 1)
        self.assertIn('deferred index addition has no stack-derived operand', found or 'admitted')
        # ldrb r0, [r3, r5]
        found = self.refusal(body(*HOLD, *load(8), *RELOAD, 0x5d58), 1)
        self.assertIn('deferred access lacks one stack-derived base and a scalar index', found or 'admitted')

    def test_an_exact_use_of_the_reloaded_address_stays_allowed(self):
        self.assert_level_one_only(body(*HOLD, *load(8), *RELOAD, 0x781a))      # ldrb r2, [r3]

    def test_a_premised_load_needs_its_reviewed_row(self):
        # r5 = r1 & 15; the table is sp+24..sp+31, above the held word
        wide = (*ENTRY[:3], 0x230f, 0x4019, 0x1c0d, *ENTRY[6:], 0x9306, 0x9307)
        code = [*wide, *HOLD, *load(24), *EXIT]
        with route_levels.switched(1):
            rows = retry_tests.premise_rows(code)
            self.assertEqual([row['bound'] for row in rows], [8])
            _, proof, _ = retry_tests.walk(code, premises=retry_tests.entry(rows))
            self.assertEqual(len(proof.stack_index_retry['evidence']['preconditions']), 1)
            with self.assertRaises(ValueError):
                retry_tests.walk(code, premises=retry_tests.entry([dict(rows[0], bound=9)]))
        with self.assertRaises(ValueError):
            retry_tests.walk(code, premises=retry_tests.entry(rows))

    def test_a_premised_array_that_covers_the_held_word_refuses_before_a_row_is_asked_for(self):
        code = [*ENTRY[:3], 0x230f, 0x4019, 0x1c0d, *ENTRY[6:], *HOLD, *load(8), *EXIT]
        found = self.refusal(code, 1)
        self.assertIn('which held a stack address', found or 'admitted')
        self.assertNotIn('need a reviewed entry', found)

    def test_every_load_width_is_measured_to_its_last_byte(self):
        self.assert_level_one_only(body(*HOLD, 0xaa02, 0x5750, 0x6020))                 # ldrsb over sp+8..sp+11
        self.assert_never(body(*HOLD, 0xaa05, 0x5750, 0x6020), 'which held a stack address')
        # halfword index 0..3: from sp+12 the last byte is sp+19, from sp+16 it is sp+23
        self.assert_level_one_only(body(*HOLD, 0x006d, 0xaa03, 0x5b50, 0x6020))
        self.assert_never(body(*HOLD, 0x006d, 0xaa04, 0x5b50, 0x6020), 'which held a stack address')

    def test_each_of_two_held_words_counts(self):
        two = (*HOLD, 0xa904, 0x9103, CALLEE)                                           # sp+12 holds sp+16 as well
        self.assert_level_one_only(body(*two, *load(16)))
        self.assert_never(body(*two, *load(12)), 'which held a stack address')
        self.assert_never(body(*two, *load(20)), 'which held a stack address')
        with route_levels.switched(1):
            _, proof, _ = retry_tests.walk(body(*two, *load(16)))
        self.assertIn('hold a stack address at some point: entry_SP-0x20, entry_SP-0x18; every variable ',
                      '\n'.join(retry_tests.default_index.lines(proof.stack_index_retry)))

    def test_a_return_address_in_a_local_word_still_refuses(self):
        self.assert_level_one_only(body(*HOLD, *load(8)))
        saved = (0x9b0a, 0x9306, 0x2300)                                # ldr r3, [sp, #40] (saved LR); str r3, [sp, #24]
        live = (0x4673, 0x9306, 0x2300)                                 # mov r3, lr; str r3, [sp, #24]
        for code in (body(*saved, *HOLD, *load(8)), body(*live, *HOLD, *load(8)), body(*HOLD, *load(8), *saved),
                     body(*saved, CALLEE, *load(8))):
            with self.subTest(code=code):
                self.assert_never(code, EXCLUSION)

    def test_a_variable_block_transfer_refuses(self):
        # r2 = sp + 8 + r5 * 4; ldmia r2!, {r0} / stmia r2!, {r0}
        for transfer in ((0xca01, 0x6020), (0x2000, 0xc201)):
            with self.subTest(transfer=transfer):
                self.assert_never(body(*HOLD, *WORDS, 0xaa02, 0x1952, *transfer), 'block transfer')

    def test_an_address_stored_through_another_stack_address_is_no_part_of_this_level(self):
        # r1 = sp + 16, stored to sp+20 by str r1, [r3], by stmia r3!, {r1} and by str r1, [r3, r2]
        for spill in ((0xab05, 0x6019), (0xab05, 0xc302), (0xab04, 0x2204, 0x5099, 0x2200)):
            with self.subTest(spill=spill):
                self.assert_never(body(0xa904, *spill, CALLEE, *load(8)), 'stack aliases cannot be stored or spilled')

    def test_the_ranges_of_all_loop_passes_together_are_what_counts(self):
        read = (0x5cd0, 0x6020)                                                 # ldrb r0, [r2, r3]; str r0, [r4]
        code = body(*HOLD, *loop(12, *read))                                    # sp+8..sp+19, up to the held word
        self.assert_level_one_only(code)
        with route_levels.switched(1):
            _, proof, _ = retry_tests.walk(code)
        self.assertIn('pass_partitions', proof.stack_index_retry['evidence'])
        self.assertIn('* buffer stack index held words: local words that hold a stack address at some point: '
                      'entry_SP-0x18; every variable stack access of the function is a load, and none of the ranges '
                      'above touches them',
                      retry_tests.default_index.lines(proof.stack_index_retry))
        # one pass more reads the held word's first byte; the refusal shown is the one before the passes were kept apart
        self.assert_never(body(*HOLD, *loop(13, *read)), 'no premise can be stated')
        # a store whose index is exact on every single pass is a variable store all the same
        self.assert_never(body(*HOLD, *loop(4, 0x54d3)), 'no premise can be stated')            # strb r3, [r2, r3]

    def test_a_premise_row_that_names_a_value_is_no_part_of_this_level(self):
        # r0 is spilled to sp+24 and reloaded: ldr r1, [sp, #24]; ldrb r5, [r1]; the table is sp+8..sp+19
        index = (0x9906, 0x780d)
        named = body(0x9406, *index, *load(8))
        self.assertIn('R1@0x', self.refusal(named, 0) or 'admitted')            # asked for without a held word
        self.assert_never(body(0x9406, *HOLD, *index, *load(8)), 'index has no defined source')
        with patch.object(retry_tests.default_index.IndexPolicy, 'clear_of_held', lambda *arguments: None):
            self.assertIn('R1@0x', self.refusal(body(0x9406, *HOLD, *index, *load(8)), 1) or 'admitted')

    def test_an_address_that_only_one_path_has_counts_as_one(self):
        def maybe(register, word):                  # register = r4 (heap); if (r5) register = sp + 4 * word
            return 0x1c20 | register, 0x2d00, 0xd000, 0xa800 | register << 8 | word
        clear = (0x2000, 0x2100, 0x2300)
        # sp+20 holds an address, and a number is stored over it on one path only
        overwritten = (*HOLD, *maybe(3, 5), 0x601d, *clear)
        self.assert_level_one_only(body(*overwritten, *load(8)))
        self.assert_never(body(*overwritten, *load(20)), 'which held a stack address')
        # the address reaches sp+20 on one path only
        possible = (0x9305, *maybe(1, 4), 0x9105, CALLEE, *clear)
        self.assert_level_one_only(body(*possible, *load(8)))
        self.assert_never(body(*possible, *load(20)), 'which held a stack address')
        # an address stored through such an address, and a variable load from one
        self.assert_never(body(0xa904, *maybe(3, 5), 0x6019, CALLEE, *clear, *load(8)),
                          'stack aliases cannot be stored or spilled')
        self.assert_never(body(*HOLD, *maybe(3, 2), 0x5d58, 0x6020), 'lacks one stack-derived base')
        # sp+24 is written only through one: it does not count as initialised
        self.assert_never(body(*HOLD, *maybe(3, 6), 0x601d, *clear, *load(24)), 'uninitialised')

    def test_a_proved_range_of_a_call_result_counts_as_the_analysis_s_own(self):
        # stack_index_call_results_profile: a leaf that returns R0 & 3 bounds the index; no premise, no name.
        leaf = 0x08014200
        index = (0x6820, leaf, 0x1c05)                          # ldr r0, [r4]; bl leaf; adds r5, r0, #0
        with patch.dict(copy_tests.CALLEES, {leaf: [0x2103, 0x4008, 0x4770]}):
            self.assert_level_one_only(body(*HOLD, *index, *load(8)))
            with route_levels.switched(1):
                _, proof, _ = retry_tests.walk(body(*HOLD, *index, *load(8)))
            evidence_found = proof.stack_index_retry['evidence']
            self.assertIn('call_results', evidence_found)
            self.assertEqual(evidence_found['preconditions'], [])
            # the same range over the held word, a store, and a held address handed to the leaf as its argument
            self.assert_never(body(*HOLD, *index, *load(20)))
            self.assert_never(body(*HOLD, *index, *store(8)))
            self.assert_level_one_only(body(0x9306, *HOLD, *index, *load(16)))
            reloaded = (*RELOAD, 0x1c18, leaf, 0x1c05)          # r0 = the held address; bl leaf; r5 = r0
            self.assertIsNotNone(self.refusal(body(*HOLD, *reloaded, *load(20)), 1))
        with patch.dict(copy_tests.CALLEES, {leaf: [0x210f, 0x4008, 0x4770]}):      # R0 & 15: sp+8..sp+23
            self.assert_never(body(*HOLD, *index, *load(8)))

    def test_the_level_is_off_outside_its_switch(self):
        code = body(*HOLD, *load(8))
        first = self.refusal(code, 0)
        self.assertIsNone(self.refusal(code, 1))
        self.assertEqual((self.refusal(code, 0), self.refusal(code, 2)), (first, first))
        self.assertEqual(route_levels.active(), 0)


class ProgramTests(unittest.TestCase):
    """small programs (readonly_index_programs.json) with the answer each must get at level 0 and at level 1

    They hold, move, reload, return and overwrite a stack address around a variable index."""
    OWNER = 0x08300000

    def answer(self, code, level):
        spans = {int(address, 16): bytes.fromhex(text) for address, text in code.items()}
        spans[CPUSET] = bios.WRAPPERS[CPUSET][2]
        base = copy_tests.environment([0x4770])
        rom = bytearray(base['rom']).ljust(0x400000, b'\0')
        rows = [row for row in json.loads(base['mapping']) if int(row['rom'], 16) not in spans]
        for address, data in spans.items():
            rom[address - match.ROM_BASE:address - match.ROM_BASE + len(data)] = data
            rows.append({'rom': f'0x{address:08X}', 'end': f'0x{address + len(data):08X}', 'mode': 'thumb'})
        mapping = json.dumps(sorted(rows, key=lambda row: row['rom'])).encode()
        data = spans[self.OWNER]

        def make_proof():
            # the options of match.py's default route
            return match.BufferCallProof(bytes(rom), mapping, stack_arguments=True, loop_replay=True,
                                         bios_wrappers=True, copy_helper_index=base['index'],
                                         switch_callee_index=base['index'], dead_registers=True,
                                         call_via_targets=True, forward_slots=True)

        def run(proof):
            return match.verify_leaf_instructions(data, self.OWNER, True, buffer_proof=proof,
                                                  call_resolver=proof.target, incoming_narrow_reads=True)
        with route_levels.switched(level):
            try:
                retry_tests.default_index.walk(make_proof, run, data, self.OWNER, None)
            except ValueError as error:
                return str(error)
        return None

    def test_each_program_gets_its_answer_at_both_levels(self):
        programs = json.loads((Path(__file__).parent / 'readonly_index_programs.json').read_text())
        self.assertEqual([sum(program['admitted'] == wanted for program in programs) for wanted in
                          ([True, True], [False, True], [False, False], [True, False])], [1, 5, 30, 16])
        for program in programs:
            for level in (0, 1):
                with self.subTest(program=program['name'], level=level):
                    refusal = self.answer(program['code'], level)
                    self.assertEqual(refusal is None, program['admitted'][level], refusal)
                    if level and refusal:
                        self.assertIn(program['refusal'], refusal)

    def test_a_walked_callee_gets_no_level(self):
        # The report names the owner's held words only.  The callee has the table and a held word of its own, and is
        # inspected because its owner hands it a stack address in r2; as an owner it is admitted at level 1.
        callee = 0x08302800
        owner = [0xb500, 0xb081, 0x2200, 0x9200, 0x466a, callee, 0x2000, 0xb001, 0xbc02, 0x4708]
        for hold, answers in ((HOLD[:2], (True, False)), (HOLD, (False, True))):         # without and with the call
            table = body(*hold, *load(8))
            code = {f'0x{address:08X}': copy_tests.assemble(address, tokens).hex() for address, tokens in
                    ((self.OWNER, owner), (callee, [0x7813, *table]), (CALLEE, OWN_FRAME))}
            alone = {**code, f'0x{self.OWNER:08X}': copy_tests.assemble(self.OWNER, table).hex()}
            for level in (0, 1):
                with self.subTest(hold=hold, level=level):
                    self.assertEqual(self.answer(alone, level) is None, answers[level])
                    found = self.answer(code, level)
                    self.assertEqual(found is None, answers[0], found)
                    if found:
                        self.assertIn('callee stack-index retry: ', found)
                        self.assertNotIn('read-only index', found)


class LevelTests(unittest.TestCase):
    """route_levels.run on a route whose answer at each level the test chooses"""

    def run_levels(self, answers, levels=None):
        """(result or exit code, levels run) of a route that returns or raises answers[level]"""
        seen = []

        def route():
            seen.append(route_levels.active())
            answer = answers[route_levels.active()]
            if isinstance(answer, BaseException):
                raise answer
            return answer
        levels = levels or (route_levels.Level(1, 'one', lambda text: 'first' in text),
                            route_levels.Level(2, 'two', lambda text: 'first' in text or 'other' in text))
        with patch.object(route_levels, 'LEVELS', levels):
            try:
                return route_levels.run(route), seen
            except SystemExit as stop:
                return stop.code, seen
            finally:
                self.assertEqual(route_levels.active(), 0)

    REFUSED = [SystemExit(f'compile failed:\n{text}') for text in ('first', 'second', 'third')]

    def test_the_read_only_index_is_tried_after_the_owner_s_own_index_retry_only(self):
        trigger = route_levels.READ_ONLY_INDEX.trigger
        self.assertTrue(trigger(f'compile failed:\nx; default stack-index retry: {EXCLUSION}'))
        self.assertFalse(trigger(f'compile failed:\nx; callee stack-index retry: {EXCLUSION}'))
        self.assertFalse(trigger('compile failed:\nunsupported stack-alias use or escape'))

    def test_an_admitted_route_tries_no_level(self):
        self.assertEqual(self.run_levels([0, 0, 0]), (0, [0]))

    def test_levels_run_in_order_one_at_a_time_and_the_first_admission_wins(self):
        self.assertEqual(self.run_levels([self.REFUSED[0], 0, 0]), (0, [0, 1]))
        self.assertEqual(self.run_levels([*self.REFUSED[:2], 0]), (0, [0, 1, 2]))

    def test_the_first_refusal_stands_when_no_level_admits(self):
        self.assertEqual(self.run_levels(self.REFUSED), ('compile failed:\nfirst', [0, 1, 2]))

    def test_a_trigger_sees_the_first_refusal_only(self):
        self.assertEqual(self.run_levels([SystemExit('compile failed:\nother'), 0, 0]), (0, [0, 2]))
        self.assertEqual(self.run_levels([SystemExit('compile failed:\nnone'), 0, 0]), ('compile failed:\nnone', [0]))

    def test_a_request_for_rows_is_shown_and_ends_the_run(self):
        wanted = 'compile failed:\nfirst: need a reviewed entry in config/stack_index_premises.json'
        self.assertEqual(self.run_levels([SystemExit(wanted), 0, 0]), (wanted, [0]))
        self.assertEqual(self.run_levels([self.REFUSED[0], SystemExit(wanted), 0]), (wanted, [0, 1]))

    def test_invalid_premise_files_are_named_and_stop_at_the_level_that_reads_them(self):
        # An unknown row field remains invalid when the supported schema gains multi-array rows.
        future = {'site': '0x080F4D44', 'expression': '(u32)((0 + u8[entry_R2]@0x080F4D3C) + 0)',
                  'bound': 4, 'array_bounds': [[-68, -64], [-64, -60]]}
        snapshots = {
            'future row': json.dumps({'0x080F4C6C': {'review': 'fixture', 'rows': [future]}}),
            'duplicate key': '{"0x080F4C6C": {}, "0x080F4C6C": {}}',
            'malformed JSON': '{',
            'noncanonical key': '{"0x080f4c6c": {}}',
            'unreviewed entry': '{"0x080F4C6C": {"review": "", "rows": []}}',
        }
        for name, snapshot in snapshots.items():
            with self.subTest(input=name), self.assertRaises(ValueError) as caught:
                stack_index.parse_premises(snapshot)
            diagnostic = str(caught.exception)
            self.assertTrue(diagnostic.startswith('config/stack_index_premises.json: '), diagnostic)
            if name == 'future row':
                self.assertIn('stack index premise rows of 0x080F4C6C are exactly site, expression, bound', diagnostic)
            for at in (0, 1):
                seen = []

                def route():
                    seen.append(route_levels.active())
                    if route_levels.active() != at:
                        raise self.REFUSED[0]
                    try:
                        stack_index.parse_premises(snapshot)
                    except ValueError as error:
                        raise SystemExit(route_levels.REFUSED + str(error)) from error
                    return 0

                levels = (route_levels.Level(1, 'fixture', lambda text: True),)
                with self.subTest(input=name, level=at), patch.object(route_levels, 'LEVELS', levels), \
                        self.assertRaises(SystemExit) as stopped:
                    route_levels.run(route)
                self.assertEqual(stopped.exception.code, route_levels.REFUSED + diagnostic)
                self.assertEqual(seen, list(range(at + 1)))
                self.assertEqual(route_levels.active(), 0)

    def test_valid_and_unrelated_premise_rows_keep_their_parsed_values(self):
        row = {'site': '0x080F9B84', 'expression': '(u32)entry_R0', 'bound': 4}
        entry = {'review': 'fixture', 'rows': [row]}
        self.assertEqual(stack_index.parse_premises(None), {})
        self.assertEqual(stack_index.parse_premises(b'{}'), {})
        self.assertEqual(stack_index.parse_premises(json.dumps({'0x080F9B14': entry})), {0x080F9B14: entry})
        other = {'review': 'another reviewed fixture', 'rows': [dict(row, site='0x08000210')]}
        self.assertEqual(stack_index.parse_premises(json.dumps({'0x080F9B14': entry, '0x08000200': other})),
                         {0x080F9B14: entry, 0x08000200: other})
        arrays = {'review': 'multi-array fixture', 'rows': [
            dict(row, arrays=[[-68, -64], [-64, -60]])]}
        self.assertEqual(stack_index.parse_premises(json.dumps({'0x080F9B14': arrays})),
                         {0x080F9B14: arrays})
        # An ordinary analysis refusal mentioning premises still allows a later level to prove the bound.
        ordinary = SystemExit('compile failed:\nstack index premise bound is not proved by this route')
        self.assertEqual(self.run_levels([self.REFUSED[0], ordinary, 0]), (0, [0, 1, 2]))
        self.assertEqual(self.run_levels([self.REFUSED[0], ordinary, self.REFUSED[2]]),
                         ('compile failed:\nfirst', [0, 1, 2]))

    def test_premise_parser_does_not_relabel_non_validation_errors(self):
        for error in (TypeError('parser bug'), resource_abort.ResourceAbort('no verdict')):
            with self.subTest(error=type(error).__name__), patch.object(stack_index.json, 'loads', side_effect=error), \
                    self.assertRaises(type(error)) as caught:
                stack_index.parse_premises(b'{}')
            self.assertIs(caught.exception, error)

    def test_what_the_kit_says_about_reviewed_rows_is_never_hidden(self):
        owner, functions, rom = 0x08000200, {0x08000200: 0x08000240}, bytes(0x400)
        row = {'site': 0x08000210, 'expression': '(u32)(entry_R0 & 15)', 'bound': 8}
        shown = dict(row, site='0x08000210')
        item = {'function': '0x08000200', 'sha256': '0' * 64, 'what': 'its only caller'}
        found = []

        def refusal(kind, call, *arguments):
            with self.assertRaises(kind) as caught:
                call(*arguments)
            return str(caught.exception).split('add:')[0]

        for wanted, named, entry in (([row], False, None), ([row], False, {'rows': [dict(shown, bound=9)]}),
                                     ([row], True, {'rows': [shown]}), ([row], True, {'rows': [shown], 'rests_on': [item]}),
                                     ([], False, {'rows': [shown]})):
            proof = {'preconditions': wanted, **({'named_values': {}} if named else {})}
            text = refusal(stack_index.PremiseRefusal if wanted else ValueError, stack_index.accept, proof, owner,
                           entry and {owner: {'review': 'fixture', **entry}}, rom, functions)
            found.append(f'default stack-index retry: {text}')
        divisor = {'site': '0x08000210', 'expression': division_premise.reviewed_rows.value(1, 0x08000210),
                   'claim': [division_premise.NOT_ZERO]}
        entry = {'review': 'fixture', 'rows': [divisor], 'rests_on': [item]}
        run = division_premise.Run(owner, json.dumps({'0x08000200': entry}).encode())
        mapping = json.dumps([{'rom': '0x08000200', 'end': '0x08000240', 'mode': 'thumb'}]).encode()
        for text in (refusal(ValueError, run.bind, rom, mapping), refusal(ValueError, run.settle, {}),
                     refusal(ValueError, run.claims, 0x08000220, [division_premise.NOT_ZERO]),
                     refusal(ValueError, run.claims, 0x08000210, [division_premise.NOT_OVERFLOW]),
                     f'0x08000200 is admitted, with identical bytes, if a reviewed entry in {division_premise.PREMISES_PATH}'):
            found.append(f'x{division_premise.RETRY}{text}')
        self.assertIn("if a reviewed entry in '", (ROOT / 'tools/division_premise_profile.py').read_text())
        for words, text in zip(('need a reviewed entry', 'need a reviewed entry', 'needs rests_on', 'that differ',
                                'does not need', 'that differ', 'names no division', 'has no row', 'claims'), found):
            self.assertIn(words, text)
        for text in found:
            with self.subTest(text=text):
                said = f'compile failed:\nfirst; {text}'
                self.assertEqual(self.run_levels([SystemExit(said), 0, 0]), (said, [0]))
                self.assertEqual(self.run_levels([self.REFUSED[0], SystemExit(said), 0]), (said, [0, 1]))
        # a division entry that holds, and then an ordinary refusal: the level is tried
        said = f'compile failed:\nfirst{division_premise.RETRY}x; default stack-index retry: {EXCLUSION}'
        self.assertEqual(self.run_levels([SystemExit(said), 0, 0]), (0, [0, 1]))

    def test_every_other_exit_passes_through(self):
        for level in (0, 1):
            answers = [self.REFUSED[0], 0, 0]
            answers[level] = SystemExit(1)
            self.assertEqual(self.run_levels(answers), (1, list(range(level + 1))))
            answers[level] = SystemExit('no source')
            self.assertEqual(self.run_levels(answers), ('no source', list(range(level + 1))))
            for stop in (TypeError('a bug'), resource_abort.ResourceAbort('no verdict')):
                answers[level] = stop
                with self.subTest(level=level, stop=stop), self.assertRaises(type(stop)):
                    self.run_levels(answers)

    def test_the_division_leaf_s_rerun_keeps_the_level(self):
        # match.main retries a refusal with the signed-remainder leaf on: within a level that run has both
        seen, excluded = [], f'compile failed:\n{remainder_leaf.EXCLUSION}'

        def route():
            seen.append((route_levels.active(), remainder_leaf.active()))
            if remainder_leaf.active():
                if route_levels.active():
                    return 0
                raise SystemExit('compile failed:\nfirst')
            return remainder_leaf.POLICY.retry(route, excluded)
        levels = (route_levels.Level(1, 'one', lambda text: 'first' in text),)
        with patch.object(route_levels, 'LEVELS', levels):
            self.assertEqual(route_levels.run(route), 0)
        self.assertEqual(seen, [(0, False), (0, True), (1, False), (1, True)])
        self.assertEqual((route_levels.active(), remainder_leaf.active()), (0, False))

    def test_the_level_is_the_thread_s_own(self):
        with route_levels.switched(1):
            found = []
            thread = threading.Thread(target=lambda: found.append(route_levels.active()))
            thread.start()
            thread.join()
        self.assertEqual(found, [0])

    def test_a_report_names_one_known_level(self):
        line = route_levels.line(1)
        self.assertEqual((route_levels.selected('* source'), route_levels.selected(f'a\n{line}\nb')), (0, 1))
        for text in (f'{line}\n{line}', line.replace(': 1 ', ': 9 '), line + ' and more', '* buffer route level:'):
            with self.subTest(text=text), self.assertRaises(ValueError):
                route_levels.selected(text)

    def test_a_report_with_an_unknown_level_line_is_refused_before_any_replay(self):
        class Replayed(Exception):
            pass

        seen = []

        def replay(report):                     # the first step of _report_matches after the level is read
            seen.append(route_levels.active())
            raise Replayed
        verdict, line = '**MATCH - byte identical** - 2/2 bytes', route_levels.line(1)
        with patch.object(remainder_leaf, 'selected', replay):
            for text in ('* source', line):
                with self.assertRaises(Replayed):
                    evidence._report_matches(f'{text}\n{verdict}', ROOT, 0x08000200)
            self.assertEqual(seen, [0, 1])
            for text in (f'{line}\n{line}', line.replace(': 1 ', ': 9 '), line + ' and more'):
                with self.subTest(text=text):
                    self.assertIs(evidence._report_matches(f'{text}\n{verdict}', ROOT, 0x08000200), False)
        self.assertEqual((seen, route_levels.active()), ([0, 1], 0))

    def test_a_match_s_report_names_the_level_it_was_made_at(self):
        for level, text in ((0, '* source'), (1, route_levels.line(1))):
            with route_levels.switched(level):
                route_levels.require_named(text)
            with route_levels.switched(1 - level), self.assertRaisesRegex(ValueError, f'but its report names level {level}'):
                route_levels.require_named(text)


# x's address waits in the outgoing word sp+0 while the callee runs; table[] is read by a variable index.
SOURCE = """typedef unsigned int u32;
extern void func_08000400(u32 a, u32 b, u32 c, u32 d, u32 *out);
u32 func_08000200(u32 index)
{
    u32 table[4];
    u32 x;

    table[0] = 3;
    table[1] = 5;
    table[2] = 7;
    table[3] = 11;
    x = 13;
    func_08000400(1, 2, 3, 4, &x);
%s}
"""
READS = SOURCE % '    return table[index & %d];\n'
WRITES = SOURCE % '    table[index & 3] = 1;\n    return table[0];\n'
READER = 'ldr r3, [sp]\nmovs r3, #0\nbx lr'                  # reads its stack argument and leaves it alone


@unittest.skipUnless(data_calls.tools_present(), 'fixed compiler and ARM tools required')
class NativeTests(unittest.TestCase):
    """compiled C through match.py as a program, its report, and the report's replay"""

    def setUp(self):
        scratch = Path(os.environ.get('FFTA_TEST_SCRATCH', ROOT / 'build'))
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix='readonly_index_native_', dir=scratch)
        self.addCleanup(directory.cleanup)
        self.base = Path(directory.name)

    def build(self, name, source):
        return data_calls.build(self.base / name, source, [('func_08000400', READER)])

    def replays(self, root, report):
        with patch.dict(os.environ, FFTA_ROM=str(root / 'baserom.bin')):
            return evidence.report_matches(report, root, data_calls.A)

    def test_a_table_read_beside_an_outgoing_address_matches_and_replays(self):
        root = self.build('reads', READS % 3)
        code, output, report = data_calls.run(root)
        self.assertEqual(code, 0, output)
        self.assertIn('verdict MATCH - byte identical', output)
        held, = (line for line in report.splitlines() if line.startswith('* buffer stack index held words: '))
        self.assertIn(route_levels.line(1), report.splitlines())
        self.assertTrue(self.replays(root, report))
        for edited in (report.replace(route_levels.line(1) + '\n', ''), report.replace(held + '\n', ''),
                       report.replace(held, re.sub(r'entry_SP-0x[0-9a-f]+', 'entry_SP-0x4', held)),
                       report.replace('route level: 1 ', 'route level: 2 ')):
            self.assertNotEqual(edited, report)
            self.assertFalse(self.replays(root, edited))
        # status.py replays in threads: a level-1 report beside one that needs no level
        plain = self.build('plain', SOURCE % '    return x;\n')
        code, output, ordinary = data_calls.run(plain)
        self.assertEqual(code, 0, output)
        self.assertNotIn('* buffer route level', ordinary)
        with patch.dict(os.environ), ThreadPoolExecutor(4) as pool:
            os.environ.pop('FFTA_ROM', None)                                # each root's own baserom.bin
            work = [(report, root), (ordinary, plain)] * 4
            self.assertEqual(list(pool.map(lambda item: evidence.report_matches(*item, data_calls.A), work)),
                             [True] * 8)

    def test_the_data_buffer_proof_matches_and_replays(self):
        # its reports are held to data_buffer_profile.FIELDS
        source = 'extern unsigned short data_02000000[];\n' + READS % 3
        root = self.build('data', source.replace('    return ', '    data_02000000[0] = x;\n    return '))
        code, output, report = data_calls.run(root)
        self.assertEqual(code, 0, output)
        self.assertIn('data-buffer', data_calls.verification(report))
        self.assertIn(route_levels.line(1), report.splitlines())
        self.assertTrue(self.replays(root, report))
        self.assertFalse(self.replays(root, report.replace(route_levels.line(1) + '\n', '')))

    def test_a_level_the_function_does_not_need_fails_replay(self):
        root = data_calls.build(self.base / 'needless', READS % 3, [('func_08000400', 'bx lr')])
        code, output, report = data_calls.run(root)
        self.assertEqual(code, 0, output)
        self.assertNotIn(route_levels.FIELD, report)
        # the report of the same function made at level 1, with the check taken out
        script = ('import runpy, sys; sys.path.insert(0, sys.argv[1]); import default_stack_index_profile as index, '
                  'route_levels; index.refused_without_level = lambda *arguments: None; route_levels._active.set(1); '
                  'sys.argv = sys.argv[2:]; runpy.run_path(sys.argv[0], run_name="__main__")')
        result = subprocess.run([sys.executable, '-c', script, str(ROOT / 'tools'), str(ROOT / 'tools/match.py'), '--root',
                                 str(root), '0x08000200'], capture_output=True, text=True, timeout=600,
                                env=dict(os.environ, FFTA_ROM=str(root / 'baserom.bin')))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        needless = (root / 'docs/match/08000200.md').read_text()
        self.assertIn(route_levels.line(1), needless.splitlines())
        self.assertFalse(self.replays(root, needless))
        with patch.object(retry_tests.default_index, 'refused_without_level', lambda *arguments: None):
            self.assertTrue(self.replays(root, needless))

    def test_no_report_is_written_when_the_level_is_not_named(self):
        root = self.build('unnamed', READS % 3)
        script = ('import runpy, sys; sys.path.insert(0, sys.argv[1]); import default_stack_index_profile as index; '
                  'lines = index.lines; index.lines = lambda record: [line for line in lines(record) if "route level" '
                  'not in line]; sys.argv = sys.argv[2:]; runpy.run_path(sys.argv[0], run_name="__main__")')
        result = subprocess.run([sys.executable, '-c', script, str(ROOT / 'tools'), str(ROOT / 'tools/match.py'), '--root',
                                 str(root), '0x08000200'], capture_output=True, text=True, timeout=600,
                                env=dict(os.environ, FFTA_ROM=str(root / 'baserom.bin')))
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn('made at route level 1, but its report names level 0', result.stderr)
        self.assertFalse((root / 'docs/match/08000200.md').exists())

    def test_a_refused_program_prints_the_route_s_own_refusal(self):
        code, output, report = data_calls.run(self.build('writes', WRITES))
        self.assertNotEqual(code, 0)
        self.assertIsNone(report)
        self.assertIn('may reach the pointer-bearing local word', output)
        self.assertNotIn('read-only index', output)

    def test_the_level_s_own_request_for_a_premise_row_is_printed(self):
        root = self.build('premise', READS % 7)
        code, output, report = data_calls.run(root)
        self.assertNotEqual(code, 0)
        self.assertIsNone(report)
        self.assertIn('need a reviewed entry in config/stack_index_premises.json', output)
        rows = json.loads(output[output.index('add:\n') + 5:output.rindex('}') + 1])['0x08000200']['rows']
        (root / 'config/stack_index_premises.json').write_text(json.dumps(
            {'0x08000200': {'review': 'fixture: every caller passes 0 to 3', 'rows': rows}}))
        code, output, report = data_calls.run(root)
        self.assertEqual(code, 0, output)
        self.assertIn(route_levels.line(1), report.splitlines())
        self.assertEqual(sum(line.startswith('* buffer stack index premise: ') for line in report.splitlines()), 1)
        self.assertTrue(self.replays(root, report))


if __name__ == '__main__':
    unittest.main(verbosity=2)
