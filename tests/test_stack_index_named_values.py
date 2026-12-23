"""Premise rows that name a value by the instruction that reads it (stack_index_named_values_profile)."""
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import types
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import callee_stack_index_profile as callee_index
import data_buffer_profile as data_buffer
import default_stack_index_profile as default_index
import match_evidence as evidence
import stack_index_named_values_profile as named_values
import stack_index_pass_partition_profile as passes
import stack_index_precondition_profile as sip
# Modules only: importing their TestCase classes would run them here again.
import test_callee_stack_index as callee_tests
import test_copy_helper_summary as copy_tests
import test_data_buffer_calls as data_calls
import test_default_stack_index as default_tests
import test_stack_index_pass_partition as asm
from test_stack_index_pass_partition import (ZERO, add3, addi, ands, assemble, b, cmpi, cmpr, copy, label, ldr_sp, ldrb,
                                             lsls, mov_sp, movs, str_sp, strb)

OWNER = copy_tests.OWNER
WRITES = 0x08014020                     # movs r1, #1; strb r1, [r0]; bx lr
LEAVES = 'index range leaves the allocated local frame'
NO_SOURCE = 'index has no defined source (no premise can be stated)'


def lsrs(rd, rm, amount): return 0x0800 | amount << 6 | rm << 3 | rd
def adds_imm(rd, rn, value): return 0x1c00 | value << 6 | rn << 3 | rd
def add_sp(rd, words): return 0xa800 | rd << 8 | words
def ldrsb(rd, rn, rm): return 0x5600 | rm << 6 | rn << 3 | rd
def ldrh(rd, rn): return 0x8800 | rn << 3 | rd
def ldrb_reg(rd, rn, rm): return 0x5c00 | rm << 6 | rn << 3 | rd


def owner(*body, frame=16):
    """push {r4-r6, lr}; sub sp, #frame; adds r4, r0, #0; adds r5, r1, #0; <body>; movs r2, #0; movs r3, #0;
    add sp, #frame; pop {r4-r6}; pop {r1}; bx r1.  sp+k is entry_SP + k - 16 - frame."""
    return assemble(0xb570, 0xb080 | frame // 4, copy(4, 0), copy(5, 1), *body, movs(2, 0), movs(3, 0),
                    0xb000 | frame // 4, 0xbc70, 0xbc02, 0x4708)


def table(index, access=(ldrb(0, 0),)):         # r0 = buf[r<index>], an 8-byte buf at sp+0
    return mov_sp(1), add3(0, 1, index), *access


def reviewed(code, rows, **changes):
    """A reviewed entry for ``rows`` that rests on the owner's own first eight bytes."""
    data = copy_tests.environment(code)['data'][:8]
    entry = {'review': default_tests.REVIEW, 'rows': rows, 'rests_on': [
        {'data': [f'0x{OWNER:08X}', f'0x{OWNER + 8:08X}'], 'sha256': hashlib.sha256(data).hexdigest(),
         'what': 'where the value is written'}]}
    return json.dumps({f'0x{OWNER:08X}': {**entry, **changes}}).encode()


def at(code, token, nth=0):
    """The address of the nth ``token`` of assembled ``code``."""
    index = [n for n, found in enumerate(code) if found == token][nth]
    return OWNER + sum(4 if found >= 0x08000000 else 2 for found in code[:index])


# u8 b (at sp+8) = <written by a callee>; return buf[b];
FRAME_BYTE = owner(*ZERO, add_sp(0, 2), WRITES, add_sp(3, 2), ldrb(2, 3), *table(2))
# p = entry_R0; do { r3 = buf[p[1]]; p += 2; } while (--n);
WALK = owner(*ZERO, movs(6, 0), label('head'), ldrb(2, 4, 1), *table(2), addi(4, 2), addi(6, 1), cmpi(6, 9),
             b('ls', 'head'))
# for (i = 0; i < 3; i++) r0 = buf[*entry_R0 + i + 1];
COUNTER = owner(*ZERO, ldrb(5, 4), movs(6, 0), label('head'), add3(2, 5, 6), addi(2, 1), *table(2), addi(6, 1),
                cmpi(6, 2), b('ls', 'head'))


class Case(unittest.TestCase):
    maxDiff = None

    def setUp(self):
        callees = patch.dict(copy_tests.CALLEES, {WRITES: [0x2101, 0x7001, 0x4770], asm.GET: [0x2003, 0x4770]})
        callees.start()
        self.addCleanup(callees.stop)

    def refusal(self, code, premises=None):
        with self.assertRaises(ValueError) as caught:
            default_tests.walk(code, premises=premises)
        return caught.exception

    def plain(self, code, premises=None):
        with patch.object(named_values.POLICY, 'enabled', False):
            error = self.refusal(code, premises)
        self.assertIsInstance(error.__cause__, sip.Refusal, error)
        return str(error)

    def assertRows(self, code, *expected):
        """Refused without a defined source before; now exactly these (expression, bound) rows are asked for."""
        self.assertTrue(self.plain(code).endswith(NO_SOURCE))
        refusal = self.refusal(code).__cause__
        self.assertIsInstance(refusal, sip.PremiseRefusal, refusal)
        rows = refusal.entry['rows']
        self.assertEqual([(row['expression'], row['bound']) for row in rows], list(expected))
        return rows

    def assertRefused(self, code, text=NO_SOURCE):
        """The rule changes nothing: the same refusal, word for word."""
        plain, error = self.plain(code), self.refusal(code)
        self.assertEqual(str(error), plain)
        self.assertIn(text, plain)

    def admitted(self, code, rows):
        _, proof, _ = default_tests.walk(code, premises=reviewed(code, rows))
        return proof.stack_index_retry['evidence'], proof


class NameTests(Case):
    def test_a_frame_byte_a_callee_wrote(self):
        rows = self.assertRows(FRAME_BYTE, (f'(u32)u8[entry_SP-0x18]@0x{at(FRAME_BYTE, ldrb(2, 3)):08X}', 8))
        found, proof = self.admitted(FRAME_BYTE, rows)
        row, = found['preconditions']
        self.assertEqual((row['kind'], row['premise_proved'], row['may_be_owner_written']), ('load', False, True))
        self.assertEqual(found['named_values'], {
            'policy': named_values.NAME, 'after': self.plain(FRAME_BYTE).split('retry: ')[1], 'addresses': [],
            'addends': [], 'frame_loads': [[at(FRAME_BYTE, ldrb(2, 3)), -24, 1, False]]})
        line, = [line for line in proof.loop_replay_lines() if ' named values: ' in line]
        self.assertIn('is not derived; whether anything wrote a named local before its load is not checked; after', line)

    def test_a_load_through_a_pointer_a_loop_moves(self):
        site = at(WALK, ldrb(2, 4, 1))
        rows = self.assertRows(WALK, (f'(u32)u8[(R4@0x{site:08X} + 1)]@0x{site:08X}', 8))
        found, proof = self.admitted(WALK, rows)
        self.assertEqual(found['named_values']['addresses'], [[site, 4]])
        self.assertTrue(found['preconditions'][0]['may_be_owner_written'])
        line, = [line for line in proof.loop_replay_lines() if ' named values: ' in line]
        self.assertEqual(line, f'* buffer stack index named values: `{named_values.NAME}`: R4@0x{site:08X}; each is the '
                               'value the instruction at that address read the last time it ran before the access, and where '
                               'it comes from is not derived; after the analysis without named values refused '
                               f"({found['named_values']['after']})")
        self.assertIn(line.split(':')[0], data_buffer.FIELDS)

    def test_a_loop_counter_added_to_a_derived_index(self):
        # On the first pass the counter is the constant 0, so the row needs a run that names it from the start.
        site, load = at(COUNTER, add3(2, 5, 6)), at(COUNTER, ldrb(5, 4))
        rows = self.assertRows(COUNTER, (f'(u32)((u8[entry_R0]@0x{load:08X} + R6@0x{site:08X}) + 1)', 8))
        found, proof = self.admitted(COUNTER, rows)
        self.assertEqual(found['named_values']['addends'], [[site, 6, 0, 2]])
        line, = [line for line in proof.loop_replay_lines() if ' named values: ' in line]
        self.assertIn(f'R6@0x{site:08X} (proved 0..2); each', line)
        self.assertNotIn('whether anything wrote', line)
        with patch.object(named_values, 'MAX_RUNS', 1):
            self.assertRefused(COUNTER)
        with patch.object(named_values, 'MAX_RUNS', 2):
            self.assertEqual(self.assertRows(COUNTER, (rows[0]['expression'], 8)), rows)

    def test_the_operands_of_an_addition_in_either_order(self):
        code = [add3(2, 6, 5) if token == add3(2, 5, 6) else token for token in COUNTER]
        site, load = at(code, add3(2, 6, 5)), at(code, ldrb(5, 4))
        self.assertRows(code, (f'(u32)((R6@0x{site:08X} + u8[entry_R0]@0x{load:08X}) + 1)', 8))

    def test_an_addend_below_a_load_is_still_an_addend(self):
        # r2 = u8[entry_R1 + (u8)w], w reloaded from a local word: the sum is the load's address, and the report
        # still states the range proved for (u8)w.
        code = owner(*ZERO, str_sp(4, 3), ldr_sp(6, 3), lsls(6, 6, 24), lsrs(6, 6, 24), add3(2, 5, 6), ldrb(2, 2), *table(2))
        site, load = at(code, add3(2, 5, 6)), at(code, ldrb(2, 2))
        rows = self.assertRows(code, (f'(u32)u8[(entry_R1 + R6@0x{site:08X})]@0x{load:08X}', 8))
        found, _ = self.admitted(code, rows)
        self.assertEqual((found['named_values']['addresses'], found['named_values']['addends']), ([], [[site, 6, 0, 255]]))

    def test_the_additions_include_the_high_register_one(self):
        self.assertTrue(all(map(named_values.adds, (add3(2, 5, 6), 0x4442))))           # adds r2, r5, r6; add r2, r8
        self.assertFalse(any(map(named_values.adds, (ldrb(2, 3), ldrb_reg(2, 3, 4), adds_imm(2, 3, 1), 0x1AAA, 0x4642))))

    def test_an_index_register_of_a_load_is_an_address_operand(self):
        # r2 = p[i]: both the pointer and the counter are named by the load.
        code = owner(*ZERO, movs(6, 0), label('head'), ldrb_reg(2, 4, 6), *table(2), addi(4, 2), addi(6, 1),
                     cmpi(6, 9), b('ls', 'head'))
        site = at(code, ldrb_reg(2, 4, 6))
        rows = self.assertRows(code, (f'(u32)u8[(R4@0x{site:08X} + R6@0x{site:08X})]@0x{site:08X}', 8))
        found, _ = self.admitted(code, rows)
        self.assertEqual(found['named_values']['addresses'], [[site, 4], [site, 6]])

    def test_signed_and_halfword_frame_loads_keep_their_width(self):
        for name, load, text in (('ldrsb', (movs(0, 0), ldrsb(2, 3, 0)), 's8'), ('ldrh', (ldrh(2, 3),), 'u16')):
            code = owner(*ZERO, add_sp(0, 2), WRITES, add_sp(3, 2), *load, *table(2))
            with self.subTest(name=name):
                name = f'{text}[entry_SP-0x18]@0x{at(code, load[-1]):08X}'
                rows = self.assertRows(code, (f'(u32){name}', 8))
                _, proof = self.admitted(code, rows)
                self.assertTrue(any(f'v1`: {name}; each' in line for line in proof.loop_replay_lines()))

    def test_a_frame_load_counts_its_displacement_and_a_constant_index_register(self):
        displaced = owner(*ZERO, add_sp(0, 2), WRITES, add_sp(3, 2), ldrb(2, 3, 3), *table(2))
        self.assertRows(displaced, (f'(u32)u8[entry_SP-0x15]@0x{at(displaced, ldrb(2, 3, 3)):08X}', 8))
        indexed = owner(*ZERO, add_sp(0, 2), WRITES, add_sp(3, 2), movs(2, 2), ldrb_reg(2, 3, 2), *table(2))
        self.assertRows(indexed, (f'(u32)u8[entry_SP-0x16]@0x{at(indexed, ldrb_reg(2, 3, 2)):08X}', 8))

    def test_the_frame_words_analysis_names_the_same_reads(self):
        # str r3, [sp, #12] of an exact stack address, reloaded as the table's base: only frame words follow it.
        body = (mov_sp(3), str_sp(3, 3), add_sp(0, 2), asm.GET)
        for name, code, make in (
                ('frame byte', owner(*ZERO, *body, add_sp(3, 2), ldrb(2, 3), ldr_sp(1, 3), add3(0, 1, 2), ldrb(0, 0)),
                 lambda code: f'(u32)u8[entry_SP-0x18]@0x{at(code, ldrb(2, 3)):08X}'),
                ('address', owner(*ZERO, *body, movs(6, 0), label('head'), ldrb(2, 4, 1), ldr_sp(1, 3), add3(0, 1, 2),
                                  ldrb(0, 0), addi(4, 2), addi(6, 1), cmpi(6, 9), b('ls', 'head')),
                 lambda code: '(u32)u8[(R4@0x{0:08X} + 1)]@0x{0:08X}'.format(at(code, ldrb(2, 4, 1))))):
            code = [token for token in code if token != asm.GET and token != add_sp(0, 2)]
            with self.subTest(name=name):
                rows = self.assertRows(code, (make(code), 8))
                found, _ = self.admitted(code, rows)
                self.assertEqual(found['frame_words']['pointer_words'], [-20])


class LimitTests(Case):
    def test_a_store_row_is_never_stated_with_a_name(self):
        store = (movs(3, 0), strb(3, 0), movs(0, 0))
        for name, code in (('frame byte', owner(*ZERO, add_sp(0, 2), WRITES, add_sp(3, 2), ldrb(2, 3), *table(2, store))),
                           ('address', owner(*ZERO, movs(6, 0), label('head'), ldrb(2, 4, 1), *table(2, store), addi(4, 2),
                                             addi(6, 1), cmpi(6, 9), b('ls', 'head')))):
            with self.subTest(name=name):
                self.assertRefused(code)
                # The analysis itself states no such row, whatever the route does with store rows.
                with patch.object(default_index.IndexPolicy, 'admit_loads_only', staticmethod(lambda evidence: None)):
                    self.assertRefused(code)

    def test_a_reloaded_word_has_no_name(self):
        code = owner(*ZERO, str_sp(4, 3), ldr_sp(2, 3), *table(2))
        self.assertRefused(code)
        # Used as an address it is named by the load, like any pointer.
        code = owner(*ZERO, str_sp(4, 3), ldr_sp(3, 3), ldrb(2, 3), *table(2))
        site = at(code, ldrb(2, 3))
        self.assertRows(code, (f'(u32)u8[R3@0x{site:08X}]@0x{site:08X}', 8))

    def test_a_byte_outside_the_locals_has_no_name(self):
        # The word above the frame's locals holds the saved r4.
        self.assertRefused(owner(*ZERO, add_sp(3, 4), ldrb(2, 3), *table(2)))

    def test_a_byte_loaded_through_a_variable_index_has_no_name(self):
        # buf[buf[p[1]]]: the inner load's row exists, but its byte is at no fixed offset.
        code = owner(*ZERO, *table(5, (ldrb(2, 0),)), *table(2))
        self.assertRefused(code)

    def test_a_counter_alone_has_no_name(self):
        counter = owner(*ZERO, movs(6, 0), label('head'), *table(6), addi(6, 1), cmpr(6, 5), b('ls', 'head'))
        self.assertRefused(counter)
        # A constant beside it derives nothing: the index is proved to be 7..9, and the array has 8 bytes.
        plus_seven = owner(*ZERO, movs(6, 0), label('head'), movs(2, 7), add3(2, 2, 6), *table(2), addi(6, 1), cmpi(6, 2),
                           b('ls', 'head'))
        self.assertRefused(plus_seven)
        # Nor beside a byte of a reloaded word, which has no exact value on any pass.
        byte = owner(*ZERO, str_sp(4, 3), ldr_sp(6, 3), lsls(6, 6, 24), lsrs(6, 6, 24), movs(2, 7), add3(2, 2, 6), *table(2))
        self.assertRefused(byte)

    def test_an_addend_needs_a_proved_bound(self):
        def code(bits):
            return owner(*ZERO, ldrb(3, 4), movs(6, 0), label('head'), add3(2, 3, 6), *table(2), addi(6, 1),
                         lsls(6, 6, 32 - bits), lsrs(6, 6, 32 - bits), cmpr(6, 5), b('ls', 'head'))
        site, load = at(code(8), add3(2, 3, 6)), at(code(8), ldrb(3, 4))
        self.assertEqual(named_values.MAX_ADDEND, 0xFFFF)
        with patch.object(named_values, 'MAX_ADDEND', 255):
            rows = self.assertRows(code(8), (f'(u32)(u8[entry_R0]@0x{load:08X} + R6@0x{site:08X})', 8))
            self.assertEqual(self.admitted(code(8), rows)[0]['named_values']['addends'], [[site, 6, 0, 255]])
            self.assertRefused(code(9))
        with patch.object(named_values, 'MAX_ADDEND', 254):
            self.assertRefused(code(8))

    def test_two_underived_addends_have_no_name(self):
        # Both bytes of a reloaded word, each proved to be at most 255.
        code = owner(*ZERO, str_sp(4, 3), ldr_sp(5, 3), lsls(6, 5, 16), lsrs(6, 6, 24), lsls(5, 5, 24), lsrs(5, 5, 24),
                     add3(2, 5, 6), *table(2))
        self.assertRefused(code)

    def test_two_derived_addends_keep_their_derivations(self):
        code = owner(*ZERO, add_sp(0, 2), WRITES, add_sp(3, 2), ldrb(2, 3), ldrb(3, 4), add3(2, 2, 3), *table(2))
        self.assertRows(code, (f'(u32)(u8[entry_SP-0x18]@0x{at(code, ldrb(2, 3)):08X} + '
                               f'u8[entry_R0]@0x{at(code, ldrb(3, 4)):08X})', 8))

    def test_a_frame_address_has_no_name(self):
        analysis = sip.Analysis(b'\x70\x47', OWNER, frozenset(), frozenset(), {})
        state = sip.State((), 0, [sip.TOP] * 16, [None] * 16, None)
        state.regs[3] = sip.exact_alias(-8)
        self.assertIsNone(analysis.address_expr(state, 2, OWNER))       # no attempt, no name
        analysis.naming = set()
        self.assertIsNone(analysis.address_expr(state, 3, OWNER))
        self.assertEqual(analysis.naming, set())
        self.assertEqual(analysis.address_expr(state, 2, OWNER), ('read', 2, OWNER))
        self.assertEqual(analysis.naming, {(OWNER, 2)})

    def test_a_run_that_still_adds_a_name_admits_nothing(self):
        # The first run of this body already has its row, but it added the name of R3.
        code = owner(*ZERO, str_sp(4, 3), ldr_sp(3, 3), ldrb(2, 3), *table(2))
        with patch.object(named_values, 'MAX_RUNS', 1):
            self.assertRefused(code)
        with patch.object(named_values, 'MAX_RUNS', 2):
            self.assertEqual(len(self.refusal(code).__cause__.entry['rows']), 1)

    def test_the_evidence_is_sorted(self):
        site = range(OWNER, OWNER + 64, 2)
        state = sip.State((), 0, [('S', 0, 7, 0)] * 16, [None] * 16, None)
        names = {('read', 3, at) for at in site} | {('ld', 1, False, ('frame', -8), at) for at in site}
        self.assertEqual(named_values.evidence(names, dict.fromkeys(site, state), {
            at: ldrb(0, 3) if at % 4 else add3(0, 1, 3) for at in site}.get), {
            'addresses': [[at, 3] for at in site if at % 4], 'addends': [[at, 3, 0, 7] for at in site if not at % 4],
            'frame_loads': [[at, -8, 1, False] for at in site]})

    def test_an_expression_with_too_many_nodes_refuses(self):
        with patch.object(sip, 'MAX_EXPR_NODES', 3):
            self.assertRefused(WALK)


class RouteTests(Case):
    def test_what_today_s_analysis_admits_never_reaches_the_rule(self):
        proved = asm.owner(*ZERO, *asm.read(7))
        row = asm.owner(*ZERO, *asm.read(15), frame=8)
        entry = default_tests.entry(default_tests.premise_rows(row))

        def unreachable(self, site, register, found, wanted):
            raise AssertionError('a value was named')
        for name, code, premises in (('proved', proved, None), ('row', row, entry), ('passes', asm.FILL, None)):
            with self.subTest(name=name), patch.object(sip.Analysis, 'named', unreachable):
                _, proof, _ = default_tests.walk(code, premises=premises)
                self.assertNotIn('named_values', proof.stack_index_retry['evidence'])
                self.assertFalse(any('named values' in line for line in proof.loop_replay_lines()))

    def test_the_pass_partition_retry_runs_first(self):
        order = []
        real = named_values.Retry.run

        def run(retry, derived, named):
            def logged(names):
                order.append('named')
                return named(names)
            return real(retry, derived, logged)
        partition = passes.Retry.run

        def partitioned(retry, attempt):
            order.append('passes')
            return partition(retry, attempt)
        with patch.object(named_values.Retry, 'run', run), patch.object(passes.Retry, 'run', partitioned):
            self.refusal(COUNTER)
        self.assertEqual(order, ['passes', 'named', 'named'])

    def test_rows_outside_the_attempt_carry_no_names(self):
        """Other routes read the analysis's rows themselves and serialise them (menu_mode_dispatcher)."""
        code = asm.owner(*ZERO, *asm.read(15), frame=8)
        found = asm.analysis(code)
        found.run()
        (row,) = found.premises.values()
        self.assertEqual(json.loads(json.dumps(row)), row)
        self.assertNotIn('names', row)

    def test_the_opt_in_selectors_name_nothing(self):
        self.assertIsNone(sip.Policy.named_values)
        self.assertIsInstance(default_index.IndexPolicy(OWNER, b'', None).named_values, named_values.Retry)

    def test_a_refusal_keeps_its_text_and_its_history(self):
        code = owner(*ZERO, str_sp(4, 3), ldr_sp(2, 3), *table(2))
        error = self.refusal(code)
        self.assertRegex(str(error.__cause__.__context__), 'no counted loop to partition')

    def test_an_entry_that_does_not_fit_is_still_asked_for(self):
        rows = self.assertRows(WALK, *[(row['expression'], row['bound']) for row in self.refusal(WALK).__cause__.entry['rows']])
        unreached = dict(rows[0], site='0x08010000', expression='(u32)R4@0x08010000')
        for name, premises in (('bound', reviewed(WALK, [dict(rows[0], bound=7)])),
                               ('site', reviewed(WALK, [dict(rows[0], site='0x08010000')])),
                               ('a row for an instruction the walk never asks about', reviewed(WALK, [*rows, unreached]))):
            with self.subTest(name=name):
                self.assertIn('the entry differs', str(self.refusal(WALK, premises)))

    def test_a_named_row_needs_the_rom_ranges_its_review_rests_on(self):
        rows = self.refusal(WALK).__cause__.entry['rows']
        self.assertEqual(set(self.refusal(WALK).__cause__.entry), {'review', 'rows', 'rests_on'})
        self.assertIn('so it needs rests_on', str(self.refusal(WALK, default_tests.entry(rows))))
        _, proof = self.admitted(WALK, rows)
        digest = json.loads(reviewed(WALK, rows))[f'0x{OWNER:08X}']['rests_on'][0]['sha256']
        line, = [line for line in proof.loop_replay_lines() if ' rests on: ' in line]
        self.assertEqual(line, f'* buffer stack index premise rests on: 0x{OWNER:08X}..0x{OWNER + 8:08X} sha256 {digest}, '
                               'where the value is written')
        for prefix in ('* buffer stack index', '* buffer callee stack index'):
            self.assertIn(f'{prefix} premise rests on', data_buffer.FIELDS)
        self.assertIn('* buffer callee stack index premise rests on', callee_index.FIELDS)
        wrong = json.loads(reviewed(WALK, rows))[f'0x{OWNER:08X}']['rests_on'][0]
        for change in (dict(sha256='0' * 64), dict(data=[f'0x{OWNER:08X}', f'0x{OWNER + 6:08X}']),
                       dict(data=['0x08FFFFF0', '0x09000010'])):
            with self.subTest(change=change):
                self.assertIn('that differ', str(self.refusal(WALK, reviewed(WALK, rows, rests_on=[{**wrong, **change}]))))

    def test_an_entry_without_names_may_rest_on_ranges_too(self):
        code = asm.owner(*ZERO, *asm.read(15), frame=8)
        rows = default_tests.premise_rows(code)
        _, plain, _ = default_tests.walk(code, premises=default_tests.entry(rows))
        found = plain.stack_index_retry['evidence']
        self.assertEqual(set(found), {'schema', 'accesses', 'derivations', 'preconditions', 'accepted'})
        self.assertEqual(set(found['accepted']), {'review', 'rows'})
        self.assertFalse(any('rests on' in line or 'named values' in line for line in plain.loop_replay_lines()))
        _, proof, _ = default_tests.walk(code, premises=reviewed(code, rows))
        self.assertTrue(any(' rests on: ' in line for line in proof.loop_replay_lines()))
        found = json.loads(reviewed(code, rows))[f'0x{OWNER:08X}']['rests_on'][0]
        self.assertIn('that differ', str(self.refusal(code, reviewed(code, rows, rests_on=[dict(found, sha256='0' * 64)]))))
        # A route that hands over no ROM does not pass the ranges by.
        evidence_ = {'preconditions': [dict(row, site=int(row['site'], 16)) for row in rows]}
        premises = sip.parse_premises(reviewed(code, rows))
        with self.assertRaisesRegex(ValueError, 'has rests_on, which this route does not check'):
            sip.accept(evidence_, OWNER, premises)

    def test_a_store_beside_a_named_load_keeps_the_first_refusal(self):
        # The named load would get its row, but a derived store row on the default path refuses; that is no
        # request to review, so the refusal the attempt replaced comes back.
        code = owner(*ZERO, add_sp(0, 2), WRITES, add_sp(3, 2), ldrb(2, 3), *table(2), movs(2, 31), ands(2, 4),
                     *table(2, (movs(3, 0), strb(3, 0), movs(0, 0))))
        self.assertRefused(code, LEAVES)

    def test_a_callee_s_own_table_takes_the_rule(self):
        self.assertIn('* buffer callee stack index named values', callee_index.FIELDS)
        self.assertIn('* buffer callee stack index named values', data_buffer.FIELDS)
        record = {'address': OWNER, 'trigger': 't', 'policy': 'p', 'copies': [], 'evidence': {
            'accesses': [], 'derivations': [], 'preconditions': [],
            'named_values': dict(policy=named_values.NAME, after='why', addresses=[], addends=[[OWNER, 4, 0, 2]],
                                 frame_loads=[[OWNER + 2, -8, 2, False]])}}
        proof = type('Proof', (), {'callee_index_retries': {callee_index.record_key(record)}})()
        line, = [line for line in callee_index.lines(proof) if 'named values' in line]
        self.assertTrue(line.startswith(f'* buffer callee stack index named values: 0x{OWNER:08X}: `{named_values.NAME}`: '
                                        f'R4@0x{OWNER:08X} (proved 0..2), u16[entry_SP-0x8]@0x{OWNER + 2:08X}; '), line)


class CalleeTests(callee_tests.fixtures.Fixtures):
    """The callee retry: a walked callee that looks an index up through a pointer its loop moves."""
    INDEX = 'again: ldrb r2, [r0]\nadds r0, r0, #1\ncmp r2, #9\nbhi again\nlsls r0, r2, #1\n'

    def test_a_callee_s_row_is_named_reviewed_and_reported(self):
        self.build(callee_tests.owner(), callee_tests.table(index=self.INDEX))
        end = self.symbols['callee_end']
        site = {code: callee_tests.CALLEE + self.rom[callee_tests.CALLEE - callee_tests.BASE:end - callee_tests.BASE]
                .index(code.to_bytes(2, 'little')) for code in (ldrb(2, 0), ldrh(0, 0))}
        expression = f'(u32)u8[R0@0x{site[ldrb(2, 0)]:08X}]@0x{site[ldrb(2, 0)]:08X}'
        entry = json.loads(callee_tests.entry(site[ldrh(0, 0)], expression))
        start = callee_tests.CALLEE
        extent = {'function': f'0x{start:08X}', 'what': 'the callee', 'sha256': hashlib.sha256(
            self.rom[start - callee_tests.BASE:end - callee_tests.BASE]).hexdigest()}

        def walk(found):
            return self.walk(callee_tests.owner(), callee_tests.table(index=self.INDEX),
                             stack_index_premises=json.dumps({f'0x{start:08X}': found}).encode())
        whole = {**entry[f'0x{start:08X}'], 'rests_on': [extent]}
        proof = walk(whole)
        lines = {line.split(':')[0]: line for line in proof.loop_replay_lines() if ' callee stack index ' in line}
        self.assertIn(f': 0x{start:08X}: `{named_values.NAME}`: R0@0x{site[ldrb(2, 0)]:08X}; each',
                      lines['* buffer callee stack index named values'])
        self.assertIn(f": 0x{start:08X}: func_{start:08X} sha256 {extent['sha256']}, the callee",
                      lines['* buffer callee stack index premise rests on'])
        for name, found, text in (('no ranges', entry[f'0x{start:08X}'], 'so it needs rests_on'),
                                  ('no function', {**whole, 'rests_on': [{**extent, 'function': f'0x{start + 2:08X}'}]},
                                   'no function of the index'),
                                  ('other bytes', {**whole, 'rests_on': [{**extent, 'sha256': '0' * 64}]}, 'that differ')):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, text):
                walk(found)

    def test_a_callee_s_row_beside_the_division_refuses(self):
        def proof(sites, *functions, named=True):
            record = {'evidence': {'named_values': {}} if named else {}}
            return types.SimpleNamespace(runtime_summaries=types.SimpleNamespace(sites=sites), stack_index_retry=None,
                                         callee_index_retries={json.dumps({**record, 'address': at}) for at in functions})
        with self.assertRaisesRegex(ValueError, 'beside a summarised division: 0x08000100, 0x08000200$'):
            named_values.refuse_beside_division(proof({0x08000010: 1}, 0x08000200, 0x08000100))
        named_values.refuse_beside_division(proof({}, 0x08000200))
        named_values.refuse_beside_division(proof({0x08000010: 1}, 0x08000200, named=False))


class StaleNameTests(Case):
    """A name means the latest value its instruction read, so none may outlive that instruction's next run."""

    def test_a_value_kept_from_an_earlier_pass_has_no_name(self):
        # r3 = u8[r4]; if (i) r0 = buf[r2]; r2 = r3 (the value of the pass before); r4 += 2
        def code(stale):
            use = (cmpi(6, 0), b('eq', 'skip'), *table(2 if stale else 3), label('skip'))
            return owner(*ZERO, movs(6, 0), movs(2, 0), label('head'), ldrb(3, 4), *use, copy(2, 3), addi(4, 2), addi(6, 1),
                         cmpi(6, 9), b('ls', 'head'))
        self.assertRefused(code(True))
        site = at(code(False), ldrb(3, 4))
        self.assertRows(code(False), (f'(u32)u8[R4@0x{site:08X}]@0x{site:08X}', 8))

    def test_no_state_holds_a_name_of_the_instruction_it_enters(self):
        seen = set()
        step = sip.Analysis.step

        def checked(analysis, state, site):
            if analysis.naming is not None:
                seen.add(analysis.check)
                self.assertFalse(passes.state_names(state, site), hex(site))
            return step(analysis, state, site)
        with patch.object(sip.Analysis, 'step', checked):
            for code in (FRAME_BYTE, WALK, COUNTER):
                self.refusal(code)
        self.assertEqual(seen, {False, True})
        self.assertTrue(passes.is_name(('read', 4, OWNER), OWNER))
        self.assertFalse(passes.is_name(('read', 4, OWNER), OWNER + 2))
        self.assertFalse(passes.is_name(('reg', OWNER), OWNER))         # a compare's operand, not a name
        # Retiring one name drops the whole expression, not the name out of it.
        for name in (('read', 4, OWNER), ('ld', 1, False, ('frame', -8), OWNER)):
            self.assertIsNone(passes.scrub(('bin', 'add', name, ('c', 1)), OWNER))
        self.assertIsNone(passes.scrub(('read', 4, OWNER), OWNER))


class ReportTests(Case):
    def test_the_report_replays_and_its_edits_fail(self):
        scratch = Path(os.environ.get('FFTA_TEST_SCRATCH', ROOT / 'build'))
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix='named_values_', dir=scratch)
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        rows = self.refusal(COUNTER).__cause__.entry['rows']
        premises = reviewed(COUNTER, rows)
        _, proof, env = default_tests.walk(COUNTER, premises=premises)
        for name, data in (('baserom.bin', env['rom']), ('symbols/functions.txt', env['index']), (sip.PREMISES_PATH, premises)):
            (root / name).parent.mkdir(exist_ok=True)
            (root / name).write_bytes(data)
        lines = [f"* compiled : `{env['data'].hex()}`", f'* buffer calls: {evidence.STACK_BUFFER_SUMMARY}',
                 f'* buffer proof SHA-256: `{proof.fingerprint()}`', *proof.loop_replay_lines(),
                 '* control flow: closed leaf CFG', f"**MATCH - byte identical** - {len(env['data'])}/{len(env['data'])} bytes"]

        def accepted(found):
            with patch.dict(os.environ, FFTA_ROM=str(root / 'baserom.bin')):
                return evidence.buffer_report_matches(found, root, OWNER, env['mapping'], stack_arguments=True)
        self.assertTrue(accepted(lines))
        place = next(n for n, line in enumerate(lines) if ' named values: ' in line)
        self.assertFalse(accepted(lines[:place] + lines[place + 1:]))
        self.assertFalse(accepted(lines[:place] + [lines[place].replace('0..2', '0..1')] + lines[place + 1:]))
        self.assertFalse(accepted([line for line in lines if ' rests on: ' not in line]))
        with patch.object(named_values.POLICY, 'enabled', False):
            self.assertFalse(accepted(lines))


FRAME_BYTE_SOURCE = """typedef unsigned char u8;
typedef unsigned int u32;
extern void func_08000400(u8 *out);
u32 func_08000200(void)
{
    u32 table[4];
    u8 index;

    table[0] = 3;
    table[1] = 1;
    table[2] = 4;
    table[3] = 9;
    func_08000400(&index);
    return table[index];
}
"""


@unittest.skipUnless(data_calls.tools_present(), 'fixed compiler and ARM tools required')
class NativeTests(unittest.TestCase):
    def test_a_compiled_frame_byte_index_matches_once_reviewed_and_replays(self):
        scratch = Path(os.environ.get('FFTA_TEST_SCRATCH', ROOT / 'build'))
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix='named_values_native_', dir=scratch) as directory:
            root = data_calls.build(Path(directory) / 'byte', FRAME_BYTE_SOURCE,
                                    [('func_08000400', 'movs r1, #2\nstrb r1, [r0]\nbx lr')])
            code, output, report = data_calls.run(root)
            self.assertNotEqual(code, 0)
            rows = json.loads(output[output.index('add:\n') + 5:output.rindex('}') + 1])['0x08000200']['rows']
            self.assertRegex(rows[0]['expression'], r'^\(u32\)u8\[entry_SP-0x[0-9a-f]+\]@0x080002[0-9A-F]{2}$')
            rom = (root / 'baserom.bin').read_bytes()
            (root / sip.PREMISES_PATH).write_text(json.dumps({'0x08000200': {
                'review': 'the callee stores 2 there', 'rows': rows, 'rests_on': [
                    {'function': '0x08000400', 'sha256': hashlib.sha256(rom[0x400:0x406]).hexdigest(),
                     'what': 'func_08000400, the only writer'}]}}))
            code, output, report = data_calls.run(root)
            self.assertEqual(code, 0, output)
            self.assertIn('verdict MATCH - byte identical', output)
            line, = [line for line in report.splitlines() if ' named values: ' in line]
            self.assertIn(rows[0]['expression'][5:], line)
            with patch.dict(os.environ, FFTA_ROM=str(root / 'baserom.bin')):
                self.assertTrue(evidence.report_matches(report, root, data_calls.A))
                self.assertFalse(evidence.report_matches(report.replace(line + '\n', ''), root, data_calls.A))


if __name__ == '__main__':
    unittest.main()
