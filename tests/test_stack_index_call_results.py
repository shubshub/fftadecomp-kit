"""A leaf callee's result and a remainder with a proved range (stack_index_call_results_profile)."""
import json
import os
from pathlib import Path
import random
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'tests'))
import data_buffer_profile as data_buffer
import match_evidence as evidence
import signed_remainder_leaf_profile as leaf
import stack_index_call_results_profile as call_results
import stack_index_pass_partition_profile as passes
import stack_index_precondition_profile as sip
# Modules only: importing their TestCase classes would run them here again.
import test_copy_helper_summary as copy_tests
import test_data_buffer_calls as data_calls
import test_default_stack_index as default_tests
import test_signed_remainder_leaf as base
import test_stack_index_pass_partition as parts
from test_stack_index_pass_partition import (OWNER, add3, addi, b, cmpi, copy, label, ldrb, mov_sp, movs, owner, strb, str_sp)

MODSI3, UMODSI3 = call_results.MODSI3, call_results.UMODSI3
RANDOM, RAW = 0x08015800, 0x08016000
LDR_R0, BX_LR = 0x6800, 0x4770                          # ldr r0, [r0]; bx lr
RANDOM_BODY = [LDR_R0, 0x0040, 0x0C40, BX_LR]           # lsls r0, #1; lsrs r0, #17
CALLEES = {**parts.CALLEES, RANDOM: RANDOM_BODY, RAW: [LDR_R0, BX_LR]}
READ_R2 = (mov_sp(1), add3(0, 1, 2), ldrb(0, 0))        # r0 = buf[r2]


def shifted(amount):                                    # lsrs r2, r0, #amount
    return 0x0800 | amount << 6 | 2


def span(low, high):
    return sip.norm('S', low, high, 0)


def walk(code, premises=None):
    with patch.dict(copy_tests.CALLEES, CALLEES):
        _, proof, _ = default_tests.walk(code, premises=premises)
    return proof.stack_index_retry['evidence'], proof


def call_site(code, token):
    return OWNER + 2 * sum(2 if item >= 0x08000000 else 1 for item in code[:code.index(token)])


class Case(parts.Case):
    def refusal(self, code):
        with self.assertRaises(ValueError) as caught:
            walk(code)
        return caught.exception

    def off(self):
        return patch.object(call_results.POLICY, 'enabled', False)


class AttemptTests(Case):
    # buf written whole; r0 = buf[random() >> 12], at most buf[7]
    CODE = owner(*parts.ZERO, copy(0, 4), RANDOM, shifted(12), *READ_R2)

    def result_lines(self, proof):
        return [line for line in proof.loop_replay_lines() if 'call result' in line]

    def test_a_proof_takes_the_place_of_a_row_on_the_call(self):
        site = call_site(self.CODE, RANDOM)
        with self.off():
            self.assertRows(self.CODE, (f'(u32)(ret(0x{site:08X}) >> 12)', 8))
        found, proof = walk(self.CODE)
        self.assertEqual(found['preconditions'], [])
        self.assertEqual(found['call_results'], {'policy': call_results.NAME, 'after': "a premise row on a call's result",
                                                 'results': [[site, 'leaf', RANDOM, 0, 0x7FFF]]})
        line, = self.result_lines(proof)
        self.assertEqual(line, f'* buffer stack index call result: `{call_results.NAME}` 0x{RANDOM:08X} called at 0x{site:08X} '
                               'returns 0x0..0x7fff: R0 at every return of its leaf body, from its ROM bytes')
        self.assertIn('* buffer stack index call result', data_buffer.FIELDS)
        self.assertIn('* buffer callee stack index call result', data_buffer.FIELDS)

    def test_a_refusal_is_retried_too(self):
        """buf[random() >> 12] written on every pass of a loop: a store gets no row."""
        code = owner(*parts.ZERO, movs(6, 0), label('head'), copy(0, 4), RANDOM, shifted(12), mov_sp(1), add3(0, 1, 2),
                     movs(3, 1), strb(3, 0), addi(6, 1), cmpi(6, 3), b('ls', 'head'), movs(0, 0))
        with self.off():
            plain = str(self.refusal(code))
        self.assertIn('premise rows admit loads only', plain)
        found, proof = walk(code)
        self.assertEqual([row[1:] for row in found['accesses']], [['store', 1, -24, -17, 0]])
        self.assertEqual(len(self.result_lines(proof)), 1)

    def test_a_refusal_no_row_can_settle_is_retried(self):
        """r2 = r5 == 0 ? 3 : random() >> 12: the paths join two expressions, so no row can name the index."""
        code = owner(*parts.ZERO, copy(5, 4), copy(0, 4), RANDOM, shifted(12), cmpi(5, 0), b('ne', 'on'), movs(2, 3), label('on'),
                     *READ_R2)
        with self.off():
            plain = self.refusal(code)
        self.assertIn('no premise can be stated', str(plain))
        found, _ = walk(code)
        self.assertEqual(found['preconditions'], [])
        self.assertTrue(str(plain).endswith(': ' + found['call_results']['after']))

    def test_only_a_call_the_rows_name_starts_the_second_run(self):
        """A row that names one call, whose result has no range, beside another call whose result has one."""
        row = {'expression': '(u32)ret(0x08000010)'}
        runs, retry = [], call_results.Retry(None)

        def derived(results):
            runs.append(results)
            return {'preconditions': [row]}
        with patch.object(call_results.Results, 'leaf', lambda results, target: sip.const(1) if target == RANDOM else None):
            retry.run(derived, {0x08000010: RAW, 0x08000020: RANDOM})
            self.assertEqual(runs, [None])
            retry.run(derived, {0x08000010: RANDOM, 0x08000020: RAW})
        self.assertEqual(len(runs), 3)

    def test_a_range_that_is_not_enough_leaves_everything_as_it_was(self):
        # 0..15 and an 8-byte array; a result no range is known for; buf[4..7] never written
        half = (movs(1, 0), str_sp(1, 0))
        for code in (owner(*parts.ZERO, copy(0, 4), RANDOM, shifted(11), *READ_R2),
                     owner(*parts.ZERO, copy(0, 4), RAW, shifted(12), *READ_R2),
                     owner(*half, copy(0, 4), RANDOM, shifted(12), *READ_R2)):
            with self.off():
                before = str(self.refusal(code))
            after = self.refusal(code)
            self.assertEqual(str(after), before)
            rows = after.__cause__.entry['rows']
            found, proof = walk(code, default_tests.entry(rows))
            with self.off():
                same, other = walk(code, default_tests.entry(rows))
            self.assertEqual(found, same)
            self.assertNotIn('call_results', found)
            self.assertEqual(proof.fingerprint(), other.fingerprint())

    def test_a_row_the_range_does_not_replace_stays(self):
        # Two loads: buf[random() >> 12], proved now, and buf[r4], still under its row.
        code = owner(*parts.ZERO, copy(5, 4), copy(0, 4), RANDOM, shifted(12), *READ_R2, copy(2, 5), *READ_R2)
        self.assertRows(code, ('(u32)entry_R0', 8))
        found, _ = walk(code, default_tests.entry(self.refusal(code).__cause__.entry['rows']))
        self.assertEqual(len(found['preconditions']), 1)
        self.assertIn('call_results', found)

    def test_with_loop_passes(self):
        """An array filled element by element, then read at a random place: both attempts together."""
        code = owner(*parts.loop(*parts.STORE), copy(0, 4), RANDOM, shifted(12), *READ_R2)
        with self.off():
            self.assertIn('ret(', self.refusal(code).__cause__.entry['rows'][0]['expression'])
        found, _ = walk(code)
        self.assertEqual([row[2:] for row in found['pass_partitions']['loops']], [[2, 8]])
        self.assertEqual(len(found['call_results']['results']), 1)
        with patch.object(passes.POLICY, 'enabled', False):
            self.refusal(code)

    def test_the_replaced_refusal_belongs_to_the_evidence_taken(self):
        class Inner:
            plain = 'the partition\'s'
        for enough in (True, False):
            retry, inner = call_results.Retry(lambda target: bytes.fromhex('0868400040' '0c7047'), (), Inner()), None

            def derived(results):
                retry.inner.plain = 'first' if results is None else 'second'
                rows = [] if enough and results is not None else [{'expression': '(u32)ret(0x08000010)'}]
                return {'preconditions': rows, **({} if results is None else {'call_results': {'results': []}})}
            with patch.object(call_results.Results, 'leaf', lambda results, target: sip.const(1)):
                found = retry.run(derived, {0x08000010: RANDOM})
            self.assertEqual(('call_results' in found, retry.inner.plain, retry.plain),
                             (enough, 'second' if enough else 'first', None))

    def test_a_record_of_an_earlier_analysis_is_not_evidence(self):
        found = parts.analysis(parts.FILL)
        results = call_results.Results(None)
        results.found[OWNER] = ['leaf', RANDOM, 0, 1]
        evidence_ = sip.prove_words(found.data, OWNER, sorted(found.syntactic_sites()), found.derivations, frozenset(), {},
                                    selector=sip.SELECTOR_V2, partitioned=True, results=results)
        self.assertEqual(evidence_['call_results'], {'results': []})

    def test_the_calls_that_leave_a_body(self):
        code = owner(RANDOM, movs(0, 0), RAW)
        data = copy_tests.assemble(OWNER, code)
        sites = [OWNER + 2 * at for at in range(len(data) // 2)]
        self.assertEqual({target for site, target in sip.called(data, OWNER, sites).items() if site == call_site(code, RANDOM)},
                         {RANDOM})
        self.assertEqual(sip.called(data, OWNER, [call_site(code, RAW)]), {call_site(code, RAW): RAW})
        inside = bytes.fromhex('00f000f8')                                 # bl to the next instruction, in the body
        self.assertEqual(sip.called(inside + b'\0\0', OWNER, [OWNER]), {})


class LeafTests(unittest.TestCase):
    def test_what_a_leaf_body_is(self):
        def result(*code):
            return call_results.leaf_result(b''.join(raw.to_bytes(2, 'little') for raw in code), RANDOM)
        self.assertEqual(result(*RANDOM_BODY)[:3], ('S', 0, 0x7FFF))
        self.assertEqual(result(movs(0, 9), BX_LR)[:3], ('S', 9, 9))
        # cmp r1, #0; beq L; movs r0, #3; bx lr; L: movs r0, #40; bx lr     every return counts
        self.assertEqual(result(cmpi(1, 0), 0xD001, movs(0, 3), BX_LR, movs(0, 40), BX_LR)[:3], ('S', 3, 40))
        self.assertEqual(result(*[movs(0, 1)] * 31, BX_LR)[:3], ('S', 1, 1))
        refused = {
            'too long': [movs(0, 1)] * 32 + [BX_LR], 'unknown result': [LDR_R0, BX_LR],
            'one unknown return': [cmpi(1, 0), 0xD001, movs(0, 3), BX_LR, LDR_R0, BX_LR],
            'a call': [movs(0, 1), 0xF000, 0xF800, BX_LR], 'a software interrupt': [movs(0, 1), 0xDF06, BX_LR],
            'a push': [0xB500, movs(0, 1), BX_LR], 'a local': [0xB081, movs(0, 1), 0xB001, BX_LR],
            'a stack load': [0x9800, movs(0, 1), BX_LR], 'a frame address': [0xA800, movs(0, 1), BX_LR],
            'SP copied': [mov_sp(1), movs(0, 1), BX_LR], 'LR written': [0x468E, movs(0, 1), BX_LR],
            'LR read': [0x4671, movs(0, 1), BX_LR], 'another return': [movs(0, 1), 0x4708],
            'mov pc, lr': [movs(0, 1), 0x46F7], 'runs off its end': [movs(0, 1)],
            # One return by bx lr and one by bx r1, or by a call: the second is not to be left out of the range.
            'another return on one path': [cmpi(1, 0), 0xD001, movs(0, 3), BX_LR, movs(0, 40), 0x4708],
            'a call that leaves the body': [0xF001, 0xF800, movs(0, 1), BX_LR],
        }
        for name, code in refused.items():
            with self.subTest(name):
                self.assertIsNone(result(*code))


def routine(rom, pc, r0, r1):
    """R0 after the ROM's routine at ``pc``, by a small interpreter of the instructions the two routines use."""
    r, stack, z, c, n, v, stop = [r0, r1] + [0] * 11, [], 0, 0, 0, 0, 0xFFFFFFFE
    lr = stop
    half = lambda at: int.from_bytes(rom[at - 0x08000000:at - 0x08000000 + 2], 'little')
    M = 0xFFFFFFFF
    for _ in range(4000):
        if pc == stop:
            return r[0]
        w, at = half(pc), pc
        pc += 2
        d, s, i, h = w & 7, w >> 3 & 7, w >> 6 & 31, w >> 8 & 7
        if w >> 11 == 0b00100:                                             # movs
            r[h] = w & 255
        elif w >> 11 == 0b00101 or w & 0xFFC0 == 0x4280 or w & 0xFF00 == 0x4500:       # cmp
            left, right = (r[h], w & 255) if w >> 11 == 0b00101 else (r[d], r[s])
            assert w & 0xFF00 != 0x4500
            z, c, n = left == right, left >= right, (left - right & M) >> 31
            v = ((left ^ right) & (left ^ (left - right))) >> 31 & 1
        elif w >> 11 == 0b00000 or w >> 11 == 0b00001:                     # lsls, lsrs (or #32)
            r[d] = r[s] << i & M if w >> 11 == 0 else r[s] >> (i or 32)
            z, n = r[d] == 0, r[d] >> 31
        elif w & 0xFC00 == 0x1800:                                         # adds, subs registers
            other = r[w >> 6 & 7]
            r[d] = (r[s] - other if w & 0x200 else r[s] + other) & M
        elif w & 0xFC00 == 0x4000 and w >> 6 & 15 in (0, 7, 8, 9, 12):     # ands, rors, tst, rsbs, orrs
            op, a, b_ = w >> 6 & 15, r[d], r[s]
            turn = b_ & 31
            value = {0: a & b_, 7: (a >> turn | a << 32 - turn) & M, 8: a & b_, 9: -b_ & M, 12: a | b_}[op]
            z, n = value == 0, value >> 31
            if op != 8:
                r[d] = value
        elif w & 0xFF00 == 0x4600:                                         # mov
            target, source = d | w >> 4 & 8, w >> 3 & 15
            value = lr if source == 14 else r[source]
            if target == 15:
                pc = value
            else:
                r[target] = value
        elif w & 0xF000 == 0xD000:
            taken = {0: z, 1: not z, 2: c, 3: not c, 5: not n, 8: c and not z, 9: not c or z}[w >> 8 & 15]
            pc = at + 4 + 2 * ((w & 255) - 256 if w & 128 else w & 255) if taken else pc
        elif w >> 11 == 0b11100:
            pc = at + 4 + 2 * ((w & 0x7FF) - 0x800 if w & 0x400 else w & 0x7FF)
        elif w & 0xFE00 == 0xB400:
            stack.extend([lr] * (w >> 8 & 1) + [r[k] for k in range(7, -1, -1) if w >> k & 1])
        elif w & 0xFE00 == 0xBC00:
            for k in range(8):
                if w >> k & 1:
                    r[k] = stack.pop()
            pc = stack.pop() if w >> 8 & 1 else pc
        elif w >> 11 == 0b11110:                                           # bl
            offset = (w & 0x7FF) << 12 | (half(pc) & 0x7FF) << 1
            lr, pc = pc + 2, at + 4 + (offset - 0x800000 if offset & 0x400000 else offset)
        else:
            raise AssertionError(f'0x{w:04X} at 0x{at:08X}')
    raise AssertionError('no return')


class RemainderTests(unittest.TestCase):
    RUNTIMES = (UMODSI3, MODSI3)

    def call(self, target, dividend, divisor, runtimes=RUNTIMES):
        results = call_results.Results(None, runtimes)
        state = sip.State((), 0, (dividend, divisor) + (sip.TOP,) * 14, (None,) * 16, None, tuple(range(16)))
        return results(state, OWNER, target, True), results

    def test_the_range_and_its_record(self):
        for target, dividend, divisor, high in (
                (MODSI3, span(0, 0x7FFF), span(1, 5), 4), (MODSI3, span(0, 3), span(1, 9), 3),
                (MODSI3, span(0, 0x27FFFFFF), sip.const(3), 2), (MODSI3, sip.const(8), sip.const(1), 0),
                (MODSI3, span(0, sip.SIGNED_MAX), span(4, sip.SIGNED_MAX), sip.SIGNED_MAX - 1),
                (UMODSI3, sip.TOP, sip.const(10), 9), (UMODSI3, sip.TOP, span(4, sip.MASK), sip.MASK - 1),
                (UMODSI3, span(0, 0x27FFFFFF), span(1, 3), 2)):
            with self.subTest(target=hex(target), dividend=dividend, divisor=divisor):
                value, results = self.call(target, dividend, divisor)
                self.assertEqual(value[:3], ('S', 0, high))
                self.assertEqual(results.evidence(), [[OWNER, 'remainder', target, 0, high, dividend[2], *divisor[1:3]]])

    def test_no_range(self):
        pointer = sip.exact_alias(-4)
        for target, dividend, divisor in (
                (UMODSI3, span(0, 0x28000000), span(3, 9)), (MODSI3, span(0, 0x28000000), span(3, 9)),   # the ROM's defect
                (UMODSI3, span(0, 9), span(0, 5)), (MODSI3, span(0, 9), span(0, 5)),                     # maybe 0
                (MODSI3, sip.TOP, sip.const(10)), (MODSI3, span(0, 0x80000000), sip.const(10)),          # maybe negative
                (MODSI3, span(0, 9), span(4, 0x80000000)),
                (UMODSI3, pointer, sip.const(5)), (UMODSI3, span(0, 9), pointer),
                # The tag alone says address: a range of them whose numbers would do.
                (UMODSI3, sip.norm('A', 0, 8, 2, True), sip.const(5)), (UMODSI3, span(0, 9), sip.norm('A', 4, 8, 2, True))):
            with self.subTest(target=hex(target), dividend=dividend, divisor=divisor):
                value, results = self.call(target, dividend, divisor)
                self.assertIsNone(value)
                self.assertEqual(results.evidence(), [])
        # Only a routine the proof summarises, and only the two remainders.
        self.assertIsNone(self.call(UMODSI3, span(0, 9), sip.const(5), (MODSI3,))[0])
        self.assertIsNone(self.call(leaf.ENTRIES['__udivsi3'], span(0, 9), sip.const(5), leaf.ENTRIES.values())[0])

    def test_the_record_covers_every_state(self):
        _, results = self.call(MODSI3, sip.const(9), sip.const(4))
        state = lambda *regs: sip.State((), 0, regs + (sip.TOP,) * (16 - len(regs)), (None,) * 16, None, tuple(range(16)))
        results(state(span(0, 20), span(2, 7)), OWNER, MODSI3, True)
        self.assertEqual(results.evidence(), [[OWNER, 'remainder', MODSI3, 0, 6, 20, 2, 7]])
        results(state(), OWNER, MODSI3, False)                      # outside the check pass nothing is recorded
        self.assertEqual(len(results.evidence()), 1)
        results(state(), OWNER, MODSI3, True)
        with self.assertRaisesRegex(sip.Refusal, f'the remainder at 0x{OWNER:08X} has a range on some passes only'):
            results.evidence()
        results.start()
        self.assertEqual(results.evidence(), [])

    def test_the_rom_s_own_routines_stay_in_the_range(self):
        """Run on their bytes: on the edges of the stated region, on random pairs, and just outside it."""
        rom = base.approved_rom()
        if rom is None:
            self.skipTest('FFTA_ROM must reference the approved ROM')
        rng = random.Random(24)
        edges = [0, 1, 2, 3, 7, 0x7FFF, 0x8000, 0x10000, 0x07FFFFFF, 0x08000000, 0x20000000, 0x27FFFFFF]
        above = [0x28000000, 0x30000000, 0x50000000, 0x78000000, 0x7FFFFFFF, 0x80000000, 0xC0000000, 0xF0000000, 0xFFFFFFFF]
        pairs = [(x, y) for x in edges for y in (1, 2, 3)]
        pairs += [(x, y) for x in edges + above for y in (4, 5, 6, 7, 8, 10, 0x100, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF)]
        pairs += [(rng.getrandbits(rng.randrange(1, 33)), max(4, rng.getrandbits(rng.randrange(3, 33)))) for _ in range(1500)]
        pairs += [(rng.randrange(0x28000000), rng.randrange(1, 4)) for _ in range(300)]
        for target in self.RUNTIMES:
            checked = 0
            for x, y in pairs:
                value = call_results.remainder(target, sip.const(x), sip.const(y))
                if value is None:
                    self.assertTrue(target == MODSI3 and max(x, y) > sip.SIGNED_MAX, (hex(x), hex(y)))
                    continue
                found = routine(rom, target, x, y)
                self.assertEqual(found, x % y, (hex(target), hex(x), hex(y)))
                self.assertLessEqual(found, value[2])
                checked += 1
            self.assertGreater(checked, 1000)
        # The limits are the ROM's: one step outside, its routines return more than the divisor allows.
        for x, y, wrong in ((0x28000000, 1, 0x20000000), (0x50000000, 2, 0x40000000), (0x78000000, 3, 0x60000000)):
            for target in self.RUNTIMES:
                self.assertEqual(routine(rom, target, x, y), wrong)
                self.assertIsNone(call_results.remainder(target, sip.const(x), sip.const(y)))
        self.assertEqual(routine(rom, UMODSI3, 0xC0000000, 1), 0x40000000)


FILL = ''.join(f'    weights[{index}] = {value};\n' for index, value in enumerate((3, 1, 4, 1, 5, 9, 2, 6, 5, 3)))
SOURCE = 'typedef unsigned char u8;\ntypedef int s32;\n' + base.HEADER + """extern s16 func_08000500(void);
extern void func_08000400(u32 value, u16 *out);
u32 func_08000200(u32 value, s32 number)
{
    u8 weights[10];
%s
%s%s    return weights[%s];
}
"""
SEED = 'ldr r2, =0x03000000\nldr r1, [r2]\nldr r0, =0x41C64E6D\nmuls r0, r1, r0\nstr r0, [r2]\n%s\nbx lr\n.ltorg'
RANDOM_C, WIDE_C = SEED % 'lsls r0, r0, #1\nlsrs r0, r0, #17', SEED % 'lsrs r0, r0, #16'
# value % (value & 7) in a callee that also gets a local: a division without a numeric record.
DIVIDES = 'push {r4, lr}\nadds r4, r1, #0\nmovs r1, #7\nands r1, r0\nbl rt_umodsi3\nstrh r0, [r4]\npop {r4}\npop {r1}\nbx r1'


@unittest.skipUnless(data_calls.tools_present(), 'fixed compiler and ARM tools required')
class CompiledTests(unittest.TestCase):
    """match.py on compiled owners beside the ROM's own division routines."""

    @classmethod
    def setUpClass(cls):
        cls.runtime = base.approved_rom()
        if cls.runtime is None:
            raise unittest.SkipTest('FFTA_ROM must reference the approved ROM')
        scratch = Path(os.environ.get('FFTA_TEST_SCRATCH', ROOT / 'build'))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix='call_results_', dir=scratch)

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def fixture(self, name, index, local='', call='', random_=RANDOM_C):
        return base.build(Path(self.temporary.name) / name, SOURCE % (local, call, FILL, index),
                          [('func_08000400', DIVIDES), ('func_08000500', random_)], runtime=self.runtime)

    def replays(self, root, report):
        with patch.dict(os.environ, FFTA_ROM=str(root / 'baserom.bin')):
            return evidence.report_matches(report, str(root), base.A)

    def test_an_index_below_a_constant_divisor(self):
        for name, index, count, text in (
                ('unsigned', 'value', 1, '0x08142B28 called at 0x[0-9A-F]{8} returns 0x0..0x9: a dividend 0..0xffffffff and '
                                                    'a divisor 0xa..0xa, both proved here'),
                ('random', 'func_08000500() % 10', 2, '0x08142950 called at 0x[0-9A-F]{8} returns 0x0..0x9: a dividend 0..0x7fff and')):
            with self.subTest(name):
                # Divided before the array is written: a frame address left in R2 or R3 may not meet the runtime.
                call = '    value = (u8)(value % 10);\n' if name == 'unsigned' else ''
                root = self.fixture(name, index, call=call)
                code, output, report = base.run(root)
                self.assertEqual(code, 0, output)
                self.assertIn('verdict MATCH - byte identical', output)
                lines = [line for line in report.splitlines() if line.startswith('* buffer stack index call result: ')]
                self.assertEqual(len(lines), count)
                self.assertRegex(lines[-1], text)
                self.assertNotIn('* buffer stack index premise', report)
                code, output, _ = base.run(root, '--check-report', '--no-write')
                self.assertEqual(code, 0, output)
                self.assertTrue(self.replays(root, report))
                for line in lines:
                    self.assertFalse(self.replays(root, report.replace(line + '\n', '')))
                    self.assertFalse(self.replays(root, report.replace(line, line.replace('returns 0x0..0x', 'returns 0x0..0x1'))))
                with patch.object(call_results.POLICY, 'enabled', False):
                    self.assertRegex(str(base.cli(root)[0]), 'need a reviewed entry')
                    self.assertFalse(self.replays(root, report))

    def test_what_stays_refused(self):
        """One value too many, a dividend that may be negative, a leaf that returns 16 bits as a signed value."""
        for name, index, options in (('above', 'value', dict(call='    value = (u8)(value % 11);\n')),
                                     ('signed', 'number', dict(call='    number %= 10;\n')),
                                     ('wide', 'func_08000500() % 10', dict(random_=WIDE_C))):
            with self.subTest(name):
                self.assertRegex(str(base.cli(self.fixture(name, index, **options))[0]),
                                 '(?s)^compile failed:\n.*default stack-index retry: stack index: ')

    def test_a_row_on_a_call_beside_a_division_without_a_record(self):
        """The callee's division has no numeric record, so no row may name a call's result: also not that of a leaf callee
        whose range is too wide, or of a remainder this rule bounds in another place."""
        root = self.fixture('open', 'func_08000500()', local='    u16 rest[2];\n', call='    func_08000400(value, rest);\n')
        code, output, _ = base.run(root)
        self.assertNotEqual(code, 0)
        entry, _ = json.JSONDecoder().raw_decode(output[output.rindex('{\n  "0x08000200"'):])
        self.assertIn('ret(0x0800', json.dumps(entry))
        entry['0x08000200']['review'] = 'fixture'
        (root / 'config/stack_index_premises.json').write_text(json.dumps(entry))
        code, output, report = base.run(root)
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertIn('names the result of the call at 0x0800', output)
        # An index the range proves needs no row: the same function is admitted.
        root = self.fixture('open_bounded', 'func_08000500() % 10', local='    u16 rest[2];\n',
                            call='    func_08000400(value, rest);\n')
        code, output, report = base.run(root)
        self.assertEqual(code, 0, output)
        self.assertIn('operands not constrained', report)


if __name__ == '__main__':
    unittest.main()
