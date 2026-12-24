"""Counted-loop passes kept apart in the default stack-index analysis (stack_index_pass_partition_profile)."""
import contextlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import types
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'tests'))
import match_evidence as evidence
import callee_saved_watch
import callee_stack_index_profile as callee_index
import data_buffer_profile as data_buffer
import default_stack_index_profile as default_index
import push
import resource_abort
import stack_index_frame_words_profile as frame_words
import stack_index_named_values_profile as named_values
import stack_index_pass_partition_profile as passes
import stack_index_precondition_profile as sip
import status
# Modules only: importing their TestCase classes would run them here again.
import test_callee_stack_index as callee_tests
import test_copy_helper_summary as copy_tests
import test_data_buffer_calls as data_calls
import test_default_stack_index as default_tests

OWNER, READ = copy_tests.OWNER, copy_tests.READ
NOP, LOADS_R4, GET = 0x08014800, 0x08014000, 0x08015000
# NOP: bx lr.  LOADS_R4: ldr r0, [r4]; bx lr.  GET: ldr r0, [r0]; bx lr (a result no attempt can bound).
CALLEES = {NOP: [0x4770], LOADS_R4: [0x6820, 0x4770], GET: [0x6800, 0x4770]}


# ---- a small Thumb assembler: halfwords, call targets, ('L', name) labels, ('b', condition, name) -----------
CONDITIONS = dict(eq=0, ne=1, hs=2, lo=3, hi=8, ls=9, al=None)


def movs(rd, value): return 0x2000 | rd << 8 | value
def cmpi(rn, value): return 0x2800 | rn << 8 | value
def addi(rd, value): return 0x3000 | rd << 8 | value
def subi(rd, value): return 0x3800 | rd << 8 | value
def cmpr(rn, rm): return 0x4280 | rm << 3 | rn
def cmph(rn, rm): return 0x4500 | rm << 3 | rn & 7 | (rn & 8) << 4
def ands(rd, rm): return 0x4000 | rm << 3 | rd
def lsls(rd, rm, amount): return amount << 6 | rm << 3 | rd
def add3(rd, rn, rm): return 0x1800 | rm << 6 | rn << 3 | rd
def copy(rd, rn): return 0x1c00 | rn << 3 | rd                      # adds rd, rn, #0
def mov_sp(rd): return 0x4668 | rd                                  # mov rd, sp
def strb(rd, rn, offset=0): return 0x7000 | offset << 6 | rn << 3 | rd
def ldrb(rd, rn, offset=0): return 0x7800 | offset << 6 | rn << 3 | rd
def ldr(rd, rn): return 0x6800 | rn << 3 | rd
def str_sp(rd, words): return 0x9000 | rd << 8 | words
def ldr_sp(rd, words): return 0x9800 | rd << 8 | words
def add_sp(rd, words): return 0xa800 | rd << 8 | words              # add rd, sp, #4 * words


def label(name): return ('L', name)
def b(condition, name): return ('b', condition, name)


def assemble(*items):
    """The tokens copy_tests.assemble takes, with the branches resolved."""
    at, labels, out = 0, {}, []
    for item in items:
        if type(item) is tuple and item[0] == 'L':
            labels[item[1]] = at
        else:
            at += 4 if type(item) is int and item >= 0x08000000 else 2
    at = 0
    for item in items:
        if type(item) is tuple and item[0] == 'L':
            continue
        if type(item) is tuple:
            distance = (labels[item[2]] - at - 4) // 2
            condition = CONDITIONS[item[1]]
            item = 0xe000 | distance & 0x7ff if condition is None else 0xd000 | condition << 8 | distance & 0xff
        out.append(item)
        at += 4 if item >= 0x08000000 else 2
    return out


# ---- owners: push {r4-r6, lr}; sub sp, #frame; adds r4, r0, #0; <body>; add sp, #frame; pop; bx r1 ----------
def owner(*body, frame=8):
    return assemble(0xb570, 0xb080 | frame // 4, copy(4, 0), *body, 0xb000 | frame // 4, 0xbc70, 0xbc02, 0x4708)


TOP = 16                                    # bytes of saved registers: buf is entry_SP-TOP-frame
ZERO = (movs(1, 0), str_sp(1, 0), str_sp(1, 1))                      # an 8-byte buf zeroed by whole words
ADDRESS = (mov_sp(1), add3(0, 1, 2))                                # r0 = &buf[r2]
STORE = (*ADDRESS, movs(3, 0), strb(3, 0))                          # buf[r2] = 0


STORE_AT_MASK7 = (movs(2, 7), ands(2, 4), *STORE)                   # buf[entry_R0 & 7] = 0


def read(mask, index=4):                    # r0 = buf[index & mask]
    return movs(2, mask), ands(2, index), mov_sp(1), add3(0, 1, 2), ldrb(0, 0)


def loop(*body, counter=2, first=0, last=7, name='head'):
    """for (r<counter> = first; r<counter> <= last; r<counter>++) body"""
    return (movs(counter, first), label(name), *body, addi(counter, 1), cmpi(counter, last), b('ls', name))


def counted(*body, after=read(7), **options):
    return owner(*loop(*body, **options), *after)


FILL = counted(*STORE)
SKIP_LAST = (cmpi(2, 7), b('eq', 'skip'), *STORE, label('skip'))


def analysis(code, kind=sip.Analysis, **options):
    """The analysis of ``code`` alone, with every `adds rd, rn, rm` deferred to it."""
    data = copy_tests.assemble(OWNER, code)
    sites = frozenset(OWNER + 2 * at for at, token in enumerate(code) if token & 0xfe00 == 0x1800)
    return kind(data, OWNER, sites, frozenset(), {}, signed_shift_congruence=True, **options)


def walk(code, premises=None):
    """The default retry's (evidence, proof) for ``code``; its refusal is raised."""
    with patch.dict(copy_tests.CALLEES, CALLEES):
        _, proof, _ = default_tests.walk(code, premises=premises)
    return proof.stack_index_retry['evidence'], proof


@contextlib.contextmanager
def disabled():
    with patch.object(passes.POLICY, 'enabled', False):
        yield


def without_named_values():
    """The attempt after this one, which may name a counter in a premise row, taken off."""
    return patch.object(named_values.POLICY, 'enabled', False)


class Case(unittest.TestCase):
    maxDiff = None

    def refusal(self, code):
        with self.assertRaises(ValueError) as caught:
            walk(code)
        return caught.exception

    def plain(self, code):
        """The refusal text without the rule; the rule must have something to do."""
        with disabled():
            error = self.refusal(code)
        self.assertIsInstance(error.__cause__, sip.Refusal, error)
        return str(error)

    def assertRefused(self, code, partitioned=None):
        """Refused with the plain text, after a partitioned attempt that refused for ``partitioned``."""
        plain, error = self.plain(code), self.refusal(code)
        self.assertEqual(str(error), plain)
        self.assertIsInstance(error.__cause__, sip.Refusal)
        if partitioned is not None:
            self.assertRegex(str(error.__cause__.__context__), partitioned)

    def assertAdmitted(self, code, *loops):
        """Refused by the plain analysis, admitted with these (counter, passes) and no premise row."""
        plain = self.plain(code)
        found, proof = walk(code)
        self.assertEqual([tuple(row[2:]) for row in found['pass_partitions']['loops']], list(loops))
        self.assertTrue(plain.endswith(': ' + found['pass_partitions']['after']), plain)
        self.assertEqual(found['preconditions'], [])
        return found, proof

    def assertRows(self, code, *expected):
        """The refusal asks for exactly these (expression, bound) rows; the rows are returned."""
        refusal = self.refusal(code).__cause__
        self.assertIsInstance(refusal, sip.PremiseRefusal, refusal)
        rows = refusal.entry['rows']
        self.assertEqual([(row['expression'], row['bound']) for row in rows], list(expected))
        return rows

    def assertUnchanged(self, code):
        """Admitted without a partition: the same evidence with the rule on and off."""
        with disabled():
            before, proof = walk(code)
        after, same = walk(code)
        self.assertEqual(after, before)
        self.assertNotIn('pass_partitions', after)
        self.assertEqual(same.fingerprint(), proof.fingerprint())
        self.assertEqual(same.loop_replay_lines(), proof.loop_replay_lines())
        return after


def accesses(found):
    return [tuple(record[1:]) for record in found['accesses']]


# frame-words probes: a fact, a load or a call result named on one pass and used on the next
def identity(every_pass):
    store = (movs(3, 0), strb(3, 0))
    body = (*store, ldrb(3, 0)) if every_pass else \
        (cmpi(2, 0), b('ne', 'load'), *store, b('al', 'next'), label('load'), ldrb(3, 0), label('next'))
    return counted(*ADDRESS, *body, after=(movs(0, 0),))


def loaded_index(stale):
    """r3 = u8[entry_R0]; on pass 1 read buf[15 & r3] (or r5, r3 of pass 0); then u8[entry_R0] = 1"""
    use = (cmpi(2, 0), b('eq', 'skip'), movs(0, 15), ands(0, 5 if stale else 3), mov_sp(1), add3(0, 1, 0),
           ldrb(0, 0), label('skip'))
    return owner(*ZERO, *loop(ldrb(3, 4), *use, copy(5, 3), movs(0, 1), strb(0, 4), last=1), *FILLED, frame=16)


def returned_index(stale):
    use = (cmpi(6, 0), b('eq', 'skip'), movs(3, 15), ands(3, 5 if stale else 0), mov_sp(1), add3(3, 1, 3),
           ldrb(3, 3), label('skip'))
    return owner(*ZERO, *loop(GET, *use, copy(5, 0), counter=6, last=1), *FILLED, frame=16)


def owned_index(stale, word):
    """r6 = sp + (15 & u8[entry_R0]), read through on pass 1 before (stale) or after it is made again;
    ``word`` parks it in [sp, #16] between."""
    park, fetch = ((str_sp(6, 4),), (ldr_sp(6, 4),)) if word else ((), ())
    make = (movs(0, 15), ands(0, 3), mov_sp(1), add3(6, 1, 0), *park)
    use = (cmpi(2, 0), b('eq', 'skip'), *fetch, ldrb(0, 6), label('skip'))
    body = (ldrb(3, 4), *(use + make if stale else make + use), movs(0, 1), strb(0, 4))
    return owner(*ZERO, *loop(*body, last=1), *FILLED, frame=20 if word else 16)


# A second array, filled element by element at sp+8 and read back: the plain analysis refuses the read.
FILLED = (movs(2, 0), label('fill'), mov_sp(1), addi(1, 8), add3(0, 1, 2), movs(3, 0), strb(3, 0), addi(2, 1),
          cmpi(2, 3), b('ls', 'fill'), movs(2, 3), ands(2, 4), mov_sp(1), addi(1, 8), add3(0, 1, 2), ldrb(0, 0))


class LoopTests(Case):
    def test_a_filled_array_is_admitted_and_reported(self):
        found, proof = self.assertAdmitted(FILL, (2, 8))
        self.assertEqual(accesses(found), [('store', 1, -24, -17, 0), ('load', 1, -24, -17, 0)])
        (head, latch, _, _), = found['pass_partitions']['loops']
        self.assertEqual((FILL[head // 2], FILL[latch // 2] >> 8), (mov_sp(1), 0xd9))
        line, = [line for line in proof.loop_replay_lines()
                 if line.startswith('* buffer stack index pass partition: ')]
        self.assertIn(f'`{passes.NAME}` loop 0x{OWNER + head:08X}..0x{OWNER + latch:08X}, counter R2: 8 passes', line)
        self.assertIn(found['pass_partitions']['after'], line)
        self.assertIn('* buffer stack index pass partition', data_buffer.FIELDS)
        changed = json.loads(json.dumps(proof.stack_index_retry))
        del changed['evidence']['pass_partitions']
        fingerprint = proof.fingerprint()
        with patch.object(proof, 'stack_index_retry', changed):
            self.assertNotEqual(proof.fingerprint(), fingerprint)

    def test_the_policy_object_restores_the_plain_refusal(self):
        self.assertEqual(self.plain(FILL), 'unsupported stack-alias use or escape; default stack-index retry: stack '
                         'index: index range reads uninitialised local bytes in [-24, -16); no array bytes are '
                         'available at the index-zero address')

    def test_only_the_default_policy_is_retried(self):
        self.assertIsNone(sip.Policy.pass_partition)
        self.assertIsInstance(default_index.IndexPolicy(OWNER, b'', None).pass_partition, passes.Retry)
        data = copy_tests.assemble(OWNER, FILL)
        found = analysis(FILL)

        def finish(policy):
            policy.derivations = set(found.derivations)
            instructions = [types.SimpleNamespace(address=site) for site in sorted(found.syntactic_sites())]
            return policy.finish(data, OWNER, instructions, {})
        with self.assertRaisesRegex(sip.Refusal, 'uninitialised') as caught, \
                patch.object(passes, 'Partition', side_effect=AssertionError('partitioned')):
            finish(sip.Policy(OWNER, len(data), sip.SELECTOR_V2))
        evidence = finish(default_index.IndexPolicy(OWNER, data, None))
        self.assertEqual(evidence['pass_partitions']['after'], str(caught.exception))

    def test_a_decreasing_counter_and_register_limits_are_loops_too(self):
        down = owner(movs(2, 8), label('head'), subi(2, 1), *STORE, cmpi(2, 0), b('ne', 'head'), *read(7))
        self.assertAdmitted(down, (2, 8))
        for limit, compare in (((), cmpr(2, 5)), ((0x46a8,), cmph(2, 8))):           # mov r8, r5; cmp r2, r8
            code = owner(movs(5, 7), *limit, movs(2, 0), label('head'), *STORE, addi(2, 1), compare, b('ls', 'head'), *read(7))
            self.assertAdmitted(code, (2, 8))

    def test_an_unbounded_limit_leaves_the_loop_unpartitioned(self):
        def code(limit):
            return owner(limit, movs(2, 0), label('head'), *STORE, addi(2, 1), cmpr(2, 5), b('ls', 'head'), *read(7))
        self.assertRefused(code(ldr(5, 4)), 'no loop pass has an exact counter|leaves the allocated')
        self.assertAdmitted(code(movs(5, 7)), (2, 8))

    def test_a_counter_that_is_not_exact_is_not_partitioned_by_its_bound(self):
        # i starts at entry_R0 & 7: each pass has a range, never a value.
        code = owner(movs(2, 7), ands(2, 4), label('head'), *STORE, addi(2, 1), cmpi(2, 7), b('ls', 'head'), *read(7))
        self.assertRefused(code, 'no loop pass has an exact counter|uninitialised')

    def test_a_backward_branch_without_its_compare_is_no_loop(self):
        # mov r8, r8 between the compare and the branch keeps the flags.
        code = owner(movs(2, 0), label('head'), *STORE, addi(2, 1), cmpi(2, 7), 0x46c0, b('ls', 'head'), *read(7))
        self.assertRefused(code, 'no counted loop to partition')

    def test_a_byte_a_path_may_skip_stays_uninitialised(self):
        # An extra i++ when entry_R0 & 1; a break before the store.
        extra = counted(*STORE, movs(3, 1), ands(3, 4), cmpi(3, 0), b('eq', 'skip'), addi(2, 1), label('skip'))
        self.plain(extra)
        self.assertRows(extra, ('(u32)(7 & entry_R0)', 1))
        early = owner(movs(2, 0), label('head'), cmpr(4, 2), b('eq', 'out'), *STORE, addi(2, 1), cmpi(2, 7),
                      b('ls', 'head'), label('out'), *read(7))
        self.assertRefused(early, 'uninitialised')

    def test_a_pass_that_skips_its_store(self):
        self.plain(counted(*SKIP_LAST))
        self.assertRows(counted(*SKIP_LAST), ('(u32)(7 & entry_R0)', 7))
        found, _ = self.assertAdmitted(counted(*SKIP_LAST, after=read(3)), (2, 8))
        self.assertEqual(accesses(found), [('store', 1, -24, -18, 0), ('load', 1, -24, -21, 0)])

    def test_one_pass_that_leaves_the_array_refuses(self):
        self.assertRefused(counted(*STORE, last=8), 'saved register')
        # buf[i + (entry_R0 & 1)] = 0: pass 7 may write the saved r4 word.
        may = owner(*ZERO, *loop(movs(3, 1), ands(3, 4), add3(3, 3, 2), mov_sp(1), add3(0, 1, 3), movs(3, 0),
                                 strb(3, 0)), *read(7))
        self.assertRefused(may, 'do not all state one premise row')

    def test_nested_loops_keep_a_context_only_inside_its_region(self):
        def code(offset):
            inner = (cmpi(5, 0), b('ne', 'read'), *STORE, b('al', 'next'), label('read'), mov_sp(1), add3(0, 1, 2),
                     ldrb(3, 0, offset), label('next'))
            return owner(*loop(*loop(*inner, last=3, name='inner'), counter=5, last=1), movs(0, 0))
        self.assertRefused(code(4), 'uninitialised')
        found, _ = self.assertAdmitted(code(0), (5, 2), (2, 4))
        self.assertEqual(accesses(found), [('store', 1, -24, -21, 0), ('load', 1, -24, -21, 0)])

    def test_the_key_of_an_edge(self):
        """Keyed by an exact counter, on entry to the head, while inside the region, with a bounded limit."""
        code = owner(movs(5, 7), movs(2, 0), label('head'), *STORE, addi(2, 1), cmpr(2, 5), b('ls', 'head'), *read(7))
        partition = passes.Partition(analysis(code))
        (head, (region, counter, limit, latch)), = partition.loops.items()
        self.assertEqual((counter, limit, code[(latch - OWNER) // 2] >> 8), (2, 5, 0xd9))
        self.assertEqual(region, set(range(head, latch + 2, 2)))
        exact, span, bounded, unbounded = sip.const(3), ('S', 0, 7, 0), ('S', 0, passes.MAX_PASSES, 0), \
            ('S', 0, passes.MAX_PASSES + 1, 0)

        def key(context, site, value, bound):
            regs = [sip.TOP] * 16
            regs[2], regs[5] = value, bound
            return partition.context(context, site, sip.State((), 0, tuple(regs), (None,) * 16, None))
        self.assertEqual(key((), head, exact, exact), ((head, 3),))
        self.assertEqual(key((), head, exact, bounded), ((head, 3),))
        self.assertEqual(partition.seen, {head: {3}})
        for value, bound in ((span, exact), (exact, unbounded), (exact, sip.POISON), (sip.exact_alias(-4), exact)):
            self.assertEqual(key(((head, 1),), head, value, bound), (), (value, bound))
        self.assertEqual(key(((head, 1),), head, sip.const(2), exact), ((head, 2),))
        self.assertEqual(key(((head, 1),), latch, exact, exact), ((head, 1),))
        self.assertEqual(key(((head, 1),), latch + 2, exact, exact), ())

    def test_two_back_edges_to_one_head(self):
        def code(second):
            return owner(movs(2, 0), label('head'), *STORE, addi(2, 1), cmpi(4, 0), b('eq', 'other'),
                         cmpi(2, 7), b('ls', 'head'), b('al', 'out'), label('other'), second, b('ls', 'head'),
                         label('out'), *read(7))
        self.assertAdmitted(code(cmpi(2, 7)), (2, 8))
        self.assertRefused(code(cmpi(3, 7)), 'no counted loop to partition')


def through_r6(first, *later, access=ldrb(5, 6), before=()):
    """r6 = <first>; for (i = 0; i < 4; i++) { <access through r6>; a[i] = 0; r6 = <later> }, a = sp.  r4 = u8[r0]."""
    return owner(ldrb(4, 4), movs(3, 0), *before, *first, *loop(access, mov_sp(1), add3(0, 1, 2), strb(3, 0), *later,
                                                                last=3), movs(0, 0), movs(6, 0))


SP4, NEXT, ANY = (add_sp(6, 1),), (add3(6, 1, 2),), (add3(6, 1, 4),)     # r6 = sp + 4; &a[i]; &a[r4]


class MixedSiteTests(Case):
    """One access site, at a fixed frame address on pass 0 and indexed on the later ones (or the reverse)."""

    def test_a_fixed_pass_is_checked_like_the_others(self):
        # a[4] is written by nothing: pass 0 reads it, passes 1-3 read a[i - 1].
        self.assertRefused(through_r6(SP4, *NEXT), 'reads uninitialised local bytes')
        # Written first, it is read and lies in the reported range.
        found, _ = self.assertAdmitted(through_r6(SP4, *NEXT, before=(str_sp(3, 1),)), (2, 4))
        self.assertIn(('load', 1, -TOP - 8, -TOP - 4, 0), accesses(found))
        self.assertIn(('store', 1, -TOP - 8, -TOP - 4, 0), accesses(self.assertAdmitted(
            owner(movs(3, 0), *SP4, *loop(strb(3, 6), mov_sp(1), add3(6, 1, 2), last=3), *read(1), movs(6, 0)),
            (2, 4))[0]))

    def alone(self, code, kind):
        """The partitioned analysis of ``code`` alone, without the core walk before it."""
        found = analysis(code, kind)
        found.partition = passes.Partition(found)
        found.run()
        return found

    def test_a_fixed_pass_must_be_aligned(self):
        # ldrh through r6 = sp + 5 on pass 0, through &a[2 * j] later: every byte is written, the first load is odd.
        def code(offset):
            return owner(*ZERO, mov_sp(6), addi(6, offset), *loop(0x8835, movs(5, 2), ands(5, 4), mov_sp(1),
                                                                  add3(6, 1, 5), last=3), movs(6, 0))
        for kind in (sip.Analysis, frame_words.FrameWordsAnalysis):
            with self.subTest(kind=kind):
                with self.assertRaisesRegex(sip.Refusal, 'not 2-byte aligned on every pass'):
                    self.alone(code(5), kind)
                record, = self.alone(code(4), kind).records.values()
                self.assertEqual(record, ['load', 2, -TOP - 8, -TOP - 4, 1])

    def test_frame_words_check_a_fixed_pass(self):
        code = through_r6(SP4, *NEXT)
        with self.assertRaisesRegex(sip.Refusal, 'reads uninitialised local bytes'):
            self.alone(code, frame_words.FrameWordsAnalysis)
        written = self.alone(through_r6(SP4, *NEXT, before=(str_sp(3, 1),)), frame_words.FrameWordsAnalysis)
        self.assertIn(['load', 1, -TOP - 8, -TOP - 4, 0], list(written.records.values()))

    def test_a_fixed_pass_states_no_row(self):
        # Every byte is written.  Passes 1-3 ask for u8[entry_R0] < 8, pass 0 reads a[4] whatever that byte is.
        self.assertRefused(through_r6(SP4, *ANY, before=(str_sp(3, 0), str_sp(3, 1))), 'do not all state one premise row')

    def test_a_pass_that_leaves_the_frame_refuses(self):
        # Pass 0 reads the caller's memory through r6 = r0, the later ones a[i - 1].
        self.assertRefused(through_r6((copy(6, 0),), *NEXT))
        for kind in (sip.Analysis, frame_words.FrameWordsAnalysis):
            with self.subTest(kind=kind), self.assertRaisesRegex(sip.Refusal, 'is not to the frame on every pass'):
                self.alone(through_r6((copy(6, 0),), *NEXT), kind)

    def test_a_sum_is_recorded_over_every_pass(self):
        # r6 = r5 + r2 with r5 = sp on every pass is a fixed address on none; with r2 = 0 added first it is on all.
        def sums(*first):
            code = owner(*ZERO, *first, *loop(add3(6, 5, 2), ldrb(3, 6), mov_sp(5), last=3), movs(6, 0), movs(5, 0))
            data = copy_tests.assemble(OWNER, code)
            found = sip.Analysis(data, OWNER, frozenset(), frozenset(), {}, signed_shift_congruence=True)
            found.partition = passes.Partition(found)
            found.run()
            return found
        found = sums(mov_sp(5))
        self.assertEqual((found.derived, found.records), ({}, {}))         # exact everywhere: the core's business
        ranged = passes.Partition(found)
        ranged.seen, ranged.sums, ranged.derived, ranged.fixed_sums = {4: {0}}, {8: 2}, {8: [[-24, -20, 0]]}, {8: [[-17, -17, 32]]}
        ranged.loops = {4: (frozenset(), 2, None, 6)}
        ranged.finish(found)
        self.assertEqual(found.derived, {8: [-24, -17, 0]})
        ranged.sums, ranged.derived = {8: 3}, {8: [[-24, -20, 0]]}
        with self.assertRaisesRegex(sip.Refusal, 'is not a frame address on every pass'):
            ranged.finish(found)


class PremiseTests(Case):
    def test_a_row_every_pass_states_is_admitted_once_reviewed(self):
        # buf at sp+0 zeroed, read at [entry_R0 & 15] on every pass; the plain analysis refuses the filled array.
        code = owner(*ZERO, *loop(movs(3, 15), ands(3, 4), mov_sp(1), add3(0, 1, 3), ldrb(0, 0), last=3), *FILLED,
                     frame=16)
        self.plain(code)
        rows = self.assertRows(code, ('(u32)(15 & entry_R0)', 8))
        found, _ = walk(code, default_tests.entry(rows))
        self.assertEqual([(row['bound'], row['premise_proved']) for row in found['preconditions']], [(8, False)])
        self.assertEqual(found['pass_partitions']['loops'][0][3], 4)
        self.assertRegex(str(self.refusal(code)), 'none found')

    def test_a_row_only_some_passes_need_refuses(self):
        def code(last):
            return owner(*ZERO, *loop(movs(3, 3), ands(3, 4), add3(3, 2, 3), mov_sp(1), add3(0, 1, 3), ldrb(0, 0),
                                      last=last), movs(0, 0))
        with without_named_values():
            self.assertRefused(code(5), 'do not all state one premise row')
        self.assertUnchanged(code(4))

    def test_rows_that_differ_by_pass_refuse(self):
        code = owner(*ZERO, *loop(movs(3, 15), ands(3, 4), add3(3, 2, 3), mov_sp(1), add3(0, 1, 3), ldrb(0, 0),
                                  last=2), movs(0, 0))
        with without_named_values():
            self.assertRefused(code, 'do not all state one premise row')

    def test_a_constant_index_is_no_premise(self):
        # Pass 7 alone reads buf[i + 1], the saved r4 word: "7 < 7" must not be offered for review.
        code = counted(*STORE, cmpi(2, 7), b('ne', 'skip'), *ADDRESS, ldrb(3, 0, 1), label('skip'))
        self.assertRefused(code, 'index is the constant 7')
        inside = counted(*STORE, cmpi(2, 7), b('ne', 'skip'), *ADDRESS, ldrb(3, 0), label('skip'))
        self.assertAdmitted(inside, (2, 8))

    def test_a_store_row_after_the_retry_keeps_the_plain_refusal(self):
        code = owner(*FILLED, movs(2, 31), ands(2, 4), *STORE, movs(0, 0), frame=16)
        self.assertRefused(code)
        self.assertNotIn('admit loads only', str(self.refusal(code)))
        self.assertAdmitted(owner(*FILLED, movs(2, 7), ands(2, 4), *STORE, movs(0, 0), frame=16), (2, 4))

    def test_an_unneeded_entry_after_the_retry_keeps_the_plain_refusal(self):
        unneeded = default_tests.entry([{'site': f'0x{OWNER:08X}', 'expression': 'x', 'bound': 1}])
        with self.assertRaises(ValueError) as caught:
            walk(FILL, unneeded)
        self.assertEqual(str(caught.exception), self.plain(FILL))

    def test_a_malformed_premise_file_is_reported_as_one(self):
        for code in (FILL, owner(*ZERO, *STORE_AT_MASK7, *read(7))):       # after the retry, and without it
            with self.subTest(code=code), self.assertRaisesRegex(ValueError, 'must be an object keyed by function'):
                walk(code, b'[]')

    def test_a_premise_refusal_is_not_retried(self):
        code = owner(*ZERO, *loop(movs(3, 0), last=3), *read(15))
        with patch.object(passes, 'Partition', side_effect=AssertionError('partitioned')):
            self.assertRows(code, ('(u32)(15 & entry_R0)', 8))
            with self.assertRaisesRegex(AssertionError, 'partitioned'):
                walk(FILL)

    def test_a_walk_the_plain_analysis_admits_is_unchanged(self):
        self.assertUnchanged(owner(*ZERO, *loop(*STORE), *read(7)))


class NameTests(Case):
    """A name of a load, a call result or an identity denotes the latest value its instruction defined."""

    def test_a_fact_of_an_earlier_pass_initialises_nothing(self):
        self.assertRefused(identity(False), 'uninitialised')
        self.assertUnchanged(identity(True))

    def stale(self, make, expression, *options):
        self.assertRefused(make(True, *options))
        code = make(False, *options)
        self.plain(code)
        rows = self.assertRows(code, (expression, 8))
        found, _ = walk(code, default_tests.entry(rows))
        self.assertEqual([row['expression'] for row in found['preconditions']], [expression])

    def test_a_load_of_an_earlier_pass_is_not_named(self):
        site = OWNER + 2 * loaded_index(True).index(ldrb(3, 4))
        self.stale(loaded_index, f'(u32)(15 & u8[entry_R0]@0x{site:08X})')

    def test_a_call_result_of_an_earlier_pass_is_not_named(self):
        site = OWNER + 2 * returned_index(True).index(GET)
        self.stale(returned_index, f'(u32)(15 & ret(0x{site:08X}))')

    def test_an_owned_address_of_an_earlier_pass_names_nothing(self):
        for word in (False, True):
            with self.subTest(word=word):
                site = OWNER + 2 * owned_index(True, word).index(ldrb(3, 4))
                self.stale(owned_index, f'(u32)(15 & u8[entry_R0]@0x{site:08X})', word)

    def test_no_step_sees_a_name_of_its_own_instruction(self):
        """In the fixpoint and in the check pass alike."""
        seen = set()

        def wrapped(kind):
            step = kind.step

            def checked(found, state, site):
                if found.partition is not None:
                    seen.add(found.check)
                    self.assertFalse(passes.state_names(state, site), hex(site))
                return step(found, state, site)
            return patch.object(kind, 'step', checked)
        with wrapped(frame_words.FrameWordsAnalysis), wrapped(sip.Analysis):
            for code in (identity(False), loaded_index(True), returned_index(True), owned_index(True, True)):
                with contextlib.suppress(ValueError):
                    walk(code)
        self.assertEqual(seen, {False, True})

    def test_without_passes_nothing_is_retired(self):
        retired, stepped = [], []

        def retire(state, site):
            stepped.append(site)
            if passes.state_names(state, site):
                retired.append(site)
            return state
        codes = [FILL, identity(False), identity(True), CALL_MASKS, *(
            make(stale) for make in (loaded_index, returned_index, lambda stale: owned_index(stale, True))
            for stale in (False, True))]
        with patch.object(passes, 'retire', retire), disabled():
            for code in codes:
                with contextlib.suppress(ValueError):
                    walk(code)
        self.assertGreater(len(stepped), 20 * len(codes))
        self.assertEqual(retired, [])
        # The same count sees the names the partitioned passes must drop.
        with patch.object(passes, 'retire', retire), contextlib.suppress(ValueError):
            walk(loaded_index(True))
        self.assertNotEqual(retired, [])


class RetireTests(unittest.TestCase):
    """``retire`` over every slot of the state types, found from the types and never listed."""
    X, Y = 0x08010010, 0x08010020

    @staticmethod
    def forms(site):
        load, result, ident = ('ld', 1, False, ('entry', 0), site), ('ret', site), ('id', site)
        expression = ('bin', 'and', ('bin', 'add', load, result), ('c', 15))
        value = sip.norm('A', -20, -13, 0, True, -20, expression)
        return dict(load=load, result=result, ident=ident, expression=expression, value=value,
                    word=(-12, value, ident), fact=(ident, 0, 1))

    def state(self, *sites):
        """A frame-words state that names each of ``sites`` in the forms the analyses use."""
        regs, exprs, ids, words, facts = [sip.TOP] * 16, [None] * 16, [None] * 16, [], set()
        for number, form in enumerate(map(self.forms, sites)):
            regs[1 + number] = form['value']
            exprs[4 + number], exprs[8 + number] = form['expression'], form['result']
            ids[1 + number] = form['ident']
            words.append((-12 + 4 * number, form['value'], form['ident']))
            facts.add(form['fact'])
        return frame_words.WordState(('S', 'L', 'L', 'L', 'L'), 3, tuple(regs), tuple(exprs), None,
                                     tuple(words), ((5, -4),), tuple(ids), frozenset(facts))

    def test_the_forms_the_analyses_use(self):
        after = passes.retire(self.state(self.X, self.Y), self.X)
        self.assertFalse(passes.state_names(after, self.X))
        kept = self.forms(self.Y)
        self.assertEqual(after.regs[1], (*self.forms(self.X)['value'][:6], None))
        self.assertEqual((after.regs[2], after.exprs[5], after.exprs[9], after.ids[2]),
                         (kept['value'], kept['expression'], kept['result'], kept['ident']))
        self.assertEqual((after.exprs[4], after.exprs[8], after.ids[1]), (None, None, None))
        self.assertEqual(after.words, ((-12, after.regs[1], None), (-8, kept['value'], kept['ident'])))
        self.assertEqual(after.facts, {kept['fact']})

    def test_a_state_without_the_name_is_returned_itself(self):
        state = self.state(self.Y)
        self.assertIs(passes.retire(state, self.X), state)

    def test_every_slot_and_every_container(self):
        def nested(site):
            form = self.forms(site)
            return (*form.values(), [form['value'], form['ident']], (form['word'],), ('S', 0, 3, 0),
                    frozenset({form['fact'], (form['ident'], 4, 2)}))
        slots = passes.slots(self.state())
        self.assertLessEqual(set(sip.State.__slots__) | set(frame_words.WordState.__slots__), set(slots))
        lost = []
        for slot in slots:
            planted = self.state().copy()
            setattr(planted, slot, nested(self.X) + nested(self.Y))
            planted.freeze()
            after = passes.retire(planted, self.X)
            with self.subTest(slot=slot):
                self.assertTrue(passes.state_names(planted, self.X))
                self.assertFalse(passes.state_names(after, self.X))
                if passes.names(getattr(planted.copy(), slot), self.Y):
                    self.assertEqual(getattr(passes.retire(planted, self.X), slot)[-len(nested(self.Y)):],
                                     nested(self.Y))
                else:
                    lost.append(slot)               # not carried by the type's own copy()
        self.assertEqual(lost, ['same'])            # frame words track no copy classes

    def test_an_unknown_component_type_is_an_error(self):
        state = self.state(self.X).copy()
        state.released = object()
        with self.assertRaisesRegex(TypeError, 'unknown type object'):
            passes.state_names(state, self.Y)
        with self.assertRaisesRegex(TypeError, 'unknown type object'):
            passes.state_cells(state)


# &buf[i] left in r0 on pass 3 and in r1 on pass 4 at one call; NOP reads neither
def call_masks(*before, callee=NOP):
    return owner(*before, *loop(
        *ADDRESS5, movs(3, 0), strb(3, 0), cmpi(5, 3), b('eq', 'keep'), movs(0, 0), label('keep'),
        cmpi(5, 4), b('ne', 'other'), mov_sp(1), add3(1, 1, 5), b('al', 'call'), label('other'), movs(1, 0),
        label('call'), callee, counter=5), *read(7))


ADDRESS5 = (mov_sp(1), add3(0, 1, 5))
CALL_MASKS = call_masks()


class CallTests(Case):
    def test_an_escape_on_one_pass_refuses(self):
        def code(*argument, callee=READ):
            return owner(*loop(*ADDRESS5, movs(3, 0), strb(3, 0), cmpi(5, 3), b('ne', 'skip'), *argument, callee,
                               label('skip'), counter=5), *read(7))
        self.assertRefused(code(*ADDRESS5), 'escapes through a call argument register')
        # Every pass makes the call, and pass 3, not the last, hands over the address.
        self.assertRefused(call_masks(callee=READ), 'escapes through a call argument register')
        self.assertAdmitted(code(movs(0, 0)), (5, 8))
        found, _ = self.assertAdmitted(code(*ADDRESS5, callee=NOP), (5, 8))
        self.assertEqual([call[1:] for call in found['frame_words']['calls']], [[NOP, 0, [], [0]]])

    def test_dead_registers_are_the_union_over_passes(self):
        found, _ = self.assertAdmitted(CALL_MASKS, (5, 8))
        zeroed = self.assertUnchanged(call_masks(*ZERO))
        for frame in (found['frame_words'], zeroed['frame_words']):
            self.assertEqual([call[1:] for call in frame['calls']], [[NOP, 0, [], [0, 1]]])

    def test_passes_that_disagree_on_a_callee_refuse(self):
        self.assertEqual(passes.Partition.call(4, (NOP, 0, [], [1]), (NOP, 0, [], [0])), (NOP, 0, [], [0, 1]))
        for other in ((READ, 0, [], [1]), (NOP, 4, [], [1]), (NOP, 0, [0], [1])):
            with self.subTest(other=other), self.assertRaisesRegex(sip.Refusal, 'disagree on the callee walk'):
                passes.Partition.call(4, (NOP, 0, [], [1]), other)

    def watched(self, callee):
        """r4 = &buf[i] across a call on every pass."""
        return owner(copy(6, 0), *loop(mov_sp(3), add3(4, 3, 5), movs(3, 0), strb(3, 4), movs(0, 0), movs(1, 0),
                                       movs(2, 0), movs(3, 0), callee, counter=5), copy(4, 6), *read(7))

    def walks(self, code):
        asked, call = [], callee_saved_watch.Checker.call

        def counting(checker, target, registers, **options):
            asked.append((options['site'], target, registers))
            return call(checker, target, registers, **options)
        with patch.object(callee_saved_watch.Checker, 'call', counting):
            with contextlib.suppress(ValueError):
                walk(code)
        return asked

    def test_the_callee_watch_is_asked_once_per_question(self):
        for callee in (NOP, LOADS_R4):
            with self.subTest(callee=callee):
                code = self.watched(callee)
                with disabled():
                    before = self.walks(code)
                self.assertLessEqual(len(self.walks(code)), len(before) + 2)       # one more plain and frame walk
        self.assertRefused(self.watched(LOADS_R4), 'callee-saved register at a call')
        self.assertAdmitted(self.watched(NOP), (5, 8))

    def test_the_watch_question_is_the_whole_question(self):
        partition, asked = passes.Partition(analysis(FILL)), []

        class Asked:
            @staticmethod
            def watch_problem(*question):
                asked.append(question)
                return f'refused {question}' if len(asked) % 2 else None
        questions = [(site, target, frozenset(registers)) for site in (4, 8) for target in (NOP, READ)
                     for registers in ((4,), (4, 6))]
        first = [partition.watch(Asked, *question) for question in questions]
        self.assertEqual(asked, questions)
        self.assertEqual([partition.watch(Asked, *question) for question in questions], first)
        self.assertEqual(asked, questions)
        self.assertEqual({answer is None for answer in first}, {False, True})


class FrameWordTests(Case):
    def test_an_identity_load_counts_only_when_every_pass_used_the_identity(self):
        # The store before the load is skipped on the last pass, whose byte the zeroed array already holds.
        def code(skip):
            guard = (cmpi(2, 7), b('eq', 'load')) if skip else ()
            return owner(*ZERO, *loop(*ADDRESS, *guard, movs(3, 0), strb(3, 0), label('load'), ldrb(3, 0)),
                         str_sp(4, 2), mov_sp(5), str_sp(5, 3), *FILLED_HIGH, frame=24)
        every, _ = self.assertAdmitted(code(False), (2, 8), (2, 4))
        some, _ = self.assertAdmitted(code(True), (2, 8), (2, 4))
        loads = [record[0] for record in every['accesses'] if record[1] == 'load']
        self.assertEqual(every['frame_words']['identity_loads'][:1], [OWNER + loads[0]])
        self.assertNotIn(OWNER + [record[0] for record in some['accesses'] if record[1] == 'load'][0],
                         some['frame_words']['identity_loads'])

    def test_a_load_at_a_fixed_offset_on_one_pass_is_no_identity_load(self):
        # buf[0] is read through r6 = sp on pass 0, buf[i - 1] through the address stored to on pass i - 1 later.
        def loads(first):
            code = owner(*ZERO, *first, *loop(ldrb(3, 6), mov_sp(1), add3(6, 1, 2), strb(3, 6), last=3), movs(6, 0))
            found = analysis(code, frame_words.FrameWordsAnalysis)
            found.partition = passes.Partition(found)
            found.run()
            return found.frame_words_evidence()['identity_loads']
        self.assertEqual(loads((mov_sp(6),)), [])
        self.assertEqual(len(loads((movs(2, 0), mov_sp(1), add3(6, 1, 2), movs(3, 0), strb(3, 6)))), 1)

    def test_a_deferred_spill_must_hold_an_address_on_every_pass(self):
        # str r5, [sp, #12]: r5 = sp on every pass, or a scalar on the last one.
        def code(scalar):
            change = (cmpi(2, 3), b('ne', 'spill'), movs(5, 0)) if scalar else ()
            return owner(*loop(mov_sp(5), *change, label('spill'), str_sp(5, 3), movs(3, 0), last=3), *FILLED_HIGH,
                         frame=24)
        self.assertRefused(code(True), 'is not a tracked local word on every pass')
        found, _ = self.assertAdmitted(code(False), (2, 4), (2, 4))
        self.assertEqual(found['frame_words']['pointer_words'], [-TOP - 24 + 12])


# FILLED at sp+16
FILLED_HIGH = tuple(addi(1, 16) if item == addi(1, 8) else item for item in FILLED)


class CalleeTests(callee_tests.fixtures.Fixtures):
    """The callee retry: a walked callee that fills its own table in a counted loop."""
    CALLEE = ('push {lr}\nsub sp, #8\nmov r3, sp\nmovs r2, #0\nfill: strb r2, [r3, r2]\nadds r2, r2, #1\n'
              'cmp r2, #7\nbls fill\nmovs r2, #%d\nands r2, r%d\nmov r0, sp\nldrb r0, [r0, r2]\nstrh r0, [r1]\n'
              'movs r3, #0\nadd sp, #8\npop {r1}\nbx r1')

    def row(self, register):
        callee = self.CALLEE % (15, register)
        self.build(callee_tests.owner(), callee)
        base, end = callee_tests.BASE, self.symbols['callee_end']
        site, = [callee_tests.CALLEE + offset for offset in range(0, end - callee_tests.CALLEE, 2)
                 if self.rom[callee_tests.CALLEE - base + offset:][:2] == b'\x80\x5c']        # ldrb r0, [r0, r2]
        return callee, callee_tests.entry(site, f'(u32)(15 & entry_R{register})', bound=8)

    def refusal(self, callee, **options):
        with self.assertRaises(ValueError) as caught:
            self.walk(callee_tests.owner(), callee, **options)
        return str(caught.exception)

    def test_the_callee_s_loop_is_partitioned_and_reported(self):
        callee = self.CALLEE % (7, 0)
        with disabled():
            self.assertIn('reads uninitialised local bytes', self.refusal(callee))
        proof = self.walk(callee_tests.owner(), callee)
        (key,) = proof.callee_index_retries
        self.assertEqual([row[2:] for row in json.loads(key)['evidence']['pass_partitions']['loops']], [[2, 8]])
        line, = [line for line in proof.loop_replay_lines() if ' pass partition: ' in line]
        self.assertTrue(line.startswith(f'* buffer callee stack index pass partition: 0x{callee_tests.CALLEE:08X}: '
                                        f'`{passes.NAME}` loop 0x'), line)
        self.assertIn(line.split(': ')[0], callee_index.FIELDS)
        self.assertIn(line.split(': ')[0], data_buffer.FIELDS)

    def test_a_row_on_a_caller_pointer_keeps_the_plain_refusal(self):
        # r1 carries the owner's frame address; r0 is a scalar.
        callee, premises = self.row(1)
        with disabled():
            plain = self.refusal(callee, stack_index_premises=premises)
        self.assertNotIn(callee_index.SCALAR, plain)
        self.assertEqual(self.refusal(callee, stack_index_premises=premises), plain)
        callee, premises = self.row(0)
        self.assertEqual(len(self.walk(callee_tests.owner(), callee, stack_index_premises=premises)
                             .callee_index_retries), 1)


class BudgetTests(Case):
    def test_passes_past_the_limit_share_the_unpartitioned_state(self):
        # With 6 of the 8 passes apart, passes 6 and 7 share a state and the bytes they write stay unknown.
        with patch.object(passes, 'MAX_PASSES', 6):
            self.assertRows(FILL, ('(u32)(7 & entry_R0)', 6))
        with patch.object(passes, 'MAX_PASSES', 8):
            self.assertAdmitted(FILL, (2, 8))

    def test_the_update_and_memory_budgets_are_refusals(self):
        with patch.object(passes, 'MAX_UPDATES', 40):
            self.assertRefused(FILL, 'value-range proof budget exhausted')
        with patch.object(passes, 'MAX_HELD', 10000):
            self.assertRefused(FILL, 'partitioned value-range proof memory budget exhausted')

    @staticmethod
    def filled_frame(outer):
        """for (r5 = 0..outer) for (r2 = 0..250) buf[r2] = 0, in a 500-byte frame; buf[entry_R0 & 7]"""
        return owner(*loop(*loop(*STORE, last=250, name='inner'), counter=5, last=outer), *read(7), frame=500)

    def test_a_large_frame_stops_at_the_memory_budget(self):
        self.assertAdmitted(self.filled_frame(3), (5, 4), (2, 251))
        with patch.object(passes, 'resident_kib', lambda: None):       # the count alone decides
            self.assertRefused(self.filled_frame(255), 'partitioned value-range proof memory budget exhausted')

    def test_the_count_covers_every_component(self):
        state = RetireTests().state(RetireTests.X)
        base = passes.state_cells(state)
        for slot, value in dict(kinds=state.kinds + ('L',) * 9, init=(1 << 4096) - 1, regs=state.regs + (sip.TOP,),
                                exprs=state.exprs + (('ret', 4),), words=state.words + ((-4, sip.TOP, None),),
                                mirrors=state.mirrors + ((6, -8),), ids=state.ids + (('id', 4),),
                                facts=state.facts | {(('id', 4), 0, 1)}, flags=(2, ('imm', 7))).items():
            with self.subTest(slot=slot):
                grown = state.copy().freeze()
                setattr(grown, slot, value)
                self.assertGreater(passes.state_cells(grown), base)

    def test_the_init_mask(self):
        self.assertEqual(sip.byte_mask(-4, -2), 0b1100)
        self.assertEqual(sip.byte_mask(-4, 0), 0b1111)
        self.assertEqual(sip.byte_mask(-4, -4), 0)
        self.assertEqual(sip.trim_init(0b110110, 1), 0b0110)


ABORT = """import runpy, sys
sys.path.insert(0, sys.argv[1])
import stack_index_pass_partition_profile as passes
passes.GUARD_EVERY, passes.RSS_GUARD_KIB = 1, -1
sys.argv = sys.argv[2:]
runpy.run_path(sys.argv[0], run_name='__main__')
"""
FILL_SOURCE = """typedef unsigned char u8;
typedef unsigned int u32;
extern void func_08000400(u32 value);
u32 func_08000200(u8 *values, u32 value)
{
    u8 table[8];
    int i;

    func_08000400(value);
    for (i = 0; i < 8; i++)
        table[i] = values[i * 3] + i;
    return table[value & 7];
}
"""


class AbortTests(Case):
    def test_growth_past_the_guard_is_no_refusal(self):
        self.assertFalse(issubclass(resource_abort.ResourceAbort, Exception))
        sizes = iter((1000, 1000 + passes.RSS_GUARD_KIB, 1001 + passes.RSS_GUARD_KIB))
        looks = []

        def resident():
            looks.append(next(sizes))
            return looks[-1]
        with patch.object(passes, 'GUARD_EVERY', 1), patch.object(passes, 'resident_kib', resident):
            with self.assertRaisesRegex(resource_abort.ResourceAbort, 'grew the resident set by more than 512 MiB'):
                walk(FILL)
        self.assertEqual(len(looks), 3)

    def test_the_resident_set_is_read_from_proc(self):
        if os.path.exists('/proc/self/statm'):
            self.assertGreater(passes.resident_kib(), 1024)
        with patch('builtins.open', side_effect=FileNotFoundError):
            self.assertIsNone(passes.resident_kib())

    def test_status_reruns_a_stopped_match_once_and_never_judges_it(self):
        stopped = subprocess.CompletedProcess([], resource_abort.EXIT, '', 'error (ResourceAbort): grew\n')
        done = subprocess.CompletedProcess([], 0, 'verdict MATCH - byte identical\n', '')
        with patch.object(status.subprocess, 'run', side_effect=[stopped, done]) as run:
            self.assertIs(resource_abort.run(['python', 'match.py', '0x08000200']), done)
        self.assertEqual(run.call_count, 2)
        with patch.object(status.subprocess, 'run', return_value=stopped) as run, \
                self.assertRaisesRegex(resource_abort.ResourceAbort, r'match.py 0x08000200 was stopped twice: '
                                                                     r'error \(ResourceAbort\): grew$'):
            resource_abort.run(['python', 'match.py', '0x08000200'])
        self.assertEqual(run.call_count, 2)


    def test_push_says_a_stopped_verification_gave_no_verdict(self):
        for code, word in ((resource_abort.EXIT, 'STOPPED'), (1, 'FAIL')):
            said = []
            with patch.object(push, 'run', return_value=(code, 'last line')), \
                    patch.object(push, 'log', lambda *text: said.append(' '.join(map(str, text)))):
                self.assertFalse(push.check_matches('root'))
            with self.subTest(code=code):
                self.assertTrue(said[1].strip().startswith(word), said)


@unittest.skipUnless(data_calls.tools_present(), 'fixed compiler and ARM tools required')
class NativeTests(unittest.TestCase):
    """match.py end to end on a compiled owner that fills a table in a counted loop."""

    def setUp(self):
        scratch = Path(os.environ.get('FFTA_TEST_SCRATCH', ROOT / 'build'))
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix='pass_partition_native_', dir=scratch)
        self.addCleanup(directory.cleanup)
        self.root = data_calls.build(Path(directory.name) / 'fill', FILL_SOURCE, [('func_08000400', 'bx lr')])

    def run_tool(self, code, *command):
        return subprocess.run([sys.executable, '-c', code, str(ROOT / 'tools'), str(ROOT / 'tools' / command[0]),
                               *command[1:]], capture_output=True, text=True, timeout=600,
                              env=dict(os.environ, FFTA_ROM=str(self.root / 'baserom.bin')))

    def test_the_filled_table_matches_and_replays(self):
        code, output, report = data_calls.run(self.root)
        self.assertEqual(code, 0, output)
        self.assertIn('verdict MATCH - byte identical', output)
        line, = [line for line in report.splitlines() if line.startswith('* buffer stack index pass partition: ')]
        self.assertIn(': 8 passes,', line)
        with patch.dict(os.environ, FFTA_ROM=str(self.root / 'baserom.bin')):
            self.assertTrue(evidence.report_matches(report, self.root, data_calls.A))
            for changed in (report.replace(line + '\n', ''), report.replace(': 8 passes,', ': 7 passes,')):
                self.assertFalse(evidence.report_matches(changed, self.root, data_calls.A))
            with disabled():
                self.assertFalse(evidence.report_matches(report, self.root, data_calls.A))

    def test_a_replay_that_stops_is_no_refusal(self):
        """The replays catch what refuses a report and keep the reason (match_evidence.REPORT_REFUSAL): not this."""
        code, output, report = data_calls.run(self.root)
        self.assertEqual(code, 0, output)
        with patch.dict(os.environ, FFTA_ROM=str(self.root / 'baserom.bin')):
            evidence.REPORT_REFUSAL.set(None)
            with patch.object(passes, 'GUARD_EVERY', 1), patch.object(passes, 'RSS_GUARD_KIB', -1), \
                    self.assertRaises(resource_abort.ResourceAbort):
                evidence.report_matches(report, self.root, data_calls.A)
            self.assertIsNone(evidence.REPORT_REFUSAL.get())
            # The same replay with a budget exceeded instead does refuse, and says why.
            with patch.object(passes, 'MAX_HELD', 10):
                self.assertFalse(evidence.report_matches(report, self.root, data_calls.A))
            self.assertIn('reads uninitialised local bytes', evidence.REPORT_REFUSAL.get())
        # status.py without --verify only replays: it stops too, and calls no report stale.
        stopped = self.run_tool(ABORT, 'status.py', '--root', str(self.root))
        self.assertEqual(stopped.returncode, resource_abort.EXIT, stopped.stdout + stopped.stderr)
        self.assertRegex(stopped.stderr, r'(?m)^error \(ResourceAbort\): .* \(not a verdict; rerun\)$')
        for word in ('no current, source-bound MATCH report', 'need attention'):
            self.assertNotIn(word, stopped.stdout + stopped.stderr)

    def test_a_stopped_run_leaves_status_and_rebuild_without_a_verdict(self):
        code, output, _ = data_calls.run(self.root)
        self.assertEqual(code, 0, output)
        stopped = ABORT.replace('import runpy, sys\n', 'import runpy, sys, subprocess\n').replace(
            'passes.GUARD_EVERY, passes.RSS_GUARD_KIB = 1, -1\n', """import resource_abort
real = subprocess.run
def run(command, *a, **k):
    if str(command[1]).endswith('match.py'):
        return subprocess.CompletedProcess(command, resource_abort.EXIT, '', 'error (ResourceAbort): forced\\n')
    return real(command, *a, **k)
subprocess.run = run
""")
        for tool, *options in (('status.py', '--root', str(self.root), '--verify'),
                               ('rebuild.py', '--compiled', str(self.root))):
            result = self.run_tool(stopped, tool, *options)
            with self.subTest(tool=tool):
                self.assertEqual(result.returncode, resource_abort.EXIT, result.stdout + result.stderr)
                self.assertRegex(result.stderr, r'error \(ResourceAbort\): .*match\.py .* was stopped twice: ')
                self.assertNotIn('matching failed', result.stdout + result.stderr)
                self.assertNotIn('DOES NOT MATCH', result.stdout + result.stderr)

    def test_a_stopped_run_is_no_verdict(self):
        report = self.root / 'docs' / 'match' / f'{data_calls.A:08X}.md'
        stopped = self.run_tool(ABORT, 'match.py', '--root', str(self.root), f'0x{data_calls.A:08X}')
        self.assertEqual(stopped.returncode, resource_abort.EXIT, stopped.stdout + stopped.stderr)
        self.assertRegex(stopped.stderr, r'^error \(ResourceAbort\): the partitioned stack-index analysis of '
                                         r'0x08000200 grew the resident set by more than -1 MiB '
                                         r'\(not a verdict; rerun\)\n$')
        for word in ('verdict', 'compile failed', 'refused'):
            self.assertNotIn(word, stopped.stdout + stopped.stderr.replace('not a verdict', ''))
        self.assertFalse(report.exists())


if __name__ == '__main__':
    unittest.main()
