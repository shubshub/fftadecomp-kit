"""Real copied-image call preservation and lexical scalar-transfer scope.

Native tests use assembled boot/image bytes and the actual buffer, register and
index proofs. TransferScopeTests use small stubs only to test dispatch/cleanup;
they establish no native admission. No game ROM or premise rows are required.
"""
from pathlib import Path
import json
import sys
import types
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "tests")]
import match
import default_stack_index_profile as index
import route_levels
import stack_index_precondition_profile as sip
import stack_index_frame_words_profile as words
import stored_address_profile as stored
import iwram_image_profile as iwram
import callee_saved_watch as watch
import test_iwram_image as boot

BASE = match.ROM_BASE
CHILD, HELPER, RELAY, HISTORY, OTHER = (boot.OWNER + n for n in (0x100, 0x200, 0x300, 0x400, 0x500))
CALLER = 'push {lr}\nsub sp, #8\nadd r1, sp, #4\nbl pair_relay\nmovs r1, #0\nadd sp, #8\npop {r0}\nbx r0'
CHILD_BODY = 'push {r4,r5,r6,lr}\nsub sp, #16\nadds r6, r1, #0\nmovs r2, #0\nstr r2, [sp,#8]\nstr r2, [sp,#12]\nmovs r4, #3\nands r4, r0\nadd r2, sp, #8\nstr r2, [sp]\nadd r2, sp, #12\nmov r3, sp\nstr r2, [r3,#4]\n@PARTIAL@\nmovs r5, #0\n1: lsls r2, r5, #2\nadd r2, sp\nldr r2, [r2]\nadds r2, r2, r4\nldrb r2, [r2]\nstrb r2, [r6]\n@CALL@\nadds r5, #1\ncmp r5, #1\nbls 1b\nmovs r0, #0\nmovs r1, #0\nmovs r2, #0\nmovs r3, #0\nadd sp, #16\npop {r4,r5,r6}\npop {r1}\nbx r1'
HISTORY_BODY = 'push {r4,lr}\nsub sp,#8\nadds r4,r0,#0\nmovs r0,#0\nstr r0,[sp,#4]\nadd r0,sp,#4\nbl pair_helper\nmovs r1,#0\nadds r0,r4,#0\nadd r1,sp,#4\nbl pair_relay\nmovs r1,#0\nadd sp,#8\npop {r4}\npop {r0}\nbx r0'
RELAY_BODY = "push {lr}\nsub sp,#8\nstr r1,[sp,#4]\nbl pair_child\nadd sp,#8\npop {r2}\nbx r2"


class NativeImageTests(unittest.TestCase):
    def setUp(self):
        self.fixture = boot.IwramImageTests()
        self.fixture.setUp()
        self.addCleanup(self.fixture.doCleanups)

    def build(self, *, save=True, entry=3, attack=None):
        child = CHILD_BODY.replace('@PARTIAL@', '').replace(
            '@CALL@', 'ldr r0,=0x02000000\nmovs r3,#0\npair_call:\nbl pair_helper')
        if attack == 'partial':
            child = child.replace('movs r5, #0', 'strb r2,[r3]\nmovs r5,#0')
        elif attack == 'maybe':
            child = child.replace('movs r5, #0', 'cmp r0,#0\nbeq 2f\nmovs r2,#0\nstr r2,[sp,#4]\n2: movs r5,#0')
        elif attack == 'undefined':
            child = child.replace('movs r4, #3\nands r4, r0', 'ldr r4,[sp,#32]')
        elif attack == 'released':
            child = child.replace('pair_call:\nbl pair_helper', 'add sp,#16\npair_call:\nbl pair_helper\nsub sp,#16')
        elif attack == 'next-call':
            child = child.replace('bl pair_helper', 'bl pair_helper\nbl pair_other')
        helper = ('push {r4,lr}\nmovs r4,#9\n' if save else 'push {lr}\n')
        helper += (f'ldrb r1,[r0]\nmovs r0,#0\nldr r2,=0x{boot.TABLE + entry * 4:08X}\n'
                   f'ldr r2,[r2]\nbl 0x{boot.R2:08X}\n')
        helper += ('pop {r4}\n' if save else '') + 'pop {r0}\nbx r0\n.ltorg'
        child += '\n.ltorg'
        parts = [('pair_child', CHILD, child), ('pair_helper', HELPER, helper),
                 ('pair_relay', RELAY, RELAY_BODY), ('pair_history', HISTORY, HISTORY_BODY),
                 ('pair_other', OTHER, 'movs r4,#7\nbx lr')]
        extra = '.global pair_call,' + ','.join(n + ',' + n + '_end' for n, _, _ in parts) + '\n'
        extra += ''.join(f'.org 0x{address - BASE:x}\n{name}:\n{text}\n{name}_end:\n'
                         for name, address, text in parts)
        assembly = boot.assembly(CALLER)
        marker = f'owner_end:\n.org 0x{boot.TABLE - BASE:x}'
        self.assertIn(marker, assembly)
        assembly = assembly.replace(marker, 'owner_end:\n' + extra + f'.org 0x{boot.TABLE - BASE:x}')
        (self.fixture.root / 'f.s').write_text(assembly)
        self.fixture.build_text()
        for name, address, _ in parts:
            self.fixture.entries.append(dict(rom=f'0x{address:08X}',
                end=f'0x{self.fixture.symbols[name + "_end"]:08X}', mode='thumb'))

    def make(self):
        return match.BufferCallProof(bytes(self.fixture.rom), json.dumps(self.fixture.entries).encode(),
            stack_arguments=True, loop_replay=True, forward_slots=True, bios_wrappers=True,
            dead_registers=True, call_via_targets=True)

    def run_body(self, proof, address, end):
        body = bytes(self.fixture.rom[address - BASE:end - BASE])
        return match.verify_leaf_instructions(body, address, True, buffer_proof=proof,
            call_resolver=proof.target, incoming_narrow_reads=True)

    def routed(self, address, end):
        body = bytes(self.fixture.rom[address - BASE:end - BASE])
        def route():
            try:
                return index.walk(self.make, lambda proof: self.run_body(proof, address, end), body, address, None)
            except ValueError as error:
                raise SystemExit(route_levels.REFUSED + str(error)) from error
        return route_levels.run(route)[1]

    def admitted(self, address, end):
        try:
            return self.routed(address, end)
        except (ValueError, SystemExit) as error:
            self.fail(f'actual native proof refused: {error}')

    def snapshot(self, proof):
        return (proof.fingerprint(), proof.loop_replay_lines(), watch.premise_lines(proof),
                iwram.lines(proof), dict(proof.dependencies), proof._snapshot_ledgers())

    def child_evidence(self, proof, owner):
        if owner:
            return proof.stack_index_retry['evidence']
        records = [json.loads(key)['evidence'] for key in proof.callee_index_retries
                   if json.loads(key)['address'] == CHILD]
        self.assertEqual(len(records), 1)
        return records[0]

    def test_real_image_index_is_stable_for_owner_nested_prior_call_and_warm_proofs(self):
        for save in (False, True):
            with self.subTest(helper_saves_r4=save):
                self.build(save=save)
                expected = image_lines = None
                for name, address, end in [('owner', CHILD, self.fixture.symbols['pair_child_end']),
                        ('nested', boot.OWNER, self.fixture.symbols['owner_end']),
                        ('prior-call', HISTORY, self.fixture.symbols['pair_history_end'])]:
                    with self.subTest(placement=name):
                        proof = self.admitted(address, end)
                        evidence = self.child_evidence(proof, name == 'owner')
                        if expected is None:
                            expected, image_lines = evidence, iwram.lines(proof)
                        self.assertEqual(evidence, expected)
                        self.assertEqual(iwram.lines(proof), image_lines)
                        self.assertTrue(image_lines)
                        self.assertEqual(evidence['preconditions'], [])
                        before = self.snapshot(proof)
                        try:
                            with route_levels.switched(2):
                                self.run_body(proof, address, end)
                        except (ValueError, SystemExit) as error:
                            self.fail(f'warmed native proof refused: {error}')
                        self.assertEqual(self.snapshot(proof), before)
                        fresh = self.admitted(address, end)
                        self.assertEqual(self.snapshot(fresh), before)

    def test_real_speculative_record_fresh_record_and_rerecord_keep_image_evidence(self):
        self.build(save=True)
        proof = self.make()
        call = (self.fixture.symbols['pair_call'], HELPER, ((-32, -24), (-28, -20)), 'SSSSLLLL')
        saved = proof._snapshot_ledgers()
        with route_levels.switched(2):
            self.assertIsNone(stored.refusal(proof, call))
            self.assertEqual(proof._snapshot_ledgers(), saved)
            self.assertFalse(iwram.lines(proof))
            stored.record(proof, {call})
            before = self.snapshot(proof)
            self.assertTrue(iwram.lines(proof))
            fresh = self.make()
            stored.record(fresh, {call})
            self.assertEqual(self.snapshot(fresh), before)
            proof._restore_ledgers(saved)
            stored.record(proof, {call})
            self.assertEqual(self.snapshot(proof), before)

    def test_real_image_and_pointer_negative_controls_still_refuse(self):
        cases = [('changed-index', False, 2, None), ('partial', True, 3, 'partial'),
                 ('maybe', True, 3, 'maybe'), ('undefined', True, 3, 'undefined'),
                 ('released', True, 3, 'released'), ('next-call-clobbers-index', True, 3, 'next-call')]
        for name, save, entry, attack in cases:
            self.build(save=save, entry=entry, attack=attack)
            for place, address, end in [('owner', CHILD, self.fixture.symbols['pair_child_end']),
                    ('nested', boot.OWNER, self.fixture.symbols['owner_end']),
                    ('prior-call', HISTORY, self.fixture.symbols['pair_history_end'])]:
                with self.subTest(attack=name, placement=place):
                    with self.assertRaises((ValueError, SystemExit)) as caught:
                        self.routed(address, end)
                    if isinstance(caught.exception, SystemExit):
                        self.assertIsInstance(caught.exception.code, str)
                        self.assertTrue(caught.exception.code.startswith(route_levels.REFUSED))


class TransferScopeTests(unittest.TestCase):
    """Structural dispatch/cleanup tests with stubs; no native admission claims."""
    SITE, A, B = 0x08010000, 0x08011000, 0x08012000

    def scalar_state(self):
        return sip.State((), 0, [sip.const(7)] * 16, [('c', 7)] * 16, None, tuple(range(16)))

    def analysis(self, resolved=()):
        seen = []
        def ordinary(site, target):
            seen.append((site, target))
            return frozenset({4 if target == self.A else 5})
        proof = types.SimpleNamespace(call_via_records=set(resolved), lost_numbers=ordinary)
        analysis = object.__new__(sip.Analysis)
        analysis.callee_watch = proof
        analysis._call_preservation = (self.SITE, self.A, frozenset(range(4, 12)))
        return analysis, seen

    def test_matching_target_is_one_shot_and_other_resolved_targets_are_unioned(self):
        analysis, seen = self.analysis({(self.SITE, self.A), (self.SITE, self.B)})
        state = self.scalar_state()
        self.assertEqual(analysis.lose_numbers(state, self.SITE, self.A), [5])
        self.assertEqual(seen, [(self.SITE, self.B)])
        self.assertIsNone(analysis._call_preservation)
        self.assertEqual(analysis.lose_numbers(self.scalar_state(), self.SITE, self.A), [4, 5])

    def test_other_site_or_target_keeps_the_ordinary_loss(self):
        for site, target in ((self.SITE + 4, self.A), (self.SITE, self.B)):
            with self.subTest(site=site, target=target):
                analysis, seen = self.analysis()
                self.assertEqual(analysis.lose_numbers(self.scalar_state(), site, target), [4 if target == self.A else 5])
                self.assertEqual(seen, [(site, target)])
                self.assertIsNone(analysis._call_preservation)

    def test_an_armed_but_unproved_question_keeps_the_ordinary_loss(self):
        analysis, seen = self.analysis()
        analysis._call_preservation = (self.SITE, self.A, None)
        self.assertEqual(analysis.lose_numbers(self.scalar_state(), self.SITE, self.A), [4])
        self.assertEqual(seen, [(self.SITE, self.A)])

    def question_state(self, answer):
        analysis = object.__new__(words.FrameWordsAnalysis)
        analysis.callee_watch = object()
        analysis._call_preservation = (self.SITE, self.A, None)
        analysis.check = False
        state = words.WordState(tuple('SSSSLLLL'), 0, [sip.TOP] * 16, [None] * 16, None,
            words=((-32, sip.exact_alias(-24), None), (-28, sip.exact_alias(-20), None),
                   (-16, sip.const(7), None)), mirrors=((4, -16),))
        call = (self.SITE, self.A, ((-32, -24), (-28, -20)), tuple(state.kinds))
        analysis.answers = {call: answer}
        return analysis, state

    def test_a_cached_refusal_cannot_publish_preservation(self):
        analysis, state = self.question_state('fixture refusal')
        with route_levels.switched(2):
            self.assertIn('fixture refusal', analysis.ask_proof(state, self.SITE, self.A))
        self.assertEqual(analysis._call_preservation, (self.SITE, self.A, None))

    def test_cached_success_still_forgets_scalar_memory_and_mirrors(self):
        analysis, state = self.question_state(None)
        with route_levels.switched(2):
            self.assertIsNone(analysis.ask_proof(state, self.SITE, self.A))
        self.assertEqual(analysis._call_preservation, (self.SITE, self.A, frozenset(range(4, 12))))
        self.assertEqual([word for word, _, _ in state.words], [-32, -28])
        self.assertEqual(state.mirrors, ())

    def test_a_bl_exception_restores_the_lexical_scope(self):
        class Marker(Exception):
            pass
        for previous in (None, (self.SITE - 4, self.B, None)):
            analysis = object.__new__(words.FrameWordsAnalysis)
            analysis.address, analysis.end = self.SITE, self.SITE + 4
            analysis.far_jumps = {}
            delta = self.A - self.SITE - 4
            halves = (0xF000 | ((delta >> 12) & 0x7ff), 0xF800 | ((delta >> 1) & 0x7ff))
            analysis.halfword = lambda site: halves[(site - self.SITE) // 2]
            analysis._call_preservation = previous
            def fail(state, site, target):
                self.assertEqual(analysis._call_preservation, (self.SITE, self.A, None))
                analysis._call_preservation = (self.SITE, self.A, frozenset(range(4, 12)))
                raise Marker('original transfer failure')
            analysis.callee = fail
            state = words.WordState((), 0, [sip.TOP] * 16, [None] * 16, None)
            with self.assertRaisesRegex(Marker, 'original transfer failure'):
                analysis.step(state, self.SITE)
            self.assertEqual(analysis._call_preservation, previous)


if __name__ == '__main__':
    unittest.main()
