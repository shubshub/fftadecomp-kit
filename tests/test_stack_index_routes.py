"""The default stack-index retry on two more routes: beside the owner's own jump table (owner_switch_buffer_profile)
and after a plain runtime branch's refusal (signed_remainder_leaf_profile.INDEX_WALK)."""
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'tests'))
import data_buffer_profile as data_buffer
import default_stack_index_profile as default_index
import match_evidence as evidence
import owner_switch_buffer_profile as owner_switch
import owner_switch_literal_profile as owner_literals
import signed_remainder_leaf_profile as leaf
import stack_index_precondition_profile as sip
# Modules, not their classes: importing a TestCase class would make it run here again.
import test_data_buffer_calls as data_calls
import test_owner_switch_tables as tables
import test_owner_switch_thunks as thunks
import test_signed_remainder_leaf as base

A = thunks.A
TEXT = f"(?:{'|'.join(default_index.TRIGGERS)})"
INIT = 'movs r0, #0\nstr r0, [sp]\nstr r0, [sp, #4]'         # buf[0..7] = 0
READ = 'mov r1, sp\nadds r0, r1, r2\nldrb r0, [r0]'           # r0 = buf[r2]


def caller(*, case0=INIT, case1=INIT, case2=INIT, default=INIT, index='movs r2, #7\nands r2, r4', jump='b',
           guard='bhi default'):
    """caller(phase, out): a buffer call, a three-entry guarded table, then buf[index]."""
    return ('push {r4, r5, lr}\nsub sp, #8\nadds r4, r1, #0\nadds r5, r0, #0\nmov r0, sp\nmovs r1, #0\nbl callee\n'
            f'adds r0, r5, #0\ncmp r0, #2\n{guard}\n'
            'dispatch: lsls r0, r0, #2\nldr r1, pointer\nadds r0, r0, r1\nldr r0, [r0]\nmov pc, r0\n'
            '.balign 4, 0\npointer: .word table\ntable: .word case0, case1, case2\n'
            f'case0: {case0}\n{jump} read\ncase1: {case1}\n{jump} read\ncase2: {case2}\n{jump} read\n'
            f'default: {default}\nread: {index}\n{READ}\nadd sp, #8\npop {{r4, r5}}\npop {{r1}}\nbx r1\n')


class AssembledTests(unittest.TestCase):
    """owner_switch_buffer_profile.walk under the default stack-index retry."""
    setUp = thunks.AssembledProvenanceTests.setUp
    fixture = thunks.AssembledProvenanceTests.fixture
    plain = thunks.AssembledProvenanceTests.plain
    linked = tables.AssembledTablesTests.linked

    def retried(self, body, premises=None):
        f = self.fixture(body=body)
        calls, words = self.linked(f)
        _, proof = default_index.walk(lambda: self.plain(f), lambda proof: owner_switch.walk(proof, f['data'], A, calls, words),
                                      f['data'], A, premises)
        return f, proof

    def assertRefused(self, reason, body):
        with self.assertRaisesRegex(ValueError, f'(?s)^{TEXT}; default stack-index retry: .*(?:{reason})'):
            self.retried(body)

    def test_an_index_after_the_table_is_proved_over_every_arm(self):
        f, proof = self.retried(caller())
        evidence_ = proof.stack_index_retry['evidence']
        self.assertEqual([record[1:] for record in evidence_['accesses']], [['load', 1, -20, -13, 0]])
        self.assertEqual(evidence_['preconditions'], [])
        self.assertTrue(proof.owner_switch.complete)
        self.assertEqual(proof.owner_switch.transfers(), {f['symbols']['dispatch'] + 8: tuple(sorted(
            f['symbols'][name] for name in ('case0', 'case1', 'case2')))})
        lines = proof.loop_replay_lines()
        self.assertTrue(any(line.startswith(owner_switch.LINE + ':') for line in lines))
        self.assertTrue(any(line.startswith('* buffer stack index access: ') for line in lines))

    def test_every_arm_has_to_write_what_is_read(self):
        """One arm that writes buf[0..3] only: the index would have to stay below 4, which is asked for as a row."""
        for arm in ('case0', 'case1', 'case2', 'default'):
            with self.subTest(arm):
                self.assertRefused('need a reviewed entry .*"bound": 4', caller(**{arm: 'movs r0, #0\nstr r0, [sp]'}))

    def test_every_arm_s_index_counts(self):
        same = 'movs r4, #3'
        self.retried(caller(**{arm: f'{INIT}\n{same}' for arm in ('case0', 'case1', 'case2', 'default')},
                            index='adds r2, r4, #0'))
        for arm in ('case0', 'case1', 'case2', 'default'):
            arms = {name: f'{INIT}\n' + ('movs r4, #8' if name == arm else same)
                    for name in ('case0', 'case1', 'case2', 'default')}
            with self.subTest(arm):
                self.assertRefused('leaves the allocated local frame|saved register', caller(**arms, index='adds r2, r4, #0'))

    def test_arms_that_reach_the_read_by_a_far_jump(self):
        _, proof = self.retried(caller(jump='bl'))
        self.assertEqual(len(proof.owner_switch.far_jumps), 3)
        self.assertRefused('uninitialised local bytes', caller(jump='bl', case1='movs r0, #0'))     # no row can help

    def test_a_far_default_arm(self):
        far = 'bls dispatch\nbl default'
        _, proof = self.retried(caller(guard=far))
        self.assertEqual((len(proof.owner_switch.branches), proof.owner_switch.far_jumps), (1, {}))
        self.assertRefused('uninitialised local bytes', caller(guard=far, default='movs r0, #0'))

    def test_several_tables(self):
        def body(first):
            read = 'mov r1, sp\nadds r0, r1, r4\nldrb r0, [r0]'
            return tables.caller(first=first, arm0=read, arm1=read, prologue=(
                'push {r4, r5, lr}\nsub sp, #8\nadds r5, r0, #0\nmovs r4, #1\nmovs r0, #0\nstr r0, [sp]\n'
                'str r0, [sp, #4]\nadds r0, r5, #0\n'))
        f, proof = self.retried(body('movs r4, #5'))
        self.assertEqual(sorted(proof.owner_switch.transfers()), [f['symbols'][name] + 8 for name in ('dispatch', 'dispatch2')])
        self.assertEqual([record[1:] for record in proof.stack_index_retry['evidence']['accesses']],
                         [['load', 1, -19, -15, 2]] * 2)
        self.assertRefused('leaves the allocated local frame|saved register', body('movs r4, #9'))

    def test_a_loop_beside_the_table_is_partitioned(self):
        loop = ('movs r2, #0\nhead: mov r1, sp\nadds r0, r1, r2\nmovs r3, #0\nstrb r3, [r0]\nadds r2, #1\ncmp r2, #7\nble head')
        _, proof = self.retried(caller(case1=loop))
        self.assertEqual([row[2:] for row in proof.stack_index_retry['evidence']['pass_partitions']['loops']], [[2, 8]])

    def test_a_frame_address_may_not_reach_the_dispatch(self):
        """The analysis itself refuses a table target it owns; the owner switch never authenticates one."""
        f, proof = self.retried(caller())
        analysis = sip.Analysis(f['data'], A, frozenset(), frozenset(), {})
        site, = proof.owner_switch.transfers()
        analysis.transfers, analysis.check = proof.owner_switch.transfers(), True
        ranged = sip.norm('A', -8, -4, 2, True, -8, ('c', 0))
        for value, refused in ((sip.TOP, False), (ranged, True)):
            state = sip.State(('S',) * 5, 0, (value,) + (sip.TOP,) * 15, (None,) * 16, None, tuple(range(16)))
            if refused:
                with self.assertRaisesRegex(sip.Refusal, 'reaches a switch destination'):
                    analysis.step(state, site)
            else:
                self.assertEqual([target for target, _ in analysis.step(state, site)],
                                 list(proof.owner_switch.transfers()[site]))

    def test_only_the_authenticated_owner_gives_the_analysis_a_table(self):
        f, proof = self.retried(caller())
        owner = proof.owner_switch
        prove = lambda sites, tables_, data=f['data']: sip.prove_words(
            data, A, sites, frozenset(), frozenset(), {}, selector=sip.SELECTOR_V2, tables=tables_)
        sites, text = sorted(owner.instructions), 'requires the authenticated owner and its complete graph'
        with self.assertRaises(sip.Refusal) as caught:
            prove(sites, owner)                         # past the check: the body's index addition was not deferred here
        self.assertNotRegex(str(caught.exception), text)
        for arguments in ((sites, object()), (sites[:-1], owner), (sites, owner, f['data'][:-2] + b'\0\0')):
            with self.assertRaisesRegex(sip.Refusal, text):
                prove(*arguments)

    def test_switched_off_and_untriggered_walks_keep_their_refusal(self):
        with patch.object(default_index.POLICY, 'enabled', False), self.assertRaisesRegex(ValueError, f'^{TEXT}$'):
            self.retried(caller())
        with self.assertRaises(ValueError) as caught:
            self.retried(caller(index='movs r2, #1\nstr r2, [sp, #12]'))      # a constant index, a saved register
        self.assertNotIn('default stack-index retry', str(caught.exception))


FILL = ''.join(f'    weights[{index}] = {value};\n' for index, value in enumerate((3, 1, 4, 1, 5, 9, 2, 6)))
HEADER = 'typedef unsigned char u8;\n' + base.HEADER + '''extern void func_08000400(u16 value, u16 *out);
extern void func_08000500(void (*hook)(void));
extern void func_08000600(void);
'''
CASES = '''    switch (phase) {
    case 0:
        return weights[value & 7];
    case 1:
        data_02000000[0] = 5;
        return 1;
    case 2:
        return buffer[3];
    case 3:
        return %s;
    case 4:
        data_02000000[1] = 3;
        return weights[(value >> 3) & %d];
    }
    return 0;
'''
SOURCE = HEADER + '''u32 func_08000200(u32 phase, u32 value)
{
    u8 weights[8];
    u16 buffer[4];

%s%s%s}
'''
CALL, HOOK = '    func_08000400(value, buffer);\n', '    func_08000500(func_08000600);\n'
SOURCES = {
    'table': SOURCE % (CALL, FILL, CASES % ('value + 3', 7)),
    'table and division': SOURCE % (CALL, FILL, CASES % ('value % 41', 7)),
    'table and literal': SOURCE % (CALL + HOOK, FILL, CASES % ('value + 3', 7)),
    # No local goes to a call: the runtime branch gets as far as the index (INDEX_WALK, not RUNTIME_WALK).
    'division': (SOURCE % ('    phase = (s16)value % 7;\n', FILL, '    return weights[phase & 7];\n')).replace(
        '    u16 buffer[4];\n', ''),
    # weights[8..15] in one arm; weights[7] never written; no call that gets a local.
    'outside': SOURCE % (CALL, FILL, CASES % ('value + 3', 15)),
    'unwritten': SOURCE % (CALL, FILL.replace('    weights[7] = 6;\n', ''), CASES % ('value + 3', 7)),
    'division outside': SOURCE % (CALL, FILL, '    return weights[value & 15] + (s16)value % 7;\n'),
    'no buffer call': (SOURCE % ('    func_08000600();\n', FILL, CASES % ('value + 3', 7))).replace(
        '    u16 buffer[4];\n', '').replace('buffer[3]', 'value + 9'),
}


@unittest.skipUnless(data_calls.tools_present(), 'fixed compiler and ARM tools required')
class CompiledTests(unittest.TestCase):
    """match.py on compiled owners: issuance, --check-report, the replay CI runs, forged reports, each switch."""

    @classmethod
    def setUpClass(cls):
        cls.runtime = base.approved_rom()
        if cls.runtime is None:
            raise unittest.SkipTest('FFTA_ROM must reference the approved ROM')
        scratch = Path(os.environ.get('FFTA_TEST_SCRATCH', ROOT / 'build'))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix='stack_index_routes_', dir=scratch)
        cls.roots = {name: base.build(Path(cls.temporary.name) / name.replace(' ', '_'), source,
                                      [('func_08000400', base.STORES), ('func_08000500', 'bx lr'), ('func_08000600', 'bx lr')],
                                      runtime=cls.runtime) for name, source in SOURCES.items()}

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def replays(self, root, report):
        with patch.dict(os.environ, FFTA_ROM=str(root / 'baserom.bin')):
            return evidence.report_matches(report, str(root), base.A)

    def admitted(self, name, schema):
        root = self.roots[name]
        code, output, report = base.run(root)
        self.assertEqual(code, 0, output)
        self.assertIn('verdict MATCH - byte identical', output)
        self.assertEqual(data_calls.verification(report), schema)
        lines = report.splitlines()
        index = [line for line in lines if line.startswith('* buffer stack index')]
        self.assertRegex(index[0], f'`{default_index.NAME}` after `{TEXT}`')
        code, output, _ = base.run(root, '--check-report', '--no-write')
        self.assertEqual(code, 0, output)
        self.assertTrue(self.replays(root, report))
        for line in index:
            self.assertFalse(self.replays(root, report.replace(line + '\n', '')), line)
        return root, report, lines

    def assertSwitchedOff(self, root, report, policy, text):
        with patch.object(policy, 'enabled', False):
            self.assertRegex(str(base.cli(root)[0]), text)
            self.assertFalse(self.replays(root, report))

    def test_beside_the_table_on_the_plain_proof(self):
        root, report, lines = self.admitted('table', data_buffer.SCHEMA)
        self.assertEqual(sum(line.startswith(owner_switch.LINE + ':') for line in lines), 1)
        self.assertEqual(sum(line.startswith('* buffer stack index access') for line in lines), 1)
        self.assertSwitchedOff(root, report, owner_switch.OWNER_SWITCH_INDEX, f'owner-switch data-buffer proof: {TEXT}$')

    def test_beside_the_table_and_a_division(self):
        root, report, lines = self.admitted('table and division', data_buffer.SCHEMA)
        self.assertTrue(any(line.startswith(leaf.DIVISION_LINE) or line.startswith(leaf.LINE) for line in lines))
        self.assertSwitchedOff(root, report, owner_switch.OWNER_SWITCH_INDEX, f'{TEXT}$')

    def test_beside_the_table_on_the_function_literal_proof(self):
        root, report, lines = self.admitted('table and literal', data_buffer.FUNCTION_SCHEMA)
        line, = [line for line in lines if line.startswith(owner_switch.LINE + ':')]
        self.assertTrue(line.endswith('; ' + owner_literals.RULE), line)
        self.assertSwitchedOff(root, report, owner_switch.OWNER_SWITCH_INDEX, f'{TEXT}$')

    def test_after_a_runtime_branch_s_refusal(self):
        root, report, lines = self.admitted('division', evidence.STACK_BUFFER_SCHEMA)
        self.assertTrue(any(line.startswith(leaf.LINE) for line in lines))
        with patch.object(leaf.INDEX_WALK, 'enabled', False):
            self.assertRegex(base.cli(root)[0], f'^compile failed:\n{TEXT}$')
            self.assertTrue(self.replays(root, report))         # a trigger is not evidence: the replay needs none
        self.assertSwitchedOff(root, report, leaf.POLICY, f'^compile failed:\n{TEXT}$')

    def test_what_the_analysis_cannot_prove_stays_refused(self):
        for name in ('outside', 'unwritten', 'division outside'):
            with self.subTest(name):
                self.assertRegex(str(base.cli(self.roots[name])[0]), '(?s)^compile failed:\n.*default stack-index retry: stack '
                                 'index: .*(?:need a reviewed entry|reads uninitialised local bytes|leaves the allocated)')

    def test_an_owner_whose_calls_get_no_local(self):
        """As on the plain path, the proved index is the evidence: no call has to be inspected."""
        _, _, lines = self.admitted('no buffer call', data_buffer.SCHEMA)
        self.assertFalse(any(line.startswith('* buffer callee 0x') for line in lines))


class TriggerTests(unittest.TestCase):
    def test_the_division_retry_starts_on_the_index_retry_s_triggers(self):
        self.assertEqual(leaf.INDEX_WALK_TEXTS, default_index.TRIGGERS)
        for text in leaf.INDEX_WALK_TEXTS:
            marked = leaf.runtime_walk(ValueError(text), '__modsi3')
            self.assertIs(type(marked), leaf.RuntimeWalkRefusal)
            self.assertEqual((str(marked), marked.runtime), (text, '__modsi3'))
            for error in (ValueError(text + '.'), ValueError('buffer callee 0x08000400: ' + text), TypeError(text)):
                self.assertIs(leaf.runtime_walk(error, '__modsi3'), error)
            with patch.object(leaf.INDEX_WALK, 'enabled', False):
                error = ValueError(text)
                self.assertIs(leaf.runtime_walk(error, '__modsi3'), error)
                self.assertIs(type(leaf.runtime_walk(ValueError(leaf.RUNTIME_WALK_TEXT), '__modsi3')), leaf.RuntimeWalkRefusal)
            with patch.object(leaf.RUNTIME_WALK, 'enabled', False):
                self.assertIs(type(leaf.runtime_walk(ValueError(text), '__modsi3')), leaf.RuntimeWalkRefusal)


if __name__ == '__main__':
    unittest.main()
