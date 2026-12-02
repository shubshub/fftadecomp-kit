"""Canonical call-via thunks beside the owner switch frame schema (owner_switch_thunk_profile.OUTSIDE_RETRY).

The owner switch frame schema (data_buffer_profile.OWNER_SWITCH_FRAME_SCHEMA) admits an owner switch whose walk
passes no local buffer, and refused any `_call_via_rN` thunk call, because the owner switch leaves the table
base and the case address in registers and a thunk call turns a register into a control transfer.  The
owner switch thunk proof (owner_switch_thunk_profile) closes exactly that over the authenticated owner graph,
but it was armed only in the division leaf retry.  Outside the retry it is now armed for the default plain
proof (no summarised runtime) too, but only through an explicit opt-in: match.py's default link, retried
after its strict link refused exactly the thunk beside the owner's table, the data-buffer proof that
retry drives, and that schema's replay.  The frame schema takes a thunk call only when that proof is
recorded and armed for the thunk's own target: elf-symbol-thumb-data-owner-switch-frame-thunks-v1.  A
buffer-call owner outside the retry takes no thunk, and every other link and walk keeps its refusal.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import match
import match_evidence as evidence
import data_buffer_profile as data_buffer
import function_thunk_profile as function_thunk
import owner_switch_buffer_profile as owner_switch
import owner_switch_thunk_profile as owner_thunks
import signed_remainder_leaf_profile as leaf
# Modules, not their classes: importing a TestCase class would make it run here again.
import test_data_buffer_calls as data_calls
import test_owner_switch_frame as frame_tests
import test_owner_switch_thunks as thunk_tests

A = thunk_tests.A
FRAME = data_buffer.OWNER_SWITCH_FRAME_SCHEMA
THUNKS = data_buffer.OWNER_SWITCH_FRAME_THUNKS_SCHEMA
EXCLUDES = 'owner switch frame proof excludes call-via thunks and function literals'
SCOPE = 'owner switch thunks outside the division leaf retry require the owner switch frame schema'
ROOT_SWITCH = 'switch evidence excludes fixed frames and runtime call thunks'
LINK = 'switch evidence excludes object, callback and runtime-thunk bindings'
# Both calling cases pass numbers, so the walk inspects no buffer call; case1 is the clean thunk call.
SCALAR = dict(case0='movs r0, #1\nmovs r1, #0\nbl callee', case2='movs r0, #2\nmovs r1, #0\nbl callee')


def unbound(name):
    """A test function of thunk_tests.AssembledProvenanceTests, to run with this module's walk."""
    return getattr(thunk_tests.AssembledProvenanceTests, name)


class OutsideTheRetry(unittest.TestCase):
    """The thunk proof's own admissions and refusals, with the walk outside the division leaf retry."""

    setUp = thunk_tests.AssembledProvenanceTests.setUp
    fixture = thunk_tests.AssembledProvenanceTests.fixture
    plain = thunk_tests.AssembledProvenanceTests.plain
    linked = thunk_tests.AssembledProvenanceTests.linked

    def walk(self, f, active=False, frame_thunks=True):
        """The plain walk, outside the retry with the frame schema's opt-in unless told otherwise."""
        if active:
            return thunk_tests.AssembledProvenanceTests.walk(self, f, active=True)
        calls, words = self.linked(f)
        proof = self.plain(f)
        owner_switch.walk(proof, f['data'], A, calls, words, frame_thunks=frame_thunks)
        return proof

    def assertProvenanceRefused(self, message, **parts):
        with self.assertRaisesRegex(ValueError, message):
            self.walk(self.fixture(**parts))

    # Every analysis case runs as it does in the retry; only the arming differs.
    test_a_thunk_through_a_loaded_register_is_admitted_and_recorded = \
        unbound('test_a_thunk_through_a_loaded_register_is_admitted_and_recorded')
    test_clean_flows_are_admitted = unbound('test_clean_flows_are_admitted')
    test_the_fingerprint_binds_the_thunk_record = unbound('test_the_fingerprint_binds_the_thunk_record')
    test_the_walk_is_repeatable = unbound('test_the_walk_is_repeatable')
    test_a_dispatch_register_as_the_thunk_register_refuses = \
        unbound('test_a_dispatch_register_as_the_thunk_register_refuses')
    test_a_link_register_after_a_call_refuses = unbound('test_a_link_register_after_a_call_refuses')
    test_a_callee_result_is_an_unknown_value_under_its_own_premise_line = \
        unbound('test_a_callee_result_is_an_unknown_value_under_its_own_premise_line')
    test_a_call_whose_callee_writes_the_arguments_first_is_closed = \
        unbound('test_a_call_whose_callee_writes_the_arguments_first_is_closed')
    test_an_inspected_callee_cannot_launder_a_dispatch_register = \
        unbound('test_an_inspected_callee_cannot_launder_a_dispatch_register')
    test_an_inspected_callee_cannot_launder_a_callee_saved_register = \
        unbound('test_an_inspected_callee_cannot_launder_a_callee_saved_register')
    test_a_callee_saved_register_at_a_call = unbound('test_a_callee_saved_register_at_a_call')
    test_a_thunk_call_cannot_hand_a_code_derived_argument = \
        unbound('test_a_thunk_call_cannot_hand_a_code_derived_argument')
    test_a_join_keeps_either_path = unbound('test_a_join_keeps_either_path')
    test_a_callee_saved_register_keeps_its_taint_across_calls = \
        unbound('test_a_callee_saved_register_keeps_its_taint_across_calls')
    test_a_stored_code_address_refuses = unbound('test_a_stored_code_address_refuses')
    test_a_second_table_pointer_reader_refuses = unbound('test_a_second_table_pointer_reader_refuses')

    def test_the_plain_proof_is_armed_outside_the_retry(self):
        proof = self.walk(self.fixture())
        self.assertIsNone(proof.runtime_summaries)
        self.assertEqual(owner_thunks.table_pointer(proof), proof.owner_switch.record['switch']['literal'])

    def test_a_retry_proof_outside_the_retry_is_not_armed(self):
        # A proof that summarises runtimes belongs to the retry; walked outside it, it keeps the refusal,
        # with the opt-in as without it.
        f = self.fixture()
        calls, words = self.linked(f)
        for frame_thunks in (False, True):
            with self.subTest(frame_thunks=frame_thunks):
                with leaf.activated():
                    proof = self.plain(f)
                with self.assertRaisesRegex(ValueError, ROOT_SWITCH):
                    owner_switch.walk(proof, f['data'], A, calls, words, frame_thunks)
                self.assertIsNone(proof.owner_switch.thunks)

    def test_without_the_opt_in_or_the_policy_the_walk_and_the_link_refuse_as_before(self):
        name, target = '_call_via_r3', function_thunk.START + 12
        with self.assertRaisesRegex(ValueError, ROOT_SWITCH):
            self.walk(self.fixture(), frame_thunks=False)
        self.assertFalse(owner_thunks.link_admits(name, target, {}, None, False))
        self.assertTrue(owner_thunks.link_admits(name, target, {}, None, False, frame_thunks=True))
        for opt_in in ('yes', 1):
            with self.subTest(opt_in=opt_in):
                self.assertFalse(owner_thunks.link_admits(name, target, {}, None, False, frame_thunks=opt_in))
        with patch.object(owner_thunks.OUTSIDE_RETRY, 'enabled', False):
            with self.assertRaisesRegex(ValueError, ROOT_SWITCH):
                self.walk(self.fixture())
            self.assertFalse(owner_thunks.link_admits(name, target, {}, None, False, frame_thunks=True))
            # The retry keeps its own rule whatever this policy says.
            with leaf.activated():
                self.assertTrue(owner_thunks.link_admits(name, target, {}, None, False))
            self.assertIsNotNone(owner_thunks.table_pointer(self.walk(self.fixture(), active=True)))

    def test_only_the_strict_default_links_exact_thunk_refusal_is_retried(self):
        error = ValueError(owner_thunks.LINK_EXCLUSION)
        words = {0: 4}
        self.assertTrue(owner_thunks.link_retries(error, True, words, None, {}))
        for name, arguments in (
                ('another refusal', (ValueError(owner_thunks.LINK_EXCLUSION + '!'), True, words, None, {})),
                ('another exception type', (RuntimeError(owner_thunks.LINK_EXCLUSION), True, words, None, {})),
                ('not the default route', (error, False, words, None, {})),
                ('a truthy default route', (error, 1, words, None, {})),
                ('no own table', (error, True, {}, None, {})),
                ('a switch-thunk selector', (error, True, words, 'switch-thunks-v1', {})),
                # The relinked link refuses a thunk beside a function literal too (link_admits): such an
                # owner keeps the strict refusal's text.
                ('a function literal', (error, True, words, None, {8: ('func_08000501', 0x08000501)}))):
            with self.subTest(case=name):
                self.assertFalse(owner_thunks.link_retries(*arguments))
        with leaf.activated():
            self.assertFalse(owner_thunks.link_retries(error, True, words, None, {}))
        for policy in (owner_thunks.OUTSIDE_RETRY, owner_thunks.THUNKS):
            with self.subTest(policy=type(policy).__name__), patch.object(policy, 'enabled', False):
                self.assertFalse(owner_thunks.link_retries(error, True, words, None, {}))


class FrameSchema(unittest.TestCase):
    """data_buffer_profile.owner_switch_frame and prove on assembled owners outside the retry."""

    setUp = thunk_tests.AssembledProvenanceTests.setUp
    fixture = thunk_tests.AssembledProvenanceTests.fixture
    plain = thunk_tests.AssembledProvenanceTests.plain
    linked = thunk_tests.AssembledProvenanceTests.linked
    walk = OutsideTheRetry.walk

    def walked(self, **parts):
        """(proof, verified instructions, calls) of the plain walk outside the retry, with the opt-in."""
        f = self.fixture(**parts)
        calls, words = self.linked(f)
        proof = self.plain(f)
        instructions = owner_switch.walk(proof, f['data'], A, calls, words, frame_thunks=True)
        return f, proof, instructions, calls

    def typed(self, **parts):
        """The scalar owner with case0 also storing through a typed object word, and prove's inputs."""
        case0 = 'movs r0, #1\nldr r2, object\nstrh r0, [r2]\nmovs r1, #0\nbl callee'
        f = self.fixture(**dict(dict(SCALAR, case0=case0),
                                epilogue='add sp, #8\npop {r4}\npop {r1}\nbx r1\n.balign 4, 0\n'
                                         'object: .word 0x02000000\n', **parts))
        offset = next(o for o in range(0, len(f['data']), 4) if f['data'][o:o + 4] == bytes.fromhex('00000002'))
        return f, b'{"data_02000000": "0x02000000"}', {offset: ('data_02000000', 0x02000000)}

    def proved(self, f, objects, literals, frame_thunks=True):
        calls, words = self.linked(f)
        return data_buffer.prove(f['data'], A, f['rom'], f['mapping'], objects, calls, literals, index=f['index'],
                                 switch_relocations=words, frame_thunks=frame_thunks)

    def test_a_thunk_beside_the_recorded_provenance_is_the_frame_schema(self):
        _, proof, instructions, calls = self.walked(**SCALAR)
        self.assertFalse(proof.buffer_evidence())
        self.assertIsNotNone(owner_thunks.table_pointer(proof))
        self.assertIs(data_buffer.owner_switch_frame(proof, calls, {}, instructions), True)

    def test_a_thunk_without_the_recorded_provenance_refuses(self):
        for name in ('unrecorded', 'record replaced', 'unarmed'):
            with self.subTest(provenance=name):
                _, proof, instructions, calls = self.walked(**SCALAR)
                owner = proof.owner_switch
                if name == 'unrecorded':
                    owner.thunks.record = None
                elif name == 'record replaced':
                    owner.record['thunks'] = dict(owner.thunks.record, sites=[])
                else:
                    owner.thunks = None
                self.assertIsNone(owner_thunks.table_pointer(proof))
                with self.assertRaisesRegex(ValueError, EXCLUDES):
                    data_buffer.owner_switch_frame(proof, calls, {}, instructions)

    def test_a_thunk_target_the_proof_did_not_arm_refuses(self):
        # The proof armed r3 only; another thunk register, or r3's entry in a ROM mirror, stands outside it.
        _, proof, instructions, calls = self.walked(**SCALAR)
        site = next(site for site, target in calls.items() if target == function_thunk.START + 12)
        for name, target in (('another register', function_thunk.START + 8),
                             ('a ROM mirror', function_thunk.START + 12 + 0x02000000)):
            with self.subTest(target=name), self.assertRaisesRegex(ValueError, EXCLUDES):
                data_buffer.owner_switch_frame(proof, {**calls, site: target}, {}, instructions)

    def test_a_function_literal_still_refuses(self):
        _, proof, instructions, calls = self.walked(**SCALAR)
        with self.assertRaisesRegex(ValueError, EXCLUDES):
            data_buffer.owner_switch_frame(proof, calls, {0: ('func_08000401', 0x08000401)}, instructions)

    def test_prove_takes_the_frame_thunks_schema(self):
        f, objects, literals = self.typed()
        _, proof, schema, manifest = self.proved(f, objects, literals)
        self.assertEqual(schema, THUNKS)
        self.assertIn('thunks', proof.owner_switch.evidence())
        self.assertEqual(data_buffer.calls_field(schema), data_buffer.FRAME_FIELD)
        # Without a thunk call the same owner keeps the frame schema.
        f, objects, literals = self.typed(case1='movs r0, #0')
        self.assertEqual(self.proved(f, objects, literals)[2], FRAME)

    def test_a_buffer_call_owner_takes_no_thunk_outside_the_retry(self):
        f, objects, literals = self.typed(case2='add r0, sp, #4\nmovs r1, #0\nbl callee')
        with self.assertRaisesRegex(ValueError, SCOPE):
            self.proved(f, objects, literals)
        # The walk's own proof stands; only the schema is refused.
        _, proof, _, _ = self.walked(case2='add r0, sp, #4\nmovs r1, #0\nbl callee')
        self.assertTrue(proof.buffer_evidence())
        self.assertIsNotNone(owner_thunks.table_pointer(proof))

    def test_inside_the_retry_the_frame_schema_takes_no_thunk(self):
        # The retry's thunks follow its own rule; a no-buffer thunk owner there is not this schema's,
        # with the opt-in or without it.
        f, objects, literals = self.typed()
        for frame_thunks in (False, True):
            with self.subTest(frame_thunks=frame_thunks), leaf.activated(), \
                    self.assertRaisesRegex(ValueError, EXCLUDES):
                self.proved(f, objects, literals, frame_thunks=frame_thunks)
        # The same owner without its thunk call keeps the frame schema inside the retry.
        f, objects, literals = self.typed(case1='movs r0, #0')
        with leaf.activated():
            self.assertEqual(self.proved(f, objects, literals, frame_thunks=False)[2], FRAME)

    def test_without_the_opt_in_or_the_policy_prove_refuses_as_before(self):
        f, objects, literals = self.typed()
        with self.assertRaisesRegex(ValueError, ROOT_SWITCH):
            self.proved(f, objects, literals, frame_thunks=False)
        with patch.object(owner_thunks.OUTSIDE_RETRY, 'enabled', False), \
                self.assertRaisesRegex(ValueError, ROOT_SWITCH):
            self.proved(f, objects, literals)


# A buffer-call owner (test_owner_switch_buffers.DATA_SWITCH) that also calls through a typed table of
# function pointers in case 3.
BUFFER_THUNK_SWITCH = frame_tests.switch_tests.DATA_SWITCH.replace(
    'extern void func_08000400(u16 value, u16 *out);',
    'extern void func_08000400(u16 value, u16 *out);\nextern void (*const data_02000010[])(u32 value);').replace(
    'case 3:\n        return 7;', 'case 3:\n        data_02000010[0](7);\n        return 7;')


def build_owner(root, source, callees):
    """frame_tests.build_owner, linking the owner's thunk beside its table as main's retried link does,
    with the `_call_via_rN` thunks indexed (two bytes each) as the ROM's map has them."""
    real = match.link_calls

    def opted_in(*args, **kwargs):
        kwargs.setdefault('owner_switch_thunks', True)
        return real(*args, **kwargs)

    with patch.object(match, 'link_calls', opted_in):
        root = frame_tests.build_owner(root, source, callees, large=True)
    mapping = json.loads((root / 'config/functions.json').read_bytes())
    starts = sorted(match.RUNTIME_HELPERS.values())
    (root / 'config/functions.json').write_bytes(json.dumps(
        mapping + [dict(rom=f'0x{start:08X}', end=f'0x{start + 2:08X}', mode='thumb') for start in starts]).encode())
    with open(root / 'symbols/functions.txt', 'a') as index:
        index.write(''.join(f'{start:08X} {start + 2:08X} 2 1 return\n' for start in starts))
    return root


def build_literal_owner(root, source, callees):
    """frame_tests.build_owner for an owner storing a function literal beside its table: the ROM image
    comes from the function-literal selector's link, since the default link refuses the owner."""
    real = match.link_calls

    def with_literals(*args, **kwargs):
        kwargs.setdefault('switch_function_literals', True)
        return real(*args, **kwargs)

    with patch.object(match, 'link_calls', with_literals):
        return frame_tests.build_owner(root, source, callees)


@unittest.skipUnless(data_calls.tools_present(), "fixed compiler and ARM tools required")
class Native(unittest.TestCase):
    """match.py's default path on compiled owners: issuance, --check-report, replay, forgeries and kit main."""

    forced = frame_tests.Native.forced
    replays = frame_tests.Native.replays

    @classmethod
    def setUpClass(cls):
        scratch = Path(os.environ.get('FFTA_TEST_SCRATCH', ROOT / 'build'))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix='owner_switch_frame_thunks_', dir=scratch)
        cls.runs = {}
        for name, source, callees in (('frame', frame_tests.THUNK_SWITCH, [('func_08000400', 'bx lr')]),
                                      ('buffer', BUFFER_THUNK_SWITCH, [('func_08000400', data_calls.STORES)])):
            if source.count('data_02000010[0](7);') != 1:
                raise AssertionError(f'{name}: the fixture lost its thunk call')
            root = build_owner(Path(cls.temporary.name) / name, source, callees)
            cls.runs[name] = (root, *data_calls.run(root))
        # A thunk-free frame owner, built as test_owner_switch_frame builds it.
        root = frame_tests.build_owner(Path(cls.temporary.name) / 'plain', frame_tests.FRAME_SWITCH,
                                       [('func_08000400', 'bx lr')])
        cls.runs['plain'] = (root, *data_calls.run(root))
        root = build_literal_owner(Path(cls.temporary.name) / 'literal', frame_tests.LITERAL_SWITCH,
                                   [('func_08000400', 'bx lr'), ('func_08000500', 'bx lr')])
        cls.runs['literal'] = (root, *data_calls.run(root))

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def test_the_frame_owner_matches_under_the_thunks_schema_and_replays(self):
        _, code, output, report = self.runs['frame']
        self.assertEqual(code, 0, output)
        self.assertIn('verdict MATCH - byte identical', output)
        self.assertEqual(data_calls.verification(report), THUNKS)
        lines = report.splitlines()
        self.assertIn(frame_tests.NO_CALLS, lines)
        self.assertIn(data_buffer.FRAME_FIELD + data_buffer.SUMMARIES[THUNKS], lines)
        thunk_line, = [line for line in lines if line.startswith(owner_thunks.LINE + ':')]
        self.assertIn(f'`{owner_thunks.SCHEMA}` call-via at 0x', thunk_line)
        self.assertTrue(self.replays('frame', report))

    def test_check_report_reproduces_the_saved_report(self):
        root = self.runs['frame'][0]
        environment = dict(os.environ, FFTA_ROM=str(root / 'baserom.bin'), PYTHONDONTWRITEBYTECODE='1')
        result = subprocess.run([sys.executable, str(ROOT / 'tools/match.py'), '--root', str(root),
                                 '--check-report', '--no-write', '0x08000200'],
                                capture_output=True, text=True, env=environment, timeout=600)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('identical to the saved', result.stdout + result.stderr)

    def test_forged_reports_fail(self):
        _, _, _, report = self.runs['frame']
        lines = report.splitlines()
        thunk_line, = [line for line in lines if line.startswith(owner_thunks.LINE + ':')]
        frame_field = data_buffer.FRAME_FIELD + data_buffer.SUMMARIES[THUNKS]
        for name, forged in (
                ('thunk line removed', report.replace(thunk_line + '\n', '')),
                ('thunk site moved', report.replace(thunk_line, thunk_line.replace('call-via at 0x0800', 'call-via at 0x0900'))),
                ('frame schema claimed', report.replace(f'`{THUNKS}`', f'`{FRAME}`').replace(
                    frame_field, data_buffer.FRAME_FIELD + data_buffer.SUMMARIES[FRAME]))):
            with self.subTest(forgery=name):
                self.assertNotEqual(forged, report)
                self.assertFalse(self.replays('frame', forged))

    def test_a_thunk_free_report_claiming_the_thunks_schema_fails(self):
        _, code, output, report = self.runs['plain']
        self.assertEqual(code, 0, output)
        self.assertEqual(data_calls.verification(report), FRAME)
        self.assertTrue(self.replays('plain', report))
        field = data_buffer.FRAME_FIELD
        forged = report.replace(f'`{FRAME}`', f'`{THUNKS}`').replace(
            field + data_buffer.SUMMARIES[FRAME], field + data_buffer.SUMMARIES[THUNKS])
        self.assertNotEqual(forged, report)
        self.assertEqual(data_calls.verification(forged), THUNKS)
        self.assertFalse(self.replays('plain', forged))

    def test_kit_main_refuses_the_owner_and_its_report(self):
        _, _, _, report = self.runs['frame']
        with patch.object(owner_thunks.OUTSIDE_RETRY, 'enabled', False):
            self.assertFalse(self.replays('frame', report))
        code, refused = self.forced('frame', [(owner_thunks.OUTSIDE_RETRY, 'enabled', False)])
        self.assertIsNone(refused)
        self.assertIn(LINK, str(code))

    def test_a_buffer_call_owner_takes_no_thunk_outside_the_retry(self):
        # The strict link's refusal first, then why the relinked attempt failed.
        _, code, output, report = self.runs['buffer']
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertIn(f'compile failed:\n{LINK}; owner-switch frame thunks: ', output)
        self.assertIn('owner-switch data-buffer proof: ' + SCOPE, output)

    def test_a_function_literal_owner_is_not_relinked_for_thunks(self):
        # The strict link records the literal before it refuses the switch's targets, and the relinked
        # link would refuse it again, so main does not relink it for thunks.  It is relinked for its literals
        # instead (owner_switch_literal_profile), and the function-literal schema refuses an owner without
        # an inspected buffer call: the strict refusal comes first.
        _, code, output, report = self.runs['literal']
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertIn(f'compile failed:\n{LINK}; owner-switch function literals: data-buffer evidence requires an '
                      'inspected buffer call\n', output)
        self.assertNotIn('owner-switch frame thunks', output)

    def test_a_relinked_owner_that_reaches_no_thunk_schema_keeps_the_link_refusal(self):
        # Whatever else admits the relinked owner, only the frame thunks schema may: forced to the plain
        # frame schema, the attempt refuses with the strict link's refusal first.
        real = data_buffer.prove

        def plain_frame(*args, **kwargs):
            instructions, proof, _, manifest = real(*args, **kwargs)
            return instructions, proof, FRAME, manifest
        code, report = self.forced('frame', [(data_buffer, 'prove', plain_frame)])
        self.assertIsNone(report)
        self.assertIn(f'{LINK}; owner-switch frame thunks: the relinked thunk beside the owner', str(code))

    def test_the_relink_collects_its_own_read_only_binding(self):
        # call_bindings binds an owner's `.rodata` initialiser before it checks the switch's targets, so a
        # refused strict link can hand back a filled binding. The wrapper fills it the same way; the relink
        # must collect its own, since a filled binding refuses as already bound.
        real = match.link_calls
        seen = []

        def bound_then_refused(*args, **kwargs):
            binding = kwargs.get('readonly_initializer')
            seen.append((kwargs.get('owner_switch_thunks'), binding))
            try:
                return real(*args, **kwargs)
            except ValueError as error:
                if str(error) == LINK and type(binding) is dict:
                    binding.update(base=0x08001000)
                raise
        code, report = self.forced('frame', [(match, 'link_calls', bound_then_refused)])
        self.assertEqual(code, 0)
        self.assertEqual(data_calls.verification(report), THUNKS)
        (strict, refused), (relinked, own) = [item for item in seen if item[0] is not None]
        self.assertEqual((strict, relinked), (False, True))
        self.assertEqual((type(refused), type(own)), (dict, dict))
        self.assertIsNot(refused, own)
        self.assertEqual(own, {})


if __name__ == '__main__':
    unittest.main()
