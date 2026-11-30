"""An owner switch without typed objects (owner_switch_buffer_profile.OWNER_SWITCH_UNTYPED).

The default path's owner-switch retry and its data-buffer proof took only an owner with typed object literals: an
owner whose words are all numbers kept the buffer-free switch walk's refusal, although nothing the proof shows
depends on there being an object.  With no object every reached RAM or ROM address word must still be the owner
switch's own table pointer or a bound read-only initialiser word, so an untyped address keeps its refusal.  Such an
owner is admitted under the same schemas, with a data field whose summary states that there are no object literals
(data_buffer_profile.UNTYPED_SUMMARIES) and no named-object premise, which has no subject without objects.
It is the one-table owner without far jumps this was reviewed for: several tables and far jumps stand only beside
a typed object (data_buffer_profile.UNTYPED_SHAPE).
"""
import argparse
import json
import os
from pathlib import Path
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
import owner_switch_buffer_profile as owner_switch
# Modules, not their classes: importing a TestCase class would make it run here again.
import test_data_buffer_calls as data_calls
import test_owner_switch_buffers as switch_tests
import test_owner_switch_far_default as far_default
import test_owner_switch_far_jumps as far_jumps
import test_owner_switch_frame_thunks as frame_thunk_tests
import test_owner_switch_tables as tables
import test_owner_switch_thunks as thunks
import test_quotient_switch_retry as quotient
import test_signed_remainder_leaf as leaf_base

A = switch_tests.A
GATE = 'data-buffer evidence requires typed named object relocations'
NO_OBJECTS = b'{}'
# A frame owner without typed objects: a fifth (stack) argument gives the fixed frame, no call takes a local buffer.
UNTYPED_HEADER = 'typedef unsigned short u16;\ntypedef unsigned int u32;\n'
UNTYPED_FRAME = UNTYPED_HEADER + """extern void func_08000400(u32 a, u32 b, u32 c, u32 d, u32 e);
u32 func_08000200(u32 phase, u32 value)
{
    switch (phase) {
    case 0:
        func_08000400(1, 2, 3, 4, 5);
        return 1;
    case 1:
        return value + 5;
    case 2:
        func_08000400(phase, 2, 3, 4, value);
        return 3;
    case 3:
        return 7;
    case 4:
        return value - 3;
    }
    return 0;
}
"""
# The same frame owner calling through a function-pointer parameter (`bl _call_via_rN`), still with no object.
# The call passes two arguments, so neither R0 nor R1 still holds the dispatch's case address or table base.
UNTYPED_THUNK_FRAME = UNTYPED_FRAME.replace(
    'u32 func_08000200(u32 phase, u32 value)',
    'u32 func_08000200(u32 phase, u32 value, void (*hook)(u32 value, u32 more))').replace(
    'case 3:\n        return 7;', 'case 3:\n        hook(7, 0);\n        return 7;')


# Two guarded tables and no object: buffer calls in the first switch, numbers only.
UNTYPED_TWO_TABLES = """typedef unsigned short u16;
typedef unsigned int u32;
extern void func_08000400(u16 value, u16 *out);
u32 func_08000200(u32 phase, u32 value)
{
    u16 buffer[4];
    u32 result = 0;

    switch (phase) {
    case 0:
        func_08000400(1, buffer);
        result = buffer[0];
        break;
    case 1:
        result = value + 1;
        break;
    case 2:
        func_08000400(2, buffer);
        result = buffer[3];
        break;
    case 3:
        result = 3;
        break;
    case 4:
        result = value - 2;
        break;
    }
    switch (value) {
    case 0: return result + 7;
    case 1: return 9;
    case 2: return result + 11;
    case 3: return 12;
    case 4: return 13;
    }
    return result;
}
"""
# test_quotient_switch_retry's framed table owner, which the division leaf retry hands to the owner switch, with a
# second guarded table inside its case 3 (an independent review's probe).
FRAMED_TWO_TABLES = quotient.FRAMED.replace(
    "case 3:\n        return 7;",
    "case 3:\n        switch (value) {\n        case 0: return 11;\n        case 1: return value / 7;\n"
    "        case 2: return 13;\n        case 3: return 17;\n        case 4: return 19;\n        }\n        return 7;")
# test_owner_switch_far_default's owner past a narrow branch's reach, with its two object stores taken out: one
# table whose guard reaches the default by a far BL (the far default arm), and buffer calls.
UNTYPED_FAR = (far_default.FAR_SWITCH % dict(parameters='', before='')).replace(
    'extern u16 data_02000000[];\n', '').replace('        data_02000000[0] = 5;\n', '').replace(
    '        data_02000000[1] = 3;\n', '')


class Rule(unittest.TestCase):
    """The retry's gate, the proof's gate and the summary on assembled owners."""

    setUp = switch_tests.OwnerSwitchTests.setUp
    fixture = switch_tests.OwnerSwitchTests.fixture
    plain = switch_tests.OwnerSwitchTests.plain
    refinement = switch_tests.OwnerSwitchTests.refinement
    linked = switch_tests.OwnerSwitchTests.linked

    def proved(self, f, objects=NO_OBJECTS, literals=None, **options):
        calls, words = self.linked(f)
        return data_buffer.prove(f['data'], A, f['rom'], f['mapping'], objects, calls, literals or {},
                                 index=f['index'], **dict(dict(switch_relocations=words), **options))

    def test_the_retry_takes_an_untyped_owner_only_under_the_policy(self):
        manifest = dict(calls=[], data=[], switch=dict(literal=0))
        retries = lambda **change: owner_switch.retries(**dict(
            dict(manifest=manifest, args=argparse.Namespace(switch_data_profile=None), calls={A: A + 0x100},
                 data_relocations={}, function_relocations={}, thumb=True, matches_rom=True), **change))
        self.assertTrue(retries())
        for name, change in (('function literals', dict(function_relocations={0: ('func_08010101', 0x08010101)})),
                             ('switch-data selector', dict(args=argparse.Namespace(switch_data_profile='x'))),
                             ('no calls', dict(calls={})), ('bytes differ', dict(matches_rom=False))):
            with self.subTest(name=name):
                self.assertFalse(retries(**change))
        with patch.object(owner_switch.OWNER_SWITCH_UNTYPED, 'enabled', False):
            self.assertFalse(retries())
            # A typed owner is retried whatever this policy says.
            self.assertTrue(retries(data_relocations={0: ('data_02000000', 0x02000000)}))

    def test_the_proof_takes_an_untyped_owner_switch(self):
        f = self.fixture()
        instructions, proof, schema, manifest = self.proved(f)
        self.assertEqual((schema, manifest['data']), (data_buffer.SCHEMA, []))
        self.assertTrue(proof.buffer_evidence())
        self.assertIsNotNone(proof.owner_switch)
        self.assertEqual(data_buffer.summary(schema, manifest), data_buffer.UNTYPED_SUMMARIES[data_buffer.SCHEMA])

    def test_the_gate_stands_without_the_switch_with_a_function_literal_or_without_the_policy(self):
        f = self.fixture()
        calls, words = self.linked(f)
        for name, options in (('no switch', dict(switch_relocations=None)),
                              ('an empty switch', dict(switch_relocations={}))):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, GATE):
                self.proved(f, **options)
        with self.assertRaisesRegex(ValueError, GATE):
            data_buffer.prove(f['data'], A, f['rom'], f['mapping'], NO_OBJECTS, calls, {},
                              {0: ('func_08010101', 0x08010101)}, index=f['index'], switch_relocations=words)
        with patch.object(owner_switch.OWNER_SWITCH_UNTYPED, 'enabled', False), \
                self.assertRaisesRegex(ValueError, GATE):
            self.proved(f)

    def test_an_untyped_address_word_still_refuses(self):
        # case1 loads an address word that no object types: the coverage check refuses it, objects or not.
        # RAM, IWRAM and ROM words, ROM-mirror words (one the owner's own address in a mirror) and words at
        # the stack's edges.
        for word in ('0x02000000', '0x03001000', '0x08123456', '0x0A123456', '0x0C010000', '0x03007FF0',
                     '0x02FFFFFC'):
            with self.subTest(word=word):
                f = self.fixture(case1='movs r0, #1\nldr r2, object\nstrh r0, [r2]',
                                 extra=f'.balign 4, 0\nobject: .word {word}\n')
                with self.assertRaisesRegex(ValueError, f'untyped word 0x[0-9A-F]{{8}} = 0x{int(word, 16):08X}'):
                    self.proved(f)

    def test_the_table_pointer_read_elsewhere_stays_untyped_without_objects(self):
        # The pointer word stands only as the word its dispatch alone loads; a second PC load of it makes it an
        # ordinary ROM word, which no object types.
        f = self.fixture(loads='ldr r3, pointer\n')
        with self.assertRaisesRegex(ValueError, r'untyped word 0x[0-9A-F]{8} = 0x0801[0-9A-F]{4}'):
            self.proved(f)
        # Without the second load the same owner is admitted.
        self.assertEqual(self.proved(self.fixture())[2], data_buffer.SCHEMA)

    def test_the_summary_follows_the_data_list(self):
        typed = {'data': [[8, 'data_02000000', 0]]}
        for schema in (data_buffer.SCHEMA, data_buffer.OWNER_SWITCH_FRAME_SCHEMA,
                       data_buffer.OWNER_SWITCH_FRAME_THUNKS_SCHEMA):
            with self.subTest(schema=schema):
                untyped = data_buffer.summary(schema, {'data': []})
                self.assertEqual(untyped, data_buffer.UNTYPED_SUMMARIES[schema])
                self.assertEqual(data_buffer.summary(schema, typed), data_buffer.SUMMARIES[schema])
                self.assertNotEqual(untyped, data_buffer.SUMMARIES[schema])
                self.assertTrue(untyped.startswith('no object literals beside the '))
                self.assertNotIn(data_buffer.PREMISE, untyped)
                self.assertIn(data_buffer.PREMISE, data_buffer.SUMMARIES[schema])
        # A manifest without a data list is not one prove() builds (it always records "data"), so it is no
        # untyped owner's: it keeps the schema's typed summary, and rendering it never raises (the closed-report
        # replay fixtures render such a data-buffer report).
        for schema in data_buffer.UNTYPED_SUMMARIES:
            with self.subTest(schema=schema, manifest='no data list'):
                self.assertEqual(data_buffer.summary(schema, {'fixture': True}), data_buffer.SUMMARIES[schema])
                field, *_ = data_buffer.report_lines(schema, A, b'\x70\x47', {'fixture': True}, '0' * 64, b'[]', b'{}',
                                                     '0' * 64)
                self.assertEqual(field, data_buffer.calls_field(schema) + data_buffer.SUMMARIES[schema])
        # The function-literal and menu-list schemas have no untyped form.
        for schema in (data_buffer.FUNCTION_SCHEMA, data_buffer.MENU_LIST_SCHEMA):
            with self.subTest(schema=schema):
                self.assertEqual(data_buffer.summary(schema, {'data': []}), data_buffer.SUMMARIES[schema])


class Shape(unittest.TestCase):
    """The untyped owner's shape on assembled owners: one table and no far jump (data_buffer_profile.UNTYPED_SHAPE)."""

    setUp = thunks.AssembledProvenanceTests.setUp
    fixture = thunks.AssembledProvenanceTests.fixture
    plain = thunks.AssembledProvenanceTests.plain
    linked = tables.AssembledTablesTests.linked
    OBJECT = '.balign 4, 0\nobjword: .word 0x02001000\n'
    READ = 'ldr r3, objword\nldr r3, [r3]\nstr r3, [r4]'

    def shape(self, f):
        """(tables, far jumps, buffer evidence) of the owner the plain walk builds."""
        calls, words = self.linked(f)
        proof = self.plain(f)
        owner_switch.walk(proof, f['data'], A, calls, words)
        return len(proof.owner_switch.layouts()), len(proof.owner_switch.far_jumps), proof.buffer_evidence()

    def proved(self, f, typed=False):
        calls, words = self.linked(f)
        objects, literals = NO_OBJECTS, {}
        if typed:
            import struct
            offset = max(at for at in range(0, len(f['data']) - 3, 4)
                         if struct.unpack_from('<I', f['data'], at)[0] == 0x02001000)
            objects, literals = b'{"gObj": "0x02001000"}', {offset: ('gObj', 0x02001000)}
        return data_buffer.prove(f['data'], A, f['rom'], f['mapping'], objects, calls, literals, None,
                                 index=f['index'], switch_relocations=words)

    def assertShapeRefused(self, f):
        with self.assertRaises(ValueError) as caught:
            self.proved(f)
        self.assertEqual(str(caught.exception), data_buffer.UNTYPED_SHAPE)

    def test_an_untyped_owner_with_two_tables_refuses(self):
        f = self.fixture(body=tables.caller())
        self.assertEqual(self.shape(f), (2, 0, True))
        self.assertShapeRefused(f)
        # The same two-table owner beside one typed object is the several-table rule's, and admitted.
        typed = self.fixture(body=tables.caller(arm1=self.READ) + self.OBJECT)
        self.assertEqual(self.shape(typed), (2, 0, True))
        self.assertEqual(self.proved(typed, typed=True)[2], data_buffer.SCHEMA)

    def test_an_untyped_owner_with_far_jumps_refuses(self):
        f = self.fixture(body=far_jumps.caller())
        self.assertEqual(self.shape(f), (1, 3, True))
        self.assertShapeRefused(f)
        typed = self.fixture(body=far_jumps.caller(case1=self.READ + '\nbl tail',
                                                   tail=far_jumps.EPILOGUE + self.OBJECT))
        self.assertEqual(self.shape(typed), (1, 3, True))
        self.assertEqual(self.proved(typed, typed=True)[2], data_buffer.SCHEMA)

    def test_an_untyped_owner_with_two_tables_and_far_jumps_refuses(self):
        f = self.fixture(body=tables.caller(arm1='bl done'))
        self.assertEqual(self.shape(f), (2, 1, True))
        self.assertShapeRefused(f)

    def test_the_shape_is_checked_before_the_frame_schema(self):
        # No buffer call: the owner switch frame schema's own check would refuse several tables too, with its own
        # text; an untyped owner refuses at the shape first.
        f = self.fixture(body=tables.caller(first='movs r0, #0\nmovs r1, #0\nbl callee')
                         .replace('case2: add r0, sp, #4\n', 'case2: movs r0, #1\n'))
        self.assertEqual(self.shape(f), (2, 0, False))
        self.assertShapeRefused(f)

    def test_an_untyped_one_table_owner_is_admitted(self):
        cases = dict(case0='mov r0, sp\nmovs r1, #0\nbl callee\nb tail', case1='movs r0, #2\nb tail',
                     case2='add r0, sp, #4\nmovs r1, #0\nbl callee\nb tail')
        for name, guard, far in (('no local BL', 'cmp r0, #2\nbhi default\n', False),
                                 ('its far default arm', 'cmp r0, #2\nbls dispatch\nbl default\n', True)):
            with self.subTest(name=name):
                f = self.fixture(body=far_jumps.caller(guard=guard, **cases))
                self.assertEqual(self.shape(f), (1, 0, True))
                _, proof, schema, manifest = self.proved(f)
                self.assertEqual((schema, manifest['data']), (data_buffer.SCHEMA, []))
                self.assertEqual(bool(proof.owner_switch.branches), far)


@unittest.skipUnless(data_calls.tools_present(), "fixed compiler and ARM tools required")
class Native(unittest.TestCase):
    """match.py's default path on compiled owners: issuance, replay, forgeries and the policy off."""

    @classmethod
    def setUpClass(cls):
        scratch = Path(os.environ.get('FFTA_TEST_SCRATCH', ROOT / 'build'))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix='owner_switch_untyped_', dir=scratch)
        cls.runs = {}
        for name, source, callee in (('buffer', switch_tests.PLAIN_SWITCH, data_calls.STORES),
                                     ('frame', UNTYPED_FRAME, 'bx lr'),
                                     ('thunks', UNTYPED_THUNK_FRAME, 'bx lr'),
                                     ('typed', switch_tests.DATA_SWITCH, data_calls.STORES)):
            if name != 'typed' and 'data_0' in source:
                raise AssertionError(f'{name}: the fixture names an object')
            if name == 'thunks':
                # Linked as main's retried default link links a thunk beside the owner's own table.
                root = frame_thunk_tests.build_owner(Path(cls.temporary.name) / name, source,
                                                     [('func_08000400', callee)])
            else:
                root = switch_tests.build_switch(Path(cls.temporary.name) / name, source, callee)
            cls.runs[name] = (root, *data_calls.run(root))

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def replays(self, name, report):
        root = self.runs[name][0]
        with patch.dict(os.environ, FFTA_ROM=str(root / 'baserom.bin')):
            return evidence.report_matches(report, root, data_calls.A)

    def admitted(self, name, schema):
        _, code, output, report = self.runs[name]
        self.assertEqual(code, 0, output)
        self.assertIn('verdict MATCH - byte identical', output)
        self.assertEqual(data_calls.verification(report), schema)
        lines = report.splitlines()
        manifest = json.loads(next(line for line in lines if line.startswith(data_buffer.MANIFEST_FIELD))
                              [len(data_buffer.MANIFEST_FIELD) + 1:-1])
        self.assertEqual(manifest['data'], [])
        self.assertIn(data_buffer.calls_field(schema) + data_buffer.UNTYPED_SUMMARIES[schema], lines)
        self.assertNotIn(data_buffer.PREMISE, report)
        self.assertTrue(any(line.startswith(owner_switch.LINE + ':') for line in lines))
        self.assertTrue(self.replays(name, report))
        return report

    def test_an_untyped_buffer_owner_matches_and_replays(self):
        self.admitted('buffer', data_buffer.SCHEMA)

    def test_an_untyped_frame_owner_matches_and_replays(self):
        self.admitted('frame', data_buffer.OWNER_SWITCH_FRAME_SCHEMA)

    def test_an_untyped_thunk_frame_owner_matches_and_replays(self):
        report = self.admitted('thunks', data_buffer.OWNER_SWITCH_FRAME_THUNKS_SCHEMA)
        self.assertTrue(any(line.startswith(frame_thunk_tests.owner_thunks.LINE + ':') for line in report.splitlines()))

    def test_a_typed_owner_keeps_its_report(self):
        _, code, output, report = self.runs['typed']
        self.assertEqual(code, 0, output)
        self.assertIn(data_buffer.CALLS_FIELD + data_buffer.SUMMARIES[data_buffer.SCHEMA], report.splitlines())
        self.assertTrue(self.replays('typed', report))

    def test_forged_summaries_and_objects_fail(self):
        untyped = self.admitted('buffer', data_buffer.SCHEMA)
        _, _, _, typed = self.runs['typed']
        field = data_buffer.CALLS_FIELD
        no_objects, objects = data_buffer.UNTYPED_SUMMARIES[data_buffer.SCHEMA], data_buffer.SUMMARIES[data_buffer.SCHEMA]
        manifest_line = next(line for line in untyped.splitlines() if line.startswith(data_buffer.MANIFEST_FIELD))
        for name, run, forged in (
                ('the typed summary on an untyped report', 'buffer', untyped.replace(field + no_objects, field + objects)),
                ('the untyped summary on a typed report', 'typed', typed.replace(field + objects, field + no_objects)),
                ('an object added to the untyped manifest', 'buffer', untyped.replace(
                    manifest_line, manifest_line.replace('"data":[]', '"data":[[0,"data_02000000",0]]')))):
            with self.subTest(forgery=name):
                report = self.runs[run][3]
                self.assertNotEqual(forged, report)
                self.assertFalse(self.replays(run, forged))

    def test_the_data_field_check_refuses_a_forged_summary_on_its_own(self):
        # Replay checks the data field against the proved manifest before the whole-text comparison
        # (match_evidence.closed_report); with that comparison passed, the field check alone still refuses.
        untyped = self.admitted('buffer', data_buffer.SCHEMA)
        _, _, _, typed = self.runs['typed']
        field = data_buffer.CALLS_FIELD
        no_objects, objects = data_buffer.UNTYPED_SUMMARIES[data_buffer.SCHEMA], data_buffer.SUMMARIES[data_buffer.SCHEMA]
        with patch.object(evidence, 'closed_report', lambda *args, **kwargs: True):
            self.assertTrue(self.replays('buffer', untyped))
            self.assertTrue(self.replays('typed', typed))
            self.assertFalse(self.replays('buffer', untyped.replace(field + no_objects, field + objects)))
            self.assertFalse(self.replays('typed', typed.replace(field + objects, field + no_objects)))

    def test_without_the_policy_the_owner_and_its_report_refuse(self):
        report = self.runs['buffer'][3]
        with patch.object(owner_switch.OWNER_SWITCH_UNTYPED, 'enabled', False):
            self.assertFalse(self.replays('buffer', report))
        code, refused = switch_tests.forced_main(self.runs['buffer'][0],
                                                 [(owner_switch.OWNER_SWITCH_UNTYPED, 'enabled', False)])
        self.assertIsNone(refused)
        self.assertIn('stack aliases cannot cross calls in caller-clobbered registers', str(code))
        self.assertNotIn('owner-switch data-buffer proof', str(code))


def shapes(root, patches=()):
    """forced_main on root with patches, recording (tables, far jumps) of every owner switch it builds."""
    built = []
    real = owner_switch.OwnerSwitch.__init__

    def spy(self, *args, **kwargs):
        real(self, *args, **kwargs)
        built.append((len(self.layouts()), len(self.far_jumps)))
    code, report = switch_tests.forced_main(root, [(owner_switch.OwnerSwitch, '__init__', spy), *patches])
    return code, report, built


@unittest.skipUnless(data_calls.tools_present(), "fixed compiler and ARM tools required")
class NativeShape(unittest.TestCase):
    """match.py's default path on compiled untyped owners: two tables or far jumps (thumb-same-owner-far-jump-v1)
    refuse with UNTYPED_SHAPE; one table with its far default arm is admitted."""

    @classmethod
    def setUpClass(cls):
        runtime = leaf_base.approved_rom()
        if runtime is None:
            raise unittest.SkipTest('FFTA_ROM must reference the approved ROM')
        scratch = Path(os.environ.get('FFTA_TEST_SCRATCH', ROOT / 'build'))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix='owner_switch_untyped_shape_', dir=scratch)
        for name, source in (('tables', UNTYPED_TWO_TABLES), ('far', UNTYPED_FAR)):
            if 'data_0' in source:
                raise AssertionError(f'{name}: the fixture names an object')
        cls.tables = leaf_base.build(Path(cls.temporary.name) / 'tables', UNTYPED_TWO_TABLES,
                                     [('func_08000400', leaf_base.STORES)], runtime=runtime, objects=data_calls.OBJECTS)
        cls.far = far_default.build_far(Path(cls.temporary.name) / 'far', UNTYPED_FAR)
        assert FRAMED_TWO_TABLES != quotient.FRAMED and 'data_0' not in FRAMED_TWO_TABLES.replace(
            'extern u16 data_02000000[];', '')
        cls.framed = {name: leaf_base.build(Path(cls.temporary.name) / name, source,
                                            [('func_08000400', leaf_base.STORES)], runtime=runtime)
                      for name, source in (('framed', quotient.FRAMED), ('framed_two', FRAMED_TWO_TABLES))}

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def assertShapeRefused(self, code, report):
        self.assertIsNone(report)
        self.assertIn('; owner-switch data-buffer proof: ' + data_buffer.UNTYPED_SHAPE, str(code))

    def test_an_untyped_owner_with_two_tables_refuses(self):
        code, report, built = shapes(self.tables)
        self.assertIn((2, 0), built)
        self.assertShapeRefused(code, report)

    def test_an_untyped_owner_with_far_jumps_refuses(self):
        # Without the far default rule, the far-jump rule takes the guard's far BL and every other same-owner BL
        # as far jumps.
        code, report, built = shapes(self.far, [(owner_switch.FAR_DEFAULT, 'enabled', False)])
        self.assertTrue(any(count == 1 and jumps for count, jumps in built), built)
        self.assertShapeRefused(code, report)

    def test_an_untyped_one_table_owner_with_its_far_default_is_admitted(self):
        code, report, built = shapes(self.far)
        self.assertIn(code, (0, None), report)
        self.assertEqual(set(built), {(1, 0)})
        self.assertEqual(data_calls.verification(report), data_buffer.SCHEMA)
        lines = report.splitlines()
        self.assertIn(data_buffer.calls_field(data_buffer.SCHEMA) + data_buffer.UNTYPED_SUMMARIES[data_buffer.SCHEMA],
                      lines)
        owner_line, = [line for line in lines if line.startswith(owner_switch.LINE + ':')]
        self.assertIn(owner_switch.FAR_DEFAULT_NAME, owner_line)
        with patch.dict(os.environ, FFTA_ROM=str(self.far / 'baserom.bin')):
            self.assertTrue(evidence.report_matches(report, self.far, data_calls.A))

    def test_from_the_division_leaf_retry_a_framed_owner_with_two_tables_refuses(self):
        # The signed-quotient branch's prefixed refusal starts the division leaf retry, whose owner switch takes the
        # framed owner without typed objects: with one table it is admitted, with two it refuses at the shape.
        code, report, built = shapes(self.framed['framed_two'])
        self.assertIn((2, 0), built)
        self.assertShapeRefused(code, report)
        # The branch refuses the two tables' layout, the retry's switch walk their descriptor, and the owner switch
        # the shape.
        self.assertEqual(code, f'compile failed:\n{quotient.PREFIX}switch words must describe an adjacent table '
                               f'and forward local cases{quotient.leaf.DIVISION_RETRY}invalid switch descriptor; '
                               f'owner-switch data-buffer proof: {data_buffer.UNTYPED_SHAPE}')
        code, report, built = shapes(self.framed['framed'])
        self.assertIn(code, (0, None), report)
        self.assertEqual(set(built), {(1, 0)})
        self.assertIn(data_buffer.calls_field(data_buffer.SCHEMA) + data_buffer.UNTYPED_SUMMARIES[data_buffer.SCHEMA],
                      report.splitlines())


if __name__ == '__main__':
    unittest.main()
