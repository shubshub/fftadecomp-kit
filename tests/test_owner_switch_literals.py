"""Function literals beside the owner's own guarded jump table (owner_switch_literal_profile).

The default link refused an owner with its own table and function literals at the switch clause's literal term,
so neither the owner switch (plain proof only) nor the function-literal path ever ran.  The rule relinks such an
owner with the literals, only when the strict link refused exactly that, on the default route, with no call-via
thunk and no switch-thunk selector, and proves it with the owner switch hosted by the function-literal proof
under the function-literal schema.  The replay relinks that way only for a report whose manifest states the rule;
every other replay relinks strictly and refuses the owner again (fail closed).
"""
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
sys.path.insert(0, str(ROOT / 'tests'))
import match
import match_evidence as evidence
import data_buffer_profile as data_buffer
import owner_switch_buffer_profile as owner_switch
import owner_switch_literal_profile as owner_literals
import signed_remainder_leaf_profile as leaf
# Modules, not their classes: importing a TestCase class would make it run here again.
import test_data_buffer_calls as data_calls
import test_owner_switch_buffers as switch_tests
import test_owner_switch_far_default as far_default_tests
import test_owner_switch_far_jumps as far_tests
import test_owner_switch_tables as tables_tests
import test_signed_remainder_leaf as base

LINK = owner_literals.LINK_EXCLUSION
SUFFIX = owner_literals.SUFFIX
KEY = f'"{owner_literals.MANIFEST_KEY}":"{owner_literals.NAME}"'
WORDS = {0: 4}
LITERALS = {8: ('func_08000501', 0x08000501)}
STRICT = ValueError(LINK)


def original(*names):
    """An object's symbol list with the undefined names given (a thunk name among them or not)."""
    return dict(symbols=[dict(name='func_08000200', section=1)] + [dict(name=name, section=0) for name in names])


class Rule(unittest.TestCase):
    """The rule's predicates on their own."""

    def test_only_the_strict_default_links_exact_literal_refusal_is_relinked(self):
        plain = original('func_08000400', 'func_08000501', 'data_02000000')
        self.assertTrue(owner_literals.link_retries(STRICT, True, WORDS, None, LITERALS, plain))
        for name, arguments in (
                ('another refusal', (ValueError(LINK + '!'), True, WORDS, None, LITERALS, plain)),
                ('a refusal of a subclass', (match.Refusal(LINK), True, WORDS, None, LITERALS, plain)),
                ('another exception type', (RuntimeError(LINK), True, WORDS, None, LITERALS, plain)),
                ('not the default route', (STRICT, False, WORDS, None, LITERALS, plain)),
                ('a truthy default route', (STRICT, 1, WORDS, None, LITERALS, plain)),
                ('no own table', (STRICT, True, {}, None, LITERALS, plain)),
                ('no function literal', (STRICT, True, WORDS, None, {}, plain)),
                ('a switch-thunk selector', (STRICT, True, WORDS, 'switch-thunks-v1', LITERALS, plain)),
                ('a call-via thunk', (STRICT, True, WORDS, None, LITERALS, original('func_08000501', '_call_via_r3'))),
                ('another call-via thunk', (STRICT, True, WORDS, None, LITERALS, original('_call_via_r12'))),
                ('no object', (STRICT, True, WORDS, None, LITERALS, None)),
                ('no symbol list', (STRICT, True, WORDS, None, LITERALS, dict(symbols=()))),
        ):
            with self.subTest(case=name):
                self.assertFalse(owner_literals.link_retries(*arguments))
        # A defined function that merely has a thunk's name is not an undefined thunk.
        defined = dict(symbols=[dict(name='_call_via_r3', section=1)])
        self.assertTrue(owner_literals.link_retries(STRICT, True, WORDS, None, LITERALS, defined))
        with patch.object(owner_literals.POLICY, 'enabled', False):
            self.assertFalse(owner_literals.link_retries(STRICT, True, WORDS, None, LITERALS, plain))
        # Inside the division leaf retry the same predicate applies.
        with leaf.activated():
            self.assertTrue(owner_literals.link_retries(STRICT, True, WORDS, None, LITERALS, plain))

    def test_the_link_opt_in_is_boolean_and_stands_alone(self):
        owner_literals.check_link(False, True, 'switch-thunks-v1', True, True)
        owner_literals.check_link(True, False, None, False, False)
        for opt_in in (1, 'yes', None):
            with self.subTest(opt_in=opt_in), self.assertRaisesRegex(ValueError, 'must be Boolean'):
                owner_literals.check_link(opt_in, False, None, False, False)
        for name, context in (('a literal selector', (True, None, False, False)),
                              ('a switch-thunk selector', (False, 'switch-thunks-v1', False, False)),
                              ('the function-thunk profile', (False, None, True, False)),
                              ('the thunk relink', (False, None, False, True))):
            with self.subTest(context=name), self.assertRaisesRegex(ValueError, owner_literals.CONTEXT_REFUSAL):
                owner_literals.check_link(True, *context)

    def test_the_link_term_admits_only_the_opted_in_literals(self):
        self.assertTrue(owner_literals.link_admits(True, LITERALS))
        for enabled, literals in ((False, LITERALS), (1, LITERALS), (True, {}), (True, None)):
            with self.subTest(enabled=enabled, literals=literals):
                self.assertFalse(owner_literals.link_admits(enabled, literals))
        with patch.object(owner_literals.POLICY, 'enabled', False):
            self.assertFalse(owner_literals.link_admits(True, LITERALS))

    def test_the_proof_takes_literals_beside_a_table_only_with_the_opt_in(self):
        owner_literals.check_prove(True, WORDS, LITERALS)
        for table, literals in (({}, {}), (WORDS, {}), ({}, LITERALS), (None, None)):
            owner_literals.check_prove(False, table, literals)
        with self.assertRaisesRegex(ValueError, owner_literals.PROVE_REFUSAL):
            owner_literals.check_prove(False, WORDS, LITERALS)
        for table, literals in (({}, LITERALS), (WORDS, {}), (None, None)):
            with self.subTest(table=table, literals=literals), \
                    self.assertRaisesRegex(ValueError, owner_literals.TABLE_REFUSAL):
                owner_literals.check_prove(True, table, literals)
        with self.assertRaisesRegex(ValueError, 'must be Boolean'):
            owner_literals.check_prove(1, WORDS, LITERALS)
        with patch.object(owner_literals.POLICY, 'enabled', False), \
                self.assertRaisesRegex(ValueError, owner_literals.PROVE_REFUSAL):
            owner_literals.check_prove(True, WORDS, LITERALS)

    def test_the_replay_opts_in_only_for_the_function_literal_schema_and_key(self):
        manifest = {owner_literals.MANIFEST_KEY: owner_literals.NAME}
        self.assertTrue(owner_literals.replays(data_buffer.FUNCTION_SCHEMA, manifest))
        for schema, value in ((data_buffer.SCHEMA, manifest), (data_buffer.OWNER_SWITCH_FRAME_SCHEMA, manifest),
                              (data_buffer.FUNCTION_SCHEMA, {}),
                              (data_buffer.FUNCTION_SCHEMA, {owner_literals.MANIFEST_KEY: 'other-v1'}),
                              (data_buffer.FUNCTION_SCHEMA, None),
                              (data_buffer.FUNCTION_SCHEMA, [owner_literals.MANIFEST_KEY])):
            with self.subTest(schema=schema, manifest=value):
                self.assertFalse(owner_literals.replays(schema, value))

    def test_a_refusal_met_twice_is_reported_once(self):
        self.assertEqual(str(owner_literals.refusal(STRICT, ValueError('why'))), LINK + SUFFIX + 'why')
        self.assertEqual(str(owner_literals.refusal(STRICT, ValueError(LINK))), LINK)

    def test_the_relinked_issuance_passes_what_its_replay_passes(self):
        # A report issued without an entry its replay uses, or the reverse, could be refused by its own replay.
        import ast

        def keywords(path, wanted):
            found = []
            for node in ast.walk(ast.parse((ROOT / 'tools' / path).read_text())):
                if isinstance(node, ast.Call) and wanted(node, {item.arg for item in node.keywords}):
                    found.append({item.arg: ast.unparse(item.value).replace('ROOT', 'root') for item in node.keywords})
            call, = found
            return call

        issued = keywords('match.py', lambda node, names: ast.unparse(node.func) == 'data_buffer.prove' and
                          'owner_switch_literals' in names)
        replayed = keywords('data_buffer_profile.py', lambda node, names: ast.unparse(node.func) == 'prove' and
                            'owner_switch_literals' in names)
        # Only the plain path reads these (data_buffer_profile.prove), and no function-literal report is a
        # frame-thunks one.
        for name in ('dma_fills', 'store_bound_premises', 'frame_thunks'):
            del replayed[name]
        self.assertEqual(set(issued), set(replayed))
        # The same value under the name each function gives it.
        for name, here, there in (('index', 'inert_spin.index_snapshot(root)', 'index'),
                                  ('switch_relocations', 'switch_relocations', 'switches'),
                                  ('readonly_initializer', 'readonly_binding or None', 'binding or None'),
                                  ('owner_switch_literals', 'True', 'owner_switch_literals')):
            with self.subTest(name=name):
                self.assertEqual((issued.pop(name), replayed.pop(name)), (here, there))
        self.assertEqual(issued, replayed)
        self.assertEqual(set(issued), {'premises', 'fresh_blocks', 'call_via_premises', 'watch_bounds', 'root'})

    def test_the_owner_switch_retry_takes_literals_only_from_the_relink(self):
        manifest = dict(calls=[], switch=dict(bound=2), data=[])
        retries = lambda **change: owner_switch.retries(**dict(
            dict(manifest=manifest, args=type('Args', (), dict(switch_data_profile=None))(),
                 calls={0x08000210: 0x08000400}, data_relocations={0: ('data_02000000', 0x02000000)},
                 function_relocations=LITERALS, thumb=True, matches_rom=True), **change))
        self.assertFalse(retries())
        self.assertTrue(retries(function_literals=True))
        self.assertFalse(retries(function_literals=1))
        with patch.object(owner_literals.POLICY, 'enabled', False):
            self.assertFalse(retries(function_literals=True))
        # Everything else the retry requires still holds with the opt-in.
        for name, change in (('bytes differ from the ROM', dict(matches_rom=False)), ('no calls', dict(calls={})),
                             ('preloaded', dict(manifest=dict(manifest, switch=dict(preload=1))))):
            with self.subTest(name=name):
                self.assertFalse(retries(function_literals=True, **change))


class Assembled(unittest.TestCase):
    """OwnerSwitch on assembled owners (test_owner_switch_buffers' fixture)."""

    setUp = switch_tests.OwnerSwitchTests.setUp
    fixture = switch_tests.OwnerSwitchTests.fixture
    plain = switch_tests.OwnerSwitchTests.plain
    refinement = switch_tests.OwnerSwitchTests.refinement
    linked = switch_tests.OwnerSwitchTests.linked

    def literal_proof(self, f, **options):
        options = dict(dict(stack_arguments=True, loop_replay=True, bios_wrappers=True,
                            copy_helper_index=f['index'], switch_callee_index=f['index']), **options)
        return match.FunctionBufferCallProof(f['rom'], f['mapping'], **options)

    def walk(self, f, proof, function_literals):
        calls, words = self.linked(f)
        owner_switch.walk(proof, f['data'], switch_tests.A, calls, words, function_literals=function_literals)
        return proof

    def test_the_function_literal_proof_hosts_the_owner_only_with_the_opt_in(self):
        f = self.fixture()
        proof = self.walk(f, self.literal_proof(f), True)
        record = proof.owner_switch.evidence()
        self.assertEqual(record[owner_literals.HOST_KEY], dict(policy=owner_literals.NAME, proof=owner_literals.HOST))
        line, = [line for line in proof.owner_switch.lines() if line.startswith(owner_switch.LINE)]
        self.assertTrue(line.endswith('; ' + owner_literals.RULE), line)
        # The same owner on the plain proof: no host, and its line and fingerprint stay those of kit main.
        plain = self.walk(f, self.plain(f), False)
        self.assertNotIn(owner_literals.HOST_KEY, plain.owner_switch.evidence())
        self.assertNotIn(owner_literals.RULE, '\n'.join(plain.owner_switch.lines()))
        self.assertEqual(plain.owner_switch.evidence(), self.walk(f, self.plain(f), True).owner_switch.evidence())
        self.assertNotEqual(proof.fingerprint(), plain.fingerprint())
        for name, build, opt_in in (('no opt-in', lambda: self.literal_proof(f), False),
                                    ('a truthy opt-in', lambda: self.literal_proof(f), 1),
                                    ('no switch callees',
                                     lambda: self.literal_proof(f, switch_callee_index=None), True)):
            with self.subTest(name=name), self.assertRaisesRegex(
                    ValueError, 'owner switch requires the default plain stack-argument buffer proof'):
                self.walk(f, build(), opt_in)
        with patch.object(owner_literals.POLICY, 'enabled', False), self.assertRaisesRegex(
                ValueError, 'owner switch requires the default plain stack-argument buffer proof'):
            self.walk(f, self.literal_proof(f), True)

    def test_a_tampered_host_record_refuses_its_line(self):
        f = self.fixture()
        proof = self.walk(f, self.literal_proof(f), True)
        record = proof.owner_switch.evidence()
        for name, value in (('another policy', dict(policy='other-v1', proof=owner_literals.HOST)),
                            ('another proof', dict(policy=owner_literals.NAME, proof='plain')), ('not a record', True)):
            with self.subTest(host=name):
                record[owner_literals.HOST_KEY] = value
                with self.assertRaisesRegex(ValueError, 'owner switch host record differs'):
                    proof.owner_switch.lines()

    def test_the_plain_only_rules_stay_on_the_plain_proof(self):
        # The R2/R3 exit-scratch projection binds only the plain proof's owner.
        f = self.fixture()
        proof = self.walk(f, self.literal_proof(f), True)
        self.assertIsNone(getattr(proof, '_return_root', None))
        plain = self.walk(f, self.plain(f), False)
        self.assertIsNotNone(getattr(plain, '_return_root', None))


class AssembledArms(unittest.TestCase):
    """Several tables, the far default arm and far jumps on the function-literal host, as on the plain proof."""

    setUp = tables_tests.AssembledTablesTests.setUp
    fixture = tables_tests.AssembledTablesTests.fixture
    plain = tables_tests.AssembledTablesTests.plain
    linked = tables_tests.AssembledTablesTests.linked
    literal_proof = Assembled.literal_proof
    walk = Assembled.walk

    def hosted(self, body):
        """(record, line) on the function-literal host, equal to the plain proof's but for the host."""
        f = self.fixture(body=body)
        proof, plain = self.walk(f, self.literal_proof(f), True), self.walk(f, self.plain(f), False)
        record, line = proof.owner_switch.evidence(), proof.owner_switch.lines()[0]
        self.assertEqual(record, dict(plain.owner_switch.evidence(), **{
            owner_literals.HOST_KEY: dict(policy=owner_literals.NAME, proof=owner_literals.HOST)}))
        self.assertEqual(line, plain.owner_switch.lines()[0] + '; ' + owner_literals.RULE)
        return record, line

    def test_several_tables(self):
        record, line = self.hosted(tables_tests.caller())
        self.assertEqual(record['policy'], owner_switch.TABLES_NAME)
        self.assertEqual([table['switch']['bound'] for table in record['tables']], [2, 1])
        self.assertTrue(line.endswith('; no local BL; ' + owner_literals.RULE), line)

    def test_the_far_default_arm(self):
        record, _ = self.hosted(far_tests.caller(
            guard='cmp r0, #2\nbls dispatch\nbl default\n', case0='movs r0, #1\nb tail',
            case1='movs r0, #2\nb tail', case2='movs r0, #3\nb tail'))
        self.assertEqual(record['far_default']['policy'], owner_switch.FAR_DEFAULT_NAME)
        self.assertNotIn('far_jumps', record)

    def test_far_jumps(self):
        record, _ = self.hosted(far_tests.caller())
        self.assertEqual(len(record['far_jumps']['edges']), 3)
        record, _ = self.hosted(tables_tests.caller(arm1='bl done'))
        self.assertEqual((record['policy'], len(record['far_jumps']['edges'])), (owner_switch.TABLES_NAME, 1))


@unittest.skipUnless(data_calls.tools_present(), 'fixed compiler and ARM tools required')
class Native(unittest.TestCase):
    """match.py's default path on compiled owners: issuance, --check-report, replay, forgeries, refusals."""

    DECLARATIONS = ('extern void func_08000400(u16 value, u16 *out);\n'
                    'extern void func_08000500(void (*hook)(void));\n'
                    'extern void func_08000600(void);\n')
    CALLEES = [('func_08000400', base.STORES), ('func_08000500', 'bx lr'), ('func_08000600', 'bx lr')]
    # A buffer call, a function literal handed to a callee, a typed store and the owner's own table.
    OWNER = base.HEADER + DECLARATIONS + """u32 func_08000200(u32 value, u32 phase)
{
    u16 buffer[4];

    func_08000400(value, buffer);
    func_08000500(func_08000600);
    data_02000000[0] = buffer[3];
    switch (phase) {
    case 0:
        return buffer[1];
    case 1:
        return 7;
    case 2:
        return buffer[2] + 1;
    case 3:
        return value + 3;
    case 4:
        return 9;
    }
    return buffer[0];
}
"""
    SOURCES = {
        'owner': OWNER,
        # The same owner dividing by constants: the division leaf retry relinks it the same way.
        'division': OWNER.replace('return value + 3;', 'return value / 10;').replace('return 9;',
                                                                                     'return value / 3;'),
        # A second guarded table of its own.
        'tables': OWNER.replace('    return buffer[0];\n', """    switch (value) {
    case 0:
        return buffer[1] + 5;
    case 1:
        data_02000000[1] = 3;
        return 11;
    case 2:
        return buffer[2] + 7;
    case 3:
        data_02000000[2] = 4;
        return 12;
    case 4:
        return phase + 9;
    case 5:
        return 21;
    }
    return buffer[0];
"""),
        # A pinned call thunk called by its address name, which no undefined `_call_via_rN` name shows.
        'thunk by address': OWNER.replace('extern void func_08000600(void);\n', 'extern void func_08000600(void);\n'
                                          'extern void func_08142250(void);\n').replace(
            'return 7;', 'func_08142250();\n        return 7;'),
        # A call through a typed table of function pointers beside the literal and the table.
        'thunk': OWNER.replace('extern void func_08000600(void);\n', 'extern void func_08000600(void);\n'
                               'extern void (*const data_02000010[])(u32 value);\n').replace(
            'return 9;', 'data_02000010[0](value);\n        return 9;'),
        # A local no call receives, whose address is left in a scratch register at a return: the exit-scratch
        # projection stays on the plain proof.
        'exit scratch': OWNER.replace('    func_08000400(value, buffer);\n',
                                      '    buffer[0] = buffer[1] = buffer[2] = buffer[3] = value;\n'),
        # No local at all.
        'no buffer': base.HEADER + DECLARATIONS + """u32 func_08000200(u32 value, u32 phase)
{
    func_08000500(func_08000600);
    data_02000000[0] = value;
    switch (phase) {
    case 0:
        return value + 1;
    case 1:
        return 7;
    case 2:
        return value + 2;
    case 3:
        return value + 3;
    case 4:
        return 9;
    }
    return 0;
}
""",
        # No typed object.
        'untyped': OWNER.replace('    data_02000000[0] = buffer[3];\n', ''),
    }

    # Owners that need another place for their callees or a `.rodata` of their own: (source, callees, base.build's
    # options).
    TABLE = 0x08001000
    PLACED = {
        # So large that agbcc reaches the switch default with a far BL (test_owner_switch_far_default's owner).
        'far arm': ((far_default_tests.FAR_SWITCH % dict(
            parameters='', before='\n    func_08004100(func_08004200);\n')).replace(
                'u32 func_08000200(', 'extern void func_08004100(void (*hook)(void));\n'
                'extern void func_08004200(void);\nu32 func_08000200('),
            [('func_08004000', base.STORES), ('func_08004100', 'bx lr'), ('func_08004200', 'bx lr')],
            dict(at=far_default_tests.FAR_CALLEE)),
        # A local whose initialiser agbcc keeps in `.rodata` and copies inline.
        'read-only': (base.HEADER + DECLARATIONS.replace('u16 value, u16 *out', 'u32 value, u32 *out')
                      + """u32 func_08000200(u32 value, u32 phase)
{
    u32 words[2] = {0x00010002, 0x00030004};

    func_08000400(value, words);
    func_08000500(func_08000600);
    data_02000000[0] = words[1];
    switch (phase) {
    case 0:
        return words[0];
    case 1:
        return 7;
    case 2:
        return words[1] + 1;
    case 3:
        return value + 3;
    case 4:
        return 9;
    }
    return 0;
}
""", [('func_08000400', 'str r0, [r1]\nstr r0, [r1, #4]\nbx lr')] + CALLEES[1:], dict(table=TABLE)),
    }

    @classmethod
    def setUpClass(cls):
        cls.runtime = base.approved_rom()
        if cls.runtime is None:
            raise unittest.SkipTest('FFTA_ROM must reference the approved ROM')
        scratch = Path(os.environ.get('FFTA_TEST_SCRATCH', ROOT / 'build'))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix='owner_switch_literals_', dir=scratch)
        objects = dict(data_calls.OBJECTS, data_02000010='0x02000010')
        cls.roots = {name: base.build(Path(cls.temporary.name) / name.replace(' ', '_'), source, cls.CALLEES,
                                      objects=objects, runtime=cls.runtime)
                     for name, source in cls.SOURCES.items()}
        cls.roots.update({name: base.build(Path(cls.temporary.name) / name.replace(' ', '_'), source, callees,
                                           runtime=cls.runtime, **options)
                          for name, (source, callees, options) in cls.PLACED.items()})
        cls.runs = {name: base.run(root) for name, root in cls.roots.items()}

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def replays(self, name, report):
        root = self.roots[name]
        with patch.dict(os.environ, FFTA_ROM=str(root / 'baserom.bin')):
            return evidence.report_matches(report, str(root), base.A)

    def admitted(self, name):
        code, output, report = self.runs[name]
        self.assertEqual(code, 0, output)
        self.assertIn('verdict MATCH - byte identical', output)
        self.assertEqual(data_calls.verification(report), data_buffer.FUNCTION_SCHEMA)
        lines = report.splitlines()
        line, = [line for line in lines if line.startswith(owner_switch.LINE + ':')]
        self.assertTrue(line.endswith('; ' + owner_literals.RULE), line)
        manifest, = [line for line in lines if line.startswith(data_buffer.MANIFEST_FIELD)]
        self.assertIn(KEY, manifest)
        self.assertTrue(self.replays(name, report))
        code, output, _ = base.run(self.roots[name], '--check-report', '--no-write')
        self.assertEqual(code, 0, output)
        self.assertIn('identical to the saved docs/match/08000200.md', output)
        return report

    def test_the_owner_matches_on_the_function_literal_schema_with_its_host(self):
        report = self.admitted('owner')
        self.assertFalse(any(line.startswith(leaf.DIVISION_LINE) for line in report.splitlines()))

    def test_the_division_leaf_retry_relinks_the_same_way(self):
        report = self.admitted('division')
        lines = [line[len(leaf.DIVISION_LINE):] for line in report.splitlines() if line.startswith(leaf.DIVISION_LINE)]
        self.assertTrue(lines[0].startswith(f'`{leaf.DIVISION_SUMMARY_SCHEMA}` '), lines)
        self.assertEqual([line.split(': ', 1)[1].split(' (', 1)[0] for line in lines[1:]],
                         ['divisor 10', 'divisor 3'])

    def test_forged_reports_fail(self):
        report = self.admitted('owner')
        lines = report.splitlines()
        line, = [line for line in lines if line.startswith(owner_switch.LINE + ':')]
        manifest, = [line for line in lines if line.startswith(data_buffer.MANIFEST_FIELD)]
        summary = data_buffer.CALLS_FIELD + data_buffer.SUMMARIES[data_buffer.FUNCTION_SCHEMA]
        for name, forged in (
                ('key removed, digests kept', report.replace(',' + KEY, '').replace(KEY + ',', '')),
                ('key renamed', report.replace(KEY, KEY.replace(owner_literals.NAME, 'other-v1'))),
                ('host clause removed', report.replace(line, line[:-len('; ' + owner_literals.RULE)])),
                ('owner switch line removed', report.replace(line + '\n', '')),
                ('plain schema claimed', report.replace(f'`{data_buffer.FUNCTION_SCHEMA}`', f'`{data_buffer.SCHEMA}`')
                 .replace(summary, data_buffer.CALLS_FIELD + data_buffer.SUMMARIES[data_buffer.SCHEMA]))):
            with self.subTest(forgery=name):
                self.assertNotEqual(forged, report)
                self.assertFalse(self.replays('owner', forged))
        self.assertIn(KEY, manifest)

    def remanifest(self, name, report, change):
        """The report with its manifest changed and its proof digest made to fit."""
        root, lines = self.roots[name], report.splitlines()
        line, = [line for line in lines if line.startswith(data_buffer.MANIFEST_FIELD)]
        manifest = json.loads(line[len(data_buffer.MANIFEST_FIELD):].strip('`'))
        change(manifest)

        def field(prefix):
            value, = [item[len(prefix):].strip('`') for item in lines if item.startswith(prefix)]
            return value

        digest = data_buffer.fingerprint(
            data_buffer.FUNCTION_SCHEMA, base.A, bytes.fromhex(field('* compiled : ')), manifest,
            evidence.source_fingerprint(root, base.A), evidence.mapping_snapshot(root), evidence.data_snapshot(root),
            field('* buffer proof SHA-256: '))
        return report.replace(line, f'{data_buffer.MANIFEST_FIELD}`{data_buffer.manifest_text(manifest)}`').replace(
            field(data_buffer.PROOF_FIELD), digest)

    def test_a_forged_key_with_a_fitting_digest_meets_the_strict_link(self):
        report = self.admitted('owner')
        real, seen = data_buffer.verify_source, []

        def watched(*args, **kwargs):
            try:
                result = real(*args, **kwargs)
            except ValueError as error:
                seen.append((kwargs['owner_switch_literals'], str(error)))
                raise
            seen.append((kwargs['owner_switch_literals'], None))
            return result

        key = owner_literals.MANIFEST_KEY
        with patch.object(data_buffer, 'verify_source', watched):
            # The control: the helper's digest fits, so an unchanged manifest gives back the report, which replays.
            self.assertEqual(self.remanifest('owner', report, lambda manifest: None), report)
            self.assertTrue(self.replays('owner', report))
            self.assertEqual(seen.pop(), (True, None))
            for name, change in (('dropped', lambda manifest: manifest.pop(key)),
                                 ('another rule', lambda manifest: manifest.update({key: 'other-v1'})),
                                 ('true', lambda manifest: manifest.update({key: True}))):
                with self.subTest(key=name):
                    self.assertFalse(self.replays('owner', self.remanifest('owner', report, change)))
                    self.assertEqual(seen.pop(), (False, LINK))
        self.assertEqual(seen, [])

    def test_several_tables_match_on_the_function_literal_schema(self):
        line, = [line for line in self.admitted('tables').splitlines() if line.startswith(owner_switch.LINE + ':')]
        self.assertIn(f'`{owner_switch.TABLES_NAME}` 0x08000200: 2 tables (', line)

    def test_a_far_default_arm_matches_on_the_function_literal_schema(self):
        report = self.admitted('far arm')
        line, = [line for line in report.splitlines() if line.startswith(owner_switch.LINE + ':')]
        self.assertIn(f'far default arm ({owner_switch.FAR_DEFAULT_NAME})', line)
        # The arm is the far default rule's alone: with that rule off the report is not reproduced.
        with patch.object(owner_switch.FAR_DEFAULT, 'enabled', False):
            self.assertFalse(self.replays('far arm', report))

    def test_a_read_only_initialiser_stays_bound_beside_literals_and_a_table(self):
        import readonly_initializer_profile as readonly
        report = self.admitted('read-only')
        line, = [line for line in report.splitlines() if line.startswith(readonly.LINE)]
        self.assertIn(f'`.rodata` 8 bytes at 0x{self.TABLE:08X}', line)
        # The ROM's own words are what it binds: one changed bit in either refuses, issued or replayed.
        rom = self.roots['read-only'] / 'baserom.bin'
        original = rom.read_bytes()
        self.addCleanup(rom.write_bytes, original)
        for offset in (0, 7):
            with self.subTest(offset=offset):
                changed = bytearray(original)
                changed[self.TABLE - match.ROM_BASE + offset] ^= 1
                rom.write_bytes(bytes(changed))
                self.assertFalse(self.replays('read-only', report))
                code, output = base.cli(self.roots['read-only'])
                self.assertNotEqual(code, 0, output)
        rom.write_bytes(original)
        self.assertTrue(self.replays('read-only', report))

    def test_an_owner_whose_bytes_differ_says_so(self):
        root = base.build(Path(self.temporary.name) / 'bytes_differ', self.OWNER, self.CALLEES,
                          objects=dict(data_calls.OBJECTS, data_02000010='0x02000010'), runtime=self.runtime)
        source = root / 'src/08000200.c'
        source.write_text(source.read_text().replace('return 9;', 'return 10;'))
        code, output, report = base.run(root)
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertIn(LINK + SUFFIX + owner_literals.BYTES_REFUSAL, output)

    def test_a_thunk_called_by_address_reports_the_strict_refusal_once(self):
        code, output, report = self.runs['thunk by address']
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertEqual(output.count(LINK), 1, output)
        self.assertNotIn(SUFFIX, output)

    def test_every_replay_that_does_not_know_the_rule_fails_closed(self):
        report = self.admitted('owner')
        # A replay that ignores the key relinks strictly; a kit without the rule (link term, proof or policy)
        # cannot relink the owner at all.
        for name, target, attribute, value in (
                ('the key ignored', owner_literals, 'replays', lambda schema, manifest: False),
                ('no relink term', owner_literals, 'link_admits', lambda enabled, literals: False),
                ('no function-literal host', owner_literals, 'hosts', lambda proof, enabled: False),
                ('the policy off', owner_literals.POLICY, 'enabled', False)):
            with self.subTest(replay=name), patch.object(target, attribute, value):
                self.assertFalse(self.replays('owner', report))
        self.assertTrue(self.replays('owner', report))
        # The replay's own relink, asked without the opt-in, refuses the owner as the strict link does.
        root = self.roots['owner']
        rom = (root / 'baserom.bin').read_bytes()
        mapping, objects = evidence.mapping_snapshot(root), evidence.data_snapshot(root)
        digest = evidence.source_fingerprint(root, base.A)
        data = bytes.fromhex(report.split('* compiled : `', 1)[1].split('`', 1)[0])
        with patch.dict(os.environ, FFTA_ROM=str(root / 'baserom.bin')):
            with self.assertRaisesRegex(ValueError, f'^{LINK}$'):
                data_buffer.verify_source(root, base.A, data, rom, mapping, objects, digest)
            self.assertEqual(data_buffer.verify_source(root, base.A, data, rom, mapping, objects, digest,
                                                       owner_switch_literals=True)[2], data_buffer.FUNCTION_SCHEMA)

    def test_without_the_policy_the_strict_refusal_returns_exactly(self):
        for name in ('owner', 'division'):
            with self.subTest(owner=name), patch.object(owner_literals.POLICY, 'enabled', False):
                code, output = base.cli(self.roots[name])
                expected = LINK if name == 'owner' else \
                    f'division evidence excludes literal, switch and thunk combinations{leaf.DIVISION_RETRY}{LINK}'
                self.assertEqual(code, f'compile failed:\n{expected}')

    def test_the_closed_switch_walk_is_never_tried_for_the_relinked_owner(self):
        def refuse(*args, **kwargs):
            raise AssertionError('verify_switches ran for a relinked literal owner')
        with patch.object(match, 'verify_switches', refuse):
            code, output = base.cli(self.roots['owner'])
        self.assertIn(code, (None, 0), output)
        self.assertIn('verdict MATCH - byte identical', output)

    def test_a_relinked_owner_reaching_another_schema_refuses(self):
        real = data_buffer.prove

        def plain_schema(*args, **kwargs):
            instructions, proof, _, manifest = real(*args, **kwargs)
            return instructions, proof, data_buffer.SCHEMA, manifest

        def keyless(*args, **kwargs):
            instructions, proof, schema, manifest = real(*args, **kwargs)
            return instructions, proof, schema, {key: value for key, value in manifest.items()
                                                 if key != owner_literals.MANIFEST_KEY}
        for name, replacement in (('plain schema', plain_schema), ('no key', keyless)):
            with self.subTest(forced=name), patch.object(data_buffer, 'prove', replacement):
                code, output = base.cli(self.roots['owner'])
                self.assertEqual(code, f'compile failed:\n{LINK}{SUFFIX}{owner_literals.SCHEMA_REFUSAL}')

    def test_a_thunk_beside_the_literals_keeps_kit_main_s_refusal(self):
        code, output, report = self.runs['thunk']
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        # Refused before the switch clause; Rule's thunk case pins the relink's own thunk condition.
        self.assertIn('function-address evidence does not support runtime call thunks', output)
        self.assertNotIn(SUFFIX, output)
        with patch.object(owner_literals.POLICY, 'enabled', False):
            strict, _ = base.cli(self.roots['thunk'])
        self.assertEqual(base.cli(self.roots['thunk'])[0], strict)

    def test_an_owner_without_a_buffer_call_refuses_after_the_strict_text(self):
        code, output, report = self.runs['no buffer']
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertIn(f'compile failed:\n{LINK}{SUFFIX}data-buffer evidence requires an inspected buffer call\n',
                      output)

    def test_an_exit_scratch_owner_refuses_after_the_strict_text(self):
        code, output, report = self.runs['exit scratch']
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertIn(f'compile failed:\n{LINK}{SUFFIX}local stack pointer escapes through a return register\n',
                      output)

    def test_an_owner_without_a_typed_object_refuses_after_the_strict_text(self):
        code, output, report = self.runs['untyped']
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertIn(f'compile failed:\n{LINK}{SUFFIX}data-buffer evidence requires typed named object relocations\n',
                      output)

    def test_the_opt_in_without_a_table_refuses(self):
        # A function-literal owner without a table (test_division_function_literal_host's typed owner), replayed
        # as if its report stated the rule.
        source = base.HEADER + self.DECLARATIONS + """u32 func_08000200(u32 value)
{
    u16 buffer[4];

    func_08000400(value, buffer);
    func_08000500(func_08000600);
    data_02000000[0] = buffer[3];
    return buffer[0];
}
"""
        root = base.build(Path(self.temporary.name) / 'no_table', source, self.CALLEES, runtime=self.runtime)
        code, output, report = base.run(root)
        self.assertEqual(code, 0, output)
        self.assertEqual(data_calls.verification(report), data_buffer.FUNCTION_SCHEMA)
        self.assertNotIn(KEY, report)
        rom = (root / 'baserom.bin').read_bytes()
        data = bytes.fromhex(report.split('* compiled : `', 1)[1].split('`', 1)[0])
        with patch.dict(os.environ, FFTA_ROM=str(root / 'baserom.bin')), \
                self.assertRaisesRegex(ValueError, owner_literals.TABLE_REFUSAL):
            data_buffer.verify_source(root, base.A, data, rom, evidence.mapping_snapshot(root),
                                      evidence.data_snapshot(root), evidence.source_fingerprint(root, base.A),
                                      owner_switch_literals=True)


if __name__ == '__main__':
    unittest.main()
