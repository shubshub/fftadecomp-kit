"""Numeric hardware words beside an authenticated owner switch (data_buffer_profile.OWNER_SWITCH_HARDWARE).

The typed-data buffer proof classifies a reached untyped literal in [0x04000000,0x08000000) as a
number (the owner rule's numeric hardware class) over the exact complete owner graph.  That graph
used to have no table at all, so an owner switch beside such a word refused with `numeric hardware
words require the exact complete owner graph`.  The graph may now carry exactly the owner switch's
own table words and far-default arms or far jumps, as that switch authenticated them.  Its table
words are never numbers: each is relocated into the owner (so never in the window), and the pointer
is dropped from the classified words only when its dispatch is its only load; any other PC load of a
table word (an entry, the pointer, or a copy of either) keeps it classified, where its ROM value
refuses as an untyped word.
"""
import copy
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
import data_buffer_profile as data_buffer
import owner_switch_buffer_profile as owner_switch
from bios_cpuset_fill_profile import ADDRESS as CPUSET
# Modules, not their classes: importing a TestCase class would make it run here again.
import test_data_buffer_calls as data_calls
import test_owner_switch_buffers as switch_tests
import test_owner_switch_frame as frame_tests

A = switch_tests.A
VRAM = 0x06001000
GRAPH = 'numeric hardware words require the exact complete owner graph'
OWNER = "numeric hardware words beside an owner switch require that owner's completed switch"
CONTROL = 0x05000040  # bit 24 set: shaped as a CpuSet fill control, in the window
UNTYPED = 'data-buffer address literals require exact typed object/function coverage'
FAR = 'bls dispatch\nbl default'


class Assembled(unittest.TestCase):
    """The rule on assembled owners: switch_tests.OwnerSwitchTests' fixture, proved in process."""

    setUp = frame_tests.Assembled.setUp
    fixture = switch_tests.OwnerSwitchTests.fixture
    plain = switch_tests.OwnerSwitchTests.plain
    refinement = switch_tests.OwnerSwitchTests.refinement
    linked = switch_tests.OwnerSwitchTests.linked

    def owner(self, *, case1='movs r0, #1\nldr r2, object\nstrh r0, [r2]\nldr r3, vram\nstrh r0, [r3]',
              words=f'object: .word 0x02000000\nvram: .word 0x{VRAM:08X}\n', **change):
        """The fixture with case1 storing through a typed object word and through a VRAM number."""
        f = self.fixture(case1=case1, extra='.balign 4, 0\n' + words, **change)
        offset = next(o for o in range(0, len(f['data']), 4) if f['data'][o:o + 4] == bytes.fromhex('00000002'))
        return f, b'{"data_02000000": "0x02000000"}', {offset: ('data_02000000', 0x02000000)}

    def proved(self, f, objects, literals, switch_relocations=None, calls=None):
        if calls is None or switch_relocations is None:
            linked_calls, words = self.linked(f)
            calls = linked_calls if calls is None else calls
            switch_relocations = words if switch_relocations is None else switch_relocations
        return data_buffer.prove(f['data'], A, f['rom'], f['mapping'], objects, calls, literals, index=f['index'],
                                 switch_relocations=switch_relocations)

    def walked(self, f):
        """(owner switch, numeric_hardware's arguments) after the owner switch walk, as prove calls it."""
        calls, words = self.linked(f)
        proof = self.plain(f)
        instructions = owner_switch.walk(proof, f['data'], A, calls, words)
        reached = data_buffer.reached_words(f['data'], A, instructions)
        remaining = {offset for offset, (value, _) in reached.items()
                     if data_buffer.HARDWARE_WINDOW[0] <= value < data_buffer.HARDWARE_WINDOW[1]}
        return proof.owner_switch, dict(data=f['data'], address=A, mapping=f['mapping'], instructions=instructions,
                                        calls=calls, words=reached, remaining=remaining)

    @staticmethod
    def forged(owner, **fields):
        """A copy of this owner's completed owner switch with its table words or branches replaced."""
        forged = copy.copy(owner)
        forged.key = (*owner.key[:3], fields.get('words', owner.key[3]))
        forged.branches = fields.get('branches', owner.branches)
        forged.far_jumps = fields.get('far_jumps', owner.far_jumps)
        return forged

    def offset(self, f, value):
        """The one word offset of the owner whose ROM word is value."""
        offset, = [o for o in range(0, len(f['data']) - 3, 4) if f['data'][o:o + 4] == value.to_bytes(4, 'little')]
        return offset

    # Admission.

    def test_a_hardware_number_beside_the_owner_switch_is_recorded(self):
        for name, change in (('near guard', {}), ('far default arm', dict(guard=FAR))):
            with self.subTest(guard=name):
                f, objects, literals = self.owner(**change)
                _, proof, schema, manifest = self.proved(f, objects, literals)
                self.assertEqual(schema, data_buffer.SCHEMA)
                self.assertEqual(bool(proof.owner_switch.branches), name == 'far default arm')
                record = manifest['numeric_hardware_words']
                self.assertEqual(record['schema'], 'reached-numeric-hardware-literals-v1')
                vram = self.offset(f, VRAM)
                (load,) = [site - A for site in self.walked(f)[1]['words'][vram][1]]
                # Only the number: the table pointer (read only by the dispatch) is the switch's own word.
                self.assertEqual(record['words'], [[vram, VRAM, [load]]])

    def test_kit_main_refuses_it(self):
        for change in ({}, dict(guard=FAR)):
            f, objects, literals = self.owner(**change)
            with self.subTest(**change), patch.object(data_buffer.OWNER_SWITCH_HARDWARE, 'enabled', False), \
                    self.assertRaisesRegex(ValueError, GRAPH):
                self.proved(f, objects, literals)

    # (a) A table word whose relocation names a hardware-window address.

    def test_a_table_word_relocated_into_the_hardware_window_refuses(self):
        f, objects, literals = self.owner()
        owner, arguments = self.walked(f)
        entry = max(owner.key[3])
        hardware = {offset: (VRAM - A if offset == entry else target) for offset, target in owner.key[3].items()}
        self.assertTrue(data_buffer.HARDWARE_WINDOW[0] <= A + hardware[entry] < data_buffer.HARDWARE_WINDOW[1])
        # The class itself: the graph's table is the ROM's, not one naming the window.
        with self.assertRaisesRegex(ValueError, GRAPH):
            data_buffer.numeric_hardware(**arguments, owner_switch=self.forged(owner, words=hardware))
        # The link: the owner switch authenticates its relocations against the ROM's table.
        with self.assertRaisesRegex(ValueError, 'owner switch differs from its linked relocations'):
            self.proved(f, objects, literals, switch_relocations=hardware)
        # The ROM: a table entry holding a window address is no guarded table at all.
        rom, objects, literals = self.owner(table=f'case0, 0x{VRAM:08X}, case2')
        with self.assertRaisesRegex(ValueError, 'owner switch requires one guarded table'):
            self.proved(rom, objects, literals, switch_relocations=owner.key[3], calls=self.linked(f)[0])

    # (b) The table pointer PC-loaded somewhere other than its dispatch.

    def test_a_table_pointer_also_loaded_elsewhere_stays_untyped(self):
        f, objects, literals = self.owner(loads='ldr r3, pointer\n')
        calls, words = self.linked(f)
        pointer = owner_switch.OwnerSwitch(self.plain(f), f['data'], A, calls, words).record['switch']['literal']
        self.assertIn(VRAM, [value for value, _ in data_buffer.reached_words(
            f['data'], A, self.walked(f)[1]['instructions']).values()])
        # The number is classified; the pointer is not, and its ROM value names the owner's table.
        with self.assertRaisesRegex(ValueError, f'{UNTYPED}: untyped word 0x{A + pointer:08X} = '
                                                f'0x{A + words[pointer]:08X}$'):
            self.proved(f, objects, literals)

    # (c) A forged table that differs from the authenticated one by one word.

    def test_a_table_that_differs_by_one_word_refuses(self):
        f, objects, literals = self.owner()
        owner, arguments = self.walked(f)
        words = owner.key[3]
        pointer = owner.record['switch']['literal']
        first, second = sorted(offset for offset in words if offset != pointer)[:2]
        vram = self.offset(f, VRAM)
        self.assertEqual(data_buffer.numeric_hardware(**arguments, owner_switch=owner)[0][:2], [vram, VRAM])
        for name, forged in (
                ('entry retargeted', {**words, first: words[second]}),
                ('pointer retargeted', {**words, pointer: words[first]}),
                ('entry dropped', {offset: target for offset, target in words.items() if offset != second}),
                ('word added', {**words, vram: 0}),
                ('no table', {})):
            with self.subTest(forged=name), self.assertRaisesRegex(ValueError, GRAPH):
                data_buffer.numeric_hardware(**arguments, owner_switch=self.forged(owner, words=forged))

    def test_the_far_default_arms_are_the_authenticated_ones(self):
        near, near_arguments = self.walked(self.owner()[0])
        far, far_arguments = self.walked(self.owner(guard=FAR)[0])
        (site, target), = far.branches.items()
        self.assertEqual(near.branches, {})
        for name, owner, arguments, branches in (
                ('arm the graph lacks', near, near_arguments, {site: target}),
                ('arm dropped', far, far_arguments, {}),
                ('arm retargeted', far, far_arguments, {site: target + 2})):
            with self.subTest(forged=name), self.assertRaisesRegex(ValueError, GRAPH):
                data_buffer.numeric_hardware(**arguments, owner_switch=self.forged(owner, branches=branches))
        # The owner switch's own expectation wins over a frame's (prove never passes both).
        self.assertTrue(data_buffer.numeric_hardware(**far_arguments, branches_expected={}, owner_switch=far))

    # Far jumps: same-owner BLs of the cases, which the switch records apart from far default arms.

    FAR_CASES = dict(case0='mov r0, sp\nbl callee\nbl done',
                     case2='ldr r3, vram\nstrh r0, [r3, #2]\nadd r0, sp, #4\nbl callee\nbl default')

    def test_a_hardware_number_beside_far_jumps_is_recorded(self):
        f, objects, literals = self.owner(**self.FAR_CASES)
        _, proof, schema, manifest = self.proved(f, objects, literals)
        self.assertEqual(schema, data_buffer.SCHEMA)
        self.assertEqual(proof.owner_switch.branches, {})
        self.assertEqual(len(proof.owner_switch.far_jumps), 2)
        self.assertEqual(len(set(proof.owner_switch.far_jumps.values())), 2)
        vram = self.offset(f, VRAM)
        loads = [site - A for site in self.walked(f)[1]['words'][vram][1]]
        self.assertEqual(len(loads), 2)
        self.assertEqual(manifest['numeric_hardware_words']['words'], [[vram, VRAM, loads]])
        for policy in (data_buffer.FAR_JUMP_HARDWARE, data_buffer.OWNER_SWITCH_HARDWARE):
            with self.subTest(off=type(policy).__name__), patch.object(policy, 'enabled', False), \
                    self.assertRaisesRegex(ValueError, GRAPH):
                self.proved(f, objects, literals)

    def test_the_far_jumps_are_the_recorded_ones(self):
        far, arguments = self.walked(self.owner(**self.FAR_CASES)[0])
        near, near_arguments = self.walked(self.owner()[0])
        self.assertTrue(data_buffer.numeric_hardware(**arguments, owner_switch=far))
        (first, target), (second, other) = sorted(far.far_jumps.items())
        call = next(site for site in arguments['calls'])
        for name, jumps in (('none', {}), ('one missing', {first: target}), ('the other missing', {second: other}),
                            ('retargeted', {first: target + 2, second: other}),
                            ('targets swapped', {first: other, second: target}),
                            ('a call added', {**far.far_jumps, call: arguments['calls'][call]}),
                            ('site moved', {first + 2: target, second: other})):
            with self.subTest(forged=name), self.assertRaisesRegex(ValueError, GRAPH):
                data_buffer.numeric_hardware(**arguments, owner_switch=self.forged(far, far_jumps=jumps))
        with self.assertRaisesRegex(ValueError, GRAPH):
            data_buffer.numeric_hardware(**near_arguments, owner_switch=self.forged(near, far_jumps=far.far_jumps))
        # A frame's expected BLs are never a switch's, and the switch's are never an owner's without one.
        with self.assertRaisesRegex(ValueError, GRAPH):
            data_buffer.numeric_hardware(**arguments, branches_expected=dict(far.far_jumps),
                                         owner_switch=self.forged(far, far_jumps={}))

    def test_the_other_word_classes_beside_far_jumps(self):
        # bios_controls and bios_fill_value_words ask for the same graph, so they now run beside far jumps.  Both
        # follow straight code only, so a use behind a far jump is not found.  A far jump to the very next
        # instruction is an edge like straight code to the control class, and it changes no register but LR.
        import types
        import bios_fill_value_words as fill_values
        fill = 0x03FF03FF
        away = 'bl over\nskip: movs r0, #3\nb done\nover: '
        for name, first, second, controls, values in (
                ('straight', '', '', 1, 1), ('the call behind a far jump', '', away, 0, 0),
                ('the store before one', away, '', 1, 0),
                ('the call behind a jump to the next instruction', '', 'bl over\nover: ', 1, 0)):
            f = self.fixture(
                case0='movs r0, #0\nbl done', case2=('beq skip\n' if away in (first, second) else '') + 'movs r0, #2\nbl default',
                case1=f'ldr r0, value\nstr r0, [sp]\n{first}ldr r2, control\nmov r0, sp\n{second}bl child\nmovs r0, #0',
                extra=f'.balign 4, 0\nvalue: .word 0x{fill:08X}\ncontrol: .word 0x{CONTROL:08X}\n')
            switch, arguments = self.walked(f)
            self.assertEqual(len(switch.far_jumps), 3 if first or second else 2)
            calls, words = self.cpuset(arguments['calls']), arguments['words']
            site, = [at for at, target in calls.items() if target == CPUSET]
            # sp+0 of `push {r4, lr}; sub sp, #8`, from the entry SP.
            record = dict(site=site, target=CPUSET, control=[CONTROL, 0xFFFFFFFF ^ CONTROL], source=[-16, 4])
            proof = types.SimpleNamespace(bios_summaries=types.SimpleNamespace(memory={0: record}))
            for classify, value, taken in ((data_buffer.bios_controls, CONTROL, controls), (fill_values.classify, fill, values)):
                offset = self.offset(f, value)
                with self.subTest(name, value=hex(value)):
                    ask = lambda: [row[:2] for row in classify(f['data'], A, f['mapping'], arguments['instructions'], calls,
                                                               words, [offset], proof, owner_switch=switch)]
                    self.assertEqual(ask(), [[offset, value]] * taken)
                    with patch.object(data_buffer.FAR_JUMP_HARDWARE, 'enabled', False):
                        self.assertEqual(ask(), [])

    def test_a_bl_that_is_no_far_jump_still_refuses(self):
        # Refused before any word is classified: LR read after the jump, and a target inside an instruction.
        for name, case, message in (
                ('lr is read', 'bl reader\nb done\nreader: mov r0, lr', 'LR|lr'),
                ('into the middle of a pair', 'bl middle + 2\nb done\nmiddle: bl callee',
                 'structural inventory is not closed')):
            with self.subTest(name), self.assertRaisesRegex(ValueError, message):
                f, objects, literals = self.owner(case0=case)
                self.proved(f, objects, literals)

    def test_an_owner_without_a_switch_keeps_its_own_expected_arms(self):
        # The menu list frame's pinned same-owner BLs (frame.BRANCHES) are this owner's expectation;
        # an owner without a switch never takes the owner switch's.
        import owner_admission_profile as owner
        import owner_graph_profile as graph
        f = self.fixture(body='push {lr}\nldr r3, vram\nstrh r0, [r3]\nbl far\nfar: pop {r1}\nbx r1\n'
                              f'.balign 4, 0\nvram: .word 0x{VRAM:08X}\n')
        instructions, _, branches, calls, words = graph.graph(f['data'], A, owner.refine(f['data'], A, f['mapping']))
        self.assertEqual((len(branches), words), (1, {}))
        reached = data_buffer.reached_words(f['data'], A, list(instructions.values()))
        vram = self.offset(f, VRAM)
        arguments = dict(data=f['data'], address=A, mapping=f['mapping'], instructions=list(instructions.values()),
                         calls=calls, words=reached, remaining={vram})
        self.assertEqual(data_buffer.numeric_hardware(**arguments, branches_expected=dict(branches)),
                         [[vram, VRAM, [site - A for site in reached[vram][1]]]])
        for expected in (None, {}, {site: target + 2 for site, target in branches.items()}):
            with self.subTest(branches_expected=expected), self.assertRaisesRegex(ValueError, GRAPH):
                data_buffer.numeric_hardware(**arguments, branches_expected=expected)

    def test_the_walk_must_cover_every_case_arm(self):
        f, objects, literals = self.owner()
        owner, arguments = self.walked(f)
        vram_load = arguments['words'][self.offset(f, VRAM)][1][0]
        short = [item for item in arguments['instructions'] if item.address != vram_load]
        with self.assertRaisesRegex(ValueError, GRAPH):
            data_buffer.numeric_hardware(**dict(arguments, instructions=short), owner_switch=owner)

    def test_a_cpuset_control_in_a_case_arm_is_no_number(self):
        # The scalar control recognizers run over the switch graph: a window word that a case arm hands to
        # the CpuSet BIOS call as its R2 control is a control, so it stays untyped (and the proof refuses).
        control = 0x05000040
        for name, use, expected in (('the call control', 'bl child', []), ('a store', 'strh r2, [r4]', None)):
            f = self.fixture(case1=f'ldr r2, control\n{use}', extra=f'.balign 4, 0\ncontrol: .word 0x{control:08X}\n')
            owner, arguments = self.walked(f)
            calls = dict(arguments['calls'])
            if use.startswith('bl'):
                # The fixture's `child` stands in for the BIOS entry the recognizer names.
                site, = [site for site, target in calls.items() if target == A + 0x200]
                calls[site] = CPUSET
            with self.subTest(use=name):
                rows = data_buffer.numeric_hardware(**dict(arguments, calls=calls), owner_switch=owner)
                offset = self.offset(f, control)
                self.assertEqual(rows, expected if expected is not None else
                                 [[offset, control, [site - A for site in arguments['words'][offset][1]]]])

    def cpuset(self, calls):
        """The calls with the fixture's `child` standing in for the CpuSet BIOS wrapper."""
        calls = dict(calls)
        site, = [site for site, target in calls.items() if target == A + 0x200]
        calls[site] = CPUSET
        return calls

    def test_a_cpuset_control_that_crosses_the_dispatch_is_labelled_a_number(self):
        # The recognizers follow straight fall-through runs and stop at the guard and the dispatch, so a control
        # loaded before the guard and handed to CpuSet in a case arm is recorded as a number, as in an owner without
        # a table.  That is a label only: the record claims no control role, and the BIOS wrapper summary proves
        # CpuSet's R2 from the register value wherever the frame depends on it.
        import owner_copy_calls as copy_calls
        import owner_admission_profile as owner
        import owner_graph_profile as graph
        for name, loads, case1 in (('held in r2 across the dispatch', 'ldr r2, control\n', 'bl child'),
                                   ('copied from r4 in the arm', 'ldr r4, control\n', 'adds r2, r4, #0\nbl child')):
            with self.subTest(shape=name):
                f = self.fixture(loads=loads, case1=case1, extra=f'.balign 4, 0\ncontrol: .word 0x{CONTROL:08X}\n')
                switch, arguments = self.walked(f)
                offset = self.offset(f, CONTROL)
                (load,) = arguments['words'][offset][1]
                calls = self.cpuset(arguments['calls'])
                instructions, edges, branches, _, _ = graph.graph(f['data'], A, owner.refine(f['data'], A, f['mapping']))
                self.assertTrue(copy_calls.reaches_cpuset_control(instructions, edges, branches, calls, load))
                self.assertEqual(data_buffer.numeric_hardware(**dict(arguments, calls=calls), owner_switch=switch),
                                 [[offset, CONTROL, [load - A]]])

    def test_the_owner_switch_is_this_owners_completed_switch(self):
        f, _, _ = self.owner()
        switch, arguments = self.walked(f)
        self.assertTrue(data_buffer.numeric_hardware(**arguments, owner_switch=switch))
        # Another owner whose table and arms are the same (case 1 differs by one immediate).
        other, _, _ = self.owner(case1='movs r0, #2\nldr r2, object\nstrh r0, [r2]\nldr r3, vram\nstrh r0, [r3]')
        foreign, _ = self.walked(other)
        self.assertEqual((foreign.key[3], foreign.branches), (switch.key[3], switch.branches))
        incomplete = copy.copy(switch)
        incomplete.complete = False
        moved = copy.copy(switch)
        moved.key = (switch.key[0], A + 4, *switch.key[2:])

        class Lookalike:
            key, branches, complete = switch.key, switch.branches, True
        for name, candidate in (('another owner', foreign), ('an incomplete walk', incomplete),
                                ('another address', moved), ('not an owner switch', Lookalike())):
            with self.subTest(owner_switch=name), self.assertRaisesRegex(ValueError, OWNER):
                data_buffer.numeric_hardware(**arguments, owner_switch=candidate)

    def test_a_number_in_the_dispatchs_interposed_pool_is_recorded(self):
        # The table behind the dispatch's own two-word literal pool (interposed_pool_switch): the VRAM number
        # there is classified, the table pointer after the pool is not.
        f = self.fixture(loads='ldr r3, vram\nstrh r4, [r3]\nldr r3, object\nstrh r4, [r3]\n',
                         words=f'object: .word 0x02000000\nvram: .word 0x{VRAM:08X}\n', guard='bls dispatch\nb default')
        import owner_admission_profile as owner
        import owner_graph_profile as graph
        offset = next(o for o in range(0, len(f['data']), 4) if f['data'][o:o + 4] == bytes.fromhex('00000002'))
        objects, literals = b'{"data_02000000": "0x02000000"}', {offset: ('data_02000000', 0x02000000)}
        # The link's calls and table words: those of the closed graph under the pool rule's refinement.
        _, _, _, calls, words = graph.graph(f['data'], A, owner.refine(f['data'], A, f['mapping']))
        instructions, proof, schema, manifest = self.proved(f, objects, literals, switch_relocations=words, calls=calls)
        layout = proof.owner_switch.record['switch']
        self.assertEqual((schema, layout['interposed_words'], 'pool_policy' in layout), (data_buffer.SCHEMA, 2, True))
        vram = self.offset(f, VRAM)
        load, = data_buffer.reached_words(f['data'], A, instructions)[vram][1]
        self.assertEqual(manifest['numeric_hardware_words']['words'], [[vram, VRAM, [load - A]]])
        self.assertNotIn(layout['literal'], [row[0] for row in manifest['numeric_hardware_words']['words']])
        with patch.object(data_buffer.OWNER_SWITCH_HARDWARE, 'enabled', False), self.assertRaisesRegex(ValueError, GRAPH):
            self.proved(f, objects, literals, switch_relocations=words, calls=calls)


# A typed-data owner with buffer calls, and a buffer-free fixed-frame owner, each storing a VRAM number in case 3.
HARDWARE_STORE = 'case 3:\n        *(u16 *)0x06001000 = 7;\n        return 7;'
BUFFER_SWITCH = switch_tests.DATA_SWITCH.replace('case 3:\n        return 7;', HARDWARE_STORE)
FRAME_SWITCH = frame_tests.FRAME_SWITCH.replace('case 3:\n        return 7;', HARDWARE_STORE)


@unittest.skipUnless(data_calls.tools_present(), "fixed compiler and ARM tools required")
class Native(unittest.TestCase):
    """match.py's default path on compiled owners: issuance, --check-report, replay, tampers and kit main."""

    forced = frame_tests.Native.forced
    replays = frame_tests.Native.replays

    @classmethod
    def setUpClass(cls):
        scratch = Path(os.environ.get('FFTA_TEST_SCRATCH', ROOT / 'build'))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix='owner_switch_hardware_', dir=scratch)
        cls.runs = {}
        for name, source, callees in (('buffer', BUFFER_SWITCH, [('func_08000400', data_calls.STORES)]),
                                      ('frame', FRAME_SWITCH, [('func_08000400', 'bx lr')])):
            if source.count('0x06001000') != 1:
                raise AssertionError(f'{name}: the fixture lost its hardware store')
            root = frame_tests.build_owner(Path(cls.temporary.name) / name, source, callees)
            cls.runs[name] = (root, *data_calls.run(root))

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def manifest(self, report):
        (encoded,) = [line for line in report.splitlines() if line.startswith(data_buffer.MANIFEST_FIELD)]
        return json.loads(encoded[len(data_buffer.MANIFEST_FIELD) + 1:-1])

    def test_each_owner_matches_records_the_number_and_replays(self):
        for name, schema in (('buffer', data_buffer.SCHEMA), ('frame', data_buffer.OWNER_SWITCH_FRAME_SCHEMA)):
            with self.subTest(owner=name):
                _, code, output, report = self.runs[name]
                self.assertEqual(code, 0, output)
                self.assertIn('verdict MATCH - byte identical', output)
                self.assertEqual(data_calls.verification(report), schema)
                self.assertEqual(len([line for line in report.splitlines() if line.startswith(owner_switch.LINE)]), 1)
                record = self.manifest(report)['numeric_hardware_words']
                self.assertEqual([row[1] for row in record['words']], [VRAM])
                self.assertTrue(self.replays(name, report))
                self.assertFalse(self.replays(name, report.replace(str(VRAM), str(VRAM + 4))))

    def test_check_report_reproduces_the_saved_report(self):
        for name in ('buffer', 'frame'):
            root = self.runs[name][0]
            environment = dict(os.environ, FFTA_ROM=str(root / 'baserom.bin'), PYTHONDONTWRITEBYTECODE='1')
            result = subprocess.run([sys.executable, str(ROOT / 'tools/match.py'), '--root', str(root),
                                     '--check-report', '--no-write', '0x08000200'],
                                    capture_output=True, text=True, env=environment, timeout=600)
            with self.subTest(owner=name):
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn('identical to the saved', result.stdout + result.stderr)

    def test_kit_main_refuses_each_owner_and_its_report(self):
        for name in ('buffer', 'frame'):
            _, _, _, report = self.runs[name]
            with self.subTest(owner=name):
                with patch.object(data_buffer.OWNER_SWITCH_HARDWARE, 'enabled', False):
                    self.assertFalse(self.replays(name, report))
                code, refused = self.forced(name, [(data_buffer.OWNER_SWITCH_HARDWARE, 'enabled', False)])
                self.assertIsNone(refused)
                self.assertIn('owner-switch data-buffer proof: ' + GRAPH, str(code))


if __name__ == '__main__':
    unittest.main()
