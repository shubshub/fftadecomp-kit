"""frame_access: every refusal that names a wrong access has the type, keeps its text and is still a ValueError.

Synthetic ROMs only.  Each wrong access stands beside a refusal, or an admission, that names none.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'tools'), str(ROOT / 'tests')]
import bios_wrapper_summary_profile as bios
import match
import stack_index_precondition_profile as stack_index
import test_default_stack_index as index_fixtures
import test_stack_index_pass_partition as pass_fixtures
from frame_access import FrameAccess, names_an_access

BASE, INNER = 0x08010000, 0x08010100
OWNER = 'push {r4, lr}\nsub sp, #8\nmovs r0, #0\nmovs r1, #0\nmovs r2, #0\n%s\nadd sp, #8\npop {r4}\npop {r1}\nbx r1'
CALL = 'mov r0, sp\nbl inner\nmovs r0, #0'
POINTER = 'mov r1, sp\nstr r1, [sp]\nadd r0, sp, #0\nbl inner\nmovs r0, #0\nmovs r1, #0'
DONE = '\nmovs r0, #0\nbx lr'
PLACE = 'stack-alias access is unaligned or outside the tracked frame'
LOCAL = 'buffer access is unaligned or outside allocated local words'
SLOT = 'buffer access overlaps a pointer-bearing argument slot'
SAVED = 'overlaps a saved register or return-address word'
# name: (the owner's body, inner, the refusal)
FOUND = {
    'an address past the frame': ('add r1, sp, #20\nmovs r1, #0', '',
                                  'stack alias arithmetic leaves the tracked frame'),
    'a load past the frame': ('mov r1, sp\nldr r0, [r1, #16]', '', PLACE),
    'an unaligned store': ('mov r1, sp\nadds r1, #2\nstr r0, [r1]', '', PLACE),
    'a store over a saved register': ('mov r1, sp\nstr r0, [r1, #8]', '', 'stack-alias store ' + SAVED),
    'a block store past the frame': ('add r1, sp, #12\nstmia r1!, {r0, r2}', '',
                                     'stack-alias STM is unaligned or outside the tracked frame'),
    'a block load past the frame': ('add r1, sp, #16\nldmia r1!, {r0}', '',
                                    'stack-alias LDM is unaligned or outside the tracked frame'),
    'an SP store over a saved register': ('str r0, [sp, #8]', '', 'stack-frame store ' + SAVED),
    'an SP store past the frame': ('str r0, [sp, #16]', '', 'stack-frame write is outside the tracked frame'),
    'a pop past the frame': ('add sp, #16\npop {r0}\nsub sp, #20', '', 'pop reads outside the saved stack frame'),
    'an SP adjustment past the frame': ('add sp, #20\nsub sp, #20', '',
                                        'stack-pointer adjustment leaves the tracked frame'),
    'a callee stores past the local': (CALL, 'movs r1, #0\nstr r1, [r0, #8]' + DONE, LOCAL),
    'a callee loads the word that holds an address': (POINTER, 'ldr r1, [r0]\nmovs r1, #0' + DONE, SLOT),
    'a callee block-loads the word that holds an address': (POINTER, 'ldmia r0!, {r1, r2}\nmovs r1, #0\nmovs r2, #0' +
                                                            DONE, SLOT),
}
# refusals that only say the walk cannot follow, and what the walk admits
OTHER = {
    'an unknown index': ('ldr r2, =0x02000000\nldr r2, [r2]\nmov r1, sp\nldrb r0, [r1, r2]\nb 1f\n.ltorg\n1:', ''),
    'an address kept by the callee': (CALL, 'ldr r1, =0x02000000\nstr r0, [r1]\nmovs r1, #0' + DONE + '\n.ltorg'),
    'an unsupported use': ('mov r1, sp\nlsls r1, r1, #1\nmovs r1, #0', ''),
}
ADMITTED = {
    'inside the frame': ('mov r1, sp\nstr r0, [r1, #4]\nldr r0, [r1, #4]\nmovs r1, #0', ''),
    'the last word of the local': (CALL, 'movs r1, #0\nstr r1, [r0, #4]' + DONE),
    'the word beside the one that holds an address': (POINTER, 'movs r1, #0\nstr r1, [r0, #4]' + DONE),
}


class FrameAccessTests(unittest.TestCase):
    def setUp(self):
        scratch = Path(os.environ.get('FFTA_TEST_SCRATCH', ROOT / 'build'))
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix='frame_access_', dir=scratch)
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def walk(self, owner, inner):
        text = ('.syntax unified\n.arch armv4t\n.thumb\n.text\n.global owner, owner_end, inner, inner_end\n'
                f'.thumb_func\nowner:\n{OWNER % owner}\nowner_end:\n'
                f'.org 0x100\n.thumb_func\ninner:\n{inner or "bx lr"}\ninner_end:\n')
        (self.root / 'f.s').write_text(text)
        for command in (['arm-none-eabi-as', 'f.s', '-o', 'f.o'],
                        ['arm-none-eabi-ld', f'-Ttext=0x{BASE:08X}', '-e', 'owner', 'f.o', '-o', 'f.elf'],
                        ['arm-none-eabi-objcopy', '-O', 'binary', '--only-section=.text', 'f.elf', 'f.bin']):
            done = subprocess.run(command, cwd=self.root, capture_output=True, text=True)
            self.assertEqual(done.returncode, 0, done.stderr)
        symbols = {item['name']: item['value'] & ~1
                   for item in match.elf_image((self.root / 'f.elf').read_bytes())['symbols']}
        code = (self.root / 'f.bin').read_bytes()
        rom = bytes(BASE - match.ROM_BASE) + code
        rows = [dict(rom=f'0x{start:08X}', end=f'0x{end:08X}', mode='thumb', instrs=0)
                for start, end in ((BASE, symbols['owner_end']), (INNER, symbols['inner_end']))]
        proof = match.BufferCallProof(rom, json.dumps(rows).encode(), stack_arguments=True)
        match.verify_leaf_instructions(rom[BASE - match.ROM_BASE:symbols['owner_end'] - match.ROM_BASE], BASE, True,
                                       buffer_proof=proof, call_resolver=proof.target)

    def test_the_walks_name_the_accesses_they_find(self):
        for name, (owner, inner, text) in FOUND.items():
            with self.subTest(name), self.assertRaises(ValueError) as caught:
                self.walk(owner, inner)
            with self.subTest(name):
                self.assertIn(text, str(caught.exception))
                self.assertTrue(names_an_access(caught.exception))

    def test_other_refusals_name_none(self):
        for name, (owner, inner) in OTHER.items():
            with self.subTest(name), self.assertRaises(ValueError) as caught:
                self.walk(owner, inner)
            with self.subTest(name):
                self.assertFalse(names_an_access(caught.exception), caught.exception)
        for name, (owner, inner) in ADMITTED.items():
            with self.subTest(name):
                self.walk(owner, inner)

    def test_a_store_checks_its_own_place(self):
        # the block store and the summaries reach this check without the walk's own in front of it
        for offset, width in ((0, 4), (-20, 4), (-6, 4), (-2, 4)):
            with self.subTest(offset=offset, width=width), self.assertRaises(FrameAccess) as caught:
                match.stack_alias_store([(False, False, True)] * 4, {}, {}, set(), offset, width, 0)
            self.assertEqual(str(caught.exception), PLACE)
        match.stack_alias_store([(False, False, True)] * 4, {}, {}, set(), -16, 4, 0)

    def test_a_bios_span_over_a_word_that_is_not_to_be_touched(self):
        local, saved = (False, False, True), (True, False, True)
        for span, stack, protected, write, text in (
                ((-16, 8, 4), [local] * 4, {-12}, False, 'BIOS source span overlaps a pointer-bearing local word'),
                ((-16, 8, 4), [local] * 4, {-12}, True, 'BIOS destination span overlaps a pointer-bearing local word'),
                ((-16, 8, 4), [local, saved, local, local], set(), True,
                 'BIOS destination span overlaps a return-carrying local word'),
                ((-8, 12, 4), [local] * 4, set(), True, LOCAL)):
            with self.subTest(text), self.assertRaises(FrameAccess) as caught:
                bios.check_span(span, stack, protected, write=write)
            self.assertEqual(str(caught.exception), text)
        bios.check_span((-16, 8, 4), [local] * 4, {-8}, write=True)
        bios.check_span((-16, 8, 4), [local, saved, local, local], set(), write=False)

    def test_a_reserved_word_and_an_index_range(self):
        error = match.reserved_reach(-8, 4, 'an access')
        self.assertIsInstance(error, FrameAccess)
        self.assertEqual(str(error), 'an access reaches a reserved forwarded pointer word (4 bytes at entry_SP-0x8)')
        # str r4, [sp, #4]; ldr r2, [sp, #4]: an index from the stack, with no range and no premise to bound it
        with self.assertRaisesRegex(ValueError, 'index range leaves the allocated local frame') as caught:
            index_fixtures.walk(index_fixtures.owner(index=(0x9401, 0x9a01)))
        self.assertTrue(names_an_access(caught.exception))
        self.assertTrue(issubclass(stack_index.AccessRefusal, stack_index.Refusal))

    def test_one_pass_of_a_loop(self):
        fixtures = pass_fixtures
        kind = fixtures.frame_words.FrameWordsAnalysis
        for name, step, text, typed in (
                ('a load of bytes no pass has written', fixtures.SP4, 'reads uninitialised local bytes', True),
                ('a pass whose address is no frame address', (fixtures.copy(6, 0),),
                 'is not to the frame on every pass', False)):
            found = fixtures.analysis(fixtures.through_r6(step, *fixtures.NEXT), kind)
            found.partition = fixtures.passes.Partition(found)
            with self.subTest(name), self.assertRaisesRegex(stack_index.Refusal, '^stack index: .*' + text) as caught:
                found.run()
            self.assertEqual(names_an_access(caught.exception), typed)

    def test_no_retry_waits_for_the_text_of_a_found_access(self):
        import owner_switch_thunk_profile as thunks
        import r12_exit_join_profile as r12
        import signed_remainder_leaf_profile as leaf
        texts = (thunks.LINK_EXCLUSION, r12.TRIGGER, r12.RETURN_TRIGGER, leaf.RUNTIME_WALK_TEXT, leaf.EXCLUSION,
                 leaf.QUOTIENT_SWITCH_EXCLUSION, *leaf.DIVISION_EXCLUSIONS)
        for _, _, found in FOUND.values():
            for text in texts:
                self.assertFalse(found in text or text in found, (found, text))

    def test_the_refusals_a_refusal_was_raised_from_count(self):
        def raised(kind, explicit):
            try:
                try:
                    raise kind('outside')
                except ValueError as error:
                    if explicit:
                        raise ValueError('callee') from error
                    raise ValueError('callee')
            except ValueError as error:
                return error
        for explicit in (True, False):
            self.assertTrue(names_an_access(raised(FrameAccess, explicit)))
            self.assertFalse(names_an_access(raised(ValueError, explicit)))
        later = ValueError('raised from it after its handler')
        later.__cause__ = FrameAccess('outside')
        self.assertTrue(names_an_access(later))
        self.assertTrue(names_an_access(FrameAccess('outside')))
        self.assertFalse(names_an_access(None))
        loop = ValueError('a')
        loop.__context__ = ValueError('b')
        loop.__context__.__context__ = loop
        self.assertFalse(names_an_access(loop))


if __name__ == '__main__':
    unittest.main()
