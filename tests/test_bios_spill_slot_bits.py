"""spill-slot-bits-v1: R2's known bits through a word spilled at [SP,#k] that nothing else can write.

SpillSlotDangers has one case per way such a word can change without a STR to [SP,#k]; SpillSlotAdmission
runs the rule through both users of the bits; SpillSlotExecution runs random bodies on a small interpreter
of its own, with callees that write everything they could, and checks every claimed bit."""
from pathlib import Path
import random
import struct
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import test_bios_cpuset_fill_profile as named
import test_bios_wrapper_summaries as summaries
import bios_cpuset_fill_profile as bios
import bios_wrapper_summary_profile as wrapper
import match

BASE = 0x08000000
R0 = match.ARM_REG_R0
LOW_BYTE = (0, 0xFFFFFF00)
OUTSIDE = r'^buffer callee 0x0814186C: buffer access is unaligned or outside allocated local words$'


def assemble(text):
    """(code, {name: address}) of Thumb ``text``, whose BLs may name three callees placed after it."""
    names = ('CpuSet', 'CpuFastSet', 'other')
    with tempfile.TemporaryDirectory(prefix='spill_slots_') as directory:
        source, output = Path(directory, 'a.s'), Path(directory, 'a.o')
        source.write_text('.syntax unified\n.arch armv4t\n.thumb\n.text\n' + text + '\n' +
                          ''.join(f'{name}: bx lr\n' for name in names))
        for command in (['arm-none-eabi-as', str(source), '-o', str(output)],
                        ['arm-none-eabi-objcopy', '-O', 'binary', '--only-section=.text', str(output)]):
            subprocess.run(command, check=True, capture_output=True)
        code = output.read_bytes()
    end = len(code) - 2 * len(names)
    return code[:end], {name: BASE + end + 2 * at for at, name in enumerate(names)}


def decode(code):
    decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
    decoder.detail = True
    return {item.address: item for item in decoder.disasm(code, BASE)}


def flow(instructions):
    """Successors of each instruction; `bx lr` is the only return."""
    edges = {}
    for site, item in instructions.items():
        after = site + item.size
        if item.id == match.ARM_INS_B:
            target = item.operands[0].imm
            edges[site] = (target,) if item.mnemonic == 'b' else (after, target)
        else:
            edges[site] = () if item.bytes == b'\x70\x47' else (after,)
    return edges


def prove(text):
    code, names = assemble(text)
    instructions = decode(code)
    fills = frozenset(site for site, item in instructions.items()
                      if item.id == match.ARM_INS_BL and item.operands[0].imm == names['CpuSet'])
    return bios.prove_spill_bits(instructions, flow(instructions), BASE, code, fills), instructions, code


class SpillSlotDangers(unittest.TestCase):
    def bits(self, middle, slot=8, frame=16, before='', reload=None):
        """R3's bits after `ldrb r3; str r3,[sp,#slot]`, ``middle`` and `ldr r3,[sp,#slot]`."""
        text = (f'push {{r4, r5, r6, lr}}\nsub sp, #{frame}\n{before}\nldrb r3, [r1]\nstr r3, [sp, #{slot}]\n'
                f'{middle}\nldr r3, [sp, #{slot if reload is None else reload}]\nbx lr')
        states, instructions, _ = prove(text)
        return states[max(instructions)].get(R0 + 3)

    def kept(self, middle, **options):
        with self.subTest(kept=middle, **options):
            self.assertEqual(self.bits(middle, **options), LOW_BYTE)

    def lost(self, middle, **options):
        with self.subTest(lost=middle, **options):
            self.assertIsNone(self.bits(middle, **options))

    def test_a_spilled_byte_keeps_its_bits(self):
        self.kept('movs r3, #0\nmvns r3, r3')
        # The register's own later writes do not reach the word, nor does a store through another pointer.
        self.kept('strb r0, [r1]\nstr r0, [r1, r2]\nstmia r1!, {r0, r2}')

    def test_another_slot_store_replaces_only_its_own_word(self):
        self.lost('str r0, [sp, #8]')
        self.kept('str r0, [sp, #4]\nstr r0, [sp, #12]')
        self.lost('nop', reload=4)

    def test_stores_through_an_alias_with_a_known_offset(self):
        for middle in ('mov r2, sp\nstrb r0, [r2, #8]', 'mov r2, sp\nstrb r0, [r2, #11]',
                       'mov r2, sp\nstrh r0, [r2, #10]', 'mov r2, sp\nstr r0, [r2, #8]',
                       'add r2, sp, #8\nstrb r0, [r2]', 'add r2, sp, #4\nadds r2, #4\nstrb r0, [r2]',
                       'add r2, sp, #4\nadds r2, r2, #7\nstrb r0, [r2]',
                       'add r2, sp, #12\nsubs r2, #1\nstrb r0, [r2]',
                       'add r2, sp, #12\nsubs r2, r2, #4\nstrb r0, [r2]',
                       'mov r2, sp\nadds r2, r2, #0\nstrb r0, [r2, #8]',
                       'mov r8, sp\nmov r2, r8\nstrb r0, [r2, #9]',
                       'add r2, sp, #12\nsubs r4, r2, #4\nstrb r0, [r4]',
                       'add r2, sp, #4\nadds r4, r2, #5\nstrb r0, [r4]',
                       'mov lr, sp\nmov r2, lr\nstrb r0, [r2, #9]',
                       # An unaligned STR writes the aligned word (ARM7TDMI): refused as an overlap.
                       'mov r2, sp\nadds r2, #6\nstr r0, [r2]'):
            self.lost(middle)
        for middle in ('mov r2, sp\nstrb r0, [r2, #7]', 'mov r2, sp\nstrb r0, [r2, #12]',
                       'mov r2, sp\nstrh r0, [r2, #6]', 'mov r2, sp\nstrh r0, [r2, #12]',
                       'mov r2, sp\nstr r0, [r2, #4]', 'mov r2, sp\nstr r0, [r2, #12]',
                       'mov r8, sp\nmov r9, r8\nmov r2, r9\nstrb r0, [r2, #7]',
                       # A word loaded from the frame is no address of it while none was stored.
                       'ldr r2, [sp, #4]\nstrb r0, [r2]', 'mov r4, sp\nldrb r2, [r4]\nstrb r0, [r2]'):
            self.kept(middle)

    def test_stores_through_an_alias_with_an_unknown_offset(self):
        for middle in ('movs r2, #8\nadd r2, sp\nstrb r0, [r2]', 'mov r2, sp\nadds r2, r2, r0\nstrb r0, [r2]',
                       'mov r2, sp\nstrb r0, [r2, r4]', 'mov r2, sp\nstrb r0, [r4, r2]',
                       'mov r2, sp\nstrh r0, [r4, r2]', 'mov r2, sp\nstr r0, [r4, r2]',
                       'mov r2, sp\nstmia r2!, {r0}', 'mov r2, sp\nldmia r2!, {r0}\nstrb r0, [r2]',
                       'mov r2, sp\nmovs r4, #0\norrs r4, r2\nstrb r0, [r4]',
                       'mov r2, sp\nmvns r2, r2\nmvns r2, r2\nstrb r0, [r2]'):
            self.lost(middle)

    def test_an_address_of_the_frame_that_leaves_the_registers(self):
        # Stored outside, in the frame, or by a multiple store: any later writer may have it.
        for store in ('mov r2, sp\nstr r2, [r1]', 'mov r2, sp\nstr r2, [sp, #4]',
                      'mov r2, sp\nstmia r1!, {r2}', 'add r2, sp, #4\npush {r2}\nadd sp, #4',
                      'mov r2, sp\nstrh r2, [r1]', 'mov lr, sp\npush {lr}\nadd sp, #4'):
            self.lost(store)
            # It stays out: a word spilled afterwards has no bits either.
            self.lost(f'{store}\nldrb r3, [r1]\nstr r3, [sp, #8]')

    def test_calls_that_are_not_a_checked_fill(self):
        # Its stack arguments are the callee's to write, whatever it is given.
        self.lost('bl other')
        self.kept('bl other\nldrb r3, [r4]\nstr r3, [sp, #8]')
        # A callee that receives an address of the frame, in any register, may keep it.
        for give in ('mov r0, sp', 'add r3, sp, #12', 'mov r5, sp', 'mov r9, sp', 'mov r0, sp\nadds r0, r0, r2'):
            self.lost(f'{give}\nbl other\nmovs r0, #0\nldrb r3, [r4]\nstr r3, [sp, #8]')
        self.lost('bl CpuFastSet')

    def test_bios_calls(self):
        self.kept('mov r0, sp\nldr r1, [r4]\nmovs r2, #1\nbl CpuSet')
        again = 'mov r0, sp\nldr r1, [r4]\nmovs r2, #1\nbl CpuSet\nadd r0, sp, #4\nldr r1, [r4]\n{}bl CpuSet'
        self.kept(again.format('movs r2, #1\n'))
        self.lost(again.format(''))                             # R2 is still what the first call left in it
        for destination in ('mov r1, sp', 'add r1, sp, #12', 'mov r1, sp\nadds r1, r1, r2'):
            self.lost(f'mov r0, sp\n{destination}\nmovs r2, #1\nbl CpuSet')
        self.lost('mov r2, sp\nbl CpuSet')
        # What the routine leaves in a scratch register may be the address it was given.
        for register in ('r0', 'r1', 'r2', 'r3'):
            self.lost(f'mov r0, sp\nldr r1, [r4]\nmovs r2, #1\nbl CpuSet\nstrb r4, [{register}]')
        self.lost('svc #0x0b')
        self.lost('mov r0, sp\nsvc #0x0b\nldrb r3, [r4]\nstr r3, [sp, #8]')

    def test_a_branch_through_a_register_is_not_followed_as_known_code(self):
        self.lost('bx r4')

    def test_a_thumb2_instruction_is_not_read_as_a_halfword(self):
        self.lost('mov r2, sp\n.short 0xF8C2, 0x0008')          # str.w r0, [r2, #8]

    def test_a_store_on_only_one_path(self):
        self.lost('cmp r0, #0\nbeq 1f\nstr r0, [sp, #8]\n1:')
        self.lost('cmp r0, #0\nbeq 1f\nmov r2, sp\nstrb r0, [r2, #9]\n1:')
        self.lost('cmp r0, #0\nbeq 1f\nbl other\n1:')
        self.lost('cmp r0, #0\nbeq 1f\nmov r2, sp\nstr r2, [r1]\n1:\nldrb r3, [r1]\nstr r3, [sp, #8]')
        # Both paths store a byte: what holds on both is kept.
        self.kept('cmp r0, #0\nbeq 1f\nldrb r3, [r4]\nstr r3, [sp, #8]\n1:')

    def test_an_alias_from_only_one_path_is_still_an_alias(self):
        self.lost('cmp r0, #0\nbeq 1f\nmov r2, sp\n1:\nstrb r0, [r2]')
        self.lost('add r2, sp, #12\ncmp r0, #0\nbeq 1f\nmov r2, sp\n1:\nstrb r0, [r2]')
        self.lost('mov r2, sp\ncmp r0, #0\nbeq 1f\nmovs r2, #0\n1:\nstrb r0, [r2]')

    def test_a_store_on_a_back_edge(self):
        self.lost('1:\nldr r2, [sp, #8]\nstr r0, [sp, #8]\nsubs r0, #1\nbne 1b')
        self.lost('mov r2, sp\n1:\nstrb r0, [r2]\nadds r2, #1\nsubs r0, #1\nbne 1b')
        # The load before the loop's store is reached again after it.
        states, _, _ = prove('sub sp, #8\nldrb r3, [r1]\nstr r3, [sp]\n1:\nldr r3, [sp]\nmov r2, sp\n'
                             'strb r0, [r2, #3]\ncmp r0, #0\nbne 1b\nbx lr')
        self.assertIsNone(states[BASE + 8].get(R0 + 3))

    def test_a_frame_that_moves(self):
        for move in ('sub sp, #4', 'add sp, #4', 'push {r0}', 'pop {r2}', 'mov sp, r4', 'add sp, r4'):
            for reload in (4, 8, 12):
                self.lost(move, reload=reload)
        self.lost('sub sp, #4\nadd sp, #4')
        # An alias formed before the move has no known offset after it.
        self.lost('nop', before='add r2, sp, #4', reload=4)
        self.lost('strb r0, [r2]', before='mov r2, sp\nsub sp, #8')

    def test_a_word_of_the_callers_stack(self):
        # 16 bytes of locals below 16 of saved registers; the word above them is the caller's.
        self.kept('nop', slot=28)
        self.lost('nop', slot=32)
        self.lost('nop', slot=12, before='pop {r4, r5}\npop {r4, r5}\npop {r4, r5}')
        self.kept('nop', slot=4, before='pop {r4, r5}\npop {r4, r5}\npop {r4, r5}')
        self.lost('nop', slot=0, before='mov sp, r4')
        self.kept('nop', slot=0, before='mov sp, r4\nsub sp, #4')
        self.lost('nop', slot=4, before='mov sp, r4\nsub sp, #4')
        # SP above its entry value and back: what it passes again is still the caller's.
        self.lost('nop', slot=0, before='add sp, #40\nsub sp, #8')
        self.kept('nop', slot=0, before='add sp, #40\nsub sp, #12')
        self.lost('nop', slot=0, before='add sp, #28\npop {r4, r5}\nsub sp, #4')
        # Where two paths disagree about the allocation, none of it is known, in a loop as well.
        for before in ('cmp r0, #0\nbeq 1f\nadd sp, #4\n1:', '1:\nadd sp, #4\nsubs r0, #1\nbne 1b'):
            self.lost('nop', slot=0, before=before)
        self.kept('nop', slot=28, before='cmp r0, #0\nbeq 1f\nadd sp, #4\nsub sp, #4\n1:')

    def test_register_facts_are_those_of_prove_bits(self):
        text = ('push {r4, lr}\nldrb r4, [r1]\nmovs r2, #1\nlsls r2, r2, #24\ncmp r0, #0\nbeq 1f\nmovs r2, #3\n1:\n'
                'bl other\nldrb r0, [r1]\nmuls r0, r4\nbx lr')
        states, instructions, code = prove(text)
        self.assertEqual(states, bios.prove_bits(instructions, flow(instructions), BASE, code, True))
        self.assertEqual(states[max(instructions)][R0], (0, 0xFFFF0000))

    def test_the_cfg_must_be_closed(self):
        code, _ = assemble('ldrb r3, [r1]\nbx lr')
        instructions = decode(code)
        for edges in ({BASE: (BASE + 2,)}, {BASE: (BASE + 4,), BASE + 2: ()}, {BASE: (), BASE + 2: ()}):
            with self.subTest(edges=edges), self.assertRaisesRegex(ValueError, 'BIOS fill'):
                bios.prove_spill_bits(instructions, edges, BASE, code, frozenset())
        with patch.object(bios, 'MAX_UPDATES', 0), self.assertRaisesRegex(ValueError, 'budget'):
            prove('ldrb r3, [r1]\nbx lr')


SPILL = 'ldrb r2, [r4]\nstr r2, [sp, #4]\n{}\nldr r2, [sp, #4]\nmovs r3, #1\nlsls r3, r3, #24\norrs r2, r3'
ODD_HALFWORD = 'mov r0, sp\nadds r0, #2'


class SpillSlotAdmission(unittest.TestCase):
    def setUp(self):
        self.owner = summaries.BiosWrapperSummaryTests('run')
        self.owner.setUp()
        self.addCleanup(self.owner.doCleanups)

    def manifest(self, middle='', source=ODD_HALFWORD, enabled=True, **options):
        with patch.object(bios.SPILL_SLOT_POLICY, 'enabled', enabled):
            return self.owner.walk(summaries.fill(SPILL.format(middle), source=source, **options)
                                   ).bios_summaries.manifest()

    def test_default_path_admits_and_states_the_rule(self):
        manifest = self.manifest()
        (site,) = manifest['memory_sites']
        self.assertEqual((site['source'], site['unit'], site.get('spill_slots')), ([-22, 2], 2, True))
        self.assertEqual(site['control'], [1 << 24, 0xFEFFFF00])
        self.assertEqual((manifest.get('spill_rules'), manifest.get('bit_rules')),
                         (bios.SPILL_RULES, bios.ZERO_EXTENSION_RULES))

    def test_every_refusal_stands_without_the_rule_or_its_facts(self):
        with self.assertRaisesRegex(ValueError, OUTSIDE):
            self.manifest(enabled=False)
        with self.assertRaisesRegex(ValueError, OUTSIDE):
            self.manifest('add r1, sp, #4\nstrb r6, [r1, #3]\nadds r1, r5, #0')
        with self.assertRaisesRegex(ValueError, OUTSIDE), \
                patch.object(bios, 'prove_spill_bits', side_effect=ValueError('another message')):
            self.manifest()
        # A call of another function is no fill, although a fill is what the rule is asked for.
        with self.assertRaisesRegex(ValueError, OUTSIDE):
            self.owner.walk(summaries.fill(SPILL.format(f'bl callee\n{ODD_HALFWORD}\nadds r1, r5, #0'),
                                           source=ODD_HALFWORD), 'movs r0, #0\nbx lr')

    def test_the_rule_is_asked_only_for_cpuset(self):
        copy = 'adds r0, r5, #0\nmov r1, sp\nmovs r2, #8\nstr r2, [sp, #40]\nldr r2, [sp, #40]\nbl {}'
        walk = lambda name: self.owner.walk(summaries.owner(copy.format(name), frame=48, after='movs r1, #0'))
        (site,) = walk('CpuSet').bios_summaries.manifest()['memory_sites']
        self.assertEqual((site['destination'][1], site.get('spill_slots')), (16, True))
        with self.assertRaisesRegex(ValueError, '^buffer callee 0x08141868: BIOS copy source or local destination '
                                                'requires the whole control word on every path$'):
            walk('CpuFastSet')

    def test_a_proof_that_never_needed_the_rule_is_unchanged(self):
        whole = self.manifest(source='mov r0, sp')
        self.assertEqual(whole, self.manifest(source='mov r0, sp', enabled=False))
        self.assertNotIn('spill', repr(whole))
        self.assertEqual(whole['memory_sites'][0]['source'], [-24, 4])

    def test_a_later_refusal_is_the_first_one(self):
        # The bits admit the span, but R0 still holds the local afterwards: the span's refusal is reported.
        with self.assertRaisesRegex(ValueError, OUTSIDE):
            self.manifest(after='ldrh r1, [r0]\nmovs r0, #0')

    def fill_proof(self, *middle, source=0x3002):
        case = named.BiosCpuSetFillTests('run')
        case.setUp()
        self.addCleanup(case.doCleanups)
        fixture = case.fixture(data=True, control=1 << 24, source=source, after=(
            0x7819, 0x9100, *middle, 0x9900, 0x430A, 0x4668))   # ldrb r1; str/ldr r1,[sp]; orrs r2,r1; mov r0,sp
        return named.profile.verify(**dict(fixture, selector=named.profile.BIOS_DATA_SELECTOR)
                                    )[0]['native_buffers']['bios_fill']

    def test_owner_fill_proof_admits_and_states_the_rule(self):
        proof = self.fill_proof()
        ((site, offset, width, ones, zeros),) = proof['sites']
        self.assertEqual((offset, width, ones, zeros), (-6, 2, 1 << 24, 0xFEFFFF00))
        self.assertEqual((proof.get('spill_rules'), proof.get('spill_sites'), proof.get('bit_rules')),
                         (bios.SPILL_RULES, [site], bios.ZERO_EXTENSION_RULES))

    def test_owner_fill_proof_refuses_or_stays_as_it_was(self):
        refusal = '^buffer access is unaligned or outside allocated local words$'
        with patch.object(bios.SPILL_SLOT_POLICY, 'enabled', False), self.assertRaisesRegex(ValueError, refusal):
            self.fill_proof()
        with self.assertRaisesRegex(ValueError, refusal):
            self.fill_proof(0x4668, 0x70C1)                     # mov r0,sp; strb r1,[r0,#3]
        with self.assertRaisesRegex(ValueError, refusal):
            self.fill_proof('call', 0x2201, 0x0612)            # then movs r2,#1; lsls r2,r2,#24
        with self.assertRaisesRegex(ValueError, refusal), \
                patch.object(bios, 'prove_spill_bits', side_effect=ValueError('another message')):
            self.fill_proof()
        whole = self.fill_proof(source=0x3000)                  # adds r0,#0: a whole aligned word
        self.assertEqual(whole['sites'][0][1:], [-8, 4, 1 << 24, 0])
        self.assertFalse({'spill_rules', 'spill_sites', 'bit_rules'} & set(whole))


def effects(h):
    """(kind, registers read, registers written, registers stored) of a Thumb halfword, from the ARM7TDMI
    data sheet's format table; kind is 'store', 'load', 'far' (a call, BX or SWI) or None for the rest."""
    d, s, n, i = h & 7, h >> 3 & 7, h >> 6 & 7, h >> 8 & 7
    hd, hs, listed = d | h >> 4 & 8, h >> 3 & 15, {r for r in range(8) if h >> r & 1}
    top = h >> 11
    if top < 3:                                                 # shift by an immediate
        return None, {s}, {d}, set()
    if top == 3:                                                # add, subtract
        return None, {s} if h & 0x400 else {s, n}, {d}, set()
    if top < 8:                                                 # mov, cmp, add, sub with an 8-bit immediate
        return None, set() if top == 4 else {i}, set() if top == 5 else {i}, set()
    if h >> 10 == 0x10:                                         # two-register operations
        op = h >> 6 & 15
        return None, {s} if op in (9, 15) else {d, s}, set() if op in (8, 10, 11) else {d}, set()
    if h >> 10 == 0x11:                                         # high registers, BX
        op = h >> 8 & 3
        return (('far', {hs}, set(), set()) if op == 3 else
                (None, {hs} if op == 2 else {hd, hs}, set() if op == 1 else {hd}, set()))
    if top == 9:
        return 'load', {15}, {i}, set()
    if h >> 12 == 5:
        return ('store', {s, n}, set(), {d}) if h >> 9 & 7 < 3 else ('load', {s, n}, {d}, set())
    if 12 <= top < 18:
        return ('load', {s}, {d}, set()) if top & 1 else ('store', {s}, set(), {d})
    if top in (18, 19):
        return ('load', {13}, {i}, set()) if top & 1 else ('store', {13}, set(), {i})
    if top in (20, 21):
        return None, {13 if top & 1 else 15}, {i}, set()
    if h >> 8 == 0xB0:
        return None, {13}, {13}, set()
    if h >> 9 == 0x5A:
        return 'store', {13}, {13}, listed | ({14} if h & 0x100 else set())
    if h >> 9 == 0x5E:
        return 'load', {13}, {13} | listed, set()
    if top == 24:
        return 'store', {i}, {i}, listed
    if top == 25:
        return 'load', {i}, {i} | listed, set()
    if h >> 8 == 0xDF:
        return 'far', set(), set(), set()
    return (None, set(), set(), set()) if h >> 12 == 13 and h >> 8 & 15 < 14 or top == 28 else None


class SpillSlotEncodings(unittest.TestCase):
    def test_every_halfword_against_a_written_out_effect_table(self):
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        name = lambda number: {14: match.ARM_REG_LR}.get(number, R0 + number)
        full, seen = {4 * k: LOW_BYTE for k in range(300)}, dict.fromkeys(('store', 'load', 'far', None), 0)
        for h in range(1 << 16):
            table = effects(h)
            item = next(decoder.disasm(struct.pack('<H', h), BASE), None)
            if table is None or item is None:
                continue
            kind, reads, writes, stored = table
            seen[kind] += 1
            for number in {*reads, *writes, *stored, 5} - {13, 15}:
                carried = name(number)
                _, slots, frame, escaped, allocated = bios.spill_step(
                    item, BASE, ({}, full, {carried: 0}, False, 1200), bytes(2048), BASE, frozenset())
                said = f'{h:04X} {item.mnemonic} {item.op_str}, r{number} = SP'
                if kind == 'far' or number in stored:
                    self.assertTrue(escaped and not slots, said)
                elif kind == 'store' and number in reads:
                    self.assertLess(len(slots), len(full), said)
                if 13 in writes:
                    self.assertEqual((slots, set(frame.values()) - {None}), ({}, set()), said)
                if number not in writes and kind != 'far':
                    self.assertIn(carried, frame, said)
                if kind is None and reads & {number, 13}:
                    self.assertLessEqual({name(w) for w in writes - {13, 15}}, set(frame), said)
        self.assertGreater(min(seen.values()), 380)


class Machine:
    """Runs a random body.  Its memory is bytes; a callee writes its stack arguments and, once it can know an
    address of the frame, anything in it; a pointer argument may address the caller's stack."""
    ENTRY = 0x03007E00

    def __init__(self, rng, code, fills):
        self.rng, self.code, self.fills = rng, code, fills
        self.memory, self.known = {}, False
        self.r = [rng.randrange(1 << 32) & ~0xF0000000 for _ in range(16)]
        self.r[1], self.r[4] = 0x02000000 + 4 * rng.randrange(64), self.ENTRY + 4 * rng.randrange(2)
        self.r[13], self.low = self.ENTRY, self.ENTRY

    def load(self, at, size):
        return sum(self.memory.setdefault((at + i) & 0xFFFFFFFF, self.rng.randrange(256)) << 8 * i
                   for i in range(size))

    def store(self, at, size, value):
        at &= ~(size - 1)
        if self.framed(value):
            self.known = True
        for i in range(size):
            self.memory[(at + i) & 0xFFFFFFFF] = value >> 8 * i & 255

    def framed(self, value):
        return self.low - 64 <= value < self.ENTRY

    def callee(self, fill):
        r, rng = self.r, self.rng
        given = [value for value in r[:13] if self.framed(value)]
        if fill:
            if rng.random() < .8:                               # CpuSet, 16-bit units, one source unit
                for i in range(rng.randrange(1, 9)):
                    self.store((r[1] & ~1) + 2 * i, 2, rng.randrange(1 << 16))
        else:
            for word in range(rng.randrange(4)):
                self.store(r[13] + 4 * word, 4, rng.randrange(1 << 28))
            self.known = self.known or bool(given)
            if self.known:
                for _ in range(rng.randrange(6)):
                    self.store(rng.randrange(min(r[13], self.ENTRY), self.ENTRY + 16), 1, rng.randrange(256))
        for register in (0, 1, 2, 3, 12, 14):
            r[register] = rng.choice(given) if given and rng.random() < .5 else rng.randrange(1 << 28)

    def run(self, check, limit=90):
        r, at = self.r, 0
        for _ in range(limit):
            check(BASE + at, r)
            h, after = struct.unpack_from('<H', self.code, at)[0], at + 2
            d, s, n = h & 7, h >> 3 & 7, h >> 6 & 7
            if h == 0x4770:
                return
            if h >> 11 == 0x1E:
                self.callee(BASE + at in self.fills)
                after = at + 4
            elif h >> 12 == 0xD:
                after = at + 4 + 2 * ((h & 255) - 256 * (h >> 7 & 1)) if self.rng.random() < .5 else after
            elif h >> 11 == 0x12:
                self.store(r[13] + 4 * (h & 255), 4, r[h >> 8 & 7])
            elif h >> 11 == 0x13:
                r[h >> 8 & 7] = self.load(r[13] + 4 * (h & 255), 4)
            elif h >> 11 == 0x15:
                r[h >> 8 & 7] = r[13] + 4 * (h & 255)
            elif h >> 8 == 0xB0:
                r[13] += -4 * (h & 127) if h & 128 else 4 * (h & 127)
            elif h >> 9 == 0x5A:
                values = [r[i] for i in range(8) if h >> i & 1] + [r[14]] * (h >> 8 & 1)
                r[13] -= 4 * len(values)
                for i, value in enumerate(values):
                    self.store(r[13] + 4 * i, 4, value)
            elif h >> 9 == 0x5E:
                for i in range(8):
                    if h >> i & 1:
                        r[i], r[13] = self.load(r[13], 4), r[13] + 4
            elif h >> 11 == 0x18:
                for i in range(8):
                    if h >> i & 1:
                        self.store(r[h >> 8 & 7], 4, r[i])
                        r[h >> 8 & 7] += 4
            elif h >> 8 == 0x46:
                r[d | h >> 4 & 8] = r[h >> 3 & 15]
            elif h >> 8 == 0x44:
                r[d | h >> 4 & 8] += r[h >> 3 & 15]
            elif h >> 10 == 7:
                r[d] = r[s] - n if h & 0x200 else r[s] + n
            elif h >> 10 == 6:
                r[d] = r[s] - r[n] if h & 0x200 else r[s] + r[n]
            elif h >> 12 == 3:
                r[h >> 8 & 7] += -(h & 255) if h & 0x800 else h & 255
            elif h >> 11 == 4:
                r[h >> 8 & 7] = h & 255
            elif h >> 11 in (0, 1):
                shift = h >> 6 & 31
                r[d] = r[s] << shift if h >> 11 == 0 else r[s] >> (shift or 32)
            elif h >> 6 in (0x100, 0x10C, 0x10D):
                r[d] = {0x100: r[d] & r[s], 0x10C: r[d] | r[s], 0x10D: r[d] * r[s]}[h >> 6]
            elif h >> 9 in (0x28, 0x29, 0x2A):
                self.store(r[s] + r[n], {0x28: 4, 0x29: 2, 0x2A: 1}[h >> 9], r[d])
            elif h >> 11 in (0xC, 0xE, 0x10):
                size = {0xC: 4, 0xE: 1, 0x10: 2}[h >> 11]
                self.store(r[s] + size * (h >> 6 & 31), size, r[d])
            elif h >> 11 in (0xD, 0xF):
                size = {0xD: 4, 0xF: 1}[h >> 11]
                r[d] = self.load((r[s] + size * (h >> 6 & 31)) & ~(size - 1), size)
            else:
                raise AssertionError(f'no such halfword is generated: {h:04X}')
            r[:] = [value & 0xFFFFFFFF for value in r]
            self.low, at = min(self.low, r[13]), after


def random_body(rng):
    """A frame of 8 to 24 bytes, some spills, then a mix of the ways a slot can change, then every reload."""
    frame = rng.choice((2, 4, 6))
    low, slot = lambda: rng.randrange(8), lambda: rng.randrange(frame + 5)
    base = lambda: rng.choice((2, 5, 6))
    code = [0xB570, 0xB080 | frame]
    spill = lambda: [0x7800 | 1 << 3 | (r := low()), 0x9000 | r << 8 | slot()]
    choices = (
        spill, spill, spill,
        lambda: [0x9800 | low() << 8 | slot()],
        lambda: [rng.choice((0x466A, 0x466D, 0x466E, 0x46E8, 0x4668, 0x4669))],      # mov r2/r5/r6/r8/r0/r1, sp
        lambda: [0xA800 | base() << 8 | rng.randrange(frame + 1)],
        lambda: [0x4600 | base() | 8 << 3], lambda: [0x4468 | base()],               # mov rb, r8; add rb, sp
        lambda: [0x1C00 | rng.randrange(2) << 9 | low() << 6 | base() << 3 | base()],
        lambda: [0x3000 | rng.randrange(2) << 11 | base() << 8 | rng.randrange(13)],
        lambda: [0x1800 | base() << 6 | low() << 3 | base()],
        lambda: [rng.choice((0x5000, 0x5200, 0x5400)) | low() << 6 | base() << 3 | low()],
        lambda: [rng.choice((0x6000, 0x7000, 0x8000)) | rng.randrange(6) << 6 | base() << 3 | low()],
        lambda: [rng.choice((0x6000, 0x7000)) | rng.choice((0, 1, 4)) << 3 | low()],
        lambda: [0xC000 | base() << 8 | 1 << low()],
        lambda: [0xF000, 0xF800], lambda: ['fill'], lambda: [0x6821, 'fill'],
        lambda: [0x2000 | low() << 8 | rng.randrange(256)],
        lambda: [rng.choice((0x4000, 0x4300, 0x4340)) | low() << 3 | low()],
        lambda: [rng.choice((0x0000, 0x0800)) | rng.randrange(32) << 6 | low() << 3 | low()],
        lambda: [0xB000 | rng.randrange(2) << 7 | rng.randrange(1, 3)], lambda: [0xB400 | 1 << low()],
        lambda: [0xBC00 | 1 << low()],
        lambda: ['branch'], lambda: ['branch'],
        # The address of a slot: spilled and reloaded, formed on one path only, or at an unknown offset;
        # then one byte written through it.
        lambda: [0xA800 | (b := base()) << 8 | (k := slot()), 0x9000 | b << 8 | (j := slot()), 0x9900 | j,
                 0x7000 | rng.randrange(4) << 6 | 1 << 3 | low()],
        lambda: [0xD000, 0xA800 | (b := base()) << 8 | slot(), 0x7000 | rng.randrange(4) << 6 | b << 3 | low()],
        lambda: [0x2000 | (b := base()) << 8 | 4 * slot(), 0x4468 | b, 0x3000 | b << 8 | rng.randrange(4),
                 0x7000 | b << 3 | low()],
        # The caller's first word, spilled to and then written through the pointer argument.
        lambda: [0x7808 | (r := rng.choice((0, 3, 7))), 0x9000 | r << 8 | frame + 4,
                 0x7020 | rng.randrange(4) << 6 | low()])
    for _ in range(rng.randrange(4, 14)):
        code += rng.choice(choices)()
    code += [half for k in range(frame + 5) for half in (0x9800 | rng.choice((3, 7)) << 8 | k, 0x0000)]
    out, starts, fills, branches = bytearray(), [], set(), []
    for token in code:
        starts.append(len(out))
        if token == 'fill':
            fills.add(BASE + len(out))
        if token == 'branch':
            branches.append(len(out))
        out += struct.pack('<H', {'fill': 0xF000, 'branch': 0xD000}.get(token, token) if isinstance(token, str)
                           else token)
        if token == 'fill':
            out += struct.pack('<H', 0xF800)
    starts = [start for start in starts if struct.unpack_from('<H', out, start)[0] != 0xF800]
    for at in branches:
        near = [start for start in starts if -200 < start - at - 4 < 200 and start > 2]
        struct.pack_into('<H', out, at, 0xD000 | (rng.choice(near) - at - 4) // 2 & 255)
    return bytes(out) + b'\x70\x47', frozenset(fills)


class SpillSlotExecution(unittest.TestCase):
    def violations(self, seeds, runs=6, first=False):
        """(claims checked on a reloaded word's register, claims the machine contradicts), up to the
        ``first`` body with one."""
        checked = wrong = 0
        for seed in seeds:
            rng = random.Random(seed)
            code, fills = random_body(rng)
            instructions = decode(code)
            edges = flow(instructions)
            # Unreached instructions are no part of a function's CFG.
            reached, pending = set(), [BASE]
            while pending:
                site = pending.pop()
                if site not in reached:
                    reached.add(site)
                    pending += edges[site]
            instructions = {site: instructions[site] for site in reached}
            states = bios.prove_spill_bits(instructions, {site: edges[site] for site in reached}, BASE, code, fills)

            def check(site, registers):
                nonlocal checked, wrong
                previous = instructions.get(site - 2)
                loaded = previous is not None and previous.size == 2 and previous.bytes[1] >> 3 == 0x13
                for register, (ones, zeros) in states[site].items():
                    value = registers[{match.ARM_REG_LR: 14}.get(register, register - R0)]
                    checked += loaded and register == R0 + (previous.bytes[1] & 7)
                    wrong += value & ones != ones or value & zeros != 0
            for _ in range(runs):
                Machine(rng, code, fills).run(check)
            if first and wrong:
                break
        return checked, wrong

    def test_every_claimed_bit_holds_in_execution(self):
        checked, wrong = self.violations(range(1500))
        self.assertEqual(wrong, 0)
        self.assertGreater(checked, 1000)                      # reloaded words that did carry bits

    def test_the_machine_contradicts_each_weakened_rule(self):
        store, meet, step, address = bios.thumb_store, bios.meet_states, bios.spill_step, bios.frame_address

        def aligned_only(code):
            found = store(code)
            return None if found and found[0] != match.ARM_REG_SP and found[2] != 4 else found

        def forget(first, second):
            bits, slots, frame, escaped, allocated = meet(first, second)
            return bits, slots, {r: o for r, o in frame.items() if o is not None}, escaped, allocated

        def keep(which):
            def weakened(instruction, site, state, data, address, fills):
                after = list(step(instruction, site, state, data, address, fills))
                if which == 'escape':
                    after[3] = False
                if which == 'call' and instruction.id == match.ARM_INS_BL:
                    after[1] = state[1]
                if which == 'move' and instruction.size == 2 and instruction.bytes[1] in (0xB0, 0xB4, 0xBC):
                    after[1] = state[1]
                return tuple(after)
            return weakened

        weakened = dict(
            byte_store=('thumb_store', aligned_only), forgotten_alias=('meet_states', forget),
            escape=('spill_step', keep('escape')), call=('spill_step', keep('call')),
            move=('spill_step', keep('move')), callers_word=('allocation', lambda code, allocated: 1 << 20),
            exact_unknown=('frame_address', lambda code, frame: address(code, {r: o or 0 for r, o in frame.items()})))
        for name, (attribute, value) in weakened.items():
            with self.subTest(name), patch.object(bios, attribute, value):
                self.assertGreater(self.violations(range(3000), first=True)[1], 0)


if __name__ == '__main__':
    unittest.main()
