"""The s64 spline solver func_08008480 summarised at count 3 (spline_summary_profile).

Four layers:

* hand-written Thumb stand-ins for the solver and its runtimes, at the pinned addresses with ``PIN`` patched to them,
  drive the exit images, the run and the rule in process, hostile variants included;
* the real pinned spans, read from ``FFTA_ROM`` into a synthetic ROM, with hand-written owners (skipped without it);
* the same spans executed in unicorn, compared with the run's report (skipped without unicorn);
* the decomp function the rule was built for, 080A0BB8, issued from an ``FFTA_ROOT`` checkout that carries its source.

No ROM-derived body or disassembly is checked in.
"""
import json
import os
from pathlib import Path
import random
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'tools'), str(ROOT / 'tests')]
from capstone import CS_ARCH_ARM, CS_MODE_THUMB, Cs

import match
import closure_slot_profile as closure
import data_buffer_profile as data_buffer
import forwarded_slot_profile as forwarded
import match_evidence as evidence
import software_double_profile as double
import spline_summary_profile as spline
import test_dead_stack_registers as base
from test_motion_wrapper_summary import approved_rom, compiler_present, decomp_root, replay_in_subprocess

SOLVER, DIV, MUL = 0x08008480, 0x08142280, 0x08142A20
OWNER = 0x08200000
NEST, REREAD, FORWARDER, LEAF, READER, MAYBE, WALKER, CALLBACK, KEEPER, RESERVER = (
    OWNER + 0x1000 * n for n in range(2, 12))

RET0 = [0xbc01, 0x4700]                              # pop {r0}; bx r0
VIA_R3, VIA_R4 = (match.RUNTIME_HELPERS[f'_call_via_{name}'] for name in ('r3', 'r4'))
PRO, EPI = [0xb510, 0xb098], [0xb018, 0xbc10, 0xbc02, 0x4708]     # push {r4, lr}; sub sp, #0x60 / its epilogue
WORKSPACE = [0xab08, 0x9300]                         # fifth argument = sp+0x20, which is owner entry SP-72
ZERO = [0x2100, 0x2200, 0x2300]                      # r1 = r2 = r3 = 0: regions the walk does not track
COUNT3 = [0x2003]
SP_DOWN = [0xb090, 0x9800, 0x2100, 0x7001, 0xb010]   # sub sp, #0x40; ldr r0, [sp]; strb 0, [r0]; add sp, #0x40


def recover(*between):
    """push {lr}; sub sp, #4; str r0, [sp]; ``between``; r2 = r3 = 0x02000000; r0 = 3; call the solver; return."""
    return [0xb500, 0xb081, 0x9000, *between, 0x2202, 0x0612, 0x2302, 0x061b, 0x2003, SOLVER, 0xb001, *RET0]


BODIES = {
    NEST: [0xb500, 0xb081, 0x9000, *ZERO, *COUNT3, SOLVER, 0xb001, *RET0],        # passes its r0 as the workspace
    REREAD: recover(0xb001, 0xb081),                                              # add sp, #4; sub sp, #4
    FORWARDER: [0xb500, 0xb090, 0x9000, 0xab04, 0x2100, 0x2200, *COUNT3, SOLVER, 0xb010, *RET0],   # r3 = its own sp+0x10
    LEAF: [0x2003, 0x4770],                                                       # returns 3
    READER: [0xb090, 0x9a00, 0xb010, 0x2000, 0x2200, 0x4770],                     # reads the word at entry SP-0x40
    # Keeps its r0 at [sp], overwrites it, then passes its own sp+0x10 to NEST.
    RESERVER: [0xb500, 0xb091, 0x9000, 0x2100, 0x9100, 0xa804, NEST, 0xb011, *RET0],
    MAYBE: [0xb500, 0xb09c, 0x981d, 0x9001, 0xb01c, *RET0],                       # leaves its fifth argument at -112
    WALKER: [0xb500, 0x6843, 0x6800, VIA_R3, *RET0],   # calls [r0, #4] with [r0]
    CALLBACK: [0x2100, 0x7001, 0x4770],
    KEEPER: [0xb510, 0xb081, 0x1c04, 0x9000, *ZERO, *COUNT3, SOLVER, 0xb001, 0xbc10, *RET0],   # its r0 also in r4
}
# A solver with the real one's shape: it keeps coefficients, values and workspace in its frame, subtracts two knots
# with SBCS, makes one call to each runtime and returns r8 through r3.
STAND = [
    ('push', 0xb5f0), ('r7=r8', 0x4647), ('push r8', 0xb480), ('frame', 0xb084), ('r4=count', 0x1c04), ('r5=knots', 0x1c0d),
    ('keep coefficients', 0x9300), ('keep values', 0x9201), ('r6=workspace', 0x9e0a), ('keep workspace', 0x9602),
    ('cmp', 0x2c02), ('bgt', 0xdc00), ('spin', 0xe7fe),
    ('knots+8', 0x68a8), ('knots+12', 0x68e9), ('knots+0', 0x682a), ('knots+4', 0x686b), ('subs', 0x1a80), ('sbcs', 0x4199),
    ('workspace+0', 0x6030), ('workspace+4', 0x6071), ('r2=values', 0x9a01), ('values+4', 0x6853), ('values+0', 0x6812),
    ('r4=1', 0x2401), ('rsbs', 0x4264), ('mul', MUL), ('r7=coefficients', 0x9f00), ('coefficients+0', 0x6038),
    ('coefficients+4', 0x6079), ('workspace+0 again', 0x6832), ('workspace+4 again', 0x6873), ('div', DIV),
    ('coefficients+8', 0x60b8), ('coefficients+12', 0x60f9), ('release', 0xb004), ('pop r8', 0xbc08), ('r8', 0x4698),
    ('pop', 0xbcf0), ('pop lr', 0xbc01), ('return', 0x4700)]
STAND_FOOTPRINT = {'R1': ((0, 4, 8, 12), ()), 'R2': ((0, 4), ()), 'R3': ((), (0, 4, 8, 12)), 'W0': ((0, 4), (0, 4))}
STAND_MUL = [0xb5f0, 0x2400, 0xbcf0, 0xbc02, 0x4708]                              # saves r4-r7
STAND_DIV = [0xb5f0, 0x4647, 0xb480, 0x2400, 0x46a0, 0xbc08, 0x4698, 0xbcf0, 0xbc02, 0x4708]   # and r8, through r3


def solver(**changes):
    """The stand-in's bytes, with named instructions replaced."""
    names = {name.replace(' ', '_').replace('+', '_').replace('=', '_'): i for i, (name, _) in enumerate(STAND)}
    tokens = [token for _, token in STAND]
    for name, value in changes.items():
        tokens[names[name]] = value
    return tokens


def image(start, tokens, images=()):
    raw = base.assemble(start, tokens)
    decoder = Cs(CS_ARCH_ARM, CS_MODE_THUMB)
    decoder.detail = True
    return spline.one_image(start, {ins.address: ins for ins in decoder.disasm(raw, start)}, dict(images))


def stand_images():
    return {MUL: image(MUL, STAND_MUL), DIV: image(DIV, STAND_DIV)}


def pin(tokens, **changes):
    import hashlib
    raw = base.assemble(SOLVER, tokens)
    return spline.PIN._replace(**{**dict(end=SOLVER + len(raw), sha256=hashlib.sha256(raw).hexdigest(),
                                         footprint=STAND_FOOTPRINT), **changes})


def owner(*parts):
    return [token for part in (PRO, *parts, EPI) for token in part]


def closure_owner(middle):
    """sp+0x20 = {&sp+0x10, CALLBACK}; ``middle``; WALKER(sp+0x20): the closure-slot retry admits it."""
    body = [*PRO, 0xa804, 0x9008, None, 0x9009, *middle, 0xa808, WALKER, *EPI]
    size = sum(4 if token is not None and token >= 0x08000000 else 2 for token in body)
    if size % 4:
        body, size = body + [0x46c0], size + 2
    body[4] = 0x4800 | (size - 12) // 4
    return body + [(CALLBACK | 1) & 0xffff, (CALLBACK | 1) >> 16]


class Rows:
    """A ROM and mapping built from bodies; ``rom`` and ``rows`` give the real spans when there are any."""

    def __init__(self, rom=b'', rows=()):
        self.rom, self.rows = rom, list(rows)

    def build(self, bodies):
        images = {address: base.assemble(address, tokens) for address, tokens in bodies.items()}
        size = max([len(self.rom), *(address - match.ROM_BASE + len(raw) for address, raw in images.items())])
        rom = bytearray(self.rom.ljust(size, b'\0'))
        rows = list(self.rows)
        for address, raw in sorted(images.items()):
            rom[address - match.ROM_BASE:address - match.ROM_BASE + len(raw)] = raw
            rows.append(dict(rom=f'0x{address:08X}', end=f'0x{address + len(raw):08X}', mode='thumb', kind='bl-target',
                             instrs=len(raw) // 2))
        rows.sort(key=lambda row: row['rom'])
        index = ''.join(f"{row['rom'][2:]} {row['end'][2:]} {int(row['end'], 16) - int(row['rom'], 16):5d} "
                        f"{row['instrs']:4d} return\n" for row in rows)
        return bytes(rom), json.dumps(rows).encode(), index.encode()


def walk(rows, bodies, code, *, forward_slots=True, retry=False):
    """The default stack-argument buffer walk of ``code`` at OWNER; the proof, or ValueError."""
    rom, mapping, index = rows.build({**bodies, OWNER: code})
    data, calls = base.assemble(OWNER, code), base.calls_of(OWNER, code)
    make = lambda: match.BufferCallProof(rom, mapping, stack_arguments=True, loop_replay=True, bios_wrappers=True,
                                         dead_registers=True, call_via_targets=True, forward_slots=forward_slots,
                                         copy_helper_index=index)
    run = lambda proof: match.verify_leaf_instructions(data, OWNER, True, calls, buffer_proof=proof)
    if retry:
        return closure.walk(make, run, data, OWNER, None, root=ROOT)[1]
    proof = make()
    run(proof)
    return proof


def record(proof):
    observation, = proof.spline_summaries.observations.values()
    return observation


class ExitImageTests(unittest.TestCase):
    """What a runtime leaves of its caller's R4-R11."""

    def test_saved_registers_and_the_r3_return(self):
        found = image(DIV, STAND_DIV)
        atom = lambda number: frozenset([('e', number)])
        self.assertEqual(found['registers'][3], atom(8))
        self.assertEqual({n for n, atoms in found['registers'].items() if atoms != frozenset([spline.N])}, {3})
        self.assertEqual({offset: atoms for offset, atoms in found['words'].items() if atoms != frozenset([spline.N])},
                         {-24: atom(8), -20: atom(4), -16: atom(5), -12: atom(6), -8: atom(7)})

    def test_a_word_written_on_one_path_may_keep_what_it_held(self):
        # sub sp, #4; cmp r0, #0; beq over the store; str r4, [sp]; add sp, #4; bx lr
        found = image(MUL, [0xb081, 0x2800, 0xd000, 0x9400, 0xb001, 0x4770])
        self.assertEqual(found['words'], {-4: frozenset([('e', 4), spline.OLD])})

    def test_a_register_that_differs_between_paths_keeps_both(self):
        # cmp r0, #0; beq over the move; mov r3, r8; bx lr, and the same with the move on the other path
        both = frozenset([('e', 8), spline.N])
        self.assertEqual(image(MUL, [0x2800, 0xd000, 0x4643, 0x4770])['registers'][3], both)
        self.assertEqual(image(MUL, [0x4643, 0x2800, 0xd000, 0x2300, 0x4770])['registers'][3], both)

    def test_a_nested_runtime_is_seen_through(self):
        inner = image(DIV, STAND_DIV)
        # push {r4, lr}; bl DIV; pop {r4}; pop {r1}; bx r1: DIV finds the caller's r8 still in r8
        found = image(MUL, [0xb510, DIV, 0xbc10, 0xbc02, 0x4708], {DIV: inner})
        self.assertEqual(found['registers'][3], frozenset([('e', 8)]))
        self.assertEqual(found['words'][-8 - 24], frozenset([('e', 8)]))

    def test_refusals(self):
        for what, tokens, message in (
                ('arithmetic on a caller register', [0x1960, 0x4770], 'uses an R4-R11 value'),          # adds r0, r4, r5
                ('an unwritten frame word', [0xb081, 0x9800, 0xb001, 0x4770], 'reads an unwritten frame word'),
                ('a store through a pointer', [0x6001, 0x4770], 'writes outside its frame'),            # str r1, [r0]
                ('a read above the entry SP', [0x9800, 0x4770], 'reads outside its frame'),
                ('r4 not restored', [0x2400, 0x4770], 'does not restore SP and R4-R11')):
            with self.subTest(what), self.assertRaisesRegex(ValueError, message):
                image(MUL, tokens)


class RunTests(unittest.TestCase):
    """The symbolic run on the stand-in solver."""

    def run_of(self, tokens, released=(), **changes):
        body = base.assemble(SOLVER, tokens)
        return spline.Run(body, stand_images(), released, pin=pin(tokens, **changes))

    def test_the_report(self):
        run = self.run_of(solver())
        footprint, registers, words = run.result()
        self.assertEqual(footprint, STAND_FOOTPRINT)
        self.assertEqual(registers, {3: ('t', 'S8', 0)})
        self.assertEqual(words, {
            -56: ('t', 'R1', 0), -52: ('t', 'W0', 0), -48: ('t', 'R3', 0), -64: ('t', 'S8', 0),      # left by the runtimes
            -40: ('t', 'R3', 0), -36: ('t', 'R2', 0), -32: ('t', 'W0', 0),                           # the solver's locals
            -24: ('t', 'S8', 0), -20: ('t', 'S4', 0), -16: ('t', 'S5', 0), -12: ('t', 'S6', 0), -8: ('t', 'S7', 0)})
        self.assertEqual([target for _, target in run.calls], [MUL, DIV])
        self.assertEqual(run.release, SOLVER + sum(4 if token >= 0x08000000 else 2 for token in solver()[:35]))

    def test_the_callers_released_words(self):
        _, _, words = self.run_of(solver(), (-400, -32)).result()
        self.assertEqual(words[-400], ('t', 'rel:-400', 0))          # below every frame: handed back
        self.assertEqual(words[-32], ('t', 'W0', 0))                 # written by the solver: ended

    def test_a_released_fifth_argument_refuses(self):
        with self.assertRaisesRegex(ValueError, 'the fifth argument is a released word'):
            self.run_of(solver(), (0,))

    def test_pointers_are_never_numbers(self):
        used = 'a pointer or an unwritten word is used as a number'
        for what, change in (('SBCS', dict(sbcs=0x41b1)), ('ADCS', dict(sbcs=0x4171)),             # sbcs / adcs r1, r6
                             ('RSBS', dict(rsbs=0x4274)),                                          # rsbs r4, r6, #0
                             ('CMP', dict(cmp=0x2e02)),                                            # cmp r6, #2
                             ('a store through a region', dict(workspace_0=0x6036)),               # str r6, [r6]
                             ('a runtime argument', dict(values_0=0x1c32))):                       # adds r2, r6, #0
            with self.subTest(what), self.assertRaisesRegex(ValueError, used):
                self.run_of(solver(**change))

    def test_adcs_on_numbers_runs(self):
        self.assertEqual(self.run_of(solver(sbcs=0x4159)).result()[0], STAND_FOOTPRINT)            # adcs r1, r3

    def test_control_flow_and_memory_refusals(self):
        for what, change, message in (
                ('a branch on data', dict(cmp=0x2800, r4_count=0x6808), 'a branch on data'),       # ldr r0, [r1]; cmp r0
                ('a branch after MOVS', dict(keep_workspace=0x2802, cmp=0x2100), 'a branch on data'),   # cmp r0, #2; movs r1
                ('another callee', dict(mul=MUL + 2), 'a call to 0x08142A22'),
                ('a sixth argument', dict(r6_workspace=0x9e0b), 'other than the fifth'),
                ('a word below SP', dict(r6_workspace=0x9e00, keep_coefficients=0x46c0), 'an unwritten or released word'),
                ('r8 not restored', dict(r8=0x4690), 'does not restore LR, SP and R4-R11'),
                ('an own frame address left behind', dict(coefficients_12=0x466a), 'one of its own frame addresses')):
            with self.subTest(what), self.assertRaisesRegex(ValueError, message):
                self.run_of(solver(**change)).result()

    def test_the_spin_at_a_small_count_exhausts_the_budget(self):
        with self.assertRaisesRegex(ValueError, 'step budget exhausted'):
            self.run_of(solver(), count=2)

    def test_a_pointer_a_runtime_returns_stays_a_pointer(self):
        # r8 holds the workspace at the DIV call, which returns it in r3; the next instruction stores r3 as a number.
        with self.assertRaisesRegex(ValueError, 'used as a number'):
            self.run_of(solver(rsbs=0x46b0, coefficients_12=0x60fb))                               # mov r8, r6; str r3


class StandInRuleTests(unittest.TestCase):
    """The rule at a call, with the stand-in solver pinned."""

    def setUp(self):
        self.tokens = solver()
        self.rows = Rows()
        self.enter(patch.object(spline, 'PIN', pin(self.tokens)))
        self.enter(patch.object(spline, 'runtime_images', lambda *snapshots: stand_images()))

    def enter(self, context):
        context.start()
        self.addCleanup(context.stop)

    def walk(self, *parts, **options):
        return walk(self.rows, {**BODIES, SOLVER: self.tokens}, owner(*parts), **options)

    def refuses(self, message, *parts, **options):
        with self.assertRaisesRegex(ValueError, message):
            self.walk(*parts, **options)

    def test_a_tracked_workspace(self):
        proof = self.walk(WORKSPACE, ZERO, COUNT3, [SOLVER])
        self.assertEqual(record(proof)['regions'], [('W0', -72)])
        self.assertEqual(record(proof)['released'], [(-52, -72), (-32, -72)])
        self.assertEqual(record(proof)['returned'], [])
        self.assertEqual(proof.dependencies[SOLVER], base.assemble(SOLVER, self.tokens))
        self.assertIn(forwarded.PREMISE_FIELD + forwarded.PREMISE, forwarded.lines(proof))

    def test_every_line_is_a_known_report_field(self):
        lines = self.walk(WORKSPACE, ZERO, COUNT3, [SOLVER]).spline_summaries.lines()
        self.assertEqual([line.split(': ')[0] for line in lines],
                         ['* buffer spline solver summary', '* buffer spline solver site', '* buffer spline solver premise'])
        self.assertTrue({line.split(': ')[0] for line in lines} <= set(data_buffer.FIELDS))
        self.assertIn('W0 reads [0,8) writes [0,8)', lines[0])
        self.assertIn('regions W0=entry-SP-72; released entry-SP-52=owner-72 entry-SP-32=owner-72; returned none', lines[1])

    def test_the_fingerprint_binds_the_evidence_only_when_used(self):
        used = self.walk(WORKSPACE, ZERO, COUNT3, [SOLVER])
        other = self.walk([0xab0a, 0x9300], ZERO, COUNT3, [SOLVER])                                # workspace sp+0x28
        self.assertNotEqual(used.fingerprint(), other.fingerprint())
        before = used.fingerprint()
        used.spline_summaries.restore({})
        self.assertNotEqual(used.fingerprint(), before)
        unused = self.walk([0x2000, LEAF])
        self.assertEqual(unused.spline_summaries.lines(), [])
        with patch.object(spline.SplineSummaries, 'evidence', side_effect=AssertionError):
            unused.fingerprint()

    def test_an_aborted_pass_leaves_no_observation(self):
        proof = self.walk(WORKSPACE, ZERO, COUNT3, [SOLVER])
        saved = proof._snapshot_ledgers()
        self.assertTrue(saved.spline)
        proof.spline_summaries.restore({})
        proof._restore_ledgers(saved)
        self.assertEqual(proof.spline_summaries.observations, saved.spline)
        self.assertEqual(match.LEDGER_KINDS['spline'], 'premise')

    def test_released_words_are_never_read(self):
        self.refuses('the owner moves SP down after a callee released', WORKSPACE, ZERO, COUNT3, [SOLVER], SP_DOWN)

    def test_words_holding_pointers_are_neither_read_nor_written(self):
        for what, setup in (('knots', [0x4669, 0x2200, 0x2300]), ('values', [0x2100, 0x466a, 0x2300]),
                            ('coefficients', [0x2100, 0x2200, 0x466b])):
            with self.subTest(what):                                                               # the region is sp
                self.refuses('reads or writes a pointer-bearing word', WORKSPACE, setup, COUNT3, [SOLVER])

    def test_overlapping_regions_refuse(self):
        self.refuses('overlaps', WORKSPACE, [0x2100, 0x2200], COUNT3, [SOLVER])                    # r3 = sp+0x20 too

    def test_a_region_past_the_frame_refuses(self):
        self.refuses('outside allocated local words', [0xab17, 0x9300], ZERO, COUNT3, [SOLVER])    # sp+0x5c

    def test_the_count_is_the_exact_constant(self):
        for what, count in (('2', [0x2002]), ('4', [0x2004]), ('3 + 1', [0x2003, 0x3001]), ('a result', [LEAF]),
                            ('3 or 4 at a join', [0x2c00, 0xd001, 0x2003, 0xe000, 0x2004])):
            with self.subTest(what):
                setup = [count, WORKSPACE, ZERO] if what == 'a result' else [WORKSPACE, ZERO, count]
                self.refuses('the count in r0 is not the exact constant 3', *setup, [SOLVER])
        self.assertTrue(record(self.walk(WORKSPACE, ZERO, [0x2c00, 0xd001, 0x2003, 0xe000, 0x2003], [SOLVER])))

    def test_a_local_address_in_r12_refuses(self):
        self.refuses('a local address in r0, r12 or lr', [0xab08, 0x469c], WORKSPACE, ZERO, COUNT3, [SOLVER])

    def test_a_released_word_as_the_fifth_argument(self):
        # REREAD releases the word it wrote sp+0x40 to and takes it back: it is at the solver's entry SP, still unwritten.
        self.refuses('the fifth argument is a released word', [0xa810, 0xa904, REREAD])
        walk(self.rows, {**BODIES, SOLVER: self.tokens, REREAD: recover()}, owner([0xa810, 0xa904, REREAD]))   # kept

    def test_a_word_a_runtime_may_overwrite(self):
        images = stand_images()
        images[MUL]['words'][-72] = frozenset([spline.N, spline.OLD])
        with patch.object(spline, 'runtime_images', lambda *snapshots: images):
            self.refuses('may hold a local address on only some paths',
                         WORKSPACE, ZERO, [MAYBE], ZERO, COUNT3, [SOLVER])

    def test_a_nested_call(self):
        proof = self.walk([0xa808, NEST])
        self.assertEqual(record(proof)['regions'], [('W0', -72)])
        self.assertIn((SOLVER, spline.Run(base.assemble(SOLVER, self.tokens), stand_images()).release),
                      proof.forward_callee_releases)
        self.refuses('the owner moves SP down after a callee released', [0xa808, NEST], SP_DOWN)

    def test_a_forwarders_reserved_words(self):
        self.refuses("a spline solver summary takes the forwarder's own frame address while words are reserved",
                     [0xa808, FORWARDER])
        self.refuses("a spline solver summary takes the forwarder's own frame address while words are reserved",
                     [0xa808, RESERVER])                                                           # at a nested call

    def test_a_proof_without_forwarded_slots(self):
        self.refuses('released words reach only the default forwarding proofs', WORKSPACE, ZERO, COUNT3, [SOLVER],
                     forward_slots=False)

    def test_closure_words_exclude_the_summary(self):
        bodies = {**BODIES, SOLVER: self.tokens, VIA_R3: [0x4718, 0x46c0]}
        walk(self.rows, bodies, closure_owner([]), retry=True)                                     # admitted alone
        with self.assertRaisesRegex(ValueError, 'excludes word-provenance'):
            walk(self.rows, bodies, closure_owner([0xa808, WALKER, 0xab0a, 0x9300, *ZERO, *COUNT3, SOLVER]), retry=True)

    def test_only_a_direct_call_with_a_tracked_region(self):
        with patch.object(spline.SplineSummaries, 'call', side_effect=AssertionError('summarised')):
            # No region tracked: a stale local address in r12 alone keeps the walk.
            self.refuses('buffer callee 0x08008480: ', [0xab08, 0x469c], ZERO, [0x9300], COUNT3, [SOLVER])
            # _call_via_r4 with r4 = the solver keeps the walk.
            head = [*PRO, *WORKSPACE, *ZERO, 0x4c04, 0x2003, VIA_R4, *EPI]                         # ldr r4, =solver
            with self.assertRaisesRegex(ValueError, 'buffer callee 0x08008480: '):
                walk(self.rows, {**BODIES, SOLVER: self.tokens, VIA_R4: [0x4720, 0x46c0]},
                     [*head, 0x46c0, (SOLVER | 1) & 0xffff, (SOLVER | 1) >> 16])

    def test_the_disabled_policy_walks_the_solver(self):
        with patch.object(spline.POLICY, 'enabled', False), \
                patch.object(spline.SplineSummaries, 'call', side_effect=AssertionError('summarised')), \
                self.assertRaisesRegex(ValueError, 'buffer callee 0x08008480: '):
            self.walk(WORKSPACE, ZERO, COUNT3, [SOLVER])

    def test_changed_solver_bytes_refuse(self):
        self.tokens = solver(r4_1=0x2402)
        self.refuses('the solver differs from its pinned bytes', WORKSPACE, ZERO, COUNT3, [SOLVER])

    def test_another_footprint_or_runtime_refuses(self):
        for change, message in ((dict(footprint={**STAND_FOOTPRINT, 'R2': ((0,), ())}), 'the footprint differs'),
                                (dict(runtimes=(DIV, MUL, MUL + 4)), 'the runtimes called differ')):
            with self.subTest(message), patch.object(spline, 'PIN', pin(self.tokens, **change)):
                self.refuses(message, WORKSPACE, ZERO, COUNT3, [SOLVER])


def real_rows():
    """The real ROM with rows for the solver and its runtimes only."""
    rom = approved_rom().read_bytes()
    spans = [(spline.PIN.address, spline.PIN.end, 287), *((start, end, count) for start, end, count, _ in double.WIDE_IDENTITIES)]
    return Rows(rom, [dict(rom=f'0x{start:08X}', end=f'0x{end:08X}', mode='thumb', kind='bl-target', instrs=count)
                      for start, end, count in spans])


def real_run(rows, released=()):
    rom, mapping, index = rows.build({})
    body = rom[spline.PIN.address - match.ROM_BASE:spline.PIN.end - match.ROM_BASE]
    return spline.Run(body, spline.runtime_images(rom, mapping, index), released)


@unittest.skipUnless(approved_rom(), 'FFTA_ROM required')
class RealBodyTests(unittest.TestCase):
    """The real solver and runtimes under hand-written owners."""

    @classmethod
    def setUpClass(cls):
        cls.rows = real_rows()

    def test_the_run(self):
        run = real_run(self.rows)
        footprint, registers, words = run.result()
        self.assertEqual(footprint, spline.PIN.footprint)
        self.assertEqual(registers, {3: ('t', 'S8', 0)})
        self.assertEqual(len(run.calls), 6)
        regions = {offset: value[1:] for offset, value in words.items() if value[1] in spline.REGIONS}
        self.assertEqual(regions, {-96: ('R2', 16), -92: ('R1', 0), -88: ('R3', 8), -84: ('W0', 8), -80: ('W0', 32),
                                   -68: ('R3', 0), -64: ('W0', 0), -60: ('W0', 24), -40: ('W0', 16), -36: ('R1', 16)})
        self.assertEqual({offset: value[1] for offset, value in words.items() if offset not in regions},
                         {-32: 'S8', -28: 'S9', -24: 'S10', -20: 'S4', -16: 'S5', -12: 'S6', -8: 'S7'})

    def test_owner_registers_the_solver_saves(self):
        proof = walk(self.rows, BODIES, owner(WORKSPACE, [0x1c1c], ZERO, COUNT3, [SOLVER]))        # r4 = sp+0x20
        self.assertIn((-20, -72), record(proof)['released'])
        # r8 = sp+0x20 comes back in r3; the owner clears it before it returns.
        code = [0xb510, 0x4644, 0xb410, 0xb098, *WORKSPACE, 0x4698, *ZERO, *COUNT3, SOLVER, 0x2300,
                0xb018, 0xbc10, 0x46a0, 0xbc10, 0xbc02, 0x4708]
        self.assertEqual(record(walk(self.rows, BODIES, code))['returned'], [(3, -76)])

    def test_a_later_callee_that_reads_a_released_word(self):
        for setup in ([*WORKSPACE, *ZERO, *COUNT3, SOLVER], [0xa808, KEEPER]):
            with self.subTest(setup[0]), self.assertRaisesRegex(ValueError, 'access to a released forwarded pointer word'):
                walk(self.rows, {**BODIES, READER: [0xb090 if setup[0] != 0xa808 else 0xb088, *BODIES[READER][1:2],
                                                    0xb010 if setup[0] != 0xa808 else 0xb008, *BODIES[READER][3:]]},
                     owner(setup, [0xa808, READER]))

    def test_changed_bytes_refuse(self):
        for what, start, message in (('solver', spline.PIN.address, 'the solver differs from its pinned bytes'),
                                     ('__divdi3', DIV, 'identity/count differs'), ('__muldi3', MUL, 'identity/count differs')):
            rom = bytearray(self.rows.rom)
            rom[start - match.ROM_BASE + 0x20] ^= 1
            with self.subTest(what), self.assertRaisesRegex(ValueError, message):
                walk(Rows(bytes(rom), self.rows.rows), BODIES, owner(WORKSPACE, ZERO, COUNT3, [SOLVER]))


def unicorn_present():
    try:
        import unicorn  # noqa: F401
    except ImportError:
        return False
    return True


@unittest.skipUnless(unicorn_present(), 'unicorn required')
class CarryInstructionTests(unittest.TestCase):
    """``carry_op`` against the instructions themselves."""

    def test_results_and_flags(self):
        from unicorn import UC_ARCH_ARM, UC_MODE_THUMB, Uc
        from unicorn.arm_const import UC_ARM_REG_CPSR, UC_ARM_REG_R0, UC_ARM_REG_R1
        machine = Uc(UC_ARCH_ARM, UC_MODE_THUMB)
        machine.mem_map(0x1000, 0x1000)
        codes = {'adcs': 0x4148, 'sbcs': 0x4188, 'rsbs': 0x4248}                                   # op r0, r1
        machine.mem_write(0x1000, struct.pack('<3H', *codes.values()))
        generator = random.Random(20261222)
        edge = (0, 1, 2, 0x7fffffff, 0x80000000, 0x80000001, 0xfffffffe, 0xffffffff)
        pairs = [(a, b) for a in edge for b in edge] + [(generator.getrandbits(32), generator.getrandbits(32)) for _ in range(2000)]
        for place, name in enumerate(codes):
            for a, b in pairs:
                for carry in (0, 1):
                    machine.reg_write(UC_ARM_REG_R0, a)
                    machine.reg_write(UC_ARM_REG_R1, b)
                    machine.reg_write(UC_ARM_REG_CPSR, machine.reg_read(UC_ARM_REG_CPSR) & 0x0fffffff | carry << 29)
                    machine.emu_start(0x1000 + 2 * place | 1, 0x1002 + 2 * place, count=1)
                    status = machine.reg_read(UC_ARM_REG_CPSR)
                    got = machine.reg_read(UC_ARM_REG_R0), tuple(status >> bit & 1 for bit in (31, 30, 29, 28))
                    wanted = spline.carry_op(name, b if name == 'rsbs' else a, 0 if name == 'rsbs' else b, carry)
                    self.assertEqual(got, wanted, (name, hex(a), hex(b), carry))


@unittest.skipUnless(unicorn_present() and approved_rom(), 'unicorn and FFTA_ROM required')
class ExecutedSolverTests(unittest.TestCase):
    """The real solver executed on random data leaves exactly what the run reports."""

    def test_footprint_words_and_registers(self):
        from unicorn import UC_ARCH_ARM, UC_HOOK_MEM_READ, UC_HOOK_MEM_WRITE, UC_MEM_WRITE, UC_MODE_THUMB, Uc
        from unicorn import arm_const as arm
        rows = real_rows()
        footprint, registers, words = real_run(rows).result()
        regions = dict(R1=0x02001000, R2=0x02002000, R3=0x02003000, W0=0x02004000)
        saved = {number: 0x02010000 + 0x1000 * number for number in range(4, 12)}
        names = {**regions, **{f'S{number}': value for number, value in saved.items()}}
        numbered = {number: getattr(arm, f'UC_ARM_REG_R{number}') for number in range(13)}
        entry, low, stop = 0x03007000, 0x03006000, 0x03008000
        machine = Uc(UC_ARCH_ARM, UC_MODE_THUMB)
        machine.mem_map(0x08000000, 0x1000000)
        machine.mem_write(0x08000000, rows.rom)
        machine.mem_map(0x02000000, 0x40000)
        machine.mem_map(0x03000000, 0x10000)
        seen, outside = {name: (set(), set()) for name in regions}, []

        def access(_, kind, address, size, value, __):
            region = next((name for name, start in regions.items() if start <= address < start + 0x1000), None)
            if region is not None:
                seen[region][kind == UC_MEM_WRITE].update(range(address - regions[region], address - regions[region] + size))
            elif 0x02000000 <= address < 0x02040000 or entry <= address < 0x03010000 and \
                    (kind == UC_MEM_WRITE or address != entry):
                outside.append((kind, hex(address)))
        machine.hook_add(UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, access)
        generator = random.Random(3)
        address_of = lambda value: names[value[1]] + value[2]
        in_ram = lambda value: 0x02000000 <= value < 0x02040000
        for _ in range(100):
            machine.mem_write(low, b'\xa5' * (entry - low))
            size = generator.choice((8, 20, 23))                    # no 32-bit half of the data looks like an address
            for start in regions.values():
                machine.mem_write(start, b''.join(struct.pack('<q', generator.getrandbits(size) + 1) for _ in range(16)))
            machine.mem_write(entry, struct.pack('<I', regions['W0']))
            for number, value in {0: 3, 1: regions['R1'], 2: regions['R2'], 3: regions['R3'], 12: 0, **saved}.items():
                machine.reg_write(numbered[number], value)
            machine.reg_write(arm.UC_ARM_REG_SP, entry)
            machine.reg_write(arm.UC_ARM_REG_LR, stop | 1)
            machine.emu_start(SOLVER | 1, stop, count=2000000)
            self.assertEqual(machine.reg_read(arm.UC_ARM_REG_PC) & ~1, stop)
            stack = struct.unpack(f'<{(entry - low) // 4}I', machine.mem_read(low, entry - low))
            self.assertEqual({low + 4 * i - entry: value for i, value in enumerate(stack) if in_ram(value)},
                             {offset: address_of(value) for offset, value in words.items()})
            self.assertEqual({number: value for number in (0, 1, 2, 3, 12)
                              if in_ram(value := machine.reg_read(numbered[number]))},
                             {number: address_of(value) for number, value in registers.items()})
        self.assertEqual(outside, [])
        spread = lambda offsets: {offset + byte for offset in offsets for byte in range(4)}
        self.assertEqual(seen, {name: (spread(reads), spread(writes)) for name, (reads, writes) in footprint.items()})


@unittest.skipUnless(approved_rom() and compiler_present(), 'FFTA_ROM, agbcc and ARM binutils required')
class DecompFunctionTests(unittest.TestCase):
    """080A0BB8 issued from an FFTA_ROOT checkout that carries its source."""

    def test_080A0BB8(self):
        address, game = 0x080A0BB8, decomp_root()
        if not any(path.name == f'{address:08X}.c' for path in evidence.source_paths(game, address)):
            self.skipTest(f'FFTA_ROOT has no source for {address:08X}')
        scratch = Path(os.environ.get('FFTA_TEST_SCRATCH', ROOT / 'build'))
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix='spline_', dir=scratch)
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        for path in (*evidence.source_paths(game, address), *(game / 'config').glob('*.json'), game / 'symbols/functions.txt'):
            target = root / path.relative_to(game)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
        rom = approved_rom().resolve()
        result = subprocess.run([sys.executable, str(ROOT / 'tools/match.py'), '--root', str(root), f'0x{address:08X}'],
                                capture_output=True, text=True, timeout=1800,
                                env=dict(os.environ, FFTA_ROM=str(rom), PYTHONDONTWRITEBYTECODE='1'))
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[-3000:])
        report = (root / f'docs/match/{address:08X}.md').read_text()
        site, = [line for line in report.splitlines() if line.startswith('* buffer spline solver site: ')]
        self.assertIn('0x080A0CE4: regions W0=entry-SP-108; released entry-SP-84=owner-100', site)
        self.assertIn(forwarded.PREMISE_FIELD + forwarded.PREMISE, report)
        self.assertTrue(replay_in_subprocess(root, address, report, rom))
        for what, changed in (('site', report.replace('released entry-SP-84=owner-100', 'released entry-SP-84=owner-96')),
                              ('premise', '\n'.join(line for line in report.splitlines()
                                                    if not line.startswith('* buffer spline solver premise')) + '\n')):
            with self.subTest(what):
                self.assertNotEqual(changed, report)
                self.assertFalse(replay_in_subprocess(root, address, changed, rom))


if __name__ == '__main__':
    unittest.main()
