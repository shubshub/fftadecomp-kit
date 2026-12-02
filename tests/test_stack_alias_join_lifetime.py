"""Differing join aliases may disappear only after an all-path overwrite proof."""
import subprocess
import unittest
from unittest import mock

import test_buffer_index as fixtures

match = fixtures.match
BASE = fixtures.BASE


class StackAliasJoinLifetimeTests(unittest.TestCase):
    setUp = fixtures.BufferIndexTests.setUp

    def body(self, source):
        assembly = self.root / 'join.s'
        assembly.write_text('.syntax unified\n.arch armv4t\n.thumb\n.text\n'
                            '.global caller, caller_end\ncaller:\n' + source +
                            '\ncaller_end:\n.org 0x100\ncallee:\nbx lr\n')
        for command in (
            ['arm-none-eabi-as', '-mthumb-interwork', str(assembly), '-o', str(self.root / 'join.o')],
            ['arm-none-eabi-ld', '-Ttext=0x08000000', '-e', 'caller', str(self.root / 'join.o'),
             '-o', str(self.root / 'join.elf')],
            ['arm-none-eabi-objcopy', '-O', 'binary', '--only-section=.text',
             str(self.root / 'join.elf'), str(self.root / 'join.bin')],
        ):
            subprocess.run(command, check=True, capture_output=True)
        image = match.elf_image((self.root / 'join.elf').read_bytes())
        symbols = {row['name']: row['value'] for row in image['symbols']}
        data = (self.root / 'join.bin').read_bytes()[:symbols['caller_end'] - BASE]
        return data

    def joined(self, after='', first='mov r4, sp', second='movs r4, #0'):
        return ('push {r4, lr}\nsub sp, #4\ncmp r0, #0\nbeq scalar\n' + first +
                '\nb joined\nscalar:\n' + second + '\njoined:\n' + after +
                '\nadd sp, #4\npop {r4}\npop {r1}\nbx r1')

    def verify(self, source, engine=match):
        data = self.body(source)
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        calls = {i.address: i.operands[0].imm for i in decoder.disasm(data, BASE)
                 if match.CS_GRP_CALL in i.groups}
        return engine.verify_leaf_instructions(data, BASE, True, calls)

    def kill_proof(self, source, register=match.ARM_REG_R0 + 4):
        data = self.body(source)
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        return match.stack_alias_overwritten_before_use(data, BASE, BASE, register, decoder)

    def test_all_path_scalar_overwrite_and_saved_register_restore(self):
        for after in ('', 'movs r4, #7',
                      'cmp r0, #1\nbeq left\nmovs r4, #2\nb done\n'
                      'left:\nmovs r4, #3\ndone:'):
            with self.subTest(after=after):
                self.verify(self.joined(after))

    def test_differing_offsets_require_overwrite(self):
        self.verify(self.joined('movs r4, #1', second='add r4, sp, #4'))
        with self.assertRaises(ValueError):
            self.verify(self.joined('ldr r0, [r4]', second='add r4, sp, #4'))

    def test_one_unsafe_successor_does_not_erase_other_edge_alias(self):
        for after in ('cmp r0, #1\nbeq read_alias\nmovs r4, #0\nb after_read\n'
                      'read_alias:\nldr r0, [r4]\nafter_read:',
                      'cmp r0, #1\nbeq cleared\nstr r4, [r2]\n'
                      'cleared:\nmovs r4, #0'):
            with self.subTest(after=after), self.assertRaises(ValueError):
                self.verify(self.joined(after))

    def test_reads_stores_calls_and_interrupts_before_kill_are_not_dead(self):
        for before in ('ldr r0, [r4]', 'str r4, [r2]', 'movs r0, r4',
                       'adds r4, #1', 'bl callee', 'svc #0', 'push {r4}',
                       '.short 0xb600'):      # no ARM7TDMI instruction, nothing the disassembler decodes
            with self.subTest(before=before):
                self.assertFalse(self.kill_proof(before + '\nmovs r4, #0\nbx lr'))
                with self.assertRaises(ValueError):
                    self.verify(self.joined(before + '\nmovs r4, #0'))

    def test_return_unknown_jump_and_outside_body_refused(self):
        for source in ('bx lr', 'bx r3', 'b outside\nmovs r4, #0\noutside:\nbx lr', 'b .+0x200'):
            with self.subTest(source=source):
                self.assertFalse(self.kill_proof(source))
        for register in (match.ARM_REG_SP, match.ARM_REG_LR, match.ARM_REG_PC):
            self.assertFalse(self.kill_proof('movs r4, #0\nbx lr', register))

    def test_read_free_cycles_are_dead(self):
        # Liveness is a least fixpoint: a path that loops without reading the register never observes it.
        for source in ('loop:\ncmp r0, #0\nbeq killed\nb loop\nkilled:\nmovs r4, #0',    # 4bd28e996's cycle
                       'top:\nsubs r0, #1\nbne top\nmovs r4, #0',                            # back to the start
                       'loop:\nb loop',                                                  # never leaves
                       'outer:\nmovs r1, #2\ninner:\nsubs r1, #1\nbne inner\nsubs r0, #1\nbne outer\n'
                       'movs r4, #0',                                                     # nested loops
                       'loop:\ncmp r0, #0\nbeq skip\nmovs r4, #0\nskip:\nsubs r0, #1\nbne loop\nmovs r4, #1',
                       # two paths meeting before the write: one visit each
                       'cmp r0, #1\nbeq left\nmovs r0, #2\nb done\nleft:\nmovs r0, #3\ndone:\nmovs r4, #0'):
            with self.subTest(source=source):
                self.assertTrue(self.kill_proof(source))

    def test_cycles_that_can_observe_the_register_are_live(self):
        for source in ('loop:\nldr r0, [r4]\ncmp r0, #0\nbeq killed\nb loop\nkilled:\nmovs r4, #0',  # read inside
                       'loop:\ncmp r0, #0\nbeq skip\nmovs r4, #0\nskip:\nsubs r0, #1\nbne loop\nldr r1, [r4]',
                       # a write on some passes does not hide the read after the loop
                       'loop:\nsubs r0, #1\nbne loop\nbx lr',                                   # returns live
                       'loop:\nbl callee\nsubs r0, #1\nbne loop\nmovs r4, #0',                  # a call
                       'loop:\nsvc #6\nb loop',                                                 # a SWI
                       'loop:\ncmp r0, #0\nbne loop\nb .+0x200',                                # leaves the body
                       'loop:\nmov r8, r4\nsubs r0, #1\nbne loop\nmovs r4, #0'):               # a copy
            with self.subTest(source=source):
                self.assertFalse(self.kill_proof(source))
        # A result register at a return after a read-free loop: the return observes it.
        self.assertFalse(self.kill_proof('loop:\nsubs r1, #1\nbne loop\nbx lr', match.ARM_REG_R0))

    def test_matches_an_independent_liveness_solver_on_random_bodies(self):
        """Random bodies of hand-encoded Thumb instructions, every start, against a separate backward
        least-fixpoint liveness solver over the same CFG (no capstone, no assembler).  R4 is the register;
        an edge out of the body, a return and a SWI observe it."""
        import random
        rng = random.Random(0x588)
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        plain = {'write': 0x2401, 'read': 0x6820, 'update': 0x3401, 'other': 0x3101, 'compare': 0x2800,
                 'return': 0x4770, 'swi': 0xDF06}
        uses = {'read', 'update', 'return', 'swi'}
        compared = cycles = 0
        for _ in range(400):
            size = rng.randint(3, 12)
            kinds = [rng.choice(('write', 'read', 'update', 'other', 'other', 'compare', 'return', 'swi',
                                 'b', 'beq', 'beq', 'bne')) for _ in range(size)]
            targets = [rng.choice(range(size + 2)) for _ in range(size)]    # size and size+1 leave the body
            words, successors = [], []
            for index, (kind, target) in enumerate(zip(kinds, targets)):
                offset = (target - index - 2) * 2
                if kind == 'b':
                    words.append(0xE000 | (offset >> 1) & 0x7FF)
                    successors.append({target})
                elif kind in ('beq', 'bne'):
                    words.append(0xD000 | (kind == 'bne') << 8 | (offset >> 1) & 0xFF)
                    successors.append({target, index + 1})
                else:
                    words.append(plain[kind])
                    successors.append(set() if kind in ('return', 'swi') else {index + 1})
            data = b''.join(word.to_bytes(2, 'little') for word in words)
            # live(n): n uses R4, or n does not write it and some successor is live; outside the body is live.
            live, old_safe = [False] * size, [False] * size
            changed = True
            while changed:
                changed = False
                for index, kind in enumerate(kinds):
                    value = kind in uses or kind != 'write' and any(
                        target >= size or live[target] for target in successors[index])
                    # The earlier rule: safe when it writes, or when it observes nothing and every
                    # successor is safe (cycles never become safe).
                    safe = kind == 'write' or kind not in uses and bool(successors[index]) and all(
                        target < size and old_safe[target] for target in successors[index])
                    if (value, safe) != (live[index], old_safe[index]):
                        live[index], old_safe[index] = value, safe
                        changed = True
            for index in range(size):
                with self.subTest(kinds=kinds, targets=targets, start=index):
                    self.assertEqual(match.stack_alias_overwritten_before_use(
                        data, BASE, BASE + 2 * index, match.ARM_REG_R0 + 4, decoder), not live[index])
                compared += 1
                cycles += not live[index] and not old_safe[index]
        # The bodies exercise the change: starts that are dead only through a read-free cycle.
        self.assertGreater(cycles, 50)
        self.assertGreater(compared, 2000)

    def test_matches_an_independent_liveness_solver_with_calls_jumps_and_exit_sites(self):
        """The same comparison with BL pairs, `bx`, `pop {pc}`, `mov pc` (a table dispatch) and SWI among reads and
        writes of other registers, for low and high registers, with exit_sites and call_kill.  Every instruction's
        reads, writes and successors are written here by hand; a start may be the second half of a BL."""
        import random
        rng = random.Random(0x96680)
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        # word: (reads, writes)
        plain = {0x3501: ({5}, {5}), 0x2D00: ({5}, ()), 0x1C2E: ({5}, {6}), 0x9501: ({5}, ()), 0xB000: ((), ()),
                 0x4D01: ((), {5}), 0x0076: ({6}, {6}), 0x46AA: ({5}, {10}), 0x6818: ({3}, {0}), 0x9300: ({3}, ()),
                 0xB40F: ({0, 1, 2, 3}, ()), 0xC306: ({1, 2, 3}, {3})}
        jumps = {0x4770: ((), ()), 0x4708: ({1}, ()), 0x4718: ({3}, ()), 0xBD00: ((), ()), 0xBD08: ((), {3}),
                 0x4697: ({2}, ()), 0x469F: ({3}, ())}
        # Refused: 0xC30C, `stmia r3!, {r2, r3}`, stores its written-back base, which ARMv4T leaves unpredictable,
        # and 0xB600 is no instruction.
        swi, call, half, refused = 'swi', 'call', 'half', 'refused'
        tally = dict.fromkeys(('dead', 'live', 'dead by an exit site', 'dead by a call kill',
                               'pop {r3, pc} for r3'), 0)
        for _ in range(1200):
            size, register = rng.randint(3, 14), rng.choice((0, 1, 2, 3, 3, 4, 7, 8, 12))
            wanted = match.ARM_REG_R0 + register
            words, facts = [], []      # facts: (reads, writes, successors) or a kind that observes everything
            while len(words) < size:
                here, roll, target = len(words), rng.random(), rng.randint(-1, size)
                if roll < .24:
                    words.append(0xD000 | rng.randrange(14) << 8 | target - here - 2 & 0xFF)
                    facts.append(((), (), (target, here + 1)))
                elif roll < .32:
                    words.append(0xE000 | target - here - 2 & 0x7FF)
                    facts.append(((), (), (target,)))
                elif roll < .42:
                    words += [0xF000 | rng.randrange(2048), 0xF800 | rng.randrange(2048)]
                    facts += [call, half]
                elif roll < .54:
                    words.append(rng.choice(sorted(jumps)))
                    facts.append((*jumps[words[-1]], None))
                elif roll < .56:
                    words.append(rng.choice((0xDF05, 0xC30C, 0xB600)))
                    facts.append(swi if words[-1] == 0xDF05 else refused)
                elif roll < .70:
                    words.append(0x2000 | register << 8 if register < 8 else 0x4680 | register & 7)   # rN = 0 | r0
                    facts.append(((), {register}, (here + 1,)) if register < 8 else ({0}, {register}, (here + 1,)))
                elif roll < .76:
                    words.append(0x4600 | register << 3)                                             # mov r0, rN
                    facts.append(({register}, {0}, (here + 1,)))
                else:
                    words.append(rng.choice(sorted(plain)))
                    facts.append((*plain[words[-1]], (here + 1,)))
            data = b''.join(word.to_bytes(2, 'little') for word in words)
            exits = {index for index, word in enumerate(words) if word in jumps and rng.random() < .5}
            kills = {index for index, fact in enumerate(facts) if fact == call and rng.random() < .5}

            def solve(exits, kills):
                live, changed = [False] * len(words), True
                while changed:
                    changed = False
                    for index, fact in enumerate(facts):
                        if isinstance(fact, str):
                            value = not (fact == call and index in kills)
                        else:
                            reads, writes, following = fact
                            value = register in reads or register not in writes and (
                                index not in exits if following is None else
                                any(not 0 <= item < len(words) or live[item] for item in following))
                        if value and not live[index]:
                            live[index] = changed = True
                return live

            bare, left = solve((), ()), solve(exits, ())
            for used_exits, used_kills, live in (((), (), bare), (exits, (), left),
                                                 (exits, kills, solve(exits, kills))):
                kill = (lambda site, target, asked: asked == wanted and (site - BASE) // 2 in kills) \
                    if used_kills else None
                for index in range(len(words)):
                    with self.subTest(words=[f'{word:04X}' for word in words], register=register, start=index,
                                      exits=sorted(used_exits), kills=sorted(used_kills)):
                        self.assertEqual(match.stack_alias_overwritten_before_use(
                            data, BASE, BASE + 2 * index, wanted, decoder,
                            exit_sites=frozenset(BASE + 2 * item for item in used_exits), call_kill=kill),
                            not live[index])
                    tally['live' if live[index] else 'dead'] += 1
                    tally['dead by an exit site'] += used_exits != () and used_kills == () and \
                        bare[index] and not live[index]
                    tally['dead by a call kill'] += used_kills != () and left[index] and not live[index]
            tally['pop {r3, pc} for r3'] += sum(word == 0xBD08 and register == 3 for word in words)
        # Every outcome is exercised, not only the refusals.
        for name, least in (('dead', 3000), ('live', 10000), ('dead by an exit site', 300),
                            ('dead by a call kill', 200), ('pop {r3, pc} for r3', 20)):
            self.assertGreater(tally[name], least, (name, tally))

    def stack_walk(self, owner, *callees, plain=False):
        """The stack-argument walk of owner, or the plain walk match.py tries first, with callees at `callee`,
        `callee + 0x100`, ...: (proof, its lines)."""
        import json
        bodies = [self.body(source) for source in (owner, *callees)]
        rom = bytearray(0x100 * (len(bodies) + 1))
        for index, body in enumerate(bodies):
            self.assertLessEqual(len(body), 0x100)
            rom[0x100 * index:0x100 * index + len(body)] = body
        spans = [(BASE + 0x100 * index, BASE + 0x100 * index + len(body)) for index, body in enumerate(bodies)]
        mapping = json.dumps([dict(rom=f'0x{start:08X}', end=f'0x{end:08X}', mode='thumb')
                              for start, end in spans]).encode()
        options = {} if plain else dict(stack_arguments=True, dead_registers=True, forward_slots=True)
        proof = match.BufferCallProof(bytes(rom), mapping, loop_replay=True, bios_wrappers=True, **options)
        match.verify_leaf_instructions(bodies[0], BASE, True, buffer_proof=proof, call_resolver=proof.target,
                                       incoming_narrow_reads=True)
        self.assertTrue(proof.buffer_evidence())
        return proof, proof.loop_replay_lines()

    def keeping_r3(self):
        """The discharge refusing r3 alone, as it did for every register a read-free cycle carries."""
        real = match.stack_alias_overwritten_before_use

        def refuses_r3(data, address, successor, register, *args, **kwargs):
            return register != match.ARM_REG_R0 + 3 and real(data, address, successor, register, *args, **kwargs)

        return mock.patch.object(match, 'stack_alias_overwritten_before_use', refuses_r3)

    FRAME = ('push {r4, lr}\nsub sp, #16\nadds r4, r0, #0\nmovs r1, #0\nstr r1, [sp]\nstr r1, [sp, #4]\n'
             'str r1, [sp, #8]\nstr r1, [sp, #12]\n')
    LEAVE = '\nmovs r0, #0\nadd sp, #16\npop {r4}\npop {r1}\nbx r1'
    WRITER = 'movs r1, #0\nstr r1, [r0]\nbx lr'
    # r3 is sp+4 or sp+8 at `join`; a loop that never reads it follows, then it is written.
    SPLIT = (FRAME + 'cmp r4, #0\nbeq second\nadd r3, sp, #4\nb join\nsecond:\nadd r3, sp, #8\njoin:\nmovs r1, #3\n'
             'spin:\nsubs r1, #1\nbne spin\nmovs r3, #0\nmov r0, sp\nbl callee' + LEAVE)

    def test_a_callee_with_a_dead_register_at_a_loop_join_is_inspected(self):
        # The callee writes r0 before reading it, and its r3 holds one of two frame addresses round a loop that never
        # reads it.  Its inspection now passes that join, so the dead-register call rule, which takes a call to a
        # callee whose inspection refused, is not reached.
        owner = self.FRAME + 'mov r0, sp\nbl callee\nmov r0, sp\nbl callee + 0x100' + self.LEAVE
        callee = ('push {{r4, lr}}\nsub sp, #8\nmovs r0, #0\nmovs r1, #3\nadd r3, sp, #0\nagain:\n'
                  'subs r1, #1\nbeq out\ncmp r1, #2\nbne again\nadd r3, sp, #4\nb again\nout:\nmovs r3, #0\n{leaves}add sp, #8\npop {{r4}}\n'
                  'pop {{r1}}\nbx r1')
        rule = '* buffer dead register: `thumb-dead-stack-register-v1`'
        inspected, lines = self.stack_walk(owner, callee.format(leaves=''), self.WRITER)
        self.assertEqual([line for line in lines if line.startswith(rule)], [])
        self.assertIn(BASE + 0x100, inspected.dependencies)
        with self.keeping_r3():
            taken, lines = self.stack_walk(owner, callee.format(leaves=''), self.WRITER)
            self.assertEqual(len([line for line in lines if line.startswith(rule)]), 1)
            self.assertNotIn(BASE + 0x100, taken.dependencies)
        self.assertNotEqual(inspected.fingerprint(), taken.fingerprint())
        # An inspected callee answers for what it leaves in its registers; the call rule asked nothing of it.
        for leaves, reason in (('mov ip, sp\n', "r12 at a walked callee's return"),
                               ('mov r2, sp\n', 'released callee frame address reaches a call in R0-R3'),
                               ('mov r0, sp\n', 'local stack pointer escapes through a return register')):
            with self.subTest(leaves=leaves.strip()):
                with self.assertRaisesRegex(ValueError, reason):
                    self.stack_walk(owner, callee.format(leaves=leaves), self.WRITER)
                with self.keeping_r3():
                    _, lines = self.stack_walk(owner, callee.format(leaves=leaves), self.WRITER)
                self.assertEqual(len([line for line in lines if line.startswith(rule)]), 1)
        # An owner that writes r2 before its next call is not refused over a frame address left there.
        clears = owner.replace('bl callee\nmov r0, sp', 'bl callee\nmovs r2, #0\nmov r0, sp')
        self.assertNotEqual(clears, owner)
        _, lines = self.stack_walk(clears, callee.format(leaves='mov r2, sp\n'), self.WRITER)
        self.assertEqual([line for line in lines if line.startswith(rule)], [])
        self.assertEqual(len([line for line in lines if line.startswith('* buffer released scratch')]), 1)

    def test_the_plain_walk_admits_a_body_that_only_the_stack_argument_walk_carried(self):
        # match.py tries the plain walk first, so such a body is admitted there, under that walk's schema.
        callee = 'movs r1, #0\nstr r1, [r0]\nmovs r0, #0\nbx lr'      # leaves no frame address in r0
        proof, lines = self.stack_walk(self.SPLIT, callee, plain=True)
        self.assertIn(BASE + 0x100, proof.dependencies)
        self.assertEqual([line for line in lines if line.startswith('* buffer split join')], [])
        with self.keeping_r3():
            with self.assertRaisesRegex(ValueError, '^inconsistent stack aliases at control-flow join$'):
                self.stack_walk(self.SPLIT, callee, plain=True)
            _, lines = self.stack_walk(self.SPLIT, callee)
        self.assertEqual(len([line for line in lines if line.startswith('* buffer split join')]), 1)

    def test_the_stack_argument_walk_discharges_a_dead_register_before_it_splits_the_join(self):
        # r3 is sp+4 or sp+8 at `join`; a loop that never reads it follows, then it is written.  The split join
        # (stack-split-join-v1) can carry both offsets to that write, and did while the loop kept r3 live; the
        # dead register is dropped first, so the walk prints no split join line and has another fingerprint.
        rule = '* buffer split join: `stack-split-join-v1`'
        proof, lines = self.stack_walk(self.SPLIT, self.WRITER)
        self.assertEqual([line for line in lines if line.startswith(rule)], [])
        with self.keeping_r3():
            split, lines = self.stack_walk(self.SPLIT, self.WRITER)
        line, = [line for line in lines if line.startswith(rule)]
        self.assertIn('keeps r3 -20/-16 apart', line)
        self.assertNotEqual(proof.fingerprint(), split.fingerprint())

    def test_a_loop_carried_frame_address_dead_on_every_pass_is_discharged(self):
        # r3 holds a frame address on the passes through `add r3, sp, #0` only.  It differs at `skip` and at
        # the loop head; no pass reads it before that add rewrites it, and the exit writes it.
        loop = ('push {{r4, lr}}\nsub sp, #8\nmovs r1, #3\nloop:\ncmp r1, #2\nbne skip\nadd r3, sp, #0\n'
                'strh r1, [r3]\nskip:\nsubs r1, #1\nbne loop\n{after}\nadd sp, #8\npop {{r4}}\npop {{r1}}\nbx r1')
        self.verify(loop.format(after='movs r3, #0'))
        # Read after the loop on the pass that skipped the add: live, so the join keeps its refusal.
        with self.assertRaisesRegex(ValueError, '^inconsistent stack aliases at control-flow join$'):
            self.verify(loop.format(after='ldrh r0, [r3]\nmovs r3, #0'))

    def test_result_register_and_pointer_alias_remain_observed_at_exit(self):
        self.assertFalse(self.kill_proof('bx lr', match.ARM_REG_R0))
        with self.assertRaises(ValueError):
            self.verify(self.joined('movs r0, r4\nmovs r4, #0'))

    def test_equal_alias_joins_and_existing_scalar_cfg_unchanged(self):
        for source in ('movs r0, #1\nbx lr', 'push {lr}\nmovs r0, #2\npop {r1}\nbx r1',
                       self.joined('ldr r0, [r4]', second='mov r4, sp')):
            with self.subTest(source=source):
                self.verify(source)


if __name__ == '__main__':
    unittest.main(verbosity=2)
