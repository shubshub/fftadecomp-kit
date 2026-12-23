"""The s64 spline solver func_08008480 at count 3 as a summarised call.

The solver (src/08008480.c in the decomp) sets up a natural cubic spline: r0 = count, r1 = knots, r2 = values,
r3 = coefficients, first stack word = workspace.  An owner that passes it local arrays is refused inside it: the
walk admits no software float or division runtime as a buffer callee, and the solver indexes its arrays with the
count.  At a fixed count its control flow does not depend on the data, so its effect on the caller's frame is a
fixed footprint, which this module derives from the pinned bytes on every run and every replay.

``PIN`` holds every fact that is specific to the solver: its span and SHA-256, the count, the runtimes it calls and
the footprint the run has to reproduce.  Three steps use it:

* ``runtime_images``: ``software_double_profile.prove_wide_closure`` proves that ``__muldi3`` and ``__divdi3``
  restore SP and R4-R11 and write no caller memory.  It does not say what they leave behind, and both save registers
  that hold the solver's cursors, so a dataflow over the same pinned bodies derives an exit image for each: which of
  R0-R3, R12 and LR, and which words below its entry SP, may hold the caller's R4-R11 values at its return.  It joins
  by union, and refuses arithmetic on such a value, a write outside the frame and a read of a frame word that some
  path has not written;
* ``Run``: one symbolic execution of the solver with R0 = 3 and every other entry value symbolic.  It requires every
  branch to be decided by constants; every access to be one aligned word, through a region pointer plus a constant or
  in the solver's own frame; no pointer in arithmetic other than plus or minus a constant, in a compare, in ADCS, SBCS
  or RSBS, stored through a region or passed to a runtime; no read of an unwritten or released word, the fifth
  argument included; calls to the two runtimes only; and a return that restores SP, R4-R11 and the entry LR.  It reports
  the footprint and every register and stack word that still holds an entry value at the return;
* ``SplineSummaries.call``: the rule at a call site.

The rule applies to a BL whose operand is the solver, in the owner's walk or a walked callee's, when a region (r1-r3 or
the first stack word) is a tracked local address; every other call keeps the walk.  It requires:

1. r0 is the exact constant 3;
2. no local address in r0, r12 or LR, and no released forwarded word at the first stack word;
3. every word read or written through a tracked region is an allocated local word;
4. no such word holds a pointer, the outgoing argument words included;
5. the tracked regions do not overlap over the words they touch (the run assumed separate regions);
6. no register or word that holds a local address on some paths only;
7. a default forwarding proof whenever a word is released;
8. no reserved forwarded words in scope (the caller checks ``refuse_reserved_summary``);
9. none of the contexts the motion-wrapper summary excludes.

Afterwards r0-r3, r12 and LR are clobbered, except that r3 returns the caller's r8 when that is a local address (the
solver restores r8 through r3).  Every word below the call's SP that still holds a local address comes back as a
released forwarded word (forwarded_slot_profile): a read of it refuses, and the report states that rule's premise.  The
R4-R11 watch (callee_saved_watch) still walks the solver itself for the caller's callee-saved local addresses.

Not proved, and stated in the report (``PREMISE``): that the solver and its runtimes terminate, and any numeric result.
"""
import collections
import hashlib
import json

from capstone import CS_ARCH_ARM, CS_MODE_THUMB, Cs

import match
from motion_wrapper_summary_profile import HIGH, REGISTER_NUMBER, condition

NAME = 'pinned-spline-solver-summary-v1'
Pin = collections.namedtuple('Pin', 'address end sha256 count runtimes footprint')
WORDS_24 = tuple(range(0, 24, 4))
WORKSPACE = (0, 4, 8, 12, 32, 36, 40, 44)
# footprint: {region: (byte offsets of the words read, of the words written)}.  R1-R3 are the regions passed in
# registers, W0 the one passed in the first stack word.
PIN = Pin(address=0x08008480, end=0x080086CE,
          sha256='fcce05c7af3445b6cbeabf467dbb617f220c7a10133645f58abed096a62b724e', count=3,
          runtimes=(0x08142280, 0x08142A20),       # __divdi3, __muldi3
          footprint={'R1': (WORDS_24, ()), 'R2': (WORDS_24, ()), 'R3': (WORDS_24, WORDS_24), 'W0': (WORKSPACE, WORKSPACE)})
REGIONS = ('R1', 'R2', 'R3', 'W0')
PREMISE = ('the solver and its s64 runtimes 0x08142280 and 0x08142A20 terminate; no numeric result and no defined '
           'result for a zero divisor is claimed')
MASK = 0xFFFFFFFF
NUMBER = ('n',)
STEP_BUDGET = 4096


class Policy:
    """The default-path rule's switch: disabled, a solver call is walked (and refused) as before."""
    enabled = True


POLICY = Policy()


def require(condition_, message):
    if not condition_:
        raise ValueError(f'spline summary: {message}')


# ---- exact semantics of the carry instructions -------------------------------------------------
def carry_op(mnemonic, a, b, carry):
    """(result, (N, Z, C, V)) of ADCS a,b / SBCS a,b / RSBS a,#0 (b ignored) with the carry flag in ``carry``."""
    if mnemonic == 'adcs':
        x, y, c = a, b, carry
    elif mnemonic == 'sbcs':
        x, y, c = a, ~b & MASK, carry
    elif mnemonic == 'rsbs':
        x, y, c = 0, ~a & MASK, 1
    else:
        raise ValueError(mnemonic)
    wide = x + y + c
    result = wide & MASK
    overflow = (~(x ^ y) & (x ^ result)) >> 31 & 1
    return result, (result >> 31, int(result == 0), wide >> 32, overflow)


# ---- the runtimes' exit images ------------------------------------------------------------------
N, OLD = ('n',), ('old',)


def runtime_images(rom, mapping, index):
    """{entry: dict(registers={number: atoms}, words={entry-SP offset: atoms})}; atoms are ('e', r) the caller's
    exact R4-R11 value, ('old',) a word left as it was, ('n',) anything else.  Refuses arithmetic on an R4-R11
    value, a write outside the frame and a read of a frame word that is not written on every path before."""
    import software_double_profile as double
    from analyze import refine_function
    double.prove_wide_closure(rom, mapping, index)       # identities, closed CFG, restoring returns, no caller writes
    entries, _ = double.indices(mapping, index)
    images = {}
    for start, end, _, _ in double.WIDE_IDENTITIES:
        body = rom[start - match.ROM_BASE:end - match.ROM_BASE]
        layout = refine_function(body, start, entries, max_bytes=end - start, max_instructions=1024,
                                 rom_end=match.ROM_BASE + len(rom))
        decoder = Cs(CS_ARCH_ARM, CS_MODE_THUMB)
        decoder.detail = True
        code = {i.address: i for a, b in layout['code_ranges']
                for i in decoder.disasm(body[int(a, 16) - start:int(b, 16) - start], int(a, 16))}
        images[start] = one_image(start, code, images)
    return images


def one_image(start, code, images):
    first = {n: frozenset([N]) for n in range(16) if n != 13}
    first.update({n: frozenset([('e', n)]) for n in range(4, 12)})
    states, pending = {start: (first, {}, 0)}, [start]
    exits = []

    def plain(value, where):
        require(all(atom == N for atom in value), f'runtime uses an R4-R11 value or frame address as a number at 0x{where:08X}')

    while pending:
        site = pending.pop()
        regs, words, sp = states[site]
        regs, words = dict(regs), dict(words)
        ins = code[site]
        name, ops = ins.mnemonic, ins.operands
        successors = [site + ins.size]
        numbers = [REGISTER_NUMBER[o.reg] for o in ops if o.type == match.ARM_OP_REG]

        def frame(value):
            """The one entry-SP offset ``value`` addresses, or None for a plain pointer."""
            found = [atom[1] for atom in value if atom[0] == 'sp']
            if not found:
                plain(value, site)
                return None
            require(len(value) == 1, f'runtime frame address is ambiguous at 0x{site:08X}')
            return found[0]

        def load(offset, width):
            word = offset - offset % 4
            require(sp <= offset and offset + width <= 0, f'runtime reads outside its frame at 0x{site:08X}')
            value = words.get(word)
            require(value is not None and OLD not in value, f'runtime reads an unwritten frame word at 0x{site:08X}')
            if width == 4:
                return value
            plain(value, site)
            return frozenset([N])

        def leave():
            require(sp == 0 and all(regs[n] == frozenset([('e', n)]) for n in range(4, 12)),
                    f'runtime return at 0x{site:08X} does not restore SP and R4-R11')
            exits.append(({n: regs[n] for n in (0, 1, 2, 3, 12, 14)}, dict(words)))
            return []

        if name == 'push':
            sp -= 4 * len(numbers)
            for slot, number in enumerate(sorted(numbers)):
                words[sp + 4 * slot] = regs[number]
        elif name == 'pop':
            target = False
            for slot, number in enumerate(sorted(numbers)):
                value = load(sp + 4 * slot, 4)
                if number == 15:
                    target = True
                else:
                    regs[number] = value
            sp += 4 * len(numbers)
            if target:
                successors = leave()
        elif name == 'bx' or name == 'mov' and numbers[0] == 15:
            successors = leave()
        elif name == 'bl':
            image = images[ops[0].imm]
            before, saved = dict(regs), dict(words)

            def through(atoms, old):
                out = set()
                for atom in atoms:
                    out |= before[atom[1]] if atom[0] == 'e' else old if atom == OLD else {atom}
                return frozenset(out)
            for number, atoms in image['registers'].items():
                regs[number] = through(atoms, frozenset([OLD]))
            for offset, atoms in image['words'].items():
                words[sp + offset] = through(atoms, saved.get(sp + offset, frozenset([OLD])))
        elif ins.id == match.ARM_INS_B:
            successors = [ops[0].imm] + ([] if ins.cc in (match.ARM_CC_AL, match.ARM_CC_INVALID) else successors)
        elif name in ('add', 'sub') and numbers[0] == 13 and len(numbers) == 1:
            sp += ops[-1].imm if name == 'add' else -ops[-1].imm
            require(sp <= 0, 'runtime SP rises above its entry')
        elif name in ('ldr', 'ldrb', 'ldrh', 'str', 'strb', 'strh'):
            width = 4 if name in ('ldr', 'str') else 2 if name.endswith('h') else 1
            mem = ops[1].mem
            base = REGISTER_NUMBER[mem.base]
            require(not mem.index, f'runtime register-indexed access at 0x{site:08X}')
            offset = None if base == 15 else sp if base == 13 else frame(regs[base])
            if name.startswith('ldr'):
                regs[numbers[0]] = frozenset([N]) if offset is None else load(offset + mem.disp, width)
            else:
                require(offset is not None and width == 4 and sp <= offset + mem.disp <= -4,
                        f'runtime writes outside its frame at 0x{site:08X}')
                words[offset + mem.disp] = regs[numbers[0]]
        elif name.startswith(('ldm', 'stm')):
            require(False, f'runtime block transfer at 0x{site:08X}')
        elif name in ('mov', 'movs') and len(numbers) == 2:
            regs[numbers[0]] = frozenset([('sp', sp)]) if numbers[1] == 13 else regs[numbers[1]]
        elif name in ('add', 'adds', 'sub', 'subs') and numbers and (numbers[-1] == 13 or any(
                atom[0] == 'sp' for atom in regs.get(numbers[-1], ()))) and ops[-1].type == match.ARM_OP_IMM:
            base = sp if numbers[-1] == 13 else frame(regs[numbers[-1]])
            regs[numbers[0]] = frozenset([('sp', base + (ops[-1].imm if name.startswith('add') else -ops[-1].imm))])
        elif name in ('adds', 'subs') and len(ops) == 3 and ops[2].type == match.ARM_OP_IMM and ops[2].imm == 0:
            regs[numbers[0]] = regs[numbers[1]]           # agbcc's register move
        else:
            read, written = ins.regs_access()
            for reg in read:
                if reg in REGISTER_NUMBER:
                    require(REGISTER_NUMBER[reg] < 13, f'runtime operand at 0x{site:08X}')
                    plain(regs[REGISTER_NUMBER[reg]], site)
            for reg in written:
                if reg in REGISTER_NUMBER:
                    require(REGISTER_NUMBER[reg] < 13, f'runtime result at 0x{site:08X}')
                    regs[REGISTER_NUMBER[reg]] = frozenset([N])
        for successor in successors:
            previous = states.get(successor)
            if previous is None:
                merged = (regs, words, sp)
            else:
                require(previous[2] == sp, f'runtime frame differs at a join at 0x{successor:08X}')
                old = frozenset([OLD])
                merged = ({n: previous[0][n] | regs[n] for n in regs},
                          {o: previous[1].get(o, old) | words.get(o, old) for o in {*previous[1], *words}}, sp)
            if merged != previous:
                states[successor] = merged
                pending.append(successor)
    require(exits, 'runtime has no return')
    old = frozenset([OLD])
    return dict(registers={n: frozenset().union(*(regs[n] for regs, _ in exits)) for n in (0, 1, 2, 3, 12, 14)},
                words={o: frozenset().union(*(words.get(o, old) for _, words in exits))
                       for o in sorted({o for _, words in exits for o in words})})


# ---- the solver's run ----------------------------------------------------------------------------
def names_in(value):
    """Entry names (and released keys) ``value`` holds or may hold."""
    if value is None:
        return frozenset()
    if value[0] == 't':
        return frozenset([value[1]])
    if value[0] == 'held':
        return frozenset().union(*(names_in(item) for item in value[1]))
    return frozenset()


class Run:
    """The pinned solver at count 3: one path, or a refusal."""

    def __init__(self, body, images, released=(), *, pin=None):
        self.pin = pin = pin or PIN
        self.body, self.images, self.entry = body, images, pin.address
        self.reads = {}       # entry name: {offset}
        self.writes = {}
        self.calls = []       # (site, target)
        self.release = None   # the ADD SP after which a word below SP held an entry value
        self.decoder = Cs(CS_ARCH_ARM, CS_MODE_THUMB)
        self.decoder.detail = True
        regs = {0: ('c', pin.count), 12: ('t', 'R12', 0), 14: ('t', 'LR', 0)}
        regs.update({n: ('t', f'R{n}', 0) for n in (1, 2, 3)})
        regs.update({n: ('t', f'S{n}', 0) for n in range(4, 12)})
        self.regs, self.sp, self.flags = regs, 0, None
        self.words = {position: ('t', f'rel:{position}', 0) for position in released}
        self.execute()

    def execute(self):
        pc = self.entry
        for _ in range(STEP_BUDGET):
            pc = self.step(pc)
            if pc is None:
                return
        raise ValueError('spline summary: step budget exhausted')

    def number(self, value, where):
        require(value is not None and value[0] in ('c', 'n'),
                f'a pointer or an unwritten word is used as a number at 0x{where:08X}')
        return value

    def step(self, pc):
        offset = pc - self.entry
        require(0 <= offset < len(self.body), f'0x{pc:08X} is outside the pinned solver')
        ins, = self.decoder.disasm(self.body[offset:offset + 4], pc, count=1)
        name, ops, regs, nxt = ins.mnemonic, ins.operands, self.regs, pc + ins.size
        reg = lambda operand: REGISTER_NUMBER[operand.reg]

        def get(operand):
            if operand.type == match.ARM_OP_IMM:
                return ('c', operand.imm & MASK)
            number = reg(operand)
            require(number != 15, f'PC operand at 0x{pc:08X}')
            return ('sp', self.sp) if number == 13 else regs[number]

        def put(operand, value):
            require(reg(operand) not in (13, 15), f'SP or PC written at 0x{pc:08X}')
            regs[reg(operand)] = value

        def frame_load(position):
            require(position % 4 == 0, f'unaligned frame read at 0x{pc:08X}')
            if position >= 0:
                require(position == 0, f'an argument word other than the fifth is read at 0x{pc:08X}')
                require(position not in self.words, f'the fifth argument is a released word at 0x{pc:08X}')
                return ('t', 'W0', 0)
            require(self.sp <= position, f'a word below SP is read at 0x{pc:08X}')
            value = self.words.get(position)
            require(value is not None and value[0] != 'held' and not any(
                n.startswith('rel:') for n in names_in(value)), f'an unwritten or released word is read at 0x{pc:08X}')
            return value

        def load(base, disp):
            if base[0] == 'sp':
                return frame_load(base[1] + disp)
            require(base[0] == 't' and base[1] in REGIONS, f'a load through no region at 0x{pc:08X}')
            self.reads.setdefault(base[1], set()).add(base[2] + disp)
            return NUMBER

        def store(base, disp, value):
            if base[0] == 'sp':
                position = base[1] + disp
                # A region pointer may be kept only in a whole word of the solver's own frame.
                require(position % 4 == 0 and self.sp <= position <= -4, f'a store outside the frame at 0x{pc:08X}')
                require(value[0] in ('c', 'n', 't'), f'an unsupported frame store at 0x{pc:08X}')
                self.words[position] = value
                return
            require(base[0] == 't' and base[1] in REGIONS, f'a store through no region at 0x{pc:08X}')
            self.number(value, pc)          # no pointer leaves through a region
            self.writes.setdefault(base[1], set()).add(base[2] + disp)

        if name == 'push':
            numbers = sorted(reg(o) for o in ops)
            self.sp -= 4 * len(numbers)
            for slot, number in enumerate(numbers):
                store(('sp', self.sp), 4 * slot, regs[number])
        elif name == 'pop':
            for slot, number in enumerate(sorted(reg(o) for o in ops)):
                require(number < 13, f'POP of PC at 0x{pc:08X}')
                regs[number] = frame_load(self.sp + 4 * slot)
            self.sp += 4 * len(ops)
        elif name in ('add', 'sub') and reg(ops[0]) == 13:
            require(ops[-1].type == match.ARM_OP_IMM, f'SP adjustment at 0x{pc:08X}')
            self.sp += ops[-1].imm if name == 'add' else -ops[-1].imm
            require(self.sp <= 0, f'SP above its entry at 0x{pc:08X}')
            if name == 'add' and self.release is None:
                self.release = pc
        elif name in ('mov', 'movs') and len(ops) == 2:
            put(ops[0], get(ops[1]))
            if name == 'movs':
                self.flags = None
        elif name in ('adds', 'add', 'subs', 'sub'):
            left, right = (get(ops[0]), get(ops[1])) if len(ops) == 2 else (get(ops[1]), get(ops[2]))
            sign = 1 if name.startswith('add') else -1
            if left[0] == 'c' and sign > 0:
                left, right = right, left
            if right[0] == 'c' and left[0] == 'c':
                value = ('c', (left[1] + sign * right[1]) & MASK)
            elif right[0] == 'c' and left[0] == 't':
                require(left[1] in REGIONS or not right[1], f'arithmetic on a non-region entry value at 0x{pc:08X}')
                signed = right[1] - (1 << 32) if right[1] >> 31 else right[1]
                value = ('t', left[1], left[2] + sign * signed)
            else:
                self.number(left, pc), self.number(right, pc)
                value = NUMBER
            put(ops[0], value)
            if name.endswith('s'):
                self.flags = None
        elif name in ('adcs', 'sbcs', 'rsbs', 'negs'):
            values = [self.number(get(o), pc) for o in ops]     # never a pointer
            if name in ('rsbs', 'negs'):
                require(name == 'negs' or len(ops) == 3 and values[2] == ('c', 0), f'RSBS form at 0x{pc:08X}')
                source = values[1]
                put(ops[0], ('c', carry_op('rsbs', source[1], 0, 1)[0]) if source[0] == 'c' else NUMBER)
            else:
                put(ops[0], NUMBER)         # the incoming carry is never known here
            self.flags = None
        elif name in ('lsls', 'lsrs', 'asrs', 'orrs'):
            values = [self.number(get(o), pc) for o in (ops if len(ops) == 2 else ops[1:])]
            if all(v[0] == 'c' for v in values) and name == 'lsls':
                put(ops[0], ('c', values[0][1] << values[1][1] & MASK if values[1][1] < 32 else 0))
            else:
                put(ops[0], NUMBER)
            self.flags = None
        elif name == 'cmp':
            left, right = get(ops[0]), get(ops[1])
            self.number(left, pc), self.number(right, pc)
            self.flags = ('cmp', left, right) if left[0] == right[0] == 'c' else None
        elif name in ('ldr', 'str'):
            mem = ops[1].mem
            require(not mem.index and REGISTER_NUMBER[mem.base] != 15 and not ins.writeback, f'memory form at 0x{pc:08X}')
            base = ('sp', self.sp) if REGISTER_NUMBER[mem.base] == 13 else regs[REGISTER_NUMBER[mem.base]]
            if name == 'ldr':
                put(ops[0], load(base, mem.disp))
            else:
                store(base, mem.disp, get(ops[0]))
        elif name in ('ldm', 'stm', 'ldmia', 'stmia'):
            require(ins.writeback and reg(ops[0]) not in [reg(o) for o in ops[1:]], f'block transfer at 0x{pc:08X}')
            base = get(ops[0])
            for slot, operand in enumerate(sorted(ops[1:], key=reg)):
                if name.startswith('ldm'):
                    put(operand, load(base, 4 * slot))
                else:
                    store(base, 4 * slot, get(operand))
            require(base[0] == 't', f'block transfer through the frame at 0x{pc:08X}')
            put(ops[0], ('t', base[1], base[2] + 4 * (len(ops) - 1)))
        elif name == 'bl':
            self.runtime(pc, ops[0].imm)
        elif name == 'bx':
            require(regs[reg(ops[0])] == ('t', 'LR', 0) and self.sp == 0 and all(
                regs[n] == ('t', f'S{n}', 0) for n in range(4, 12)), 'the return does not restore LR, SP and R4-R11')
            return None
        elif ins.id == match.ARM_INS_B:
            if ins.cc in (match.ARM_CC_AL, match.ARM_CC_INVALID):
                return ops[0].imm
            taken = condition(ins.cc, self.flags)
            require(taken is not None, f'a branch on data at 0x{pc:08X}')
            return ops[0].imm if taken else nxt
        else:
            raise ValueError(f'spline summary: unsupported instruction {name} {ins.op_str} at 0x{pc:08X}')
        return nxt

    def runtime(self, pc, target):
        require(target in self.pin.runtimes, f'a call to 0x{target:08X} at 0x{pc:08X}')
        for number in range(4):
            self.number(self.regs[number], pc)
        self.calls.append((pc, target))
        image = self.images[target]
        before = dict(self.regs)

        def through(atoms, old):
            values = {before[a[1]] if a[0] == 'e' else old if a == OLD else NUMBER for a in atoms} - {None}
            if not values or all(v[0] in ('c', 'n') for v in values):
                return NUMBER
            return values.pop() if len(values) == 1 else ('held', tuple(sorted(values, key=repr)))
        for number, atoms in image['registers'].items():
            self.regs[number] = through(atoms, NUMBER)
        for offset, atoms in image['words'].items():
            position = self.sp + offset
            value = through(atoms, self.words.get(position))
            if names_in(value):
                self.words[position] = value
            else:
                self.words.pop(position, None)

    def result(self):
        """(footprint, {register: value holding a name}, {entry-SP offset: value holding a name})."""
        require(all(self.regs[n][0] != 'sp' for n in (0, 1, 2, 3, 12, 14)) and
                all(v[0] != 'sp' for v in self.words.values()), 'the solver leaves one of its own frame addresses')
        footprint = {name: (tuple(sorted(self.reads.get(name, ()))), tuple(sorted(self.writes.get(name, ()))))
                     for name in sorted({*self.reads, *self.writes})}
        registers = {n: self.regs[n] for n in (0, 1, 2, 3, 12, 14) if names_in(self.regs[n]) - {'LR'}}
        words = {o: v for o, v in sorted(self.words.items()) if names_in(v) - {'LR'}}
        return footprint, registers, words


# ---- the rule at a call --------------------------------------------------------------------------
class SplineSummaries:
    """The solver summaries of one default stack-argument buffer proof: derivations and sites."""

    def __init__(self, rom, mapping, index):
        require(all(type(value) is bytes for value in (rom, mapping, index)),
                'immutable ROM, mapping and index snapshots are required')
        self.rom, self.mapping, self.index = rom, mapping, index
        self.images = None         # the runtimes' exit images, derived at the first summarised call
        self.derived = {}          # caller's released offsets: the run's report
        self.observations = {}

    @staticmethod
    def covers(target, arguments, incoming):
        """A BL to the solver in which a region is a tracked local address, which the walk always refuses."""
        return POLICY.enabled and target == PIN.address and (
            0 in incoming or any(match.ARM_REG_R0 + number in arguments for number in (1, 2, 3)))

    def derive(self, proof, released):
        body = self.rom[PIN.address - match.ROM_BASE:PIN.end - match.ROM_BASE]
        require(hashlib.sha256(body).hexdigest() == PIN.sha256, 'the solver differs from its pinned bytes')
        require(proof.span(PIN.address) == body, 'the mapped span is not the pinned solver')
        if self.images is None:
            self.images = runtime_images(self.rom, self.mapping, self.index)
        if released not in self.derived:
            run = Run(body, self.images, released)
            footprint, registers, words = run.result()
            require(footprint == PIN.footprint, f'the footprint differs: {footprint}')
            require({target for _, target in run.calls} == set(PIN.runtimes), 'the runtimes called differ')
            self.derived[released] = (footprint, registers, words, run.release)
        return self.derived[released]

    def call(self, proof, arguments, stack, incoming, protected, aliases, constants, site):
        """Apply the summary at one call.  ``arguments``: the caller-clobbered local addresses and the caller's
        released words; ``incoming``: its pointer-bearing stack argument words; ``protected``: the owner's
        pointer-bearing words; ``aliases``: the caller's alias state, for R4-R11.  Offsets are the owner's entry SP's."""
        r0, r12, link = match.ARM_REG_R0, match.ARM_REG_R12, match.ARM_REG_LR
        # Closure words (closure_slot_profile) exist only under word_provenance.
        require(proof.spline_summaries is self and proof.stack_arguments and not (
            proof.word_provenance or proof.callee_frames or proof.single_word_stores or
            proof.forwarded_stack_arguments and not proof.default_forwarding or
            proof.exact_alias_state_budget is not None or proof.bios_fill_proof is not None or
            proof.discarded_exit_scratch is not None or proof.runtime_summaries is not None),
            'the summary excludes word-provenance, callee-frame and other summary contexts')
        require(constants.get(r0) == PIN.count, f'the count in r0 is not the exact constant {PIN.count}')
        stale = match.stale_words(arguments)
        inherited = {position: arguments[key] for position, key in stale.items()}
        owner = {register: value for register, value in arguments.items() if register not in stale.values()}
        require(set(owner) <= {r0 + 1, r0 + 2, r0 + 3}, 'a local address in r0, r12 or lr')
        require(all(position >= 0 for position in incoming), 'a stack argument below the entry SP')
        footprint, registers, left, release = self.derive(proof, tuple(sorted(inherited)))
        holders = {f'R{register - r0}': value for register, value in owner.items()}
        if 0 in incoming:
            holders['W0'] = incoming[0]
        regions = dict(holders)
        holders.update({f'S{number}': aliases[register] for number, register in HIGH.items() if register in aliases})
        holders.update({f'rel:{position}': value for position, value in inherited.items()})
        touched = {}
        for name, base in regions.items():
            reads, writes = footprint[name]
            for word in sorted({*reads, *writes}):
                start = base + word
                proof.access(start, 4, stack)          # an allocated local word, aligned, never a saved register
                require(not any(start < slot + 4 and start + 4 > slot for slot in protected),
                        f'{name} reads or writes a pointer-bearing word')
                require(touched.setdefault(start, name) == name, f'{name} overlaps {touched[start]}')

        def held(value, what):
            """The local address ``value`` holds, None when it holds none; refuses one held on some paths only."""
            if not names_in(value) & set(holders):
                return None
            require(value[0] == 't', f'{what} may hold a local address on only some paths')
            return holders[value[1]] + value[2]
        result = {}
        for number, value in registers.items():
            address = held(value, f'r{number}')
            if address is not None:
                result[r0 + number if number < 4 else {12: r12, 14: link}[number]] = address
        released = {position: address for position, value in left.items()
                    if (address := held(value, f'the word at entry-SP{position:+d}')) is not None}
        if released:
            require(proof.default_forwarding, 'released words reach only the default forwarding proofs')
            # Recorded here too: a walked callee may end the words before the owner sees them.
            proof.forward_callee_releases.add((PIN.address, release))
            result.update({match.FORWARD_STALE_BASE + position: address for position, address in released.items()})
        proof.dependencies[PIN.address] = proof.span(PIN.address)
        record = dict(site=site, regions=sorted(regions.items()), released=sorted(released.items()),
                      returned=sorted((REGISTER_NUMBER[key], value) for key, value in result.items() if key >= 0))
        self.observations[canonical(record)] = record
        return proof.word_result(result, {})

    def snapshot(self):
        return dict(self.observations)

    def restore(self, saved):
        self.observations.clear()
        self.observations.update(saved)

    def evidence(self):
        import software_double_profile as double
        return dict(policy=NAME, solver=[PIN.address, PIN.end, PIN.sha256], count=PIN.count, premise=PREMISE,
                    runtimes=[list(row) for row in double.WIDE_IDENTITIES],
                    footprint=sorted([name, list(reads), list(writes)] for name, (reads, writes) in PIN.footprint.items()),
                    observations=[self.observations[key] for key in sorted(self.observations)])

    def lines(self):
        """The report lines: the summary, one per site, and the premise; none when no call was summarised."""
        if not self.observations:
            return []

        def text(pairs, form):
            return ' '.join(form(key, value) for key, value in pairs) or 'none'
        footprint = '; '.join(f'{name} reads {extents(reads)} writes {extents(writes)}'
                              for name, (reads, writes) in sorted(PIN.footprint.items()))
        out = [f'* buffer spline solver summary: `{NAME}`: 0x{PIN.address:08X} at count {PIN.count}, SHA-256 '
               f'`{PIN.sha256}`, executed from its pinned bytes; {footprint}']
        for record in self.evidence()['observations']:
            out.append(f"* buffer spline solver site: 0x{record['site']:08X}: regions "
                       + text(record['regions'], lambda name, base: f'{name}=entry-SP{base:+d}') + '; released '
                       + text(record['released'], lambda place, address: f'entry-SP{place:+d}=owner{address:+d}')
                       + '; returned ' + text(record['returned'], lambda number, address: f'r{number}=owner{address:+d}'))
        out.append(f'* buffer spline solver premise: {PREMISE}')
        return out


def extents(words):
    """Word offsets as byte ranges: (0, 4, 32) is ``[0,8) [32,36)``."""
    ranges = []
    for word in words:
        if ranges and ranges[-1][1] == word:
            ranges[-1][1] = word + 4
        else:
            ranges.append([word, word + 4])
    return ' '.join(f'[{low},{high})' for low, high in ranges) or 'none'


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'))
