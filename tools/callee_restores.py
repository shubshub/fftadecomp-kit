"""Which of R4-R11 a callee may hand back changed, proved from the callee's own ROM bytes.

"R4-R11 are callee-saved" is a promise of the ABI, not a fact about one callee.  A walk that keeps a value in
such a register over a call can ask here whether that callee keeps the promise.

The proof follows the entry values of R4-R11 and LR, and nothing else, through every path of the callee: which
register and which word of the callee's own frame holds which of them.  A copy (`mov`, `adds rd, rs, #0`), a
push or `str rd, [sp, #k]` and a pop or `ldr rd, [sp, #k]` move one; so agbcc's way of saving R8-R11 through low
registers is followed.  Every other write of a register or word ends what it held, a join keeps what both paths
agree on, and a nested call ends R0-R3, R12 and LR, what the nested callee may change, and the words it may
write.  A register is unchanged when every return finds its own entry value in it.  A return is a branch to the
entry LR with SP where it was on entry.

Code that the walk cannot follow proves nothing, and then every register counts as changed: any other indirect
branch, a jump table, the address of a local, an SP that is not adjusted by a constant, recursion, a callee
without a mapped span, a SWI (that the BIOS keeps R4-R11 is a GBATEK premise, not a proof).

What the proof takes for granted: a store through an address that the callee received or read from memory does
not reach the callee's own frame, as in every buffer walk (the frame premise).

A callee that divides through the BIOS can be asked about with ``swis=(6,)``.  The proof without it comes first.
Only if that refuses is SWI 6 followed, and only in a function whose bytes are those of a pinned division wrapper
(``bios_wrapper_summary_profile.WRAPPERS``).  The answer then names each (function, SWI) it relied on in ``swis``,
and the report must state SWI_PREMISE for them.
"""
import collections
import weakref

import armv4t
import bios_wrapper_summary_profile as bios
import match
import stack_index_frame_words_profile as frame_words

REGISTERS = frozenset(range(4, 12))
# changed: the numbers in 4-11 that may differ after the call; reason: why nothing is proved, or None;
# swis: the (function, SWI) pairs the answer relies on, none unless the question allowed the SWI.
Survival = collections.namedtuple("Survival", "changed reason swis")
DIVISION = 6
SWI_PREMISE = ("unproved premise: the BIOS division (SWI 6) returns to its wrapper with R4-R11, SP and LR as they were "
               "(GBATEK, BIOS Functions)")
MAX_CALLEES, MAX_STEPS = 64, 16384
_SCRATCH = frozenset({0, 1, 2, 3, 12, 14})
_answers = weakref.WeakKeyDictionary()


class Unproved(ValueError):
    """The walk cannot follow the callee."""


def survival(proof, target, swis=()):
    """What a call of ``target`` may do to R4-R11, in the ROM and mapping of ``proof`` (a BufferCallProof).
    ``swis``: () or (6,), the BIOS division, followed only where the proof without it refuses."""
    allowed = frozenset(swis)
    if not allowed <= {DIVISION}:
        raise ValueError("only SWI 6, the BIOS division, can be allowed")
    if allowed:
        plain = survival(proof, target)
        if plain.reason is None:
            return plain
    answers = _answers.setdefault(proof, {})
    if (target, allowed) in answers:
        return answers[target, allowed]
    # The base method: a proof's own span may count each function it is asked for as a dependency of the report.
    # The walk's budgets are its own too, so no answer depends on earlier questions.
    walk = _Walk(lambda address: match.BufferCallProof.span(proof, address), allowed)
    try:
        answer = Survival(walk.callee(target)[0], None, frozenset(walk.relied_on))
    except Unproved as refusal:
        answer = Survival(REGISTERS, str(refusal), frozenset())
    # An address outside the ROM has bytes only while the proof resolves it (iwram_image_profile): asked again.
    if walk.rom_only:
        answers[target, allowed] = answer
    return answer


class _Walk:
    def __init__(self, span, swis):
        self.span, self.known, self.active, self.steps = span, {}, set(), 0
        self.swis, self.relied_on, self.rom_only = swis, set(), True

    def callee(self, address):
        """(changed registers, bytes above its entry SP it may write through SP)."""
        self.rom_only &= address >= match.ROM_BASE
        if address not in self.known:
            if address in self.active:
                raise Unproved(f"callee 0x{address:08X} is recursive")
            if len(self.known) + len(self.active) >= MAX_CALLEES:
                raise Unproved("too many nested callees")
            self.active.add(address)
            self.known[address] = self.follow(address)
            self.active.discard(address)
        return self.known[address]

    def follow(self, address):
        name = f"callee 0x{address:08X}"
        try:
            data = bytes(self.span(address))
        except ValueError as error:
            raise Unproved(f"{name} has no mapped span ({error})") from None
        end = address + len(data)
        # Bytes of frame below the entry SP; (register, entry value it holds); (entry-SP offset, entry value).
        states = {address: (0, frozenset((n, n) for n in (*REGISTERS, 14)), frozenset())}
        pending, changed, above = [address], set(), 0
        while pending:
            site = pending.pop()
            self.steps += 1
            if self.steps > MAX_STEPS:
                raise Unproved("the callee walk is too long")
            depth, held, words = states[site]
            held, words = dict(held), dict(words)
            instruction, raw = self.decode(name, data, address, site)
            low = raw & 7
            successors = [site + instruction.size]
            returns = False
            if raw & 0xFE00 == 0xB400:                          # push
                pushed = [n for n in range(8) if raw >> n & 1] + [14] * (raw >> 8 & 1)
                depth += 4 * len(pushed)
                for position, register in enumerate(pushed):
                    self.move(words, 4 * position - depth, held.get(register))
            elif raw & 0xFE00 == 0xBC00:                        # pop
                popped = [n for n in range(8) if raw >> n & 1] + [15] * (raw >> 8 & 1)
                if 4 * len(popped) > depth:
                    raise Unproved(f"{name} pops past its entry SP")
                for position, register in enumerate(popped):
                    self.move(held, register, words.get(4 * position - depth))
                depth -= 4 * len(popped)
                returns = 15 in popped
                target = held.pop(15, None)
            elif raw & 0xFF00 == 0xB000:                        # add/sub sp, #imm
                depth += 4 * (raw & 127) * (1 if raw & 128 else -1)
                if depth < 0:
                    raise Unproved(f"{name} releases past its entry SP")
            elif raw & 0xF000 == 0x9000:                        # ldr/str rd, [sp, #imm]
                offset, register = 4 * (raw & 255) - depth, raw >> 8 & 7
                if raw & 0x800:
                    self.move(held, register, words.get(offset))
                else:
                    self.move(words, offset, held.get(register))
                    above = max(above, offset + 4)
            elif raw & 0xFF00 == 0x4700:                        # bx
                returns, target = True, held.get(raw >> 3 & 15)
            elif raw & 0xF800 == 0xF000:                        # bl
                inner = instruction.operands[0].imm
                lost, reach = self.callee(inner)
                held = {n: value for n, value in held.items() if n not in _SCRATCH | lost}
                words = {offset: value for offset, value in words.items() if offset >= reach - depth}
                above = max(above, reach - depth)
            elif raw & 0xFF00 == 0xDF00:                        # swi
                number = raw & 255
                if number not in self.swis or bios.WRAPPERS.get(address, ())[1:] != (number, data):
                    raise Unproved(f"{name} calls BIOS SWI {number}")
                self.relied_on.add((address, number))           # the premise: R4-R11, SP and LR are as before
            elif raw & 0xF000 == 0xD000:                        # conditional branch
                successors.append(site + 4 + 2 * ((raw & 255) - 2 * (raw & 128)))
            elif raw & 0xF800 == 0xE000:                        # b
                successors = [site + 4 + 2 * ((raw & 0x7FF) - 2 * (raw & 0x400))]
            else:
                read, written = ({frame_words.REGISTER.get(register, -1) for register in registers}
                                 for registers in instruction.regs_access())
                # `ldr rd, [pc, #imm]` and `add rd, pc, #imm` read PC for a constant; no other use of SP or PC.
                if raw & 0xF800 in (0x4800, 0xA000):
                    read -= {15}
                if {13, 15, -1} & (read | written):
                    raise Unproved(f"{name} uses SP or PC outside push, pop, constant adjustments and fixed slots")
                copied = None
                if raw & 0xFF00 == 0x4600:                      # mov rd, rs
                    copied = held.get(raw >> 3 & 15)
                elif raw & 0xFFC0 in (0x1C00, 0x0000):          # adds rd, rs, #0; movs rd, rs
                    copied = held.get(raw >> 3 & 7)
                for register in written - {16}:
                    self.move(held, register, copied)
            words = {offset: value for offset, value in words.items() if offset >= -depth}    # released words
            if returns:
                if target != 14 or depth:
                    raise Unproved(f"{name} leaves through an indirect branch that is not its return")
                changed |= {n for n in REGISTERS if held.get(n) != n}
                continue
            for successor in successors:
                if not address <= successor < end or successor % 2:
                    raise Unproved(f"{name} leaves its mapped span")
                state = depth, frozenset(held.items()), frozenset(words.items())
                before = states.get(successor)
                if before is not None:
                    if before[0] != depth:
                        raise Unproved(f"{name} joins different stack depths")
                    state = depth, before[1] & state[1], before[2] & state[2]
                if state != before:
                    states[successor] = state
                    pending.append(successor)
        return frozenset(changed), above

    @staticmethod
    def decode(name, data, address, site):
        """The ARMv4T instruction at ``site`` and its first halfword."""
        raw = int.from_bytes(data[site - address:site - address + 2], "little")
        size = 4 if raw & 0xF800 == 0xF000 else 2
        instruction = next(frame_words.DECODER.disasm(data[site - address:site - address + size], site, count=1), None)
        if instruction is None or instruction.size != size or \
                raw & 0xFF00 != 0xDF00 and not armv4t.instruction(instruction) or \
                size == 4 and instruction.id != match.ARM_INS_BL:
            raise Unproved(f"{name} reaches an instruction that is not ARMv4T Thumb")
        return instruction, raw

    @staticmethod
    def move(places, place, value):
        """``place`` now holds the entry value ``value``, or none that is followed (None)."""
        if value is None:
            places.pop(place, None)
        else:
            places[place] = value
