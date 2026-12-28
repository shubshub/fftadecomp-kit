"""Which of R4-R11 a callee may hand back changed, proved from the callee's own ROM bytes.

"R4-R11 are callee-saved" is a promise of the ABI, not a fact about one callee.  A walk that keeps a value in
such a register over a call can ask here whether that callee keeps the promise.

The proof follows the entry values of R4-R11 and LR through every path of the callee: which register and which
word of the callee's own frame holds which of them.  A copy (`mov`, `adds rd, rs, #0`), a push or
`str rd, [sp, #k]` and a pop or `ldr rd, [sp, #k]` move one; so agbcc's way of saving R8-R11 through low
registers is followed.  Every other write of a register or word ends what it held, a join keeps what both paths
agree on, and a nested call ends R0-R3, R12 and LR, what the nested callee may change, and the words it may
write.  A register is unchanged when every return finds its own entry value in it.  A return is a branch to the
entry LR with SP where it was on entry.

It also follows constants (`movs`, a word of the ROM) and the addresses that the callee forms from SP.  Such an
address may be copied to another register, moved by a constant, and used as the address of a load or store at a
known place in the callee's own frame, or of a load of a stack argument.  That a register may hold one is never
forgotten: two paths that disagree leave an address at an unknown place.  Any other use of one proves nothing,
storing it anywhere included, and neither does a call or a return while a register may still hold one.  So no
word ever holds an address of the callee's frame, and nobody else has one.

A call of a `_call_via_rN` thunk while rN holds a constant is a call of the function that the constant names.

Code that the walk cannot follow proves nothing, and then every register counts as changed: any other indirect
branch, a jump table, the address of a local used in any other way, an SP that is not adjusted by a constant,
recursion, a callee without a mapped span, a SWI (that the BIOS keeps R4-R11 is a GBATEK premise, not a proof).

What the proof takes for granted: a store through an address that was not formed from SP does not reach the
callee's own frame, as in every buffer walk (the frame premise).

A callee that divides through the BIOS can be asked about with ``swis=(6,)``.  The proof without it comes first.
Only if that refuses is SWI 6 followed, and only in a function whose bytes are those of a pinned division wrapper
(``bios_wrapper_summary_profile.WRAPPERS``).  The answer then names each (function, SWI) it relied on in ``swis``,
and the report must state SWI_PREMISE for them.

The same holds with ``image=True`` for the routines that the game runs from IWRAM: a constant that names one is
followed into the bytes the boot code copied there (iwram_image_profile derives them from the ROM).  The answer
names each (call site, routine) in ``image``; the report must state that module's premise for them, as it does
for the calls in ``proof.iwram_image_calls``.  The image is derived for the question itself, whatever the proof
resolved before.
"""
import collections
import weakref

import armv4t
import bios_wrapper_summary_profile as bios
import iwram_image_profile as iwram_image
import match
import stack_index_frame_words_profile as frame_words

REGISTERS = frozenset(range(4, 12))
# changed: the numbers in 4-11 that may differ after the call; reason: why nothing is proved, or None;
# swis: the (function, SWI) pairs, and image: the (call site, IWRAM routine) pairs the answer relies on, none unless
# the question allowed them.
Survival = collections.namedtuple("Survival", "changed reason swis image", defaults=(frozenset(),))
DIVISION = 6
SWI_PREMISE = ("unproved premise: the BIOS division (SWI 6) returns to its wrapper with R4-R11, SP and LR as they were "
               "(GBATEK, BIOS Functions)")
MAX_CALLEES, MAX_STEPS = 64, 16384
_SCRATCH = frozenset({0, 1, 2, 3, 12, 14})
# What a register or word holds: the entry value of a register, as its number; (_CONSTANT, value); in a register also
# (_FRAME, offset from the entry SP, or None where it is not known).  Nothing is said of a place that holds anything else.
_CONSTANT, _FRAME = "constant", "frame"
# Bits 9-11 of a load or store with a register offset: (loads, bytes).
_INDEXED = ((False, 4), (False, 2), (False, 1), (True, 1), (True, 4), (True, 2), (True, 1), (True, 2))
_answers = weakref.WeakKeyDictionary()


class Unproved(ValueError):
    """The walk cannot follow the callee."""


def survival(proof, target, swis=(), image=False):
    """What a call of ``target`` may do to R4-R11, in the ROM and mapping of ``proof`` (a BufferCallProof).
    ``swis``: () or (6,), the BIOS division, and ``image``: the boot IWRAM image; both are followed only where the
    proof without them refuses."""
    allowed = frozenset(swis)
    if not allowed <= {DIVISION}:
        raise ValueError("only SWI 6, the BIOS division, can be allowed")
    if allowed or image:
        plain = survival(proof, target)
        if plain.reason is None:
            return plain
    answers = _answers.setdefault(proof, {})
    question = target, allowed, bool(image)
    if question in answers:
        return answers[question]
    # The base method: a proof's own span may count each function it is asked for as a dependency of the report.
    # The walk's budgets are its own too, so no answer depends on earlier questions.
    walk = _Walk(lambda address: match.BufferCallProof.span(proof, address), allowed, proof.rom,
                 iwram_image.image(proof) if image and iwram_image.applies(proof) else None)
    try:
        answer = Survival(walk.callee(target)[0], None, frozenset(walk.relied_on), frozenset(walk.image_calls))
    except Unproved as refusal:
        answer = Survival(REGISTERS, str(refusal), frozenset())
    # An address outside the ROM has bytes only while the proof resolves it (iwram_image_profile): asked again.
    if walk.rom_only:
        answers[question] = answer
    return answer


class _Walk:
    def __init__(self, span, swis, rom, image=None):
        self.span, self.rom, self.known, self.active, self.steps = span, rom, {}, set(), 0
        self.swis, self.relied_on, self.rom_only = swis, set(), True
        self.image, self.image_calls = image, set()

    def callee(self, address, code=None):
        """(changed registers, bytes above its entry SP it may write through SP).  ``code``: its bytes, where the
        walk has them from the boot image; otherwise the proof is asked."""
        self.rom_only &= address >= match.ROM_BASE or code is not None
        if address not in self.known:
            if address in self.active:
                raise Unproved(f"callee 0x{address:08X} is recursive")
            if len(self.known) + len(self.active) >= MAX_CALLEES:
                raise Unproved("too many nested callees")
            self.active.add(address)
            self.known[address] = self.follow(address, code)
            self.active.discard(address)
        return self.known[address]

    def called(self, name, site, target, held):
        """``callee`` for the function that the `bl` at ``site`` of ``target`` calls: through a thunk, the one its
        register names."""
        number = int.from_bytes(self.rom[target - match.ROM_BASE:target - match.ROM_BASE + 2], "little") >> 3 & 15
        if number == 14 or not match.thunk_is_call_via(self.rom, target, number):
            return self.callee(target)
        value = held.get(number)
        if not self.is_constant(value) or not value[1] & 1:
            raise Unproved(f"{name} calls through R{number}, which holds no one Thumb address")
        address = iwram_image.canonical(value[1]) & ~1
        if address >= match.ROM_BASE:
            return self.callee(address)
        if self.image is None or not self.image.contains(address):
            raise Unproved(f"{name} calls 0x{address:08X}, which is not in the ROM")
        self.image_calls.add((site, address))
        return self.callee(address, self.image.bytes_from(self.rom, address))

    def follow(self, address, code=None):
        name = f"callee 0x{address:08X}"
        try:
            data = bytes(self.span(address) if code is None else code)
        except ValueError as error:
            raise Unproved(f"{name} has no mapped span ({error})") from None
        end = address + len(data)
        # Bytes of frame below the entry SP; (register, what it holds); (entry-SP offset of a word, what it holds).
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
                self.no_address(name, "stores", held, pushed)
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
                    self.no_address(name, "stores", held, (register,))
                    self.move(words, offset, held.get(register))
                    above = max(above, offset + 4)
            elif raw & 0xFF00 == 0x4700:                        # bx
                returns, target = True, held.get(raw >> 3 & 15)
            elif raw & 0xF800 == 0xF000:                        # bl
                self.no_address(name, "calls with", held)
                lost, reach = self.called(name, site, instruction.operands[0].imm, held)
                held = {n: value for n, value in held.items() if n not in _SCRATCH | lost}
                words = {offset: value for offset, value in words.items() if offset >= reach - depth}
                above = max(above, reach - depth)
            elif raw & 0xFF00 == 0xDF00:                        # swi
                number = raw & 255
                if number not in self.swis or bios.WRAPPERS.get(address, ())[1:] != (number, data):
                    raise Unproved(f"{name} calls BIOS SWI {number}")
                self.no_address(name, "calls with", held)
                self.relied_on.add((address, number))           # the premise: R4-R11, SP and LR are as before
                held = {n: value for n, value in held.items() if n not in _SCRATCH - {14}}
            elif raw & 0xF000 == 0xD000:                        # conditional branch
                successors.append(site + 4 + 2 * ((raw & 255) - 2 * (raw & 128)))
            elif raw & 0xF800 == 0xE000:                        # b
                successors = [site + 4 + 2 * ((raw & 0x7FF) - 2 * (raw & 0x400))]
            else:
                self.step(name, instruction, raw, held, words, depth, data, address)
            words = {offset: value for offset, value in words.items() if offset >= -depth}    # released words
            if returns:
                if target != 14 or depth:
                    raise Unproved(f"{name} leaves through an indirect branch that is not its return")
                self.no_address(name, "returns with", held)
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
                    state = depth, self.join(before[1], state[1]), before[2] & state[2]
                if state != before:
                    states[successor] = state
                    pending.append(successor)
        return frozenset(changed), above

    def step(self, name, instruction, raw, held, words, depth, data, start):
        """An instruction that neither moves SP nor leaves the straight line: its effect on ``held`` and ``words``."""
        low, second = raw & 7, raw >> 3 & 7
        high, source = low | raw >> 4 & 8, raw >> 3 & 15
        place = size = None                                     # of a load or store that is not relative to SP
        loads = bool(raw & 0x800)
        if raw & 0xF800 == 0x4800:                              # ldr rd, [pc, #imm]
            return self.move(held, raw >> 8 & 7, self.word((instruction.address + 4 & ~3) + 4 * (raw & 255), data, start))
        if raw & 0xF800 == 0xA800:                              # add rd, sp, #imm
            return self.move(held, raw >> 8 & 7, (_FRAME, 4 * (raw & 255) - depth))
        if raw & 0xFF78 == 0x4668 and high not in (13, 15):     # mov rd, sp
            return self.move(held, high, (_FRAME, -depth))
        if raw & 0xFF78 == 0x4468 and high not in (13, 15) and self.is_constant(held.get(high)):     # add rd, sp
            return self.move(held, high, self.plus((_FRAME, -depth), held[high]))
        if raw & 0xFF00 == 0x4600 and not {high, source} & {13, 15}:    # mov rd, rs
            return self.move(held, high, held.get(source))
        if raw & 0xFFC0 == 0:                                   # movs rd, rs
            return self.move(held, low, held.get(second))
        if raw & 0xF800 == 0x2000:                              # movs rd, #imm
            return self.move(held, raw >> 8 & 7, (_CONSTANT, raw & 255))
        if raw & 0xFC00 == 0x1C00:                              # adds/subs rd, rs, #imm
            return self.move(held, low, self.plus(held.get(second), (_CONSTANT, (raw >> 6 & 7) * (-1 if raw & 0x200 else 1))))
        if raw & 0xF000 == 0x3000:                              # adds/subs rd, #imm
            number = raw >> 8 & 7
            return self.move(held, number, self.plus(held.get(number), (_CONSTANT, (raw & 255) * (-1 if raw & 0x800 else 1))))
        if 0x6000 <= raw < 0x9000:                              # ldr/str, ldrb/strb, ldrh/strh rd, [rs, #imm]
            size = {6: 4, 7: 1, 8: 2}[raw >> 12]
            place = self.plus(held.get(second), (_CONSTANT, (raw >> 6 & 31) * size))
        elif raw & 0xF000 == 0x5000:                            # the same with [rs, rt], and ldrsb, ldrsh
            loads, size = _INDEXED[raw >> 9 & 7]
            place = self.plus(held.get(second), held.get(raw >> 6 & 7))
        if size is not None:
            return self.access(name, held, words, depth, place, size, None if loads else held.get(low), low if loads else None,
                               data, start)
        read, written = ({frame_words.REGISTER.get(register, -1) for register in registers}
                         for registers in instruction.regs_access())
        if {13, 15, -1} & (read | written):
            raise Unproved(f"{name} uses SP or PC outside push, pop, constant adjustments and fixed slots")
        self.no_address(name, "computes with", held, read)
        for register in written - {16}:
            held.pop(register, None)

    def access(self, name, held, words, depth, place, size, stored, loaded, data, start):
        """A load into the register ``loaded``, or a store of ``stored`` where that is None."""
        if self.is_frame(stored):
            raise Unproved(f"{name} stores an address of its own frame")
        if not self.is_frame(place):
            if loaded is not None:
                self.move(held, loaded, self.word(place[1], data, start) if size == 4 and self.is_constant(place) else None)
            return
        offset = place[1]
        # Its incoming stack arguments lie above the entry SP: they may be read there, not written.
        if offset is None or offset % size or offset < -depth or loaded is None and offset > -size:
            raise Unproved(f"{name} uses an address of its own frame at a place that is unknown or outside it")
        if loaded is not None:
            self.move(held, loaded, words.get(offset) if size == 4 else None)
        else:
            self.move(words, offset & ~3, stored if size == 4 else None)

    def word(self, address, data, start):
        """The constant that a load of the word at ``address`` gives, or None: only ROM and the callee itself have one."""
        for content, base in (data, start), (self.rom, match.ROM_BASE):
            if address % 4 == 0 and base <= address <= base + len(content) - 4:
                return _CONSTANT, int.from_bytes(content[address - base:address - base + 4], "little")
        return None

    @classmethod
    def plus(cls, first, second):
        """The sum of what two places hold."""
        if cls.is_constant(first):
            first, second = second, first
        if cls.is_frame(first) or cls.is_frame(second):
            if not cls.is_constant(second) or first[1] is None:
                return _FRAME, None
            return _FRAME, (first[1] + second[1] + 0x80000000) % 0x100000000 - 0x80000000
        if not cls.is_constant(second):
            return None
        if cls.is_constant(first):
            return _CONSTANT, (first[1] + second[1]) % 0x100000000
        return first if second[1] == 0 else None                # an entry value plus 0

    @staticmethod
    def is_frame(value):
        return type(value) is tuple and value[0] == _FRAME

    @staticmethod
    def is_constant(value):
        return type(value) is tuple and value[0] == _CONSTANT

    @classmethod
    def join(cls, first, second):
        """What two paths agree on in the registers; an address of the frame on either path stays one."""
        first, second = dict(first), dict(second)
        joined = {}
        for place in first.keys() | second.keys():
            one, other = first.get(place), second.get(place)
            if one != other:
                one = (_FRAME, None) if cls.is_frame(one) or cls.is_frame(other) else None
            cls.move(joined, place, one)
        return frozenset(joined.items())

    @classmethod
    def no_address(cls, name, act, held, registers=range(15)):
        if any(cls.is_frame(held.get(register)) for register in registers):
            raise Unproved(f"{name} {act} an address of its own frame")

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
        """``place`` now holds ``value``, or nothing that is followed (None)."""
        if value is None:
            places.pop(place, None)
        else:
            places[place] = value
