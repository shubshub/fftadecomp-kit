"""Explicit conditional BIOS CpuSet fill source within a live local frame.

Only the source read is bounded here. The BIOS operation and ordinary return
are explicit premises, not consequences of the SWI wrapper's four bytes.
"""
import hashlib
import json
from capstone import CS_GRP_CALL
from capstone.arm_const import (ARM_CC_AL, ARM_CC_INVALID, ARM_OP_IMM,
    ARM_OP_MEM, ARM_OP_REG, ARM_REG_LR, ARM_REG_PC, ARM_REG_R0, ARM_REG_R12,
    ARM_REG_SP)

ADDRESS = 0x0814186C
NAME = 'func_0814186C'
WRAPPER = bytes.fromhex('0bdf7047')
SCHEMA = 'conditional-bios-cpuset-local-fill-source-v1'
CONTRACT = ('conditional returning GBA BIOS CpuSet fill boundary: bit24 selects '
            'one source unit, bit26 selects 16/32-bit width; local source span '
            'only, external destination is caller supplied; known bits in '
            'r4-r11 survive calls under the conditional ordinary returning ABI; '
            'no initialization, '
            'physical readability, physical nonalias, destination bounds, '
            'numeric result or termination theorem')
ZERO_EXTENSION_RULES = (
    'zero-extending-byte-load-and-bounded-multiply-v2: an LDRB result is '
    'zero above bit 7; MULS of values below 2**a and 2**b is below '
    '2**(a+b) when a+b<=32; LDRH is excluded (a misaligned halfword load '
    'rotates); no other instruction gains facts')
SPILL_RULES = (
    'spill-slot-bits-v1: LDR Rd,[SP,#k] has the known bits of the register the '
    'last STR Rn,[SP,#k] on every path stored, while nothing else can have '
    'written the word: the word is in the stack this function has allocated, '
    'SP has not changed, no address of the frame has been '
    'stored, left in a register at any other call, at a BX or at a SWI, or '
    'used with an unknown offset as the base or index of a store, no store '
    'through a frame address overlaps the word, and the only calls since are '
    'CpuSet calls whose R1 and R2 hold no frame address (GBATEK: CpuSet writes '
    'only at R1); a pointer the walk does not derive from SP is outside the '
    'frame under the frame premise of this report')
MASK = 0xFFFFFFFF
# State updates of one proof.  Of the ROM's functions 0x08092784 (7,226 instructions) needs the most: 8,164 for
# prove_bits and 8,629 for prove_spill_bits.
MAX_UPDATES = 16384
NUMBERED = tuple(ARM_REG_R0 + n for n in range(12)) + (ARM_REG_R12,)
# What a call may leave changed under the conditional ordinary returning ABI.
SCRATCH = {*NUMBERED[:4], ARM_REG_R12, ARM_REG_LR}
LOCAL_SOURCE_CONTRACT = (
    'bounded local fill source address is used only to read one initialized '
    'unit; no numeric source-pointer observation or retention; exact source '
    'content, destination and control; opaque outputs retain raw arguments; '
    'no physical readability, physical nonalias, destination extent or '
    'termination theorem')


class SpillSlotPolicy:
    """The one policy object of the spill-slot rule (SPILL_RULES): ``enabled = False`` restores
    every refusal it lifts."""
    enabled = True


SPILL_SLOT_POLICY = SpillSlotPolicy()


class ConditionalVolatileInterfaces:
    """Read sets under the explicitly selected, freshly checked fill premise.

    The SWI bytes do not prove the BIOS register interface. No guaranteed
    overwrite is asserted, so a later read of r3 still keeps its value live.
    Complete original-ELF admission remains the selected profile's job.
    The default/legacy selector authorizes only that register interface.
    BIOS_LOCAL_FILL_SELECTOR separately opts in to LOCAL_SOURCE_CONTRACT and
    authenticates its distinct native manifest before exposing that premise.
    """

    def __init__(self, ordinary, data, address, rom, mapping, index, objects, *,
                 selector=None):
        import owner_admission_profile as owner
        import named_data_buffer_profile as named
        selector = named.BIOS_FILL_SELECTOR if selector is None else selector
        if selector not in (named.BIOS_FILL_SELECTOR, named.BIOS_LOCAL_FILL_SELECTOR, named.BIOS_OVERWRITE_SELECTOR):
            raise ValueError('unknown conditional CpuSet semantic policy selector')
        manifest, _, _ = owner.preflight(data, address, rom, mapping, index,
                                         objects, selector=selector)
        fingerprint = hashlib.sha256(json.dumps(manifest, sort_keys=True,
            separators=(',', ':')).encode()).hexdigest()
        self.ordinary = ordinary
        self.local_fill_premise = (LOCAL_SOURCE_CONTRACT +
            '; native fill preflight SHA-256 ' + fingerprint
            if selector in (named.BIOS_LOCAL_FILL_SELECTOR, named.BIOS_OVERWRITE_SELECTOR) else None)
        self.conditional_premises = {NAME:
            'conditional returning CpuSet consumes only r0-r2; no guaranteed '
            'register overwrite; native fill preflight SHA-256 ' + fingerprint}

    def __call__(self, name):
        if name == NAME:
            return {'r0', 'r1', 'r2'}, set()
        return self.ordinary(name) if self.ordinary is not None else None


def scalar_control_words(instructions, edges, calls, partition, address):
    """Recognize literal words used solely as the actual CpuSet R2 control."""
    result = []
    register = ARM_REG_R0 + 2
    for word in partition['words']:
        if not word['load_sites'] or word['switch_word'] or not word['value'] & (1 << 24):
            continue
        sites = []
        for load in word['load_sites']:
            item = instructions[load]
            op = item.operands
            code = int.from_bytes(item.bytes, 'little')
            if item.size != 2 or code & 0xFF00 != 0x4A00 or \
                    item.mnemonic != 'ldr' or len(op) != 2 or \
                    op[0].type != ARM_OP_REG or op[0].reg != register or \
                    op[1].type != ARM_OP_MEM or op[1].mem.base != ARM_REG_PC or \
                    op[1].mem.index or item.writeback or \
                    ((load + 4) & ~3) + op[1].mem.disp != word['address']:
                break
            cursor, visited, use = load, {load}, None
            while len(edges[cursor]) == 1:
                successor = edges[cursor][0]
                if successor in visited or successor != cursor + instructions[cursor].size:
                    break
                visited.add(successor)
                following = instructions[successor]
                if successor in calls:
                    if calls[successor] == ADDRESS:
                        use = successor
                    break
                reads, writes = following.regs_access()
                if register in reads or register in writes:
                    break
                cursor = successor
            if use is None:
                break
            sites.append([load-address, use-address])
        if len(sites) == len(word['load_sites']):
            result.append([word['address']-address, word['value'], sites])
    return result


def saved_scalar_control_words(instructions, edges, calls, partition, address):
    """Closed linear scalar-only copies from a low callee-saved literal load."""
    result = []
    low_saved = set(range(ARM_REG_R0 + 4, ARM_REG_R0 + 8))
    arguments = set(range(ARM_REG_R0, ARM_REG_R0 + 4))
    control = ARM_REG_R0 + 2
    for word in partition['words']:
        if not word['load_sites'] or word['switch_word'] or not word['value'] & (1 << 24):
            continue
        observations = []
        for load in word['load_sites']:
            item = instructions[load]
            op = item.operands
            code = int.from_bytes(item.bytes, 'little')
            if item.size != 2 or code & 0xFC00 != 0x4C00 or item.mnemonic != 'ldr' or \
                    len(op) != 2 or op[0].type != ARM_OP_REG or \
                    op[0].reg != ARM_REG_R0 + ((code >> 8) & 7) or \
                    op[0].reg not in low_saved or op[1].type != ARM_OP_MEM or \
                    op[1].mem.base != ARM_REG_PC or op[1].mem.index or item.writeback or \
                    ((load + 4) & ~3) + op[1].mem.disp != word['address']:
                break
            aliases, cursor, visited, uses = {op[0].reg}, load, {load}, []
            valid = True
            while aliases:
                successor = cursor + instructions[cursor].size
                if edges[cursor] != (successor,) or successor in visited:
                    valid = False
                    break
                visited.add(successor)
                following = instructions[successor]
                if successor in calls:
                    if aliases & (arguments - {control}) or \
                            control in aliases and calls[successor] != ADDRESS:
                        valid = False
                        break
                    if control in aliases:
                        uses.append(successor - address)
                    # Exactly the existing conditional ordinary returning ABI.
                    aliases -= arguments
                else:
                    reads, writes = map(set, following.regs_access())
                    copied = None
                    if aliases & reads:
                        code = int.from_bytes(following.bytes, 'little')
                        if following.size == 2 and (code & 0xFF00 == 0x4600 or
                                                    code & 0xFFC0 == 0x1C00):
                            copied = transfer(following,
                                {reg: exact(word['value']) for reg in aliases}, b'', 0)
                        if copied is None or copied[0] not in low_saved | {control} or \
                                copied[1] != exact(word['value']):
                            valid = False
                            break
                    aliases -= writes
                    if copied is not None:
                        aliases.add(copied[0])
                cursor = successor
            if not valid or not uses:
                break
            observations.append([load - address, uses])
        if len(observations) == len(word['load_sites']):
            result.append([word['address'] - address, word['value'], observations])
    return result


def exact(value):
    value &= MASK
    return value, MASK ^ value


def known_width(bits):
    """Smallest w such that every bit from w upward is known zero."""
    width = 32
    while width and bits[1] >> (width - 1) & 1:
        width -= 1
    return width


def zero_extension_transfer(instruction, incoming, code, name):
    """Only the ARMv4T Thumb LDRB/MULS forms, decoded from their bytes."""
    op = instruction.operands
    if name == 'ldrb':
        if (code & 0xF800 == 0x7800 or code & 0xFE00 == 0x5C00) and \
                op and op[0].type == ARM_OP_REG and op[0].reg == ARM_REG_R0 + (code & 7) and \
                not instruction.writeback:
            return op[0].reg, (0, MASK ^ 0xFF)
    elif name == 'muls' and code & 0xFFC0 == 0x4340 and op and all(p.type == ARM_OP_REG for p in op):
        destination, source = ARM_REG_R0 + (code & 7), ARM_REG_R0 + ((code >> 3) & 7)
        if op[0].reg == destination and {p.reg for p in op} <= {destination, source}:
            width = known_width(incoming.get(destination, (0, 0))) + known_width(incoming.get(source, (0, 0)))
            return destination, (0, (MASK << width) & MASK if width <= 32 else 0)
    return None


def transfer(instruction, incoming, data, address, zero_extension=False):
    """Introduce bits only from authenticated native Thumb encodings."""
    if instruction.size != 2 or instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID):
        return None
    op = instruction.operands
    code = int.from_bytes(instruction.bytes, 'little')
    name = instruction.mnemonic
    if zero_extension:
        extended = zero_extension_transfer(instruction, incoming, code, name)
        if extended is not None:
            return extended
    if code & 0xF800 == 0x2000 and name == 'movs' and len(op) == 2 and \
            op[0].type == ARM_OP_REG and op[1].type == ARM_OP_IMM and \
            op[0].reg == ARM_REG_R0 + ((code >> 8) & 7) and op[1].imm == (code & 255):
        return op[0].reg, exact(op[1].imm)
    if code & 0xFF00 == 0x4600 and name == 'mov' and len(op) == 2 and \
            all(p.type == ARM_OP_REG for p in op):
        destination = ARM_REG_R0 + (code & 7) + ((code >> 4) & 8)
        source = ARM_REG_R0 + ((code >> 3) & 15)
        if (op[0].reg, op[1].reg) == (destination, source):
            return destination, incoming.get(source, (0, 0))
    if code & 0xFFC0 == 0x1C00 and name == 'adds' and len(op) == 3 and \
            op[0].type == op[1].type == ARM_OP_REG and op[2].type == ARM_OP_IMM and op[2].imm == 0:
        destination, source = ARM_REG_R0 + (code & 7), ARM_REG_R0 + ((code >> 3) & 7)
        if (op[0].reg, op[1].reg) == (destination, source):
            return destination, incoming.get(source, (0, 0))
    # ADDS/SUBS Rd, Rs, #imm3 and ADDS/SUBS Rd, #imm8: a carry can reach any
    # higher bit, so only an exact input gives a fact; anything else is unknown.
    kind = code & 0xFE00
    if kind in (0x1C00, 0x1E00) and name == ('adds' if kind == 0x1C00 else 'subs') and \
            len(op) == 3 and op[0].type == op[1].type == ARM_OP_REG and op[2].type == ARM_OP_IMM:
        destination, source = ARM_REG_R0 + (code & 7), ARM_REG_R0 + ((code >> 3) & 7)
        immediate, subtract = (code >> 6) & 7, kind == 0x1E00
    elif code & 0xF000 == 0x3000 and name == ('subs' if code & 0x0800 else 'adds') and \
            len(op) == 2 and op[0].type == ARM_OP_REG and op[1].type == ARM_OP_IMM:
        destination = source = ARM_REG_R0 + ((code >> 8) & 7)
        immediate, subtract = code & 255, bool(code & 0x0800)
    else:
        destination = None
    if destination is not None:
        if (op[0].reg, op[1].reg if len(op) == 3 else source, op[-1].imm) != \
                (destination, source, immediate):
            return None
        ones, zeros = incoming.get(source, (0, 0))
        if ones | zeros != MASK or ones & zeros:
            return destination, (0, 0)
        return destination, exact(ones - immediate if subtract else ones + immediate)
    kind = code & 0xF800
    if kind in (0x0000, 0x0800) and name in ('lsls', 'lsrs') and len(op) == 3 and \
            op[0].type == op[1].type == ARM_OP_REG and op[2].type == ARM_OP_IMM:
        destination, source = ARM_REG_R0 + (code & 7), ARM_REG_R0 + ((code >> 3) & 7)
        shift = (code >> 6) & 31
        if kind == 0x0800 and shift == 0:
            shift = 32
        if (op[0].reg, op[1].reg, op[2].imm) == (destination, source, shift) and \
                name == ('lsls' if kind == 0 else 'lsrs'):
            ones, zeros = incoming.get(source, (0, 0))
            bits = (((ones << shift) & MASK, ((zeros << shift) | ((1 << shift)-1)) & MASK)
                    if kind == 0 else (ones >> shift, (zeros >> shift) | (MASK ^ (MASK >> shift))))
            return destination, bits
    kind = code & 0xFFC0
    if kind in (0x4000, 0x4300, 0x4380) and name == {0x4000:'ands', 0x4300:'orrs', 0x4380:'bics'}[kind] and \
            len(op) == 2 and all(p.type == ARM_OP_REG for p in op):
        destination, source = ARM_REG_R0 + (code & 7), ARM_REG_R0 + ((code >> 3) & 7)
        if (op[0].reg, op[1].reg) == (destination, source):
            ao, az = incoming.get(destination, (0, 0))
            bo, bz = incoming.get(source, (0, 0))
            bits = ((ao & bo, az | bz) if kind == 0x4000 else
                    (ao | bo, az & bz) if kind == 0x4300 else (ao & bz, az | bo))
            return destination, bits
    if code & 0xF800 == 0x4800 and name == 'ldr' and len(op) == 2 and \
            op[0].type == ARM_OP_REG and op[1].type == ARM_OP_MEM and \
            op[0].reg == ARM_REG_R0 + ((code >> 8) & 7) and \
            op[1].mem.base == ARM_REG_PC and not op[1].mem.index and \
            op[1].mem.disp == (code & 255)*4 and not instruction.writeback:
        offset = ((instruction.address + 4) & ~3) + op[1].mem.disp - address
        if not 0 <= offset <= len(data)-4:
            raise ValueError('BIOS fill control literal escapes the complete owner')
        return op[0].reg, exact(int.from_bytes(data[offset:offset+4], 'little'))
    return None


def prove_bits(instructions, edges, address, data, zero_extension=False):
    """Intersect joins, retaining only ABI callee-saved facts across calls."""
    if address not in instructions or set(edges) != set(instructions):
        raise ValueError('BIOS fill bits require an exact closed native CFG')
    states, pending, updates = {address:{}}, [address], 0
    while pending:
        site = pending.pop()
        instruction, incoming = instructions[site], states[site]
        outgoing = dict(incoming)
        if CS_GRP_CALL in instruction.groups:
            outgoing = {register:bits for register,bits in incoming.items()
                        if ARM_REG_R0 + 4 <= register <= ARM_REG_R0 + 11}
        else:
            for register in instruction.regs_access()[1]:
                outgoing.pop(register, None)
            result = transfer(instruction, incoming, data, address, zero_extension)
            if result is not None and result[1] != (0, 0):
                outgoing[result[0]] = result[1]
        for successor in edges[site]:
            if successor not in instructions:
                raise ValueError('BIOS fill CFG escapes an instruction boundary')
            previous = states.get(successor)
            merged = dict(outgoing) if previous is None else {
                register:(ones & outgoing[register][0], zeros & outgoing[register][1])
                for register,(ones,zeros) in previous.items() if register in outgoing}
            merged = {register:bits for register,bits in merged.items() if bits != (0,0)}
            if merged != previous:
                updates += 1
                if updates > MAX_UPDATES:
                    raise ValueError('BIOS fill bit proof-state budget exhausted')
                states[successor] = merged
                pending.append(successor)
    if set(states) != set(instructions):
        raise ValueError('BIOS fill facts omit reached native instructions')
    return states


def thumb_store(code):
    """(base, byte offset or None, bytes or None, stored registers, index register or None) of a Thumb
    store, or None for any other halfword.  An offset of None is not one constant."""
    low = lambda shift: ARM_REG_R0 + ((code >> shift) & 7)
    listed = [ARM_REG_R0 + n for n in range(8) if code >> n & 1]
    if code & 0xF000 == 0x5000 and (code >> 9) & 7 < 3:           # STR, STRH, STRB Rd,[Rb,Ro]
        return low(3), None, None, [low(0)], low(6)
    if code & 0xF800 in (0x6000, 0x7000, 0x8000):                 # STR, STRB, STRH Rd,[Rb,#imm5]
        width = {0x6000: 4, 0x7000: 1, 0x8000: 2}[code & 0xF800]
        return low(3), ((code >> 6) & 31) * width, width, [low(0)], None
    if code & 0xF800 == 0x9000:                                   # STR Rd,[SP,#imm8*4]
        return ARM_REG_SP, (code & 255) * 4, 4, [low(8)], None
    if code & 0xFE00 == 0xB400:                                   # PUSH {rlist,LR}
        return ARM_REG_SP, None, None, listed + [ARM_REG_LR] * (code >> 8 & 1), None
    if code & 0xF800 == 0xC000:                                   # STMIA Rb!,{rlist}
        return low(8), None, None, listed, None
    return None


def frame_address(code, frame):
    """(register, offset from SP) a Thumb halfword forms from SP or a register of ``frame``, or None when
    it is not one of the forms with an exact result: ADD Rd,SP,#imm; MOV Rd,Rs; ADDS/SUBS Rd,Rs,#imm3;
    ADDS/SUBS Rd,#imm8.  An offset of None is a frame address at an unknown offset."""
    low = lambda shift: ARM_REG_R0 + ((code >> shift) & 7)
    moved = lambda register, delta: None if frame[register] is None else frame[register] + delta
    if code & 0xF800 == 0xA800:
        return low(8), (code & 255) * 4
    if code & 0xFF00 == 0x4600:
        number, source = (code & 7) + ((code >> 4) & 8), (code >> 3) & 15
        if number < 13 and source == 13:
            return NUMBERED[number], 0
        if number < 13 and source < 13 and NUMBERED[source] in frame:
            return NUMBERED[number], frame[NUMBERED[source]]
    if code & 0xFC00 == 0x1C00 and low(3) in frame:
        return low(0), moved(low(3), -((code >> 6) & 7) if code & 0x0200 else (code >> 6) & 7)
    if code & 0xF000 == 0x3000 and low(8) in frame:
        return low(8), moved(low(8), -(code & 255) if code & 0x0800 else code & 255)
    return None


def allocation(code, allocated):
    """The bytes from SP up that the function has allocated, after a halfword that writes SP: exact for
    PUSH, POP and ADD/SUB SP,#imm, and none for any other.  It is negative while SP is above its entry value."""
    if code & 0xF600 == 0xB400:
        size = 4 * (code & 0x1FF).bit_count()
        return allocated - size if code & 0x0800 else allocated + size
    if code & 0xFF00 == 0xB000:
        size = 4 * (code & 127)
        return allocated + size if code & 0x0080 else allocated - size
    return 0


def spill_step(instruction, site, state, data, address, fills):
    """One instruction of prove_spill_bits: (register bits, slot bits by SP offset, frame addresses by
    register with their SP offset or None, whether an address of the frame is known outside registers,
    the bytes from SP up that this function has allocated)."""
    bits, slots, frame, escaped, allocated = state
    code = int.from_bytes(instruction.bytes, 'little')
    call = CS_GRP_CALL in instruction.groups
    if call or instruction.size != 2 or code & 0xFF00 in (0x4700, 0xDF00):
        # Code this function does not contain.  An authenticated CpuSet reads R0-R2 and writes only at R1.
        fill = call and site in fills and not {ARM_REG_R0 + 1, ARM_REG_R0 + 2} & set(frame)
        if not fill:
            slots, escaped = {}, escaped or bool(frame)
        dirty = bool(SCRATCH & set(frame))
        frame = {register: offset for register, offset in frame.items() if register not in SCRATCH}
        if dirty:
            frame.update(dict.fromkeys(SCRATCH))
        bits = {register: known for register, known in bits.items() if register not in SCRATCH}
        return bits, slots, frame, escaped, allocated
    reads, writes = map(set, instruction.regs_access())
    store = thumb_store(code)
    if store is not None:
        base, offset, width, stored, index = store
        if set(stored) & set(frame):
            escaped = True
        if base == ARM_REG_SP and offset is not None:
            slots = {k: known for k, known in slots.items() if k != offset}
            # A word above the allocation is the caller's: the frame premise does not cover it.
            if offset + 4 <= allocated and bits.get(stored[0], (0, 0)) != (0, 0):
                slots[offset] = bits[stored[0]]
        elif base in frame or index in frame:
            start = None if offset is None or frame[base] is None else frame[base] + offset
            slots = {} if start is None else {k: known for k, known in slots.items()
                                              if k + 4 <= start or start + width <= k}
    result = transfer(instruction, bits, data, address, True)
    if code & 0xF800 == 0x9800:                                   # LDR Rd,[SP,#imm8*4]
        result = ARM_REG_R0 + ((code >> 8) & 7), slots.get((code & 255) * 4, (0, 0))
    bits = {register: known for register, known in bits.items() if register not in writes}
    if result is not None and result[1] != (0, 0):
        bits[result[0]] = result[1]
    formed = frame_address(code, frame)
    # A word read from memory is no frame address while none has been stored (and the frame premise).
    loaded = code & 0xF800 in (0x9800, 0x6800, 0x7800, 0x8800) or code & 0xF000 == 0x5000 and store is None
    derived = not loaded and bool(reads & {ARM_REG_SP, *frame})
    frame = {register: offset for register, offset in frame.items() if register not in writes}
    if formed is not None:
        frame[formed[0]] = formed[1]
    elif derived:
        frame.update(dict.fromkeys(writes & {*NUMBERED, ARM_REG_LR}))
    if ARM_REG_SP in writes:
        slots, frame, allocated = {}, dict.fromkeys(frame), allocation(code, allocated)
    return bits, {} if escaped else slots, frame, escaped, allocated


def meet_bits(first, second):
    met = {key: (ones & second[key][0], zeros & second[key][1])
           for key, (ones, zeros) in first.items() if key in second}
    return {key: known for key, known in met.items() if known != (0, 0)}


def meet_states(first, second):
    """What holds on both paths; a register either may leave with a frame address keeps it, and where the
    two disagree about the allocation, no word is in it."""
    frame = {register: first[2][register] if register in first[2] and register in second[2] and
             first[2][register] == second[2][register] else None for register in {*first[2], *second[2]}}
    return (meet_bits(first[0], second[0]), meet_bits(first[1], second[1]), frame,
            first[3] or second[3], first[4] if first[4] == second[4] else -MASK)


def prove_spill_bits(instructions, edges, address, data, fills):
    """Each instruction's register bits by prove_bits' rules, ZERO_EXTENSION_RULES and SPILL_RULES;
    ``fills`` are the sites whose callee is the authenticated CpuSet wrapper.

    A register that may hold an address of the frame is never forgotten: where paths disagree about it,
    its offset is unknown, and a store through it then clears every slot."""
    if address not in instructions or set(edges) != set(instructions):
        raise ValueError('BIOS fill bits require an exact closed native CFG')
    states, pending, updates = {address: ({}, {}, {}, False, 0)}, [address], 0
    while pending:
        site = pending.pop()
        after = spill_step(instructions[site], site, states[site], data, address, fills)
        for successor in edges[site]:
            if successor not in instructions:
                raise ValueError('BIOS fill CFG escapes an instruction boundary')
            previous = states.get(successor)
            merged = after if previous is None else meet_states(previous, after)
            if merged != previous:
                updates += 1
                if updates > MAX_UPDATES:
                    raise ValueError('BIOS fill bit proof-state budget exhausted')
                states[successor] = merged
                pending.append(successor)
    if set(states) != set(instructions):
        raise ValueError('BIOS fill facts omit reached native instructions')
    return {site: state[0] for site, state in states.items()}


class BiosFillProof:
    def __init__(self, data, address, rom, mapping, index, calls, *, one_object_word_switch=False,
                 zero_extension=False):
        import match
        import owner_admission_profile as owner
        import owner_graph_profile as graph
        owner.validate_span(data, address, rom, mapping, index)
        if type(one_object_word_switch) is not bool:
            raise ValueError('BIOS word-switch opt-in must be Boolean')
        if one_object_word_switch:
            from bios_word_switch_buffer_profile import refine
            refinement = refine(data, address, mapping)
            switches = refinement['word_switches']
            if len(switches) != 1 or switches[0].get('interposed_words') != 1:
                raise ValueError('BIOS fill requires one exact one-object-word switch')
        else:
            refinement = owner.refine(data, address, mapping)
        instructions, edges, branches, actual, words = graph.graph(data, address, refinement,
            one_object_word_switch=one_object_word_switch)
        if branches or words and not one_object_word_switch or calls != actual or ADDRESS not in calls.values():
            raise ValueError('BIOS fill requires an actual direct call in its closed owner')
        graph.partition(data, address, refinement, instructions, words)
        offset = ADDRESS - match.ROM_BASE
        body = rom[offset:offset+len(WRAPPER)]
        if body != WRAPPER:
            raise ValueError('BIOS fill requires the exact CpuSet SWI 0x0B return wrapper')
        owner.validate_span(body, ADDRESS, rom, mapping, index)
        self.data, self.address = data, address
        self.rom, self.mapping, self.index = rom, mapping, index
        self.calls = dict(calls)
        self.wrapper = body
        if type(zero_extension) is not bool:
            raise ValueError('BIOS zero-extension opt-in must be Boolean')
        self.zero_extension = zero_extension
        self.states = prove_bits(instructions, edges, address, data, zero_extension)
        self.observations = set()
        self.cfg = instructions, edges
        self.spill_states = None
        self.spill_sites = set()

    def spilled(self, site):
        """R2's bits at a fill with SPILL_RULES as well, or None when the rule is off or proves nothing.
        Asked only where the register facts refuse, so it changes no proof they admit."""
        if not SPILL_SLOT_POLICY.enabled:
            return None
        if self.spill_states is None:
            try:
                self.spill_states = prove_spill_bits(*self.cfg, self.address, self.data, frozenset(
                    call for call, target in self.calls.items() if target == ADDRESS))
            except ValueError:
                return None
        return self.spill_states[site].get(ARM_REG_R0 + 2)

    def check_call(self, site, aliases, stack):
        import match
        if type(site) is not int or self.calls.get(site) != ADDRESS or \
                set(aliases) != {ARM_REG_R0}:
            raise ValueError('BIOS fill requires only a local R0 source and an external destination')
        ones, zeros = self.states[site].get(ARM_REG_R0 + 2, (0, 0))
        if not ones & (1 << 24):
            raise ValueError('BIOS fill mode bit24 is not set on every reaching path')
        # Unknown width is conservatively a complete aligned 32-bit source unit.
        width = 2 if zeros & (1 << 26) else 4
        offset = aliases[ARM_REG_R0]
        try:
            match.BufferCallProof.access(offset, width, stack)
        except ValueError:
            spilled = self.spilled(site)
            if spilled is None or not spilled[0] & (1 << 24) or not spilled[1] & (1 << 26):
                raise
            (ones, zeros), width = spilled, 2
            match.BufferCallProof.access(offset, width, stack)
            self.spill_sites.add(site)
        self.observations.add((site, offset, width, ones, zeros))
        return {}

    def manifest(self):
        extra = dict(bit_rules=ZERO_EXTENSION_RULES) if self.zero_extension or self.spill_sites else {}
        if self.spill_sites:
            # Only a proof that needed the rule carries the keys, so every other manifest is unchanged.
            extra.update(spill_rules=SPILL_RULES, spill_sites=sorted(self.spill_sites))
        return dict(schema=SCHEMA, contract=CONTRACT, **extra,
                    owner=[self.address, len(self.data), hashlib.sha256(self.data).hexdigest()],
                    dependency=[ADDRESS, len(self.wrapper), hashlib.sha256(self.wrapper).hexdigest()],
                    sites=[list(row) for row in sorted(self.observations)])

    def fingerprint(self):
        return hashlib.sha256(json.dumps(self.manifest(), sort_keys=True,
                                         separators=(',', ':')).encode()).hexdigest()
