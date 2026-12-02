"""rom-table-call-v1: a call through a constant element of a function table in ROM, resolved to its exact callee
in the volatile check's loop induction (volatile_loop_induction, ROM-table calls).

The volatile check models `bl _call_via_rN` with rN holding `load(4, S + k)` of a typed function-pointer object S
(Executor.indirect_arity): the call reads its prototype's registers and the callee stays opaque.  In the loop
induction an opaque callee has no return form, so everything it may leave in r0-r3 is named by the call's byte
offset in each compile; compiles of different lengths before the call then disagree there (0x0813C0EC's second
`g_callbacks_0836D4B8[0]` call compares an r3 the routine never touches).

When S is a data symbol config/data_symbols.json maps into the cartridge ROM, the word every compile loads is the
ROM's word at S + k: cartridge ROM is never written, and all three compiles load the same symbolic `load(4, S + k)`,
so no call site has to be paired between them.  (The byte match links S to that address only as an undefined
global with its exact type, and a table the unit defines has no typed declaration indirect_signature reads, so
the loaded word is the ROM's in a matched unit.)  The word is read by call_via_target_profile.rom_word_at (aligned,
inside the ROM, outside every indexed function span), and it names the callee exactly when:

(a) it is odd and `word - 1` is the entry of exactly one indexed Thumb row that is not a thunk or a pinned runtime
    (call_via_target_profile.entry), with no ROM mirror folded: the call is then `bl func_X`, with X's ROM
    interface (RomInterfaces) and return form (popped_return_registers); or
(b) it is the boot IWRAM image's clear routine entry as the table names it (call_via_target_profile.
    IMAGE_ENTRIES, never a mirror or an address inside a routine) inside the image iwram_image_profile derives,
    with its pinned bytes (iwram_image_summary_profile.ROUTINES).  The clear is the one routine this rule
    resolves (COVERED), because no unit has needed another; the copy, though its bytes are pinned too, and the fill
    stay opaque.
    Its bytes are the image's ROM source, which must hash to the pin.  Its register interface is read from those
    bytes alone (image_interface): every instruction decodes, SP moves only by the entry PUSH and the final POPs
    (stack_plain), the entry is `push {..., lr}` saving only r4-r7, the one return is `pop {r0}; bx r0` after a
    POP of exactly those registers, entered only at its first instruction (no edge skips a POP), no edge leads
    back to the entry PUSH, every other instruction is an ALU, compare, load, store or a branch to an instruction
    inside the routine, no instruction names r8-r12, lr or sp otherwise (register lists and implicit operands
    included), and a written r4-r7 is one the entry saved.  Reads and writes then come from the same dataflow as
    RomInterfaces (volatile_semantics.argument_dataflow), and the return form is {r0}.

Anything else (an even word, RAM, a word inside a function, two rows, a thunk, an image that is not derived, an
image routine other than the clear, bytes that differ from the pin, or any unexpected instruction or edge) leaves
the call opaque, as before.  The prototype must agree: the registers it names may not include one the callee does
not read, or the call refuses.

The rule only resolves a callee; everything after that is the induction's direct-call model: the callee's reads
are compared, its writes are values of the call, a register it does not write keeps its value, and the registers
its return site jumps through are named by the call site.  The induction's callee premise covers the resolved
callee as it covers every direct ROM callee (it returns through those registers, preserves r4-r11 and sp, and
reaches the caller's frame only through addresses it is handed); for an image routine the record states that
premise naming the routine and its call sites, and the image premise iwram-boot-image-unmodified-v1 (that IWRAM
still holds the boot copy at the call).  The routine's memory effect stays opaque here, as for any callee: every
load after the call reads memory named by the call.
"""
import hashlib
import types

import volatile_semantics as vs

NAME = "rom-table-call-v1"
IMAGE_CALLEE_PREMISE = ("the routine returns through the register its return site jumps through, preserves "
                        "r4-r11 and sp, and reaches the caller's frame only through addresses it is handed "
                        "(the induction's callee premise, as for a direct ROM callee)")
LOW_SAVED = frozenset(f"r{n}" for n in range(4, 8))
# the image routines (iwram_image_summary_profile.ROUTINES names) this rule resolves, each under the callee premise
# above: the boot image's clear routine only, because no unit has needed another
COVERED = frozenset({"clear"})
# what the routine may name: r0-r7, the flags, and pc only as a branch's target
NAMED = frozenset(f"r{n}" for n in range(8)) | {"cpsr", "pc"}
BRANCHES = frozenset(["b"] + [f"b{condition}" for condition in vs.INVERSE])
# the instructions a routine may hold besides its entry PUSH, its return and its branches: ALU operations,
# compares, loads and stores (Thumb, ARMv4T)
ALLOWED = frozenset(("mov", "movs", "mvn", "mvns", "add", "adds", "sub", "subs", "adc", "adcs", "sbc", "sbcs",
                     "neg", "negs", "rsb", "rsbs", "and", "ands", "orr", "orrs", "eor", "eors", "bic", "bics",
                     "lsl", "lsls", "lsr", "lsrs", "asr", "asrs", "ror", "rors", "mul", "muls", "cmp", "cmn",
                     "tst", "ldr", "ldrb", "ldrh", "ldrsb", "ldrsh", "str", "strb", "strh", "ldm", "ldmia",
                     "stm", "stmia"))


class Target:
    """An exact callee of a table call: kind 'rom' or 'image', its address (even), its name in the record,
    its interface (reads, writes) and the registers its return site jumps through."""

    def __init__(self, kind, address, callee, interface, returns, detail):
        self.kind, self.address, self.callee = kind, address, callee
        self.interface, self.returns, self.detail = interface, frozenset(returns), detail

    def __eq__(self, other):
        return isinstance(other, Target) and self.key() == other.key()

    def __hash__(self):
        return hash(self.key())

    def key(self):
        return (self.kind, self.address, self.callee, self.interface, self.returns, self.detail)


def pointer_slot(pointer):
    """(symbol, offset) of a called pointer `load(4, S + k)`, or None"""
    if not (isinstance(pointer, tuple) and len(pointer) > 2 and pointer[0] == "load" and pointer[1] == 4):
        return None
    name = vs.global_symbol(pointer[2])
    if name is None:
        return None
    return name, vs.signed32(vs.linear(pointer[2])[0])


def resolve(interfaces, pointer):
    """The Target of a call through `pointer` (`load(4, S + k)`), or None: the callee stays opaque."""
    if not isinstance(interfaces, vs.RomInterfaces):
        return None
    symbols, slot = interfaces.data_symbols, pointer_slot(pointer)
    if not isinstance(symbols, dict) or slot is None:
        return None
    name, offset = slot
    base, rom = symbols.get(name), interfaces.rom
    if type(base) is not int or offset < 0 or offset % 4 or \
            not vs.ROM_BASE <= base + offset <= vs.ROM_BASE + len(rom) - 4:
        return None
    import call_via_target_profile as call_via
    address = base + offset
    word = call_via.rom_word_at(rom, interfaces.functions, address)
    if word is None or not word & 1:
        return None
    if word in call_via.IMAGE_ENTRIES:
        return image_target(rom, interfaces.functions, address, word)
    return rom_target(interfaces, word)


def rom_target(interfaces, word):
    """(a): an exact indexed Thumb entry, called as `bl func_X`"""
    import call_via_target_profile as call_via
    from volatile_loop_induction import popped_return_registers
    try:
        entry = call_via.entry(types.SimpleNamespace(rom=interfaces.rom, entries=interfaces.functions), word)
    except (ValueError, KeyError, TypeError):
        return None
    if entry is None or entry != word - 1:
        return None
    callee = f"func_{entry:08X}"
    interface = interfaces(callee)
    returns = popped_return_registers(interfaces, entry) if interface is not None else None
    if interface is None or returns is None:
        return None
    return Target("rom", entry, callee, (frozenset(interface[0]), frozenset(interface[1])), returns, callee)


def image_target(rom, entries, address, word):
    """(b): the boot IWRAM image's clear routine entry, with its pinned bytes"""
    import call_via_target_profile as call_via
    import iwram_image_profile as iwram_image
    import iwram_image_summary_profile as summaries
    start, image = word & ~1, iwram_image.derived(rom, entries)
    routine = summaries.ROUTINES.get(start)
    # a routine the rule covers, whose entry the table word names inside this derived image (table_word_at)
    if routine is None or routine.name not in COVERED or \
            call_via.table_word_at(rom, entries, address, image=lambda: image) != word:
        return None
    body = image.bytes_from(rom, start)[:routine.size]
    if len(body) != routine.size or hashlib.sha256(body).hexdigest() != routine.sha256:
        return None
    derived = image_interface(body, start)
    if derived is None:
        return None
    reads, writes, returns = derived
    source = image.source + (start - image.destination)
    return Target("image", start, f"boot IWRAM image {routine.name} routine 0x{start:08X}", (reads, writes),
                  returns, f"boot IWRAM image {routine.name} routine, ROM source 0x{source:08X}, "
                  f"SHA-256 {routine.sha256}")


def image_interface(body, address):
    """(reads, writes, return registers) of a pinned image routine from its bytes, or None (module text, (b))"""
    import iwram_image_summary_profile as summaries
    from capstone import CS_ARCH_ARM, CS_MODE_THUMB, Cs
    from capstone.arm_const import ARM_OP_IMM
    if not summaries.stack_plain(body, address):
        return None
    engine = Cs(CS_ARCH_ARM, CS_MODE_THUMB)
    engine.detail = True
    decoded = list(engine.disasm(body, address))
    if len(decoded) < 3 or sum(instruction.size for instruction in decoded) != len(body):
        return None

    def names(instruction):
        read, written = (frozenset(instruction.reg_name(r) for r in registers)
                         for registers in instruction.regs_access())
        return read, written

    def listed(instruction):
        return frozenset(operand.strip() for operand in instruction.op_str.strip("{} ").split(","))
    first = decoded[0]
    if first.mnemonic != "push" or "lr" not in listed(first):
        return None
    saved = listed(first) - {"lr"}
    if not saved <= LOW_SAVED:
        return None
    tail = ([decoded[-3]] if saved else []) + decoded[-2:]
    if (saved and (tail[0].mnemonic != "pop" or listed(tail[0]) != saved)) or \
            tail[-2].mnemonic != "pop" or listed(tail[-2]) != {"r0"} or \
            tail[-1].mnemonic != "bx" or tail[-1].op_str.strip() != "r0":
        return None
    instructions = {}
    for instruction in decoded:
        read, written = names(instruction)
        following = [instruction.address + instruction.size]
        if instruction in tail or instruction is first:
            pass
        elif instruction.mnemonic in BRANCHES:
            operands = instruction.operands
            if len(operands) != 1 or operands[0].type != ARM_OP_IMM:
                return None
            following = [operands[0].imm] + (following if instruction.mnemonic != "b" else [])
        elif instruction.mnemonic not in ALLOWED or not (read | written) <= NAMED or "pc" in read | written or \
                written & LOW_SAVED - saved:
            return None
        if instruction is tail[-1]:
            following = []
        instructions[instruction.address] = (read, written, following, None)
    # every successor, a branch target included, is an instruction of the routine; the return is entered only at
    # its first instruction, each later one only from the one before it (an edge past a POP would skip it), and
    # nothing leads back to the entry PUSH
    entered = {following.address: before.address for before, following in zip(tail, tail[1:])}
    for source, (_, _, successors, _) in instructions.items():
        for successor in successors:
            if successor not in instructions or successor == first.address or \
                    entered.get(successor, source) != source:
                return None
    reads, writes, _ = vs.argument_dataflow(instructions, address, {tail[-1].address})
    return reads, writes, frozenset({"r0"})


def describe(calls):
    """The record clause for the resolved calls: {(slot text, Target): [real instructions]}"""
    import iwram_image_profile as iwram_image
    parts, premises = [], []
    for (slot, target), sites in sorted(calls.items(), key=lambda item: (item[0][0], item[0][1].address)):
        parts.append(f"{slot} at instructions {sorted(sites)} -> 0x{target.address:08X} ({target.detail})")
        if target.kind == "image":
            premises.append(f"callee premise for the {target.callee} at instructions {sorted(sites)}: "
                            f"{IMAGE_CALLEE_PREMISE}")
    text = f"ROM-table calls: {'; '.join(parts)} ({NAME}"
    if premises:
        text += f"; {iwram_image.POLICY_NAME}, premise: {iwram_image.PREMISE}; " + "; ".join(premises)
    return text + ")"
