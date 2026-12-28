"""The boot IWRAM code image: a call-via call into it is walked over the ROM bytes it was copied from.

FFTA runs three small Thumb routines (a clear, a fill and a copy) from IWRAM; the ROM table at
0x0836D4B8 holds their Thumb addresses, and callers reach them through `_call_via_rN`
(0x08005954 calls the clear at 0x08005984 while R3 still holds its caller's frame pointer).  The
buffer walks could not inspect such a call: the target is not in the cartridge's address space,
so the call refused.

The copy is derived from the ROM, at fixed addresses, every time; nothing about it is assumed:

* the cartridge entry word is `b` to the reset code, which runs straight to
  `ldr r1, =MAIN|1; mov lr, pc; bx r1`;
* MAIN runs straight to its call of BOOT, calling only call-free leaves before it;
* every path of BOOT from its entry reaches its call of the copier before any other call, return
  or PC write;
* the copier runs straight from its entry to `bl` CpuSet (the exact indexed wrapper
  `svc 0x0B; bx lr`), calling only that wrapper before it, with R0 (a ROM source), R1 (an IWRAM
  destination) and R2 (a copy control, not a fill) evaluated from its own literal words after its
  last earlier call (no value is carried across a call).

So when code in the image first runs, the image holds the copied ROM bytes (by the BIOS premise
every summarised CpuSet already states: CpuSet copies the units its control describes).  That it
still holds them when the call is made is NOT proved: IWRAM is writable by computed stores, DMA,
the image's own clear/fill/copy routines and later overlays.  The kit lists every aligned ROM word
whose value lies inside the image, which is all it can check.  Every report whose walk calls into
the image therefore records the premise `iwram-boot-image-unmodified-v1`, with that evidence and
the image's SHA-256, on one report line, all bound into its buffer fingerprint; a report without
such a call is unchanged.

THE SECOND IMAGE.  A task copies a second block to IWRAM, right after the boot image: INSTALLER runs straight to a
CpuSet call with literal arguments.  The function index has 17 routines in the block.  The ROM table at 0x0839401C
names 15 of them; 0x08A390F4 and 0x08A39458 are reached only by direct calls inside the block.  Two things differ from
the boot image:

* no path from the reset code shows that the copy has been made when a call is reached, so the report states that as
  part of the premise `iwram-second-image-installed-v1`;
* the block starts with variables (0x03005F28 and up) that the game writes, and ends with a table.  "Unmodified" would
  be false for the block, so the image is only its code part: from the first indexed Thumb routine to the end of the
  last.  A call may name the entry of an indexed routine and nothing else.

A direct call from one routine of the block to another refuses, unless a call-via call in the same walk has already
named its target; then the target is walked over the copied bytes as well.  The game's block has two direct calls, at
0x08A397A6 and 0x08A39856.  The ROM table names neither target, so both refuse.

The second image counts only in a retry (``with_second_retry``): match.py runs the whole proof without it, and once more
with it when that refused and a walk met a call into it.  So a function that is admitted without the image keeps its
proof and its report, and states no premise it does not need.  Only level zero of the default route takes it; later
levels run separately without it.  Failed retries retain the first refusal, while reviewed-row diagnostics and fatal
exits pass through.  A replay runs with the image when the report states it, and without it otherwise.

The rule: call_via_target_profile (T2) resolves a `bl _call_via_rN` whose rN holds an exact value
C and asks `proof.call_via_resolvers` when C is not an indexed ROM entry.  This module's resolver
answers the canonical address of C & ~1 when C is odd and that address lies inside the derived
image.  The 32 KB of IWRAM repeat every 0x8000 through 0x03000000-0x03FFFFFF, so a mirror runs the
same bytes: every address this module keys or tests for containment (`name`, the image's
`contains`, the call records of both walks, the ROM words listed as evidence) is folded to
0x03000000-0x03007FFF first (`canonical`), and released_scratch_profile.call_key names a routine
by the same function without resolving it.  For an address it answered, BufferCallProof.target
and span (and the callee-saved walk's span) give the image bytes from that address to the image's
end at their IWRAM addresses, so the existing walks, summaries and refusals apply to them
unchanged.  Only the default path's two buffer proofs (exact types)
take the resolver; one line (POLICY) gates it.
"""
import array
from contextlib import contextmanager
from contextvars import ContextVar
import hashlib
import json
import struct

POLICY_NAME = 'iwram-boot-image-unmodified-v1'
FIELD = '* buffer IWRAM image'
PREMISE = ('the image is unmodified from the boot copy to each call: no computed store, DMA, '
           'image routine or later copy writes it (not proved; the listed ROM words are every '
           'aligned word whose value lies inside it)')
ROM_BASE = 0x08000000
IWRAM = (0x03000000, 0x03008000)
ENTRY_BRANCH = 0xEA00002E          # b 0x080000C0 at 0x08000000
RESET = 0x080000C0
MAIN = 0x08000254
MAIN_CALL = 0x08000276
BOOT = 0x08002710
BOOT_CALL = 0x08002742
COPIER = 0x08002768
COPY_SITE = 0x08002796
CPUSET = 0x0814186C
# The second copy: a task installs it, so no path from the reset code proves that it is there at a call.
SECOND_NAME = 'iwram-second-image-installed-v1'
SECOND_PREMISE = ('a task makes this copy, and no path from the reset code proves that it has run; assumed, not '
                  'proved: the copy has been made before each call, and nothing writes the code part between that '
                  'copy and the call')
REFUSED = 'compile failed:\n'          # how match.py starts the refusal of a proof
INSTALLER = 0x0808F74C
INSTALL_SITE = 0x0808F75A


class Policy:
    """A maintainer's switch."""

    def __init__(self):
        self.enabled = True


POLICY = Policy()
_CACHE = {}
MIRROR = 0x03007FFF                # IWRAM repeats every 0x8000 through 0x03FFFFFF


def canonical(value):
    """The 0x03000000-0x03007FFF address an IWRAM word names (bit 0 kept); any other value unchanged."""
    value = int(value)
    return value & MIRROR if value >> 24 == 0x03 else value


class Image:
    def __init__(self, destination, source, length, evidence, routines=None):
        self.destination, self.source, self.length = destination, source, length
        self.evidence = evidence
        self.routines = routines       # the entries a call may name (None: any address inside)

    def names(self, address):
        return self.contains(address) and (self.routines is None or canonical(address) in self.routines)

    @property
    def end(self):
        return self.destination + self.length

    def contains(self, address):
        return self.destination <= canonical(address) < self.end

    def bytes_from(self, rom, address):
        start = self.source + (canonical(address) - self.destination) - ROM_BASE
        return bytes(rom[start:self.source + self.length - ROM_BASE])


def applies(proof):
    """The default path's two buffer proofs, of the match module that defined the proof (match.py
    issues as __main__ and replays as match: call_via_target_profile.kit_match)."""
    from call_via_target_profile import kit_match
    kit = kit_match(proof)
    return POLICY.enabled and type(proof) in (kit.BufferCallProof, kit.FunctionBufferCallProof)


# ---- the derivation --------------------------------------------------------------------------

def _thumb():
    from capstone import Cs, CS_ARCH_ARM, CS_MODE_THUMB
    decoder = Cs(CS_ARCH_ARM, CS_MODE_THUMB)
    decoder.detail = True
    return decoder


def _word(rom, address):
    offset = address - ROM_BASE
    if not 0 <= offset <= len(rom) - 4 or address % 4:
        raise ValueError("IWRAM image evidence reads outside the ROM")
    return struct.unpack_from('<I', rom, offset)[0]


def _one(rom, decoder, address):
    """The Thumb instruction at `address`, decoded on its own (pool words never stop a decode)."""
    offset = address - ROM_BASE
    if not 0 <= offset <= len(rom) - 2:
        raise ValueError("IWRAM image boot path leaves the ROM")
    found = next(decoder.disasm(bytes(rom[offset:offset + 4]), address, 1), None)
    if found is None:
        raise ValueError(f"IWRAM image boot path has no instruction at 0x{address:08X}")
    return found


def _pc_literal(rom, instruction):
    """The word `ldr rd, [pc, #imm]` loads, or None for any other instruction."""
    from capstone.arm import ARM_OP_MEM, ARM_OP_REG, ARM_REG_PC
    operands = instruction.operands
    if instruction.mnemonic != 'ldr' or len(operands) != 2 or operands[0].type != ARM_OP_REG or \
            operands[1].type != ARM_OP_MEM or operands[1].mem.base != ARM_REG_PC or operands[1].mem.index:
        return None
    return _word(rom, ((instruction.address + 4) & ~3) + operands[1].mem.disp)


def _control(instruction):
    from capstone import CS_GRP_CALL, CS_GRP_JUMP, CS_GRP_RET, CS_GRP_INT
    from capstone.arm import ARM_REG_PC
    if CS_GRP_CALL in instruction.groups:
        return 'call'
    if CS_GRP_JUMP in instruction.groups or CS_GRP_RET in instruction.groups or \
            CS_GRP_INT in instruction.groups or ARM_REG_PC in instruction.regs_access()[1]:
        return 'jump'
    return None


def _direct_call(instruction):
    return instruction.operands[0].imm if instruction.mnemonic == 'bl' and instruction.size == 4 else None


def _straight(rom, entry, site, *, what, calls):
    """The instructions from `entry` up to `site`: no branch, return or PC write, and each call a BL
    that `calls(target)` admits.  `site` must be an instruction boundary of that run."""
    decoder, run, current = _thumb(), [], entry
    while current < site:
        instruction = _one(rom, decoder, current)
        kind = _control(instruction)
        if kind == 'jump' or kind == 'call' and not calls(_direct_call(instruction)):
            raise ValueError(f"IWRAM image {what} does not run straight to its boot call")
        run.append(instruction)
        current += instruction.size
    if current != site:
        raise ValueError(f"IWRAM image {what} does not reach its boot call")
    return run


def _call_at(rom, site, target):
    instruction = _one(rom, _thumb(), site)
    if _direct_call(instruction) != target:
        raise ValueError(f"IWRAM image boot path has no call of 0x{target:08X} at 0x{site:08X}")


def _leaf(rom, address):
    """A call-free Thumb leaf: straight-line to `bx lr`, no other control transfer."""
    decoder, current = _thumb(), address
    for _ in range(128):
        instruction = _one(rom, decoder, current)
        if instruction.mnemonic == 'bx' and instruction.op_str == 'lr':
            return True
        if _control(instruction) is not None:
            return False
        current += instruction.size
    return False


def _dominated(rom, entry, site):
    """Every path from `entry` reaches `site` before any call, return or PC write."""
    from capstone.arm import ARM_CC_AL, ARM_CC_INVALID, ARM_INS_B
    decoder, pending, seen = _thumb(), [entry], set()
    while pending:
        current = pending.pop()
        if current == site or current in seen:
            continue
        if len(seen) > 256:
            raise ValueError("IWRAM image boot path is too long")
        seen.add(current)
        instruction = _one(rom, decoder, current)
        if instruction.id == ARM_INS_B:
            pending.append(instruction.operands[0].imm)
            if instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID):
                pending.append(current + instruction.size)
        elif _control(instruction) is not None:
            raise ValueError("IWRAM image boot path can call, return or jump before the copier")
        else:
            pending.append(current + instruction.size)


def _reset(rom):
    """The entry branch and the ARM reset code reach MAIN."""
    from capstone import Cs, CS_ARCH_ARM, CS_MODE_ARM, CS_GRP_JUMP, CS_GRP_CALL
    from capstone.arm import ARM_REG_PC, ARM_CC_AL, ARM_CC_INVALID
    if _word(rom, ROM_BASE) != ENTRY_BRANCH:
        raise ValueError("IWRAM image cartridge entry does not branch to the reset code")
    decoder = Cs(CS_ARCH_ARM, CS_MODE_ARM)
    decoder.detail = True
    run = []
    for address in range(RESET, RESET + 0x40, 4):
        instruction = next(decoder.disasm(bytes(rom[address - ROM_BASE:address - ROM_BASE + 4]), address, 1), None)
        if instruction is None or instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID):
            break
        if instruction.mnemonic == 'bx':
            if len(run) < 2 or instruction.op_str != 'r1':
                break
            load, link = run[-2], run[-1]
            if link.mnemonic != 'mov' or link.op_str != 'lr, pc' or load.mnemonic != 'ldr' or \
                    not load.op_str.startswith('r1, [pc, #') or load.operands[1].mem.index:
                break
            if _word(rom, load.address + 8 + load.operands[1].mem.disp) != MAIN | 1:
                break
            return
        if CS_GRP_JUMP in instruction.groups or CS_GRP_CALL in instruction.groups or \
                ARM_REG_PC in instruction.regs_access()[1]:
            break
        run.append(instruction)
    raise ValueError("IWRAM image reset code does not run straight to MAIN")


def _arguments(rom, run):
    """R0-R2 at the end of a straight run: PC-relative literals, immediate moves, register copies,
    register and immediate adds/subs and immediate shifts; a call forgets every value (nothing is
    carried across one, so no callee's preservation is assumed); anything else makes what it
    writes unknown."""
    from capstone import CS_GRP_CALL
    from capstone.arm import ARM_OP_IMM, ARM_OP_REG, ARM_REG_R0
    values = {}
    for instruction in run:
        operands = instruction.operands
        kinds = [operand.type for operand in operands]
        if CS_GRP_CALL in instruction.groups:
            values.clear()
            continue
        result = _pc_literal(rom, instruction)
        mnemonic = instruction.mnemonic
        if result is not None:
            pass
        elif mnemonic in ('movs', 'mov') and kinds == [ARM_OP_REG, ARM_OP_IMM]:
            result = operands[1].imm
        elif mnemonic in ('movs', 'mov') and kinds == [ARM_OP_REG, ARM_OP_REG]:
            result = values.get(operands[1].reg)
        elif mnemonic in ('adds', 'subs') and kinds == [ARM_OP_REG, ARM_OP_REG, ARM_OP_REG]:
            left, right = values.get(operands[1].reg), values.get(operands[2].reg)
            if left is not None and right is not None:
                result = (left + right if mnemonic == 'adds' else left - right) & 0xFFFFFFFF
        elif mnemonic in ('adds', 'subs') and kinds == [ARM_OP_REG, ARM_OP_REG, ARM_OP_IMM]:
            left = values.get(operands[1].reg)
            if left is not None:
                step = operands[2].imm
                result = (left + step if mnemonic == 'adds' else left - step) & 0xFFFFFFFF
        elif mnemonic in ('lsls', 'lsrs') and kinds == [ARM_OP_REG, ARM_OP_REG, ARM_OP_IMM] and \
                0 < operands[2].imm < 32:
            left = values.get(operands[1].reg)
            if left is not None:
                result = (left << operands[2].imm if mnemonic == 'lsls' else left >> operands[2].imm) & 0xFFFFFFFF
        for register in instruction.regs_access()[1]:
            values.pop(register, None)
        if result is not None:
            values[operands[0].reg] = result
    return [values.get(ARM_REG_R0 + number) for number in range(3)]


def _plain_copy(rom, run):
    """(source, destination, length, unit) of the CpuSet call that ends the straight `run`: a plain copy from the
    ROM into IWRAM."""
    source, destination, control = _arguments(rom, run)
    if source is None or destination is None or control is None:
        raise ValueError("IWRAM image copy arguments are not the copier's literal constants")
    if control & (1 << 24) or control & ~((1 << 26) | 0x1FFFFF):
        raise ValueError("IWRAM image boot CpuSet is not a plain copy")
    unit = 4 if control & (1 << 26) else 2
    length = (control & 0x1FFFFF) * unit
    if length == 0 or source % unit or destination % unit or \
            not ROM_BASE <= source <= source + length <= ROM_BASE + len(rom) or \
            not IWRAM[0] <= destination <= destination + length <= IWRAM[1]:
        raise ValueError("IWRAM image copy is not a ROM source and an IWRAM destination")
    return source, destination, length, unit


def _words_inside(rom, start, end):
    """[address, value] of every aligned ROM word whose value, folded by `canonical`, lies in
    [start, end), an IWRAM range: a mirror word names the same bytes."""
    words = array.array('I')
    if words.itemsize != 4:
        raise ValueError("IWRAM image evidence needs 32-bit words")
    words.frombytes(bytes(rom[:len(rom) // 4 * 4]))
    return [[ROM_BASE + 4 * index, value] for index, value in enumerate(words)
            if value >> 24 == 0x03 and start <= value & MIRROR < end]


def derive(rom, entries):
    """The boot IWRAM image, or ValueError saying which part of the boot copy is not proved.
    `entries` is the function index (the decoded config/functions.json)."""
    rows = [entry for entry in entries if isinstance(entry, dict) and isinstance(entry.get('rom'), str)
            and int(entry['rom'], 16) & ~1 == CPUSET]
    if len(rows) != 1 or rows[0].get('mode') != 'thumb' or int(rows[0]['rom'], 16) != CPUSET or \
            not isinstance(rows[0].get('end'), str) or int(rows[0]['end'], 16) != CPUSET + 4 or \
            len(rom) < CPUSET + 4 - ROM_BASE or \
            struct.unpack_from('<HH', rom, CPUSET - ROM_BASE) != (0xDF0B, 0x4770):
        raise ValueError("IWRAM image boot copy needs the exact indexed CpuSet wrapper")
    _reset(rom)
    _straight(rom, MAIN, MAIN_CALL, what='MAIN', calls=lambda target: target is not None and _leaf(rom, target))
    _call_at(rom, MAIN_CALL, BOOT)
    _dominated(rom, BOOT, BOOT_CALL)
    _call_at(rom, BOOT_CALL, COPIER)
    run = _straight(rom, COPIER, COPY_SITE, what='copier', calls=lambda target: target == CPUSET)
    _call_at(rom, COPY_SITE, CPUSET)
    source, destination, length, unit = _plain_copy(rom, run)
    evidence = dict(policy=POLICY_NAME, path=[RESET, MAIN, MAIN_CALL, BOOT, BOOT_CALL, COPIER, COPY_SITE, CPUSET],
                    source=source, destination=destination, length=length, unit=unit,
                    sha256=hashlib.sha256(bytes(rom[source - ROM_BASE:source + length - ROM_BASE])).hexdigest(),
                    words=_words_inside(rom, destination, destination + length))
    return Image(destination, source, length, evidence)


def derive_second(rom, entries):
    """The code part of the second copy, or ValueError.  INSTALLER runs straight to its CpuSet call with literal
    arguments.  Its block starts with variables the game writes and ends with a table, so only the span of the
    block's indexed Thumb routines is an image, and a call may name only the entry of one."""
    run = _straight(rom, INSTALLER, INSTALL_SITE, what='second copier', calls=lambda target: False)
    _call_at(rom, INSTALL_SITE, CPUSET)
    source, destination, length, unit = _plain_copy(rom, run)
    boot = derived(rom, entries)
    if boot is None or destination < boot.end and boot.destination < destination + length:
        raise ValueError("IWRAM second copy needs the boot image beside it, not under it")
    rows = sorted((int(entry['rom'], 16), int(entry['end'], 16)) for entry in entries
                  if entry.get('mode') == 'thumb' and source <= int(entry['rom'], 16) < source + length)
    if not rows or rows[-1][1] > source + length:
        raise ValueError("IWRAM second copy holds no indexed Thumb routine")
    first, last = rows[0][0], rows[-1][1]
    start, size = destination + first - source, last - first
    routines = frozenset(destination + row - source for row, _ in rows)
    words = _words_inside(rom, start, start + size)
    evidence = dict(policy=SECOND_NAME, path=[INSTALLER, INSTALL_SITE, CPUSET], source=first, destination=start,
                    length=size, unit=unit, copy=[source, destination, length],
                    sha256=hashlib.sha256(bytes(rom[first - ROM_BASE:last - ROM_BASE])).hexdigest(),
                    # Hundreds of data words fall in the range by chance: the entries by name, all of them by digest.
                    entries=[word for word in words if word[1] & 1 and word[1] & ~1 in routines], words=len(words),
                    words_sha256=hashlib.sha256(json.dumps(words, separators=(',', ':')).encode()).hexdigest())
    return Image(start, first, size, evidence, routines)


_SECOND = ContextVar('iwram_second_image_active', default=False)
_WANTED = ContextVar('iwram_second_image_wanted', default=None)    # routines a walk without the image met


@contextmanager
def second_activated(enabled=True):
    token = _SECOND.set(enabled)
    try:
        yield
    finally:
        _SECOND.reset(token)


def with_second_retry(main):
    """Retry the refused level-zero route with the image, preserving its first refusal.

    Route levels remain the outer runner.  A later level never combines its rule with this image;
    reviewed-row diagnostics and non-refusal exits pass through just as they do in route_levels.
    """
    import route_levels
    if route_levels.active():
        return main()
    token = _WANTED.set([])
    try:
        try:
            return main()
        except SystemExit as stop:
            if not _WANTED.get() or not route_levels.refused(stop.code) or route_levels.ROWS.search(stop.code):
                raise
            first = stop
        try:
            with second_activated():
                return main()
        except SystemExit as stop:
            if not route_levels.refused(stop.code) or route_levels.ROWS.search(stop.code):
                raise
        raise first
    finally:
        _WANTED.reset(token)


def second_stated(report):
    """Whether a report states the second image, which only the retry issues: its replay runs with the image."""
    return any(line.startswith(f'{FIELD}: `{SECOND_NAME}` ') for line in report.splitlines())


def second_active():
    return _SECOND.get()


def derived_second(rom, entries):
    """``derive_second``'s image, memoised like ``derived``'s, or None when it is not proved."""
    key = ('second', hashlib.sha256(bytes(rom)).digest(),
           hashlib.sha256(json.dumps(entries, sort_keys=True).encode()).digest())
    if key not in _CACHE:
        try:
            _CACHE[key] = derive_second(rom, entries)
        except ValueError:
            _CACHE[key] = None
    return _CACHE[key]


def second(proof):
    """The proof's second image, or None when it is not proved."""
    if not hasattr(proof, 'iwram_second'):
        proof.iwram_second = derived_second(proof.rom, proof.entries)
    return proof.iwram_second


def holding(proof, address):
    """The image that has a routine at `address`, or None."""
    return next((found for found in (image(proof), second(proof)) if found is not None and found.names(address)), None)


def derived(rom, entries):
    """The image `derive` proves for a ROM and function index (memoised per ROM and mapping), or None
    when it is not proved."""
    key = (hashlib.sha256(bytes(rom)).digest(), hashlib.sha256(json.dumps(entries, sort_keys=True).encode()).digest())
    if key not in _CACHE:
        try:
            _CACHE[key] = derive(rom, entries)
        except ValueError:
            _CACHE[key] = None
    return _CACHE[key]


def image(proof):
    """The proof's derived image (memoised per ROM and mapping), or None when it is not proved."""
    if not hasattr(proof, 'iwram_image'):
        proof.iwram_image = derived(proof.rom, proof.entries)
    return proof.iwram_image


# ---- the rule --------------------------------------------------------------------------------

def name(proof, value):
    """The image routine an exact value names, or None: C & ~1 folded by `canonical`, when C is odd
    and that address lies inside the derived image.  Nothing is recorded: the resolvers below record
    the calls they answer, and released_scratch_profile.call_key only names a call's target."""
    if not applies(proof) or not isinstance(value, int) or not value & 1:
        return None
    address = canonical(value) & ~1
    if not IWRAM[0] <= address < IWRAM[1]:
        return None
    found = holding(proof, address)
    if found is None or found is not second(proof):
        return address if found is not None else None
    # The second image: only in the retry, and only on the proofs of the default route.
    import call_via_target_profile as call_via
    if not call_via.active(proof):
        return None
    if not _SECOND.get():
        if _WANTED.get() is not None:
            _WANTED.get().append(address)
        return None
    return address


def resolver(proof, site, register, value):
    """call_via_resolvers entry: an exact odd value inside the derived image (a mirror folded) names
    its canonical address."""
    address = name(proof, value)
    if address is None:
        return None
    proof.iwram_image_calls.add((canonical(site), address))
    return address


def resolved(proof, address):
    """Whether `address` (a mirror folded) is an image address this proof's resolver answered."""
    address = canonical(address)
    return applies(proof) and any(target == address for _, target in proof.iwram_image_calls)


def target(proof, address):
    """BufferCallProof.target for an answered image address: a Thumb row, at the canonical address,
    to the image's end."""
    if not resolved(proof, address):
        return None
    return {"rom": f"0x{canonical(address):08X}", "end": f"0x{holding(proof, address).end:08X}", "mode": "thumb"}


def span(proof, address):
    """BufferCallProof.span for an answered image address: the copied bytes from there to the end."""
    if not resolved(proof, address):
        return None
    return holding(proof, address).bytes_from(proof.rom, address)


def watch_target(proof):
    """The callee-saved walks' resolver hook (callee_saved_watch.Checker.resolve): an exact odd value
    inside the derived image, as a call-via destination at `site`, is that routine's address.  The
    call is noted on the proof (the buffer proof's ledgers never roll it back, as they do not roll back
    those walks' premises; a callee-saved check repeated in its other image mode restores it with its
    premises, Checker.call) and stated with the buffer walks' own (`record`).  A mirror is folded, as
    by the resolver."""
    def lookup(value, site):
        address = name(proof, value)
        if address is None:
            return None
        proof.iwram_image_watch_calls.add((canonical(site), address))
        return address
    return lookup


def watch_span(proof):
    """The callee-saved walks' span hook: (bytes, end) for an image address any walk answered."""
    def lookup(address):
        address = canonical(address)
        if not resolved(proof, address) and not any(target == address for _, target in proof.iwram_image_watch_calls):
            return None
        found = holding(proof, address)
        return found.bytes_from(proof.rom, address), found.end
    return lookup


def calls(proof):
    """Every (site, address) call into the image: the buffer walks' and the callee-saved walks'."""
    return set(getattr(proof, 'iwram_image_calls', ())) | set(getattr(proof, 'iwram_image_watch_calls', ()))


def records(proof):
    if not applies(proof):
        return []
    found = calls(proof)
    out = []
    for source, premise in ((image, PREMISE), (second, SECOND_PREMISE)):
        inside = sorted(call for call in found if holding(proof, call[1]) is source(proof))
        if inside:
            out.append(dict(source(proof).evidence, premise=premise, calls=[list(call) for call in inside]))
    return out


def record(proof):
    return next((item for item in records(proof) if item['policy'] == POLICY_NAME), None)


def fingerprint_payload(proof):
    evidence = records(proof)
    if not evidence:
        return None
    # A report with only boot image calls keeps the payload it had.
    if len(evidence) == 1 and evidence[0]['policy'] == POLICY_NAME:
        evidence = evidence[0]
    return json.dumps(evidence, sort_keys=True, separators=(',', ':')).encode()


def lines(proof):
    return [_line(evidence) for evidence in records(proof)]


def _line(evidence):
    start, length = evidence['destination'], evidence['length']
    listed = lambda pairs: ', '.join(f"0x{site:08X}=0x{value:08X}" for site, value in pairs) or 'none'
    calls = ', '.join(f"0x{site:08X} -> 0x{address:08X}" for site, address in evidence['calls'])
    image = (f"0x{start:08X}-0x{start + length:08X} = ROM 0x{evidence['source']:08X} "
             f"({length} bytes, SHA-256 {evidence['sha256']})")
    if evidence['policy'] == SECOND_NAME:
        source, destination, size = evidence['copy']
        return (f"{FIELD}: `{SECOND_NAME}` {image}, the code part of the {size} bytes that CpuSet copies from "
                f"0x{source:08X} to 0x{destination:08X} at 0x{INSTALL_SITE:08X} in 0x{INSTALLER:08X}; calls {calls}; "
                f"ROM words that name a routine's entry {listed(evidence['entries'])}; {evidence['words']} aligned ROM "
                f"words have a value inside, most of them by chance (SHA-256 {evidence['words_sha256']}); "
                f"premise: {evidence['premise']}")
    return (f"{FIELD}: `{POLICY_NAME}` {image} copied by CpuSet at 0x{COPY_SITE:08X} in "
            f"0x{COPIER:08X}, reached on every path 0x{RESET:08X} -> 0x{MAIN:08X} -> 0x{BOOT:08X} -> "
            f"0x{COPIER:08X}; calls {calls}; ROM words inside {listed(evidence['words'])}; "
            f"premise: {evidence['premise']}")
