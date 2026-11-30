"""The boot IWRAM image's clear and copy routines as summarised calls in the default buffer walk.

FFTA's boot copy (iwram_image_profile, the image rule) places three routines in IWRAM, reached through
the function table at 0x0836D4B8 and `_call_via_rN`: clear(dst, n) at 0x03005E78, fill(dst, n, byte) at
0x03005EAC and copy(dst, src, n) at 0x03005EE8.  A frame address passed as clear's or copy's
destination, or copy's source, makes the buffer walk enter the routine and refuse at its alignment
test (`ands` of the pointer with 3, which reads the pointer's value).

This module summarises such a call where the pinned copy helper is summarised
(copy_helper_summary_profile): the plain stack-argument buffer proof of the default path and its
function-literal twin, built with a copy-helper index, in every walk of a function's own frame (the
owner's and each inspected callee's core walk), at a call whose target the image rule's resolver
answered on this proof with the clear's or the copy's canonical address, while R0 (or, for copy, R0
or R1) holds a tracked frame address:

1. the routine's bytes, as the image rule maps them (the image bytes from its address), start with
   the pinned bytes: 50 for clear, 62 for copy, each with its SHA-256;
2. the count (clear R1, copy R2) is an exact constant n, 1 <= n <= MAX_COUNT;
3. no alias is in the count register or LR, and every alias argument and stack-passed pointer word is
   a valid local pointer;
4. the routine's effect for this n is proved by executing its pinned bytes on the copy helper's
   symbolic Thumb engine, once per destination (and, for copy, source) alignment: symbolic regions,
   opaque memory and entry registers, and a refusal for any branch, address or arithmetic that
   depends on an opaque value.  The run must show:
   * clear writes exactly [dst, dst+n), each byte zero; copy writes exactly [dst, dst+n), each byte
     the source byte at its own offset, and reads only [src, src+n); both touch only their own save
     words besides;
   * the return is through the saved entry LR with SP, LR and R4-R12 restored, and the entry R3 and
     R12 are never read;
   * clear returns R0 = the entry LR, R1 = 0, R2 = dst+n and R3 = the entry R3; copy returns R0 = the
     entry LR, R1 = src+n, R2 = 0 and R3 = dst+n;
5. a local destination lies in allocated local words and holds no pointer-bearing or
   return-carrying word; a local source lies in allocated local words and holds no pointer-bearing
   word; a local source and a local destination are disjoint;
6. the proof has no word-provenance, callee-frame or other summary context, as for the copy helper,
   except that the default path's division leaf retry is allowed: its runtime summaries
   (signed_remainder_leaf_profile) replace only calls of the pinned division runtimes, so every other
   call, this one included, is walked as the plain walk has it; released forwarded words below SP are
   handed back unchanged, which needs both routines to use SP only by PUSH and POP (checked on the
   pinned bytes).

Result.  Every register that may hold a frame address at the return is handed back as a tracked
alias with its exact offset: clear's R2 = dst+n, and an R3 or R12 alias at the call (the routine
never reads or writes either); copy's R1 = src+n and R3 = dst+n, and an R12 alias.  What is dropped
is proved by the run to hold no frame address at the return: R0 (the entry LR, a code address),
clear's R1 and copy's R2 (zero), clear's entry R2 and copy's entry R3 (overwritten before any read).
Each dropped alias is named on the report line.  Every returned alias is then checked like any
alias.  R0 at the return is the call's own return address: owner_switch_thunk_profile's
code-derived register proof marks it as the link register after a summarised call.

The fill routine is not summarised (its R3 at the return depends on the path); a call into it is
walked and refused as before.  Every distinct observation is one report line, bound into the buffer
fingerprint and recomputed by replay.

Not proved: that IWRAM still holds the boot copy at the call (the image rule's premise
`iwram-boot-image-unmodified-v1`, which every report whose walk calls into the image already
states), the physical stack, that a range that is not local misses the live frame (the standing
premise of the buffer walk for every untracked pointer), or termination beyond the bounded run.
"""
from dataclasses import dataclass
import hashlib
import json

import match
import copy_helper_summary_profile as engine
import iwram_image_profile as iwram_image

SCHEMA = 'iwram-image-routine-summary-v1'
FIELD = '* buffer image routine summary'
MAX_COUNT = 256
R0 = match.ARM_REG_R0
R1, R2, R3, R12, LR = R0 + 1, R0 + 2, R0 + 3, match.ARM_REG_R12, match.ARM_REG_LR


class Policy:
    """A maintainer's switch."""

    def __init__(self):
        self.enabled = True


POLICY = Policy()


@dataclass(frozen=True)
class Routine:
    name: str
    size: int
    sha256: str
    count_register: int


# The pinned routines, by canonical IWRAM address (ROM 0x08A38A2C and 0x08A38A9C in the boot copy).
ROUTINES = {
    0x03005E78: Routine('clear', 50, '0dbe8fb48536010f6573169bf01637e474a3dff7d66bc1174ed0ba8bb0540a64', R1),
    0x03005EE8: Routine('copy', 62, '7355c066ceefe4e223674ecfa73346a0f70550c063130130ce8f3e0351e101a7', R2),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def _zero(offset, cell):
    """a value other than zero"""
    return type(cell) is int and cell == 0


def _own_source_byte(offset, cell):
    """a value other than the source byte at its own offset"""
    return cell == engine.SourceByte(offset)


def run(routine, body, count, destination_alignment, source_alignment=0):
    """Execute one pinned routine's bytes on symbolic regions; return the observed effect (see the
    module text for what the run must show)."""
    require(routine in ROUTINES.values() and type(body) is bytes and len(body) == routine.size and
            type(count) is int and 1 <= count <= MAX_COUNT and destination_alignment in range(4) and
            source_alignment in range(4) and (routine.name == 'copy' or source_alignment == 0),
            'image routine run requires exact bounded inputs')
    name = f'image {routine.name} routine'
    destination = engine.Pointer('destination', 0)
    if routine.name == 'clear':
        initial, memory, written = {0: destination, 1: count}, {}, _zero
    else:
        initial = {0: destination, 1: engine.Pointer('source', 0), 2: count}
        memory, written = {('source', i): engine.SourceByte(i) for i in range(count)}, _own_source_byte
    state = engine._execute(body, ROUTINES_BY_NAME[routine.name], count,
                            dict(destination=destination_alignment, source=source_alignment), initial, memory,
                            name=name, written=written)
    registers, entry = state.registers, state.entry_tokens
    require(state.returned, f'{name} reached no return within its step budget')
    require(registers[13] == engine.Pointer('stack', 0) and registers[14] == entry[14] and
            all(registers[i] == entry[i] for i in range(4, 13)),
            f'{name} does not restore SP, LR and R4-R12')
    require(not state.entry_reads, f'{name} reads the entry R3 or R12')
    if routine.name == 'clear':
        require(registers[0] == entry[14] and registers[1] == 0 and
                registers[2] == engine.Pointer('destination', count) and registers[3] == entry[3],
                f'{name} return registers differ from R0 = LR, R1 = 0, R2 = dst+n, R3 = the entry R3')
        expected = 0
    else:
        require(registers[0] == entry[14] and registers[1] == engine.Pointer('source', count) and
                registers[2] == 0 and registers[3] == engine.Pointer('destination', count),
                f'{name} return registers differ from R0 = LR, R1 = src+n, R2 = 0, R3 = dst+n')
        expected = None
    # Writes outside [0, count) were refused by the engine, so this makes the write set exactly [0, count).
    require(all(state.memory.get(('destination', i)) == (engine.SourceByte(i) if expected is None else expected)
                for i in range(count)),
            f'{name} does not write every destination byte with its value')
    return dict(routine=routine.name, destination_alignment=destination_alignment,
                source_alignment=source_alignment, steps=len(state.trace), trace=state.trace,
                reads=state.reads, writes=state.writes)


# The engine runs from an entry address; the bytes are the routine's own, so its offset 0 is the entry.
ROUTINES_BY_NAME = {routine.name: address for address, routine in ROUTINES.items()}


def contract(routine, body, count):
    """Every alignment case of one routine and count (4 for clear, 16 for copy), and their digest."""
    sources = range(4) if routine.name == 'copy' else (0,)
    cases = [run(routine, body, count, d, s) for d in range(4) for s in sources]
    return dict(routine=routine.name, count=count, cases=len(cases),
                steps=[min(case['steps'] for case in cases), max(case['steps'] for case in cases)],
                execution_sha256=hashlib.sha256(json.dumps(cases, separators=(',', ':')).encode()).hexdigest())


def stack_plain(body, address):
    """True when every instruction of the pinned routine touches SP only by PUSH or POP."""
    decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
    decoder.detail = True
    instructions = list(decoder.disasm(body, address))
    if sum(instruction.size for instruction in instructions) != len(body):
        return False
    for instruction in instructions:
        read, written = instruction.regs_access()
        if (match.ARM_REG_SP in read or match.ARM_REG_SP in written) and instruction.mnemonic not in ("push", "pop"):
            return False
    return True


def sites(proof):
    """{call site: routine name} of every summarised call this proof recorded (for the owner switch's
    code-derived register proof); empty without summaries."""
    summaries = getattr(proof, 'image_summaries', None)
    if summaries is None:
        return {}
    return {record['site']: record['routine'] for record in summaries.observations.values()}


class ImageSummaries:
    """The image routine summaries of one plain buffer proof: contracts and sites."""

    def __init__(self, rom):
        require(type(rom) is bytes, 'image summaries require an immutable ROM snapshot')
        self.rom = rom
        self.contracts = {}
        self.observations = {}

    @staticmethod
    def covers(proof, address, arguments):
        """A call the image rule resolved to the clear or the copy, with a local alias in R0 (or the copy's R1),
        which the walk always refuses."""
        canonical = iwram_image.canonical(address) if isinstance(address, int) else address
        routine = ROUTINES.get(canonical)
        return POLICY.enabled and routine is not None and iwram_image.resolved(proof, address) and \
            (R0 in arguments or routine.name == 'copy' and R1 in arguments)

    def identity(self, proof, address):
        routine = ROUTINES[iwram_image.canonical(address)]
        mapped = proof.span(address)
        require(type(mapped) is bytes and len(mapped) >= routine.size and
                hashlib.sha256(mapped[:routine.size]).hexdigest() == routine.sha256,
                'mapped image routine differs from the pinned routine')
        return routine, mapped[:routine.size], mapped

    def call(self, proof, address, arguments, stack, incoming, protected, *, constants, site, words):
        """Apply the summary inside BufferCallProof.check_call."""
        canonical = iwram_image.canonical(address)
        try:
            import signed_remainder_leaf_profile as remainder_leaf
            require(proof.image_summaries is self and proof.stack_arguments and not words and not (
                proof.word_provenance or proof.callee_frames or proof.single_word_stores or
                proof.forwarded_stack_arguments and not proof.default_forwarding or
                proof.exact_alias_state_budget is not None or
                proof.bios_fill_proof is not None or proof.discarded_exit_scratch is not None or
                proof.runtime_summaries is not None and not remainder_leaf.is_summaries(proof.runtime_summaries)),
                'image summary excludes word-provenance, callee-frame and other summary contexts')
            require(type(site) is int, 'image summary requires an actual call site')
            routine, body, mapped = self.identity(proof, address)
            # Released forwarded words below SP (forwarded_slot_profile) are handed back unchanged; the
            # pinned routines use SP only by PUSH and POP, so they read no word below SP they did not write.
            released = {key: arguments[key] for key in match.stale_words(arguments).values()}
            arguments = {key: value for key, value in arguments.items() if key not in released}
            if released:
                require(proof.default_forwarding, 'released forwarded words reach only the default forwarding proofs')
                require(stack_plain(body, canonical),
                        'image routine must use SP only by PUSH and POP beside released forwarded words')
            require(routine.count_register not in arguments and LR not in arguments,
                    'image summary refuses a local pointer in the count register or LR')
            for offset in (*arguments.values(), *incoming.values()):
                proof.validate_pointer_value(offset, stack)
            count = constants.get(routine.count_register)
            require(type(count) is int and 1 <= count <= MAX_COUNT,
                    f'image summary count must be an exact constant from 1 to {MAX_COUNT}')
            key = (routine.name, count)
            if key not in self.contracts:
                self.contracts[key] = contract(routine, body, count)
            destination = arguments.get(R0)
            source = arguments.get(R1) if routine.name == 'copy' else None
            for start, write in ((destination, True), (source, False)):
                if start is None:
                    continue
                for offset in range(start, start + count):
                    proof.access(offset, 1, stack)
                first, last = (start + 4 * len(stack)) // 4, (start + count - 1 + 4 * len(stack)) // 4
                require(not any(start < slot + 4 and start + count > slot for slot in protected) and
                        not (write and any(stack[slot][0] for slot in range(first, last + 1))),
                        'image routine destination overlaps a pointer-bearing or return-carrying word' if write else
                        'image routine source overlaps a pointer-bearing word')
            require(destination is None or source is None or
                    destination + count <= source or source + count <= destination,
                    'image routine source and destination overlap')
            # The registers the run proves may hold a frame address at the return, as tracked aliases.
            result = {}
            if routine.name == 'clear':
                if destination is not None:
                    result[R2] = destination + count
                kept = (R3, R12)
            else:
                if source is not None:
                    result[R1] = source + count
                if destination is not None:
                    result[R3] = destination + count
                kept = (R12,)
            kept = {register: arguments[register] for register in kept if register in arguments}
            result.update(kept)
            result.update(released)
            proof.dependencies[canonical] = mapped
            dropped = sorted([register - R0, arguments[register]] for register in arguments
                             if register not in result and register not in released)
            record = dict(routine=routine.name, address=canonical, site=site, count=count,
                          frame_bytes=4 * len(stack), destination=destination, source=source,
                          returned=sorted([register - R0, result[register]] for register in result
                                          if register not in kept and register not in released),
                          kept=sorted([register - R0, offset] for register, offset in kept.items()),
                          dropped=dropped,
                          incoming=sorted([slot, target] for slot, target in incoming.items()),
                          protected=sorted(protected))
            self.observations[json.dumps(record, sort_keys=True)] = record
        except ValueError as error:
            raise ValueError(f'buffer callee 0x{canonical:08X}: {error}') from error
        return proof.word_result(result, {})

    def evidence(self):
        return dict(policy=SCHEMA,
                    routines={f'0x{address:08X}': routine.sha256 for address, routine in sorted(ROUTINES.items())},
                    contracts=[self.contracts[key] for key in sorted(self.contracts)],
                    observations=[self.observations[key] for key in sorted(self.observations)])

    def lines(self):
        """One report line per observation; empty when nothing was summarised."""
        def where(offset, frame):
            return 'external' if offset is None else f'sp{offset + frame:+d}'

        def registers(pairs, frame):
            return ' '.join(f'r{register}=sp{offset + frame:+d}' for register, offset in pairs) or 'none'
        lines = []
        for key in sorted(self.observations):
            record = self.observations[key]
            frame = record['frame_bytes']
            contract_record = self.contracts[(record['routine'], record['count'])]
            source = f', source {where(record["source"], frame)}' if record['routine'] == 'copy' else ''
            lines.append(f'{FIELD}: `{SCHEMA}` {record["routine"]} 0x{record["address"]:08X} at '
                         f'0x{record["site"]:08X}: count {record["count"]}, destination '
                         f'{where(record["destination"], frame)}{source}; returns '
                         f'{registers(record["returned"], frame)}; keeps {registers(record["kept"], frame)}; '
                         f'drops {registers(record["dropped"], frame)}; pointer words {len(record["protected"])}; '
                         f'contract {contract_record["cases"]} cases {contract_record["execution_sha256"][:16]}')
        return lines
