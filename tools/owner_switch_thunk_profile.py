"""Canonical call-via thunks beside the division leaf retry's owner switch.

The default path's division leaf retry (signed_remainder_leaf_profile) summarises the four
pinned word runtimes in the plain stack-argument buffer walk, and that walk takes the owner's
own guarded jump table through owner_switch_buffer_profile.  An owner that also calls through
agbcc's ``_call_via_rN`` thunks was refused three times over: the link's switch clause
(``switch evidence excludes object, callback and runtime-thunk bindings``), the walk's root
switch check (``switch evidence excludes fixed frames and runtime call thunks``) and the
own-span literal check, which counts the owner's table pointer as a literal naming its own code.

The refusal guards one thing.  The walk treats a thunk call that passes no frame address as an
ordinary call through an external value, exactly as the plain and function-literal walks do
(call_via_target_profile T1/T2): the call premise is that the register names an ABI function.
The values that certainly do not are addresses of the owner's own code, and without a switch the
owner never builds one (no literal may name its own bytes; the walk refuses every other read of
PC).  An owner switch adds two producers: the dispatch's registers after ``mov pc`` (the table
base, the entry address and the case word; the owner switch's own report line states that case
uses of them are unchecked) and LR after a BL, which holds that BL's return address in the owner.
Only a thunk call turns either into a control transfer.

In the retry only (``THUNKS``; ``enabled = False`` restores all three refusals), an owner
switch whose calls include canonical thunks (``function_thunk_profile.ALIASES``, ``bx rN;
mov r8, r8`` checked at binding) is armed before the walk, admits those thunk calls in its walk,
and after the walk proves over the authenticated owner graph (the graph the walk must equal):

* code-derived registers (r0-r12, lr): every register the dispatch sequence writes is
  code-derived at every case entry, and LR is code-derived after every BL (external, thunk,
  runtime or the owner's same-owner far default);
* an instruction that reads a code-derived register makes every register it writes
  code-derived, one that reads none clears what it writes; a call clears r0-r3 and r12 (its
  results are unknown values, as every walk models an ordinary call) and r4-r11 keep their state;
* joins take the union, to the fixed point over the closed graph;
* a ``bl _call_via_rN`` whose rN may be code-derived refuses; so does any store, push or block
  store that reads a code-derived register (as value, base or index), so no code address the
  owner built can come back through memory it wrote; and any PC read other than a PC-relative
  literal load (the walk refuses those first);
* the table pointer word is read only by the dispatch's own load.

Only then is the table pointer exempt from the own-span literal check (every other own-span
literal, each case word included, still refuses).  The proof is recorded in the owner switch
record (bound into the buffer fingerprint) and stated in one report line; the data-buffer replay
reruns the walk and recomputes it.

Premise, stated and not closed: what a callee does with a code-derived value left in an argument
register (a stale table register at a call with fewer arguments) is the ordinary-call premise every
walk already relies on: a callee that receives no frame address is not walked, its results are
unknown values and its memory effects are not modelled.  T1/T2 rely on the same premise today for a
thunk through a callee's result (``r = f(); r()``), and the owner switch for its unchecked table
registers.  What this rule closes is the owner's own flow: no instruction of the owner moves a code
address it built into a thunk register or into memory.
"""
import function_thunk_profile as function_thunk

SCHEMA = 'owner-switch-call-via-provenance-v1'
LINE = '* buffer owner switch thunks'
RULE = ('no call-via register may hold a dispatch table register or a post-BL link register of the owner, '
        'tracked through the owner\'s registers, and the owner stores none; the table pointer is read only by '
        'the dispatch; callees (results unknown, memory unmodelled) are the ordinary-call premise')


class Policy:
    """The rule's single switch; False restores the link, walk and own-span refusals."""
    enabled = True


THUNKS = Policy()
ENTRIES = frozenset(function_thunk.ALIASES.values())


def _leaf():
    import signed_remainder_leaf_profile as leaf
    return leaf


def link_admits(name, target, function_relocations, switch_thunks, function_thunks):
    """call_bindings' switch clause: a canonical thunk beside the owner's table, in the retry only.

    Function literals beside a switch, the switch-thunk selectors and the function-thunk profile
    keep their own rules."""
    return THUNKS.enabled and _leaf().active() and not function_relocations and switch_thunks is None and \
        not function_thunks and name in function_thunk.ALIASES and function_thunk.ALIASES[name] == target


def thunk_sites(calls):
    """{site: register} of the calls into the reserved thunk range; a non-canonical one refuses."""
    import match
    sites = {}
    for site, target in sorted(calls.items()):
        if target in match.RUNTIME_HELPERS.values():
            if target not in ENTRIES:
                raise ValueError('owner switch thunks require canonical _call_via_r0.._call_via_r12 calls')
            sites[site] = (target - function_thunk.START) // 4
    return sites


def arm(owner, proof, calls):
    """Before the walk: bind the provenance proof to an owner switch that calls thunks.

    Any other owner, proof or context leaves it unarmed, and the walk keeps its refusal."""
    import call_via_target_profile as call_via
    match = call_via.kit_match(proof)
    leaf = _leaf()
    if not THUNKS.enabled or not leaf.active() or type(proof) is not match.BufferCallProof or \
            proof.owner_switch is not owner or not leaf.is_summaries(proof.runtime_summaries):
        return
    if not any(target in match.RUNTIME_HELPERS.values() for target in calls.values()):
        return
    owner.thunks = Provenance(owner, thunk_sites(calls))


def armed(buffer_proof, target):
    """verify_leaf_instructions' root switch check: this proof's owner switch admits the thunk."""
    owner = getattr(buffer_proof, 'owner_switch', None)
    provenance = getattr(owner, 'thunks', None)
    return THUNKS.enabled and type(provenance) is Provenance and provenance.owner is owner and \
        target in ENTRIES and target in {function_thunk.START + 4 * register
                                          for register in provenance.sites.values()}


def table_pointer(buffer_proof):
    """The owner switch table pointer offset when its provenance proof is recorded, else None."""
    owner = getattr(buffer_proof, 'owner_switch', None)
    provenance = getattr(owner, 'thunks', None)
    if not THUNKS.enabled or type(provenance) is not Provenance or provenance.record is None or \
            owner.record.get('thunks') != provenance.record:
        return None
    return owner.record['switch']['literal']


class Provenance:
    """The code-derived register proof of one armed owner switch."""

    def __init__(self, owner, sites):
        self.owner = owner
        self.sites = dict(sites)
        self.record = None

    def prove(self, data, address):
        """Run the analysis over the owner graph; record it into the owner switch record."""
        instructions, edges = self.owner.graph
        layout = self.owner.record['switch']
        self.record = prove(data, address, instructions, edges, layout, self.sites)
        self.owner.record['thunks'] = self.record
        return self.record


def prove(data, address, instructions, edges, layout, sites):
    """The analysis itself, over exact instructions {site: capstone insn} and edges {site: successors}."""
    from capstone.arm import (ARM_OP_MEM, ARM_REG_LR, ARM_REG_PC, ARM_REG_R0, ARM_REG_R1, ARM_REG_R2,
                              ARM_REG_R3, ARM_REG_R12)
    tracked = frozenset(range(ARM_REG_R0, ARM_REG_R12 + 1)) | {ARM_REG_LR}
    results = frozenset((ARM_REG_R0, ARM_REG_R1, ARM_REG_R2, ARM_REG_R3, ARM_REG_R12))
    registers = {register: ARM_REG_R0 + register for register in range(13)}
    dispatch, transfer = address + layout['dispatch'], address + layout['dispatch'] + 8
    pointer = address + layout['literal']
    if set(edges) != set(instructions) or address not in instructions or transfer not in instructions or \
            instructions[transfer].mnemonic != 'mov' or any(site not in instructions for site in sites) or \
            any(instructions[site].mnemonic != 'bl' or not 0 <= register <= 12 or
                instructions[site].operands[0].imm != function_thunk.START + 4 * register
                for site, register in sites.items()):
        raise ValueError('owner switch thunk proof requires the exact owner graph and its thunk sites')
    seeds = frozenset(register for site in range(dispatch, transfer, 2) if site in instructions
                      for register in instructions[site].regs_access()[1] if register in tracked)
    if len([site for site in range(dispatch, transfer, 2) if site in instructions]) != 4:
        raise ValueError('owner switch thunk proof requires the five-op dispatch')
    readers = []
    for site, instruction in instructions.items():
        for operand in instruction.operands:
            if instruction.mnemonic == 'ldr' and operand.type == ARM_OP_MEM and operand.mem.base == ARM_REG_PC:
                if ((site + 4) & ~3) + operand.mem.disp == pointer:
                    readers.append(site)
    if readers != [dispatch + 2]:
        raise ValueError('owner switch table pointer has a reader other than its dispatch')
    states, pending = {address: frozenset()}, [address]
    while pending:
        site = pending.pop()
        instruction = instructions[site]
        tainted = states[site]
        read, written = instruction.regs_access()
        if instruction.mnemonic == 'bl':
            register = sites.get(site)
            if register is not None and registers[register] in tainted:
                raise ValueError(f'owner switch thunk register may hold a code address of the owner at '
                                 f'0x{site:08X} (r{register})')
            # A same-owner BL is a jump that loses LR; any other BL returns unknown results.
            if address <= instruction.operands[0].imm < address + len(data):
                outgoing = tainted | {ARM_REG_LR}
            else:
                outgoing = (tainted - results) | {ARM_REG_LR}
        else:
            literal = instruction.mnemonic == 'ldr' and any(
                operand.type == ARM_OP_MEM and operand.mem.base == ARM_REG_PC for operand in instruction.operands)
            if ARM_REG_PC in read and not literal:
                raise ValueError(f'owner switch thunk proof refuses a program-counter read at 0x{site:08X}')
            hit = tainted & set(read)
            if hit and (instruction.mnemonic.startswith(('str', 'stm')) or instruction.mnemonic == 'push'):
                raise ValueError(f'owner switch thunk proof refuses a stored code address at 0x{site:08X}')
            changed = frozenset(register for register in written if register in tracked)
            outgoing = (tainted | changed) if hit else (tainted - changed)
        for successor in edges[site]:
            facts = outgoing | seeds if site == transfer else outgoing
            previous = states.get(successor)
            merged = facts if previous is None else previous | facts
            if merged != previous:
                states[successor] = merged
                pending.append(successor)
    if set(states) != set(instructions):
        raise ValueError('owner switch thunk proof does not cover the owner graph')
    return dict(schema=SCHEMA, sites=[[site, register] for site, register in sorted(sites.items())])


def lines(record):
    """The report line of a recorded proof."""
    sites = ', '.join(f'0x{site:08X} (r{register})' for site, register in record['sites'])
    return [f'{LINE}: `{record["schema"]}` call-via at {sites}: {RULE}']
