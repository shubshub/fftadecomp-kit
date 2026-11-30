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
Among the values that certainly do not are addresses of the owner's own code.  The owner switch
adds one producer of them that the plain path cannot have: the dispatch's registers after
``mov pc`` (the table base and the case address; the owner switch's own report line states that
case uses of them are unchecked).  Other producers are not special to the switch, and the plain
path already admits a thunk through them under T1/T2's premise: LR after a BL, the entry or saved
LR, an own address built from immediates, a callee that stores or returns its LR.  This rule
tracks the dispatch registers and LR after the owner's BLs; the rest stay that premise.

In the retry only (``THUNKS``; ``enabled = False`` restores all three refusals), an owner
switch whose calls include canonical thunks (``function_thunk_profile.ALIASES``, ``bx rN;
mov r8, r8`` checked at binding) is armed before the walk, admits those thunk calls in its walk
(recording every call the walk hands to the buffer proof, i.e. inspects), and after the walk
proves over the authenticated owner graph (the graph the walk must equal):

* code-derived registers (r0-r12, lr), each with its kinds: every register the dispatch
  sequence writes at every case entry (``table base`` for the pointer load, ``case address`` for
  the case word), and LR after every BL (``link register``: external, thunk, runtime or the
  owner's same-owner far default);
* an instruction that reads a code-derived register makes every register it writes
  code-derived with the kinds it read, one that reads none clears what it writes; a call clears
  r0-r3 and r12 (its results are unknown values, as every walk models an ordinary call) and r4-r11
  keep their state, except that r0 after a call the buffer walk summarised as a boot-image routine
  (iwram_image_summary_profile) is the link register, which that routine returns in r0;
* joins take the union, to the fixed point over the closed graph;
* a ``bl _call_via_rN`` refuses when rN, or any other register the unknown target can see (r0-r12,
  the callee-saved r4-r11 included), may be code-derived;
* a call the walk inspected (it receives a frame address, so the walk models the callee's memory
  and a stored code address could come back through the frame) refuses when any of r0-r12 may be
  code-derived: the walked callee can read a callee-saved register as well as an argument;
* any store, push or block store that reads a code-derived register (as value, base or index)
  refuses, so no code address the owner built can come back through memory it wrote; so does any
  PC read other than a PC-relative literal load, ``adr`` included (the walk refuses those first);
* the table pointer word is read only by the dispatch's own load.

Any other call that holds a code-derived register relies on the ordinary-call premise.  Its
argument registers (r0-r3, r12) can be closed by the kit's dead-register proof:
``dead_register.prove`` from the callee's entry, then (while ``dead_register.THROUGH_CALLS`` is
enabled) ``dead_register.through_calls``, shows that every path writes each of them before
reading it.  A closed site is recorded with the callee's body hash and every call through_calls
followed, and named in the report line.  A callee-saved r4-r11 is never closed.  Every site with
anything left gets its own premise line naming the call, the callee and each register with its
kinds (kit #350's convention: a line only where a site relies on it).  The premise there is
stated, not checked: the callee is an ordinary call, its results are unknown values, its memory
effects are not modelled and it uses callee-saved registers only to save and restore them.

Outside the retry (``OUTSIDE_RETRY``; ``enabled = False`` restores the retry-only rule) the same proof is
armed for the default plain proof, one that summarises no runtime; no step of it depends on the retry,
which only adds the summarised runtimes.  There only the owner switch frame schema takes it
(``data_buffer_profile.OWNER_SWITCH_FRAME_THUNKS_SCHEMA``): a buffer-call owner refuses.

Only then is the table pointer exempt from the own-span literal check (every other own-span
literal, each case word included, still refuses; the proof itself checks no case-word load).
The proof is recorded in the owner switch record (bound into the buffer fingerprint) and stated in
its report lines; the data-buffer replay reruns the walk and recomputes it.
"""
import function_thunk_profile as function_thunk

SCHEMA = 'owner-switch-call-via-provenance-v1'
LINE = '* buffer owner switch thunks'
RULE = ('no call-via register, and no register r0-r12 that a thunk target or an inspected callee can see, may '
        'hold a dispatch table register or a post-BL link register of the owner, tracked through the owner\'s '
        'registers, and the owner stores none; the table pointer is read only by the dispatch')
PREMISE_LINE = '* buffer owner switch thunks premise'
PREMISE = ('an ordinary call: its results are unknown values, its memory effects are not modelled, and it uses '
           'callee-saved registers only to save and restore them (premise, not checked)')
# The argument registers a dead-register proof can close (r0-r3, r12); r4-r11 are callee-saved.
ARGUMENTS = frozenset((0, 1, 2, 3, 12))
CLOSED = 'code-derived arguments proved dead in the callee'
# The kinds of a code-derived value, by the instruction that produced it.
TABLE, CASE, LINK, DISPATCH = 'table base', 'case address', 'link register', 'dispatch value'


class Policy:
    """The rule's single switch; False restores the link, walk and own-span refusals."""
    enabled = True


THUNKS = Policy()
ENTRIES = frozenset(function_thunk.ALIASES.values())


class OutsideRetry:
    """The plain walk's owner switch outside the division leaf retry (no summarised runtime), which only the
    owner switch frame schema takes (data_buffer_profile); False restores the retry-only rule.

    Only an explicit opt-in reaches it: match.py's default link retried after its strict link's
    LINK_EXCLUSION (link_retries), the data-buffer proof that retry drives, and that schema's replay.
    Every other link and walk keeps the retry-only rule."""
    enabled = True


OUTSIDE_RETRY = OutsideRetry()
# The strict link's refusal of a thunk beside the owner's table (match.call_bindings).
LINK_EXCLUSION = 'switch evidence excludes object, callback and runtime-thunk bindings'


def _leaf():
    import signed_remainder_leaf_profile as leaf
    return leaf


def link_admits(name, target, function_relocations, switch_thunks, function_thunks, frame_thunks=False):
    """call_bindings' switch clause: a canonical thunk beside the owner's table, in the retry, or outside it
    for the owner switch frame schema's walk when the link opts in (frame_thunks, OUTSIDE_RETRY).

    Function literals beside a switch, the switch-thunk selectors and the function-thunk profile
    keep their own rules."""
    return THUNKS.enabled and (_leaf().active() or frame_thunks is True and OUTSIDE_RETRY.enabled) and \
        not function_relocations and switch_thunks is None and \
        not function_thunks and name in function_thunk.ALIASES and function_thunk.ALIASES[name] == target


def link_retries(error, default_route, switch_relocations, switch_thunks, function_relocations):
    """match.py's default link: whether its strict link's thunk refusal is retried with frame_thunks.

    Only the default route's own-table link outside the retry, with no function literal, refused for
    exactly LINK_EXCLUSION; the retried link's owner must then reach the owner switch frame thunks schema,
    or main reports this refusal first.  The strict link records every function literal before it reaches
    the switch's targets, and link_admits refuses a thunk beside one, so such an owner keeps the strict
    link's refusal as it was."""
    return THUNKS.enabled and OUTSIDE_RETRY.enabled and not _leaf().active() and default_route is True and \
        bool(switch_relocations) and switch_thunks is None and not function_relocations and \
        type(error) is ValueError and str(error) == LINK_EXCLUSION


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


def arm(owner, proof, calls, frame_thunks=False):
    """Before the walk: bind the provenance proof to an owner switch that calls thunks.

    In the retry, its summarising proof; outside it, only when the walk opts in (frame_thunks, for the
    owner switch frame schema) and the proof summarises no runtime.  Any other owner, proof or context
    leaves it unarmed, and the walk keeps its refusal."""
    import call_via_target_profile as call_via
    match = call_via.kit_match(proof)
    leaf = _leaf()
    if not THUNKS.enabled or type(proof) is not match.BufferCallProof or proof.owner_switch is not owner:
        return
    if not (leaf.is_summaries(proof.runtime_summaries) if leaf.active() else
            frame_thunks is True and OUTSIDE_RETRY.enabled and proof.runtime_summaries is None):
        return
    if not any(target in match.RUNTIME_HELPERS.values() for target in calls.values()):
        return
    owner.thunks = Provenance(owner, thunk_sites(calls), proof)


def inspected(buffer_proof, site):
    """The walk hands the call at site to the buffer proof; record it.

    A walked callee's own calls are recorded too; prove() only reads the owner's sites."""
    owner = getattr(buffer_proof, 'owner_switch', None)
    provenance = getattr(owner, 'thunks', None)
    if type(provenance) is Provenance and provenance.owner is owner:
        provenance.inspected.add(site)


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
    pointers = [layout['literal'] for layout in owner.layouts()]
    # One table keeps its single offset; several tables give each pointer's offset.
    return pointers[0] if len(pointers) == 1 else frozenset(pointers)


class Provenance:
    """The code-derived register proof of one armed owner switch."""

    def __init__(self, owner, sites, proof):
        self.owner = owner
        self.sites = dict(sites)
        self.proof = proof
        self.inspected = set()
        self.record = None

    def prove(self, data, address):
        """Run the analysis over the owner graph, close what dead_register proves; record it."""
        instructions, edges = self.owner.graph
        summaries = self.proof.runtime_summaries
        runtimes = frozenset(target for target in self.owner.key[2].values()
                             if summaries is not None and summaries.covers(target))
        import iwram_image_summary_profile as image_summary
        record = prove(data, address, instructions, edges, self.owner.layouts(), self.sites,
                       frozenset(self.inspected), runtimes, linked=frozenset(image_summary.sites(self.proof)))
        self.record = close(record, self.proof)
        self.owner.record['thunks'] = self.record
        return self.record


def _kinds(instruction):
    """The kind of what one dispatch instruction writes: the pointer load gives the table base."""
    from capstone.arm import ARM_OP_MEM, ARM_REG_PC
    if instruction.mnemonic == 'ldr' and any(operand.type == ARM_OP_MEM for operand in instruction.operands):
        pc = any(operand.type == ARM_OP_MEM and operand.mem.base == ARM_REG_PC for operand in instruction.operands)
        return TABLE if pc else CASE
    return DISPATCH


def prove(data, address, instructions, edges, layouts, sites, inspected=frozenset(), runtimes=frozenset(),
          linked=frozenset()):
    """The analysis itself, over exact instructions {site: capstone insn} and edges {site: successors}.

    layouts are the owner's table layouts (one, or several under owner_switch_buffer_profile.TABLES):
    every dispatch seeds its own transfer, and every table pointer is read by its own dispatch only.

    inspected are the call sites the walk handed to the buffer proof; runtimes the targets the walk
    summarises (a division runtime's results are a function of its operands, so they keep the
    operands' kinds instead of relying on the ordinary-call premise); linked the call sites whose
    summarised callee returns its own entry LR in r0 (iwram_image_summary_profile), so r0 is the link
    register after them.  Returns the record with
    ``relying``: every other call that receives a code-derived r0-r3/r12, for close().
    """
    from capstone.arm import (ARM_OP_MEM, ARM_REG_LR, ARM_REG_PC, ARM_REG_R0, ARM_REG_R1, ARM_REG_R2,
                              ARM_REG_R3, ARM_REG_R12)
    tracked = frozenset(range(ARM_REG_R0, ARM_REG_R12 + 1)) | {ARM_REG_LR}
    results = (ARM_REG_R0, ARM_REG_R1, ARM_REG_R2, ARM_REG_R3, ARM_REG_R12)
    registers = {register: ARM_REG_R0 + register for register in range(13)}
    dispatches = [(address + layout['dispatch'], address + layout['dispatch'] + 8, address + layout['literal'])
                  for layout in layouts]
    if not dispatches or len({transfer for _, transfer, _ in dispatches}) != len(dispatches) or \
            set(edges) != set(instructions) or address not in instructions or \
            any(transfer not in instructions or instructions[transfer].mnemonic != 'mov'
                for _, transfer, _ in dispatches) or any(site not in instructions for site in sites) or \
            any(instructions[site].mnemonic != 'bl' or not 0 <= register <= 12 or
                instructions[site].operands[0].imm != function_thunk.START + 4 * register
                for site, register in sites.items()):
        raise ValueError('owner switch thunk proof requires the exact owner graph and its thunk sites')
    seeds = {}
    for dispatch, transfer, pointer in dispatches:
        sequence = [site for site in range(dispatch, transfer, 2) if site in instructions]
        if len(sequence) != 4:
            raise ValueError('owner switch thunk proof requires the five-op dispatch')
        seeds[transfer] = {}
        for site in sequence:
            for register in instructions[site].regs_access()[1]:
                if register in tracked:
                    seeds[transfer][register] = frozenset((_kinds(instructions[site]),))
        readers = []
        for site, instruction in instructions.items():
            for operand in instruction.operands:
                if instruction.mnemonic == 'ldr' and operand.type == ARM_OP_MEM and operand.mem.base == ARM_REG_PC:
                    if ((site + 4) & ~3) + operand.mem.disp == pointer:
                        readers.append(site)
        if readers != [dispatch + 2]:
            raise ValueError('owner switch table pointer has a reader other than its dispatch')

    def join(left, right):
        return {register: left.get(register, frozenset()) | right.get(register, frozenset())
                for register in left.keys() | right.keys()}

    def named(state, chosen):
        return ', '.join(f'r{register - ARM_REG_R0} ({", ".join(sorted(state[register]))})'
                         for register in chosen if register in state)

    relying = {}
    states, pending = {address: {}}, [address]
    while pending:
        site = pending.pop()
        instruction = instructions[site]
        tainted = states[site]
        read, written = instruction.regs_access()
        if instruction.mnemonic == 'bl':
            target = instruction.operands[0].imm
            arguments = [register for register in results if register in tainted]
            # Everything a callee can see: the argument registers and the callee-saved r4-r11.
            held = sorted(register for register in tainted if register != ARM_REG_LR)
            register = sites.get(site)
            if register is not None and registers[register] in tainted:
                raise ValueError(f'owner switch thunk register may hold a code address of the owner at '
                                 f'0x{site:08X} (r{register})')
            local = address <= target < address + len(data)
            if register is not None and held:
                raise ValueError(f'owner switch thunk call hands a code-derived {named(tainted, held)} to its '
                                 f'target at 0x{site:08X}')
            if not local and held and site in inspected:
                raise ValueError(f'owner switch thunk proof refuses a code-derived {named(tainted, held)} at '
                                 f'the inspected call at 0x{site:08X}')
            runtime = target in runtimes
            if not local and held and not runtime:
                previous = relying.setdefault(site, (target, {}))[1]
                for kept in held:
                    previous[kept] = previous.get(kept, frozenset()) | tainted[kept]
            # A same-owner BL is a jump that loses LR; any other BL returns unknown results.
            outgoing = dict(tainted) if local else {key: value for key, value in tainted.items()
                                                    if key not in results}
            if runtime and arguments:
                kinds = frozenset().union(*(tainted[argument] for argument in arguments))
                outgoing.update({result: kinds for result in results})
            outgoing[ARM_REG_LR] = frozenset((LINK,))
            if site in linked and not local:
                # The summarised boot-image routine returns the call's own return address in r0.  Its
                # other results hold no code address: the site is a `bl _call_via_rN`, and a thunk site
                # with any code-derived register refused above, so nothing it copies or keeps was one.
                outgoing[ARM_REG_R0] = frozenset((LINK,))
        else:
            literal = instruction.mnemonic == 'ldr' and any(
                operand.type == ARM_OP_MEM and operand.mem.base == ARM_REG_PC for operand in instruction.operands)
            if ARM_REG_PC in read and not literal or instruction.mnemonic == 'adr':
                raise ValueError(f'owner switch thunk proof refuses a program-counter read at 0x{site:08X}')
            hit = [register for register in read if register in tainted]
            if hit and (instruction.mnemonic.startswith(('str', 'stm')) or instruction.mnemonic == 'push'):
                raise ValueError(f'owner switch thunk proof refuses a stored code address at 0x{site:08X}')
            changed = [register for register in written if register in tracked]
            outgoing = {key: value for key, value in tainted.items() if key not in changed}
            if hit:
                kinds = frozenset().union(*(tainted[register] for register in hit))
                for register in changed:
                    outgoing[register] = kinds
        for successor in edges[site]:
            facts = join(outgoing, seeds[site]) if site in seeds else outgoing
            previous = states.get(successor)
            merged = facts if previous is None else join(previous, facts)
            if merged != previous:
                states[successor] = merged
                pending.append(successor)
    if set(states) != set(instructions):
        raise ValueError('owner switch thunk proof does not cover the owner graph')
    return dict(schema=SCHEMA, sites=[[site, register] for site, register in sorted(sites.items())],
                relying=[[site, target, [[argument - ARM_REG_R0, sorted(kinds)]
                                         for argument, kinds in sorted(arguments.items())]]
                         for site, (target, arguments) in sorted(relying.items())])


def close(record, proof):
    """Split record's relying calls into dead-proved arguments and per-site premises.

    Only argument registers (r0-r3, r12) can be closed: dead_register.prove from the callee's entry,
    then (while dead_register.THROUGH_CALLS is enabled) dead_register.through_calls, must show every
    path writes each of them before reading it.  The callee's body hash and every call through_calls
    followed are recorded.  A callee-saved r4-r11 is never closed: the site keeps the premise that
    the callee uses it only to save and restore it.
    """
    import dead_register
    from capstone.arm import ARM_REG_R0
    closed, premises = [], []
    for site, target, received in record['relying']:
        arguments = frozenset(ARM_REG_R0 + register for register, _ in received if register in ARGUMENTS)
        proved = None
        if arguments:
            try:
                data = proof.span(target)
                dead_register.prove(target, arguments, dead_register.thumb_step(target, data),
                                    end='ends live', cycle='cycle', budget='budget')
                proved = ('entry', [])
            except ValueError:
                if dead_register.THROUGH_CALLS.enabled:
                    try:
                        _, followed, _ = dead_register.through_calls(proof, target, arguments)
                        proved = ('through calls', followed)
                    except ValueError:
                        proved = None
        remaining = [[register, kinds] for register, kinds in received
                     if proved is None or register not in ARGUMENTS]
        if proved is not None:
            closed.append([site, target, sorted(register - ARM_REG_R0 for register in arguments), proved[0],
                           dead_register.sha(proof.span(target)), proved[1]])
        if remaining:
            premises.append([site, target, remaining])
    return dict(schema=record['schema'], sites=record['sites'], closed=closed, premises=premises)


def lines(record):
    """The report lines of a recorded proof: the rule, then one premise line per relying site."""
    sites = ', '.join(f'0x{site:08X} (r{register})' for site, register in record['sites'])
    import dead_register
    closed = (f'; {CLOSED} at ' + ', '.join(
        f'0x{site:08X} (0x{target:08X} {"/".join(f"r{register}" for register in registers)}, {method}, '
        f'body {body[:16]}' + (f'; followed: {dead_register.followed_text(followed)}' if followed else '') + ')'
        for site, target, registers, method, body, followed in record['closed'])) if record['closed'] else ''
    out = [f'{LINE}: `{record["schema"]}` call-via at {sites}: {RULE}{closed}']
    for site, target, arguments in record['premises']:
        received = ', '.join(f'r{register} ({", ".join(kinds)})' for register, kinds in arguments)
        out.append(f'{PREMISE_LINE}: call at 0x{site:08X} to 0x{target:08X} receives {received}: {PREMISE}')
    return out
