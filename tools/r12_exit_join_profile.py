"""A call-free body whose plain walk refuses only because IP holds its own frame address on some paths.

agbcc may hoist a local array's base into R12 (IP) ahead of a loop and never rewrite it.  On the loop's
exit path IP then holds the frame address; on a path that skips the loop it holds nothing the walk
tracks.  The default path's plain walk (no stack-argument proof) refuses such a body at whichever of
two points it meets first, which depends only on the order it visits the paths:

* the join, where it needs every alias to agree and its one discharge,
  `match.stack_alias_overwritten_before_use`, does not count a return as a kill:
  `inconsistent stack aliases at control-flow join`;
* a return reached with IP still holding the address (r12_exit_scratch_profile, rule 1):
  `local stack pointer escapes through a return register: r12 at a return of a walk without a
  stack-argument proof`.

A call-free body gets no other walk after either refusal (`default_stack_index_profile` takes only
its own three triggers).  A body with calls is walked by the stack-argument proof anyway, which keeps
such an R12 as a tracked possible alias and states it at the root's returns under the premise of
`r12_exit_scratch_profile` (kit #588).

This rule (`POLICY`, the one switch) retries a call-free Thumb body once with that same default
stack-argument walk (`match.BufferCallProof(stack_arguments=True, ...)`, the walk the stack-index
retry uses), and keeps it only when all of these hold.

Trigger, checked on the plain refusal before the retry; a miss raises the plain refusal unchanged:

1. the refusal is the join refusal (`join_refusal`, raised by `match.verify_leaf_instructions`,
   carries the join; its type and text are the plain refusal's) where R12 differs, held on one side
   only, as an own-frame entry-SP offset below the entry SP, every other differing register is
   overwritten before any use (the plain walk's own discharge, so R12 is what it could not discharge),
   and R12 is dead from the join with every exit (`bx`, `pop {..., pc}`) counted as its end: no path
   reads R12, calls or raises a SWI before a write of it or an exit (liveness,
   `match.stack_alias_overwritten_before_use`, so a loop that never reads R12 is dead too);
2. or the refusal is the R12 return refusal above (`RETURN_TRIGGER`).

The retried walk carries a `Watch`, which records each join of the root's own walk where R12 is held
on one side only (it changes nothing in the walk).  A return-triggered retry whose walk saw no such
join, or one where another register is used or from which R12 is not dead, as in 1, is not this rule's
shape (a body that holds the address on every path, say): its plain refusal is raised unchanged.  So is a
refused walk of either trigger that saw no such join.  Otherwise, after the walk admits
(a refusal of the walk or of these checks is reported after the plain one):

3. the walk has no other buffer evidence (no inspected call, stack-index record or summarised
   runtime site), so this record is what makes it a buffer report;
4. the walk recorded R12 at one or more returns (the #588 ledger), and every such return and every
   watched join hold the same own-frame offset;
5. at every watched join each other register whose alias differs is overwritten before any use (the
   plain walk's own discharge), so R12 is what it could not discharge; R12 is dead from every watched
   join with exactly those verified returns as the exits, and each of those returns is reached from a
   watched join (removing it breaks some join's proof): every R12 value the premise covers at a
   return comes from a path-dependent join, and nothing reads it;
6. the plain walk modulo R12 admits: the default plain walk, re-run as match.py runs it
   (`plain_refusal`), with the record's `Modulo` on its proof.  That changes two things, both for
   R12 only.  Where the walk merges states whose R12 differs, each side holding the record's offset
   or nothing, the plain discharge counts the record's returns as exits for R12: R12 is discharged
   when it is dead from there to those returns.  This is not limited to the watched joins: the plain
   walk keeps one state per instruction, so the state a join changed meets the old one again at each
   instruction after it and the discharge is checked there too.  At a return of the record, R12
   holding the record's offset is not refused (the #588 premise the retried walk states there).
   Every other register, join, return and instruction keeps the plain walk's rules.

The stack-argument walk merges the root's other joins more loosely than the plain walk: possible
aliases, split joins (`split_join_profile`), conflicted words, cursor loops.  The plain walk stops at
its first refusal, so a retry triggered there has not seen the rest of the body.  Condition 6 walks
all of it: a body whose plain walk would refuse anything after the R12 refusal (another register
used after a later join, an access it cannot check) keeps its refusal.  So the retry admits exactly
the bodies that the plain walk admits once R12, holding the record's offset, may die at the record's
returns and is stated there, and that the stack-argument walk admits with conditions 3-5.

Nothing is dropped.  The stack-argument join keeps R12 as a tracked possible alias with its exact
offset, so any later use would be checked as a frame access, and the root's return records it under
`thumb-discarded-exit-scratch-r12-v1` (its line prints as for every other root).  The only consumer
left is the caller after the return; the premise covers it: IP is call-clobbered scratch, no caller
reads it after the call, which the kit does not check.  The deadness conditions only narrow the rule
to the case where that is the join's whole effect.

The record makes `BufferCallProof.buffer_evidence()` true, prints one `* buffer r12 exit join:` line
(compared on replay with the other buffer lines) and is bound into the buffer proof fingerprint.  A
call-free report says "closed leaf CFG", as a call-free stack-index retry does.  Walks that admit
without a plain refusal at hand (`data_buffer_profile.prove`, which issuance and the data-buffer
replay run, and the stack-buffer replay) carry a `Watch` and re-derive the record with `rederive`:
the default plain walk is re-run as match.py runs it and the same trigger and checks apply.
"""
import json

NAME = "default-r12-exit-join-retry-v1"
TRIGGER = "inconsistent stack aliases at control-flow join"
RETURN_TRIGGER = ("local stack pointer escapes through a return register: r12 at a return of a walk without "
                  "a stack-argument proof")
FIELD = "* buffer r12 exit join"
# The attribute verify_leaf_instructions sets on its join refusal: (join successor, previous aliases,
# incoming aliases), each alias map a sorted tuple of (capstone register, entry-SP offset).
JOIN = "stack_alias_join"
SUMMARY = ("a call-free body whose plain walk refused only because r12 (ip) holds an own-frame address on "
           "the paths through the joins below and not on the others; r12 is dead from each join to the "
           "returns below (no read, no call), the plain walk admits with only r12 allowed to die at those returns, "
           "and the stack-argument walk carries it there as a tracked alias")


class RetryPolicy:
    """The one policy object of this rule: ``enabled = False`` restores the plain refusal."""

    def __init__(self, enabled):
        self.enabled = enabled


POLICY = RetryPolicy(True)


class Watch:
    """The CFG joins of the root's own stack-argument walk where exactly one incoming side holds R12:
    (successor, R12's offset, the other registers whose aliases differ there).

    `observe` sees every state the walk hands to a successor; a successor counts as a join once states
    from two different instructions have reached it, so the walk's re-propagation along a straight line
    after a join is not one."""

    def __init__(self, address):
        self.address = address
        self.joins = set()
        self.predecessors = {}

    def observe(self, address, current, successor, previous, incoming):
        from capstone.arm_const import ARM_REG_R12
        if address != self.address:
            return
        predecessors = self.predecessors.setdefault(successor, set())
        predecessors.add(current)
        if previous is None or len(predecessors) < 2:
            return
        before, after = dict(previous[2]), dict(incoming[2])
        if (ARM_REG_R12 in before) != (ARM_REG_R12 in after):
            others = frozenset(register for register in before.keys() | after.keys()
                               if register != ARM_REG_R12 and before.get(register) != after.get(register))
            self.joins.add((successor, before[ARM_REG_R12] if ARM_REG_R12 in before else after[ARM_REG_R12],
                            others))


def _alone(data, address, joins, decoder):
    """Whether R12 is the only register at each join that the plain walk could not discharge (every other
    differing register is overwritten before any use, `match.stack_alias_overwritten_before_use`)."""
    import match
    return all(match.stack_alias_overwritten_before_use(data, address, successor, register, decoder)
               for successor, _, others in joins for register in others)


def watched(proof, address):
    """``proof`` with a fresh watch of ``address``'s own joins; returns ``proof``."""
    proof.r12_join_watch = Watch(address)
    return proof


class Modulo:
    """The plain walk's relaxation for one record (condition 6), set on the plain proof `plain_refusal`
    walks and read by `match.verify_leaf_instructions`, for R12 only and only in ``address``'s own walk.

    `exit_sites` gives the record's returns as R12's exits where the plain walk merges states whose R12
    differs and every side holds the record's offset or nothing (no exits otherwise, as the plain walk
    has); `states` lifts the #588 return check at a record return where R12 holds the record's offset."""

    def __init__(self, address, found):
        from capstone.arm_const import ARM_REG_R12
        self.register = ARM_REG_R12
        self.address = address
        self.returns = frozenset(found["returns"])
        self.offset = found["offset"]

    def _holds(self, value):
        return type(value) is int and value == self.offset

    def exit_sites(self, address, successor, register, sides):
        """The exits the plain join discharge may count for ``register`` at ``successor``, where ``sides``
        are the alias maps meeting there."""
        if address != self.address or register != self.register or \
                not all(self.register not in side or self._holds(side[self.register]) for side in sides):
            return frozenset()
        return self.returns

    def states(self, address, site, aliases):
        """Whether R12 in ``aliases`` at the return ``site`` is the record's, so the #588 premise the retried
        walk states there covers it and the plain walk's R12 return check does not apply."""
        return address == self.address and site in self.returns and self._holds(aliases.get(self.register))


class Unrelated(Exception):
    """The retried walk saw no join where R12 is held on one side only: not this rule's shape.

    Deliberately not a ValueError, so it is never reported as a refusal."""


def join_refusal(successor, previous, incoming):
    """The plain walk's join refusal, carrying the join for this rule; text and type are unchanged."""
    error = ValueError(TRIGGER)
    setattr(error, JOIN, (successor, tuple(sorted(previous.items())), tuple(sorted(incoming.items()))))
    return error


def _decoder():
    from capstone import Cs, CS_ARCH_ARM, CS_MODE_THUMB
    decoder = Cs(CS_ARCH_ARM, CS_MODE_THUMB)
    decoder.detail = True
    return decoder


def _exits(data, address, decoder):
    """Every `bx Rm` and `pop {..., pc}` that decodes at a halfword of the body."""
    from capstone.arm_const import ARM_OP_REG, ARM_REG_PC
    found = set()
    for offset in range(0, len(data) - 1, 2):
        instruction = next(decoder.disasm(data[offset:offset + 4], address + offset, count=1), None)
        if instruction is None:
            continue
        registers = [operand.reg for operand in instruction.operands if operand.type == ARM_OP_REG]
        if instruction.mnemonic == "bx" or instruction.mnemonic == "pop" and ARM_REG_PC in registers:
            found.add(address + offset)
    return frozenset(found)


def _dead(data, address, successor, exits, decoder):
    import match
    return match.stack_alias_overwritten_before_use(data, address, successor, match.ARM_REG_R12, decoder,
                                                    exit_sites=frozenset(exits))


def triggered(error, data, address, calls):
    """"join" or "return" when the plain refusal ``error`` is this rule's trigger, else None."""
    from capstone.arm_const import ARM_REG_R12
    if not POLICY.enabled or calls or type(error) is not ValueError:
        return None
    if str(error) == RETURN_TRIGGER:
        return "return"
    if str(error) != TRIGGER:
        return None
    join = getattr(error, JOIN, None)
    if join is None:
        return None
    successor, previous, incoming = join[0], dict(join[1]), dict(join[2])
    differing = {register for register in previous.keys() | incoming.keys()
                 if previous.get(register) != incoming.get(register)}
    held = [side[ARM_REG_R12] for side in (previous, incoming) if ARM_REG_R12 in side]
    if len(held) != 1 or type(held[0]) is not int or held[0] >= 0:
        return None
    decoder = _decoder()
    if not _alone(data, address, [(successor, held[0], differing - {ARM_REG_R12})], decoder) or \
            not _dead(data, address, successor, _exits(data, address, decoder), decoder):
        return None
    return "join"


def record(proof, data, address, trigger, rom, root):
    """Check the admitted retried walk (conditions 3-6; the plain walk of condition 6 under the decomp
    ``root``'s premises, as `plain_refusal` runs it) and return the rule's record; raises Unrelated when
    the walk saw no join where R12 is held on one side only."""
    import r12_exit_scratch_profile as r12_exit
    watch = proof.r12_join_watch
    if watch is None or watch.address != address:
        raise ValueError("the retried walk carries no watch of its own joins")
    joins = list(watch.joins)
    if not joins:
        raise Unrelated()
    if proof.buffer_evidence():
        raise ValueError("the retried walk has other buffer evidence")
    sites = r12_exit.sites(proof)
    if not sites:
        raise ValueError("the retried walk leaves no own-frame address in r12 at a return")
    offsets = {offset for _, offset, _ in joins} | {offset for _, offset in sites}
    if len(offsets) != 1:
        raise ValueError("r12 holds more than one frame address at the joins and returns")
    (offset,) = offsets
    if type(offset) is not int or offset >= 0:
        raise ValueError("r12 holds no own-frame address below the entry SP")
    returns = frozenset(site for site, _ in sites)
    decoder = _decoder()
    if not _alone(data, address, joins, decoder):
        raise ValueError("another register's alias differs at a join and is used")
    if not all(_dead(data, address, successor, returns, decoder) for successor, _, _ in joins):
        raise ValueError("r12 is not dead from a join to the returns that state it")
    if any(all(_dead(data, address, successor, returns - {site}, decoder) for successor, _, _ in joins)
           for site in returns):
        raise ValueError("a return that states r12 is not reached from a join")
    found = {"policy": NAME, "address": address, "trigger": trigger,
             "joins": sorted({successor for successor, _, _ in joins}), "offset": offset, "returns": sorted(returns)}
    refusal = plain_refusal(data, address, rom, root, Modulo(address, found))
    if refusal is not None:
        raise ValueError(f"the plain walk modulo r12 refuses: {refusal}")
    return found


def _shaped(proof, data, address):
    """Whether the refused body is this rule's shape, so its refusal names the retry: its walk saw a join where
    R12 is held on one side only, R12 is all the plain walk could not discharge there, and it is dead from
    the join to every exit."""
    joins = proof.r12_join_watch.joins
    decoder = _decoder()
    exits = _exits(data, address, decoder)
    return bool(joins) and _alone(data, address, joins, decoder) and \
        all(_dead(data, address, successor, exits, decoder) for successor, _, _ in joins)


def retry(error, walk, make_proof, data, address, calls, rom, root):
    """Run ``walk(make_proof())`` once after the plain refusal ``error`` when it is this rule's trigger
    (``rom`` and the decomp ``root`` are the plain walk's, for condition 6).

    Anything else, and a return-triggered body that is not this rule's shape, raises the plain refusal
    unchanged.  Returns (instructions, proof); a refused retry raises the plain refusal with its reason."""
    if triggered(error, data, address, calls) is None:
        raise error
    proof = make_proof()
    if proof.r12_join_retry is not None or proof.r12_join_watch is not None or not proof.stack_arguments:
        raise ValueError("the r12 exit join retry requires a fresh stack-argument buffer proof")
    watched(proof, address)
    try:
        instructions = walk(proof)
        found = record(proof, data, address, str(error), rom, root)
    except Unrelated:
        raise error
    except ValueError as reason:
        if not _shaped(proof, data, address):
            raise error
        raise ValueError(f"{error}; default r12 exit join retry: {reason}") from reason
    proof.r12_join_retry = found
    return instructions, proof


def called(instructions):
    """{site: target} of the `bl` instructions of a verified walk (a replay's `calls`)."""
    return {item.address: item.operands[0].imm for item in instructions if item.mnemonic == "bl"}


def plain_refusal(data, address, rom, root, modulo=None):
    """The refusal of the default path's plain root walk of a call-free body, run as match.py runs it
    (version-1 proof without a function map, incoming narrow reads, DMA fills under the reviewed premises
    of the decomp ``root``, none without one, an R2/R3 return-scratch ledger), or None when it admits.
    With ``modulo`` (a `Modulo`) on its proof it is condition 6's walk, the plain walk modulo R12."""
    import match
    import dma_fill_premise
    import dma_fill_profile as dma_fill
    import return_scratch_profile
    proof = match.BufferCallProof(rom, None, loop_replay=True, bios_wrappers=True)
    if modulo is not None:
        proof.r12_modulo = modulo
    try:
        match.verify_leaf_instructions(data, address, True, {}, buffer_proof=proof, incoming_narrow_reads=True,
                                       dma_fills=dma_fill.Fills(rom, dma_fill_premise.snapshot(root)
                                                                   if root is not None else None),
                                       return_scratch=return_scratch_profile.ReturnScratch())
    except ValueError as error:
        return error
    return None


def rederive(proof, data, address, rom, calls, root):
    """For a watched walk that admitted with no buffer evidence: when the default plain walk's refusal is
    this rule's trigger (which needs a call-free body, ``calls`` empty, and the policy on), check the walk
    and set its record.  Returns whether it did; a trigger whose checks fail refuses.  Only a stack-argument
    walk fills a watch, so any other proof's record is never set."""
    if getattr(proof, "r12_join_watch", None) is None or proof.buffer_evidence():
        return False
    error = plain_refusal(data, address, rom, root)
    if triggered(error, data, address, calls) is None:
        return False
    try:
        proof.r12_join_retry = record(proof, data, address, str(error), rom, root)
    except Unrelated:
        return False
    return True


def lines(found):
    """The report line of an admitted retry (a buffer proof line)."""
    return [f"{FIELD}: `{found['policy']}` after `{found['trigger']}`: {SUMMARY}; joins " +
            ", ".join(f"0x{site:08X}" for site in found["joins"]) +
            f"; r12 entry_SP{found['offset']:+d}; returns " + ", ".join(f"0x{site:08X}" for site in found["returns"])]


def payload(found):
    """The fingerprint bytes of an admitted retry."""
    return json.dumps(found, sort_keys=True, separators=(",", ":")).encode()
