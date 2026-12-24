"""One call loop without an exit, in the owner whose own jump table the default buffer walk authenticates.

A case of the owner may wait forever on purpose.  0x0803197C's case 68 asks for a soft reset and then waits
for the vertical blank until the reset comes:

    func_08031714();  data_03000ED0[0] = 0xA3;  data_03000ED0[1] = 0x5D;
    for (;;) func_08003398();

The kit's walks refuse an owner in which some reached instruction has no path to a return (``STRICT``).  No
proof of the walk needs that path.  The walk's facts go forward from the entry, so the state at every
instruction, the loop's included, holds for every pass; each access, call argument, literal and stack rule is
checked there as anywhere else.  What a return must show (the saved registers, SP and the entry LR) is checked
at every return that is reached.  An instruction that reaches no return has nothing to show there.  The
refusal guards something else: code that merely looks like a loop because the walk took data for code, or a
region nobody meant to be endless.  So one shape is admitted, and the report states it.  Its entry is a word
of the owner's table, which the link's relocations give: a label the compiler made, never data.

``record`` requires of the instructions that reach no return, all of them together:

* the owner has one table, and the run starts at one of its cases: the dispatch alone enters the run, and only
  at its first instruction; the run has no gap;
* each falls through to the next, except the last, a narrow unconditional ``b`` to an instruction of the run
  (``head``, which may be the first); so there is one cycle and it has no exit (inert_spin_profile.call_loop,
  unchanged);
* a call is a direct BL to an indexed Thumb function outside the owner, never a call-via thunk or a
  compiler runtime; the cycle holds at least one;
* no instruction of the run writes SP, pushes or pops, and none of the cycle stores;
* the owner has a verified return, since the dispatch itself must reach one.

Anything else keeps ``STRICT``.  Only OwnerSwitch asks (owner_switch_buffer_profile): for its owner graph, then
for the walk's own graph and for the graph of the numeric words, which must give the same record.  A callee, an
owner without a table and every selector keep the refusal.  The record is part of the owner switch record, so of
the buffer fingerprint and its report line; a replay recomputes it.  The rule adds no premise.  It does not claim
that the loop's calls return, or that the owner does.  ``POLICY.enabled = False`` restores the refusal.
"""
NAME = 'guarded-switch-endless-call-loop-v1'
STRICT = 'reachable control-flow region has no path to a verified return'
KEY = 'endless_call_loop'
RULE = ('endless call loop ({name}): the instructions 0x{entry:08X}-0x{last:08X} reach no return; a case of the table '
        'enters them at the first only, they fall through to 0x{last:08X}, which branches back to 0x{head:08X}, with '
        'calls at {calls}; checked like every other instruction; since none of them returns, what a return must show '
        'is not claimed for them')


class Policy:
    """The rule's single switch; False restores ``STRICT``."""
    enabled = True


POLICY = Policy()


def without_return(edges, returns):
    """The instructions of the graph from which no path reaches one of ``returns``."""
    incoming = {}
    for site, successors in edges.items():
        for successor in successors:
            incoming.setdefault(successor, set()).add(site)
    reaching, pending = set(returns), list(returns)
    while pending:
        for site in incoming.get(pending.pop(), ()):
            if site not in reaching:
                reaching.add(site)
                pending.append(site)
    return set(edges) - reaching


def record(instructions, edges, returns, calls, ordinary, dispatches):
    """The record of the one admitted region of this complete graph, or ``STRICT``.

    ``calls`` maps each external BL to its target; ``ordinary(target)`` is true for an indexed Thumb function
    outside the owner that is neither a call-via thunk nor a compiler runtime.  ``dispatches`` are the
    ``mov pc`` of the owner's tables."""
    import inert_spin_profile as inert_spin
    from capstone.arm import ARM_REG_SP
    region = without_return(edges, returns)
    if not POLICY.enabled or not region or len(dispatches) != 1:
        raise ValueError(STRICT)
    entry = min(region)
    entered = {(site, successor) for site, successors in edges.items() if site not in region
               for successor in successors if successor in region}
    inside = {site: target for site, target in calls.items() if site in region}
    try:
        loop = inert_spin.call_loop({site: instructions[site] for site in region}, edges, entry, inside)
    except ValueError:
        raise ValueError(STRICT) from None
    if entered != {(dispatches[0], entry)} or not all(ordinary(target) for target in inside.values()) or any(
            ARM_REG_SP in instructions[site].regs_access()[1] for site in region):
        raise ValueError(STRICT)
    return dict(policy=NAME, entry=entry, head=entry + loop['head'], branch=entry + loop['branch'],
                calls=sorted(inside))


def detail(found):
    """The owner switch line's statement of the region."""
    return RULE.format(name=found['policy'], entry=found['entry'], last=found['branch'], head=found['head'],
                       calls=', '.join(f'0x{site:08X}' for site in found['calls']))
