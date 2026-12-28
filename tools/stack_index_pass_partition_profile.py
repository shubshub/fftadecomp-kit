"""Counted-loop passes kept apart in the default stack-index analysis, after that analysis refuses.

The stack-index analysis (``stack_index_precondition_profile``) keeps one state per instruction and
joins at loop heads.  A counted loop that writes a local array element by element

    for (i = 0; i < 6; i++) table[i] = 0;

has a variable index in that one state, and a store through a variable index initialises nothing, so
every later read of the array refuses ("reads uninitialised local bytes") and an index carried around
the loop has "no defined source".  This module runs the same analysis with one state per loop pass.

**Where it runs.**  Only for ``default_stack_index_profile.IndexPolicy`` (the default owner retry, and
the callee retry through it), which attaches a ``Retry``; the opt-in selectors attach none.
``Retry.run`` makes today's attempt first: the plain analysis, then frame words.  Only when that
raises a ``Refusal`` it makes the attempt once more, partitioned, in the same order.  An attempt that
refuses again raises the first refusal object unchanged.  An attempt that admits is still subject to
the checks after the analysis; when one of them refuses, its caller raises the first refusal too.
Only a ``PremiseRefusal``, which prints rows to review, or a malformed premise file can replace it.

**Loops and keys.**  ``discover`` takes a 16-bit conditional branch at L to H <= L whose previous
instruction compares Rn with an immediate or a register; the region is H and every site that reaches
L without passing H.  Back edges to one head that compare differently leave it unpartitioned.  A state
is keyed by its site and, for each partitioned loop around it, the exact value Rn had when the head
was last entered.  An edge into H whose Rn is not exact, whose limit is not known to be bounded, or
that would start pass ``MAX_PASSES`` + 1, arrives under the key without H: joined and widened as today.

**Why it is sound.**  A key is a function of the path, so the states of all keys of a site together
cover every execution the single state covered.  The transfer, the join and the checks are the
analysis's own, and the check pass steps every keyed state, so each access, escape, call and return is
checked on every pass.  Three things the single state gave for free are restored here:

* **Names.**  A state names values by the instruction that defined them: ``("ld", ..., X)`` and
  ``("ret", X)`` in an index expression, ``("id", X)`` for a frame-words identity.  A name is true only
  of the latest value X defined.  In the single state no name of X is left when X runs again: the head
  join meets a path that has not run X.  Per-pass keys skip that join, so ``retire`` removes every
  name of X before X is stepped.  It walks every slot of the state's type and every component of every
  value, so a slot added later is covered without a list to update.  Without passes it changes nothing.
* **Records.**  What the check pass writes is merged over the keyed states (``Partition``): proved
  accesses and derivations as hulls, call records with the union of their dead registers, a frame-words
  identity load only when every state used the identity, a deferred spill only when every state tracks
  the word.  One site can be indexed on some passes and at a fixed frame address on others.  The single
  state joins the two into one range and checks it; here the fixed access is checked and joins the hull
  as well (``Partition.fixed``), and a site some pass uses with neither refuses.
* **Premises.**  A row is stated only when every keyed state that reaches the site asks for that same
  row; a site some states prove and others do not refuses.  A row on a constant index is never stated.

**Budgets.**  ``MAX_UPDATES`` state updates and ``MAX_HELD`` cells of stored states (``cells``: a count
over every component of every state, the same on every machine) end the attempt in a refusal.  They are
the only verdicts.  A function that runs into one of them can take a minute or two to refuse, longer on a
busy machine.  ``ResourceAbort`` is not a verdict: when the resident set grows by ``RSS_GUARD_KIB`` during
one attempt all the same, the run stops without a verdict (``resource_abort``).

``POLICY.enabled = False`` takes the rule off.
"""
import functools
import os

import stack_index_precondition_profile as sip
import stored_address_profile as stored_address
from resource_abort import ResourceAbort

NAME = "default-stack-index-pass-partition-v1"
MAX_PASSES = 1024           # partitioned values of one loop's counter; later ones share the unpartitioned key
MAX_UPDATES = 8 * sip.MAX_UPDATES
# Cells of stored states in one partitioned attempt (``cells``).  Measured on x86_64 and ppc64le with 8- to 500-byte
# frames: the resident set grows by at most 1.7 bytes per counted cell, about 100 MiB here, a fifth of the guard.
MAX_HELD = 64_000_000
GUARD_EVERY = 1024          # updates between two looks at the resident set
RSS_GUARD_KIB = 512 * 1024  # growth of the resident set in one attempt that stops the run


class Policy:
    """The one policy object of this rule: ``enabled = False`` restores the plain refusals."""

    def __init__(self, enabled):
        self.enabled = enabled


POLICY = Policy(True)


# ---- names -------------------------------------------------------------------------------
ATOMS = frozenset({int, bool, str, type(None)})
CONTAINERS = frozenset({tuple, list, set, frozenset})
EXPRESSIONS = frozenset({"c", "entry", "ret", "ld", "sh", "bin", "iteration", "read", "frame"})      # sip.render


def slots(state):
    """The slots of the state's type, along its bases."""
    return [slot for base in type(state).__mro__ for slot in getattr(base, "__slots__", ())]


def is_name(node, site):
    """Whether ``node`` itself is a name of the value the instruction at ``site`` defined."""
    if type(node) is not tuple or not node:
        return False
    if node[0] == "ld":
        return len(node) == 5 and node[4] == site
    if node[0] == "read":       # no partitioned attempt makes one; the single-state one retires nothing
        return len(node) == 3 and node[2] == site
    return node[0] in ("ret", "id") and len(node) == 2 and node[1] == site


def names(node, site):
    """Whether ``node`` holds a name of ``site`` anywhere inside."""
    kind = type(node)
    if kind in ATOMS:
        return False
    if kind not in CONTAINERS:
        raise TypeError(f"stack-index state component of an unknown type {kind.__name__}")
    if is_name(node, site):
        return True
    kinds = set(map(type, node))
    return not kinds <= ATOMS and any(names(part, site) for part in node)


def scrub(node, site):
    """``node`` without the names of ``site``: an expression or identity that holds one becomes None, a set
    drops the member that holds one, any other container keeps its other components (an owned stack
    address keeps its range and offset and loses its index expression)."""
    if not names(node, site):
        return node
    if type(node) is tuple:
        if node[0] == "id" or type(node[0]) is str and node[0] in EXPRESSIONS:
            return None
        return tuple(scrub(part, site) for part in node)
    if type(node) is list:
        return [scrub(part, site) for part in node]
    return type(node)(part for part in node if not names(part, site))


def state_names(state, site):
    return any(names(getattr(state, slot), site) for slot in slots(state))


def retire(state, site):
    """``state`` without any name of the value the instruction at ``site`` defined before; the same object
    when it holds none."""
    if not state_names(state, site):
        return state
    state = state.copy()
    for slot in slots(state):
        setattr(state, slot, scrub(getattr(state, slot), site))
    state = state.freeze()
    if state_names(state, site):
        raise AssertionError(f"a name of 0x{site:08X} outlived its retirement")
    return state


# ---- memory ------------------------------------------------------------------------------
def cells(node):
    """An upper estimate, in 8-byte cells, of what ``node`` holds when nothing in it is shared.  It counts
    components, never addresses or allocator sizes, so it is the same on every machine."""
    kind = type(node)
    if kind is int:
        return 3 + (abs(node).bit_length() + 59) // 60
    if kind in ATOMS:
        return 0
    if kind is tuple or kind is list:
        return 7 + len(node) + sum(map(cells, node))
    if kind in CONTAINERS:
        return 27 + 8 * len(node) + sum(map(cells, node))
    raise TypeError(f"stack-index state component of an unknown type {kind.__name__}")


def state_cells(state):
    return 16 + sum(cells(getattr(state, slot)) for slot in slots(state))


def resident_kib():
    """The resident set now, or None without /proc.  Not ``ru_maxrss``: that is the peak of the process's
    whole life, so an earlier heavy call would stop every later one."""
    try:
        with open("/proc/self/statm") as handle:
            return int(handle.read().split()[1]) * os.sysconf("SC_PAGE_SIZE") // 1024
    except OSError:
        return None


# ---- loops -------------------------------------------------------------------------------
def compared(raw):
    """(register, limit register or None) of `cmp Rn, #imm`, `cmp Rn, Rm` or its high form, or None."""
    if raw & 0xF800 == 0x2800:
        return (raw >> 8) & 7, None
    if raw & 0xFFC0 == 0x4280:
        return raw & 7, (raw >> 3) & 7
    if raw & 0xFF00 == 0x4500:
        return (raw & 7) | ((raw >> 4) & 8), (raw >> 3) & 15
    return None


def discover(analysis):
    """{head: (region, counter register, limit register or None, last back edge)}."""
    sites = analysis.syntactic_sites()
    predecessors = {}
    for site in sites:
        for successor in analysis.successors(site):
            predecessors.setdefault(successor, set()).add(site)
    found = {}
    for site in sorted(sites):
        raw = analysis.halfword(site)
        if raw & 0xF000 != 0xD000 or (raw >> 8) & 15 >= 14 or site - 2 not in sites:
            continue
        head = analysis.successors(site)[0]
        compare = compared(analysis.halfword(site - 2))
        if head > site or compare is None or compare[0] >= 13 or (compare[1] or 0) >= 13:
            continue
        region, pending = {head}, [site]
        while pending:
            node = pending.pop()
            if node not in region:
                region.add(node)
                pending.extend(predecessors.get(node, ()))
        found.setdefault(head, []).append((region, compare, site))
    return {head: (frozenset().union(*(region for region, _, _ in edges)), *edges[0][1], edges[-1][2])
            for head, edges in found.items() if len({compare for _, compare, _ in edges}) == 1}


class Partition:
    """One partitioned attempt of one analysis: its loops, and the merge of what its states record."""

    def __init__(self, analysis):
        self.loops = discover(analysis)
        if not self.loops:
            sip.refuse("no counted loop to partition")
        self.seen = {}          # head -> the counter values that have a partition
        self.accesses = {}      # access site -> how many states made an access there
        self.outcomes = {}      # access site -> what each indexed one found: a proved record or a premise row
        self.exact = {}         # access site -> (record, problem or None) of each one at a fixed frame address
        self.sums, self.derived, self.fixed_sums = {}, {}, {}       # the same for additions; ranges only
        self.watched = {}       # (call site, target, ranged registers) -> watch_problem's answer
        self.passes = None      # [[head, last back edge (owner offsets), counter, passes]], after the check pass

    def context(self, context, successor, state):
        """The context of ``state`` on an edge into ``successor`` from a state under ``context``."""
        context = tuple(pair for pair in context if pair[0] != successor and successor in self.loops[pair[0]][0])
        if successor not in self.loops:
            return context
        _, counter, limit, _ = self.loops[successor]
        value = state.regs[counter]
        bound = sip.const(0) if limit is None else state.regs[limit]
        if value[0] != "S" or value[1] != value[2] or \
                bound[0] != "S" or bound[1] != bound[2] and bound[2] > MAX_PASSES:
            return context
        values = self.seen.setdefault(successor, set())
        if value[1] not in values and len(values) >= MAX_PASSES:
            return context
        values.add(value[1])
        return tuple(sorted(context + ((successor, value[1]),)))

    # ---- check-pass records over all states -------------------------------------------
    def outcome(self, site, found):
        """A proved access record (a list) or a premise row (a dict) of one state at ``site``."""
        self.outcomes.setdefault(site, []).append(found)

    def fixed(self, analysis, state, site, offset, width, load):
        """An access at a fixed frame address.  The core checks it, and nothing is recorded unless the site is
        indexed on another pass: then it must stand the check an indexed access stands."""
        problem = f"index range is not {width}-byte aligned on every pass" if offset % width else \
            analysis.frame_check(state, offset, offset, width, load=load)
        self.exact.setdefault(site, []).append((["load" if load else "store", width, offset, offset, 32], problem))

    @staticmethod
    def hull(previous, record):
        """The hull of two [..., low, high, modulus] records; what comes before the range must agree."""
        if previous == record:
            return record
        if previous[:-3] != record[:-3]:
            sip.refuse("passes access one site differently")
        low, high = min(previous[-3], record[-3]), max(previous[-2], record[-2])
        modulus = min(previous[-1], record[-1], sip.ctz(abs(previous[-3] - record[-3])))
        return [*record[:-3], low, high, modulus]

    @staticmethod
    def call(site, previous, found):
        """The frame-words record (target, reach, reads, dead) of a call over the states that walked it."""
        if previous is None:
            return found
        if previous[:3] != found[:3]:
            sip.refuse(f"passes disagree on the callee walk at 0x{site:08X}")
        return (*found[:3], sorted(set(previous[3]) | set(found[3])))

    def watch(self, analysis, site, target, ranged):
        """``analysis.watch_problem``, walked once per distinct question: the check takes exactly these
        arguments and none of this analysis's values."""
        key = (site, target, ranged)
        if key not in self.watched:
            self.watched[key] = analysis.watch_problem(site, target, ranged)
        return self.watched[key]

    def finish(self, analysis):
        for site, found in self.derived.items():
            found += self.fixed_sums.get(site, [])
            if len(found) != self.sums[site]:
                sip.refuse(f"the sum at 0x{site:08X} is not a frame address on every pass")
            analysis.derived[site] = functools.reduce(self.hull, found)
        for site, found in self.outcomes.items():
            for record, problem in self.exact.get(site, []):
                if problem is not None:
                    raise sip.AccessRefusal(f"stack index: {problem}")
                found.append(record)
            if len(found) != self.accesses[site]:
                sip.refuse(f"the access at 0x{site:08X} is not to the frame on every pass")
            rows = [item for item in found if type(item) is dict]
            if not rows:
                analysis.records[site] = functools.reduce(self.hull, found)
            elif len(rows) == len(found) and (row := stored_address.merge_rows(rows)) is not None:
                analysis.premises[site] = row
            else:
                sip.refuse(f"passes do not all state one premise row at 0x{site:08X}")
        if not self.seen:
            sip.refuse("no loop pass has an exact counter")
        self.passes = [[head - analysis.address, self.loops[head][3] - analysis.address, self.loops[head][1],
                        len(values)] for head, values in sorted(self.seen.items())]


def fixpoint(analysis, entry):
    """The widened fixpoint of ``analysis`` from ``entry``, then one checked step of every state.

    Without a partition there is one state per site, and {site: state} is returned.  In the retry
    the states are keyed by loop pass as well, and the set of reached sites is returned."""
    partition = analysis.partition
    start = (analysis.address, ())
    states, visits, pending, updates, held = {start: entry}, {}, [start], 0, 0
    resident = resident_kib() if partition is not None else None
    while pending:
        key = pending.pop()
        site, context = key
        for successor, outgoing in analysis.step(retire(states[key], site), site):
            if successor is sip.EXIT or outgoing is None:
                continue
            outgoing.freeze()
            target = (successor, () if partition is None else partition.context(context, successor, outgoing))
            visits[target] = visits.get(target, 0) + 1
            previous = states.get(target)
            merged = analysis.join_states(previous, outgoing, successor, visits[target])
            if merged == previous:
                continue
            updates += 1
            if updates > (sip.MAX_UPDATES if partition is None else MAX_UPDATES):
                sip.refuse("value-range proof budget exhausted")
            if partition is not None:
                # A new key costs its own cells and its entries in ``states`` and ``visits``.
                held += state_cells(merged)
                held += 40 + cells(target) if previous is None else -state_cells(previous)
                if held > MAX_HELD:
                    sip.refuse("partitioned value-range proof memory budget exhausted")
                if resident is not None and updates % GUARD_EVERY == 0 and \
                        resident_kib() - resident > RSS_GUARD_KIB:
                    raise ResourceAbort(f"the partitioned stack-index analysis of 0x{analysis.address:08X} grew the "
                                        f"resident set by more than {RSS_GUARD_KIB // 1024} MiB")
            states[target] = merged
            pending.append(target)
    analysis.check = True
    for site, context in sorted(states):
        analysis.step(retire(states[site, context], site), site)
    if partition is None:
        return {site: state for (site, _), state in states.items()}
    partition.finish(analysis)
    return {site for site, _ in states}


class Retry:
    """What ``IndexPolicy`` attaches (``pass_partition``): the attempt, and after a ``Refusal`` one more."""

    def __init__(self):
        self.plain = None       # the refusal an admitted partitioned attempt replaced

    def run(self, attempt):
        """``attempt(False)``, and after its ``Refusal`` ``attempt(True)`` (``stack_index.prove``)."""
        self.plain = None
        try:
            return attempt(False)
        except sip.Refusal as refusal:
            if not POLICY.enabled:
                raise
            plain = refusal
        try:
            evidence = attempt(True)
        except sip.Refusal:
            raise plain
        self.plain = plain
        evidence["pass_partitions"] = {"policy": NAME, "after": str(plain), "loops": evidence["pass_partitions"]}
        return evidence


def lines(evidence, address):
    """One report line per partitioned loop, or none."""
    found = evidence.get("pass_partitions")
    if found is None:
        return []
    return [f"* buffer stack index pass partition: `{found['policy']}` loop 0x{address + head:08X}.."
            f"0x{address + latch:08X}, counter R{counter}: {passes} passes, each analysed with the counter's exact "
            f"value at the head, after the analysis with one state per instruction refused ({found['after']})"
            for head, latch, counter, passes in found["loops"]]
