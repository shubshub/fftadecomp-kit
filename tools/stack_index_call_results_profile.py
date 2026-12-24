"""Two call results with a proved range, in the default stack-index analysis.

    pick = found[random() % count];

The analysis takes a call's result as unknown, so nothing bounds such an index: it refuses, or it asks for a premise row
on ``ret(site)``.  When the attempts before this one (``default_stack_index_profile``: the analysis, then its pass
partition) have refused, or a row they ask for names a call listed here, they run once more, and R0 has a range after
two kinds of call:

* **A leaf callee.**  Its mapped ROM bytes are a closed body of at most ``MAX_LEAF_BYTES`` bytes without a call or a
  software interrupt, without any use of SP or LR except its return, and it returns by ``bx lr`` alone.  R0's range is
  the join of what this same analysis finds in R0 at each return, with every register unknown at the entry.  The game's
  random function 0x08002804 (shift left 1, shift right 17) returns 0..0x7FFF.
* **A remainder.**  A call of the pinned ``__umodsi3`` (0x08142B28) or ``__modsi3`` (0x08142950), only where the proof
  summarises that runtime (``signed_remainder_leaf_profile``, which authenticates its bytes).  The result is
  0..min(dividend, divisor - 1) when the analysis itself proves, in every state that reaches the call,

  - a divisor of at least 1, and for ``__modsi3`` a dividend and a divisor below 0x80000000;
  - a divisor of at least 4 or a dividend below 0x28000000.

  The second condition is about the ROM's routines, not about C.  Both are wrong for divisors 1 to 3 and some multiples
  of 0x08000000 from 0x28000000 up (``__umodsi3(0xC0000000, 1)`` is 0x40000000).  A zero divisor gives 0, but no range
  is stated for one.

The summary of the runtimes still states no range.  This analysis records each call it gave one, with the operand bounds
it proved, and the report prints them.  Everything else (transfer, checks, premise rows, budgets) is the analysis's own.
An attempt that refuses leaves the first refusal as it was, and one that needs as many rows as before leaves the first
evidence.  ``POLICY.enabled = False`` takes the rule off.
"""
import re

import signed_remainder_leaf_profile as remainder_leaf
import stack_index_precondition_profile as sip

NAME = "default-stack-index-call-results-v1"
UMODSI3, MODSI3 = remainder_leaf.ENTRIES["__umodsi3"], remainder_leaf.ENTRIES["__modsi3"]
FIRST_WRONG_DIVIDEND = 0x28000000   # the least dividend either routine gets wrong,
FIRST_SAFE_DIVISOR = 4              # with a divisor below this one
MAX_LEAF_BYTES = 64
BX_LR = 0x4770


class Policy:
    """This rule's switch: ``enabled = False`` restores the refusals before it."""

    def __init__(self, enabled):
        self.enabled = enabled


POLICY = Policy(True)


def leaf_result(data, address):
    """R0's value at the returns of the leaf body ``data``, or None when it is not such a body or R0 is unknown."""
    if len(data) > MAX_LEAF_BYTES:
        return None
    analysis = sip.Analysis(bytes(data), address, frozenset(), frozenset(), {}, signed_shift_congruence=True)
    try:
        sites = analysis.syntactic_sites()
        returns = []
        for site in sorted(sites):
            raw = analysis.halfword(site)
            high = raw & 0xFC00 == 0x4400
            named = ((raw & 7) | ((raw >> 4) & 8), (raw >> 3) & 15) if high and raw & 0x0300 != 0x0300 else ()
            if raw == BX_LR:
                returns.append(site)
            elif (high and raw & 0x0300 == 0x0300 or any(register >= 13 for register in named) or
                    raw & 0xF000 in (0x9000, 0xB000) or raw & 0xF800 in (0xA000, 0xA800) or
                    raw & 0xE000 == 0xE000 and raw & 0xF800 != 0xE000 or raw & 0xFE00 == 0xDE00):
                return None
        states = analysis.run()
    except sip.Refusal:
        return None
    found = [states[site].regs[0] for site in returns if site in states]
    if not found or any(value[0] != "S" for value in found):
        return None
    joined = found[0]
    for value in found[1:]:
        joined = sip.join_values(joined, value)
    return None if joined[1] == 0 and joined[2] == sip.MASK else joined


def remainder(target, dividend, divisor):
    """The value of ``dividend`` % ``divisor`` as the ROM's routine at ``target`` returns it, or None."""
    limit = sip.SIGNED_MAX if target == MODSI3 else sip.MASK
    if dividend[0] != "S" or divisor[0] != "S" or dividend[2] > limit or not 1 <= divisor[1] <= divisor[2] <= limit or \
            divisor[1] < FIRST_SAFE_DIVISOR and dividend[2] >= FIRST_WRONG_DIVIDEND:
        return None
    return sip.norm("S", 0, min(dividend[2], divisor[2] - 1), 0)


class Results:
    """What R0 holds after the calls of one attempt, with a record of each call it gave a range:
    {call site: [kind, target, result low, high, dividend high, divisor low, high]}, the last three for a remainder.

    ``span``: callee address -> mapped bytes.  ``runtimes``: the remainder routines the proof summarises."""

    def __init__(self, span, runtimes=frozenset()):
        self.span, self.runtimes = span, frozenset(runtimes) & {UMODSI3, MODSI3}
        self.leaves = {}
        self.start()

    def start(self):
        """A new analysis: what an earlier one, refused, recorded is not evidence of this one."""
        self.found, self.unbounded = {}, set()

    def leaf(self, target):
        if target not in self.leaves:
            try:
                data = None if self.span is None else self.span(target)
            except ValueError:
                data = None
            self.leaves[target] = None if data is None else leaf_result(data, target)
        return self.leaves[target]

    def possible(self, targets):
        """Whether a call of any of ``targets`` can have a range."""
        return any(target in self.runtimes or self.leaf(target) is not None for target in sorted(set(targets)))

    def __call__(self, state, site, target, check):
        if target in self.runtimes:
            dividend, divisor = state.regs[0], state.regs[1]
            value = remainder(target, dividend, divisor)
            if value is None:
                if check:
                    self.unbounded.add(site)
                return None
            record = ["remainder", target, value[1], value[2], dividend[2], divisor[1], divisor[2]]
        else:
            value = self.leaf(target)
            if value is None:
                return None
            record = ["leaf", target, value[1], value[2]]
        if check:
            previous = self.found.get(site, record)
            # The hull over the states: the least of the lower bounds (result, divisor), the greatest of the others.
            self.found[site] = [*record[:2], *((min if at in (0, 3) else max)(pair)
                                               for at, pair in enumerate(zip(previous[2:], record[2:])))]
        return value

    def evidence(self):
        for site in sorted(self.unbounded & set(self.found)):
            sip.refuse(f"the remainder at 0x{site:08X} has a range on some passes only")
        return [[site, *record] for site, record in sorted(self.found.items())]


def reraise(refusal):
    """Raise ``refusal`` again with its own ``__context__``: why the attempts before it refused, for a traceback."""
    history = refusal.__context__
    try:
        raise refusal
    finally:
        refusal.__context__ = history


def named_calls(rows):
    """The call sites whose results the premise ``rows`` name."""
    return {int(site, 16) for row in rows for site in re.findall(r"\bret\(0x([0-9A-F]{8})\)", row["expression"])}


class Retry:
    """What ``IndexPolicy`` attaches (``call_results``): the attempts before it, and the same ones with ``Results``
    after their ``Refusal`` or a premise row on a call that can have a range."""

    def __init__(self, span=None, runtimes=frozenset(), inner=None):
        self.span, self.runtimes = span, runtimes
        self.inner = inner      # the pass partition's ``Retry``, whose replaced refusal belongs to the evidence taken
        self.plain = None       # the refusal an admitted attempt replaced

    def run(self, derived, calls):
        """``derived(None)``, and where that is not enough ``derived(results)``.  ``calls``: {call site: callee}."""
        self.plain = first = None
        try:
            first = derived(None)
        except sip.Refusal as refusal:
            plain = refusal
        results = Results(self.span, self.runtimes)
        wanted = calls.values() if first is None else \
            [calls[site] for site in named_calls(first["preconditions"]) if site in calls]
        if first is not None:
            replaced = None if self.inner is None else self.inner.plain
            if POLICY.enabled and results.possible(wanted):
                try:
                    evidence = derived(results)
                except sip.Refusal:
                    evidence = first
                if len(evidence["preconditions"]) < len(first["preconditions"]):
                    evidence["call_results"] = {"policy": NAME, "after": "a premise row on a call's result",
                                                **evidence["call_results"]}
                    return evidence
                if self.inner is not None:
                    self.inner.plain = replaced
            return first
        if not POLICY.enabled or not results.possible(wanted):
            reraise(plain)
        history = plain.__context__
        try:
            evidence = derived(results)
        except sip.Refusal:
            plain.__context__ = history
            reraise(plain)
        self.plain = plain
        evidence["call_results"] = {"policy": NAME, "after": str(plain), **evidence["call_results"]}
        return evidence


def lines(evidence):
    """One report line per call that has a range, or none."""
    found = evidence.get("call_results")
    if found is None:
        return []
    out = []
    for site, kind, target, low, high, *operands in found["results"]:
        text = "R0 at every return of its leaf body, from its ROM bytes" if kind == "leaf" else \
            (f"a dividend 0..{operands[0]:#x} and a divisor {operands[1]:#x}..{operands[2]:#x}, both proved here, leave a "
             f"remainder below the divisor; the runtime's own summary states no range")
        out.append(f"* buffer stack index call result: `{found['policy']}` 0x{target:08X} called at 0x{site:08X} returns "
                   f"{low:#x}..{high:#x}: {text}")
    return out
