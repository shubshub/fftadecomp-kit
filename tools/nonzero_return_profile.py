"""A divisor that a called function returned, when that function's own code never returns 0.

`x / f(y)` has no record in the division leaf retry: a call's result is an unknown value.  Some functions end by
turning 0 into 1 (`if (n == 0) n = 1; return n;`), and then the code of the callee alone shows that the division is
defined.

`divisor` answers one question for one division of the matched function: is r1 kept from 0 on every path once the
results of some direct calls count as "not 0"?  It finds the calls that the answer needs, and each of their callees
must be `proved`:

* the BL goes to the first byte of one whole Thumb function of the index;
* that function's graph is closed (owner_admission_profile.refine and owner_graph_profile.graph), without a jump
  table, a far jump or a SWI;
* local_long_branch_profile.prove_frame proves its saved registers, a balanced SP and a return to the entry LR on
  every path, with every call it makes, a division runtime's too, taken by the ordinary ABI;
* at every return `signed_remainder_leaf_profile.divisor_facts` proves "not 0" for r0, on every path, and the return
  itself does not write r0.  Inside the callee a call gives no fact and ends every fact, r4-r11 included, so nothing
  rests on a second function.

"Not 0" is all the call gives.  In the matched function the fact moves and ends like any other: a copy keeps it, any
other write and every later call ends it, and a join needs it on every path.  A signed divisor may still be -1, so the
answer is used only where it leaves no claim open.

The pass runs only for a division without any other record, so no record changes.  The report names each callee
with the SHA-256 of its bytes; a replay proves it again.  No premise is added: that calls return with the ordinary
ABI is what every report assumes.  ``POLICY.enabled = False`` leaves the divisor unproved.
"""
import hashlib
import json

ROM_BASE = 0x08000000
CONTRACT = ("; a divisor may be a called function's result: each such callee is named with its SHA-256, and its own code "
            "never returns 0: one whole function of the index, closed graph, every return to the entry LR with r0 "
            "proved not 0 on every path and not written by the return, no fact from or across any call it makes")


class Policy:
    """A callee's own proof that it never returns 0; ``enabled = False`` leaves every call result unknown."""

    enabled = True


POLICY = Policy()


def proved(rom, mapping, target):
    """The SHA-256 of the function at ``target`` when its own code never returns 0, else None."""
    import match
    import owner_admission_profile as owner
    import owner_graph_profile as graph
    import signed_remainder_leaf_profile as leaf
    from local_long_branch_profile import prove_frame
    rows = [row for row in json.loads(mapping) if int(row["rom"], 16) == target]
    if len(rows) != 1 or rows[0].get("mode") != "thumb":
        return None
    start, end = target - ROM_BASE, int(rows[0]["end"], 16) - ROM_BASE
    if not 0 <= start < end <= len(rom):
        return None
    data = rom[start:end]
    try:
        instructions, edges, branches, calls, words = graph.graph(data, target, owner.refine(data, target, mapping))
        returns = {site for site, successors in edges.items() if not successors}
        if branches or words or not returns or \
                any(match.CS_GRP_INT in instruction.groups for instruction in instructions.values()):
            return None
        # The facts hold before the return executes: `pop {r0, pc}` would load r0 after them.
        if any(match.ARM_REG_R0 in instructions[site].regs_access()[1] for site in returns):
            return None
        prove_frame(instructions, edges, target, {}, calls, stack_aliases=True)
        facts = leaf.divisor_facts(instructions, edges, target, returns, register=match.ARM_REG_R0,
                                   calls_keep=False)
    except ValueError:
        return None
    return hashlib.sha256(data).hexdigest() if all("nz" in facts[site] for site in returns) else None


def divisor(rom, mapping, instructions, edges, address, branches, calls, site):
    """[[callee, SHA-256], ...] whose results keep r1 at ``site`` from 0 on every path, or None."""
    import signed_remainder_leaf_profile as leaf
    # A BL into the matched function is a far jump or a recursive call: neither gives a fact.
    direct = sorted(at for at, target in calls.items() if at in instructions and at not in branches and
                    target not in instructions and leaf.direct_call(rom, at, target))

    def holds(sites):
        return "nz" in leaf.divisor_facts(instructions, edges, address, {site}, loads=True,
                                          nonzero=frozenset(sites))[site]

    def needed(kept, group):
        """The least sites of ``group`` the answer needs beside ``kept``: more facts never take one away."""
        if holds(kept):
            return []
        if len(group) == 1:
            return group
        half = len(group) // 2
        first = needed(kept + group[half:], group[:half])
        return first + needed(kept + first, group[half:])
    if not POLICY.enabled or not direct or not holds(direct):
        return None
    callees = {}
    for at in needed([], direct):
        if calls[at] not in callees:
            callees[calls[at]] = proved(rom, mapping, calls[at])
        if callees[calls[at]] is None:
            return None
    return [[callee, digest] for callee, digest in sorted(callees.items())]


def text(callees=()):
    """What a proved divisor's report line adds: nothing for one that the matched function's own code proves."""
    return "".join(f"; func_{callee:08X} (SHA-256 `{digest}`) never returns 0, by its own code" for callee, digest in callees)
