"""Local words that hold the addresses of other locals, stored and read back through a local array.

agbcc keeps `u8 *tables[2] = {a, b}` in the frame and reads `tables[i][n]` in a counted loop.  The frame-words
analysis (stack_index_frame_words_profile) already tracks a stack address in a local word, but only one stored by
`str Rd,[sp,#k]` and read at a fixed offset.  While ``active()``, and only then, it also takes:

1. **A store through an exact alias.**  `str Rd,[Ra,#k]` (this encoding only) of an exact stack address through an
   exact one, into a whole allocated local word: the core defers it to the analysis (``defers``).  Every state of
   the analysis that reaches the site must have both exact, or it refuses.
2. **A reload at one address.**  A word load through a ranged address whose range is a single word, where that word
   holds one exact address, reads that address, as `ldr Rd,[sp,#k]` does: the analysis owns it and checks every
   later use.  Two words in range, or a word that may hold something else, refuse as before.  With the pass
   partition (stack_index_pass_partition_profile) each pass of a counted loop reads one word; a site that reloads
   on one pass must do so on every pass.
3. **The copy helper beside such words** (helper_effects_profile).
4. **A callee the analysis' own walk cannot follow, beside such words** (``question``).  The buffer proof is asked about
   the call with every stored address as a word of the caller's frame, and callee_restores must prove that the callee
   hands back every one of R4-R11 as it was.  Both, or the call refuses.
5. **One premise row over several arrays.**  When the passes ask for rows that differ only in the array, they are one
   row that names every array.  Each array has passed every check of a row by itself.  The reviewed entry must list
   exactly these arrays; a row with one array keeps its form in the entry and in the report.

The rule is route level 2 (route_levels): one more run of the whole route after the route has refused, and after level 1
if that one was tried.  A function that any part of today's route admits never sees it.  The report names the level, and
the replay switches it on from that line.
"""
import json

import route_levels

STORED = "stack aliases cannot be stored or spilled"


class Policy:
    """A maintainer's switch: disabled, the level changes nothing."""

    def __init__(self):
        self.enabled = True


POLICY = Policy()
LEVEL = 2


def active():
    """Whether this run of the route is this rule's level (route_levels), the second after today's route refused."""
    return POLICY.enabled and route_levels.active() == LEVEL


def lines(proof):
    """The route level's report line, when the owner's retry or a walked callee's used a step of this rule.

    A match made at this level always used one.  The rule gives the retries one more trigger, ``STORED``, and the retried
    walk meets the same store again: the core defers it, which is a step, or refuses it as before.  If that were wrong,
    route_levels.require_named would stop the report instead of writing one that names no level."""
    records = [record for record in (proof.stack_index_retry,) if record is not None] + \
        [json.loads(key) for key in proof.callee_index_retries]
    used = any(record["evidence"].get("frame_words", {}).get("route_level") == LEVEL for record in records)
    return [route_levels.line(LEVEL)] if used else []


def triggers():
    """The refusals that start the stack-index retries besides their own, while the rule is on."""
    return (STORED,) if active() else ()


def defers(instruction):
    """`str Rd,[Ra,#k]`, a word store with an immediate offset and nothing else."""
    raw = int.from_bytes(bytes(instruction.bytes[:2]), "little")
    return active() and instruction.size == 2 and raw & 0xF800 == 0x6000


def exact(value):
    """An exact stack address of the analysis (stack_index_precondition_profile), not a ranged one."""
    return value[0] == "A" and not value[4]


def pinned(value):
    """A stack address with a single value, ranged or not."""
    return value[0] == "A" and value[1] == value[2]


ARRAY = ("array_sp", "array_entry_sp")


def merge_rows(rows):
    """The premise row the passes state together, or None.  Rows may differ in their array only, while active."""
    def rest(row):
        return {key: value for key, value in row.items() if key not in ARRAY}

    if any(rest(row) != rest(rows[0]) for row in rows):
        return None
    arrays = sorted({tuple(tuple(row[key]) for key in ARRAY) for row in rows})
    if len(arrays) == 1:
        return rows[0]
    if not active():
        return None
    first = {key: list(value) for key, value in zip(ARRAY, arrays[0])}
    return dict(rows[0], **first, arrays=[[list(part) for part in pair] for pair in arrays])


def question(proof, site, target, slots, kinds):
    """The buffer proof's answer to the call at ``site``: ``slots``, (word, address) pairs of entry-SP offsets, are
    the caller's words that hold stack addresses, and ``kinds`` its frame from the entry SP down.  It is the question the
    core asks when it keeps such a word itself: the walked callee, with all it calls, writes the caller's frame only
    through these addresses and clear of the words that hold them.  Raises ValueError where the proof refuses.

    The analysis carries numbers in R4-R11 over a call.  That a callee restores them is a promise of the ABI, which this
    call must not rest on, so callee_restores has to prove it for all eight.  Returns the (call site, routine) pairs of the
    boot IWRAM image which that proof followed; the report must state the image premise for them."""
    import callee_restores      # it imports match, which imports this module
    stack = [(False, kind != "L", kind == "L") for kind in reversed(kinds)]
    if proof.check_call(target, {}, stack, dict(slots), constants={}, site=site):
        raise ValueError("the callee may hand a stack address back")
    kept = callee_restores.survival(proof, target, image=True)
    if kept.changed:
        registers = ", ".join(f"R{register}" for register in sorted(kept.changed))
        raise ValueError(f"{registers} not proved unchanged" + (f": {kept.reason}" if kept.reason else ""))
    return kept.image


def refusal(proof, call):
    """Why ``question`` refuses ``call``, or None.  Nothing of it stays in the proof: the state may still change."""
    saved = proof._snapshot_ledgers()
    try:
        question(proof, *call)
    except ValueError as reason:
        return str(reason)
    finally:
        proof._restore_ledgers(saved)
    return None


def record(proof, calls):
    """Ask again for the calls of the admitted analysis.  Now everything the proof records stays: what a callee may
    write in R4-R11, and each premise the answer rests on, so that the report states it."""
    for call in sorted(calls):
        proof.iwram_image_calls |= question(proof, *call)


def entry_arrays(row):
    """What the reviewed entry lists for a row over several arrays: their entry-SP ranges."""
    return {"arrays": [entry for _, entry in row["arrays"]]} if "arrays" in row else {}


def array_text(row):
    """The report text for the arrays after the first."""
    return "".join(f" and sp{low:+#x}..{high:+#x} (entry_SP{entry_low:+#x}..{entry_high:+#x})"
                   for (low, high), (entry_low, entry_high) in row.get("arrays", ())[1:])
