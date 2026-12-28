"""Variable private-stack-array indices on the default Thumb path, retried after the plain walk refuses.

The default buffer walks (`match.BufferCallProof` with stack arguments: the plain path, the plain
and function-literal data-buffer proofs and the function-buffer proof) represent only exact stack
offsets. A frame address plus a runtime index (`adds Rd, Ralias, Ridx`, `add Rd, sp, Rd` with an
unknown Rd, `ldr Rt, [Ralias, Ridx]`) is refused at its first use:

    unsupported stack-alias use or escape
    unsupported stack-address materialization
    stack-alias index is not a known constant

Those are the only triggers. After such a refusal, and only then, the same walk is run once more
with `stack_index_precondition_profile.Policy` attached (`buffer_proof.index_policy`), as the opt-in
`named-data-buffer-stack-index-v2` route attaches it: the core defers each variable derivation and
access, and the analysis re-decodes the verified body, owns every value derived from a frame
address from the deferral on, and proves each deferred access. Nothing is dropped: an access the
analysis cannot prove refuses, and so does any other use of a ranged address (stored, pushed,
compared, used as an index, passed in R0-R3, R12 or a stack-argument word, returned, or used as a
branch target). Every walk that does not refuse at a trigger is the walk it was before, so no
verdict the default path reaches today changes.

The analysis runs with v2 semantics (sign-extended index congruence, no forwarded stack
arguments), with the #350 callee watch (`callee_saved_watch`) on the retried proof, as the opt-in
route has it, and three differences from the opt-in route:

1. **R4-R11 at calls.** Callee-saved obliges a callee to restore those registers, not to leave their
   values unread. A ranged address live in R4-R11 at a call is admitted only through the watch,
   which walks what the call executes; its premise lines print in the report. A policy without the
   watch refuses it at the call (`carry_callee_saved = False`); the opt-in route carries it.
2. **Premise rows bound loads only.** An access the in-function value ranges do not prove in bounds
   is admitted only under a premise row (`index expression < K whenever the site executes`), and
   only when `config/stack_index_premises.json` holds a reviewed entry for the function that repeats
   every row exactly (`stack_index_precondition_profile.accept`); a missing or differing entry
   refuses and prints the rows to review. A **store** that needs a premise is refused: out-of-range
   writes reach saved registers and the saved LR.
3. **Copy-helper initialisation.** A summarised call to the pinned copy helper 0x081443FC
   (`copy_helper_summary_profile`, which proves its write set `[dst, dst+n)` exactly) with a local
   destination and a non-local source marks those bytes initialised at its site for the analysis's
   load check. A local-to-local copy initialises nothing: its source may be stale.

When the analysis refuses, it is run once more with the passes of counted loops kept apart
(`stack_index_pass_partition_profile`): the same transfer and the same checks on finer states. A walk
it does not admit keeps the refusal above. After that, or when a row they ask for names such a call, both run once
more with a proved range for a small leaf callee's result and for a remainder (`stack_index_call_results_profile`).
After that, once more, a load's premise
row may name a value the analysis does not derive by the instruction that reads it
(`stack_index_named_values_profile`).

A walk the retry admits records, in the buffer proof's fingerprint and report lines: the trigger,
the analysis evidence (proved accesses, derivations, premise rows with the accepted reviewed entry,
frame-word records) and the copies used. The premise rows print verbatim, in that report only.
"""
import contextlib
import json
from pathlib import Path

import match
import reviewed_rows
import route_levels
import stack_index_call_results_profile as call_results
import stack_index_named_values_profile as named_values
import stack_index_pass_partition_profile as pass_partition
import stack_index_precondition_profile as stack_index
import stored_address_profile as stored_address

NAME = "default-stack-index-retry-v1"
TRIGGERS = ("unsupported stack-alias use or escape",
            "unsupported stack-address materialization",
            "stack-alias index is not a known constant")
COPY_HELPER = 0x081443FC
SUMMARY = ("variable private-stack-array indices retried after the plain walk refused: every access "
           "proved by in-function value ranges to touch only allocated local words, initialised ones for "
           "a load, or, for a load only, bounded by a reviewed premise row that the proof does not check; "
           "no ranged address stored, pushed, compared, passed or returned, and one held in R4-R11 at "
           "a call only where the callee-saved watch admits that call")


class RetryPolicy:
    """The one policy object of this rule: ``enabled = False`` restores the plain refusals."""

    def __init__(self, enabled):
        self.enabled = enabled

    def triggered(self, error):
        return self.enabled and isinstance(error, ValueError) and str(error) in TRIGGERS + stored_address.triggers()


POLICY = RetryPolicy(True)
READ_ONLY = route_levels.READ_ONLY_INDEX.number     # the route level of a variable index that only loads beside a held stack address


class IndexPolicy(stack_index.Policy):
    """The opt-in route's policy, with the default path's three differences (module docstring)."""

    carry_callee_saved = False

    def __init__(self, owner, data, premises, proof=None):
        super().__init__(owner, len(data), stack_index.SELECTOR_V2)
        self.data = bytes(data)
        self.premises = premises
        # What a reviewed entry's ``rests_on`` items are checked against: the walk's own ROM and index.
        self.rom, self.functions = (None, None) if proof is None else \
            (proof.rom, reviewed_rows.index_functions(proof.entries))
        self.pass_partition = pass_partition.Retry()
        leaf = match.remainder_leaf
        self.call_results = call_results.Retry(
            lambda callee: None if self.callee_span is None else self.callee_span(callee),
            leaf.entries() if leaf.is_summaries(getattr(proof, "runtime_summaries", None)) else (), self.pass_partition)
        self.named_values = named_values.Retry()
        self.read_only = False      # set by retry below: the owner only, never a walked callee
        self.held = set()           # entry-SP offsets of the local words that ever held a stack address

    def applies(self, address, data):
        return address == self.owner and bytes(data) == self.data

    def hold(self, slots):
        """At the read-only level the core keeps its pointer slots; every word that ever is one counts (R2)."""
        if self.read_only:
            self.held.update(slots)
        return self.read_only

    def defer_spill(self, instruction):
        return not self.read_only and super().defer_spill(instruction)

    def clear_of_held(self, evidence):
        """The read-only level's condition, on the final accesses: only loads, none over a word that ever held a
        stack address, and no help from the frame-words analysis or from named values."""
        if not self.held:
            stack_index.refuse("read-only index: no local word holds a stack address")
        if "frame_words" in evidence:
            stack_index.refuse("read-only index: the frame-words analysis takes part, which this level excludes")
        if "named_values" in evidence:
            # The analysis takes an address reloaded from a held word for a number, so a name could stand for one.
            stack_index.refuse("read-only index: a premise row names a value, which this level excludes")
        reads = [(self.owner + site, kind, low, high + width)
                 for site, kind, width, low, high, _ in evidence["accesses"]]
        reads += [(row["site"], row["kind"], *row["array_entry_sp"]) for row in evidence["preconditions"]]
        for site, kind, low, high in reads:
            if kind != "load":
                stack_index.refuse(f"read-only index: the variable {kind} at 0x{site:08X} is not a load")
            for word in sorted(self.held):
                if low < word + 4 and word < high:
                    stack_index.refuse(f"read-only index: the load at 0x{site:08X} may read the local word at "
                                       f"entry-SP{word:+d}, which held a stack address")

    def finish(self, data, address, instructions, copies):
        evidence = super().finish(data, address, instructions, copies)
        with self.replaced_refusal():
            if self.read_only:
                self.clear_of_held(evidence)
            if stored_address.active() and "named_values" in evidence:
                # Nothing needs both.  That attempt keeps one state for all passes, so a loop's reload is no single
                # word there, and it was not shown that a name never stands for an address read back from a word.
                stack_index.refuse("stored local addresses: a premise row names a value, which this level excludes")
            self.admit_loads_only(evidence)
        premises = stack_index.parse_premises(self.premises)    # a malformed file is an error of its own
        with self.replaced_refusal():
            self.evidence = stack_index.accept(evidence, address, premises, self.rom, self.functions)
        return self.evidence

    @contextlib.contextmanager
    def replaced_refusal(self):
        """Evidence that only a later attempt admitted (pass partition, call results, named values): when a check
        here refuses it, the refusal the attempt replaced is raised.  A request to review premise rows stays."""
        try:
            yield
        except stack_index.PremiseRefusal:
            raise
        except ValueError:
            for attempt in (self.named_values, self.call_results, self.pass_partition):     # the outermost first
                if attempt.plain is not None:
                    raise attempt.plain
            raise

    @staticmethod
    def admit_loads_only(evidence):
        for row in evidence["preconditions"]:
            if row["kind"] != "load":
                stack_index.refuse(f"the {row['kind']} at 0x{row['site']:08X} needs a runtime premise "
                                   f"({row['expression']} < {row['bound']}); on the default path premise rows "
                                   f"admit loads only")


def snapshot(root):
    """The decomp's reviewed premise file, or None."""
    try:
        return (Path(root) / stack_index.PREMISES_PATH).read_bytes()
    except FileNotFoundError:
        return None


def copies(proof):
    """Initialisation for the analysis: {call site: (entry-SP destination, count)} from the summarised
    copy-helper calls of the owner walk whose destination is local and whose source is not."""
    policy = proof.index_policy
    if type(policy) is not IndexPolicy:
        raise ValueError("stack-index copies require the default stack-index retry policy")
    found = {}
    summaries = proof.copy_summaries
    for record in (summaries.observations.values() if summaries is not None else ()):
        site = record["site"]
        if not policy.owner <= site < policy.owner + policy.size or record["destination"] is None or \
                record["source"] is not None:
            continue
        copy = (record["destination"], record["count"])
        if found.setdefault(site, copy) != copy:
            raise ValueError("a copy-helper site copies to more than one local destination")
    return found


def retry(error, walk, make_proof, data, address, premises):
    """Run ``walk(proof)`` once more on a fresh ``make_proof()`` with the policy attached.

    ``error`` is the refusal of the plain walk; anything but a trigger is raised unchanged.
    Returns (instructions, proof); a refused retry raises the plain refusal with its reason."""
    if not POLICY.triggered(error):
        raise error
    proof = make_proof()
    if proof.index_policy is not None or proof.stack_index_retry is not None or not proof.stack_arguments:
        raise ValueError("default stack-index retry requires a fresh stack-argument buffer proof")
    proof.index_policy = IndexPolicy(address, data, premises, proof)
    proof.index_policy.read_only = route_levels.active() == READ_ONLY
    # The #350 callee walk, with this proof's ROM and mapping, checks every call made while R4-R11
    # hold a ranged address; without it IndexPolicy refuses such a call.
    proof.index_policy.callee_watch = proof
    # The plain mapped span, as the opt-in route's proof gives it: frame words walk callees with it.
    proof.index_policy.callee_span = lambda callee: match.BufferCallProof.span(proof, callee)
    try:
        instructions = walk(proof)
        if proof.index_policy.evidence is None:
            raise ValueError("stack index: the retried walk proved no variable stack index")
    except ValueError as reason:
        raise ValueError(f"{error}; default stack-index retry: {reason}") from reason
    proof.stack_index_retry = {
        "policy": NAME, "address": address, "trigger": str(error),
        "copies": sorted([site, destination, count]
                         for site, (destination, count) in copies(proof).items()),
        "evidence": json.loads(json.dumps(proof.index_policy.evidence, sort_keys=True))}
    if proof.index_policy.read_only:
        proof.stack_index_retry["read_only_beside"] = sorted(proof.index_policy.held)
    if route_levels.active():
        refused_without_level(error, walk, make_proof, data, address, premises)
    return instructions, proof


def refused_without_level(error, walk, make_proof, data, address, premises):
    """A report that names a route level says that the route refused without it.  Replay runs at the named level
    only, so the retry itself makes sure: the same retry without the level must refuse."""
    with route_levels.switched(0):
        try:
            retry(error, walk, make_proof, data, address, premises)
        except ValueError:
            return
    raise ValueError(f"{error}; default stack-index retry: admitted without route level {route_levels.active()}")


def lines(record):
    """The report lines of an admitted retry; the replayed report repeats them.

    They are buffer proof lines (`* buffer ` prefix), which the buffer report checks hold to the
    recomputed proof exactly and in order; the opt-in route's premise lines follow verbatim."""
    evidence, address = record["evidence"], record["address"]
    out = [f"* buffer stack index: `{record['policy']}` after `{record['trigger']}`: {SUMMARY}; "
           f"{len(evidence['accesses'])} accesses proved by in-function ranges, "
           f"{len(evidence['preconditions'])} loads under reviewed premise rows, "
           f"{len(evidence['derivations'])} variable derivations"]
    for site, kind, width, low, high, modulus in evidence["accesses"]:
        out.append(f"* buffer stack index access: site 0x{address + site:08X} {kind} width {width} "
                   f"entry_SP{low:+#x}..{high:+#x} step 2^{modulus}, proved")
    for site, destination, count in record["copies"]:
        out.append(f"* buffer stack index initialisation: copy helper 0x{COPY_HELPER:08X} at 0x{site:08X} writes "
                   f"entry_SP{destination:+#x}..{destination + count:+#x} from a non-local source")
    out.extend(pass_partition.lines(evidence, address))
    out.extend(call_results.lines(evidence))
    out.extend(named_values.lines(evidence))
    out.extend("* buffer " + line[2:] for line in stack_index.precondition_lines(evidence))
    if "read_only_beside" in record:
        words = ", ".join(f"entry_SP{word:+#x}" for word in record["read_only_beside"])
        out += [route_levels.line(READ_ONLY), "* buffer stack index held words: local words that hold a stack address at "
                f"some point: {words}; every variable stack access of the function is a load, and none of the ranges "
                "above touches them"]
    return out


def walk(make_proof, run, data, address, premises):
    """``run(make_proof())``, and on a trigger the one retry; returns (instructions, proof)."""
    proof = make_proof()
    try:
        instructions = run(proof)
    except ValueError as error:
        instructions, proof = retry(error, run, make_proof, data, address, premises)
    if stored_address.lines(proof):
        # The proof names its route level.  As in ``refused_without_level``: without the level all of this, the retry
        # included, must refuse.  Today's dead-register rule can admit a call over the refusal of a callee that only
        # the level admits, and the walk then goes on differently.
        with route_levels.switched(0):
            try:
                walk(make_proof, run, data, address, premises)
            except ValueError:
                return instructions, proof
        raise ValueError(f"admitted without route level {route_levels.active()}")
    return instructions, proof
