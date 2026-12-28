"""A walked callee's own variable private-stack-array indices, retried on the default path.

The default stack-index retry (default_stack_index_profile) runs an owner's refused walk once more
with ``stack_index_precondition_profile``'s policy attached, after one of its triggers:

    unsupported stack-alias use or escape
    unsupported stack-address materialization
    stack-alias index is not a known constant

The same refusal can come from a callee the owner's walk inspects: ``BufferCallProof.inspect`` runs
the callee's own core walk, which knows only the callee's own frame, and refuses a variable index
into the callee's own private stack array exactly as an owner's walk does (a ROM table copied to the
stack and read at ``t[(u8)index]``, for example).  This rule retries such an inspection, and only
when the inspection itself refused with one of those three messages (a refusal of a callee nested
further in arrives prefixed with that callee and is its own inspection's business): the callee's
core walk runs once more with the default retry's policy (``default_stack_index_profile.IndexPolicy``)
scoped to the callee's address and bytes, as the owner retry scopes it to the owner's.  Everything
the owner retry states holds for the callee: every access is proved by in-function value ranges or,
for a load only, bounded by a premise row that the callee's reviewed entry in
``config/stack_index_premises.json`` repeats exactly; a missing or differing entry refuses and prints
the rows to review.  The policy is the callee's while its walk runs and the proof's own again after,
so an owner retry's policy is untouched.

**Caller frame addresses.**  The inspection never sees the caller's frame: the caller's frame
addresses the call passes, in R0-R3 or in incoming stack words, are tracked through every
instruction of the callee by the argument walk that follows the inspection
(``BufferCallProof._check_arguments``), which checks every access through them, refuses their
escape and every unsupported use, and is not changed by this rule.  To the analysis R0-R3 are entry
values, so a premise row could state a bound on one: on a register that carries a caller frame
address that would treat an address as a scalar.  A premise row may therefore name such a register
(``entry_Rn``) only as the address of a load, ``[entry_Rn]`` or ``[(entry_Rn + k)]``: a read through
the caller pointer, which the argument walk checks; any other use refuses (``SCALAR``).  An index
derived from such a register and proved in range by value ranges alone (``entry_R3 & 3``) states
nothing about it and needs no row.  Incoming stack words are no defined source for a row at all.

The rule applies only to inspections by the default plain and function-buffer proofs (default
forwarded slots), and not in the closure-slot retry's word walk (``word_provenance``), whose
closure-word captures (``closure_slot_profile.capture_open``) a refused and retried walk would visit
twice.  Every admitted callee retry is recorded in the proof (callee, trigger, copies,
evidence), bound into its fingerprint and stated on the callee's own report lines, the premise rows
verbatim with the callee named; a retry with premise rows makes the inspection premise-bearing for
the dead-register rule.  A proof that retried no callee keeps its fingerprint and lines.
``POLICY.enabled`` takes the rule off.
"""
import json
import re

import stored_address_profile as stored_address

NAME = "default-callee-stack-index-retry-v1"
BUFFER = "* buffer "              # every default_stack_index_profile.lines line starts with it
PREFIX = "* buffer callee "
# The report fields (text before the first colon) of the lines, one per kind of the owner retry's lines.
FIELDS = ("* buffer callee stack index", "* buffer callee stack index access",
          "* buffer callee stack index initialisation", "* buffer callee stack index pass partition",
          "* buffer callee stack index named values", "* buffer callee stack index premise",
          "* buffer callee stack index premise rests on",
          "* buffer callee stack index frame words")
SCALAR = "a callee premise row uses a register that carries a caller frame address as a value"


class Policy:
    """The one policy object of this rule: ``enabled = False`` restores the inspection's refusal."""

    def __init__(self, enabled):
        self.enabled = enabled


POLICY = Policy(True)


def applies(proof):
    """A default proof (default forwarded slots) outside the closure-slot retry: that retry's word walk
    (frame-word provenance, closure_slot_profile) keeps the inspection's refusal."""
    return POLICY.enabled and getattr(proof, "default_forwarding", False) is True and \
        getattr(proof, "word_provenance", False) is not True


def _default_index():
    # Imported on use: default_stack_index_profile imports match, which imports this module.
    import default_stack_index_profile
    return default_stack_index_profile


def triggered(proof, error):
    """Whether an inspection refused by ``error`` is this rule's to retry."""
    return applies(proof) and isinstance(error, ValueError) and \
        str(error) in _default_index().TRIGGERS + stored_address.triggers()


def inspect_context(proof, arguments):
    """The keyword arguments a default proof's inspection takes: the R0-R3 numbers that carry a caller
    frame address at the call (``arguments``: register -> caller offset; other keys are frame words)."""
    if not applies(proof):
        return {}
    import match
    return {"caller_pointers": frozenset(register - match.ARM_REG_R0 for register in arguments
                                         if match.ARM_REG_R0 <= register <= match.ARM_REG_R0 + 3)}


def check_caller_pointers(evidence, caller_pointers):
    """Refuse a premise row that uses a caller-pointer register other than as a load address."""
    for row in evidence["preconditions"]:
        expression = row["expression"]
        for number in caller_pointers:
            name = f"entry_R{number}"
            uses = len(re.findall(rf"{name}(?!\d)", expression))
            loads = len(re.findall(rf"\[(?:{name}|\({name} [+-] (?:0x[0-9A-F]+|\d+)\))\]", expression))
            if uses != loads:
                raise ValueError(SCALAR)


def retry(proof, address, data, walk, error, caller_pointers):
    """``walk()`` (the callee's core walk) once more with the callee-scoped policy, after ``error``;
    (instructions, record).  The caller records ``record`` (``record_key``) once the inspection is admitted."""
    import match
    default_index = _default_index()
    policy = default_index.IndexPolicy(address, data, getattr(proof, "stack_index_premises", None), proof)
    # As the owner retry: the #350 callee walk checks calls made while R4-R11 hold a ranged address,
    # and frame words walk callees with the plain mapped span.
    policy.callee_watch = proof
    policy.callee_span = lambda callee: match.BufferCallProof.span(proof, callee)
    saved = proof.index_policy
    proof.index_policy = policy
    try:
        # The walk ends with the policy's finish (the analysis), whose evidence is set or refused.
        instructions = walk()
        copies = default_index.copies(proof)
    finally:
        proof.index_policy = saved
    with policy.replaced_refusal():
        check_caller_pointers(policy.evidence, caller_pointers)
    record = {"policy": NAME, "address": address, "trigger": str(error),
              "copies": sorted([site, destination, count] for site, (destination, count) in copies.items()),
              "evidence": json.loads(json.dumps(policy.evidence, sort_keys=True))}
    return instructions, record


def record_key(record):
    return json.dumps(record, sort_keys=True, separators=(",", ":"))


def premised(record):
    return bool(record["evidence"]["preconditions"])


def fingerprint_payload(proof):
    """Bound only when a callee was retried: every other fingerprint is unchanged."""
    retries = getattr(proof, "callee_index_retries", None)
    if not retries:
        return None
    return json.dumps([NAME, [json.loads(key) for key in sorted(retries)]], sort_keys=True,
                      separators=(",", ":")).encode()


def lines(proof):
    """The owner retry's lines (default_stack_index_profile.lines) of each retried callee, each field
    named for the callee and the callee first after it: ``* buffer callee stack index...: 0xADDRESS: ...``."""
    out = []
    default_index = _default_index()
    for key in sorted(getattr(proof, "callee_index_retries", None) or ()):
        record = json.loads(key)
        for line in default_index.lines(record):
            field, rest = line[len(BUFFER):].split(": ", 1)
            out.append(f"{PREFIX}{field}: 0x{record['address']:08X}: {rest}")
    return out
