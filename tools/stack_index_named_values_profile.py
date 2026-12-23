"""Values a stack-index premise row names by the instruction that reads them, after the analysis refuses.

A variable load from a private stack array that value ranges do not bound needs a premise row, and the
row states the index as an expression over *defined sources*: R0-R3 at entry, call results, loads through
an address with a derivation, and constants.  A value that reached the index another way has no
derivation, and the access refuses ("index has no defined source") although the bound can be reviewed:

* a byte a callee wrote into this function's frame (0x080EC7DC reads one that 0x0801E620 stored);
* a load through a pointer a loop moves, or one reloaded from a spill (0x080DB00C walks a list whose
  address it keeps in a local word);
* a loop's counter added to a derived index (0x080D9528 reads table[first + i + 1]).

This module lets the row name such a value by the one instruction that reads it.

**Names.**  Three, and no others:

1. ``R6@0x080DB2D2`` is the value R6 holds when the instruction at 0x080DB2D2 executes, here the address
   operand of a load: ``u8[(R6@0x080DB2D2 + 3)]@0x080DB2D2`` is the byte that load reads.
2. ``u8[entry_SP-0x2c]@0x080EC9AE`` is the byte the load at 0x080EC9AE reads at that fixed offset of the
   function's own allocated locals (bytes and halfwords; a whole word may be a spilled address).
3. ``R4@0x080D95DC``, an operand of the addition at 0x080D95DC, when value ranges prove it is at most
   0xFFFF and the other operand has a derivation that reads something.  The report states the range.

**Why it is sound.**  A row says "whenever this site executes, the expression is below K", and the access
is proved in bounds from that and nothing else.  So a name only has to denote one value whenever the
site executes: the one its instruction read last.  An expression in the state at a point holds on every
path to it, and joins keep an expression only when both sides have the same one.  When instruction X runs
again, the state there joins the path that reaches X first, which holds no name of X, so none is left:
the argument that already covers ``ret(X)`` and ``u8[...]@X``.  It needs the single state per instruction,
so this attempt never partitions loop passes.

A name says nothing about where the value came from, so every row that holds one is marked "may be
owner-written", and the reviewer has to find its writers: for a frame byte also that there is one, because
the analysis does not check that the byte was written.  The entry must list the ROM ranges the review relies
on (``rests_on``, tools/reviewed_rows.py), and their bytes are checked.  The report lists the names and the
ranges.

**What it does not do.**  A *store* whose index holds a name refuses as before, on every route.  A scalar
index that is only a name is not stated (rule 3 needs a derived operand).  An index register that holds a
frame address gets no name.  The opt-in selectors never run this attempt.  Beside a division the proof
summarised, every row that holds a name refuses (``refuse_beside_division``).

**Where it runs.**  Only for ``default_stack_index_profile.IndexPolicy`` (the default owner retry, and the
callee retry through it), and only after today's analysis, its pass-partition retry included, raised a
``Refusal``.  An attempt that refuses again raises that first refusal unchanged, and so does one whose
evidence a later check refuses; only a request to review rows replaces it.  What today's analysis admits
never reaches this module.  ``POLICY.enabled = False`` takes the rule off.
"""
import json

import stack_index_precondition_profile as sip

NAME = "default-stack-index-named-values-v1"
MAX_RUNS = 8                # runs of the attempt; one more after the last new name
MAX_ADDEND = 0xFFFF         # the largest proved value of a named addend


class Policy:
    """The one policy object of this rule: ``enabled = False`` restores the plain refusals."""

    def __init__(self, enabled):
        self.enabled = enabled


POLICY = Policy(True)


class Retry:
    """What ``IndexPolicy`` attaches (``named_values``): today's analysis, and after a ``Refusal`` this one."""

    def __init__(self):
        self.plain = None       # the refusal an admitted attempt replaced

    def run(self, derived, named):
        """``derived()``, and after its ``Refusal`` ``named(names)`` until a run adds no name to ``names``."""
        self.plain = None
        try:
            return derived()
        except sip.Refusal as refusal:
            if not POLICY.enabled:
                raise
            plain = refusal
        history = plain.__context__
        names, evidence = set(), None
        for _ in range(MAX_RUNS):
            before = len(names)
            try:
                evidence = named(names)
            except sip.Refusal:
                evidence = None
            if len(names) == before:
                break
        else:
            evidence = None
        if evidence is None:
            try:
                raise plain
            finally:
                plain.__context__ = history     # why the attempts before this one refused, for a traceback
        self.plain = plain
        evidence["named_values"] = {"policy": NAME, "after": str(plain), **evidence["named_values"]}
        return evidence


def adds(raw):
    """Whether ``raw`` is one of the two additions that name an operand (``sip.Analysis.derive``): ADDS Rd,Rn,Rm
    or the high ADD Rd,Rm.  Every other instruction that names one is a load."""
    return raw & 0xFE00 == 0x1800 or raw & 0xFF00 == 0x4400


def evidence(names, states, halfword):
    """The named values of the premise rows (``sip.named_parts``): load address operands, addends with the
    range the analysis proved for them, and frame loads.  ``states`` is the analysis's fixpoint, one state
    per instruction, and ``halfword(site)`` the instruction."""
    found = {"addresses": [], "addends": [], "frame_loads": []}
    for name in names:
        if name[0] == "ld":
            _, width, signed, (_, offset), site = name
            found["frame_loads"].append([site, offset, width, signed])
            continue
        _, register, site = name
        if not adds(halfword(site)):
            found["addresses"].append([site, register])
            continue
        low, high = states[site].regs[register][1:3]
        if high > MAX_ADDEND:
            sip.refuse("index has no defined source (no premise can be stated)")
        found["addends"].append([site, register, low, high])
    return {kind: sorted(rows) for kind, rows in found.items()}


def lines(found):
    """The report line of an admitted attempt, or none."""
    record = found.get("named_values")
    if record is None:
        return []
    named = [sip.render(("read", register, site)) for site, register in record["addresses"]]
    named += [f"{sip.render(('read', register, site))} (proved {low}..{high})"
              for site, register, low, high in record["addends"]]
    named += [sip.render(("ld", width, signed, ("frame", offset), site))
              for site, offset, width, signed in record["frame_loads"]]
    unwritten = "; whether anything wrote a named local before its load is not checked" if record["frame_loads"] else ""
    return [f"* buffer stack index named values: `{record['policy']}`: {', '.join(named)}; each is the value the "
            f"instruction at that address read the last time it ran before the access, and where it comes from is "
            f"not derived{unwritten}; after the analysis without named values refused ({record['after']})"]


def beside_division(proof):
    """The functions whose premise rows name a value beside a division the proof summarised.

    The division's result is known only by its range, and a name hides whether a value came from it: a remainder
    spilled and reloaded loses its ``ret(site)``."""
    summary = proof.runtime_summaries
    if summary is None or not summary.sites:
        return []
    records = [proof.stack_index_retry] if proof.stack_index_retry is not None else []
    records += [json.loads(key) for key in proof.callee_index_retries]
    return sorted(record["address"] for record in records if "named_values" in record["evidence"])


def refuse_beside_division(proof):
    found = beside_division(proof)
    if found:
        raise ValueError("a reviewed stack-index row names a value the analysis does not derive, beside a summarised "
                         "division: " + ", ".join(f"0x{address:08X}" for address in found))
