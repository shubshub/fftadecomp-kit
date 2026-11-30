"""Forwarded buffer pointer slots on the default path.

An inspected callee may store a pointer into the owner's frame in its own frame: as the outgoing
stack argument of its own callee (agbcc's coordinate wrappers pass their output pointers on that
way), or as a spill of an incoming pointer it reloads.  The stack-argument buffer walk already
tracks such a word exactly (``match.BufferCallProof.forwarded_slot_step`` and
``forwarded_frame_change``): a slot is an alias keyed by its negative entry-SP offset, a reload
yields the alias, a partial access refuses, a call with live slots walks the callee with them as
its incoming stack arguments (whose own proof refuses writing them), and releasing the slot's word
with ADD SP turns it into a *released word* that is tracked until it is written: any read of it
refuses.  The opt-in `named-data-buffer-stack-index-v2` proof turned this on; this module turns it
on for the default plain and function-literal stack-argument proofs and carries released words to
the owner:

* a released word that comes back to the owner at a call's return is kept in the owner walk, at
  its owner entry-SP offset (``import_released``);
* a later call the owner walk inspects (it passes stack pointers) inherits every released word, at
  its callee entry-SP offset, so the callee's walk checks it too (``inherited``); a later call it
  does not inspect is trusted under the recorded premise ``PREMISE`` (``trust``);
* a PUSH writes every word it covers, so it ends the released words there (``push``);
* moving SP down over released words without writing them refuses (``sp_down``);
* at the owner's return the released words lie below SP and are dropped (``at_return``).

A callee that also forms its own frame addresses (``mov rX, sp``, ``add rX, sp, #imm``: agbcc's
sub-word access to a frame word, Thumb having no ``ldrh/ldrb [sp,#imm]``, or the address of its own
output local passed on) could reach a forwarded word through one of them, which the alias-path walk
does not see: that walk tracks the owner's pointers, not the callee's own.  Such a callee may still
store a slot, or re-cover a released word with SUB SP, when the word is *reserved*
(``RESERVED_RECHECK``): at the end of its alias-path walk its core walk runs again with the reserved
words (``match.BufferCallProof.check_reserved_words``), in which every access through its own frame
addresses - its own loads, stores, LDM and STM, and those of every callee walked with one of its
addresses - refuses when it touches a reserved word, and every summary that would take one of its
addresses refuses outright (no extent is proved against the words).  Immediate ``[sp,#imm]``
accesses to the word are ``forwarded_slot_step``'s, as before.  The rule only refuses: nothing is
assumed and nothing is dropped, so no report line or premise comes with it.

Every report whose walk released a word, in the owner or inside an inspected callee (even one a later
PUSH there ends), or trusted a call states ``PREMISE``: trusted calls, interrupt handlers and the code
after the owner's return are not inspected, and none of them may read the word before writing it.

No value is taken from a frame word across a call: a live slot survives a call only because the
call is walked with it as an incoming argument whose write that walk refuses, and a released word
is never a source of any value (a read refuses); a callee that overwrites one only makes the
record conservative.
"""
import json

SCHEMA = "default-forwarded-buffer-slots-v1"
PREMISE = ("unproved runtime premise: a trusted call (a callee called without stack pointer arguments while "
           "every released word is below the caller's SP, or a summarised BIOS call; it is not inspected), "
           "including everything it calls, does not read a stack word below the trusted callee's entry SP "
           "before writing it, and neither do interrupt handlers or the code that runs after the owner "
           "returns, so no released forwarded pointer word is read")
SLOTS_FIELD = "* buffer forwarded slots: "
PREMISE_FIELD = "* buffer forwarded slot premise: "
# A callee with non-immediate SP uses may hold a forwarded word when its core walk, re-run with the word
# reserved, never reaches it through its own frame addresses (see the module text).  False restores the
# syntactic refusals ("needs a callee with only immediate SP uses", "re-covered by a callee with
# non-immediate SP uses").
RESERVED_RECHECK = True


def _match():
    import match
    return match


def released(aliases):
    """{owner entry-SP offset: key} of the released words the owner walk holds."""
    return _match().stale_words(aliases)


def inherited(aliases, depth_words):
    """The released words as the next callee's entry-SP-relative stale keys."""
    base = _match().FORWARD_STALE_BASE
    return {base + position + 4 * depth_words: aliases[key] for position, key in released(aliases).items()}


def import_released(proof, aliases, result, depth_words, site, inspected):
    """Move the released words in a call's result into the owner's terms; return the result without them.

    An inspected call hands back every released word it still holds, inherited ones included, so the
    owner's set is replaced by the returned one; a call that was not inspected returns none and the
    owner keeps its words."""
    match = _match()
    stale = match.stale_words(result)
    if inspected:
        for key in list(released(aliases).values()):
            del aliases[key]
    for position, key in stale.items():
        local = match.FORWARD_STALE_BASE + position - 4 * depth_words
        if aliases.setdefault(local, result[key]) != result[key]:
            raise ValueError("inconsistent released forwarded pointer words after a call")
        proof.forward_releases.setdefault(site, set()).add(position - 4 * depth_words)
    if not stale:
        return result
    return match.without_keys(result, stale.values())


def trust(proof, owner, site, target):
    proof.forward_trusted_calls.add((owner, site, target))


def push(aliases, after_words, before_words):
    """A PUSH writes [entry_SP - 4*after_words, entry_SP - 4*before_words): its released words end."""
    for position, key in released(aliases).items():
        if -4 * after_words <= position < -4 * before_words:
            del aliases[key]


def sp_down(aliases):
    if released(aliases):
        raise ValueError("the owner moves SP down after a callee released a forwarded pointer word")


def at_return(aliases):
    """The owner's return: released words lie below SP and are dropped."""
    keys = set(released(aliases).values())
    return {key: value for key, value in aliases.items() if key not in keys} if keys else aliases


def observed(proof):
    """A default proof (forward_slots=True; the opt-in stack-index v2 proof and the scheduler's v2 policy
    bind their own records) that forwarded, released or trusted anything."""
    if not getattr(proof, "default_forwarding", False):
        return False
    return bool(proof.forward_slot_records or proof.forward_releases or proof.forward_trusted_calls or
                proof.forward_callee_releases)


def evidence(proof):
    return dict(schema=SCHEMA,
                slots=sorted(list(record) for record in proof.forward_slot_records),
                released=[[site, sorted(positions)] for site, positions in sorted(proof.forward_releases.items())],
                trusted=sorted([owner, site, target] for owner, site, target in proof.forward_trusted_calls),
                callee_released=sorted([callee, site] for callee, site in proof.forward_callee_releases),
                # Any release or trusted call relies on the premise, wherever the word ends.
                premise=PREMISE if proof.forward_releases or proof.forward_trusted_calls or
                proof.forward_callee_releases else None,
                premise_proved=False,
                # Present only when a callee's words were reserved: every other payload is unchanged.
                **({"reserved": sorted([callee, list(words)] for callee, words in proof.forward_reserved_records)}
                   if proof.forward_reserved_records else {}))


def fingerprint_payload(proof):
    """Bound only when a slot was forwarded: every other fingerprint is unchanged."""
    if not observed(proof):
        return None
    return json.dumps(evidence(proof), sort_keys=True, separators=(",", ":")).encode()


def lines(proof):
    if not observed(proof):
        return []
    found = evidence(proof)
    slots = ", ".join(f"0x{callee:08X} store 0x{site:08X} word entry_SP{position:+#x} = owner entry_SP{target:+#x}"
                      for callee, site, position, target in found["slots"]) or "none"
    released_text = ", ".join(f"call 0x{site:08X}: " + " ".join(f"entry_SP{position:+#x}" for position in positions)
                              for site, positions in found["released"]) or "none"
    trusted = ", ".join(f"0x{site:08X} to 0x{target:08X}" for _, site, target in found["trusted"]) or "none"
    inside = ", ".join(f"0x{site:08X} in 0x{callee:08X}" for callee, site in found["callee_released"]) or "none"
    reserved = "".join(f"; words " + " ".join(f"entry_SP{position:+#x}" for position in words) +
                       f" of 0x{callee:08X} checked against its own frame addresses"
                       for callee, words in found.get("reserved", ()))
    out = [f"{SLOTS_FIELD}`{SCHEMA}` inspected callees store owner frame pointers in their own frames, tracked "
           f"word by word: {slots}; released inside callees at {inside}; released below the owner's SP after "
           f"{released_text}; trusted calls while released words exist: {trusted}{reserved}"]
    if found["premise"] is not None:
        out.append(PREMISE_FIELD + found["premise"])
    return out
