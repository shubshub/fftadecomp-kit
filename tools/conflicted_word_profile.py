"""Words that disagree at a join of a stack-argument walk, kept with no value instead of refused.

Two kinds of word, one idea: where two paths meet with one word holding two different frame
offsets, and nothing ever takes a value from that word, the walk can keep the word without one.

**Pointer-bearing local words** (``Joins.merge``, ``POLICY``).  A stack-argument walk tracks every
local word that holds one of its own frame addresses (the core walk's ``pointer_slots``: typically
an outgoing stack argument the walk stored a stack alias into) by the exact entry-SP offset it
holds.  Where two paths meet with one such word holding two different offsets, the core walk's join
refused (`inconsistent possible pointer offsets at control-flow join`).  agbcc leaves such a word
behind after the last call that took it (the fifth argument of two different calls on two paths),
and the epilogue then releases it unread.  The word is joined as *conflicted*: still
pointer-bearing, holding no offset, and every observation of it refuses:

* a load of it: ``ldr Rt, [sp, #imm]`` (its value would be one of two frame addresses);
* any access through a stack alias that touches it, load or store, of any width, LDM and STM too;
* POP over it (the walk's own refusal for every pointer-bearing word);
* any call (BL, BLX; a local long branch or far jump the walk follows is a branch, not a call)
  while the walk holds a conflicted word, in its frame or released below SP: a callee may read the
  word as an incoming stack argument, or find it in its own frame.  (SVC is refused by every walk
  this rule applies to.)

A full-word ``str Rt, [sp, #imm]`` to the word and a PUSH over it write it, which ends the conflict
as it ends every pointer-bearing word (storing a stack alias there makes it an exact pointer-bearing
word again).  ADD SP releasing the word does not end it: the word stays conflicted below SP, so a
later call still refuses, and a SUB SP over it makes it a conflicted local word again.  The walk's
return ends it, as it ends every pointer-bearing word.  This applies only in a stack-argument walk
of the default plain or function-buffer proof (``BufferCallProof``, ``FunctionBufferCallProof`` with
the default forwarded slots), with joined states (no exact path states, no owner-switch cursor), no
variable stack-index policy (which refuses every pointer-bearing word) and no frame-word provenance.

**Released forwarded words** (``Joins.merge_released``, ``RELEASED_POLICY``).  A walked callee that
stored one of the owner's frame addresses in its own frame and released that word with ADD SP hands
the word back to the owner as a *released word* (forwarded_slot_profile): the address is still in
memory below SP, so the word is tracked, under its alias-map key, until it is written, and any read
of it refuses.  Its value is never a source of anything.  Where two paths meet with one released
word holding two different owner offsets (two callees on two paths, each releasing the address it
was given), the core walk's join refused.  The word is joined as released with *no known value*:

* every read of it still refuses, whatever its value, as for every released word;
* a call the walk inspects would inherit it (forwarded_slot_profile.inherited), and its walk would
  take the value as a frame address; such a call refuses (``RELEASED_CALL``), so a word of unknown
  value never reaches a callee's walk, and no call hands one back to an import;
* a call the walk trusts and the code after the return are covered by the forwarded-slot premise,
  which states that nothing reads a released word before writing it, whatever it holds.

This applies at a join that neither a dead-register proof, a counted stack-cursor loop nor a split
join (split_join_profile) takes, so every walk those admit is unchanged; it applies also under the
default stack-index retry's policy, whose analysis never takes a value from a released word, and
only where every disagreement at the join is a released word: a register that still disagrees keeps
the refusal.  It needs the default forwarded slots and joined states, as above.

Every such join is recorded in the buffer proof as (walk, join, word, offset) for each concrete
offset that met a different offset or a word already without a value there, in ``conflicted_joins``
(pointer-bearing local words) or ``released_joins`` (released words, by owner entry-SP position),
bound into its fingerprint and stated on one report line per kind, walk and join; replays recompute
them.  A proof that met no such join keeps its fingerprint and lines.  ``POLICY.enabled`` and
``RELEASED_POLICY.enabled`` take each kind off.
"""
import json

SCHEMA = "conflicted-word-join-v1"
LINE = "* buffer conflicted word join: "
RELEASED_LINE = "* buffer released word join: "
READ = "a conflicted pointer-bearing local word is read"
ALIAS_ACCESS = "a stack-alias access touches a conflicted pointer-bearing local word"
CALL = "a call while the walk holds a conflicted pointer-bearing local word"
USE = "a word that disagreed at a join has no offset to use"
RELEASED_CALL = "a call the walk inspects would inherit a released forwarded pointer word of unknown value"


class Policy:
    """A policy object of this rule: ``enabled = False`` restores the join refusal for its kind."""

    def __init__(self, enabled):
        self.enabled = enabled


POLICY = Policy(True)
RELEASED_POLICY = Policy(True)


class _Conflicted:
    """The value of a word that disagreed at a join.  It is never a number: any arithmetic or ordering
    with one refuses (``USE``), so a use this rule does not refuse by name still cannot become an offset."""
    __slots__ = ()

    def __repr__(self):
        return "CONFLICTED"

    def _refuse(self, *_):
        raise ValueError(USE)

    __add__ = __radd__ = __sub__ = __rsub__ = __mul__ = __rmul__ = __mod__ = __rmod__ = _refuse
    __floordiv__ = __rfloordiv__ = __and__ = __rand__ = __or__ = __ror__ = __xor__ = __rxor__ = _refuse
    __lshift__ = __rlshift__ = __rshift__ = __rrshift__ = __neg__ = __pos__ = __abs__ = _refuse
    __lt__ = __le__ = __gt__ = __ge__ = __index__ = __int__ = __bool__ = _refuse


CONFLICTED = _Conflicted()


def _default_joined_walk(proof, thumb, stack_arguments, path_states, cursor, word_mode):
    # The proof must have the default forwarded slots, which its constructor sets only on an exact
    # ``BufferCallProof`` or ``FunctionBufferCallProof`` stack-argument proof.  (The test is that
    # attribute, not the class: match.py run as a script is a second module, whose proofs are not
    # ``match``'s classes.)
    return (getattr(proof, "default_forwarding", False) is True and thumb and stack_arguments and
            path_states is None and cursor is None and not word_mode)


def applies(proof, thumb, stack_arguments, path_states, cursor, bounded_index, word_mode):
    """Whether a core walk with these parameters keeps a disagreeing pointer-bearing word as conflicted."""
    return POLICY.enabled and bounded_index is None and \
        _default_joined_walk(proof, thumb, stack_arguments, path_states, cursor, word_mode)


def released_applies(proof, thumb, stack_arguments, path_states, cursor, word_mode):
    """Whether a core walk with these parameters keeps a disagreeing released word with no value."""
    return RELEASED_POLICY.enabled and \
        _default_joined_walk(proof, thumb, stack_arguments, path_states, cursor, word_mode)


def held(pointer_slots):
    """Whether the walk holds a conflicted word, in its frame or released below SP."""
    return any(value is CONFLICTED for value in pointer_slots.values())


def is_conflicted(pointer_slots, word):
    return pointer_slots.get(word) is CONFLICTED


def unknown_released(inherited):
    """Whether the released words a call would inherit ({key: owner offset}) include one of unknown value."""
    return any(value is CONFLICTED for value in inherited.values())


def _merge(previous, incoming, record, keep=lambda key: True):
    """The union of two (key, value) tuples, a key they disagree on without a value; None when ``keep``
    refuses a disagreeing key.  ``record(key, value)`` gets each concrete value that meets a different
    value or a key already without one; a key without a value that reaches a concrete one records
    nothing: it was recorded where it arose, and the concrete value is only the state an earlier pass
    left (a fixpoint walk revisits every instruction after a join)."""
    merged = dict(previous)
    met = []
    for key, value in incoming:
        held_value = merged.get(key)
        if key in merged and held_value is not value and held_value != value:
            if not keep(key):
                return None
            if value is not CONFLICTED:
                met.append((key, value))
                if held_value is not CONFLICTED:
                    met.append((key, held_value))
            merged[key] = CONFLICTED
        else:
            merged[key] = value
    for key, value in met:
        record(key, value)
    return tuple(sorted(merged.items(), key=lambda item: item[0]))


class Joins:
    """The joins of one walk that keep words without a value, recording them in its proof."""

    def __init__(self, proof, walk):
        self.proof = proof
        self.walk = walk

    def merge(self, previous, incoming, join):
        """Pointer-bearing local words merged (``match.join_walk_state``); a disagreeing word is conflicted."""
        return _merge(previous, incoming,
                      lambda word, offset: self.proof.conflicted_joins.add((self.walk, join, word, offset)))

    def merge_released(self, previous, incoming, join, stale_base):
        """Register aliases merged where only released words disagree (keys below ``stale_base // 2``,
        ``match.FORWARD_STALE_BASE``); None when any other key disagrees."""
        return _merge(previous, incoming,
                      lambda key, offset: self.proof.released_joins.add((self.walk, join, key - stale_base, offset)),
                      keep=lambda key: key < stale_base // 2)


def records(joins):
    return [list(record) for record in sorted(joins)]


def fingerprint_payload(proof):
    """Bound only when a walk kept a word without a value: every other fingerprint is unchanged."""
    if not proof.conflicted_joins and not proof.released_joins:
        return None
    return json.dumps([SCHEMA, records(proof.conflicted_joins), records(proof.released_joins)],
                      separators=(",", ":")).encode()


def _grouped(joins):
    grouped = {}
    for walk, join, word, offset in sorted(joins):
        grouped.setdefault((walk, join), {}).setdefault(word, []).append(offset)
    return sorted(grouped.items())


def _words(words, name):
    return ", ".join(f"{name} entry_SP{word:+#x} (holding " + " or ".join(f"entry_SP{offset:+#x}" for offset in offsets)
                     + ")" for word, offsets in sorted(words.items()))


def lines(proof):
    """One report line per kind, walk and join (offsets from the walk's entry SP)."""
    return [f"{LINE}`{SCHEMA}` walk 0x{walk:08X} join 0x{join:08X} keeps {_words(words, 'word')} as conflicted "
            "pointer-bearing words: no load, stack-alias access, POP or call before a store or PUSH writes them"
            for (walk, join), words in _grouped(proof.conflicted_joins)] + \
        [f"{RELEASED_LINE}`{SCHEMA}` walk 0x{walk:08X} join 0x{join:08X} keeps {_words(words, 'released word')} "
         "with no known value: never read, as no released word is, and never passed to a call the walk inspects"
         for (walk, join), words in _grouped(proof.released_joins)]
