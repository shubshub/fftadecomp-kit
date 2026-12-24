"""Which of R4-R11 a callee may hand back changed, proved from the callee's own ROM bytes.

"R4-R11 are callee-saved" is a promise of the ABI, not a fact about one callee.  A walk that keeps a value in
such a register over a call can ask here whether that callee keeps the promise.  The proof is the callee walk of
the stack-index analysis (``stack_index_frame_words_profile.CalleeReach``): a register is unchanged when no path
to a return writes it, or when every path restores it by a pop from the word its entry value was pushed to, and
no store of the callee or of anything it calls may have reached that word in between.  Whatever the walk cannot
follow (an indirect branch, a jump table, the address of a local, recursion, a callee without a mapped span)
proves nothing, and then every register counts as changed.

What the proof takes for granted: a store through an address that the callee received or read from memory does
not reach the callee's own frame, as in every buffer walk (the frame premise).  A SWI proves nothing: that the
BIOS keeps R4-R11 is a GBATEK premise, which a walk that summarises a BIOS wrapper states itself.
"""
import collections
import weakref

import match
import stack_index_frame_words_profile as frame_words

REGISTERS = frame_words.CALLEE_SAVED
# changed: the numbers in 4-11 that may differ after the call; reason: why nothing is proved, or None.
Survival = collections.namedtuple("Survival", "changed reason")
_answers = weakref.WeakKeyDictionary()


def survival(proof, target):
    """What a call of ``target`` may do to R4-R11, in the ROM and mapping of ``proof`` (a BufferCallProof)."""
    answers = _answers.setdefault(proof, {})
    if target not in answers:
        # A walk of its own for each question: CalleeReach's budgets would make a shared one depend on the
        # questions asked before.
        # The base method: a proof's own span may count each function it is asked for as a dependency of the report.
        reach = frame_words.CalleeReach(lambda address: match.BufferCallProof.span(proof, address), frozenset())
        try:
            reach(target)
        except frame_words.sip.Refusal as refusal:
            answers[target] = Survival(REGISTERS, str(refusal))
        else:
            answers[target] = Survival(reach.clobbers[target], None)
    return answers[target]
