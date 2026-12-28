"""Helpers whose effect on stack addresses is proved exactly, asked before a callee is walked.

The frame-words analysis (stack_index_frame_words_profile) must know, at every call made while a local word holds a
stack address, that the callee leaves the word alone.  Its own walk refuses a callee that is handed a stack address.
For the helpers listed here another module has proved, from pinned bytes, what the helper reads and writes, which
registers it leaves, and that it restores SP and R4-R11; nothing is proved again here.

A row is applied to the analysis's OWN register values.  The core does not know an address that was reloaded from a
local word, so its record of a call could name a stack destination or source external.

Rows:
* the copy helper 0x081443FC (copy_helper_summary_profile): R0 is the exact local destination and R2 the count, both
  as the summarised call recorded them; R1 is no stack address.  It writes [R0, R0+R2) and no other word at or above
  SP.  The analysis checks that range against the words that hold addresses (``FrameWordsAnalysis.copy_site``).

Rows apply only while stored_address_profile is active.
"""
import stored_address_profile as stored_address

COPY_HELPER = 0x081443FC


def copy(analysis, state, site):
    destination, count = analysis.copies[site]
    target, source, length = (state.regs[register] for register in range(3))
    return stored_address.pinned(target) and target[1] == destination and source[0] == "S" and \
        length[0] == "S" and length[1] == length[2] == count and \
        all(state.regs[register][0] == "S" for register in (3, 12))


def known(analysis, state, site, target):
    """Whether a row proves that the call at ``site`` touches nothing but what the analysis then checks."""
    return stored_address.active() and target == COPY_HELPER and site in analysis.copies and \
        copy(analysis, state, site)
