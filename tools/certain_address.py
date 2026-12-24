"""Which tracked frame addresses are certain, in a walk that also keeps possible ones.

A stack-argument walk (``match.BufferCallProof(stack_arguments=True)``) keeps a register's frame address at a join
where only one path has it (``match.merge_possible_aliases``).  From there on the register holds that address *or*
anything else, and every access through it is checked as if it were the address.  For the check that is enough.  It is not
enough for what the walk learns from the access:

* a store may miss the word, so the word still holds what it held: a frame address in it stays one
  (``pointer_slots``), and it does not come to hold the return address, a frame address or a call target;
* a load may read another place, so its result is not the return address, or the call target, the word holds.

So the walk notes which addresses are certain.  A note is an entry of the walk's constants map, under a key of its own
(``KEY`` + register), whose value is the offset it was made for.  Constants survive a join only when both sides agree,
which is what a certain address needs: where one path lacks the address, or has no note, the note is gone.  Without a
note an address counts as possible, so a place that does not know of the notes can only make the walk stricter.

An address is certain when it is formed from SP or from a certain address; it stays so while its register is not
written.  An address loaded from a pointer-bearing word or handed back by a call is possible: another path may have left
something else there.  Only a walk with exact frame words (closure_slot_profile, protected_descriptor_word_profile) can
reload a certain one: such a word takes an address only from a register, and through a base, that every path has
(``check_stored``), and a join keeps it only when both sides agree.

**Words that a called function writes.**  Only in the descriptor walks may a called function put a frame address into a
word of its caller.  The exact word is then the only record of it: the walks' pointer-bearing words are the caller's own
stores.  Such a word may lose its value only by a store that certainly hits it.  Where a store may miss it, where only one of
two joined paths has it, or where a POP would read it, the address would come back as a plain number, so the walk
refuses (``check_words``).

A walk without stack arguments refuses a join where two paths differ in an address that is still used, and a walk with
exact path states has no joins, so every address is certain there and no notes are made (``joined``).
"""
from capstone import CS_GRP_CALL
from capstone.arm import ARM_OP_MEM, ARM_REG_LR, ARM_REG_R0, ARM_REG_R1, ARM_REG_R2, ARM_REG_R3, ARM_REG_R12, ARM_REG_SP

KEY = 1 << 26                       # no register, no constant key of another rule
SPAN = 1 << 10
CLOBBERED = frozenset((ARM_REG_R0, ARM_REG_R1, ARM_REG_R2, ARM_REG_R3, ARM_REG_R12, ARM_REG_LR))
STORED = "buffer pointers cannot be stored or spilled where only some paths have the address"


FORGOTTEN = "a frame word may hold a frame address of which no other record is left"


def joined(proof):
    """Whether walks of ``proof`` join states that differ in an address."""
    return proof is not None and proof.stack_arguments is True and proof.exact_alias_state_budget is None


def is_note(key):
    return type(key) is int and KEY <= key < KEY + SPAN


def certain(proof, constants, aliases, register):
    """Whether ``register`` holds its tracked frame address on every path to here."""
    return not joined(proof) or register == ARM_REG_SP or \
        register in aliases and constants.get(KEY + register) == aliases[register]


def through(proof, constants, aliases, instruction):
    """Whether the address ``instruction`` loads or stores through is certain (its one memory operand)."""
    return all(certain(proof, constants, aliases, operand.mem.base)
               for operand in instruction.operands if operand.type == ARM_OP_MEM)


def check_stored(proof, constants, aliases, register, base):
    """Refuse to give a frame word the address in ``register``, stored through ``base``, unless every path has both."""
    if not certain(proof, constants, aliases, register) or not certain(proof, constants, aliases, base):
        raise ValueError(STORED)


def check_words(recorded, kept, *states):
    """Refuse when a word that holds a frame address in one of ``states`` ((slot, (kind, value)) pairs) is neither among the
    exact words ``kept`` nor among ``recorded``, the pointer-bearing words whose loads and overlaps the walk refuses."""
    for slot, (kind, _) in (word for state in states for word in state):
        if kind == "pointer" and slot not in kept and slot not in recorded:
            raise ValueError(FORGOTTEN)


def plain(constants):
    """The constants map without the notes."""
    return {key: value for key, value in constants.items() if not is_note(key)}


def arguments(constants):
    """The notes a called function's walk starts with: those of the registers a call passes."""
    return {key: value for key, value in constants.items() if is_note(key) and key - KEY in CLOBBERED}


def changed(instruction, written):
    """The registers after ``instruction`` whose address is not the one before it: those it writes, and R0-R3, R12 and
    LR after a call."""
    return frozenset(written) | (CLOBBERED if CS_GRP_CALL in instruction.groups else frozenset())


def step(constants, aliases, before, written, formed=(), reloaded=()):
    """Bring the notes in ``constants`` up to date after one instruction.

    ``aliases`` is the address map after it, ``before`` the (address, constants) maps it started with, ``written`` the
    registers it may have changed.  ``formed`` holds (register, source) for each address made from SP or from another
    address, a written-back base included; ``reloaded`` the registers loaded with a certain address."""
    if not before[0] and not aliases:
        return                              # no address before or after it, so no note either
    old_aliases, old = map(dict, before)
    held = {register for register in old_aliases if old.get(KEY + register) == old_aliases[register]}
    sure = {register for register in held if register not in written}
    sure |= {register for register, source in formed if source == ARM_REG_SP or source in held}
    sure.update(reloaded)
    for key in [key for key in constants if is_note(key)]:
        del constants[key]
    for register in sure:
        if register in aliases:
            constants[KEY + register] = aliases[register]
