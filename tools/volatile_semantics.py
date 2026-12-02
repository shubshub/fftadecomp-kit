"""Semantic check for allowlisted volatile objects (kit#90).

An allowlisted declaration (tools/volatile_allow.json) may qualify byte and
halfword bit-fields of one RAM object as volatile, because the ROM shows the
qualifier's effect: a dead `ldrb`/`ldrh` of the member before every
`strb`/`strh` to it.
That alone does not stop a source from using the qualifier to plant code: a
statement such as `(sym.x, 0);`, `if (sym.x) ;`, an unused local or
`sym.x |= 0;` emits loads under the qualifier that an ordinary declaration
would not.

So match.py compiles the source twice: as written ("real") and with
`volatile` removed from exactly the pinned declaration in the preprocessed
text ("stripped").  The two function bodies are then compared here.  A
textual diff is not enough: removing the qualifier also changes register
allocation and address arithmetic, and a chained `a = (b = v)` re-reads `b`.
The comparison is therefore value-level: both bodies are executed
symbolically along every path, and the check requires

1. the same observable behaviour on every path: the same stores to
   non-stack memory with the same values, in the same order, the same calls
   with the same arguments, the same branch conditions and, for a non-void
   function, the same return value.  Memory is modelled as ordinary memory
   for both compiles, so this says the qualifier changed nothing that the
   program computes.  When a stack address escapes (a call argument or a
   stored value), every local frame byte, with the stores applied in order,
   joins the behaviour (incoming-argument slots included).  Before that, a
   frame read that this byte map cannot place (at a variable offset from
   sp, or at a fixed slot across a store at one) joins the behaviour with
   the local frame stores so far: each store at a variable offset in
   program order and, between two of them, the bytes the fixed-slot stores
   leave.  A fixed-slot read takes only the bytes it reads, pushed ones
   included; a read at a variable offset takes every byte but the push
   area, the slots of pushed callee-saved registers and lr, which no C
   pointer reaches (agbcc's varargs prologue pushes r0-r3, which are data).
   So does the first escape when a store at a variable offset precedes it
   (Executor.frame_read, Executor.local_stores); under escaped-local
   extents every escape after such a store carries its ordering() of the
   stores that reach the escaped locals instead.  The record of such a
   verdict, or of one that reads a saved slot past a store at a variable
   offset, names its premises (FRAME_READ_PREMISES).  Memory below sp is
   never private, so a plain load or store, or a word of a multiple
   transfer other than push and pop, at a fixed slot below sp is refused,
   and a frame byte that sp has risen above holds no defined value
   until a fixed store writes it again, so a read that may reach one is
   refused (Executor.released, frame_read).  A fixed-slot load reads the
   latest store to its bytes: the same slot and width, or, for an unsigned
   byte or halfword load at offset 0 of a word store, that word's low bytes
   (kit#582, narrow_spill_reload; agbcc reloads a spilled narrow local that
   way), which the record lists per compile; any other partial overlap of
   stack accesses is refused.  Every callee needs a file-scope prototype
   with a fixed list of one-word arguments;
   no prototype, `()`, `...` and wider arguments fail closed.  The callee
   owns its stack-argument words, so a frame load after the call reads each
   as the callee's opaque value, never the caller's store.  A
   `bl _call_via_rN` is an opaque call like a named one when rN holds a
   word loaded from a file-scope function-pointer object (or array) whose
   declared type is such a prototype and whose every use in a body is a
   direct call through that type (indirect_signature); any other indirect
   call fails closed.  No prototype is trusted to name every register the callee
   reads, so every call counts as reading r0-r3, unless the callee is an
   indexed Thumb function whose ROM code shows which of them it reads
   (RomInterfaces, transitively through its own calls, failing closed);
2. every access to the object to be `symbol + constant` inside it; variable
   offsets, out-of-object offsets, multi-register transfers and the
   object's address reaching a call argument or a stored value fail closed.
   One argument is admitted (kit#375, rule U): the object's exact address,
   offset 0, in the one argument register of a parameter the callee's
   prototype (or its typed function-pointer table's) declares `void *` or
   `const void *`, no other argument carrying it, and the object's size as a
   constant in another argument register (a whole-object copy or clear, to
   or from the object); the record lists each, and
   the callee's result may not become an address, a stored value, an
   argument or the return value (Executor.call, whole_result_use);
3. every load of the object in the real compile to be one of
   * a read-modify-write load: an unsigned load of a pinned member, at its
     offset and of its width (`ldrb` of a byte, `ldrh` of a halfword), whose
     destination is overwritten before any use, followed by its store of
     the same width to the same member with only constant materialisation
     (immediate moves and arithmetic on known constants) and copies or
     literal loads into the store's operand registers in between, plus
     live register-only operations that neither read the loaded value nor
     feed or overwrite the store's operands, and register arithmetic that
     builds only the stored value from values the load cannot reach, its
     flags unread by any conditional branch (neither before a store of the
     member's all-ones value) (read_modify_write_store). One
     bounded exception permits the same-member live OR update to occur
     after its separate dead insertion read: an exact-width member read,
     immediate mask, insertion read, OR and exact same-member store, with
     no additional value or flag consumer (separated_or_store);
   * a forwarded re-read: the forwarding store of the same width to the
     same member is the immediately preceding memory access and the value
     feeds the next pinned member store through copies (chained_reread).
     An unknown forwarded value may also pass through addition/subtraction
     by constants or negation, all of which are invertible at its width.
     Every such operation must feed the same-width destination store; no
     discarded operation, extra use, call, branch or unrelated access is
     admitted. Later branches are refused because arithmetic flags are
     not tracked by the forwarding check. Constant-derived arithmetic
     remains refused;
   * a plain forwarded re-read into one ordinary same-width memory store:
     the immediately preceding memory access must be the exact pinned
     member store, and only unchanged copies may consume the re-read.
     All copies must feed that store; no other value, address or live flag
     consumer is admitted (ordinary_store_reread). Arithmetic chains remain
     confined to the pinned destinations described above;
   * a same-member constant update: a pinned constant store is re-read and
     feeds one non-neutral constant OR into the same member at the same
     width. No intervening write/call or address-register mutation is
     allowed before the re-read. Ordinary loads remain represented with
     identical ordered provenance in both compiles. Only copies, the update
     and the store's own dead insertion read may follow; no unrelated value,
     address or flag use is allowed (forwarded_constant_update);
   * a tested update re-read, `if (sym.x < N) sym.x++;`: the member read
     again after its test, with nothing between that could write it, for
     one immediate `add`/`sub` stored back to it (volatile_tested_update,
     which prints its premise in the record);
   * a counterpart of the stripped compile's loads of the object, matched
     in order with the same address, width, signedness and executor value,
     and after the same number of trace events (every observable event the
     traces compare: stores, calls, escapes, returns and loop markers), so
     that the two loads of a pair are the same read: they read the same
     value in ordinary memory, and neither crosses such an event to reach
     the other (kit#378).  Under a caller's trace pairing (the overwritten-
     store composition) the events are renumbered through its map of the
     surviving events first.  The three forwarded re-reads above are
     optional counterparts: each pairs with a stripped load where the
     pairing needs it (the stripped compile reloads where paths with
     different values meet) and is otherwise unpaired, which is what
     explains it; only the unpaired ones are listed in the record
     (paired_counterparts), which then prints the premise the three share
     (ForwardedRereads.premise);
4. every access overlapping a pinned member to be exactly that member: its
   offset and its width (Executor.check_address), and every such store to
   carry its own read-modify-write load, except a store of the member's
   all-ones value once the permuted compile has shown it follows its member
   (agbcc's combine folds that store's insertion to the constant and drops
   the load);
5. no store to write back the value just loaded from the same member (an
   `ldrb`/`strb` or `ldrh`/`strh` self-assignment, `sym.x = sym.x` or
   `sym.x |= 0`), except a store of a branch-proven constant
   (branch_constants): on the edge of the `beq`/`bne` directly after
   `cmp rN, #K` that implies rN == K, every register holding rN's value
   holds K, so a store of one is a store of K.  agbcc's cse stores
   `sym.x = 0;` from the register a `cmp rN, #0; beq` tested (0809E8F8).
   "Holding rN's value" means joined to rN by register-to-register copies
   only (`mov rD, rS`, `add rD, rS, #0`), each register leaving its class
   on any write to it; a write ends a constant too.  The per-path explorer
   has no joins, and relational loop induction, whose cuts and joins merge
   states, has the rule off.  Only the exemption changes: every value the
   executor computes stays symbolic, and the record lists each such store
   with the `cmp` and branch that prove it.  A volatile `sym.x = sym.x` in
   that arm reloads the member, and the reloaded register holds no constant.

The real/stripped comparison cannot tell `(void)sym.x; *(sym.array + k) =
v;` from `sym.x = v;`: they compile identically.  Provenance is therefore
enforced by the compiler.  A third compile permutes the pinned bit-fields
among their own slots, keeping every other offset, the size and the
alignment (perturbed_declaration); members move only among members of the
identical declaration form, so bytes swap with bytes and halfwords with
halfwords.  perturbation_check requires every pinned access to follow the
permutation; anything computed another way has the same address in both
compiles and cannot.  A bit-field has no address, so only its name can reach
it.  The executor refuses any access that overlaps a pinned member without
being exactly that member.  compare() also refuses, on the preprocessed
text, every occurrence of the symbol that is not `symbol.member`
(plausible.whole_object_uses) and plausible.py's member rules; those token
rules are defence in depth.

A pinned offset can also reach a value through memory: a store through
the pinned member of a typed copy, read back at a fixed offset.  So values
read back from memory (Executor.derived) may not build an object address,
and a branch on them is always a decision, imposed alike on every compile.

A planted read therefore either vanishes from the stripped compile, so the
real compile has a load the rules cannot explain, or it stays, which shows
the qualifier did not produce it; then it is ordinary code that the stripped
compile emits too.  agbcc's guarded jump-table dispatch is a multiway
branch to the table's distinct case labels (Executor.jump_table), each
explored like a conditional branch under the same path bound.  Anything
else the symbolic executor does not model - ARM code, any other computed
jump, symbolic loops beyond the path bound, unknown instructions - fails
closed with a reason.  A function refused by a bound (BoundExceeded) is
checked once more by relational loop induction (volatile_loop_induction),
which can admit it only by a proof over every iteration of its loops.

Known limits (false refusals, never false acceptance of a qualifier
effect): reading a pinned member twice where an ordinary declaration would
reuse the first value (`if (x) ...; if (x) ...`) is refused, except for the
tested update above.  So are loops whose exit depends on unknown values that
the induction cannot prove, stripped compiles that legally reorder accesses
around a pinned one or move a load of the object across a store or call, and
equivalent code that the expression normaliser cannot prove equal.  For
halfword members that includes a narrow read (`(u8)sym.h`, `sym.h & 0xFF`),
which the stripped compile narrows to an
`ldrb` of the low byte that the overlap rule refuses; a signed read
(`(s16)sym.h`), whose `lsl`/`asr` the normaliser does not equate with the
other compile's sign extension; and the mixed chain `sym.h = (sym.b = a)`,
whose zero-extended byte the normaliser does not equate with the stripped
compile's `lsl #24; lsr #24` (`sym.b = (sym.h = a)` passes).  A frame
read that cannot be placed is refused while a frame address is stored in
the frame (`a[0] = &x; p = a[i]`), since the read could return it.

Without the permuted compile, an alias store paired with a planted read
(`(void)sym.h; p[1] = 0x100;` with `p` derived from another member) has the
shape of a read-modify-write store and passes the real/stripped rules; the
permutation is its only guard (the lexical provenance rules are defence in
depth).

Identical compiles (identical_compiles, IDENTICAL_NAME).  When the rules
above refuse a translation unit (a bound, or anything else), it is admitted
after all if the qualifier changed nothing in it: the stripped compile is the
real one character for character, and the source names the object only by
its members and writes no pinned member.  Every load and store of the real
compile is then one the stripped compile makes, so the qualifier added, kept
or moved no access, which is everything rules 1-5 compare.  The permuted
compile guards one thing more: an access that reaches a pinned byte without
its name, such as an alias store, which an identical pair does not exclude
(the alias is not qualified, so it compiles the same either way).  Here the
lexical rules are the only guard against it, so there are two independent
passes over every use of the object.  plausible's: member_provenance and
whole_object_uses with nothing admitted, and kit#357's access walk
(access_context), which must find every use a plain access.  And
unnamed_routes, which lists what is allowed instead of what is not: walking
outward from `symbol.member` past parentheses, casts (a GNU C cast lvalue,
`&(u16)sym.m`) and any comma or conditional group it stands in (`&__real__
(v, sym.m)`), it must reach an operator or keyword in VALUE_CONTEXTS or a
called function's name, so no `&`, `sizeof`, `__typeof__`, `__extension__`,
`__real__` or any other word; a member array must be indexed by one
in-bounds literal, and nothing may be taken from a non-pointer member but its
value.  No assignment, compound assignment, `++` or `--` may write a pinned
member (pinned_member_writes: directly, through a parenthesised GNU C lvalue
around it, or as the middle operand of a conditional an assignment follows),
so no all-ones store, whose load agbcc's combine drops even under the
qualifier, can stand in for one; writes to members that are not volatile stay
ordinary code.  No number may be an address inside the object either
(numbered_addresses: a literal of the source, or a literal word of the
compile, where agbcc has folded any constant arithmetic): no rule of this
check follows an address that names no symbol.  A numbered base plus an
offset (`base[0x19]`, with the base outside the object) and an address
computed at run time are, here as on every route of this check, unknown
memory.  What translation_unit fails closed on refuses too: an assembler
label (`__asm__("g_control_flags_03000940")` on another declaration names the
object without its token), a digraph, unbalanced braces.  Under the CpuSet
selectors a refusal stays final.  The record names the rule; a unit the rules
above admit never gets it, so no existing report changes.
"""

import contextvars
from hashlib import sha256
import re

from plausible import VOLATILE_QUALIFIER, declaration_tokens

MASK = 0xFFFFFFFF
SP = ("sp",)
# the tag of lr after a far jump, (FAR_JUMP, compile, instruction): the address
# after the `bl` in each compile's own code, which nothing may read; a return
# through it is refused as a computed jump
FAR_JUMP = "far-jump"
# Cost bounds, not soundness bounds: every path is checked in full, and a
# function the bounds cut short is refused, never accepted on the paths seen.
# All paths are held at once with their records, so the true ceiling is
# MAX_PATHS x MAX_STEPS records; measured on 0800C4B4 (kit#137), 1024 paths
# take about 0.25 MB each, 300 MB and 5 s in all.  More
# decisions per path would not help: a loop whose exit is unknown is
# refused at any bound, and each extra decision can double the paths.
# kit#375, rule T: match.py sets the compiler's memcpy binding that the copy80 route authenticated
# ({"helper": address, "site": address, "selector": name}); without it memcpy stays untyped
COMPILER_COPY = contextvars.ContextVar("compiler_copy_binding", default=None)
# kit#616: match.py sets a DoubleHelpers, the pinned software-double helpers a call may reach by
# name with their checked word interfaces; without one a helper call has no prototype and is refused
DOUBLE_HELPERS = contextvars.ContextVar("software_double_helpers", default=None)
# kit#616: the fixed call interface of every helper software_double_profile pins, (argument words
# taken from r0-r3, result words returned from r0); a binary64 or a 64-bit integer is two words.
# DoubleHelpers checks each row against the helper's pinned ROM body before a call relies on it.
DOUBLE_INTERFACES = {"__floatsidf": (1, 2),
                     "__fixdfsi": (2, 1), "__fixunsdfsi": (2, 1), "__truncdfsf2": (2, 1),
                     "__floatdidf": (2, 2), "__fixunsdfdi": (2, 2), "__negdf2": (2, 2), "__negdi2": (2, 2),
                     "__fixdfdi": (2, 2),
                     "__adddf3": (4, 2), "__subdf3": (4, 2), "__muldf3": (4, 2), "__divdf3": (4, 2),
                     "__muldi3": (4, 2), "__divdi3": (4, 2),
                     "__ltdf2": (4, 1), "__cmpdi2": (4, 1)}
# kit#375, rule U: the signatures key of a callee's `void *` parameter indices
VOID_POINTERS = "void-pointer-parameters"
# kit#410: the signatures key _compare_compiles sets when the unit's `bl memcpy` is agbcc's own block
# move (compiler_memcpy); Executor.call then requires the call's constant byte count and records it
COMPILER_MEMCPY = "compiler-memcpy"
# kit#410: what the record says of those calls (record(), CompilerMemcpyCalls)
COMPILER_MEMCPY_MODEL = ("the unit never spells memcpy, so each is agbcc's own block move, modelled as C's "
                         "three-argument `void *memcpy(void *, const void *, size_t)` and untrusted, as a call "
                         "to a declared extern is")
MAX_PATHS = 1024
MAX_STEPS = 20000
MAX_DECISIONS = 32
RUNTIME_ARITY = {"__divsi3": 2, "__udivsi3": 2, "__modsi3": 2, "__umodsi3": 2}
ARGUMENT_REGISTERS = ("r0", "r1", "r2", "r3")
# kit#346: what a verdict relies on when a frame read (or a first escape
# carrying the local stores, Executor.local_stores) joins its behaviour, or a
# saved slot is read past a store at a variable offset; the record of such a
# verdict prints them
FRAME_READ_PREMISES = ("no callee holds a frame address before the frame escapes",
                       "a variable offset from sp reaches no pushed callee-saved register or lr")
PINNED_WIDTHS = (1, 2)      # volatile members the rules model: bytes and halfwords
TYPE_SIZES = {"u8": 1, "s8": 1, "char": 1, "vu8": 1, "vs8": 1,
              "u16": 2, "s16": 2, "short": 2, "vu16": 2, "vs16": 2,
              "u32": 4, "s32": 4, "int": 4, "long": 4, "vu32": 4, "vs32": 4,
              "bool8": 1, "bool32": 4}
# {(compile label, function): escaped_local_extents.FrameModel} while that
# rule re-runs a refused check; unset, every executor keeps the rule above.
FRAME_MODELS = contextvars.ContextVar("escaped_local_frame_models", default=None)
REGISTER_ALIASES = {"sb": "r9", "sl": "r10", "fp": "r11", "ip": "r12"}
# signatures key of the locals a call table is bound to (table_binding)
TABLE_LOCALS = "table locals"
INVERSE = {"eq": "ne", "ne": "eq", "cs": "cc", "cc": "cs", "hs": "lo", "lo": "hs",
           "mi": "pl", "pl": "mi", "vs": "vc", "vc": "vs", "hi": "ls", "ls": "hi",
           "ge": "lt", "lt": "ge", "gt": "le", "le": "gt"}


class SemanticError(ValueError):
    """the real and stripped compiles differ in a way the rules do not permit"""


class BoundExceeded(SemanticError):
    """a cost bound stopped the exploration of function: the check is undecided there"""

    def __init__(self, message, function=None):
        super().__init__(message)
        self.function = function


# {function name: executor factory} while volatile_loop_induction re-runs a
# function the bounds refused; unset, every compile runs on Executor.
LOOP_INDUCTION = contextvars.ContextVar("volatile_loop_induction", default=None)


# ---------------------------------------------------------------- declaration

def members(declaration):
    """[(member tokens, name, offset, bytes, volatile)] and the object size.

    The allow list restricts the declaration to plain members `T name;`,
    `T name[N];`, `T *name;` and full-width bit-fields `volatile T name : W;`
    of known integer types; anything else fails closed.
    """
    tokens = declaration_tokens(declaration)
    if tokens[:3] != ["extern", "struct", "{"] or tokens[-3:-2] != ["}"] or tokens[-1] != ";":
        raise SemanticError("pinned declaration is not `extern struct { ... } symbol;`")
    body, split, current = tokens[3:-3], [], []
    for token in body:
        if token == ";":
            split.append(current)
            current = []
        else:
            current.append(token)
    if current:
        raise SemanticError("pinned declaration has an unterminated member")
    offset, align, layout = 0, 1, []
    for whole in split:
        qualified = whole[:1] == ["volatile"]
        member = whole[1:] if qualified else whole
        if not member or member[0] not in TYPE_SIZES:
            raise SemanticError(f"pinned declaration member `{' '.join(member)}` has an unknown type")
        size, rest = TYPE_SIZES[member[0]], member[1:]
        if rest[:1] == ["*"]:
            size, rest = 4, rest[1:]
        count, bit_field = 1, False
        if len(rest) in (3, 4) and rest[1] in ("[", ":"):
            try:
                number = int(rest[2], 0)
            except ValueError:
                raise SemanticError(f"pinned declaration member `{' '.join(member)}` has an "
                                    "unreadable size or width") from None
        if len(rest) == 4 and rest[1] == "[" and rest[3] == "]":
            count, rest = number, rest[:1]
        elif len(rest) == 3 and rest[1] == ":":
            if number != 8 * size:
                raise SemanticError("only full-width bit-fields can be modelled")
            rest, bit_field = rest[:1], True
        if len(rest) != 1 or not re.fullmatch(r"[A-Za-z_]\w*", rest[0]):
            raise SemanticError(f"pinned declaration member `{' '.join(member)}` is not plain")
        offset = (offset + size - 1) // size * size
        align = max(align, size)
        if qualified and (size not in PINNED_WIDTHS or not bit_field):
            raise SemanticError("only volatile byte and halfword bit-fields can be modelled")
        layout.append((whole, rest[0], offset, size * count, qualified))
        offset += size * count
    return layout, (offset + align - 1) // align * align


def object_layout(declaration):
    """(object size, {offset of each volatile member}) of the pinned declaration"""
    size, pinned = pinned_members(declaration)
    return size, set(pinned)


def pinned_members(declaration):
    """(object size, {offset of each volatile member: its width in bytes})"""
    layout, size = members(declaration)
    return size, {offset: width for _, _, offset, width, qualified in layout if qualified}


def perturbed_declaration(declaration):
    """(declaration, {pinned offset: new offset}, size) with the pinned names permuted.

    The pinned bit-fields are grouped by declaration form (the member's
    tokens with its name taken out, so `volatile u8 _ : 8` and `volatile u16
    _ : 16` are two classes), and within each class they swap places among
    their own slots: the names are rotated by half the class's number (a
    derangement, so every pinned member moves, and not in order).  Every
    other member, the object's size and its alignment stay exactly the same,
    so nothing a source can compute from the layout - another member's
    address, sizeof, __alignof__ - changes.  A bit-field has no address, so
    a pinned member can only be reached through its own name, which follows
    the permutation; an access computed any other way stays put, at a slot
    that now belongs to a different member of the same width.
    """
    # The self-check below models the layout in Python.  That is sound only
    # because a name moves only between members whose declarations are
    # token-for-token identical apart from the name, so the rewrite is a
    # renaming of identical declarators and cannot change any offset, the
    # size or the alignment agbcc assigns, whatever its layout rules are.
    layout, size = members(declaration)
    classes = {}
    for index, (tokens, name, _, _, qualified) in enumerate(layout):
        if qualified:
            form = " ".join("NAME" if token == name else token for token in tokens)
            classes.setdefault(form, []).append(index)
    if not classes:
        raise SemanticError("the pinned declaration has no volatile member to permute")
    rotated = {}
    for form, slots in sorted(classes.items()):
        if len(slots) < 2:
            raise SemanticError(f"at least two pinned members of the form `{form}` are needed to "
                                "permute them; a lone member could not be told from its slot")
        shift = len(slots) // 2
        rotated.update({slots[(position + shift) % len(slots)]: layout[slot][1]
                        for position, slot in enumerate(slots)})
    parts = []
    for index, (tokens, name, _, _, _) in enumerate(layout):
        if index in rotated:
            tokens = [rotated[index] if token == name else token for token in tokens]
        parts.append(" ".join(tokens) + ";")
    symbol = declaration_tokens(declaration)[-2]
    text = "extern struct { " + " ".join(parts) + " } " + symbol + ";"
    new_layout, new_size = members(text)
    old = {name: offset for _, name, offset, _, _ in layout}
    mapping = {}
    for _, name, offset, _, qualified in new_layout:
        if qualified:
            if offset == old[name]:
                raise SemanticError("the perturbed layout left a pinned member in place")
            mapping[old[name]] = offset
        elif offset != old[name]:
            raise SemanticError("the perturbed layout moved an unpinned member")
    widths = {offset: width for _, _, offset, width, qualified in layout if qualified}
    if new_size != size or sorted(mapping) != sorted(mapping.values()) or \
            any(widths[old_offset] != widths[new_offset] for old_offset, new_offset in mapping.items()):
        raise SemanticError("the perturbed layout changed the object")
    return text, mapping, new_size


def replace_pinned(preprocessed, declaration, replacement):
    """the preprocessed text with the pinned declaration's one occurrence rewritten.

    The declaration's tokens must occur exactly once (the preprocessor-bypass
    rules in plausible.py keep macros, pasting and computed includes from
    changing them); otherwise the rewrite cannot be trusted.
    """
    pattern = r"\s*".join(r"\b" + re.escape(token) + r"\b" if re.match(r"\w", token)
                          else re.escape(token) for token in declaration_tokens(declaration))
    found = list(re.finditer(pattern, preprocessed))
    if len(found) != 1:
        raise SemanticError(f"the pinned declaration occurs {len(found)} times in the preprocessed "
                            "source; it must occur exactly once to be rewritten")
    start, end = found[0].span()
    return preprocessed[:start] + replacement(preprocessed[start:end]) + preprocessed[end:]


def strip_pinned_volatile(preprocessed, declaration):
    """the preprocessed text with the qualifier, in every spelling (plausible.VOLATILE),
    removed from the pinned declaration only"""
    return replace_pinned(preprocessed, declaration, lambda text: VOLATILE_QUALIFIER.sub(
        lambda match: " " * len(match[0]), text))


def perturb_pinned(preprocessed, declaration):
    """the preprocessed text with the pinned declaration replaced by its perturbed form"""
    return replace_pinned(preprocessed, declaration, lambda text: perturbed_declaration(declaration)[0])


SCALAR_TYPES = {"u8", "s8", "u16", "s16", "u32", "s32", "vu8", "vs8", "vu16", "vs16", "vu32",
                "vs32", "bool8", "bool16", "bool32", "int", "char", "short", "long", "unsigned",
                "signed", "float"}
QUALIFIERS = {"const", "volatile", "register", "extern", "static", "inline", "__inline__"}


def translation_unit(preprocessed):
    """the preprocessed text as the checks read it, offsets kept.

    Directive lines (linemarkers, `#pragma`, `#ident`) are blanked first,
    so a quote inside one cannot open a literal; then comments are blanked
    and each string or character literal becomes `0` and spaces, one token
    of the same length, so `f(0, 'a')` still has two arguments. A literal that crosses a line or
    the end of the text, an unterminated comment, a digraph (`<%`, `%>`,
    `<:`, `:>`, which agbcc reads as braces and brackets), `asm` in any
    spelling (an assembler label can rename a declaration) and unbalanced
    braces all fail closed, so the brace structure seen here is the
    compiler's.
    """
    text = re.sub(r"(?m)^[ \t]*#.*$", lambda line: " " * len(line[0]), preprocessed)
    out, i, n = list(text), 0, len(text)
    while i < n:
        if text.startswith("//", i) or text.startswith("/*", i):
            if text[i + 1] == "/":
                end = text.find("\n", i)
                end = n if end < 0 else end
            else:
                end = text.find("*/", i + 2)
                if end < 0:
                    raise SemanticError("an unterminated comment in the preprocessed text")
                end += 2
            out[i:end] = [" " if c != "\n" else c for c in text[i:end]]
            i = end
        elif text[i] in "\"'":
            j = i + 1
            while j < n and text[j] != text[i]:
                if text[j] == "\n" or text[j] == "\\" and text[j + 1:j + 2] in ("\n", ""):
                    raise SemanticError("a string or character literal crosses a line")
                j += 2 if text[j] == "\\" else 1
            if j >= n:
                raise SemanticError("an unterminated string or character literal")
            # a literal is one token: `0` and spaces, keeping offsets
            out[i:j + 1] = "0" + " " * (j - i)
            i = j + 1
        else:
            i += 1
    code = "".join(out)
    found = re.search(r"<%|%>|<:|:>|\b(?:asm|__asm|__asm__)\b", code)
    if found:
        raise SemanticError(f"`{found[0]}` in the preprocessed text is not modelled")
    depth = 0
    for brace in re.findall(r"[{}]", code):
        depth += 1 if brace == "{" else -1
        if depth < 0:
            break
    if depth:
        raise SemanticError("unbalanced braces in the preprocessed text")
    return code


def file_scope(preprocessed):
    """file-scope text: directives and linemarkers dropped, brace bodies folded to `;`"""
    text = re.sub(r"(?m)^[ \t]*#.*$", ";", preprocessed)
    while True:
        folded = re.sub(r"\{[^{}]*\}", ";", text)
        if folded == text:
            if "{" in text or "}" in text:
                raise SemanticError("unbalanced braces at file scope")
            return text
        text = folded


INTEGER_WORDS = {"unsigned", "signed", "char", "short", "int", "long"}


def verified_scalars(scope):
    """{name: index of its typedef among scope.split(";")} for the SCALAR_TYPES
    names that are not keywords and have a file-scope typedef to a one-word
    scalar, built only from names verified before it. agbcc refuses a second
    file-scope typedef of a name, so from that index on the typedef is the
    name's only file-scope meaning; before it the name is not a type (a
    declaration using it is an old-style identifier list), so a declaration
    may rely only on names verified at an earlier index (declared_before)."""
    verified = {}
    for index, declaration in enumerate(scope.split(";")):
        found = re.fullmatch(r"\s*typedef\s+(.+?)\s+([A-Za-z_]\w*)\s*", declaration)
        if not found or found[2] not in SCALAR_TYPES - INTEGER_WORDS - {"float"}:
            continue
        body = [t for t in found[1].split() if t not in QUALIFIERS]
        if body and all(t in INTEGER_WORDS for t in body) and body.count("long") <= 1 or \
                body == ["float"] or len(body) == 1 and body[0] in verified:
            verified.setdefault(found[2], index)
    return verified


def declared_before(names, index):
    """the names of {name: index} declared before the declaration at index"""
    return {name for name, at in names.items() if at < index}


# the counterpart-list marker of a loop cut (volatile_loop_induction)
LOOP_CUT = (None, None, "loop cut")


def parameter_parts(text):
    """Split only outer commas; malformed or unbounded declarators fail closed.

    Parentheses, brackets and braces all nest. An outer conditional operator
    nests too, from its `?` to its `:`: the middle operand is an expression,
    so `a ? b, c : d` is one argument whose comma separates nothing, while
    the last operand ends at the next outer comma.  A character or string
    literal could hide a `?`, `:` or comma, so in raw text an outer `?`
    beside a quote refuses.  The check itself reads translation_unit's
    output, where every literal is already blanked, so there a conditional
    with literal operands is read like any other; the quote refusal is
    defence in depth for raw text.
    """
    parts, start, nesting, pending = [], 0, [], 0
    quoted = "'" in text or '"' in text
    for position, character in enumerate(text):
        if character in "([{":
            nesting.append({"(": ")", "[": "]", "{": "}"}[character])
            if len(nesting) > 8:
                raise SemanticError("callback declaration nesting exceeds bound")
        elif character in ")]}":
            if not nesting or nesting.pop() != character:
                raise SemanticError("unbalanced parameter declaration")
        elif character == "?" and not nesting:
            if quoted:
                raise SemanticError("an outer conditional operator beside a literal in a parameter or "
                                    "argument list")
            pending += 1
        elif character == ":" and not nesting:
            if not pending:
                raise SemanticError("an outer `:` without its `?` in a parameter or argument list")
            pending -= 1
        elif character == "," and not nesting and not pending:
            parts.append(text[start:position].strip())
            start = position + 1
    parts.append(text[start:].strip())
    if nesting or pending or any(not part or part[0] in "?:" or part[-1] in "?:" for part in parts):
        raise SemanticError("malformed parameter declaration")
    return parts


def callback_declaration(declaration):
    """One direct function-pointer declarator, with an optional parameter name.

    Callback argument types are syntax only: they supply no callee effect or
    register-preservation facts. Arrays, pointer-to-pointer declarators and
    variable/old-style callback argument lists are outside this bounded reader.
    """
    matched = re.fullmatch(
        r"([^()]+?)\s*\(\s*\*\s*((?:(?:const|volatile)\s+)*)"
        r"([A-Za-z_]\w*)?\s*\)\s*\((.*)\)", declaration.strip(), re.S)
    if not matched:
        return None
    result, _, name, parameters = matched.groups()
    if (result.strip() != "void" and argument_words(result) is None and
            not re.fullmatch(r"double|(?:unsigned\s+|signed\s+)?long\s+long", result.strip())):
        return None
    if not parameters.strip() or "..." in parameters:
        return None
    if parameters.strip() != "void":
        for parameter in parameter_parts(parameters):
            # Multiword numeric callback arguments do not change the outer
            # pointer's ABI width, but their declarations must still be readable.
            if argument_words(parameter) is None and not re.fullmatch(
                    r"(?:double|(?:unsigned\s+|signed\s+)?long\s+long)"
                    r"(?:\s+[A-Za-z_]\w*)?", parameter):
                return None
    return name or ""


def argument_words(declaration, callback_types=(), scalars=None):
    """One outer ABI word, or None; callback signatures are never ABI summaries.

    scalars, if given, are the typedef names verified as one-word scalars
    (verified_scalars); any other non-keyword SCALAR_TYPES name is refused,
    since the translation unit may typedef it wider.
    """
    declaration = declaration.strip()
    if re.search(r"[^A-Za-z_0-9\s*(),]", declaration):
        return None
    if "(" in declaration or ")" in declaration:
        return 1 if callback_declaration(declaration) is not None else None
    tokens = [t for t in re.findall(r"[A-Za-z_]\w*|\*|\S", declaration)
              if t not in QUALIFIERS]
    if "*" in tokens:
        first = tokens.index("*")
        base, pointer = tokens[:first], tokens[first:]
        if pointer and pointer[-1] != "*":
            if not re.fullmatch(r"[A-Za-z_]\w*", pointer[-1]):
                return None
            pointer = pointer[:-1]
        base_ok = (len(base) == 1 and re.fullmatch(r"[A-Za-z_]\w*", base[0]) or
                   len(base) == 2 and base[0] in ("struct", "union", "enum") and
                   re.fullmatch(r"[A-Za-z_]\w*", base[1]) or
                   base and all(t in SCALAR_TYPES for t in base))
        return 1 if base_ok and pointer and all(t == "*" for t in pointer) else None
    names = [t for t in tokens if re.fullmatch(r"[A-Za-z_]\w*", t)]
    if tokens != names:
        return None
    if names and names[0] in callback_types:
        return 1 if len(names) <= 2 else None
    if any(t in ("void", "double", "struct", "union", "enum", "typedef") for t in names):
        return None
    types = names[:-1] if names and names[-1] not in SCALAR_TYPES else names
    if not types or any(t not in SCALAR_TYPES for t in types) or types.count("long") > 1:
        return None
    if scalars is not None and any(t not in INTEGER_WORDS | {"float"} | set(scalars) for t in types):
        return None
    return 1


def callback_typedefs(scope):
    """{name: index among scope.split(";")} of the unique direct function-pointer
    typedefs; no typedef-chain inference. A declaration may rely only on one
    declared at an earlier index (declared_before)."""
    candidates, where = {}, {}
    for index, declaration in enumerate(scope.split(";")):
        if not re.match(r"\s*typedef\b", declaration):
            continue
        body = re.sub(r"^\s*typedef\s+", "", declaration)
        try:
            name = callback_declaration(body)
        except SemanticError:
            continue        # unreadable: never a callback type, so its uses fail closed
        if name:
            candidates[name] = candidates.get(name, 0) + 1
            where[name] = index
    # Any other typedef mentioning the candidate makes its meaning ambiguous.
    return {name: where[name] for name, count in candidates.items() if count == 1 and
            sum(bool(re.search(r"\b" + re.escape(name) + r"\b", declaration))
                for declaration in scope.split(";")
                if re.match(r"\s*typedef\b", declaration)) == 1}


def compiler_memcpy(names, signatures, preprocessed):
    """kit#410: is the real compile's `bl memcpy` agbcc's own block move?

    A `bl memcpy` in agbcc's output comes from one of two places.  One is the identifier `memcpy`
    in the preprocessed unit: a declaration, a definition, a call, `__builtin_memcpy`, an attribute
    or a pragma (translation_unit refuses an asm label).  The other is agbcc itself (gcc 2.9's
    expr.c), which copies a value it cannot move by pieces with a call to the external `memcpy` from
    three places: emit_block_move, which every block copy reaches (a struct assignment, an aggregate
    initialiser, a block-valued expression, and builtins agbcc expands as a block move, such as
    strcpy of a string of known length and __builtin_apply); emit_push_insn, for the stack part of a
    struct argument; and expand_assignment, for a struct result.  Each passes C's three arguments,
    destination, source and byte count, in r0-r2: agbcc's expr.c and optabs.c name memcpy
    unconditionally, with no bcopy form (its thumb.h also defines TARGET_MEM_FUNCTIONS, the macro
    stock GCC uses to choose memcpy over bcopy).  So when the preprocessed text, macros and token
    pastes expanded, never contains `memcpy` and nothing gave it an arity, every such call is the
    compiler's.  Rule T (COMPILER_COPY) fills the arity first.
    """
    return "memcpy" in names and signatures.get("memcpy", (None, None))[1] is None and \
        "memcpy" not in preprocessed


def function_signature(scope, name):
    """Read agreeing outer prototypes, counting each explicit callback as one word.

    Unknown/variable outer arity remains unknown. Unsupported declarations fail
    closed. Reading a prototype never authenticates callee behavior.
    """
    found = set()
    callback_types = callback_typedefs(scope)
    scalars = verified_scalars(scope)
    for index, declaration in enumerate(scope.split(";")):
        matched = re.search(r"\b" + re.escape(name) + r"\s*\(", declaration)
        if not matched:
            continue
        known, words_known = declared_before(callback_types, index), declared_before(scalars, index)
        prefix = declaration[:matched.start()].strip()
        rest = declaration[matched.end():].strip()
        if not rest.endswith(")") or "(" in prefix or "typedef" in prefix.split():
            raise SemanticError(f"the declaration of {name} is too complex to read its signature")
        if not prefix:
            raise SemanticError(f"the declaration of {name} has no explicit return type")
        parameters = rest[:-1].strip()
        returns = bool(prefix.split() and
                       [t for t in prefix.split() if t not in QUALIFIERS] != ["void"])
        if returns and argument_words(prefix, scalars=words_known) is None:
            raise SemanticError(f"{name} returns a value that is not one scalar or pointer word")
        if parameters == "void":
            arity = 0
        elif not parameters:
            arity = None
        else:
            parts = parameter_parts(parameters)
            if parts[-1] == "..." and len(parts) > 1:
                parts, arity = parts[:-1], None
            else:
                arity = len(parts)
            words = [argument_words(parameter, known, words_known) for parameter in parts]
            if None in words:
                raise SemanticError(f"a parameter of {name} is not one scalar or pointer word")
        found.add((returns, arity))
    if len(found) > 1:
        raise SemanticError(f"the file-scope declarations of {name} disagree")
    return found.pop() if found else (True, None)


def callback_prototype(declaration, callback_types, scalars):
    """(returns, arity) of one prototyped `R (*)(params)` of one-word arguments, or None"""
    if callback_declaration(declaration) is None:
        return None             # unprototyped `()`, variadic and unreadable types
    result, parameters = re.fullmatch(r"([^()]+?)\s*\(\s*\*[^()]*\)\s*\((.*)\)",
                                      declaration.strip(), re.S).groups()
    result = [t for t in result.split() if t not in QUALIFIERS]
    if result != ["void"] and argument_words(" ".join(result), scalars=scalars) is None:
        return None
    if parameters.strip() == "void":
        return result != ["void"], 0
    parts = parameter_parts(parameters)
    if any(argument_words(part, callback_types, scalars) != 1 for part in parts):
        return None
    return result != ["void"], len(parts)


INDEX = r"(?:0[xX][0-9A-Fa-f]+|0[0-7]*|[1-9][0-9]*)[uUlL]*"


def c_integer(text):
    """an INDEX literal read as C reads it: hex, octal after a leading 0, else decimal"""
    digits = text.rstrip("uUlL")
    if digits[:2] in ("0x", "0X"):
        return int(digits, 16)
    return int(digits, 8) if digits.startswith("0") else int(digits)


def body_uses(code, word):
    """[(offset of the use, offset of the outermost `{` holding it)] for `word` inside bodies"""
    uses, depth, outer = [], 0, 0
    position = 0
    for use in re.finditer(r"\b" + word + r"\b", code):
        for at in range(position, use.start()):
            if code[at] == "{":
                outer, depth = (at if not depth else outer), depth + 1
            elif code[at] == "}":
                depth -= 1
        position = use.start()
        if depth > 0:
            uses.append((use.start(), outer))
    return uses


def call_uses(code, word, elements, arity, original=None, element=None, bound=None):
    """None if every use of `word` inside a body is a direct call `word(...)` (or
    `word[K](...)` for an array) with exactly arity arguments; else the reason,
    with `{name}` for the object. A cast, copy, address or member use fails
    closed. original, the text before literals were blanked, has the same
    offsets: an index that was not written as digits (`['\\x02']`) is refused.
    element, the (typedef, qualifiers) of a table's elements, also admits a use
    that binds a local the way table_binding allows; bound collects the locals."""
    for start, _ in body_uses(code, word):
        before = start
        while before and code[before - 1].isspace():
            before -= 1
        if code[max(before - 1, 0):before] == "." or code[max(before - 2, 0):before] == "->":
            return "a member named {name} is used"
        if element is not None and re.match(word + r"\s*;", code[start:]):
            local, reason = table_binding(code, word, start, element, elements, arity, original)
            if reason:
                return reason
            if bound is not None:
                bound.add(local)
            continue
        reason = direct_call(code, word, start, elements, arity, original)
        if reason:
            return reason
    return None


def direct_call(code, word, start, elements, arity, original):
    """None when the use of `word` at start is a direct call `word(...)` (or `word[K](...)` with a
    literal K inside the array) with exactly arity arguments, else the reason (with `{name}`)"""
    call = re.match(word + (r"\s*\[\s*(" + INDEX + r")\s*\]" if elements is not None else "()") +
                    r"\s*\(", code[start:])
    if call is None:
        return "{name} is used other than as a direct call through its declared type"
    if elements is not None and original is not None and not original[start + call.start(1)].isdigit():
        return "a call through {name} has an index that is not written as digits"
    if elements and c_integer(call[1]) >= elements:
        return "a call through {name} indexes outside the array"
    first, level = start + call.end(), 1
    for end in range(first, len(code)):
        level += {"(": 1, ")": -1}.get(code[end], 0)
        if not level:
            break
    else:
        return "a call through {name} is unterminated"
    arguments = code[first:end].strip()
    try:
        count = len(parameter_parts(arguments)) if arguments else 0
    except SemanticError:
        return "the arguments of a call through {name} cannot be read"
    if count != arity:
        return f"a call through {{name}} passes {count} arguments to its {arity}-argument prototype"
    return None


def opens_block(code, brace):
    """does the `{` at brace open a function body or a compound statement?  Not a struct, union or enum
    body (after its keyword, its tag or an `__attribute__`), an initialiser or a statement expression."""
    text = code[:brace].rstrip()
    if not text:
        return False
    if text[-1] in ";{}:" or re.search(r"\b(?:else|do)$", text):
        return True
    if text[-1] != ")":
        return False
    depth = 0
    for position in range(len(text) - 1, -1, -1):
        depth += {")": 1, "(": -1}.get(text[position], 0)
        if not depth:
            break
    before = text[:position].rstrip()
    return bool(re.search(r"\b[A-Za-z_]\w*$", before)) and not re.search(r"\b__attribute(?:__)?$", before)


def table_binding(code, word, start, element, elements, arity, original):
    """(local, None) when the use of the table `word` at start is `L = word;` that binds a local L the
    way 08140310's `const BufferCopier08140310 *copy = data_0836D4BC; copy[0](...)` does, else
    (None, reason with `{name}`).  Every occurrence of L must lie inside a body and be one of:
    - its declaration `const T *L;` or `const T *L = word;`, starting a statement, with T the typedef
      of word's elements and exactly their qualifiers (element), one declarator, no qualifier on the
      pointer itself;
    - an assignment statement `L = word;`;
    - a direct call `L[K](...)` with a literal K inside the array and exactly arity arguments, as
      word's own calls must be (direct_call).
    So L holds word wherever it is called through.  Nothing else (an address, an increment, a
    comparison, an argument, a cast, a parameter or global of that name, a struct or union member of
    that name, used or only declared, anywhere in the unit) is admitted, and the executor still proves
    every call's target is a word loaded from word."""
    typedef, qualifiers = element
    head = re.search(r"\b([A-Za-z_]\w*)\s*=\s*$", code[:start])
    if head is None:
        return None, "{name} is used other than as a direct call through its declared type"
    local = head[1]
    name = re.escape(local)
    uses = body_uses(code, name)
    if len(re.findall(r"\b" + name + r"\b", code)) != len(uses):
        return None, f"{{name}} is bound to `{local}`, which is also named outside a body"
    pointee = r"[;{}]\s*((?:(?:const|volatile)\s+)*)" + re.escape(typedef) + \
        r"((?:\s+(?:const|volatile))*)\s*\*\s*$"
    declarations = 0
    for at, outer in uses:
        if re.search(r"(?:\.|->)\s*$", code[:at]):
            return None, f"{{name}} is bound to `{local}`, and a member of that name is used"
        if not re.search(r"\)\s*$", code[:outer]) or not opens_block(code, outer):
            # body_uses counts every brace, a file-scope struct's or initialiser's too
            return None, f"{{name}} is bound to `{local}`, which is also named outside a function body"
        depth, inner = 0, outer
        for position in range(at - 1, outer - 1, -1):
            if code[position] == "}":
                depth += 1
            elif code[position] == "{":
                if not depth:
                    inner = position
                    break
                depth -= 1
        if not opens_block(code, inner):
            return None, (f"{{name}} is bound to `{local}`, which is also named inside a struct, union, enum or "
                          "initialiser")
        rest = code[at + len(local):]
        declaration = re.search(pointee, code[:at])
        if declaration and re.match(r"\s*(?:=\s*" + word + r"\s*)?;", rest):
            if frozenset(re.findall(r"\b(?:const|volatile)\b", declaration[1] + declaration[2])) != qualifiers:
                return None, f"`{local}`, bound to {{name}}, does not point to {{name}}'s element type"
            declarations += 1
        elif re.search(r"[;{}]\s*$", code[:at]) and re.match(r"\s*=\s*" + word + r"\s*;", rest):
            continue
        else:
            reason = direct_call(code, name, at, elements, arity, original)
            if reason:
                return None, (f"{{name}} is bound to `{local}`, which is used other than as its declaration, "
                              f"an assignment of {{name}} or a direct call ({reason.format(name=local)})")
    if not declarations:
        return None, f"{{name}} is bound to `{local}`, which is not declared as a pointer to its element type"
    return local, None


def named_callee_uses(code, scope, name, arity):
    """Refuse a named callee whose prototype the call site may not see.

    function_signature reads the file-scope declarations of `name`, but the
    compiler types a call by the declaration in scope at that call: a block
    `extern` redeclaration, an implicit declaration before a later prototype,
    or a cast to an unprototyped type can each differ. So every use of `name`
    inside a body must be `name(` with exactly the declared argument count
    (call_uses), and the earliest file-scope declaration must be at or before
    the fragment of the body holding the use (a function's own header
    precedes its body). Offsets of the fragments are those of file_scope.
    """
    reason = call_uses(code, re.escape(name), None, arity)
    if reason:
        raise SemanticError(reason.format(name=name))
    earliest = next((index for index, declaration in enumerate(scope.split(";"))
                     if re.search(r"\b" + re.escape(name) + r"\s*\(", declaration)), None)
    for _, outer in body_uses(code, re.escape(name)):
        if earliest is None or earliest > file_scope(code[:outer]).count(";"):
            raise SemanticError(f"{name} is called before its file-scope prototype")


def indirect_signature(code, scope, name, original=None, bound=None):
    """(returns, arity, elements) of calls through the file-scope pointer object `name`.

    elements is None for one pointer, else the array length (0 if unsized).
    The type is the object's declared function-pointer type, read only from
    a unique direct typedef or a direct `R (*name[N])(params)` declarator;
    every declaration must agree. It is the type at each call site only
    because every use of `name` inside a body must be a direct call
    `name(...)` or `name[K](...)` with a literal K and exactly arity
    arguments: a cast, copy, address or member use fails closed. A
    parameter of callback-typedef type in the pointer's own prototype is
    refused (callback_declaration reads it without callback types). Returns
    the reason as a string when the object cannot be typed that way.  A
    table typed through a typedef may also be bound to locals that are
    called only by index (table_binding); bound collects their names.
    """
    callback_types = callback_typedefs(scope)
    scalars = verified_scalars(scope)
    found, elements_typed = set(), set()
    word = re.escape(name)
    # `[]` exactly; a blanked literal (`['a']`) reads `[0  ]`, a zero size, refused below
    dimension = r"(\[\s*(" + INDEX + r")\s*\]|\[\])?"
    fragments = scope.split(";")
    for index, declaration in enumerate(fragments):
        if not re.search(r"\b" + word + r"\b", declaration):
            continue
        text = re.sub(r"\s+", " ", declaration).strip()
        prototype = None
        typed = re.fullmatch(r"(?:(?:extern|const|volatile) )*([A-Za-z_]\w*) (?:(?:const|volatile) )*" +
                             word + r" ?" + dimension, text)
        if typed and typed[1] in declared_before(callback_types, index):
            # callback_typedefs counted exactly one readable typedef of the name;
            # its own parameters may rely only on what precedes it
            at = callback_types[typed[1]]
            prototype = callback_prototype(re.sub(r"^\s*typedef\s+", "", fragments[at]),
                                           declared_before(callback_types, at),
                                           declared_before(scalars, at))
            array = typed[2]
            elements_typed.add((typed[1], frozenset(re.findall(r"\b(?:const|volatile)\b", text))))
        else:
            direct = re.fullmatch(r"(?:extern )?([^()]+?) ?\( ?\* ?(?:(?:const|volatile) )*" + word +
                                  r" ?" + dimension + r" ?\) ?\((.*)\)", text)
            if direct:
                prototype = callback_prototype(f"{direct[1]} (*)({direct[4]})",
                                               declared_before(callback_types, index),
                                               declared_before(scalars, index))
                typed = direct
            array = direct and direct[2]
            elements_typed.add(None)
        if prototype is None:
            return f"the declaration of {name} is not a prototyped function pointer of one-word arguments"
        if array and typed[3] and not c_integer(typed[3]):
            # `[0]` is not C; a blanked literal (`['a']`) reads as one
            return f"the declaration of {name} has a zero or unreadable array size"
        found.add(prototype + ((c_integer(typed[3]) if typed[3] else 0) if array else None,))
    if not found:
        return f"{name} has no file-scope declaration"
    if len({entry[:2] + (entry[2] is None,) for entry in found}) != 1 or \
            len({entry[2] for entry in found} - {None, 0}) > 1:
        return f"the file-scope declarations of {name} disagree"
    returns, arity, elements = max(found, key=lambda entry: entry[2] or 0)
    element = next(iter(elements_typed)) if len(elements_typed) == 1 and elements is not None else None
    reason = call_uses(code, word, elements, arity, original, element, bound)
    if reason:
        return reason.format(name=name)
    return returns, arity, elements


# ---------------------------------------------------------------- expressions

def contains(expression, atom):
    """does atom occur anywhere in expression, including linear terms?"""
    if expression == atom:
        return True
    if not isinstance(expression, tuple):
        return False
    if expression[0] == "lin":
        return any(contains(term, atom) for term, _ in expression[2])
    return any(contains(part, atom) for part in expression[1:])


def carries(value, atom):
    """does value compute with atom as an address?  A load's value is the
    memory's content, not its address, so loads are not searched."""
    if value == atom:
        return True
    if not isinstance(value, tuple) or value[0] == "load":
        return False
    if value[0] == "lin":
        return any(carries(term, atom) for term, _ in value[2])
    return any(carries(part, atom) for part in value[1:])


def linear(expression):
    """(constant, {term: coefficient}) of an expression"""
    if isinstance(expression, int):
        return expression & MASK, {}
    if expression[0] == "lin":
        return expression[1], dict(expression[2])
    return 0, {expression: 1}


def make_linear(constant, terms):
    terms = {term: coefficient & MASK for term, coefficient in terms.items() if coefficient & MASK}
    constant &= MASK
    if not terms:
        return constant
    if constant == 0 and len(terms) == 1 and next(iter(terms.values())) == 1:
        return next(iter(terms))
    return ("lin", constant, tuple(sorted(terms.items(), key=repr)))


def add(a, b, sign=1):
    ca, ta = linear(a)
    cb, tb = linear(b)
    for term, coefficient in tb.items():
        ta[term] = ta.get(term, 0) + sign * coefficient
    return make_linear(ca + sign * cb, ta)


def scale(a, factor):
    constant, terms = linear(a)
    return make_linear(constant * factor, {term: c * factor for term, c in terms.items()})


def operation(name, a, b):
    if isinstance(a, int) and isinstance(b, int):
        return {"and": a & b, "orr": a | b, "eor": a ^ b, "mul": a * b}[name] & MASK
    if name == "mul":
        if isinstance(a, int) or isinstance(b, int):
            return scale(b, a) if isinstance(a, int) else scale(a, b)
    elif isinstance(b, int) or isinstance(a, int):
        constant, other = (a, b) if isinstance(a, int) else (b, a)
        if name == "and" and constant == 0:
            return 0
        if (name == "and" and constant == MASK) or (name in ("orr", "eor") and constant == 0):
            return other
        if name == "and" and is_zero_extended(other, constant):
            return other
    elif a == b:
        return 0 if name == "eor" else a
    return (name,) + tuple(sorted((a, b), key=repr))


def is_zero_extended(value, mask):
    widths = {0xFF: 8, 0xFFFF: 16}
    if mask not in widths or not isinstance(value, tuple):
        return False
    if value[0] == "load" and value[1] * 8 <= widths[mask]:
        return True
    return value[0] == "trunc" and value[1] <= widths[mask]


# kit#375, rule N: the byte narrowing `lsl #24; lsr #24` of an affine value
NARROWING_SHIFT = 24


def shift(name, value, amount):
    if not isinstance(amount, int):
        return (name, value, amount)
    amount &= 0xFF
    if amount == 0:
        return value
    if isinstance(value, int):
        if name == "lsl":
            return (value << amount) & MASK if amount < 32 else 0
        if name == "lsr":
            return value >> amount if amount < 32 else 0
        if name == "asr":
            signed = value - (1 << 32) if value & 0x80000000 else value
            return (signed >> min(amount, 31)) & MASK
        amount %= 32
        return ((value >> amount) | (value << (32 - amount))) & MASK
    if name == "lsl":
        return scale(value, 1 << amount) if amount < 32 else 0
    if name == "lsr" and amount == NARROWING_SHIFT:
        # kit#375, rule N: if A = 2**24 * B mod 2**32 for an affine B (the constant
        # and every coefficient divisible by 2**24), then A >> 24 = B mod 2**8,
        # exactly: no carry or remainder is assumed away.  agbcc narrows a byte
        # either way (`sub r0, #1` and a byte store, or `lsl #24; lsr #24`), so the
        # two print alike.  Only this shift: any other, or a remainder, stays opaque.
        constant, terms = linear(value)
        divisor = 1 << amount
        if terms and not constant % divisor and not any(c % divisor for c in terms.values()):
            return truncate(make_linear(constant // divisor, {term: c // divisor for term, c in terms.items()}),
                            32 - amount)
    return (name, value, amount)


def truncate(value, bits):
    if bits == 32:
        return value
    mask = (1 << bits) - 1
    if isinstance(value, int):
        return value & mask
    if is_zero_extended(value, mask):
        return value
    if value[0] == "trunc" and value[1] >= bits:
        return truncate(value[2], bits)
    if value[0] in ("lsr", "asr") and isinstance(value[2], int):
        amount = value[2]
        if 0 < amount < 32 and bits <= 32 - amount:
            # For A = 2**k * B with k <= s, low n bits of
            # (A mod 2**32) >> s equal those of B >> (s-k) when n <= 32-s.
            # Overflow and arithmetic sign fill lie above those observed
            # bits. Divide every affine term exactly by the same power of
            # two, so no discarded remainder or carry is assumed away.
            constant, terms = linear(value[1])
            divisor = 1 << amount
            while divisor > 1 and (constant % divisor or
                                   any(c % divisor for c in terms.values())):
                divisor >>= 1
            if divisor > 1:
                quotient = make_linear(constant // divisor,
                                       {term: c // divisor for term, c in terms.items()})
                remaining = amount - (divisor.bit_length() - 1)
                return truncate(shift("lsr", quotient, remaining), bits)
    if value[0] == "lin":
        # Addition and constant scaling preserve congruence modulo 2**bits.
        # A narrower inner truncation or a shift remains an opaque term.
        constant, terms = linear(value)
        normalized = {}
        for term, coefficient in terms.items():
            reduced = truncate(term, bits)
            if isinstance(reduced, tuple) and reduced[0] == "trunc" and reduced[1] == bits:
                reduced = reduced[2]
            inner, parts = linear(reduced)
            constant += coefficient * inner
            for atom, factor in parts.items():
                normalized[atom] = normalized.get(atom, 0) + coefficient * factor
        value = make_linear(constant & mask,
                            {term: coefficient & mask for term, coefficient in normalized.items()})
        if isinstance(value, int):
            return value
    return ("trunc", bits, value)


def stored_bytes(width, value):
    """the bytes a store of width bytes writes, lowest address first (as escape() splits them)"""
    if width == 1:
        return (value,)
    if isinstance(value, int):
        return tuple((value >> (8 * byte)) & 0xFF for byte in range(width))
    return tuple(("byte", byte, value) for byte in range(width))


def sign_extend(value, bits):
    if isinstance(value, int):
        value &= (1 << bits) - 1
        return (value - (1 << bits)) & MASK if value >> (bits - 1) else value
    return ("sext", bits, value)


def show(value):
    if isinstance(value, int):
        return hex(value)
    if value == SP:
        return "sp"
    if value[0] == "sym":
        return value[1]
    if value[0] == "lin":
        parts = [show(term) if coefficient == 1 else f"{show(term)}*{hex(coefficient)}"
                 for term, coefficient in value[2]]
        return "(" + " + ".join(parts + ([hex(value[1])] if value[1] else [])) + ")"
    return value[0] + "(" + ", ".join(show(part) if isinstance(part, (int, tuple)) else str(part)
                                      for part in value[1:]) + ")"


# ---------------------------------------------------------------- assembly

def split_operands(text):
    parts, depth, current = [], 0, ""
    for character in text:
        if character in "[{":
            depth += 1
        elif character in "]}":
            depth -= 1
        if character == "," and depth == 0:
            parts.append(current.strip())
            current = ""
        else:
            current += character
    if current.strip():
        parts.append(current.strip())
    return parts


# A pc-relative literal operand `.Lp` or `.Lp+k`.  k is decimal without a
# leading zero: GAS reads `.Lp+020` as octal 16, so a decimal reading of it
# would load a different word than the assembled `ldr` does.
POOL_OPERAND = re.compile(r"(\.L\w+)(?:\s*\+\s*(0|[1-9][0-9]*))?")


# A line of literal words: `.word` holds one, as agbcc writes it; `.long` one or more,
# comma-separated (agbcc writes a double constant as `.long high, low`).  Both are 32-bit words.
LITERAL_DATA = re.compile(r"\.(word|long)\b(.*)")


def literal_words(directive, text):
    return [parse_word(text)] if directive == "word" else [parse_word(value) for value in text.split(",")]


def falls_through(mnemonic, operands, far):
    """Whether execution can go on from this instruction to the next line.

    `bx`, `mov pc` and `add pc` are barriers only because the executor admits no other computed jump: it takes a
    `bx` or `mov pc` only as a return to the entry lr or as agbcc's guarded table dispatch, and refuses `add pc`."""
    if far or mnemonic in ("b", "bx"):
        return False
    if mnemonic == "pop" and operands and re.search(r"\bpc\b", operands[0].lower()):
        return False
    return not (mnemonic in ("mov", "add") and operands and operands[0].lower() == "pc")


def parse_word(text):
    text = text.strip()
    if re.fullmatch(r"-?(?:0[xX][0-9A-Fa-f]+|[0-9]+)", text):
        return int(text, 0) & MASK
    found = re.fullmatch(r"([A-Za-z_.$][\w.$]*)\s*(?:([+-])\s*(0[xX][0-9A-Fa-f]+|[0-9]+))?", text)
    if found is None:
        raise SemanticError(f"unsupported literal word `{text}`")
    if found[1].startswith(".L"):
        # a local label with an offset is not that label: keep the offset, so
        # nothing (jump tables in particular) mistakes `.L5+4` for `.L5`
        return ("code", found[1]) if not found[3] else ("code", found[1], found[2] + found[3])
    offset = int(found[3], 0) * (-1 if found[2] == "-" else 1) if found[3] else 0
    return make_linear(offset, {("sym", found[1]): 1})


class Labels(dict):
    """label -> index of the next instruction, for every label of a function.

    That index is where the label is only when an instruction follows it
    directly (other labels aside): `code` holds those labels.  A label in
    front of a literal word, or of a directive, names data or padding that
    the instruction stream does not hold.  `aligned` holds the labels of
    literal words known to start on a word boundary: nothing but labels and
    literal words since an `.align 2, 0`.  GAS does not align `.word`.  `far`
    holds the indices of agbcc's far jumps: a `bl` to a label, which agbcc
    emits for a branch beyond the reach of `b` and marks `@ far jump`."""

    def __init__(self):
        super().__init__()
        self.code, self.aligned, self.far = set(), set(), set()


def parse_assembly(text):
    """({function name: (instructions, labels, pools)}, lines outside functions)

    instructions are (mnemonic, operands, text); labels (Labels) map a label
    to the index of the next instruction; pools map a label to the literal
    words (`.word`, `.long`) from it to the next instruction or directive.

    Literal data and alignment padding are never executed: the parser drops
    them from the instruction stream, so each must start where no instruction
    falls through, after an unconditional `b`, a `bx`, a `pop` of PC, a write
    of PC or a far jump.  Either at the entry, or after any other instruction
    (labels aside), refuses.
    """
    functions, outside, current, thumb_func, name = {}, [], None, False, None
    for raw in text.splitlines():
        line, _, comment = raw.partition("@")
        line = line.strip()
        if not line:
            continue
        if re.match(r"\.(?:code\s+32|arm)\b", line):
            raise SemanticError("ARM-mode code is not modelled")
        label = re.fullmatch(r"([A-Za-z_.$][\w.$]*):", line)
        if current is None:
            if label and thumb_func:
                if label[1] in functions:
                    raise SemanticError(f"function {label[1]} is defined twice")
                name, thumb_func, pending, owners, aligned = label[1], False, [], [], False
                falls = True                    # execution starts at the entry
                current = functions[name] = ([], Labels(), {})
                continue
            if line == ".thumb_func":
                thumb_func = True
            outside.append(re.sub(r"\s+", " ", line))
            continue
        instructions, labels, pools = current
        if re.match(r"\.size\s+" + re.escape(name) + r"\s*,", line):
            current = None
            outside.append(re.sub(r"\s+", " ", line))
            continue
        if label:
            pending.append(label[1])
            labels[label[1]] = len(instructions)
            continue
        data = LITERAL_DATA.match(line)
        if data:
            if falls:
                raise SemanticError(f"literal data in the executable path: `{line}`")
            for owner in pending:
                pools[owner] = []
                if aligned:
                    labels.aligned.add(owner)
            owners, pending = owners + pending, []
            if not owners:
                raise SemanticError("literal word without a label")
            for word in literal_words(data[1], data[2]):
                for owner in owners:
                    pools[owner].append(word)
            continue
        aligned = re.fullmatch(r"\.align\s+2\s*,\s*0", line) is not None
        if line.startswith("."):
            pending, owners = [], []
            if falls:
                # GAS pads with zero halfwords (`lsl r0, r0, #0`), which run where the model resumes
                # past them: padding, like data, only where no instruction falls through (kit#501).
                raise SemanticError(f"alignment or another directive in the executable path: `{line}`")
            if not re.match(r"\.(?:align|pool|ltorg)\b", line):
                raise SemanticError(f"unsupported directive inside a function: `{line}`")
            continue
        labels.code.update(pending)
        pending, owners = [], []
        mnemonic, _, operands = re.sub(r"\s+", " ", line).partition(" ")
        far = mnemonic.lower() == "bl" and comment.strip() == "far jump"
        falls = falls_through(mnemonic.lower(), split_operands(operands), far)
        if far:
            labels.far.add(len(instructions))
        instructions.append((mnemonic.lower(), split_operands(operands), line))
    if current is not None:
        raise SemanticError("unterminated function in the compiler output")
    return functions, outside


# ---------------------------------------------------------------- execution

class NeedDecision(Exception):
    """the path needs one more decision; options are its possible values:
    taken or not for a branch, the case of a jump table (Executor.jump_table)"""

    def __init__(self, options=(False, True)):
        super().__init__()
        self.options = tuple(options)


class Record:
    """one executed instruction, for the dataflow rules"""

    def __init__(self, index, text, kind="alu", reads=(), writes=(), **fields):
        self.index, self.text, self.kind = index, text, kind
        self.reads, self.writes = set(reads), set(writes)
        self.address = self.width = self.value_register = None
        self.signed = self.forwarded = self.copy = self.constant = self.self_assignment = False
        self.immediate = False
        self.unconditional = False
        self.affine_source = None
        self.alu_sources, self.alu_operation = (), None
        self.flags_written = False
        self.guarded, self.derived = set(), None
        self.conditional_interface = None
        self.local_fill_premise = None
        self.indirect = None
        # branch_constants: (K, cmp record, branch record, taken) when the stored register is one the
        # branch after `cmp rN, #K` proved equal to K on this path
        self.branch_constant = None
        self.__dict__.update(fields)


_EXECUTOR_LOAD_KEY = object()


class LoadProvenance:
    """Immutable executor snapshot, reconstructed during every native replay.

    Compact captures bind load time and the version computed by the unchanged
    conservative may-alias memory scan. Full histories are not copied.
    They are in-process producer evidence, never trusted serialized input.
    """
    __slots__ = ('trace', 'records', 'record_snapshot', 'captures', 'decisions', 'conditions')

    def __init__(self, path, captures, *, _producer=None):
        if _producer is not _EXECUTOR_LOAD_KEY:
            raise SemanticError('load provenance requires fresh executor producer')
        for name, value in dict(trace=tuple(path.trace), records=tuple(path.records),
                record_snapshot=repr([r.__dict__ for r in path.records]),
                captures=tuple(captures), decisions=tuple(path.decisions),
                conditions=tuple(path.conditions)).items():
            object.__setattr__(self, name, value)

    def __setattr__(self, name, value):
        raise AttributeError('immutable executor load provenance')

    def __deepcopy__(self, memo):
        # Copying a Path does not authenticate the copied instruction records.
        return self

    def validate(self, path):
        origin = getattr(path, '_trace_origin', 0)
        positions = {id(row): i for i, row in enumerate(self.records)}
        selected = [positions.get(id(row), -1) for row in path.records]
        if (type(origin) is not int or origin < 0 or
                tuple(path.trace) != self.trace[origin:] or
                tuple(path.decisions) != self.decisions or tuple(path.conditions) != self.conditions or
                repr([r.__dict__ for r in self.records]) != self.record_snapshot or
                any(i < 0 for i in selected) or selected != sorted(set(selected))):
            raise SemanticError('stale or foreign executor load provenance')
        return origin


class Path:
    def __init__(self, decisions, conditions, trace, records):
        self.decisions, self.conditions = decisions, conditions
        self.trace, self.records = trace, records


def register(operand):
    operand = REGISTER_ALIASES.get(operand.lower(), operand.lower())
    if re.fullmatch(r"r(?:[0-9]|1[0-2])|sp|lr|pc", operand):
        return operand
    return None


def immediate(operand):
    found = re.fullmatch(r"#\s*(-?(?:0[xX][0-9A-Fa-f]+|[0-9]+))", operand.strip())
    return int(found[1], 0) & MASK if found else None


def register_list(operand):
    found = re.fullmatch(r"\{([^{}]*)\}", operand.strip())
    if found is None:
        raise SemanticError(f"unsupported register list `{operand}`")
    names = []
    for part in found[1].split(","):
        part = part.strip()
        bounds = re.fullmatch(r"r([0-7])\s*-\s*r([0-7])", part)
        if bounds:
            names += [f"r{n}" for n in range(int(bounds[1]), int(bounds[2]) + 1)]
        elif register(part):
            names.append(register(part))
        else:
            raise SemanticError(f"unsupported register list `{operand}`")
    order = [f"r{n}" for n in range(13)] + ["sp", "lr", "pc"]
    return sorted(set(names), key=order.index)


def is_stack(address):
    return set(linear(address)[1]) == {SP} and linear(address)[1][SP] == 1


def global_symbol(address):
    terms = linear(address)[1]
    if len(terms) == 1:
        (term, coefficient), = terms.items()
        if coefficient == 1 and isinstance(term, tuple) and term[0] == "sym":
            return term[1]
    return None


def signed32(value):
    return value - (1 << 32) if value & 0x80000000 else value


def evaluate(code, flags):
    """True/False when the flags decide the condition, else None"""
    kind, n, z, c, v = flags[0], None, None, None, None
    if kind == "cmp" and flags[1] == flags[2]:
        n, z, c, v = False, True, True, False
    elif kind in ("cmp", "cmn") and isinstance(flags[1], int) and isinstance(flags[2], int):
        a, b = flags[1], flags[2]
        if kind == "cmp":
            result = (a - b) & MASK
            c, v = a >= b, bool(((a ^ b) & (a ^ result)) >> 31)
        else:
            result = (a + b) & MASK
            c, v = a + b > MASK, bool((~(a ^ b) & (a ^ result) & MASK) >> 31)
        n, z = bool(result >> 31), result == 0
    elif kind == "nz" and isinstance(flags[1], int):
        n, z = bool(flags[1] >> 31), flags[1] == 0
    else:
        return None

    def negate(value):
        return None if value is None else not value

    def both(a, b):
        return None if a is None or b is None else a and b

    table = {"eq": z, "ne": negate(z), "mi": n, "pl": negate(n), "cs": c, "hs": c,
             "cc": negate(c), "lo": negate(c), "vs": v, "vc": negate(v),
             "hi": both(c, negate(z)), "ls": negate(both(c, negate(z))),
             "ge": None if v is None else n == v, "lt": None if v is None else n != v,
             "gt": None if v is None else both(negate(z), n == v),
             "le": None if v is None else negate(both(negate(z), n == v))}
    return table.get(code)


class NarrowSpillReloads:
    """kit#582: a byte or halfword reload of the low bytes of a word spill, as one policy.

    agbcc keeps a narrow local zero-extended in a word register (thumb.h
    PROMOTE_MODE), so reload spills the whole word; a halfword or byte use
    reads only the low bytes back (080200C8: `str r0, [sp]` ... `mov r1, sp;
    ldrh r0, [r1]`).  enabled = False refuses every such reload as a partial
    overlap, as before; record() lists each reload, per compile, where a
    verdict used one."""

    enabled = True


NARROW_SPILL_RELOADS = NarrowSpillReloads()


class KeptMemberStores:
    """kit#165: the last fallback pass of the check, as one policy (kept-member-stores-v1).

    match.py runs it only where every other route refused: the check, the
    escaped-local extents retry and identical-compile-v1 (never under the CpuSet
    selectors), so no unit any of them admits reaches it and no record of
    theirs changes.  escaped_local_extents.kept_retry runs the escaped-local
    extents check once more, on fresh frame models, with KEPT_PASS set, which
    turns on two rules there and nowhere else:

    * kept member stores (kept_member_stores, Executor.store and load): a store
      to exactly a pinned member that a later store of exactly that member
      overwrites gets no trace event in the real compile, where the qualifier
      keeps it and the stripped compile drops it as dead (0x08137CC4 stores the
      window members twice).  Only for a pinned object that the data symbol map
      places in ordinary RAM (KeptPass.ordinary).  Between the two stores there
      is no call and no event but stores, each to other bytes; a load there
      reads other bytes too, or is an exact re-read of the member (the
      overwriting store's own read-modify-write load is one); and an access
      through another data symbol must be placed in ordinary RAM outside that
      object (KeptPass.outside);
    * BIOS frame arguments (Executor.bios_frame_arguments): a frame address
      handed to an exact BIOS wrapper in one of its GBATEK address inputs
      (BIOS_ADDRESS_ARGUMENTS) is compared by the escaped local it lies in, not
      by its distance from the entry sp, which a spill slot only one compile has
      changes (0x08137CC4's CpuSet fill temporaries); what the call leaves in
      registers and flags then carries the raw arguments (Executor.call).

    The record of a kept store states only what the check proved (record());
    it claims no premise about who may read the member between the two stores
    and makes no claim that the two compiles behave alike there.
    enabled = False refuses every unit only this pass admits."""

    name = "kept-member-stores-v1"
    enabled = True
    # the address inputs named here are BIOS_ADDRESS_ARGUMENTS (a test keeps the two equal)
    bios_premise = ("a BIOS function called through an exact `svc #n; bx lr` wrapper uses its GBATEK address "
                    "inputs (r0 and r1 of CpuSet, CpuFastSet, BgAffineSet, ObjAffineSet, LZ77UnCompWram and "
                    "LZ77UnCompVram; r0 of SoundGetJumpList) only to address memory: handed an escaped frame "
                    "address there, it observes the bytes there, which the escape snapshot compares, not the "
                    "address's distance from the caller's entry sp")


KEPT_MEMBER_STORES = KeptMemberStores()
# a KeptPass while escaped_local_extents.kept_retry runs; unset, neither rule applies
KEPT_PASS = contextvars.ContextVar("kept_member_stores_pass", default=None)

# kit#165: ordinary RAM, [start, end): EWRAM and IWRAM, as match.py's overwritten-control-store selector
# (kit PR #119) and escaped_local_extents.RAM place an object; I/O, palette, VRAM, OAM and ROM are not
ORDINARY_RAM = ((0x02000000, 0x02040000), (0x03000000, 0x03008000))


def ordinary_ram(start, end):
    return any(low <= start and end <= high for low, high in ORDINARY_RAM)


class KeptPass:
    """kit#165: KEPT_PASS's value while kept-member-stores-v1 runs, holding the data symbol map
    (match.parse_data_symbols: name -> address) the pass places named accesses with."""

    def __init__(self, objects):
        self.objects = {name: address for name, address in dict(objects or {}).items() if type(address) is int}

    def placed(self, address, width):
        """(start, end) of an access through exactly one data symbol the map places, plus a constant,
        or None (an unknown pointer, a constant address, a frame address, a name the map lacks)"""
        symbol = global_symbol(address)
        if symbol is None or symbol not in self.objects:
            return None
        start = (self.objects[symbol] + linear(address)[0]) & MASK
        return start, start + width

    def ordinary(self, symbol, size):
        """the pinned object lies wholly in ordinary RAM: before this, no store of it is kept"""
        start = self.objects.get(symbol)
        return start is not None and ordinary_ram(start, start + size)

    def outside(self, symbol, size):
        """apart()'s test of a named access in a kept store's window: through a data symbol the map
        places wholly in ordinary RAM and outside [the pinned object's address, + size).  So an
        I/O-mapped name (a DMA register, which may start a transfer that reads the member) and a
        second name for bytes of the pinned object are never apart from a kept store."""
        pinned = self.objects.get(symbol)

        def test(address, width):
            placed = self.placed(address, width)
            return placed is not None and pinned is not None and ordinary_ram(*placed) and \
                (placed[1] <= pinned or pinned + size <= placed[0])
        return test


def apart(kept, kept_width, other, other_width, outside=None):
    """kit#165: does an access provably touch no byte of a kept store and reach nothing that could
    read it?  kept is a store of exactly one pinned member (the pinned symbol plus a constant).
    Apart are: an access with the same terms at a disjoint constant offset (other bytes of the
    pinned object); a frame slot (no object lies in the frame, as released() assumes); and an
    access outside(other, other_width) places in ordinary RAM outside the pinned object
    (KeptPass.outside).  Anything else - an unknown pointer, a constant address, a name the data
    symbol map does not place, an I/O-mapped name, another name inside the pinned object - may
    touch the member or start something that reads it."""
    constant_a, terms_a = linear(kept)
    constant_b, terms_b = linear(other)
    if terms_a == terms_b:
        distance = signed32((constant_a - constant_b) & MASK)
        return distance >= other_width or -distance >= kept_width
    if is_stack(other) or (isinstance(other, tuple) and other[:1] == ("frame",)):
        return True
    return outside is not None and outside(other, other_width)


def narrow_spill_reload(width, signed, address, stored_width, stored_address, stored, pushed):
    """kit#582: the value a sub-word load reads from the word store Executor.load's scan
    reached, or None (the load then stays a partially overlapping stack access).

    The load must be an unsigned `ldrb`/`ldrh` (width 1 or 2), and the store an
    untraced word store (the caller passes no traced one) of a fixed frame slot
    sp + k that is not a push of a callee-saved register or lr; the load reads
    exactly sp + k, offset 0.  The scan stops at the first entry that may
    write a loaded byte: a store overlapping them, a call where the slot is
    visible to callees, a store at a variable frame offset.  Reaching this
    store therefore proves the bytes still hold its value.  The GBA is
    little-endian (stored_bytes), so offset 0 holds the low 8 * width bits,
    which the load zero-extends: truncate(stored), which is exact, as a
    register copy of the stored value narrowed to the load's width would be.
    Any other offset, a straddle, a signed load, a narrower store and the
    push area keep refusing.
    """
    if not NARROW_SPILL_RELOADS.enabled or signed or width not in (1, 2) or stored_width != 4 or pushed or \
            not is_stack(address) or not is_stack(stored_address) or \
            linear(address)[0] != linear(stored_address)[0]:
        return None
    return truncate(stored, 8 * width)


class Executor:
    """symbolic execution of one agbcc Thumb function along one path"""

    # branch_constants: the per-path explorer has no joins, so a branch-proven constant lives until its
    # register is written.  Relational loop induction (InductionExecutor) merges states at its cuts and
    # joins and turns it off.
    BRANCH_CONSTANTS = True

    def __init__(self, name, function, signatures, label, layout, interfaces=None):
        self.name, self.label = name, label
        self.instructions, self.labels, self.pools = function
        self.signatures, self.interfaces = signatures, interfaces
        self.symbol, self.size, self.pinned = layout
        self.frame_model = (FRAME_MODELS.get() or {}).get((label, name))
        # kit#165 (kept_member_stores): the store ordinals this run keeps out of the trace (run() resets
        # the counters; set here too for callers that store without running)
        self.kept = frozenset()
        self.store_ordinal, self.store_events, self.store_times, self.kept_stores = 0, {}, {}, []
        self.pending_kept = {}
        # apart()'s test of a named access in a kept store's window (KeptPass.outside), in the pass only
        state = KEPT_PASS.get()
        self.outside = state.outside(self.symbol, self.size) if state is not None else None

    def frame_private(self, address, width):
        """a frame slot no escaped local reaches (escaped_local_extents)"""
        return self.frame is not None and self.escaped and self.frame.private(self, address, width)

    def check_address(self, address, width, text, multiple=False, derived=False):
        """fail closed unless an access to the object is `symbol + constant` inside it,
        the constant comes from immediates and literal words only (derived: an
        address register holds a value read back from memory), and an access
        that overlaps a pinned member is exactly that member"""
        self.whole_result_use(address, text, "used as an address")
        atom = ("sym", self.symbol)
        if not contains(address, atom):
            return
        constant, terms = linear(address)
        if multiple:
            self.fail(text, f"a multi-register transfer touches {self.symbol}")
        if derived:
            # A pinned member's offset can reach a value only through memory:
            # a store through that member of another object of the type (a
            # stack copy, `__typeof__`) read back at a fixed offset.  Such an
            # offset would follow the permutation without being the member.
            self.fail(text, f"the address of this {self.symbol} access is computed from a value "
                      "read back from memory; only immediates and literal words may build an "
                      "object offset")
        if terms != {atom: 1}:
            self.fail(text, f"the address {show(address)} combines {self.symbol} with other "
                      "terms; only constant member offsets are modelled")
        offset = signed32(constant)
        if offset < 0 or offset + width > self.size:
            self.fail(text, f"the access at {self.symbol}{offset:+#x} lies outside the object")
        for start, size in sorted(self.pinned.items()):
            if start < offset + width and offset < start + size and (start, size) != (offset, width):
                self.fail(text, f"a {width}-byte access at {self.symbol}{offset:+#x} overlaps a pinned "
                          f"byte of the {size}-byte member at {self.symbol}{start:+#x}; only an access "
                          "of exactly that member, through its name, may touch it")

    def whole_result_use(self, value, text, use):
        """kit#375, rule U: refuse a use of what a call that received the object's address returned"""
        if any(contains(value, result) for result in getattr(self, "whole_results", ())):
            self.fail(text, f"the result of a call that received the address of {self.symbol} is {use}")

    def fail(self, record_text, message):
        where = f" at `{record_text}`" if record_text else ""
        raise SemanticError(f"{self.label} compile of {self.name}: {message}{where}")

    def value(self, operand, text):
        name = register(operand)
        if name == "pc":
            self.fail(text, "pc-relative arithmetic is not modelled")
        if name and isinstance(self.regs[name], tuple) and self.regs[name][:1] == (FAR_JUMP,):
            self.fail(text, "lr is read after a far jump overwrote it")
        if name:
            return self.regs[name]
        constant = immediate(operand)
        if constant is None:
            self.fail(text, f"unsupported operand `{operand}`")
        return constant

    def target(self, operand, text):
        if operand not in self.labels:
            self.fail(text, f"branch to unknown label `{operand}`")
        if operand not in self.labels.code:
            self.fail(text, f"branch to `{operand}`, a label that no instruction follows directly")
        return self.labels[operand]

    def run(self, decisions, *, _capture_load_provenance=False):
        self.regs = {f"r{n}": (("arg", n) if n < 4 else ("entry", f"r{n}")) for n in range(13)}
        self.regs.update(sp=SP, lr=("entry", "lr"))
        self.flags = ("entry",)
        self.memory, self.trace, self.records = [], [], []
        # kit#375, rule U: the results of calls that received the object's address
        self.whole_results = set()
        self.load_captures = [] if _capture_load_provenance else None
        self.escaped, self.known, self.conditions = False, {}, []
        # branch_constants: register -> (class token, value) for registers joined by copies, register ->
        # ((K, cmp, branch, taken), value) for a branch-proven constant, and the `cmp rN, #K` just executed
        self.copies, self.proven, self.compared, self.after_compare = {}, {}, None, None
        self.frame_base = None
        self.frame = self.frame_model.state() if self.frame_model is not None else None
        # kit#165 (kept_member_stores): stores counted in execution order, the ordinal of each traced
        # store event, the trace position of each memory store entry, and the kept stores as
        # (memory index, trace position, instruction)
        self.store_ordinal, self.store_events, self.store_times, self.kept_stores = 0, {}, {}, []
        self.pending_kept = {}       # memory index -> (address, width) of a kept store not yet stored again
        # the path relied on FRAME_READ_PREMISES (frame_read, escape, load)
        self.premised = False
        # registers and flags holding a value read back from memory: any load
        # but a literal word or a word reload of a clean word store (see
        # check_address and decide)
        self.derived, self.flags_derived = set(), False
        self.load_clean = self.load_narrowed = False
        self.decisions = list(decisions)
        pc, steps = 0, 0
        while True:
            steps += 1
            if steps > MAX_STEPS:
                raise BoundExceeded(f"{self.label} compile of {self.name}: path exceeds {MAX_STEPS} "
                                    "instructions (loops with unknown exit conditions are not modelled)",
                                    self.name)
            if pc >= len(self.instructions):
                raise SemanticError(f"{self.label} compile of {self.name}: execution runs off the end")
            self.pc = pc
            result = self.step(pc, *self.instructions[pc])
            if not is_stack(self.regs["sp"]):
                # agbcc keeps sp a fixed offset from the entry sp; anything else
                # would hide where the frame (and its saved slots) lies
                self.fail(self.instructions[pc][2], "sp is set to a value that is not a fixed offset "
                          "from the entry sp")
            if result == "return":
                path = Path(list(decisions), self.conditions, self.trace, self.records)
                path.premised = self.premised
                path.store_events = self.store_events       # kit#165 (kept_member_stores)
                if self.load_captures is not None:
                    path._load_provenance = LoadProvenance(path, self.load_captures, _producer=_EXECUTOR_LOAD_KEY)
                return path
            pc = pc + 1 if result is None else result

    def decision_bound_reached(self):
        """may this path take no further unknown decision?  MAX_DECISIONS on one path; the loop
        induction's joining run counts only the decisions no opened join has absorbed"""
        return len(self.decisions) >= MAX_DECISIONS

    def decide(self, code, text):
        known = evaluate(code, self.flags)
        if known is not None and not self.flags_derived:
            return known
        # Flags computed from a value read back from memory decide nothing by
        # themselves, even when the executor knows the value: the value could
        # be a store through a pinned member of another object of the type (a
        # stack copy) read back at a fixed offset, which moves with the
        # permutation.  Such a condition is a decision instead, imposed alike
        # on every compile and compared there, so no branch can follow the
        # layout.
        # A condition and its inverse are one decision, recorded under one
        # spelling: agbcc writes `bne .LCB; b .L @long jump` for a far
        # `beq .L`, so the two compiles may test the same flags either way.
        code = {"hs": "cs", "lo": "cc"}.get(code, code)
        canonical = min(code, INVERSE[code])
        flipped = canonical != code
        condition = (canonical, self.flags)
        if condition in self.known:
            return self.known[condition] != flipped
        if len(self.conditions) >= len(self.decisions):
            if self.decision_bound_reached():
                raise BoundExceeded(f"{self.label} compile of {self.name}: more than {MAX_DECISIONS} "
                                    "unknown branch conditions on one path (loops with unknown exit "
                                    "conditions are not modelled)", self.name)
            raise NeedDecision()
        taken = self.decisions[len(self.conditions)]
        if type(taken) is not bool:
            self.fail(text, "a conditional branch where the explored compile dispatches through "
                      "a jump table")
        self.conditions.append(condition)
        self.known[condition] = taken
        return taken != flipped

    # memory ---------------------------------------------------------------

    def relation(self, a, width_a, b, width_b, private=False):
        ca, ta = linear(a)
        cb, tb = linear(b)
        if ta == tb:
            distance = signed32((ca - cb) & MASK)
            if distance == 0 and width_a == width_b:
                return "same"
            if distance >= width_b or -distance >= width_a:
                return "disjoint"
            return "overlap"
        if is_stack(a) != is_stack(b) and self.frame is not None:
            # escaped_local_extents: a variable frame offset may land anywhere in the frame but
            # the saved registers (C bounds); a pointer not computed from sp reaches no internal
            # slot.  Before an escape the saved registers are main's push area exactly (private:
            # the exact pushed word, still its push's); after one, where main keeps only that
            # exact word, every byte its push still holds (saved_area)
            stack, width, other = (a, width_a, b) if is_stack(a) else (b, width_b, a)
            if carries(other, SP):
                return "disjoint" if private or (self.escaped and self.frame.saved_area(self, stack, width)) \
                    else "overlap"
            if not self.escaped or private or self.frame_private(stack, width):
                return "disjoint"
        # An address at a variable offset from sp may still be in the frame:
        # only the push area (private) stays out of its reach, as in escape().
        elif is_stack(a) != is_stack(b) and (not self.escaped or private) and \
                (private or not (carries(a, SP) and carries(b, SP))):
            return "disjoint"
        ga, gb = global_symbol(a), global_symbol(b)
        if ga and gb and ga != gb:
            return "disjoint"
        return "overlap"

    def load(self, width, signed, address, text, probe=False):
        for kept_address, kept_width in self.pending_kept.values():
            # kit#165 (kept_member_stores): until its member is stored again, a kept store's bytes hold
            # a value the stripped compile never stores, and no event names it: only an exact re-read
            # (forwarded below, as from any store) may read them; a load through another name must be
            # placed in ordinary RAM outside the pinned object (apart, KeptPass.outside)
            if not apart(kept_address, kept_width, address, width, self.outside) and \
                    (linear(address), width) != (linear(kept_address), kept_width):
                self.fail(text, "a load may read bytes of a kept volatile member store")
        # Saved-register slots stay private even after the frame escapes:
        # the escaping pointer addresses locals, not the push area.  A slot
        # is saved while the last fixed-slot store to touch it is the push of
        # a callee-saved register or lr there and sp has not risen above it
        # since (a pop or an add to sp leaves a "release", sp_moved); once
        # released or overwritten, it is local.
        saved = False
        if is_stack(address):
            start = signed32(linear(address)[0])
            for entry in reversed(self.memory):
                if entry[0] == "release" and start < entry[1]:
                    break
                if entry[0] == "store" and is_stack(entry[2]) and \
                        start - entry[1] < signed32(linear(entry[2])[0]) < start + width:
                    saved = entry[5] and entry[2] == address
                    break
        # escaped_local_extents: after an escape an internal slot keeps the
        # pre-escape model (frame_private); there is none before an escape.
        internal = self.frame_private(address, width)
        stack = is_stack(address) and (not self.escaped or saved or internal)
        # Before an escape no trace event holds a fixed-slot local store, so a
        # frame read that this scan cannot place (at a variable offset from
        # sp, or at a fixed slot across a store at one) is an event of its
        # own (frame_read).  The scan keeps saved slots apart (relation).
        local = carries(address, SP) and not self.escaped
        placed = not local or is_stack(address)
        version, forwarded = "entry", None
        self.load_clean = self.load_narrowed = False
        for entry in reversed(self.memory) if placed else ():
            if entry[0] == "call":
                if not stack:
                    version = ("call", entry[1])
                    break
                continue
            if entry[0] == "release":
                if self.released(address, entry[1]):
                    if probe:
                        # the store-time probe: no recorded read equals this value
                        version = ("released", None)
                        break
                    self.fail(text, "reads a frame word released by an sp increase")
                continue
            _, stored_width, stored_address, stored, event, pushed, derived = entry
            relation = self.relation(address, width, stored_address, stored_width, saved)
            if saved and relation == "disjoint" and not probe and not is_stack(stored_address) and \
                    carries(stored_address, SP):
                self.premised = True     # a saved slot passes a store at a variable offset
            if relation == "same":
                forwarded = stored
                # Only a store wider than every pinned member can be reloaded
                # clean: a store through a pinned member is never that wide.
                # Derived from PINNED_WIDTHS, so admitting word members makes
                # no reload clean (fails closed) rather than breaking this.
                self.load_clean = width == 4 and width > max(PINNED_WIDTHS) and not derived
                break
            if relation == "overlap":
                if local and not is_stack(stored_address):
                    placed = False
                    break
                if event is None and not stack and global_symbol(address) is not None and \
                        is_stack(stored_address) and isinstance(stored, tuple) and \
                        stored[:1] == ("callee-argument",):
                    # volatile_loop_induction's write of a callee's argument word, after the
                    # frame escaped: a named object's address is never in the frame, so the
                    # load passes it and stops at that call, as at any call
                    continue
                if event is None or internal:
                    narrowed = None if probe or event is not None else \
                        narrow_spill_reload(width, signed, address, stored_width, stored_address, stored, pushed)
                    if narrowed is None:
                        self.fail(text, "partially overlapping stack access")
                    # kit#582: the low bytes of the word spill this scan reached (load_clean
                    # stays False: the register is derived, as after every sub-word reload)
                    forwarded, self.load_narrowed = narrowed, True
                    break
                version = ("store", event)
                break
        if not placed:
            version = self.frame_read(width, address, text, probe)
        if forwarded is not None:
            value = forwarded
        else:
            # escaped_local_extents, rule 7: a load that stopped at a call or found no
            # store hides no untraced store.  A frame read (before any escape, when no
            # call can change the frame) binds every store it could see in its event.
            if self.frame is not None and carries(address, SP) and placed and not probe:
                self.frame.reload(self, address, width, text)
            value = ("load", width, self.observed(address), version)
            if self.load_captures is not None:
                self.load_captures.append((value, len(self.trace)))
        if signed:
            value = sign_extend(value, width * 8)
        return value, forwarded is not None

    def current(self, width, address):
        return self.load(width, False, address, "", probe=True)[0]

    def released(self, address, mark):
        """may a load at address read a byte below mark, which an sp increase released?

        Memory below sp holds no defined value: a call made while sp is above it puts its
        own frame there, a BIOS call its stack work, and an interrupt handler may write it
        between any two instructions.  A fixed slot is below the mark when it starts below
        it (the scan meets the release before any store to it since); an offset from sp that
        is not constant may reach any byte; after an escape a pointer not built from sp may
        point into the frame (relation), unless it names an object."""
        if is_stack(address):
            return signed32(linear(address)[0]) < mark
        if carries(address, SP):
            return True
        return self.escaped and global_symbol(address) is None

    def released_bytes(self):
        """(released, uncertain): the frame bytes (sp offsets) a fixed-slot store wrote that an
        sp increase has released since, with no fixed-slot store to them after; and, for each
        release that a store at a variable frame offset precedes, its mark with the bytes
        fixed-slot stores have written since.  That store may have written any byte below
        the mark, so each such byte not written again is released too."""
        stored, released, uncertain, variable = set(), set(), [], False
        for entry in self.memory:
            if entry[0] == "release":
                gone = {byte for byte in stored if byte < entry[1]}
                stored -= gone
                released |= gone
                if variable:
                    uncertain.append((entry[1], set()))
            elif entry[0] == "store" and is_stack(entry[2]):
                offset = signed32(linear(entry[2])[0])
                for byte in range(offset, offset + entry[1]):
                    stored.add(byte)
                    released.discard(byte)
                    for _, written in uncertain:
                        written.add(byte)
            elif entry[0] == "store" and carries(entry[2], SP):
                variable = True
        return released, uncertain

    def local_stores(self, window=None, base=0):
        """the stores so far to the frame, as the frame holds them: each store
        at a variable offset from sp in program order, and between two of
        them ("bytes") the bytes that the fixed-slot stores there leave, at
        their sp offset less base.  Fixed-slot stores between two variable
        ones commute up to those bytes, and a fixed byte outside window (sp
        offsets [start, end)) cannot reach a read of window, so neither
        changes what a read sees.  Without a window (a read at a variable
        offset, an escape) the push area is left out, as escape() leaves it
        out: no C pointer reaches a pushed callee-saved register or lr."""
        items, run = [], {}
        for entry in self.memory:
            # A fixed-slot read is placed by its address, so the push area is
            # no premise for it: saved bytes in its window are bound too.
            if entry[0] != "store" or (entry[5] and window is None) or not carries(entry[2], SP):
                continue
            if not is_stack(entry[2]):
                if run:
                    items.append(("bytes", tuple(sorted(run.items()))))
                    run = {}
                items.append(("store", self.observed(entry[2]), entry[1], entry[3]))
                continue
            offset = signed32(linear(entry[2])[0])
            for byte, part in enumerate(stored_bytes(entry[1], entry[3])):
                if window is None or window[0] <= offset + byte < window[1]:
                    run[offset + byte - base] = part
        if run:
            items.append(("bytes", tuple(sorted(run.items()))))
        return tuple(items)

    def frame_read(self, width, address, text, probe):
        """the version of a read of the unescaped frame that the byte-wise
        scan cannot place: a trace event carrying local_stores, of the whole
        frame for a variable offset and of the bytes read for a fixed slot.

        Invariants: before an escape no callee holds a frame address, so a
        call cannot change the frame; every store outside the frame and every
        call is traced; the push area (the slots of pushed callee-saved
        registers and lr, not pushed argument registers) is out of reach of a
        variable offset, as in escape(), and a fixed-slot read binds the
        pushed bytes it reads.  So two compiles whose traces agree up to the
        event read the same value, and ("frame-read", index) names it.  Every
        value that may be a frame address carries sp (relation's premise), so
        a read that could return one is refused.  A probe (current) records
        nothing and equals no recorded read."""
        if probe:
            return ("frame-read", None)
        self.premised = True
        window = None
        if is_stack(address):
            start = signed32(linear(address)[0])
            window = (start, start + width)
        # A byte released by an sp increase since its store holds no defined value, so it is
        # left out of the binding by refusing the read: a fixed slot that holds one, or may
        # (below a release that follows a store at a variable offset, unless a fixed-slot store
        # wrote it again), or any offset that is not constant once one exists (it may reach it).
        released, uncertain = self.released_bytes()
        if window is None:
            reached = bool(released or uncertain)
        else:
            reached = any(window[0] <= byte < window[1] for byte in released) or \
                any(byte < mark and byte not in written for mark, written in uncertain
                    for byte in range(window[0], window[1]))
        if reached:
            self.fail(text, "reads a frame word released by an sp increase")
        stores = self.local_stores(window)
        if any(carries(part, SP) for item in stores if item[0] == "bytes" for _, part in item[1]):
            # The read could return that frame address as a plain value, and
            # an address that does not carry sp is disjoint from the frame.
            # (A frame address stored at a variable offset escapes the frame.)
            self.fail(text, "a frame address stored in the frame may be read back here, "
                      "where the stored slot cannot be placed")
        self.trace.append(("frame-read", address, width, stores))
        return ("frame-read", len(self.trace) - 1)

    def observed(self, address):
        """an address as the trace records it: escaped stack slots relative to the escape"""
        if is_stack(address) and self.frame_base is not None:
            return ("frame", signed32(linear(address)[0]) - self.frame_base)
        return address

    def sp_moved(self, old, new):
        """sp rose: the slots below its new value are released (see load, released and
        frame_read).  run() refuses an sp that is not a fixed offset, so both are."""
        if is_stack(old) and is_stack(new) and signed32(linear(new)[0]) > signed32(linear(old)[0]):
            self.memory.append(("release", signed32(linear(new)[0])))

    def escape(self, values, text):
        """the frame becomes visible to other code through a pointer in values.

        The contents of every local (non-saved) frame byte at that moment
        join the trace, relative to the first escaping pointer, with the
        stores applied byte by byte in program order; each escape takes a
        new snapshot.  So two compiles cannot hand over different stack data,
        on either side of the pointer.  From then on stack stores are
        observable and calls may change the frame.  A store at a variable
        offset from sp has no place in the byte map, and before the first
        escape no event orders it among the fixed-slot stores, so if one
        precedes the first escape, that escape also carries local_stores.
        Under escaped-local extents (a frame model) every escape after such a
        store carries the model's ordering() instead: the stores at a variable
        offset among the stores to the escaped locals, the only bytes the
        snapshot holds.
        """
        pointers = [value for value in values if carries(value, SP)]
        if not pointers:
            return
        for pointer in pointers:
            if not is_stack(pointer):
                self.fail(text, f"a stack address escapes as {show(pointer)}")
        if self.frame_base is None:
            self.frame_base = min(signed32(linear(pointer)[0]) for pointer in pointers)
        first, self.escaped = not self.escaped, True
        if self.frame is not None:
            self.frame.escape(self, pointers, text)
        frame = {}
        for entry in self.memory:
            if entry[0] != "store" or not is_stack(entry[2]) or entry[5]:
                continue
            offset, width, value = signed32(linear(entry[2])[0]), entry[1], entry[3]
            for byte in range(width):
                if self.frame is not None and not self.frame.escaped_byte(offset + byte):
                    continue
                if width == 1:
                    part = value
                elif isinstance(value, int):
                    part = (value >> (8 * byte)) & 0xFF
                else:
                    part = ("byte", byte, value)
                frame[offset + byte - self.frame_base] = part
        event = ("escape", tuple(sorted(frame.items())))
        if self.frame is not None:
            # escaped_local_extents: the snapshot holds the escaped locals only, and
            # ordering() binds every store at a variable offset among the constant
            # stores into them, at every escape (local_stores would bind internal
            # slots too, which stay internal)
            event += self.frame.ordering(self)
            self.premised = self.premised or len(event) > 2
        elif first and any(entry[0] == "store" and carries(entry[2], SP) and not is_stack(entry[2])
                           for entry in self.memory):
            event += (self.local_stores(base=self.frame_base),)
            self.premised = True
        self.trace.append(event)

    def store(self, width, address, value, saved=False, text="", derived=False):
        value = truncate(value, width * 8)
        self.whole_result_use(value, text, "stored to memory")
        if carries(value, ("sym", self.symbol)):
            self.fail(text, f"the address of {self.symbol} is stored to memory")
        event, ordinal = None, self.store_ordinal
        self.store_ordinal += 1
        kept = ordinal in self.kept
        if kept and self.pinned.get(object_offset(address, self.symbol, self.size)) != width:
            # kit#165 (kept_member_stores): only a store of exactly one pinned member is kept (a frame
            # address stored there escapes as a truncated value, which escape() refuses)
            self.fail(text, "a kept store is not a store of exactly one volatile member")
        if not is_stack(address):
            self.escape([value], text)
            if self.frame is not None and carries(value, SP):
                self.frame.consumers(self, None, [(address, value)], text)
            elif self.frame is not None:
                self.frame.stored(self, address, value, width, text)
        elif self.frame is not None and self.escaped and carries(value, SP) and \
                not self.frame_private(address, width):
            self.escape([value], text)
            self.frame.frame_target(self, address, width, text)
            self.frame.kept(self, address, value)
        for index, (kept_address, kept_width) in list(self.pending_kept.items()):
            if (linear(kept_address), kept_width) == (linear(address), width):
                del self.pending_kept[index]         # its member is stored again
        self.store_times[len(self.memory)] = len(self.trace)
        if kept:
            # no trace event; load refuses any read but an exact re-read that may reach its bytes
            # until its member is stored again, and kept_member_stores checks that store
            self.kept_stores.append((len(self.memory), len(self.trace), self.pc))
            self.pending_kept[len(self.memory)] = (address, width)
        elif not is_stack(address) or (self.escaped and not self.frame_private(address, width)):
            event = len(self.trace)
            self.store_events[event] = ordinal
            self.trace.append(("store", width, self.observed(address), value))
        self.memory.append(("store", width, address, value, event, saved, derived))
        return value

    def local_fill_arguments(self, target, arguments, text, record):
        """Compare a bounded source read only under authenticated CpuSet premises.

        This does not change the raw arguments used by opaque call outputs or
        the call memory barrier. Saved slots and uninitialized bytes are never
        accepted as source units. Generic callees retain exact pointer values.
        """
        from bios_cpuset_fill_profile import ConditionalVolatileInterfaces, NAME
        if not isinstance(self.interfaces, ConditionalVolatileInterfaces) or not self.interfaces.local_fill_premise or target != NAME or \
                not arguments or not carries(arguments[0], SP):
            return arguments
        if len(arguments) != 3 or not is_stack(arguments[0]):
            self.fail(text, "bounded local fill source requires three exact arguments")
        source, destination, control = arguments
        if carries(destination, SP) or global_symbol(destination) is None or \
                type(control) is not int or not control & (1 << 24) or \
                control & ~0x051FFFFF or not control & 0x1FFFFF:
            self.fail(text, "bounded local fill source requires known fill control and non-stack destination")
        width = 4 if control & (1 << 26) else 2
        start = signed32(linear(source)[0])
        bottom = signed32(linear(self.regs["sp"])[0])
        if not is_stack(self.regs["sp"]) or start % width or start < bottom or start + width > 0:
            self.fail(text, "bounded local fill source is unaligned or outside the live frame")
        content = {}
        # Any saved area overlap refuses, including an overwritten saved slot.
        for entry in self.memory:
            if entry[0] == "store" and entry[5] and \
                    self.relation(source, width, entry[2], entry[1], True) != "disjoint":
                self.fail(text, "bounded local fill source overlaps a saved register slot")
        for entry in reversed(self.memory):
            if len(content) == width:
                break
            if entry[0] == "call":
                break  # no local preservation or guaranteed initialization premise
            if entry[0] != "store":
                continue
            _, size, address, value, _, saved, _ = entry
            if not is_stack(address):
                if self.escaped:
                    break
                continue
            offset = signed32(linear(address)[0])
            for byte in range(width):
                at = start + byte - offset
                if byte not in content and 0 <= at < size:
                    if saved or type(value) is not int:
                        self.fail(text, "bounded local fill source has unknown content")
                    content[byte] = (value >> (at * 8)) & 255
        if len(content) != width:
            self.fail(text, "bounded local fill source is not provably initialized")
        record.local_fill_premise = self.interfaces.local_fill_premise
        return [("local-fill-source", self.observed(source), width,
                 ("bytes", *(content[byte] for byte in range(width)))), destination, control]

    def bios_frame_arguments(self, target, arguments, text, record):
        """kit#165 (kept-member-stores-v1, only in its pass): the compared form of the arguments of a
        call to an exact BIOS wrapper, each frame address as the escaped local it lies in.

        Under escaped-local extents a frame address in a call event is otherwise its distance from
        the entry sp, which a spill slot or saved register only one compile has shifts (0x08137CC4:
        `mov r0, sp` is sp-0x28 in the real compile, sp-0x20 in the stripped one, and the fill
        temporary is the first local in both).  For a callee that RomInterfaces finds to be an
        indexed Thumb `svc #n; bx lr` with n in BIOS_CALLS, such an address in one of the call's
        GBATEK address inputs (BIOS_ADDRESS_ARGUMENTS) compares as ("frame-local", its local's
        start from the first escaped address, the local's size, the offset inside it, the address
        modulo 4).  escape() has already required exactly one named local in scope around it, and
        the snapshot it just took compares that local's bytes from the same origin; escaped-local
        premise 1 keeps the callee inside it, and GBATEK's functions use an address input only to
        reach memory, after forcing its alignment (the same here, as both bodies' sp is
        word-aligned).  A frame address in any other input (Div's operands, CpuSet's control), any
        other callee, an unaligned body sp or an interface that is not RomInterfaces keeps the raw
        comparison.  record.bios_frame names the rewritten arguments, and Executor.call then makes
        the call's register and flag outputs carry the raw arguments."""
        found = re.fullmatch(r"func_([0-9A-F]{8})", target) if isinstance(target, str) else None
        if found is None or not isinstance(self.interfaces, RomInterfaces) or \
                not any(carries(argument, SP) for argument in arguments):
            return arguments
        number = self.interfaces.bios_wrapper(int(found[1], 16))
        if number is None or self.frame.base % 4:
            return arguments
        inputs = BIOS_ADDRESS_ARGUMENTS.get(number, ())
        compared, shown = [], []
        for position, argument in enumerate(arguments):
            if carries(argument, SP) and f"r{position}" in inputs:
                # escape() has just required exactly this one owner, and set frame_base
                at, (owner,), _ = self.frame.owners(self, argument)
                argument = ("frame-local", self.frame.base + owner.offset - self.frame_base, owner.size,
                            at - owner.offset, (self.frame.base + at) % 4)
                shown.append(f"argument {position + 1} {owner.name} +{at - owner.offset:#x}")
            compared.append(argument)
        if not shown:
            return arguments
        record.bios_frame = (f"{target} SWI {number:#04x} {BIOS_CALLS[number][0]} at instruction "
                             f"{record.index + 1}: " + ", ".join(shown))
        return compared

    def indirect_arity(self, pointer, via, text):
        """the arity of `bl _call_via_<via>` when <via> provably holds a word loaded from
        a file-scope function-pointer object whose every use is a direct call
        (indirect_signature); the callee itself stays opaque"""
        name = global_symbol(pointer[2]) if isinstance(pointer, tuple) and \
            pointer[0] == "load" and pointer[1] == 4 else None
        if name is None or name == self.symbol:
            self.fail(text, "the called pointer is not a word loaded from a typed function-pointer object")
        signature = self.signatures.get(("via", name))
        if not isinstance(signature, tuple):
            self.fail(text, signature or f"{name} is not a typed function-pointer object")
        _, arity, elements = signature
        offset = signed32(linear(pointer[2])[0])
        if offset < 0 or offset % 4 or (offset if elements is None else elements and offset >= 4 * elements):
            self.fail(text, f"the called pointer {name}{offset:+#x} is not an element of its declaration")
        if via not in {f"r{n}" for n in range(13)}:
            self.fail(text, f"an indirect call through {via} is not modelled")
        if via in {f"r{n}" for n in range(min(arity, 4))}:
            self.fail(text, f"the called pointer is in {via}, an argument register of the "
                      f"{arity}-argument prototype of {name}")
        return arity

    def table_call(self, target, count, record, text):
        """the ROM interface of a call through a typed function-pointer table, or None: the callee stays
        opaque (indirect_arity).  volatile_loop_induction answers it only in rom-table-call-v1's retry around both
        invocations of the check (_compare_with_tables)"""
        return None

    def call(self, target, text, record, via=None):
        helpers, helper = DOUBLE_HELPERS.get(), None
        if isinstance(target, str) and target in RUNTIME_ARITY:
            count, trusted = RUNTIME_ARITY[target], True
        elif isinstance(target, str) and helpers is not None and target in helpers.words:
            try:
                helper = helpers.interface(target)
            except SemanticError as error:
                self.fail(text, str(error))
            count, trusted = helper[0], True
        elif isinstance(target, tuple) and target[0] == "swi":
            count, trusted = 4, False        # BIOS calls take r0-r3 only
        elif isinstance(target, tuple) and target[0] == "via":
            count, trusted = self.indirect_arity(target[1], via, text), False
            table = global_symbol(target[1][2])
            locals_ = self.signatures.get((TABLE_LOCALS, table), ())
            record.indirect = f"{table} as {count} argument{'s' if count != 1 else ''}" + \
                (f", bound in the source to the local{'s' if len(locals_) != 1 else ''} " +
                 ", ".join(f"`{local}`" for local in locals_) if locals_ else "")
        elif isinstance(target, str) and self.signatures.get(target, (None, None))[1] is not None:
            count, trusted = self.signatures[target][1], False
        else:
            self.fail(text, "the callee has no prototype with a fixed argument list, so its "
                      "arguments cannot be compared")
        if target == "memcpy" and self.signatures.get(COMPILER_MEMCPY):
            # kit#410 (compiler_memcpy): agbcc's block move copies a complete type, so it passes the
            # type's nonzero size in r2; any other count is not the call the model stands for
            if type(self.regs["r2"]) is not int or not self.regs["r2"]:
                self.fail(text, "a compiler memcpy the source never names copies a non-constant count")
            record.compiler_memcpy = self.regs["r2"]
        arguments = [self.regs[f"r{n}"] for n in range(min(count, 4))]
        for n in range(4, count):
            arguments.append(self.load(4, False, add(self.regs["sp"], 4 * (n - 4)), text)[0])
        # No prototype is trusted to name every register the callee reads:
        # a dead load into an unnamed argument register could be a hidden
        # argument, so r0-r3 all count as read (only runtime helpers with a
        # known interface are exact) unless the callee's own ROM code shows
        # which of them it reads (RomInterfaces).  Then exactly those count
        # as read, and only the registers it overwrites on every path count
        # as written; a register it leaves alone stays live past the call.
        named = {f"r{n}" for n in range(min(count, 4))}
        interface = None
        if not trusted and isinstance(target, str) and self.interfaces is not None:
            interface = self.interfaces(target)
        elif isinstance(target, tuple) and target[0] == "via":
            # rom-table-call-v1: only the loop induction's runs in _compare_with_tables's retry resolve the callee
            interface = self.table_call(target, count, record, text)
        if helper is not None:
            # exact: the pinned body reads only its argument words and writes these on every path
            record.guarded, record.derived = set(), target
            record.interface = (helper[2], helper[3])
            record.writes = set(helper[3]) | {"r12", "lr"}
        elif interface is None:
            record.guarded = set() if trusted else set(ARGUMENT_REGISTERS) - named
        else:
            reads, writes = interface
            record.guarded, record.derived = set(reads) - named, target if isinstance(target, str) else \
                record.table_call.callee
            record.interface = (reads, writes)
            record.conditional_interface = getattr(
                self.interfaces, "conditional_premises", {}).get(target)
            record.writes = set(writes) | {"lr"}
        record.reads = named | record.guarded | (record.reads - set(ARGUMENT_REGISTERS))
        for argument in arguments:
            self.whole_result_use(argument, text, "passed to a call")
        carrying = [n for n, argument in enumerate(arguments) if carries(argument, ("sym", self.symbol))]
        if carrying:
            # kit#375, rule U: the object's own address, exactly (offset 0), in one argument
            # register of a parameter the prototype declares `void *` or `const void *`
            if isinstance(target, str):
                callee, key = target, (VOID_POINTERS, target)
            elif isinstance(target, tuple) and target[0] == "via":
                table = global_symbol(target[1][2])
                element = signed32(linear(target[1][2])[0]) // 4
                callee, key = f"{table}[{element}]", (VOID_POINTERS, ("via", table))
            else:
                callee, key = None, None
            position = carrying[0]
            allowed = self.signatures.get(key, frozenset()) if key else frozenset()
            if len(carrying) != 1 or position >= 4 or arguments[position] != ("sym", self.symbol) or \
                    not isinstance(allowed, frozenset) or position not in allowed:
                self.fail(text, f"the address of {self.symbol} is passed to a call")
            # a whole-object transfer (kit#375 item 1): the count is the object's size, a
            # constant in another argument register, so the callee is handed all of it
            counts = [n for n, argument in enumerate(arguments[:4]) if n != position and argument == self.size]
            if not counts:
                self.fail(text, f"the address of {self.symbol} is passed to a call without its size "
                          f"({self.size:#x} bytes) as another argument")
            record.whole_object = (f"`&{self.symbol}` (+0x0) as the void-pointer argument {position + 1} of "
                                   f"{callee} at instruction {record.index + 1}, with the object's size "
                                   f"{self.size:#x} in argument {counts[0] + 1}; what the callee does with them "
                                   "is not checked")
            if target == "memcpy" and COMPILER_COPY.get() is not None and position == 1:
                # kit#375, rule T: the save `copy = symbol`, a typed copy at the destination, which
                # may not be a frame address (a local copy is not admitted on any route)
                if is_stack(arguments[0]) or carries(arguments[0], SP):
                    self.fail(text, f"the typed copy of {self.symbol} is saved into the frame; a local copy "
                              "is not admitted")
                record.copy_destination = arguments[0]
        self.escape(arguments, text)
        if self.frame is not None:
            # an unnamed argument register the callee may read can hand it a frame address too
            self.escape([self.regs[name] for name in sorted(record.guarded)], text)
            self.frame.consumers(self, target, [(f"r{n}", argument) if n < 4 else (f"sp+{4 * (n - 4)}", argument)
                                                for n, argument in enumerate(arguments)] +
                                 [(name, self.regs[name]) for name in sorted(record.guarded)], text)
            self.frame.call(self, count, text)
        event = len(self.trace)
        compared = self.local_fill_arguments(target, arguments, text, record)
        if self.frame is not None and KEPT_PASS.get() is not None:
            compared = self.bios_frame_arguments(target, compared, text, record)
        self.trace.append(("call", target, tuple(compared)))
        self.memory.append(("call", event))
        if not self.escaped:
            # The callee owns its stack-argument words and may overwrite them (agbcc stores
            # back into its own: `ldr r1, [sp, #4]; add r1, r0; str r1, [sp, #4]`).  Before an
            # escape a frame load passes every call, so each word gets a store of the callee's
            # value: opaque, named by this call and the word it was handed, and not clean, so
            # it builds no object offset and decides no branch.  After an escape the call
            # stops every frame load that is not internal, and escaped-local extents keep the
            # words visible, so no store is needed there (volatile_loop_induction records
            # these stores the same way, and its own escaped-frame ones).
            for n in range(4, count):
                address = add(self.regs["sp"], 4 * (n - 4))
                self.memory.append(("store", 4, address, ("callee-argument", event, n, self.current(4, address)),
                                    None, False, True))
        # The premise restricts source reads, not numeric return/clobber/flags
        # values. Raw dependencies prevent their observations from equating
        # calls whose physical source addresses differ.
        # kit#165: so do the outputs of a BIOS call whose frame address arguments compared by their
        # local (bios_frame_arguments): GBATEK's BIOS leaves results or garbage in r0, r1 and r3,
        # which may depend on the addresses themselves, and the compared form drops their distance.
        # Each such output carries sp, so escape() refuses it as a pointer: stored outside the frame
        # or handed to a call, as for any frame address it cannot place
        opaque = ("raw-call", event, *arguments) if record.local_fill_premise or \
            getattr(record, "bios_frame", None) else event
        self.regs["r0"] = ("ret", opaque)
        if getattr(record, "whole_object", None):
            # the callee may hand the object's address back: its result stays opaque, and
            # may not become an address, a stored value, an argument or the return value
            self.whole_results.add(self.regs["r0"])
        before, kept = {name: self.regs[name] for name in ("r1", "r2", "r3")}, set()
        for name in ("r1", "r2", "r3", "r12", "lr"):
            self.regs[name] = ("clobber", opaque, name)
        if helper is not None:
            # Of r1-r3, one the helper writes on every path (a two-word result's r1 included) is this
            # call's own value, and one it may leave alone may keep what it held, so it compares with
            # that too.  r12, lr and the register a helper returns through are fresh values of the
            # call, as for every callee here: compiled code never reads a call-clobbered register
            # before writing it (the loop induction models the return register).
            kept = {name for name in before if name not in helper[3]}
            for name in kept:
                self.regs[name] = ("clobber", opaque, name, before[name])
        if self.frame is not None:
            self.frame.returned(self, target, arguments)
        kept &= self.derived
        self.derived -= {"r0", "r1", "r2", "r3", "r12", "lr"}
        self.derived |= kept
        self.flags, self.flags_derived = ("clobber", opaque), False
        record.flags_written = True
        self.records.append(record)

    def finish(self, text, record):
        returns = self.signatures.get(self.name, (True,))[0]
        if returns:
            self.whole_result_use(self.regs["r0"], text, "returned")
        if self.regs["sp"] != SP:
            self.fail(text, "the stack is not balanced at return")
        self.trace.append(("return",) + ((self.regs["r0"],) if returns else ()))
        if returns:
            record.reads.add("r0")
        self.records.append(record)
        return "return"

    # instructions ---------------------------------------------------------

    def memory_operand(self, operand, text):
        found = re.fullmatch(r"\[\s*([^,\]]+?)\s*(?:,\s*([^\]]+?)\s*)?\]", operand)
        if found is None:
            self.fail(text, f"unsupported memory operand `{operand}`")
        base = register(found[1])
        if base is None or base == "pc":
            self.fail(text, f"unsupported base register `{found[1]}`")
        reads = {base}
        offset = 0
        if found[2]:
            index = register(found[2])
            if index:
                reads.add(index)
            offset = self.value(found[2], text)
        return add(self.regs[base], offset), reads

    def step(self, pc, mnemonic, operands, text):
        """one instruction (execute), then the register copies and branch-proven constants it leaves
        (branch_constants)"""
        before, count = dict(self.regs), len(self.records)
        self.after_compare, self.compared = self.compared, None
        result = self.execute(pc, mnemonic, operands, text)
        self.track_copies(before, self.records[count:])
        return result

    def holding(self, table, name):
        """table's entry for register name while name still holds the value it had when the entry was made"""
        entry = table.get(name)
        return entry[0] if entry is not None and entry[1] is self.regs.get(name) else None

    def track_copies(self, before, records):
        """branch_constants: drop every register the instruction wrote from its copy class and its proven
        constant, then join a register-to-register copy to its source's class (and constant)"""
        written = set().union(*(record.writes for record in records)) | \
            {name for name, value in self.regs.items() if before.get(name) is not value}
        for name in written:
            self.copies.pop(name, None)
            self.proven.pop(name, None)
        if len(records) != 1 or not self.BRANCH_CONSTANTS:
            return
        record = records[0]
        general = {f"r{n}" for n in range(13)}
        destination = next(iter(record.writes)) if len(record.writes) == 1 else None
        if record.alu_operation == "mov" and len(record.alu_sources) == 1:
            source = record.alu_sources[0][0]
        elif record.alu_operation == "add" and len(record.alu_sources) == 2 and \
                record.alu_sources[1] == (None, 0) and record.copy:
            source = record.alu_sources[0][0]
        else:
            return
        if destination not in general or source not in general or source == destination or \
                self.regs[destination] != self.regs[source]:
            return
        token = self.holding(self.copies, source)
        if token is None:
            token = object()
            self.copies[source] = (token, self.regs[source])
        self.copies[destination] = (token, self.regs[destination])
        fact = self.holding(self.proven, source)
        if fact is not None:
            self.proven[destination] = (fact, self.regs[destination])

    def execute(self, pc, mnemonic, operands, text):
        record = Record(pc, text)
        flags = self.flags
        alu = ("mov", "add", "sub", "neg", "mvn", "and", "orr", "eor", "bic", "mul",
               "lsl", "lsr", "asr", "ror")
        if mnemonic.endswith("s") and mnemonic[:-1] in alu:
            mnemonic = mnemonic[:-1]      # unified syntax spells the flag-setting forms `adds`
        regs = self.regs
        if mnemonic == "lsl" and (form := self.dispatch(pc)) is not None:
            return self.jump_table(pc, *form)
        if mnemonic in alu:
            destination = register(operands[0]) if operands else None
            if destination is None or destination == "pc" or len(operands) not in (2, 3):
                if mnemonic == "mov" and destination == "pc" and len(operands) == 2:
                    return self.jump_register(operands[1], text, record)
                self.fail(text, "unsupported instruction form")
            # two-operand forms read their destination: `orr rd, rm` is rd = rd | rm
            sources = operands[1:] if len(operands) == 3 or mnemonic in ("mov", "neg", "mvn") else operands
            record.reads = {register(o) for o in sources if register(o)}
            record.writes = {destination}
            values = [self.value(o, text) for o in sources]
            record.alu_operation = mnemonic
            record.alu_sources = tuple((register(o), value) for o, value in zip(sources, values))
            sets_flags = destination not in ("sp",) and not any(register(o) in ("sp",) for o in sources)
            if mnemonic == "mov":
                result = values[0]
                record.copy = register(sources[0]) is not None
                low = [f"r{n}" for n in range(8)]
                if immediate(sources[0]) is not None:
                    self.flags = ("nz", result)
                    record.constant = record.immediate = True
                elif destination in low and register(sources[0]) in low:
                    # a low-register `mov` assembles as `adds rd, rm, #0`
                    self.flags = ("cmn", result, 0)
            elif mnemonic in ("add", "sub"):
                sign = 1 if mnemonic == "add" else -1
                result = add(values[0], values[1], sign)
                record.copy = mnemonic == "add" and values[1] == 0 and register(sources[0]) is not None \
                    and immediate(sources[1]) is not None
                high = len(operands) == 2 and register(operands[1]) and \
                    (destination not in [f"r{n}" for n in range(8)] or
                     register(operands[1]) not in [f"r{n}" for n in range(8)])
                if sets_flags and not high:
                    self.flags = ("cmp", values[0], values[1]) if sign < 0 else ("cmn", values[0], values[1])
            elif mnemonic == "neg":
                result = scale(values[0], -1)
                self.flags = ("cmp", 0, values[0])
            elif mnemonic == "mvn":
                result = add(scale(values[0], -1), 1, -1)
                self.flags = ("nz", result)
            elif mnemonic in ("lsl", "lsr", "asr", "ror"):
                amount = values[1]
                if not isinstance(amount, int):
                    amount = operation("and", amount, 0xFF)
                result = shift(mnemonic, values[0], amount)
                self.flags = ("shift", mnemonic, values[0], amount)
            else:
                b = values[1]
                if mnemonic == "bic":
                    b = add(scale(b, -1), 1, -1)
                result = operation({"bic": "and"}.get(mnemonic, mnemonic), values[0], b)
                # A register OR with a path-proven zero preserves the other
                # register's value. Classify only its dataflow as a copy:
                # reads, writes, derived provenance and N/Z remain unchanged.
                record.copy = (mnemonic == "orr" and
                               all(register(source) is not None for source in sources) and
                               any(type(value) is int and value == 0 for value in values))
                self.flags = ("nz", result)
            # arithmetic on known constants only (`mov r0, #128; lsl r0, r0, #1`
            # builds 0x100) is constant materialisation, like an immediate mov
            record.constant = record.constant or (
                isinstance(result, int) and all(isinstance(value, int) for value in values))
            if mnemonic in ("add", "sub", "neg"):
                symbolic = [operand for operand, value in zip(sources, values)
                            if not isinstance(value, int)]
                if len(symbolic) == 1:
                    record.affine_source = register(symbolic[0])
            if destination == "sp":
                self.sp_moved(regs["sp"], result)
            regs[destination] = result
            derived = bool(record.reads & self.derived)
            self.derived = (self.derived | {destination}) if derived else (self.derived - {destination})
            if self.flags is not flags:
                record.flags_written = True
                self.flags_derived = derived
            self.records.append(record)
            return None
        if mnemonic in ("cmp", "cmn", "tst"):
            if len(operands) != 2:
                self.fail(text, "unsupported instruction form")
            record.reads = {register(o) for o in operands if register(o)}
            a, b = self.value(operands[0], text), self.value(operands[1], text)
            self.flags = ("nz", operation("and", a, b)) if mnemonic == "tst" else (mnemonic, a, b)
            self.flags_derived = bool(record.reads & self.derived)
            record.flags_written = True
            self.records.append(record)
            compared = register(operands[0])
            if self.BRANCH_CONSTANTS and mnemonic == "cmp" and compared in {f"r{n}" for n in range(13)} and \
                    immediate(operands[1]) is not None:
                # branch_constants: the registers holding rN's value here, through copies only
                token = self.holding(self.copies, compared)
                holders = {compared} | ({name for name in self.copies if self.holding(self.copies, name) is token}
                                        if token is not None else set())
                self.compared = (immediate(operands[1]), record, frozenset(holders))
            return None
        if mnemonic in ("ldr", "ldrb", "ldrh", "ldrsb", "ldrsh", "str", "strb", "strh"):
            if len(operands) != 2 or register(operands[0]) in (None, "pc"):
                self.fail(text, "unsupported instruction form")
            subject = register(operands[0])
            width = 1 if mnemonic.endswith("b") else 2 if mnemonic.endswith("h") else 4
            pool = POOL_OPERAND.fullmatch(operands[1])
            if pool and mnemonic == "ldr":
                words = self.pools.get(pool[1])
                offset = int(pool[2] or 0)
                if words is None or offset % 4 or offset // 4 >= len(words):
                    self.fail(text, "literal load outside a pool")
                record.kind, record.writes = "literal", {subject}
                regs[subject] = words[offset // 4]
                self.derived.discard(subject)
                self.records.append(record)
                return None
            address, reads = self.memory_operand(operands[1], text)
            if is_stack(address) and signed32(linear(address)[0]) < signed32(linear(regs["sp"])[0]):
                # Memory below sp is never private: a call's frame, a BIOS call's stack work and
                # an interrupt handler write it.  agbcc never reads or writes there; push and pop
                # (below) move sp over the words they transfer.
                self.fail(text, "a frame access below sp")
            derived = bool(reads & self.derived)
            self.check_address(address, width, text, derived=derived)
            record.address, record.width = address, width
            if mnemonic.startswith("ldr"):
                record.kind, record.reads, record.writes = "load", reads, {subject}
                record.signed = mnemonic in ("ldrsb", "ldrsh")
                regs[subject], record.forwarded = self.load(width, record.signed, address, text)
                if self.load_narrowed:
                    record.narrowed_reload = True       # kit#582 (narrow_spill_reload)
                record.value = regs[subject]
                record.event = len(self.trace)      # the observable events before it (kit#378)
                if derived or not self.load_clean or record.signed:
                    self.derived.add(subject)
                else:
                    self.derived.discard(subject)
            else:
                record.kind, record.reads, record.value_register = "store", reads | {subject}, subject
                record.branch_constant = self.holding(self.proven, subject)
                value = truncate(regs[subject], width * 8)
                record.self_assignment = isinstance(value, tuple) and value[0] == "load" and \
                    value == self.current(width, address)
                record.value = self.store(width, address, regs[subject], text=text,
                                          derived=derived or subject in self.derived)
            self.records.append(record)
            return None
        if mnemonic in ("push", "stmia", "stm", "pop", "ldmia", "ldm"):
            if mnemonic in ("push", "pop"):
                if len(operands) != 1:
                    self.fail(text, "unsupported instruction form")
                base, names, writeback = "sp", register_list(operands[0]), True
            else:
                if len(operands) != 2 or not operands[0].endswith("!"):
                    self.fail(text, "unsupported instruction form")
                base, names, writeback = register(operands[0][:-1]), register_list(operands[1]), True
                if base is None or base in ("sp", "pc"):
                    self.fail(text, "unsupported base register")
            storing = mnemonic in ("push", "stmia", "stm")
            start = add(regs[base], -4 * len(names)) if mnemonic == "push" else regs[base]
            record.kind = "push" if storing else "pop"
            record.reads = {base} | (set(names) if storing else set())
            record.writes = {base} | (set() if storing else set(names) - {"pc"})
            loaded, clean = {}, {}
            derived = base in self.derived
            for n, name in enumerate(names):
                address = add(start, 4 * n)
                if mnemonic not in ("push", "pop") and is_stack(address) and \
                        signed32(linear(address)[0]) < signed32(linear(regs["sp"])[0]):
                    # as for a plain load or store (kit#591): memory below sp is never private.
                    # push and pop move sp over the words they transfer.
                    self.fail(text, "a frame access below sp")
                self.check_address(address, 4, text, multiple=True)
                if storing:
                    # Only a callee-saved register or lr makes a saved slot: an
                    # argument register pushed (agbcc's varargs prologue pushes
                    # r0-r3) is data that the body may address.
                    saved = mnemonic == "push" and name not in ARGUMENT_REGISTERS
                    self.store(4, address, regs[name], saved=saved, text=text,
                               derived=derived or name in self.derived)
                else:
                    loaded[name] = self.load(4, False, address, text)[0]
                    clean[name] = self.load_clean and not derived
            if writeback:
                if mnemonic == "pop":
                    self.sp_moved(regs[base], add(regs[base], 4 * len(names)))
                regs[base] = start if mnemonic == "push" else add(regs[base], 4 * len(names))
            for name, value in loaded.items():
                if name != "pc":
                    regs[name] = value
                    self.derived = (self.derived - {name}) if clean[name] else (self.derived | {name})
            if "pc" in loaded:
                if loaded["pc"] != ("entry", "lr"):
                    self.fail(text, "pop into pc of something other than the return address")
                return self.finish(text, record)
            self.records.append(record)
            return None
        if mnemonic == "b" or (mnemonic[:1] == "b" and mnemonic[1:] in INVERSE):
            if len(operands) != 1:
                self.fail(text, "unsupported branch form")
            record.kind = "branch"
            record.unconditional = mnemonic == "b"
            self.records.append(record)
            taken = mnemonic == "b" or self.decide(mnemonic[1:], text)
            if self.after_compare is not None and mnemonic in ("beq", "bne") and taken == (mnemonic == "beq"):
                # branch_constants: the edge directly after `cmp rN, #K` that implies rN == K
                constant, compare, holders = self.after_compare
                for name in holders:
                    self.proven[name] = ((constant, compare, record, taken), self.regs[name])
            if taken:
                return self.target(operands[0], text)
            return None
        if mnemonic == "bl" and pc in self.labels.far:
            # a branch to a label of this function (target() refuses any
            # other), not a call: it overwrites lr and returns nowhere
            if len(operands) != 1 or not operands[0].startswith(".L"):
                self.fail(text, "unsupported far jump form")
            record.kind, record.unconditional, record.writes = "branch", True, {"lr"}
            self.records.append(record)
            regs["lr"] = (FAR_JUMP, self.label, pc)
            self.derived -= {"lr"}
            return self.target(operands[0], text)
        if mnemonic == "bl":
            if len(operands) != 1:
                self.fail(text, "unsupported call form")
            record.kind = "call"
            record.reads, record.writes = {"r0", "r1", "r2", "r3"}, {"r0", "r1", "r2", "r3", "r12", "lr"}
            via = re.fullmatch(r"_call_via_(r[0-9]|r1[0-2]|ip|fp|sl|sb|lr)", operands[0])
            target, name = operands[0], None
            if via:
                name = register(via[1])
                record.reads.add(name)
                target = ("via", regs[name])
            self.call(target, text, record, name)
            return None
        if mnemonic == "bx":
            if len(operands) != 1:
                self.fail(text, "unsupported instruction form")
            return self.jump_register(operands[0], text, record)
        if mnemonic in ("swi", "svc"):
            record.kind = "call"
            record.reads, record.writes = {"r0", "r1", "r2", "r3"}, {"r0", "r1", "r2", "r3", "r12", "lr"}
            self.call(("swi", operands[0] if operands else ""), text, record)
            return None
        if mnemonic == "nop":
            self.records.append(record)
            return None
        self.fail(text, f"unsupported instruction `{mnemonic}`")

    def dispatch(self, pc):
        """(index register, destination, table register, pointer pool) when the
        five instructions at pc are agbcc's jump-table dispatch, else None:

            lsl rD, rI, #2; ldr rT, .Lpool[+4k]; add rD, rD, rT; ldr rD, [rD]; mov pc, rD

        The pointer pool is (label, byte offset): agbcc dumps the literals that
        are still pending at the jump into one pool there, so the table pointer
        may share it with them (`.L42+40`).  Only the shape is read here;
        jump_table proves the rest or fails."""
        low = [f"r{n}" for n in range(8)]
        forms = [(mnemonic[:-1] if mnemonic in ("lsls", "adds") else mnemonic, operands)
                 for mnemonic, operands, _ in self.instructions[pc:pc + 5]]
        if len(forms) != 5 or [mnemonic for mnemonic, _ in forms] != ["lsl", "ldr", "add", "ldr", "mov"]:
            return None
        (_, shift_ops), (_, pointer_ops), (_, add_ops), (_, load_ops), (_, jump_ops) = forms
        if len(shift_ops) != 3 or len(pointer_ops) != 2 or len(add_ops) != 3 or \
                len(load_ops) != 2 or len(jump_ops) != 2:
            return None
        destination, index = register(shift_ops[0]), register(shift_ops[1])
        table = register(pointer_ops[0])
        pool = POOL_OPERAND.fullmatch(pointer_ops[1].strip())
        if destination not in low or index not in low or table not in low or table == destination or \
                immediate(shift_ops[2]) != 2 or pool is None or \
                [register(o) for o in add_ops] != [destination, destination, table] or \
                register(load_ops[0]) != destination or \
                not re.fullmatch(r"\[\s*" + destination + r"\s*\]", load_ops[1].strip()) or \
                register(jump_ops[0]) != "pc" or register(jump_ops[1]) != destination:
            return None
        return index, destination, table, (pool[1], int(pool[2] or 0))

    def jump_table(self, pc, index, destination, table, pool):
        """agbcc's guarded jump-table dispatch, as a multiway branch.

        The table must be the function's own: the pointer pool and the table
        both start right after `mov pc` (nothing but labels, alignment and
        literal words between), the pointer is a word-aligned word of that
        pool, possibly shared with the function's other literals, that is
        exactly the table's label, and every entry is exactly a local code
        label (Labels.code); the table's words are known to start on a word
        boundary (Labels.aligned).  The index must be
        bounded by the table: with N+1 entries, either a known constant at
        most N or a `cmp index, #N` whose `hi` branch was not taken on this
        path, so the loaded word is one of the entries.  Each distinct label
        is then a successor, explored like a conditional branch; the
        condition records the index, N and which entries share a label (by
        position, not by label name), so the stripped compile must dispatch
        on the same value through the same partition.  The index is not
        narrowed to the case: a path covers every index that reaches its
        label.  Anything else fails closed."""
        text = self.instructions[pc + 4][2]
        after = pc + 5
        pool, offset = pool
        words = self.pools.get(pool)
        word = words[offset // 4] if words is not None and offset % 4 == 0 and offset // 4 < len(words) \
            else None
        if self.labels.get(pool) != after or \
                not (isinstance(word, tuple) and len(word) == 2 and word[0] == "code"):
            self.fail(text, "the jump-table pointer is not a local label word right after the jump")
        label = word[1]
        entries = self.pools.get(label)
        if entries is None or self.labels.get(label) != after:
            self.fail(text, "the jump table does not immediately follow the jump")
        if label not in self.labels.aligned:
            self.fail(text, "the jump table is not known to start on a word boundary: its words do not "
                      "follow `.align 2, 0`")
        targets = []
        for entry in entries:
            if not (isinstance(entry, tuple) and len(entry) == 2 and entry[0] == "code") or \
                    entry[1] not in self.labels.code:
                self.fail(text, "a jump-table entry is not a local code label of this function")
            targets.append(self.labels[entry[1]])
        bound = len(entries) - 1
        value, derived = self.regs[index], index in self.derived
        partition = tuple(targets.index(target) for target in targets)
        if isinstance(value, int) and not derived:
            if value > bound:
                self.fail(text, f"the constant index {value} lies beyond the {bound + 1}-entry jump table")
            case = partition[value]
        else:
            if self.known.get(("hi", ("cmp", value, bound))) is not False:
                self.fail(text, f"the jump-table index is not bounded by `cmp {index}, #{bound}` "
                          f"(not taken `bhi`) on this path; the table has {bound + 1} entries")
            condition = ("jump-table", value, bound, partition)
            if condition in self.known:
                case = self.known[condition]
            else:
                if len(self.conditions) >= len(self.decisions):
                    if self.decision_bound_reached():
                        raise BoundExceeded(f"{self.label} compile of {self.name}: more than "
                                            f"{MAX_DECISIONS} unknown branch conditions on one path "
                                            "(loops with unknown exit conditions are not modelled)",
                                            self.name)
                    raise NeedDecision(sorted(set(partition)))
                case = self.decisions[len(self.conditions)]
                if type(case) is not int or case not in partition:
                    self.fail(text, "a jump table where the explored compile branches otherwise")
                self.conditions.append(condition)
                self.known[condition] = case
        # The dispatch reads the index and the table only: the five records
        # carry that dataflow (the index reaches a branch through the flags,
        # as a conditional branch's operands do) with label-free values.
        pointer = ("jump-table", partition)
        entry = ("jump-entry", partition, case)
        rows = [({index}, {destination}, "alu"), (set(), {table}, "literal"),
                ({destination, table}, {destination}, "alu"), ({destination}, {destination}, "alu"),
                ({destination}, set(), "branch")]
        for offset, (reads, writes, kind) in enumerate(rows):
            record = Record(pc + offset, self.instructions[pc + offset][2], kind, reads, writes)
            record.flags_written = offset in (0, 2)
            self.records.append(record)
        self.regs[table], self.regs[destination] = pointer, entry
        self.derived.discard(table)
        self.derived = (self.derived | {destination}) if derived else (self.derived - {destination})
        self.flags, self.flags_derived = ("jump-table", value, case), derived
        return targets[case]

    def jump_register(self, operand, text, record):
        name = register(operand)
        if name is None:
            self.fail(text, "unsupported jump operand")
        record.kind, record.reads = "return", {name}
        if self.regs[name] == ("entry", "lr"):
            return self.finish(text, record)
        self.fail(text, "computed jumps are not modelled")


# ---------------------------------------------------------------- callee interfaces

ROM_BASE = 0x08000000
MAX_CALLEE_BYTES = 0x4000
MAX_CALLEE_DEPTH = 8
MAX_CALLEES = 64
UNKNOWN_INTERFACE = (frozenset(ARGUMENT_REGISTERS), frozenset())

# BIOS calls through an exact `svc #n; bx lr` wrapper.  The BIOS code is not in the
# cartridge ROM, so its registers come from GBATEK ("BIOS Arithmetic Functions",
# "BIOS Memory Copy", "BIOS Decompression Functions", "BIOS Rotation/Scaling
# Functions", "BIOS Sound Functions"): n -> (name, input registers).  Only the calls the
# ROM has such a wrapper for are listed.  No register is asserted overwritten, as in
# bios_cpuset_fill_profile.ConditionalVolatileInterfaces, so a value a call may leave
# alone stays live.
BIOS_CALLS = {
    0x06: ("Div", ("r0", "r1")),
    0x08: ("Sqrt", ("r0",)),
    0x0A: ("ArcTan2", ("r0", "r1")),
    0x0B: ("CpuSet", ("r0", "r1", "r2")),
    0x0C: ("CpuFastSet", ("r0", "r1", "r2")),
    0x0E: ("BgAffineSet", ("r0", "r1", "r2")),
    0x0F: ("ObjAffineSet", ("r0", "r1", "r2", "r3")),
    0x11: ("LZ77UnCompWram", ("r0", "r1")),
    0x12: ("LZ77UnCompVram", ("r0", "r1")),
    0x2A: ("SoundGetJumpList", ("r0",)),
}
# kit#165 (Executor.bios_frame_arguments): the inputs of BIOS_CALLS that GBATEK documents as memory
# addresses ("Source address", "Destination address", "Pointer to ..."); every other input is a number
# (Div's and ArcTan2's operands, Sqrt's, CpuSet's and CpuFastSet's length/mode, the affine calls' counts
# and ObjAffineSet's offset).  KeptMemberStores.bios_premise names the same inputs.
BIOS_ADDRESS_ARGUMENTS = {
    0x0B: ("r0", "r1"),
    0x0C: ("r0", "r1"),
    0x0E: ("r0", "r1"),
    0x0F: ("r0", "r1"),
    0x11: ("r0", "r1"),
    0x12: ("r0", "r1"),
    0x2A: ("r0",),
}
BIOS_NAME = "bios-call-inputs-v1"
BIOS_PREMISE = "a BIOS call reads no argument register GBATEK does not list as its input"


class BiosCalls(list):
    """the BIOS wrappers whose GBATEK interface a passed check used, for record()"""
    bios_calls = True


def argument_dataflow(instructions, entry, returns, callee=None):
    """(reads, writes, exact) of a callee's CFG {position: (reads, writes, successors, call target)}:
    the argument registers some path from entry reads before writing them, and those every path writes
    before a return site; ``callee(target)`` gives a call's own (reads, writes, exact).  RomInterfaces
    and the boot image routines of rom-table-call-v1 (volatile_table_calls) share it."""
    arguments = frozenset(ARGUMENT_REGISTERS)
    written_at, pending, reads, ends, exact = {entry: frozenset()}, [entry], set(), None, True
    while pending:
        position = pending.pop()
        read, write, successors, target = instructions[position]
        if target is not None:
            read, write, inner = callee(target)
            exact = exact and inner
        # the must-written sets only shrink, so each revisit can only add reads
        written = written_at[position]
        reads |= (read & arguments) - written
        written = written | (write & arguments)
        if position in returns:
            ends = written if ends is None else ends & written
        for successor in successors:
            merged = written_at[successor] & written if successor in written_at else written
            if written_at.get(successor) != merged:
                written_at[successor] = merged
                pending.append(successor)
    return frozenset(reads), ends or frozenset(), exact


class RomInterfaces:
    """which of r0-r3 an indexed Thumb callee reads, derived from its ROM bytes.

    For `bl func_XXXXXXXX` the callee is the indexed Thumb function at that
    address (the name is what the byte match links it to).  Its CFG comes
    from analyze.refine_function over the indexed span, and a dataflow pass
    over that CFG finds
    * reads: the argument registers some path reads before writing them, and
    * writes: the argument registers every path overwrites before returning.
    Register effects are capstone's (pushes and stores count as reads).  A
    call inside the callee reads what its own callee reads, transitively, and
    writes what that callee writes on every path; recursion, more than
    MAX_CALLEE_DEPTH levels or MAX_CALLEES callees analysed for one called
    name (the budget restarts per name, so the budget spent on earlier calls
    no longer cuts later ones short), a CFG that does not close, a word
    switch, an unindexed or non-Thumb target, and anything else this
    does not model give UNKNOWN_INTERFACE (reads r0-r3, writes none), so the
    analysis fails closed.  A register the callee never reads cannot carry
    information into it, and one it overwrites on every path carries none
    out, so a dead load in such a register is dead across the call.
    Only ROM bytes and the function index are used, never source.
    """

    def __init__(self, rom, functions, bios=False, data_symbols=None):
        self.rom, self.functions = rom, functions
        self.cache, self.budget, self.names, self.inexact = {}, MAX_CALLEES, {}, {}
        # bios: answer exact BIOS wrappers from BIOS_CALLS (compare() retries with it);
        # seen: the wrappers a run met, used: those it answered from the table
        self.bios, self.bios_seen, self.bios_used = bios, set(), {}
        # rom-table-call-v1 (volatile_table_calls): the data symbols' mapped addresses, or None
        self.data_symbols = data_symbols

    def with_bios(self):
        """a fresh instance that answers exact BIOS wrappers from BIOS_CALLS"""
        return RomInterfaces(self.rom, self.functions, bios=True, data_symbols=self.data_symbols)

    def bios_wrapper(self, address):
        """the BIOS_CALLS number of an indexed Thumb `svc #n; bx lr` at address, or None"""
        offset = address - ROM_BASE
        if address % 2 or not 0 <= offset <= len(self.rom) - 4 or \
                self.rom[offset + 1] != 0xDF or self.rom[offset + 2:offset + 4] != b"\x70\x47" or \
                self.rom[offset] not in BIOS_CALLS:
            return None
        rows = [row for row in self.functions if isinstance(row, dict) and isinstance(row.get("rom"), str)
                and int(row["rom"], 16) == address]
        return self.rom[offset] if len(rows) == 1 and rows[0].get("mode") == "thumb" else None

    def bios_record(self):
        return BiosCalls(f"func_{address:08X} SWI {number:#04x} {BIOS_CALLS[number][0]} reads "
                         "{" + ", ".join(BIOS_CALLS[number][1]) + "}" for address, number in
                         sorted(self.bios_used.items()))

    def __call__(self, name):
        """(reads, writes) for a callee name, or None when nothing could be derived.

        None keeps the strict rule (the call reads r0-r3).  The answer is
        fixed per name on first use, so every compile of the function sees
        the same interface whatever the budget does later.
        """
        found = re.fullmatch(r"func_([0-9A-F]{8})", name)
        if found is None:
            return None
        if name not in self.names:
            self.inexact = {}
            self.budget = MAX_CALLEES
            summary = self.summary(int(found[1], 16), ())[:2]
            self.names[name] = None if summary == UNKNOWN_INTERFACE else summary
        return self.names[name]

    def summary(self, address, active):
        """(reads, writes, exact); exact is False when a bound, not the code, decided"""
        if address in self.cache:
            return self.cache[address] + (True,)
        if address in self.inexact:
            # an over-approximation, so reusing it within one top-level
            # call is sound and keeps revisits from spending the budget
            return self.inexact[address] + (False,)
        if address in active or len(active) >= MAX_CALLEE_DEPTH or self.budget <= 0:
            return UNKNOWN_INTERFACE + (False,)
        number = self.bios_wrapper(address)
        if number is not None:
            self.bios_seen.add(address)
            if self.bios:
                _, reads = BIOS_CALLS[number]
                self.bios_used[address] = number
                self.cache[address] = (frozenset(reads), frozenset())
                return self.cache[address] + (True,)
        self.budget -= 1
        try:
            instructions, entry, returns = self.control_flow(address)
        except Exception:       # anything unmodelled fails closed
            self.cache[address] = UNKNOWN_INTERFACE
            return UNKNOWN_INTERFACE + (True,)
        reads, writes, exact = argument_dataflow(instructions, entry, returns,
                                                 lambda target: self.summary(target, active + (address,)))
        result = (reads, writes)
        (self.cache if exact else self.inexact)[address] = result
        return result + (exact,)

    def control_flow(self, address):
        """({position: (reads, writes, successors, call target)}, entry, return sites)"""
        from capstone import CS_ARCH_ARM, CS_MODE_THUMB, Cs     # before analyze, which exits without it
        from capstone.arm_const import ARM_OP_IMM
        import analyze
        offset = address - ROM_BASE
        if address % 2 or not 0 <= offset < len(self.rom):
            raise SemanticError("callee outside the ROM")
        data = bytes(self.rom[offset:offset + MAX_CALLEE_BYTES])
        refined = analyze.refine_function(data, address, self.functions, max_bytes=len(data),
                                          max_instructions=len(data) // 2,
                                          rom_end=ROM_BASE + len(self.rom))
        if not refined["cfg_closed"] or refined["mode"] != "thumb" or refined["word_switches"]:
            raise SemanticError("callee CFG does not close")
        calls = {int(call["site"], 16): int(call["target"], 16) for call in refined["calls"]}
        returns = {int(site, 16) for site in refined["returns"]}
        engine = Cs(CS_ARCH_ARM, CS_MODE_THUMB)
        engine.detail = True
        instructions = {}
        for start, stop in refined["code_ranges"]:
            start, stop = int(start, 16), int(stop, 16)
            position = start
            while position < stop:
                instruction = next(engine.disasm(data[position - address:stop - address], position,
                                                 count=1), None)
                if instruction is None:
                    raise SemanticError("undecodable callee instruction")
                size, mnemonic = instruction.size, instruction.mnemonic
                read, write = (frozenset(instruction.reg_name(r) for r in registers)
                               for registers in instruction.regs_access())
                following = [position + size]
                if position in returns:
                    following = []
                elif mnemonic == "bl":
                    if position not in calls:
                        raise SemanticError("callee BL is not an indexed call")
                elif mnemonic == "b" or (mnemonic[:1] == "b" and mnemonic[1:] in INVERSE):
                    operands = instruction.operands
                    if len(operands) != 1 or operands[0].type != ARM_OP_IMM:
                        raise SemanticError("unmodelled callee branch")
                    following = [operands[0].imm] + (following if mnemonic != "b" else [])
                elif "pc" in write:
                    raise SemanticError("unmodelled callee transfer")
                instructions[position] = (read, write, following, calls.get(position))
                position += size
            if position != stop:
                raise SemanticError("callee code range ends inside an instruction")
        if len(instructions) != refined["instrs"] or set(calls) - set(instructions) or \
                returns - set(instructions) or address not in instructions or \
                any(successor not in instructions
                    for _, _, successors, _ in instructions.values() for successor in successors):
            raise SemanticError("callee CFG and decoding disagree")
        return instructions, address, returns


class HelperCalls(list):
    """the software-double helpers a passed check called, each with its checked interface, for record()"""
    software_double_calls = True


DOUBLE_NAME = "software-double-call-interface-v1"


class DoubleHelpers:
    """kit#616: the pinned software-double helpers a call may reach by name, and their interfaces.

    DOUBLE_INTERFACES fixes how many words each helper takes from r0-r3 and how many it returns
    from r0 (a double or a 64-bit integer is two words).  Nothing about a helper is taken on
    trust from that table.  On the first helper call the profile's verify_identity pins every body
    of the binary64 closures to the ROM and proves them, and on the first call of __muldi3 or
    __divdi3 prove_wide_closure does the same for the wide-integer closure: callee-saved registers
    and sp restored, a return to the entry lr, no stack read at or above the entry sp and no write
    outside the helper's own frame (__divdi3's computed __clz_tab loads stay unconstrained there).
    Then RomInterfaces reads the helper's pinned body: it must read exactly its argument registers
    and write at least its result registers on every path (the result count is the C type's; the
    ROM can show only that those registers are written).  Anything else, or an interface that
    cannot be derived, refuses the call.  The result words are opaque values of the call and its
    compared arguments; no IEEE arithmetic is modelled.
    """

    def __init__(self, rom, mapping, index):
        import json
        import software_double_profile as double
        self.rom_image, self.mapping, self.index = rom, mapping, index
        self.words = dict(DOUBLE_INTERFACES)
        self.addresses = {**double.OPERATIONS, **double.WIDE_OPERATIONS}
        self.rom = RomInterfaces(rom, json.loads(mapping))
        self.wide = set(double.WIDE_OPERATIONS)
        self.pinned, self.checked, self.used = {}, {}, set()

    def pin(self, closure):
        import software_double_profile as double
        if closure not in self.pinned:
            proof = double.prove_wide_closure if closure == "wide" else double.verify_identity
            try:
                proof(self.rom_image, self.mapping, self.index)
                self.pinned[closure] = True
            except ValueError as error:
                self.pinned[closure] = f"the software-double helpers are not pinned to this ROM: {error}"
        if self.pinned[closure] is not True:
            raise SemanticError(self.pinned[closure])

    def interface(self, name):
        """(argument words, result words, reads, writes) of a helper, or SemanticError"""
        self.pin("binary64")
        if name in self.wide:
            self.pin("wide")
        if name not in self.checked:
            arguments, results = self.words[name]
            derived = self.rom(f"func_{self.addresses[name]:08X}")
            if derived is None:
                raise SemanticError(f"the ROM interface of {name} cannot be derived")
            reads, writes = derived
            if reads != frozenset(f"r{n}" for n in range(arguments)) or \
                    not {f"r{n}" for n in range(results)} <= writes:
                raise SemanticError(
                    f"the ROM code of {name} reads {{{', '.join(sorted(reads))}}} and writes "
                    f"{{{', '.join(sorted(writes))}}}, not its {arguments}-word arguments and "
                    f"{results}-word result")
            self.checked[name] = (arguments, results, reads, writes)
        self.used.add(name)
        return self.checked[name]

    def record(self):
        return HelperCalls(
            f"{name} {self.checked[name][0]} in, {self.checked[name][1]} out (reads "
            f"{{{', '.join(sorted(self.checked[name][2]))}}} writes {{{', '.join(sorted(self.checked[name][3]))}}})"
            for name in sorted(self.used))


# ---------------------------------------------------------------- comparison

def explore(name, function, signatures, label, layout, interfaces=None, *,
            _capture_load_provenance=False):
    paths, pending = [], [[]]
    executor = (LOOP_INDUCTION.get() or {}).get(name, Executor)
    while pending:
        decisions = pending.pop()
        try:
            path = executor(name, function, signatures, label, layout, interfaces).run(
                decisions, _capture_load_provenance=_capture_load_provenance)
        except NeedDecision as error:
            pending += [decisions + [option] for option in error.options]
            continue
        paths.append(path)
        if len(paths) > MAX_PATHS:
            raise BoundExceeded(f"{name} has more than {MAX_PATHS} paths; the semantic check is bounded", name)
    return paths


def replay(name, function, signatures, label, decisions, layout, interfaces=None, *,
           _capture_load_provenance=False):
    executor = (LOOP_INDUCTION.get() or {}).get(name, Executor)
    try:
        return executor(name, function, signatures, label, layout, interfaces).run(
                decisions, _capture_load_provenance=_capture_load_provenance)
    except NeedDecision:
        raise SemanticError(f"{name}: the stripped compile branches where the real one does not")


def describe(record):
    return f"`{record.text}` (instruction {record.index + 1})"


def propose_kept(path, layout, outside=None):
    """kit#165 (kept_member_stores): the store ordinals the first run's trace proposes to keep, each a
    store event of exactly a pinned member whose next store event that is not apart from it (with
    outside, apart()'s test of a named access) is a store of exactly that member, with no other event
    between (a proposal only: the run again decides)"""
    symbol, size, pinned = layout
    ordinals, chosen = path.store_events, set()
    for position, event in enumerate(path.trace):
        if event[0] != "store" or pinned.get(object_offset(event[2], symbol, size)) != event[1]:
            continue
        for later in path.trace[position + 1:]:
            if later[0] != "store":
                break
            if later[1:3] == event[1:3]:
                chosen.add(ordinals[position])
                break
            if not apart(event[2], event[1], later[2], later[1], outside):
                break
    return chosen


def kept_member_stores(name, function, signatures, layout, interfaces, path, capture, kept_instructions):
    """kit#165 (kept-member-stores-v1, only in its pass): path, or the same path run again with
    the stores the volatile qualifier keeps left out of its trace; kept_instructions collects
    their instructions.

    Only a pinned object that the pass's data symbol map places wholly in ordinary RAM (EWRAM or
    IWRAM, KeptPass.ordinary) keeps a store; for any other the path is compared as it is.  A
    store to exactly a pinned member is kept when the next store that may reach its bytes is a
    store of exactly that member (the stripped compile drops the first as dead; 0x08137CC4 stores
    its window members twice, with other members between).  The first run's trace only proposes
    them (each store event whose following events up to such a store are stores to other bytes,
    apart).  The run again (Executor.store, load) is the proof, checked here on its own memory:
    a kept store is followed, before any call, by a store of exactly its member, every store
    between them is apart from it (other bytes of the pinned object, a frame slot, or a name the
    map places in ordinary RAM outside the pinned object: KeptPass.outside, so no I/O register
    store that may start a DMA), and every trace event between them is a store, so no call,
    escape, frame read or return sees it; a load that may read its bytes but is not an exact
    re-read (which forwards the stored value, as for any store) has already refused, under the
    same test of a named load.  The run again must keep every store proposed and give the same
    kinds of events in the same order as the first run, less the kept ones (their addresses and
    values are not compared: its own trace is the one compared with the stripped compile's).  The
    kept stores remain store records, so each still needs
    its own read-modify-write load, and the permuted compile still sees them (perturbation_check
    explores its own paths)."""
    symbol, size, _ = layout
    state = KEPT_PASS.get()
    if state is None or not state.ordinary(symbol, size):
        return path
    outside = state.outside(symbol, size)
    trace, ordinals = path.trace, path.store_events
    chosen = propose_kept(path, layout, outside)
    if not chosen:
        return path
    executor = Executor(name, function, signatures, "real", layout, interfaces)
    executor.kept = frozenset(chosen)
    try:
        again = executor.run(list(path.decisions), _capture_load_provenance=capture)
    except NeedDecision:
        raise SemanticError(f"{name}: the real compile run again with kept volatile member stores branches "
                            "where it did not") from None
    dropped = {position for position, ordinal in ordinals.items() if ordinal in chosen}
    if len(executor.kept_stores) != len(chosen) or \
            [event[0] for event in again.trace] != [event[0] for position, event in enumerate(trace)
                                                   if position not in dropped]:
        raise SemanticError(f"{name}: the real compile run again with kept volatile member stores does not "
                            "repeat its first run")
    memory = executor.memory
    for index, moment, instruction in executor.kept_stores:
        _, width, address, _, _, _, _ = memory[index]
        for later in range(index + 1, len(memory)):
            entry = memory[later]
            if entry[0] == "call":
                raise SemanticError(f"{name}: a call follows the kept volatile member store at instruction "
                                    f"{instruction + 1} before the store that overwrites it")
            if entry[0] != "store":
                continue
            if (entry[1], linear(entry[2])) == (width, linear(address)):
                if any(event[0] != "store" for event in again.trace[moment:executor.store_times[later]]):
                    raise SemanticError(f"{name}: an event other than a store follows the kept volatile "
                                        f"member store at instruction {instruction + 1} before the store "
                                        "that overwrites it")
                break
            if not apart(address, width, entry[2], entry[1], outside):
                raise SemanticError(f"{name}: a store that may reach the bytes of the kept volatile member store "
                                    f"at instruction {instruction + 1} precedes the store that overwrites it")
        else:
            raise SemanticError(f"{name}: the kept volatile member store at instruction {instruction + 1} is "
                                "never overwritten on its path")
        kept_instructions.add(instruction)
    return again


def object_offset(address, symbol, size):
    constant, terms = linear(address)
    if terms == {("sym", symbol): 1}:
        offset = signed32(constant)
        return offset if -4 < offset < size else None
    return None


def dead(records, position, destination, relied=None):
    """True if overwritten before any use, False if used, or the call record
    whose source-supplied prototype leaves the register's use unknown.

    relied, if given, collects the calls crossed only because their ROM
    interface shows the callee does not read the register."""
    for record in records[position + 1:]:
        if destination in record.guarded:
            return record
        if destination in record.reads:
            return False
        if relied is not None and record.derived and destination in ARGUMENT_REGISTERS:
            relied.add(record)
        if destination in record.writes:
            return True
    return True


def separated_or_store(records, position, address, width):
    """Recognise one live same-member OR scheduled after its insertion read.

    The deliberately bounded shape is prior member read, immediate mask,
    dead insertion read, OR, same-member store. The prior read is still an
    ordinary counterpart of the stripped compile; this only explains the
    separate dead insertion read. Trace replay and member permutation remain
    mandatory in the public comparison path.
    """
    if position < 2 or position + 2 >= len(records):
        return None
    prior, mask, insertion, update, store = records[position - 2:position + 3]
    if prior.kind != "load" or prior.signed or prior.address != address or prior.width != width or \
            insertion.kind != "load" or insertion.signed or \
            insertion.address != address or insertion.width != width or \
            mask.kind != "alu" or not mask.immediate or \
            update.kind != "alu" or update.alu_operation != "orr" or \
            store.kind != "store" or store.address != address or store.width != width:
        return None
    source = next(iter(prior.writes))
    discarded = next(iter(insertion.writes))
    if mask.writes & prior.writes or insertion.writes & (prior.writes | mask.writes) or \
            dead(records, position, discarded, set()) is not True or \
            update.writes != {store.value_register} or \
            update.writes & (store.reads - {store.value_register}):
        return None
    sources = update.alu_sources
    other = [(reg, value) for reg, value in sources if reg != source]
    if len(sources) != 2 or sum(reg == source for reg, _ in sources) != 1 or \
            len(other) != 1 or other[0][0] not in mask.writes or \
            type(other[0][1]) is not int or not 0 < other[0][1] < (1 << (8 * width)):
        return None
    # Neither the live member value nor the update result may have another
    # consumer. In particular, an address or later store is not this update.
    for reg in prior.writes | update.writes:
        if dead(records, position + 2, reg, set()) is not True:
            return None
    flags_live = update.flags_written
    for step in records[position + 3:]:
        if flags_live and step.kind == "branch" and not step.unconditional:
            return None
        if step.flags_written:
            flags_live = False
    return position + 2


def live(records, position, step):
    """does what step computes reach a use along this path?

    Its registers are followed forward through register operations and
    loads until one reaches a store outside the frame (value or address), an
    argument register a call's prototype names, or a conditional branch
    (through flags). A frame store, a push, a return, an overwrite or the
    end of the path ends a value's life, so a read that is itself dead does
    not make step live (a returned or spilled value is refused,
    conservatively).
    """
    tainted, flags = set(step.writes), step.flags_written
    for later in records[position + 1:]:
        if later.kind == "branch" and not later.unconditional and flags:
            return True
        uses = later.reads & tainted
        # only the prototype's arguments are compared; an authenticated
        # local fill compares the bytes behind r0, not the pointer
        unseen = later.guarded | ({"r0"} if later.local_fill_premise else set())
        if later.kind == "call" and uses - unseen:
            return True
        if later.kind == "store" and uses and not is_stack(later.address):
            return True                  # a frame slot is no use unless it escapes
        tainted -= later.writes
        if uses and later.kind in ("alu", "load"):
            tainted |= later.writes
        if later.flags_written:
            flags = bool(uses) and later.kind == "alu"
        if not tainted and not flags:
            return False
    return False


def spill_reload(records, position):
    """kit#165: the store a word reload of a fixed frame slot provably reloads, or None.

    The load must be an unsigned `ldr rX, [sp, #k]`, and the nearest earlier
    record that may write the slot must be a word store to exactly sp + k
    whose value the load's executor value equals.  Between them no store
    overlaps the slot, no store goes through another frame address, no push,
    pop, loop cut or sp adjustment lies, and a call counts only through the
    executor: a frame slot a call might have written reads back as a value
    of its own, never as the stored one.  So the reload returns the spilled
    value exactly, as a register copy would.

    kit#582: an unsigned `ldrb`/`ldrh` of the same word's low bytes, too.  Thumb
    has no sp-based byte or halfword load, so agbcc reloads through a copy of sp
    (0x080D3208: `mov r1, sp; ldrh r1, [r1, #8]`): one base register whose
    executor address is the fixed slot sp + k.  The nearest earlier record that
    may write any byte of the word must be the same word store, and the load's
    executor value its low bytes, under the conditions above.  Only
    narrow_spill_reload gives a byte or halfword load that value (with the
    policy off the executor refuses the load), so this needs no switch of
    its own.
    """
    record = records[position]
    if record.kind != "load" or record.signed or record.address is None or not is_stack(record.address):
        return None
    if record.width == 4:
        if record.reads != {"sp"}:
            return None
    elif record.width not in (1, 2) or len(record.reads) != 1:
        return None
    slot = signed32(linear(record.address)[0])
    for earlier in reversed(records[:position]):
        if earlier.kind in ("push", "pop", "loop") or "sp" in earlier.writes:
            return None
        if earlier.kind != "store":
            continue
        if not is_stack(earlier.address):
            if carries(earlier.address, SP):
                return None
            continue
        start = signed32(linear(earlier.address)[0])
        if start == slot and earlier.width == 4:
            return earlier if truncate(earlier.value, 8 * record.width) == record.value else None
        if start < slot + 4 and slot < start + earlier.width:
            return None
    return None


def read_modify_write_store(records, position, address, width):
    """the position of the store this dead load belongs to, or None.

    agbcc computes a volatile bit-field store's value before the
    read-modify-write load; the only instructions it leaves between that
    load and the `strb`/`strh` are immediate `mov`s and arithmetic on known
    constants (its own value - `mov #128; lsl #1` for a halfword 0x100 - or
    a later store's hoisted constant in 08050D50) and register copies or
    literal loads (08122C6C copies the address).  Apart from an immediate
    `mov`, a copy or literal load must write a register whose value reaches
    the store's operands (its value or address register) through copies,
    and constant arithmetic must reach the store's value register.
    Unconditional jumps may lead to a shared store along this already
    executed path; they read no flags or registers and produce no effects.
    Path-proven register OR with zero is a value-preserving copy; its register
    reads and arithmetic flags remain live in the semantic replay.
    The scheduler may also move unrelated register operations in (0813F934:
    `movs r0, #0; mov r8, r0` for a later value, then the store's literal):
    an operation outside the backward slice of the store's operands is
    admitted if it is register-only, live (its result reaches a store, a
    call or a conditional branch along the path - see live) and writes
    neither a register the store reads nor sp/pc. No instruction in between
    may read the dead value before it is overwritten, and every operation in
    the slice must still be one of the forms above, so the store's address
    is built before the load.
    The stored value may also be finished after it (080EA6F4: `ldrb r2, [r3];
    orrs r0, r1; strb r0, [r3]` for `sym.x = f(2) | 0x40`): a register ALU
    operation in the store's slice is admitted if it feeds the value
    register only, not the address registers, writes neither an address
    register nor sp/pc, and its flags reach no conditional branch; the
    constants, copies and literal loads it reads may sit there too.  Its
    inputs cannot carry the loaded value, because no step in the window may
    read it, so the stored value is the one the stripped compile computes
    before the store; the comparison still checks it.
    A spill reload may sit there too (kit#165; 0813F22C: `ldrh r0, [r5, #10];
    movs r2, #0; ldr r3, [sp, #8]; strh r3, [r5, #10]`): agbcc's reload pass
    puts it just before the store that uses it.  It must reload exactly what
    the nearest earlier store to its slot wrote (spill_reload), and feed only
    the store's value register through copies; it never builds the address.
    Not before a store of the member's all-ones value, though: agbcc may
    fold that store's own load away (081175D4 keeps it), so a dead load
    before one may be planted, and the window keeps the narrower rules above
    rather than admitting scheduled-in work.
    A same-member OR may follow its insertion read only under the separate
    bounded authentication in separated_or_store.
    Anything else in between - arithmetic feeding the store's address,
    another memory access, a call or a conditional branch - refuses.
    The store must have the load's width and address on every explored path.
    """
    separated = separated_or_store(records, position, address, width)
    if separated is not None:
        return separated
    between, places, loaded = [], [], set(records[position].writes)
    for later in range(position + 1, len(records)):
        record = records[later]
        if record.kind == "branch" and record.unconditional:
            continue
        if record.kind == "store":
            if record.width != width or record.address != address:
                return None
            def feeding(registers, through_all=False):
                """the steps whose result reaches registers through copies
                (through any register operation if through_all)"""
                live, found = set(registers), set()
                for step in reversed(between):
                    if step.writes & live:
                        found.add(step.index)
                        live -= step.writes
                        if step.copy or through_all:
                            live |= step.reads
                return found
            operands, value = feeding(record.reads), feeding({record.value_register})
            slice_ = feeding(record.reads, through_all=True)
            addressing = record.reads - {record.value_register}
            value_slice = feeding({record.value_register}, through_all=True) - \
                feeding(addressing, through_all=True)
            all_ones = record.value == (1 << 8 * width) - 1
            if all_ones:
                value_slice = set()
            for place, step in zip(places, between):
                if step.immediate:
                    continue
                if step.index in slice_ and step.kind == "alu" and not (step.copy or step.constant):
                    # 080EA6F4 (`ldrb r2, [r3]; orrs r0, r1; strb r0, [r3]`):
                    # arithmetic on values the load cannot reach (no step
                    # here reads it) that builds the stored value only, not
                    # the address, and whose flags have no conditional reader
                    if step.index not in value_slice or step.writes & (addressing | {"sp", "pc"}):
                        return None
                    # Conditional branches are the only flag readers the
                    # executor models: ADC/SBC and the like fail closed there
                    # as unsupported instructions.
                    if step.flags_written:
                        for after in records[place + 1:]:
                            if after.kind == "branch" and not after.unconditional:
                                return None
                            if after.flags_written:
                                break
                    continue
                if step.kind == "load" and (all_ones or step.index not in value):
                    return None                      # a spill reload feeds the stored value only
                if step.index not in slice_:
                    # scheduled in from unrelated code (0813F934: `movs r0, #0;
                    # mov r8, r0`): a pure register operation that feeds no
                    # operand of the store, leaves its registers alone and
                    # is live - its result or its flags have a later reader
                    if all_ones or step.writes & (record.reads | {"sp", "pc"}) or \
                            not live(records, place, step):
                        return None
                elif step.kind == "load":
                    continue                         # a spill reload of the value (kit#165), above
                elif not (step.kind == "literal" or step.copy or step.constant):
                    return None                      # the store's operands are built before the load
                elif step.constant and not step.copy and step.kind != "literal":
                    if step.index not in value | value_slice:
                        return None                  # constant arithmetic builds the stored value
                elif step.index not in operands | value_slice:
                    return None
            return later
        # no memory access but a literal-pool load or a spill reload (kit#165),
        # no call or conditional branch, and the dead value is never read, even
        # by unrelated code (dead() already ensures that; this is defence in depth)
        if record.kind == "load" and spill_reload(records, later) is not None and \
                not record.reads & loaded:
            loaded -= record.writes
            between.append(record)
            places.append(later)
            continue
        if record.kind not in ("alu", "literal") or record.reads & loaded:
            return None
        loaded -= record.writes
        between.append(record)
        places.append(later)
    return None


class TypedCopies(list):
    """kit#375, rule T: the typed copies of the object and their premise, a tagged result part"""


class CompilerMemcpyCalls(list):
    """kit#410: (instruction index, byte count) of each call to agbcc's own memcpy (compiler_memcpy),
    a tagged result part"""


class StoredTestRereads(list):
    """kit#375, rule R4: the stored-value test re-reads, a tagged result part"""


class OperandReads(list):
    """kit#165, R2: the `|= ALL_ONES` operand reads a variant compile proves, a tagged result part"""


class SpillReloads(list):
    """kit#165: the dead loads whose read-modify-write window holds a spill reload,
    a tagged result part"""


class KeptStores(list):
    """kit#165: the instructions of the kept member stores (kept_member_stores), a tagged result part"""


class BiosFrameArguments(list):
    """kit#165: the BIOS calls whose frame arguments compared by their owning local
    (Executor.bios_frame_arguments), a tagged result part"""


class BranchConstants(list):
    """branch_constants: the stores of a register the branch after `cmp rN, #K` proved equal to K, a
    tagged result part"""


class WholeObjectArguments(list):
    """kit#375, rule U: the admitted whole-object arguments of a function, a tagged
    result part (record() lists it after the positional ones)"""


class NarrowReloads(list):
    """kit#582: (compile, instruction indices) of the word spills each compile reloads by
    their low bytes (narrow_spill_reload), a tagged result part"""


class ForwardedRereads:
    """the three forwarded re-read rules (chained_reread, forwarded_constant_update and
    ordinary_store_reread) as one policy: enabled = False leaves every forwarded re-read a
    counterpart the stripped compile must pair, and record() prints premise once for each
    function that lists such a re-read"""

    enabled = True
    premise = ("the member is ordinary memory and nothing writes it between the forwarding store "
               "and its re-read (no interrupt, DMA or other asynchronous write), so the re-read "
               "returns the stored value, which the stripped compile reuses")


FORWARDED_REREADS = ForwardedRereads()


def chained_reread(records, position, pinned_width):
    """is this load the re-read of `a = (b = v)` with volatile `b`?

    The forwarding store of the load's width to the same member must be the
    immediately preceding memory access, with only register arithmetic in
    between, and the value must reach the next pinned store through copies.
    Unknown values may also undergo constant addition/subtraction or negation
    when every such operation feeds a store of the load's width. These
    operations are bijective modulo that width, so the read remains live.
    Constant-derived arithmetic and narrowing this extended chain refuse;
    apart from that store's own read-modify-write load no memory access,
    call or branch may intervene, and the value is used nowhere else.
    Extended chains also refuse later branches: overwritten registers do
    not prove their arithmetic flags dead.
    pinned_width maps an address to its pinned member's width, or None.
    """
    load = records[position]
    earlier = position - 1
    while earlier >= 0 and records[earlier].kind in ("alu", "literal"):
        earlier -= 1
    if earlier < 0 or records[earlier].kind != "store" or records[earlier].width != load.width or \
            records[earlier].address != load.address:
        return False
    tracked, store, loads = set(load.writes), None, []
    arithmetic, between = set(), []
    for record in records[position + 1:]:
        if store is None:
            if record.kind == "store":
                if record.width != pinned_width(record.address) or \
                        record.value_register not in tracked or \
                        (record.reads - {record.value_register}) & tracked or \
                        any(address != record.address for address in loads) or len(loads) > 1:
                    return False
                if arithmetic:
                    if record.width != load.width:
                        return False
                    live, feeding = {record.value_register}, set()
                    for step in reversed(between):
                        if step.writes & live:
                            feeding.add(step.index)
                            live = (live - step.writes) | step.reads
                    if not arithmetic <= feeding:
                        return False
                store = record
                continue
            if record.kind == "load" and not record.reads & tracked:
                loads.append(record.address)
            elif record.kind not in ("alu", "literal"):
                return False
            elif record.reads & tracked:
                if record.copy and record.reads <= tracked:
                    pass
                elif not isinstance(load.value, int) and record.affine_source in tracked and \
                        record.reads & tracked == {record.affine_source}:
                    arithmetic.add(record.index)
                else:
                    return False
                between.append(record)
                tracked |= record.writes
                continue
            between.append(record)
        elif record.reads & tracked or (arithmetic and record.kind == "branch"):
            return False
        tracked -= record.writes
        if not tracked and not arithmetic:
            break
    return store is not None




COMPARISONS = ("cmp", "cmn", "tst")


def stored_value_test_reread(records, position, pinned_width):
    """kit#375, rule R4: is this load the re-read of `sym.m--; if (sym.m == 0)` with volatile m?

    C makes the test read the member again after the update's store, and
    without the qualifier agbcc tests the stored value instead.  The load is
    forwarded (the executor gives it the stored value), so it is covered by
    the forwarded re-reads' premise, and:
    - it is an unsigned load of a pinned member at that member's width;
    - the nearest earlier record other than a register operation or a
      literal load is a store of the same width to the same address, and
      nothing between changes the store's address registers (step 3
      requires that store's own read-modify-write load);
    - its value, through unchanged register copies, is read by exactly one
      comparison (`cmp`, `cmn` or `tst`), with only register operations and
      literal loads before it;
    - that comparison's flags reach a conditional branch before any other
      flag write, any other record or any other read of the value;
    - after the branch the value and its copies may be read only as the
      value register of a store (not its address) or by unchanged copies,
      until each is overwritten, with no loop cut first and no conditional
      branch on a copy's flags.  agbcc reuses a register a branch proved
      equal to a constant for later stores of that constant (08057578 stores
      the tested r2, known zero, three times after `bldy_lo == 0`); those
      stores are compared with the stripped compile's like every store.
    The branch condition itself is compared with the stripped compile's, as
    every condition is, so only the extra read is left to explain.
    """
    load = records[position]
    if load.kind != "load" or load.signed or not load.forwarded or load.width != pinned_width(load.address):
        return False
    earlier = position - 1
    while earlier >= 0 and records[earlier].kind in ("alu", "literal"):
        earlier -= 1
    if earlier < 0:
        return False
    prior = records[earlier]
    if prior.kind != "store" or prior.width != load.width or prior.address != load.address:
        return False
    address_registers = prior.reads - {prior.value_register}
    if any(step.writes & address_registers for step in records[earlier + 1:position]):
        return False
    tracked, compared, branched, copied_flags = set(load.writes), False, False, False
    for step in records[position + 1:]:
        uses = step.reads & tracked
        if branched:
            # after the test: only stores of the value and unchanged copies of it
            if step.kind == "loop" or (step.kind == "branch" and not step.unconditional and copied_flags):
                return False
            if step.flags_written:
                copied_flags = False
            if uses:
                operand = re.search(r"\[([^\]]*)\]", step.text)
                addressing = {register(part.strip()) for part in operand[1].split(",")} - {None} \
                    if operand else None
                if step.kind == "store" and uses == {step.value_register} and addressing is not None and \
                        not addressing & tracked:
                    pass
                elif step.kind == "alu" and step.copy and step.reads <= tracked:
                    tracked |= step.writes
                    copied_flags = step.flags_written
                    continue
                else:
                    return False
            tracked -= step.writes
            if not tracked:
                return True
            continue
        if step.kind == "branch":
            if step.unconditional or not compared:
                return False
            branched = True
            tracked -= step.writes
            if not tracked:
                return True
            continue
        if step.kind not in ("alu", "literal"):
            return False
        comparison = step.text.split()[0] in COMPARISONS and not step.writes
        if compared:
            # nothing between the comparison and its branch may read the value or write flags
            if uses or step.flags_written:
                return False
        elif uses and comparison:
            compared = True
        elif uses:
            if not step.copy or not step.reads <= tracked:
                return False
            tracked |= step.writes
            continue
        tracked -= step.writes
        if not tracked and not compared:
            return False
    return branched


def ordinary_store_reread(records, position, pinned_width, ordinary_address):
    """An exact forwarded pinned value copied into one ordinary store.

    This plain assignment case does not extend arithmetic chains. The
    immediately preceding memory access must be the exact forwarding store,
    with no call, branch, other memory access or address-register mutation
    between. Only unchanged register copies can consume the re-read, every
    such copy must feed the one same-width ordinary destination, and neither
    the value nor flags derived from a copy may have another consumer.
    """
    load = records[position]
    earlier = position - 1
    while earlier >= 0 and records[earlier].kind in ("alu", "literal"):
        earlier -= 1
    if earlier < 0:
        return False
    prior = records[earlier]
    if prior.kind != "store" or prior.width != load.width or prior.address != load.address or \
            load.width != pinned_width(load.address):
        return False
    address_registers = prior.reads - {prior.value_register}
    if any(step.writes & address_registers for step in records[earlier + 1:position]):
        return False
    tracked, consumers, between = set(load.writes), set(), []
    stored, flags_live = False, False
    for step in records[position + 1:]:
        uses = step.reads & tracked
        if step.kind == "branch" and not step.unconditional and flags_live:
            return False
        if stored:
            if uses:
                return False
        elif step.kind == "store":
            if step.width != load.width or not ordinary_address(step.address) or \
                    step.value_register not in tracked or \
                    (step.reads - {step.value_register}) & tracked:
                return False
            live, feeding = {step.value_register}, set()
            for dependency in reversed(between):
                if dependency.writes & live:
                    feeding.add(dependency.index)
                    live = (live - dependency.writes) | dependency.reads
            if not consumers <= feeding:
                return False
            stored = True
        elif step.kind not in ("alu", "literal"):
            return False
        elif uses:
            if not step.copy or not step.reads <= tracked:
                return False
            consumers.add(step.index)
        if step.flags_written:
            flags_live = bool(uses)
        tracked -= step.writes
        if uses and not stored:
            tracked |= step.writes
        if not stored:
            between.append(step)
    return stored

def forwarded_constant_update(records, position, pinned_width):
    """A forwarded constant may feed one actual OR update of the same member.

    Unlike chained assignment, this is a same-member read/update/store. The
    exact-width prior constant store must still be in force: no intervening
    store or call, and its address registers cannot change. Ordinary loads
    before the re-read remain full executor records and are checked normally
    by provenance, replayed conditions and observable trace equality.

    The re-read must feed one non-neutral constant OR, and only that update
    and value copies may consume it before the exact same member is stored.
    Every consumer must feed that store. Afterwards neither the value nor
    its flags may be consumed. An independent flag writer can kill flags;
    calls count with their actual conservative register interfaces.
    """
    load = records[position]
    if type(load.value) is not int or load.width != pinned_width(load.address):
        return False
    earlier = position - 1
    while earlier >= 0 and records[earlier].kind in ("alu", "literal", "load", "branch"):
        earlier -= 1
    if earlier < 0:
        return False
    prior = records[earlier]
    if prior.kind != "store" or prior.address != load.address or prior.width != load.width or \
            type(prior.value) is not int or prior.value != load.value:
        return False
    address_registers = prior.reads - {prior.value_register}
    for step in records[earlier + 1:position]:
        if step.writes & address_registers or \
                (step.kind == "load" and pinned_width(step.address) is not None):
            return False
    tracked, consumers, between = set(load.writes), set(), []
    updated, stored, flags_live, extra_loads = False, False, False, 0
    for step in records[position + 1:]:
        uses = step.reads & tracked
        if step.kind == "branch" and not step.unconditional and flags_live:
            return False
        if stored:
            if uses:
                return False
        elif step.kind == "store":
            if not updated or step.address != load.address or step.width != load.width or \
                    step.value_register not in tracked or \
                    (step.reads - {step.value_register}) & tracked or step.value == load.value:
                return False
            live, feeding = {step.value_register}, set()
            for dependency in reversed(between):
                if dependency.writes & live:
                    feeding.add(dependency.index)
                    live = (live - dependency.writes) | dependency.reads
            if not consumers <= feeding or extra_loads != 1:
                return False
            stored = True
        elif step.kind == "load":
            if step.address != load.address or step.width != load.width or step.signed or \
                    uses or step.writes & tracked or extra_loads:
                return False
            # The member store's separate insertion read must really be dead.
            here = records.index(step)
            if dead(records, here, next(iter(step.writes)), set()) is not True or \
                    read_modify_write_store(records, here, load.address, load.width) is None:
                return False
            extra_loads += 1
        elif step.kind == "branch":
            if not step.unconditional:
                return False
        elif step.kind not in ("alu", "literal"):
            return False
        elif uses:
            sources = step.alu_sources
            other = [value for reg, value in sources if reg not in tracked]
            copy = step.copy and sources and all(type(value) is int and value == 0
                                                 for value in other)
            update = (not updated and step.alu_operation == "orr" and len(uses) == 1 and
                      len(other) == 1 and type(other[0]) is int and
                      0 < other[0] < (1 << (8 * load.width)) and
                      (load.value | other[0]) != load.value)
            if not copy and not update:
                return False
            updated |= update
            consumers.add(step.index)
        if step.flags_written:
            flags_live = bool(uses)
        tracked -= step.writes
        if uses and not stored:
            tracked |= step.writes
        if not stored:
            between.append(step)
    return stored

def paired_counterparts(mine, theirs, optional):
    """the positions in mine of the optional entries left unpaired when mine pairs up, in order,
    with theirs; None if it does not.

    mine and theirs are compare_function's pairing keys for the real compile's counterparts and
    the stripped compile's loads (kit#378), and optional[i] says whether mine[i] is a forwarded
    re-read.  Two entries pair only if their keys are equal.  Every other entry and every
    stripped load must be paired; an optional one may pair or stay unpaired, and stays
    unpaired where both are possible, as before the alignment.
    """
    rows, columns = len(mine), len(theirs)
    # able[i][j]: mine[i:] pairs up with theirs[j:]
    able = [[False] * (columns + 1) for _ in range(rows + 1)]
    able[rows][columns] = True
    for i in range(rows - 1, -1, -1):
        for j in range(columns, -1, -1):
            able[i][j] = (optional[i] and able[i + 1][j]) or \
                (j < columns and mine[i] == theirs[j] and able[i + 1][j + 1])
    if not able[0][0]:
        return None
    skipped, j = set(), 0
    for i in range(rows):
        if optional[i] and able[i + 1][j]:
            skipped.add(i)
        else:
            j += 1
    return skipped


def canonical_versions(value, events):
    """value with each event it names (a memory version or a call's result) renumbered through
    events, a caller's map from this compile's trace positions to the positions of the trace it
    compared; a SemanticError if it names an event the map drops"""
    if not isinstance(value, tuple) or not value:
        return value
    def renumber(index):
        if index not in events:
            raise SemanticError("a load reads a version from an event its caller's trace pairing removed")
        return events[index]
    if value[0] == "load" and len(value) == 4:
        version = value[3]
        if version != "entry":
            if not (isinstance(version, tuple) and len(version) == 2 and type(version[1]) is int):
                raise SemanticError("a load reads a memory version its caller's trace pairing cannot renumber")
            version = (version[0], renumber(version[1]))
        return ("load", value[1], canonical_versions(value[2], events), version)
    if value[0] in ("ret", "clobber") and len(value) >= 2:
        if type(value[1]) is not int:
            raise SemanticError("a load depends on a raw call result its caller's trace pairing "
                                "cannot renumber")
        # a helper's clobber that may keep its register's old value carries that value last
        return (value[0], renumber(value[1])) + tuple(canonical_versions(part, events) for part in value[2:])
    return tuple(canonical_versions(part, events) for part in value)


# kit#165, R2: match.py sets a callable(rewrite) -> the assembly of the addressed source compiled
# with rewrite applied to its preprocessed text, for the `|= ALL_ONES` variant compiles
OPERAND_READ_COMPILE = contextvars.ContextVar("all_ones_or_variant_compile", default=None)


def all_ones_or_statements(text, symbol, declaration):
    """[(offset of `|=`, member, line, member offset)] for every statement `symbol.member |= C;`
    of the (preprocessed) text whose integer constant C is the pinned member's all-ones value"""
    from plausible import C_TOKEN, integer_literal, strip_comments_and_strings
    plain = strip_comments_and_strings(text)
    layout, _ = members(declaration)
    widths = {name: width for _, name, _, width, qualified in layout if qualified}
    offsets = {name: offset for _, name, offset, _, qualified in layout if qualified}
    tokens = [(m[0], m.start()) for m in C_TOKEN.finditer(plain)]
    found = []
    for k in range(len(tokens) - 5):
        words = [token for token, _ in tokens[k:k + 6]]
        if words[0] != symbol or words[1:2] != ["."] or words[2] not in widths or words[3] != "|=" or \
                words[5] != ";" or k == 0 or tokens[k - 1][0] not in (";", "{", "}", ")", "else", ":"):
            continue
        if integer_literal(re.sub(r"[uU]$", "", words[4])) == (1 << 8 * widths[words[2]]) - 1:
            found.append((tokens[k + 3][1], words[2], plain.count("\n", 0, tokens[k][1]) + 1,
                          offsets[words[2]]))
    return found


def operand_read_anchors(real_assembly, preprocessed, symbol, declaration):
    """{(function, instruction index): description} of the `symbol.member |= ALL_ONES` operand
    reads (kit#165, R2) that a variant compile proves.

    For each such statement the source is compiled once more with that `|=`
    written `=` (OPERAND_READ_COMPILE).  The variant must compile to the
    real code with exactly one instruction taken out, an `ldrb` or `ldrh`:
    the statement's own operand read, which `=` does not make.  Literal
    pools and the text outside the functions must not change.  A statement
    whose variant differs in any other way, or a load two statements claim,
    explains nothing.
    """
    compile_variant = OPERAND_READ_COMPILE.get()
    statements = all_ones_or_statements(preprocessed, symbol, declaration)
    if compile_variant is None or not statements:
        return {}
    real, real_outside = parse_assembly(real_assembly)
    anchors, claimed = {}, set()
    for number, (_, member, line, member_offset) in enumerate(statements):
        def rewrite(text, number=number):
            found = all_ones_or_statements(text, symbol, declaration)
            if len(found) != len(statements):
                raise SemanticError("the `|=` variant compile reads a different preprocessed text")
            at = found[number][0]
            return text[:at] + " =" + text[at + 2:]
        assembly = compile_variant(rewrite)
        variant, variant_outside = parse_assembly(assembly)
        if sorted(variant) != sorted(real) or normalised(variant_outside) != normalised(real_outside):
            continue
        removed = []
        for name in sorted(real):
            mine = [(m, o) for m, o, _ in real[name][0]]
            theirs = [(m, o) for m, o, _ in variant[name][0]]
            if mine == theirs and real[name][2] == variant[name][2]:
                continue
            index = next((i for i, (a, b) in enumerate(zip(mine, theirs)) if a != b), len(theirs))
            if len(mine) != len(theirs) + 1 or mine[:index] + mine[index + 1:] != theirs or \
                    mine[index][0] not in ("ldrb", "ldrh") or real[name][2] != variant[name][2]:
                removed = None
                break
            # two identical loads in a row: either can be the one taken out, and the operand
            # read is the first (the store's own read-modify-write load sits next to the store)
            while index > 0 and mine[index - 1] == mine[index]:
                index -= 1
            removed.append((name, index))
        if not removed or len(removed) != 1:
            continue
        if removed[0] in claimed:
            anchors.pop(removed[0], None)
            continue
        claimed.add(removed[0])
        anchors[removed[0]] = (f"`{symbol}.{member} |=` at preprocessed line {line} (variant `=` code SHA-256 "
                               f"`{sha256(assembly.encode('utf-8')).hexdigest()}`)", member_offset)
    return anchors


def all_ones_operand_read(records, position, address, width):
    """is the load at position followed at once by the read-modify-write load of a store of
    the member's all-ones value (the operand read of `|= ALL_ONES`, kit#165 R2)?"""
    if position + 1 >= len(records):
        return False
    inner = records[position + 1]
    if inner.kind != "load" or inner.signed or inner.address != address or inner.width != width:
        return False
    store = read_modify_write_store(records, position + 1, address, width)
    return store is not None and records[store].value == (1 << 8 * width) - 1


def compare_function(name, real_function, stripped_function, signatures, symbol, size, pinned,
                     interfaces=None, unloaded_all_ones=False, *, _ordered_trace_check=None,
                     _capture_load_provenance=False, operand_reads=None, typed=False, narrowed_perturbed=None):
    def pinned_width(address):
        """the width of the pinned member that starts at address, or None"""
        return pinned.get(object_offset(address, symbol, size))

    import volatile_tested_update as tested_update
    tested = set()          # loads explained by volatile_tested_update

    def where(address):
        offset = object_offset(address, symbol, size)
        return f"{symbol}+{offset:#x}" if offset is not None else show(address)

    paths = explore(name, real_function, signatures, "real", (symbol, size, pinned), interfaces,
                    _capture_load_provenance=_capture_load_provenance)
    # kit#165, kept-member-stores-v1 (its pass only): the kept stores' instructions, the BIOS frame calls
    kept_instructions, bios_frames = set(), set()
    if KEPT_PASS.get() is not None and (LOOP_INDUCTION.get() or {}).get(name) is None:
        paths = [kept_member_stores(name, real_function, signatures, (symbol, size, pinned), interfaces, path,
                                    _capture_load_provenance, kept_instructions) for path in paths]
    read_modify_write, chained, unloaded, relied, updates, ordinary, conditional, indirect = \
        (set() for _ in range(8))
    whole = set()           # kit#375, rule U: the admitted whole-object arguments
    reloads = set()         # kit#165: dead loads whose window holds a spill reload
    tests = set()           # kit#375, rule R4: stored-value test re-reads
    copies = set()          # kit#375, rule T: the typed copies
    block_moves = set()     # kit#410: agbcc's own memcpy calls, (index, byte count)
    constants = set()       # branch_constants: stores of a branch-proven constant
    operands = set()        # kit#165, R2: `|= ALL_ONES` operand reads a variant compile proves
    # kit#582: the word spills each compile reloads by their low bytes (narrow_spill_reload)
    narrowed = {"real": set(), "stripped": set()}
    forwarded_updates = False        # a forwarded constant update was classified on some path so far
    premised = False                 # some path relied on FRAME_READ_PREMISES (either compile)
    for number, path in enumerate(paths, 1):
        records = path.records
        for call in records:
            if call.local_fill_premise:
                conditional.add(call.derived + ": " + call.local_fill_premise)
            if call.indirect:
                indirect.add(call.indirect)
            if getattr(call, "bios_frame", None):
                bios_frames.add(call.bios_frame)
            if getattr(call, "whole_object", None):
                whole.add(call.whole_object)
            if getattr(call, "narrowed_reload", False):
                narrowed["real"].add(call.index)
            if getattr(call, "copy_destination", None) is not None:
                binding = COMPILER_COPY.get()
                copies.add(f"`{symbol}` saved to {show(call.copy_destination)} by the compiler's memcpy at "
                           f"instruction {call.index + 1}, bound to func_{binding['helper']:08X} by "
                           f"{binding['selector']}; premise: the copy at {show(call.copy_destination)} is read "
                           "only by member, through this function's typed declaration (no other function, "
                           "and no pointer this function does not derive from its base, reads it)")
            if getattr(call, "compiler_memcpy", None) is not None:
                block_moves.add((call.index, call.compiler_memcpy))
        # 4. a store must not write back the value it read from the same byte, unless the
        # branch just after `cmp rN, #K` proved its register equal to K on this path
        # (branch_constants): then it stores the constant K, which is what the value is
        for record in records:
            if record.kind == "store" and pinned_width(record.address) and record.self_assignment:
                if record.branch_constant is None:
                    raise SemanticError(f"{name}: {describe(record)} writes back the value it read "
                                        f"from {where(record.address)} (a load/store self-assignment)")
                constant, compare, branch, taken = record.branch_constant

                def said(record):
                    return f"`{' '.join(record.text.split())}` (instruction {record.index + 1})"
                constants.add(f"{said(record)} stores {record.value_register} = "
                              f"{constant & ((1 << 8 * record.width) - 1):#x} to {where(record.address)}, "
                              f"proved by {said(compare)} and the {'taken' if taken else 'untaken'} "
                              f"{said(branch)}")
        # 2. classify every load of the object in the real compile
        counterparts, explained_stores = [], set()
        classified_dead_reads = set()
        optional = {}       # id(forwarded re-read) -> the set that lists it if the pairing skips it
        candidates = set()      # volatile_tested_update: skipped only where the stripped compile lacks them
        for position, record in enumerate(records):
            if record.kind == "loop":
                # volatile_loop_induction (kit#137): the code after a loop cut runs once per
                # iteration, so the loads are compared segment by segment
                counterparts.append(LOOP_CUT + (record,))
                continue
            if record.kind != "load" or object_offset(record.address, symbol, size) is None:
                continue
            destination = next(iter(record.writes))
            if record.width == pinned_width(record.address) and not record.signed:
                crossed = set()
                verdict = dead(records, position, destination, crossed)
                if verdict is True:
                    for call in crossed:
                        if call.conditional_interface:
                            conditional.add(call.derived + ": " + call.conditional_interface)
                        else:
                            relied.add(call.derived + " reads {" + ", ".join(sorted(call.interface[0])) +
                                       "} writes {" + ", ".join(sorted(call.interface[1])) + "}")
                if isinstance(verdict, Record) and verdict.derived:
                    evidence = ("under its explicit conditional interface" if verdict.conditional_interface
                                else "from its ROM code")
                    raise SemanticError(
                        f"{name}: {describe(record)} loads {where(record.address)} into "
                        f"{destination}, which {verdict.derived} reads before writing it ({evidence}) "
                        "although its prototype does not name it; the load must be "
                        "overwritten before the call")
                if isinstance(verdict, Record):
                    raise SemanticError(
                        f"{name}: {describe(record)} loads {where(record.address)} into "
                        f"{destination}, which {describe(verdict)} might take as an argument its "
                        "prototype does not name; no prototype is trusted to list every argument, "
                        "so the load must be overwritten before the call")
                if verdict:
                    store = read_modify_write_store(records, position, record.address, record.width)
                    anchor = (operand_reads or {}).get((name, record.index))
                    if store is None and anchor and anchor[1] == object_offset(record.address, symbol, size) and \
                            all_ones_operand_read(records, position, record.address, record.width):
                        # the operand read of `|= ALL_ONES`; the next load is its store's own
                        operands.add(f"instruction {record.index + 1}: {anchor[0]}")
                        classified_dead_reads.add(record.index)
                        continue
                    # one store explains one load; a second dead load in the
                    # window already refuses, so the second test is defence in depth
                    if store is None or store in explained_stores:
                        raise SemanticError(
                            f"{name}: {describe(record)} is a dead load of {where(record.address)} "
                            "that is not directly followed by a store to the same member (only "
                            "constants, the store's own operand copies, register operations "
                            "that neither read the load nor feed the store, and arithmetic that "
                            "builds only the stored value may sit between them); only the "
                            "read-modify-write load of a member store is the qualifier's "
                            "documented effect")
                    explained_stores.add(store)
                    read_modify_write.add(record.index)
                    if any(step.kind == "load" for step in records[position + 1:store]):
                        reloads.add(record.index)
                    classified_dead_reads.add(record.index)
                    continue
                # A forwarded re-read is an optional counterpart (kit#378): it is explained,
                # and listed, only where the stripped compile has no load to pair it with.
                forwarded = record.forwarded and FORWARDED_REREADS.enabled
                if forwarded and chained_reread(records, position, pinned_width):
                    optional[id(record)] = chained
                elif forwarded and forwarded_constant_update(records, position, pinned_width):
                    optional[id(record)] = updates
                    forwarded_updates = True
                elif forwarded and ordinary_store_reread(
                        records, position, pinned_width,
                        lambda address: object_offset(address, symbol, size) is None):
                    optional[id(record)] = ordinary
                elif forwarded and stored_value_test_reread(records, position, pinned_width):
                    optional[id(record)] = tests
                # not under a caller's own trace pairing (the overwritten-store composition),
                # whose record would not print the rule's premise
                elif _ordered_trace_check is None and \
                        tested_update.tested_update_reread(records, position, pinned_width):
                    candidates.add(id(record))
            counterparts.append((record.width, record.signed, where(record.address), record))
        # 3. every store to a pinned member carries its read-modify-write load
        for position, record in enumerate(records):
            if record.kind != "store":
                continue
            offset = object_offset(record.address, symbol, size)
            if offset is None or not any(start < offset + record.width and offset < start + width
                                         for start, width in pinned.items()):
                continue
            if record.width == pinned.get(offset) and position not in explained_stores and \
                    unloaded_all_ones and record.value == (1 << 8 * record.width) - 1:
                # agbcc's combine folds `(ior (mem/v x) all-ones)` to the
                # constant and so drops this store's own load; only the
                # member's all-ones value can lose it.  The permuted compile
                # (perturbation_check, which unloaded_all_ones requires) has
                # already shown that this store follows its member's name.
                unloaded.add(record.index)
                continue
            if record.width != pinned.get(offset) or position not in explained_stores:
                raise SemanticError(f"{name}: {describe(record)} stores to {where(record.address)} "
                                    "without the read-modify-write load of a volatile member store")
        # 1. the stripped compile behaves the same on this path
        other = replay(name, stripped_function, signatures, "stripped", path.decisions, (symbol, size, pinned),
                       interfaces, _capture_load_provenance=_capture_load_provenance)
        narrowed["stripped"].update(r.index for r in other.records if getattr(r, "narrowed_reload", False))
        premised = premised or getattr(path, "premised", False) or getattr(other, "premised", False)
        if typed:
            # kit#375, rules P and T: a typeof carries the qualifier off the object, onto the
            # typed pointer's target or the typed copy, and only loads of `symbol + k` are paired
            # above.  So every other load on the path, frame loads included, must be one the
            # stripped compile makes, in the same order, by width, signedness, address and value:
            # a read the qualifier added (a planted `(void)copy.m`, a re-read the stripped compile
            # merges, a read through a pointer before its binding) has no counterpart.
            mine_reads, their_reads = foreign_loads(path, symbol, size), foreign_loads(other, symbol, size)
            if [read[:4] for read in mine_reads] != [read[:4] for read in their_reads]:
                index = next((i for i, (a, b) in enumerate(zip(mine_reads, their_reads)) if a[:4] != b[:4]),
                             min(len(mine_reads), len(their_reads)))
                shown = f"`{mine_reads[index][4]}`" if index < len(mine_reads) else "none"
                raise SemanticError(f"{name}: a load outside {symbol}, {shown}, is not the stripped compile's "
                                    f"load there (path {number}); with a typed pointer or copy every load must "
                                    "be one the stripped compile makes, in order")
        if forwarded_updates:
            # Ordinary reads crossed by the distinct forwarding proof are not
            # discarded: require their complete ordered provenance in both
            # compiles, even when their destinations would otherwise be dead.
            def ordinary_reads(candidate):
                return [(r.width, r.signed, r.address, r.value) for r in candidate.records
                        if r.kind == "load" and object_offset(r.address, symbol, size) is None]
            if ordinary_reads(path) != ordinary_reads(other):
                raise SemanticError(f"{name}: same-member constant update crosses different "
                                    f"ordinary load provenance (path {number})")
        if other.conditions != path.conditions:
            raise SemanticError(f"{name}: the real and stripped compiles branch on different "
                                f"conditions (path {number})")
        mine_trace, other_trace = path.trace, other.trace
        events = None, None     # each compile's map from its trace positions to the compared trace's
        if _ordered_trace_check is not None:
            checked = _ordered_trace_check(path, other, classified_dead_reads)
            mine_trace, other_trace = checked[:2]
            if len(checked) > 2:
                events = tuple(checked[2:4])
            elif (list(mine_trace), list(other_trace)) != (list(path.trace), list(other.trace)):
                raise SemanticError(f"{name}: a caller's trace pairing changed the traces without "
                                    f"mapping their events (path {number})")
        if other_trace != mine_trace:
            for index, (mine, theirs) in enumerate(zip(mine_trace + [None] * len(other_trace),
                                                       other_trace + [None] * len(mine_trace))):
                if mine != theirs:
                    break
            raise SemanticError(f"{name}: the real and stripped compiles differ in observable "
                                f"behaviour (path {number}, event {index + 1}: real "
                                f"{show_event(mine)}, stripped {show_event(theirs)})")
        loads = [r for r in other.records
                 if r.kind == "loop" or r.kind == "load" and object_offset(r.address, symbol, size) is not None]
        theirs = [LOOP_CUT if r.kind == "loop" else (r.width, r.signed, where(r.address)) for r in loads]

        def placed(record, renumbered):
            # what a pair must agree on beyond address and width (kit#378): the executor value,
            # so both loads read the same value in ordinary memory, and the number of trace events
            # (stores, calls, escapes, returns, loop markers) before the load, so neither crosses
            # one to reach the other
            value, event = getattr(record, "value", None), getattr(record, "event", None)
            if renumbered is None or event is None:
                return value, event
            try:
                value = canonical_versions(value, renumbered)
            except SemanticError as error:
                raise SemanticError(f"{name}: {describe(record)}: {error} (path {number})") from None
            return value, sum(1 for position in renumbered if position < event)

        mine_keys = [entry[:3] + placed(entry[3], events[0]) for entry in counterparts]
        their_keys = [entry + placed(load, events[1]) for entry, load in zip(theirs, loads)]
        skipped = paired_counterparts(mine_keys, their_keys,
                                      [id(entry[3]) in optional for entry in counterparts])
        if skipped is None and candidates:
            # volatile_tested_update, only where the pairing above fails: its candidates
            # become optional counterparts too, listed as tested-update re-reads
            widened = {**optional, **{key: tested for key in candidates}}
            skipped = paired_counterparts(mine_keys, their_keys,
                                          [id(entry[3]) in widened for entry in counterparts])
            if skipped is not None:
                optional = widened
        if skipped is not None:
            for position in skipped:
                optional[id(counterparts[position][3])].add(counterparts[position][3].index)
            continue
        kept = [position for position, entry in enumerate(counterparts) if id(entry[3]) not in optional]
        mine = [counterparts[position][:3] for position in kept]
        if mine == theirs:
            # every load lines up by address and width, but a pair differs in value or position
            for position, key in zip(kept, their_keys):
                record = counterparts[position][3]
                if mine_keys[position][3] != key[3]:
                    raise SemanticError(f"{name}: {describe(record)} loads {counterparts[position][2]}, and the "
                                        "stripped compile's load there reads a different value; the qualifier "
                                        "added a read")
                if mine_keys[position][4] != key[4]:
                    raise SemanticError(f"{name}: {describe(record)} loads {counterparts[position][2]}, and the "
                                        "stripped compile's load there lies across a store or call from it; the "
                                        "qualifier added a read")
            raise SemanticError(f"{name}: the real and stripped compiles' loads of {symbol} do not pair up "
                                f"(path {number})")
        counterparts = [counterparts[position] for position in kept]
        if mine != theirs:
            index = next((i for i, (a, b) in enumerate(zip(mine, theirs)) if a != b), min(len(mine), len(theirs)))
            if index < len(mine) and mine[index] == LOOP_CUT and \
                    not (index < len(theirs) and theirs[index] != LOOP_CUT):
                # a loop cut where the stripped compile has none: never two equal traces
                raise SemanticError(f"{name}: the real and stripped compiles reach a loop cut after different "
                                    f"loads (path {number})")
            if index < len(mine) and mine[index] != LOOP_CUT:
                raise SemanticError(f"{name}: {describe(counterparts[index][3])} loads "
                                    f"{counterparts[index][2]}, which the stripped compile does not "
                                    "load there; the qualifier added a read")
            raise SemanticError(f"{name}: the stripped compile loads {theirs[index][2]} where the real "
                                "one does not")
    result = (len(paths), sorted(read_modify_write), sorted(chained), sorted(unloaded), sorted(relied))
    # tagged like the tested-update re-reads, so record() finds it after the positional parts
    tail = ((WholeObjectArguments(sorted(whole)),) if whole else ()) + \
        ((SpillReloads(sorted(reloads)),) if reloads else ()) + \
        ((StoredTestRereads(sorted(tests)),) if tests else ()) + \
        ((TypedCopies(sorted(copies)),) if copies else ()) + \
        ((CompilerMemcpyCalls(sorted(block_moves)),) if block_moves else ()) + \
        ((OperandReads(sorted(operands)),) if operands else ()) + \
        ((BranchConstants(sorted(constants)),) if constants else ()) + \
        ((KeptStores(sorted(kept_instructions)),) if kept_instructions else ()) + \
        ((BiosFrameArguments(sorted(bios_frames)),) if bios_frames else ())
    if narrowed_perturbed is not None:
        narrowed["layout-perturbed"] = set(narrowed_perturbed)
    if any(narrowed.values()):
        tail += (NarrowReloads((label, sorted(indices)) for label, indices in narrowed.items()),)
    if premised:
        result += (sorted(updates), sorted(ordinary), sorted(conditional), sorted(indirect),
                   list(FRAME_READ_PREMISES))
        # the tested-update re-reads stay tagged after the positional parts, so record() finds them
        return result + (tested_update.Rereads(sorted(tested)),) + tail if tested else result + tail
    if tested:
        # tagged, so record() finds it after whatever optional parts precede it
        return result + (sorted(updates), sorted(ordinary), sorted(conditional), sorted(indirect),
                         tested_update.Rereads(sorted(tested))) + tail
    if indirect:
        return result + (sorted(updates), sorted(ordinary), sorted(conditional), sorted(indirect)) + tail
    if conditional:
        return result + (sorted(updates), sorted(ordinary), sorted(conditional)) + tail
    if ordinary:
        return result + (sorted(updates), sorted(ordinary)) + tail
    return result + (sorted(updates),) + tail if updates else result + tail


def show_event(event):
    if event is None:
        return "nothing"
    if event[0] == "store":
        return f"store{event[1] * 8} {show(event[2])} <- {show(event[3])}"
    if event[0] == "call":
        target = event[1] if isinstance(event[1], str) else show(event[1][1]) if event[1][0] == "via" \
            else str(event[1])
        # volatile_loop_induction adds the registers the callee may read beyond its prototype
        unnamed = "".join(f", {register} {show(value)}" for part in event[3:] if part[:1] == ("unnamed",)
                          for register, value in part[1:])
        return f"call {target}({', '.join(show(a) for a in event[2])})" + \
            (f" with {unnamed[2:]}" if unnamed else "")
    if event[0] == "frame-read":
        return f"frame read{event[2] * 8} {show(event[1])} after {show_stores(event[3])}"
    if event[0] == "escape":
        return "frame escape {" + ", ".join(f"{offset:+#x}: {show(value)}" for offset, value in event[1]) + "}" + \
            (f" after {show_stores(event[2])}" if len(event) > 2 else "")
    if event[0] in ("loop", "back-edge", "saved", "join", "join-end"):
        return f"{event[0]} {event[1:]}"        # volatile_loop_induction
    return "return" + (f" {show(event[1])}" if len(event) > 1 else "")


def show_stores(stores):
    return "[" + ", ".join(
        f"store{item[2] * 8} {show(item[1])} <- {show(item[3])}" if item[0] == "store" else
        "{" + ", ".join(f"{offset:+#x}: {show(part)}" for offset, part in item[1]) + "}"
        for item in stores) + "]"


def normalised(lines):
    names = {}
    return [re.sub(r"\.L\d+\b", lambda m: names.setdefault(m[0], f".L#{len(names)}"), line)
            for line in lines]


def remap(expression, atom, mapping):
    """expression with every `symbol + pinned offset` replaced by its moved offset.

    Trace events are walked structurally, so containers reach here as well as
    values: a zero-argument call's argument tuple and an escape with no
    local frame bytes are both `()`.  An empty tuple holds no address and is
    its own image; the caller compares it exactly, element for element.
    """
    if not isinstance(expression, tuple) or not expression:
        return expression
    if expression[0] == "lin":
        constant, terms = linear(expression)
        if terms == {atom: 1} and signed32(constant) in mapping:
            return make_linear(mapping[signed32(constant)], terms)
        return make_linear(constant, {remap(term, atom, mapping): c for term, c in terms.items()})
    if expression == atom and 0 in mapping:
        return make_linear(mapping[0], {atom: 1})
    return tuple(remap(part, atom, mapping) if isinstance(part, tuple) else part for part in expression)


def foreign_loads(path, symbol, size):
    """kit#375: the path's loads outside `symbol + k`, frame loads included, in order:
    (width, signed, address, value, text)"""
    return [(record.width, record.signed, record.address, record.value, record.text) for record in path.records
            if record.kind == "load" and (record.address is None or
                                          object_offset(record.address, symbol, size) is None)]


def copy_offset(address, copy, size):
    """the constant offset of address inside the typed copy at copy, or None"""
    if address is None:
        return None
    constant, terms = linear(address)
    base, base_terms = linear(copy)
    if terms != base_terms:
        return None
    offset = signed32(constant - base)
    return offset if 0 <= offset < size else None


def remap_copy(expression, copy, mapping):
    """remap() for the typed copy at copy: `copy + pinned offset` takes its moved offset"""
    if not isinstance(expression, tuple) or not expression:
        return expression
    base, base_terms = linear(copy)
    if expression[0] == "lin" or expression == copy or (base == 0 and linear(expression)[1] == base_terms):
        constant, terms = linear(expression)
        if terms == base_terms and signed32(constant - base) in mapping:
            return make_linear(base + mapping[signed32(constant - base)], terms)
        if expression[0] != "lin":
            return expression
        return make_linear(constant, {remap_copy(term, copy, mapping): c for term, c in terms.items()})
    return tuple(remap_copy(part, copy, mapping) if isinstance(part, tuple) else part for part in expression)


def copy_accesses(records, copy, size):
    return [(record.kind, record.width, record.address) for record in records
            if record.kind in ("load", "store") and copy_offset(record.address, copy, size) is not None]


def typed_copy(name, paths, symbol, size, pinned):
    """kit#375, rule T: the one destination of the bound memcpy save of the object in
    this function, or None; and its member rules.

    Every path's saves must agree on one destination.  On every path, an access
    inside the copy must be a load (the copy is only read) at a constant
    offset, of exactly a pinned member at its width wherever it touches pinned
    bytes; an address with the copy's base and another term (a variable
    offset) is refused, and so is the copy's address in a call argument other
    than the save, a stored value or the return value.
    """
    destinations = {record.copy_destination for path in paths for record in path.records
                    if getattr(record, "copy_destination", None) is not None}
    if not destinations:
        return None
    if len(destinations) != 1:
        raise SemanticError(f"{name}: the object is copied to more than one destination")
    copy = destinations.pop()
    base, base_terms = linear(copy)
    for number, path in enumerate(paths, 1):
        for record in path.records:
            if record.kind not in ("load", "store") or record.address is None:
                continue
            constant, terms = linear(record.address)
            if terms != base_terms and all(terms.get(term) == c for term, c in base_terms.items()):
                raise SemanticError(f"{name}: `{record.text}` reaches the typed copy at {show(copy)} at a "
                                    f"variable offset (path {number})")
            offset = copy_offset(record.address, copy, size)
            if offset is None:
                continue
            if record.kind == "store":
                raise SemanticError(f"{name}: `{record.text}` writes the typed copy at {show(copy)}; it is only "
                                    f"saved from {symbol} and read by member (path {number})")
            touched = [start for start, width in pinned.items()
                       if start < offset + record.width and offset < start + width]
            if touched and (touched != [offset] or pinned[offset] != record.width or record.signed):
                raise SemanticError(f"{name}: `{record.text}` reads the typed copy at {show(copy)} other than "
                                    f"as one pinned member at its width (path {number})")
        for event in path.trace:
            values = event[2] if event[0] == "call" and event[1] != "memcpy" else \
                (event[3],) if event[0] == "store" else event[1:] if event[0] == "return" else ()
            for value in values:
                if isinstance(value, (int, tuple)) and copy_offset(value, copy, size) is not None:
                    raise SemanticError(f"{name}: the typed copy's address {show(copy)} escapes in "
                                        f"{show_event(event)} (path {number})")
    return copy


def object_accesses(records, atom):
    # a loop cut (volatile_loop_induction) separates the accesses of each iteration
    return [(record.kind, record.width, record.address) for record in records
            if record.kind == "loop" or record.address is not None and contains(record.address, atom)]


def perturbation_check(name, real_function, perturbed_function, signatures, symbol, size, pinned,
                       mapping, interfaces=None, narrowed=None):
    """the layout-perturbed compile must follow every pinned access, and only those.

    On every path, the real compile's trace, branch conditions and object
    accesses, with each pinned offset X mapped to its permuted offset P(X),
    must equal the perturbed compile's.  The permutation keeps every other
    offset, the size and the alignment, so an access computed from anything
    but a pinned member's name has the same address in both compiles; as
    P(X) != X for every pinned X, it cannot follow the move.  Accesses that
    overlap a pinned member without being exactly it are refused by the
    executor in both compiles, so remapping an access's start is enough.
    narrowed, if given, collects the perturbed compile's kit#582 reloads.
    """
    atom = ("sym", symbol)
    paths = explore(name, real_function, signatures, "real", (symbol, size, pinned), interfaces)
    copy = typed_copy(name, paths, symbol, size, pinned)

    def moved(expression):
        expression = remap(expression, atom, mapping)
        return remap_copy(expression, copy, mapping) if copy is not None else expression
    for number, path in enumerate(paths, 1):
        other = replay(name, perturbed_function, signatures, "layout-perturbed", path.decisions,
                       (symbol, size, pinned), interfaces)
        if narrowed is not None:
            narrowed.update(r.index for r in other.records if getattr(r, "narrowed_reload", False))
        mine = [(kind, width, remap(address, atom, mapping))
                for kind, width, address in object_accesses(path.records, atom)]
        theirs = object_accesses(other.records, atom)
        if copy is not None:
            # kit#375, rule T: every access of the typed copy follows its member as the object's do
            mine_copy = [(kind, width, moved(address)) for kind, width, address in copy_accesses(path.records,
                                                                                                 copy, size)]
            if mine_copy != copy_accesses(other.records, copy, size):
                raise SemanticError(f"{name}: an access to the typed copy at {show(copy)} does not follow its "
                                    f"member when the pinned members move (path {number}); the copy may only "
                                    "be read through its own members")
        if mine != theirs:
            index = next((i for i, (a, b) in enumerate(zip(mine, theirs)) if a != b),
                         min(len(mine), len(theirs)))
            real_access = object_accesses(path.records, atom)[index] if index < len(mine) else None
            if (real_access or ("",))[0] == "loop" or index < len(theirs) and theirs[index][0] == "loop":
                raise SemanticError(f"{name}: the layout-perturbed compile accesses {symbol} a different number "
                                    f"of times between loop cuts (path {number})")
            access = sum(1 for entry in mine[:index + 1] if entry[0] != "loop")
            raise SemanticError(
                f"{name}: an access to {symbol} does not follow its member when the pinned members "
                f"move (path {number}, access {access}: real "
                f"{show(real_access[2]) if real_access else 'none'}, perturbed "
                f"{show(theirs[index][2]) if index < len(theirs) else 'none'}); a pinned member may "
                "only be reached through its own name")
        if [moved(c) for c in path.conditions] != other.conditions or \
                [moved(e) for e in path.trace] != other.trace:
            raise SemanticError(f"{name}: the layout-perturbed compile behaves differently (path "
                                f"{number}); the source depends on where the pinned members are")
    return len(paths)


def compare(real_assembly, stripped_assembly, preprocessed, symbol, declaration, perturbed_assembly,
            interfaces=None):
    """[(function, paths, read-modify-write instructions, chained re-reads)].

    The three compiles are the source as written, with `volatile` stripped
    from the pinned declaration (strip_pinned_volatile) and with its pinned
    members permuted (perturb_pinned).  Raises SemanticError with the reason
    when the real compile differs from the stripped one by anything but the
    qualifier's documented effect, or reaches a pinned member other than
    through its name.  interfaces, if given, is a RomInterfaces: the callees'
    argument registers derived from their ROM code.
    """
    helpers = DOUBLE_HELPERS.get()
    if helpers is not None:
        helpers.used = set()
    results = _compare_with_tables(real_assembly, stripped_assembly, preprocessed, symbol, declaration,
                                   perturbed_assembly, interfaces)
    if helpers is not None and helpers.used:
        calls = helpers.record()
        results = [result + (calls,) for result in results]
    return results


def _compare_with_tables(real_assembly, stripped_assembly, preprocessed, symbol, declaration, perturbed_assembly,
                         interfaces):
    """rom-table-call-v1 (volatile_table_calls, volatile_loop_induction's ROM-table calls): a retry around both
    invocations of _compare_with_bios, the plain comparison and bios-call-inputs-v1's retry.  They run first with
    every call through a function table opaque, the induction's runs noting in `met` the calls whose callee the ROM
    fixes; only where both refused and a run noted such a call are they run once more, in the same order, with those
    calls resolved.  An admission there must name a resolved call, and a refusal there keeps the first refusal, so a
    unit either invocation admits keeps its record.  match.py's escaped-local retry and identical-compile-v1 come
    after this, as after bios-call-inputs-v1's retry."""
    arguments = (real_assembly, stripped_assembly, preprocessed, symbol, declaration, perturbed_assembly, interfaces)
    from volatile_loop_induction import POLICY, TABLE_CALLS
    if POLICY is None or not POLICY.rom_table_calls:
        return _compare_with_bios(*arguments)
    met = set()
    token = TABLE_CALLS.set((False, met))
    try:
        try:
            return _compare_with_bios(*arguments)
        except SemanticError as error:
            if not met:
                raise
            TABLE_CALLS.set((True, None))
            try:
                results = _compare_with_bios(*arguments)
            except SemanticError:
                raise error from None
            if not any(getattr(part, "tables", None) for result in results for part in result):
                raise
            return results
    finally:
        TABLE_CALLS.reset(token)


def _compare_with_bios(real_assembly, stripped_assembly, preprocessed, symbol, declaration, perturbed_assembly,
                       interfaces):
    arguments = (real_assembly, stripped_assembly, preprocessed, symbol, declaration, perturbed_assembly)
    try:
        return _compare_bounded(*arguments, interfaces)
    except SemanticError as error:
        # a refusal that met an exact BIOS wrapper is retried with the wrappers' GBATEK
        # interfaces; a result it passes with names them and the premise (BIOS_CALLS), and
        # a retry that refuses as well leaves the first refusal as it was
        if not isinstance(interfaces, RomInterfaces) or not interfaces.bios_seen or interfaces.bios:
            raise
        widened = interfaces.with_bios()
        try:
            results = _compare_bounded(*arguments, widened)
        except SemanticError:
            raise error from None
        if not widened.bios_used:
            raise
        return [result + (widened.bios_record(),) for result in results]


def _compare_bounded(real_assembly, stripped_assembly, preprocessed, symbol, declaration, perturbed_assembly,
                     interfaces):
    try:
        return _compare_compiles(real_assembly, stripped_assembly, preprocessed, symbol, declaration,
                                perturbed_assembly, interfaces)
    except BoundExceeded as bound:
        # kit#137: only a bound refusal, and only by a proof over every iteration
        from volatile_loop_induction import POLICY
        if POLICY is None:
            raise
        return POLICY.compare(bound, real_assembly, stripped_assembly, preprocessed, symbol, declaration,
                              perturbed_assembly, interfaces)


def _compare_compiles(real_assembly, stripped_assembly, preprocessed, symbol, declaration,
                     perturbed_assembly=None, interfaces=None, *, _ordinary_overwrite=False):
    """compare(), with the perturbation optional so tests can exercise the other rules"""
    size, pinned = pinned_members(declaration)
    from plausible import (declaration_fragments, member_provenance, strip_comments_and_strings,
                           table_void_pointer_parameters, typed_copy_sites, typed_pointer_sites,
                           void_pointer_parameters,
                           whole_object_sites, whole_object_uses)
    code = translation_unit(preprocessed)
    # the member checks read the literals blanked to spaces, not to `0`: a
    # character index (`unknown_48['\x02']`) must not read as `unknown_48[0]`
    plain = strip_comments_and_strings(preprocessed)
    # kit#375, rule U: `sizeof symbol` and `&symbol` as a complete void-pointer argument
    # are the only whole-object uses, read against the unit's own prototypes
    fragments = declaration_fragments(plain)
    # rule P: one typed pointer to the object, bound once to its address
    typed_admitted, typeofs, typed_findings = typed_pointer_sites(plain, symbol, declaration, fragments)
    if not typeofs:
        # rule T: one typed copy in a struct member (typed_copy_sites)
        typed_admitted, typeofs, typed_findings = typed_copy_sites(plain, symbol, declaration)
    if typeofs and _ordinary_overwrite:
        # the overwritten-store composition pairs traces itself and never reaches compare_function's
        # pairing of every foreign load, which a typeof needs
        raise SemanticError("a typed pointer or typed copy of the object is not admitted on the overwritten-store "
                            "composition route")
    admitted = {**whole_object_sites(plain, symbol, fragments), **typed_admitted}
    for _, message in typed_findings + whole_object_uses(plain, symbol, admitted) + member_provenance(
            plain, {"symbol": symbol, "declaration": declaration}, admitted):
        raise SemanticError(f"after preprocessing: {message}")
    real, real_outside = parse_assembly(real_assembly)
    stripped, stripped_outside = parse_assembly(stripped_assembly)
    if sorted(real) != sorted(stripped):
        raise SemanticError("the real and stripped compiles define different functions")
    if normalised(real_outside) != normalised(stripped_outside):
        raise SemanticError("the real and stripped compiles differ outside their functions")
    helpers = DOUBLE_HELPERS.get()
    defined = sorted(set(real) & set(helpers.words)) if helpers is not None else []
    if defined:
        raise SemanticError(f"the source defines {defined[0]}, the name of a pinned software-double helper")
    names = set(real)
    for function in real.values():
        for index, (mnemonic, operands, _) in enumerate(function[0]):
            if mnemonic == "bl" and operands and index not in function[1].far:
                names.add(operands[0])
    # Read declarations from the comment- and string-stripped text, so that
    # braces or semicolons inside a literal cannot fold a real declaration
    # away or expose a forged one.
    scope = file_scope(code)
    signatures = {name: function_signature(scope, name) for name in names}
    for name, (_, arity) in list(signatures.items()):
        if arity is not None and not name.startswith("_call_via_"):
            named_callee_uses(code, scope, name, arity)
    # `bl _call_via_rN`: the prototype is the pointer object's declared type,
    # keyed ("via", object) for every literal-pool symbol (indirect_signature).
    if any(name.startswith("_call_via_") for name in names):
        for function in real.values():
            for pool in function[2].values():
                for word in pool:
                    pointer = global_symbol(word) if not isinstance(word, int) and word[0] != "code" else None
                    if pointer and ("via", pointer) not in signatures:
                        try:
                            bound = set()
                            signatures[("via", pointer)] = indirect_signature(code, scope, pointer, preprocessed,
                                                                              bound)
                            if bound and isinstance(signatures[("via", pointer)], tuple):
                                signatures[(TABLE_LOCALS, pointer)] = tuple(sorted(bound))
                        except SemanticError as error:
                            # kept as the reason, raised only if a call uses it
                            signatures[("via", pointer)] = str(error)
    # kit#375, rule U: which parameters of each callee are `void *` / `const void *`,
    # read from the same declarations as plausible's whole_object_sites (Executor.call)
    for name in sorted(names):
        signatures[(VOID_POINTERS, name)] = void_pointer_parameters(fragments, name)
    for key in [key for key in signatures if isinstance(key, tuple) and key[0] == "via"]:
        signatures[(VOID_POINTERS, key)] = table_void_pointer_parameters(fragments, key[1])
    # kit#375, rule T: the compiler-emitted memcpy the copy80 route bound is
    # `void *memcpy(void *, const void *, size_t)`, and only then
    if COMPILER_COPY.get() is not None and "memcpy" in names and \
            signatures.get("memcpy", (None, None))[1] is None:
        signatures["memcpy"] = (True, 3)
        signatures[(VOID_POINTERS, "memcpy")] = frozenset({0, 1})
    # kit#410: agbcc's own block move takes the same three arguments, untrusted, with no void-pointer
    # parameter, so the object's own address keeps rule T's authenticated route.  Not on the
    # overwritten-store composition route, whose record could not name the calls.
    if not _ordinary_overwrite and compiler_memcpy(names, signatures, preprocessed):
        signatures["memcpy"] = (True, 3)
        signatures[COMPILER_MEMCPY] = True
    narrowed = {}           # kit#582: the perturbed compile's low-byte spill reloads, per function
    if perturbed_assembly is not None:
        _, mapping, _ = perturbed_declaration(declaration)
        perturbed, _ = parse_assembly(perturbed_assembly)
        if sorted(perturbed) != sorted(real):
            raise SemanticError("the real and layout-perturbed compiles define different functions")
        for name in sorted(real):
            perturbation_check(name, real[name], perturbed[name], signatures, symbol, size, pinned,
                               mapping, interfaces, narrowed=narrowed.setdefault(name, set()))
    # A pinned store may lack its read-modify-write load only for the
    # all-ones value, and only once the permuted compile has shown it follows
    # its member; without that compile the rule stays strict.
    if _ordinary_overwrite:
        import overwritten_control_store_composition as composition
        if perturbed_assembly is None:
            raise SemanticError("ordinary overwritten stores require independent permuted compile")
        _, mapping, _ = perturbed_declaration(declaration)
        return [(name, composition.compare_function(name, real[name], stripped[name], perturbed[name],
                    signatures, symbol, size, pinned, mapping, selector=composition.SELECTOR,
                    premise=composition.PREMISE, interfaces=interfaces)) for name in sorted(real)]
    anchors = operand_read_anchors(real_assembly, preprocessed, symbol, declaration)
    return [(name,) + compare_function(name, real[name], stripped[name], signatures, symbol, size, pinned,
                                       interfaces, unloaded_all_ones=perturbed_assembly is not None,
                                       operand_reads=anchors, typed=bool(typeofs),
                                       narrowed_perturbed=narrowed.get(name))
            for name in sorted(real)]


IDENTICAL_NAME = "identical-compile-v1"
# the assignment operators a write to a member can follow (C_TOKEN spells each as one token)
MEMBER_WRITES = {"=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=", "++", "--"}
# what may come before `symbol.member` in a unit identical_compiles admits, once unnamed_routes has walked
# outward past parentheses, casts and any comma or conditional group around it (a GNU C lvalue): an
# operator or keyword after which the member is read as a value or assigned, or the name of a called
# function before its `(`.  Everything else refuses: `&` in either use, and every word but a call's
# name, so `sizeof`, `__typeof__`, `__alignof__`, `__extension__`, `__real__`, `__imag__`, `asm` and the
# builtins (NOT_CALLS), each of which can precede a parenthesis without calling anything.
VALUE_CONTEXTS = MEMBER_WRITES | {",", ";", "{", "}", "?", ":", "!", "~", "-", "+", "*", "/", "%", "<<", ">>",
                                  "<", ">", "<=", ">=", "==", "!=", "|", "^", "&&", "||", "[",
                                  "return", "if", "while", "for", "switch", "else", "do", "case"}
NOT_CALLS = {"sizeof", "typeof", "__typeof", "__typeof__", "alignof", "_Alignof", "__alignof", "__alignof__",
             "__extension__", "__real", "__real__", "__imag", "__imag__", "asm", "__asm", "__asm__",
             "__attribute__", "__attribute", "offsetof"}


class IdenticalCompiles:
    """the one switch a maintainer needs: enabled = False keeps every refusal of the rules"""

    name = IDENTICAL_NAME
    enabled = True


IDENTICAL_COMPILES = IdenticalCompiles()


class IdenticalResults(list):
    """the function names identical_compiles admitted, as compare() results stand in record()"""


def _uses(code, symbol, declaration):
    """(tokens, [(index of `symbol`, index after its member access, member row or None, offset of `symbol`
    in code)]) for each use of symbol but the first `} symbol ;` (its declaration); the row is members()'s,
    None when no `.member` follows"""
    from plausible import C_TOKEN
    layout, _ = members(declaration)
    rows = {row[1]: row for row in layout}
    found = list(C_TOKEN.finditer(code))
    tokens = [match[0] for match in found]
    uses, declared = [], False
    for index, token in enumerate(tokens):
        if token != symbol:
            continue
        if not declared and index and tokens[index - 1] == "}" and tokens[index + 1:index + 2] == [";"]:
            declared = True     # the pinned declaration's own `} symbol ;`, as whole_object_uses reads it
            continue
        if tokens[index + 1:index + 2] != ["."] or index + 2 >= len(tokens) or tokens[index + 2] not in rows:
            uses.append((index, index + 1, None, found[index].start()))
            continue
        row, after = rows[tokens[index + 2]], index + 3
        if "[" in row[0] and tokens[after:after + 1] == ["["]:
            depth = 0
            while after < len(tokens):
                depth += {"[": 1, "]": -1}.get(tokens[after], 0)
                after += 1
                if depth == 0:
                    break
        uses.append((index, after, row, found[index].start()))
    return tokens, uses


def _brackets(tokens):
    """(the innermost bracket open around each token or None, {index of `)`: index of its `(`})"""
    stack, enclosing, partner = [], [], {}
    for index, token in enumerate(tokens):
        if token in (")", "]", "}") and stack:
            opened = stack.pop()
            if token == ")" and tokens[opened] == "(":
                partner[index] = opened
        enclosing.append(stack[-1] if stack else None)
        if token in ("(", "[", "{"):
            stack.append(index)
    return enclosing, partner


def unnamed_routes(code, symbol, declaration):
    """[finding] for each use of symbol a unit identical_compiles admits may not have: anything but
    `symbol.member` read as a value, passed to a call or assigned, with a member array indexed by one
    in-bounds literal and nothing taken from the member but its value (no `[`, `.` or `->` after a
    non-pointer member)"""
    from plausible import integer_literal
    tokens, uses = _uses(code, symbol, declaration)
    enclosing, partner = _brackets(tokens)
    findings = []
    for index, after, row, _ in uses:
        # outward past parentheses, casts (a GNU C cast lvalue: `&(u16)sym.m`) and the comma or
        # conditional group the use stands in (`&__real__ (v, sym.m)`), to what takes its value
        before = index - 1
        while True:
            while before >= 0 and tokens[before] == "(":
                before -= 1
            if before >= 0 and tokens[before] == ")" and before in partner:
                before = partner[before] - 1
                continue
            outer = enclosing[before] if before >= 0 and tokens[before] in (",", "?", ":") else None
            if outer is not None and tokens[outer] == "(":
                before = outer - 1
                continue
            break
        word = tokens[before] if before >= 0 else ""
        called = before < index - 1 and re.fullmatch(r"[A-Za-z_]\w*", word) and word not in NOT_CALLS and \
            word not in VALUE_CONTEXTS and not word.startswith("__builtin")
        if not called and word not in VALUE_CONTEXTS:
            findings.append(f"`{word} {symbol}`: not a value context")
            continue
        if row is None:
            findings.append(f"`{symbol}` used without a member")
            continue
        whole, name = row[:2]
        if "[" in whole:
            count = int(whole[whole.index("[") + 1], 0)
            index_tokens = tokens[index + 3:after]
            value = integer_literal(index_tokens[1]) if len(index_tokens) == 3 else None
            if value is None or not 0 <= value < count:
                findings.append(f"`{symbol}.{name}` not indexed by one literal inside its {count} elements")
                continue
        if "*" not in whole and tokens[after:after + 1] in (["["], ["."], ["->"]):
            findings.append(f"`{symbol}.{name}{tokens[after]}`: more than the member's value")
    return findings


def pinned_member_writes(code, symbol, declaration):
    """[member] the source writes among the pinned members: `symbol.m` before an assignment operator,
    `++` or `--`, or after `++`/`--`, directly or through any parenthesised expression around it (a
    GNU C lvalue: a conditional, a comma or a cast), or as the middle operand of an unparenthesised
    conditional an assignment follows; a group a call or a keyword opens is not one"""
    tokens, uses = _uses(code, symbol, declaration)
    opened, groups = [], {}
    for position, token in enumerate(tokens):
        if token == "(":
            opened.append(position)
        elif token == ")" and opened:
            groups[opened.pop()] = position
    written = []
    for index, after, row, _ in uses:
        if row is None or not row[4]:
            continue
        if tokens[after:after + 1] == [":"]:
            # the middle operand of an unparenthesised conditional, which GNU C assigns to when an
            # assignment follows the whole conditional: `i ? sym.a : sym.b = 0xff`
            scan, depth, assigned = after + 1, 0, False
            while scan < len(tokens) and depth >= 0 and not (depth == 0 and tokens[scan] in (";", ",")):
                depth += {"(": 1, "[": 1, "{": 1, ")": -1, "]": -1, "}": -1}.get(tokens[scan], 0)
                assigned = depth == 0 and tokens[scan] in MEMBER_WRITES - {"++", "--"}
                if assigned:
                    break
                scan += 1
            if assigned:
                written.append(row[1])
                continue
        ends = [(index - 1, after)]
        for start, end in sorted(groups.items(), reverse=True):
            if start < index and end >= after:
                if start > 0 and re.fullmatch(r"[A-Za-z_]\w*", tokens[start - 1]) and \
                        tokens[start - 1] not in ("return", "case", "else", "do"):
                    break           # a call, or `if`, `while`, `sizeof` ... : no lvalue around it
                ends.append((start - 1, end + 1))
        if any((after < len(tokens) and tokens[after] in MEMBER_WRITES) or
               (before >= 0 and tokens[before] in ("++", "--")) for before, after in ends):
            written.append(row[1])
    return written


def numbered_addresses(code, assembly, address, size):
    """[finding] for each number that is an address inside the object [address, address + size): an
    integer literal of the source, or a literal word of the compile (where agbcc folds constant
    arithmetic, `0x03000900 + 0x42` included)"""
    from plausible import C_TOKEN, integer_literal
    inside = range(address, address + size)
    findings = [f"literal {token}" for token in (match[0] for match in C_TOKEN.finditer(code))
                if token[:1].isdigit() and integer_literal(token.rstrip("uUlL")) in inside]
    for line in assembly.splitlines():
        found = re.fullmatch(r"\s*\.(?:word|long|4byte)\s+(-?(?:0[xX][0-9A-Fa-f]+|\d+))\s*(?:@.*)?", line)
        if found and int(found[1], 0) in inside:
            findings.append(f"word {found[1]}")
    return findings


def identical_compiles(real_assembly, stripped_assembly, preprocessed, symbol, declaration, address):
    """IdenticalResults when the qualifier changed nothing in the unit (module docstring,
    "Identical compiles"), else None.  Only for a unit the rules refused; address is the object's
    linked address (None refuses)."""
    if not IDENTICAL_COMPILES.enabled or real_assembly != stripped_assembly or address is None:
        return None
    from plausible import (access_context, member_provenance, operand_view, strip_comments_and_strings,
                           typedef_declarations, whole_object_uses)
    try:
        functions, _ = parse_assembly(real_assembly)
    except SemanticError:
        return None
    if not functions:
        return None
    plain = strip_comments_and_strings(preprocessed)
    try:
        # what the check's own reading of the unit fails closed on (an assembler label, which can give
        # the object a second name, a digraph, unbalanced braces) refuses here as well
        translation_unit(preprocessed)
        if numbered_addresses(plain, real_assembly, address, members(declaration)[1]):
            return None
        # two independent passes over every use of the object: plausible's (member provenance and
        # whole-object uses with nothing admitted, and kit#357's access walk, which must find each use a
        # plain access) and unnamed_routes, a list of what is allowed
        if whole_object_uses(plain, symbol, {}) or \
                member_provenance(plain, {"symbol": symbol, "declaration": declaration}, {}):
            return None
        view, typedefs = operand_view(preprocessed), {name for name, _ in typedef_declarations(plain)}
        if any(access_context(view, start, typedefs) is not None for *_, start in _uses(plain, symbol,
                                                                                        declaration)[1]):
            return None
        if unnamed_routes(plain, symbol, declaration) or pinned_member_writes(plain, symbol, declaration):
            return None
    except ValueError:          # SemanticError included: whatever the lexical rules cannot read refuses
        return None
    return IdenticalResults(sorted(functions))


def record(symbol, results, perturbed=False):
    """the report record for a passed semantic check"""
    if isinstance(results, IdenticalResults):
        return (f"* allowlisted volatile semantics: `{symbol}` stripped of volatile compiles to identical code "
                f"({IDENTICAL_NAME}): {', '.join(f'`{name}`' for name in results)} the same instruction for "
                "instruction and pool word for pool word, the source writes no volatile member and names the "
                "object only by its members, so the qualifier changed no access")
    parts, keeps = [], False
    import volatile_tested_update as tested_update
    for name, paths, read_modify_write, chained, *extra in results:
        loops = next((part for part in extra if getattr(part, "loop_induction", False)), None)
        bios = next((part for part in extra if getattr(part, "bios_calls", False)), None)
        doubles = next((part for part in extra if getattr(part, "software_double_calls", False)), None)
        extra = [part for part in extra if not getattr(part, "loop_induction", False) and
                 not getattr(part, "bios_calls", False) and not getattr(part, "software_double_calls", False)]
        tested = next((part for part in extra if isinstance(part, tested_update.Rereads)), [])
        extra = [part for part in extra if not isinstance(part, tested_update.Rereads)]
        whole = next((part for part in extra if isinstance(part, WholeObjectArguments)), [])
        reloads = next((part for part in extra if isinstance(part, SpillReloads)), [])
        tests = next((part for part in extra if isinstance(part, StoredTestRereads)), [])
        copies = next((part for part in extra if isinstance(part, TypedCopies)), [])
        block_moves = next((part for part in extra if isinstance(part, CompilerMemcpyCalls)), [])
        operands = next((part for part in extra if isinstance(part, OperandReads)), [])
        narrowed = next((part for part in extra if isinstance(part, NarrowReloads)), [])
        constants = next((part for part in extra if isinstance(part, BranchConstants)), [])
        kept = next((part for part in extra if isinstance(part, KeptStores)), [])
        keeps = keeps or bool(kept)
        frames = next((part for part in extra if isinstance(part, BiosFrameArguments)), [])
        extra = [part for part in extra if not isinstance(part, (WholeObjectArguments, SpillReloads,
                                                                 StoredTestRereads, TypedCopies,
                                                                 CompilerMemcpyCalls, OperandReads,
                                                                 NarrowReloads, BranchConstants,
                                                                 KeptStores, BiosFrameArguments))]
        unloaded, relied, updates, ordinary, conditional, indirect, premises = (extra + [[]] * 7)[:7]
        parts.append(f"`{name}` agrees on {paths} path{'s' if paths != 1 else ''}; "
                     f"read-modify-write loads at {list(n + 1 for n in read_modify_write)}, "
                     f"chained re-reads at {list(n + 1 for n in chained)}" +
                     # only what a verdict relied on beyond #94's rules, so
                     # reports that need neither keep their text
                     (f", unloaded all-ones stores at {list(n + 1 for n in unloaded)}" if unloaded else "") +
                     (f", same-member constant update re-reads at {list(n + 1 for n in updates)}" if updates else "") +
                     (f", ordinary-store chained re-reads at {list(n + 1 for n in ordinary)}" if ordinary else "") +
                     (f", stored-value test re-reads (kit#375) at {list(n + 1 for n in tests)}" if tests else "") +
                     (f", forwarded re-reads (the chained, same-member constant update and ordinary-store "
                      f"lists) under premise: {FORWARDED_REREADS.premise}"
                      if (chained or updates or ordinary) and not tests else "") +
                     (f", forwarded re-reads (the chained, same-member constant update, ordinary-store and "
                      f"stored-value test lists) under premise: {FORWARDED_REREADS.premise}" if tests else "") +
                     (f", tested-update re-reads at {list(n + 1 for n in tested)} "
                      f"({tested_update.NAME}, premise: {tested_update.POLICY.premise})" if tested else "") +
                     (f", callee interfaces from ROM: {'; '.join(relied)}" if relied else "") +
                     (f", conditional callee interfaces: {'; '.join(conditional)}" if conditional else "") +
                     (f", indirect calls typed by declaration: {'; '.join(indirect)}" if indirect else "") +
                     (f", whole-object arguments (kit#375): {'; '.join(whole)}" if whole else "") +
                     (f", read-modify-write windows holding a spill reload (kit#165) at "
                      f"{list(n + 1 for n in reloads)}" if reloads else "") +
                     (", word spills reloaded by their low bytes (kit#582): " +
                      ", ".join(f"{label} compile at {list(n + 1 for n in indices)}" for label, indices in narrowed)
                      if narrowed else "") +
                     (f", typed copies (kit#375): {'; '.join(copies)}" if copies else "") +
                     (f", compiler memcpy calls (kit#410) at {list(n + 1 for n, _ in block_moves)} with byte "
                      f"counts {list(count for _, count in block_moves)}: {COMPILER_MEMCPY_MODEL}"
                      if block_moves else "") +
                     (f", all-ones `|=` operand reads (kit#165): {'; '.join(operands)}" if operands else "") +
                     (f", frame reads under premises: {'; '.join(premises)}" if premises else "") +
                     (f", {loops.describe()}" if loops else "") +
                     (f", BIOS calls by their GBATEK interfaces: {'; '.join(bios)} ({BIOS_NAME}, premise: "
                      f"{BIOS_PREMISE})" if bios else "") +
                     (f", branch-proven constant stores: {'; '.join(constants)}" if constants else "") +
                     (f", kept volatile member stores at {list(n + 1 for n in kept)} "
                      f"({KEPT_MEMBER_STORES.name}): {kept_facts(symbol)}" if kept else "") +
                     (f", BIOS call frame arguments compared by their escaped local: {'; '.join(frames)} "
                      f"({KEPT_MEMBER_STORES.name}, premise: {KEPT_MEMBER_STORES.bios_premise})"
                      if frames else "") +
                     (f", software-double helper calls by their pinned word interfaces, checked against "
                      f"their ROM code (argument words exactly, result words as written registers): "
                      f"{'; '.join(doubles)} ({DOUBLE_NAME})" if doubles else ""))
    # kit#165: a compile that keeps member stores the stripped one drops is not claimed to behave alike;
    # the record states what was checked (kept_facts)
    same = "the same events but for the member stores listed as kept, which it drops where the member is stored " \
        "again" if keeps else "the same behaviour"
    return (f"* allowlisted volatile semantics: `{symbol}` stripped of volatile compiles to {same}"
            f"{', and a compile with the pinned bytes moved follows every pinned access' if perturbed else ''}; " +
            "; ".join(parts))


def kept_facts(symbol):
    """kit#165: what kept_member_stores checked of each kept store, for record(); no premise"""
    return (f"on each path where the member is stored again, the compile as written keeps the first store and the "
            f"stripped compile drops it; each stores exactly one member of `{symbol}`, which the data symbol map "
            f"places in ordinary RAM (EWRAM or IWRAM); between it and the store that overwrites it there is no call "
            f"and no event but stores; every store there is proven apart from it, and so is every load except an "
            f"exact re-read of that member (apart: other bytes of `{symbol}`, a frame slot, or a data symbol the "
            f"map places in ordinary RAM outside `{symbol}`)")
