"""Variable indices into private stack arrays under explicit, reviewed runtime premises.

This is an opt-in companion of the core Thumb verifier in match.py, used only by
`named-data-buffer-stack-index-v1`.  Like `local-rom-halfword-table-v1`, which
proves its owner under the premise `(entry_R0 & 255) < 4`, it does not infer a
bound from types or callers.  A variable index into a private stack array is
admitted when, for every such access, either

* in-function value ranges already prove the access in bounds (nothing is
  assumed), or
* the index has a *defined source* and the access is in bounds under one
  recorded premise.  The premise is an unproved runtime premise: nothing here
  proves it, and an owner is admitted only when the decomp root's
  `config/stack_index_premises.json` holds a reviewed entry that repeats every
  premise row exactly (see ``accept``).

Defined sources are the entry registers R0-R3, loads through a defined address
(a struct field), the value a call returned in R0, and constants, combined by
masks, shifts, adds, subtracts, ors and multiplies.  An index that reaches the
access through a join of different derivations, through the stack, or through an
unmodelled instruction has no defined source and the access is refused.

The premise is per access site and says: whenever the site executes, the
unsigned index expression is below K, so that every byte the access can touch
lies inside the array.  The array is the object the compiler addressed:

* its start is the entry-SP-relative address the access has at index 0;
* its end is the nearest of (a) the next origin in the function (an
  address-of-local `add Rd,sp,#k` or `mov Rd,sp`, a ROM copy destination, or a
  local reloaded at a fixed offset, by `ldr Rd,[sp,#k]`, a load through an exact
  stack alias or an `ldm` from one, as a spill is) or the top of the
  frame and, for a load, (b) the end of the run of bytes initialised on every
  path from that start (a ROM table copy, an `stm` copy, plain stores).

Every index value the premise admits is congruent to the index-zero address
modulo the access width, so no admitted access is misaligned.  A struct field
in an index is tagged with its load site, and a row is marked "may be
owner-written" when a store through a non-stack address, or a call, can run
before that load.

Every byte of the array must be an allocated local word (never a saved
register, an incoming argument or below SP), and for loads initialised.  Reads
and writes are both allowed under the premise; a write through a variable
address initialises nothing.  A variable stack address may be copied, moved by
an immediate, combined with further scalar indices, or used as the base of one
load or store.  It may not be stored, pushed, compared, held in R0-R3 or R12 at
a call, or be live in a return-visible register at a return.  R12 is
call-clobbered, so the analysis forgets it at a call, yet a callee need not
write it: an address held there could survive the call untracked, so it is
refused at the call as in R0-R3.  R4-R11 are carried across a call; that the
callee does not read them as data is the same unproved ABI premise the core's
callee walk makes.  R12 is not return-visible: a ranged address left in it at
the owner's return is admitted, as the core treats IP as ABI scratch at a
return (agbcc leaves one there, for example in 0x08098C20).  Escapes of the
array's exact address are the buffer proof's business and still refuse unless
a callee is proved to bound them.

The values the core cannot represent are owned completely by this module: it
re-decodes the verified body as raw Thumb-1 and runs one abstract interpretation
(unsigned intervals with power-of-two congruence, CMP + branch refinement,
threshold widening, word-level frame kinds, a must-initialised byte set, and one
derivation expression per register).

The branch refinement reaches every register that holds the compared value, not
only the compared register.  Registers form copy classes: an exact register copy
(`adds Rd,Rs,#0`, `movs Rd,Rs` or `mov Rd,Rs`) puts Rd in Rs's class, and any
other write to a register, a call's clobbers included, takes it out of its class.
At a join two registers stay in one class only if they are in one class on every
incoming path.  Registers in one class therefore hold one 32-bit value, so a
conditional branch on `cmp Rn, ...` refines each member of Rn's class with its
own range, and an edge none of them can take is infeasible.  The compare's flags
are already forgotten when Rn or the compared operand is written, so they still
describe the class's value at the branch.  This only narrows ranges the walk
computes; nothing about memory or callees is assumed.  The frame-words analysis
(``stack_index_frame_words_profile``) writes registers in its own transfer
functions, so its states carry no classes and it is unchanged.

`named-data-buffer-stack-index-v2` is the same contract with two additions, both
off under v1 so that v1 reports keep their meaning:

* a buffer callee may forward a pointer into the owner's frame to its own callee
  as an outgoing stack argument (`str Rn,[sp,#k]` into a word of its own frame;
  see ``match.BufferCallProof.forwarded_slot_step``); the next callee receives it
  as an ordinary incoming stack argument and every access through it is still
  bounded against the owner's frame.  A slot released by `add sp` still holds
  the pointer, so it is tracked until written (walked code that reads it
  refuses, see ``match.BufferCallProof.forwarded_frame_change``), the owner may
  not move SP down or walk a callee after the release, and what is not
  inspected is covered by the recorded premise ``FORWARD_PREMISE``; and
* an arithmetic shift right keeps the congruence its operand's low bits carry, so
  a sign-extended scaled index (`lsls #24; asrs #22`, a `s8` times four) is known
  to be word aligned.  Its range is not narrowed: the access still needs a premise.
"""
import functools
import json

from capstone.arm import ARM_REG_R0, ARM_REG_SP

import match
import named_data_buffer_profile as named
from frame_access import FrameAccess
import reviewed_rows
import rom_table_copy_profile as rom_copy
import stored_address_profile as stored_address

SELECTOR = named.STACK_INDEX_SELECTOR
SCHEMA = named.STACK_INDEX_SCHEMA
SELECTOR_V2 = named.STACK_INDEX_V2_SELECTOR
SCHEMA_V2 = named.STACK_INDEX_V2_SCHEMA
SELECTORS = (SELECTOR, SELECTOR_V2)
SCHEMAS = {SELECTOR: SCHEMA, SELECTOR_V2: SCHEMA_V2}
CONTROL_FLOW = ("complete named-data owner with ROM-proved bounded buffer callees, ROM table copies "
                "and variable private-stack-array indices proved in bounds or admitted under "
                "reviewed, recorded unproved runtime premises")
CONTROL_FLOW_V2 = CONTROL_FLOW + (", with buffer pointers forwarded as callee stack arguments and "
                                  "sign-extended index congruence")
CONTROL_FLOWS = {SELECTOR: CONTROL_FLOW, SELECTOR_V2: CONTROL_FLOW_V2}
MAX_DEPENDENCIES = rom_copy.MAX_DEPENDENCIES
SUMMARY = ("variable private-stack-array indices proved in bounds, each either by in-function "
           "value ranges or under a reviewed, recorded runtime premise that is NOT proved: "
           "the index expression, from entry registers, struct fields and call results, is below "
           "the array extent whenever the access executes")
PREMISES_PATH = "config/stack_index_premises.json"
ROW_KEYS = ("site", "expression", "bound")

MASK = 0xFFFFFFFF
SIGNED_MAX = 0x7FFFFFFF
BIG = 1 << 40
MAX_UPDATES = 50000
MAX_FRAME_WORDS = 1024
ALIAS_WIDEN_AFTER = 16
MAX_EXPR_NODES = 24
TOP = ("S", 0, MASK, 0)
POISON = ("P",)
OPAQUE = ("O",)
EXIT = None
# Mirrors the core: every register but IP, SP and PC is visible after a return.
RETURN_VISIBLE = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14)
ALU_EXPR = {0: "and", 1: "eor", 12: "orr", 13: "mul", 14: "bic"}


class Refusal(ValueError):
    pass


class AccessRefusal(Refusal, FrameAccess):
    """An access whose range is not inside the local array it starts in, with no premise to bound it."""


class PremiseRefusal(ValueError):
    """Every access is admissible, but its premises have no reviewed entry that holds; ``entry`` is the one to
    add."""

    def __init__(self, message, entry):
        super().__init__(message)
        self.entry = entry


def refuse(message):
    raise Refusal(f"stack index: {message}")


# ---- derivation expressions: hashable tuples --------------------------------------
def nodes(expr):
    return 1 + sum(nodes(part) for part in expr if type(part) is tuple)


FOLD = {"add": lambda a, b: a + b, "sub": lambda a, b: a - b, "and": lambda a, b: a & b,
        "orr": lambda a, b: a | b, "eor": lambda a, b: a ^ b, "mul": lambda a, b: a * b}


def make(*expr):
    if any(part is None for part in expr):
        return None
    if expr[0] == "bin" and expr[1] in FOLD and expr[2][0] == "c" and expr[3][0] == "c":
        return ("c", FOLD[expr[1]](expr[2][1], expr[3][1]) & MASK)
    return expr if nodes(expr) <= MAX_EXPR_NODES else None


def render(expr):
    kind = expr[0]
    if kind == "c":
        return str(expr[1]) if expr[1] < 0x10000 else f"0x{expr[1]:08X}"
    if kind == "iteration":
        return f"one_based_iteration(0x{expr[1]:08X})"
    if kind == "entry":
        return f"entry_R{expr[1]}"
    if kind == "ret":
        return f"ret(0x{expr[1]:08X})"
    if kind == "ld":
        return f"{'s' if expr[2] else 'u'}{8 * expr[1]}[{render(expr[3])}]@0x{expr[4]:08X}"
    if kind == "read":      # stack_index_named_values_profile, as "frame" below
        return f"R{expr[1]}@0x{expr[2]:08X}"
    if kind == "frame":
        return f"entry_SP{expr[1]:+#x}"
    if kind == "sh":
        return f"({render(expr[2])} {expr[1]} {expr[3]})"
    symbol = {"add": "+", "sub": "-", "and": "&", "orr": "|", "eor": "^", "mul": "*",
              "bic": "&~"}[expr[1]]
    return f"({render(expr[2])} {symbol} {render(expr[3])})"


def load_sites(expr):
    """The sites of every struct-field load the expression reads."""
    found = {expr[4]} if expr[0] == "ld" else set()
    for part in expr:
        if type(part) is tuple:
            found |= load_sites(part)
    return found


def variable(expr):
    """Whether a derivation reads anything that is not a constant (an entry register, a call
    result or a load)."""
    return expr[0] in ("entry", "ret", "ld") or any(variable(part) for part in expr[1:]
                                                    if type(part) is tuple)


def named_parts(expr):
    """The named values an expression holds (stack_index_named_values_profile): each ("read", n, site) leaf and
    each load from a ("frame", offset) address."""
    if expr[0] == "read" or expr[0] == "ld" and expr[3][0] == "frame":
        return {expr}
    return {found for part in expr if type(part) is tuple for found in named_parts(part)}


def shift_expr(operation, value, amount):
    """Compose a constant shift, recognising the u8/u16 narrowing idiom."""
    if value is None:
        return None
    if operation == ">>" and amount in (16, 24) and value[0] == "sh" and \
            value[1] == "<<" and value[3] == amount:
        return make("bin", "and", value[2], ("c", (1 << (32 - amount)) - 1))
    return make("sh", operation, value, amount)


# ---- policy: what the core defers ---------------------------------------------------
class Policy:
    """Collect the core's deferred sites, then prove them in ``finish``."""

    # True: R4-R11 holding a ranged address are carried across a call, checked by the #350
    # callee watch when ``callee_watch`` is set. False (the default-path retry,
    # default_stack_index_profile): they need the watch, and are refused at the call without one.
    carry_callee_saved = True
    # The retry of a refused analysis with counted-loop passes kept apart
    # (stack_index_pass_partition_profile.Retry). Only the default path's policy sets one.
    pass_partition = None
    # The same attempts once more after that, with a range for two kinds of call results
    # (stack_index_call_results_profile.Retry). Only the default path's policy sets one.
    call_results = None
    # The last attempt after that, in which a load's premise row may name a value the analysis does not
    # derive (stack_index_named_values_profile.Retry). Only the default path's policy sets one.
    named_values = None

    def __init__(self, owner, size, selector=SELECTOR):
        self.owner, self.size = owner, size
        self.selector = selector
        self.owner_switch = None    # a complete, canonical call-free owner dispatch
        self.tables = None          # the default path's owner with its own jump tables (OwnerSwitch), calls and all
        self.forwarding = None      # v2: the buffer proof whose forwarded-slot facts bind the owner
        self.callee_watch = None    # the buffer proof whose ROM and mapping check callees (#350)
        self.derivations = set()
        self.accesses = set()
        self.spills = set()         # exact stack addresses spilled by `str Rd,[sp,#k]` (frame words)
        self.returned = {}          # call site -> {register: entry-SP offsets} the core keeps as aliases
        self.callee_span = None     # set by the buffer proof: callee address -> mapped bytes
        self.evidence = None

    def applies(self, address, data):
        return address == self.owner and len(data) == self.size

    def defer_derivation(self, instruction, aliases):
        raw = int.from_bytes(bytes(instruction.bytes[:2]), "little")
        if instruction.size != 2 or len(instruction.bytes) != 2:
            return False
        if raw & 0xFE00 == 0x1800:
            operands = (ARM_REG_R0 + ((raw >> 3) & 7), ARM_REG_R0 + ((raw >> 6) & 7))
        elif raw & 0xFF00 == 0x4400:
            destination = (raw & 7) | ((raw >> 4) & 8)
            source = (raw >> 3) & 15
            if destination >= 13 or source in (14, 15):
                return False
            operands = (ARM_REG_R0 + destination, ARM_REG_R0 + source if source != 13 else ARM_REG_SP)
        else:
            return False
        read = set(instruction.regs_access()[0])
        if not (read & (set(aliases) | {ARM_REG_SP})) <= set(operands):
            return False
        self.derivations.add(instruction.address)
        return True

    def defer_access(self, instruction):
        raw = int.from_bytes(bytes(instruction.bytes[:2]), "little")
        if instruction.size != 2 or raw & 0xF000 != 0x5000:
            return False
        self.accesses.add(instruction.address)
        return True

    def hold(self, slots):
        """Whether the walk may go on while these local words hold stack addresses: never, except where a
        route level says so (default_stack_index_profile.IndexPolicy)."""
        return False

    def defer_spill(self, instruction):
        """`str Rd,[sp,#k]` of an exact stack address: frame words track the word instead."""
        import stack_index_frame_words_profile as frame_words
        if not frame_words.POLICY.defers(instruction) and not (
                frame_words.POLICY.enabled and stored_address.defers(instruction)):
            return False
        self.spills.add(instruction.address)
        return True

    def note_returned(self, site, result, alternatives=None):
        """The stack aliases the core keeps after the call at ``site``, in every alternative.

        Each may hold on some return paths only.  Every visit of the site adds to the record, so
        it covers the core's final state there.  A key that is not R0-R12 is recorded as None."""
        for found in (result, *(alternatives or ())):
            for register, offset in found.items():
                number = register - ARM_REG_R0 if ARM_REG_R0 <= register <= ARM_REG_R0 + 12 else None
                self.returned.setdefault(site, {}).setdefault(number, set()).add(offset)

    def finish(self, data, address, instructions, copies):
        if self.owner_switch is not None:
            if self.spills or self.returned or copies or self.owner_switch.key[:3] != (bytes(data), address, {}):
                refuse("bounded-index leaf switch excludes pointer spills, returned aliases and copies")
            self.evidence = prove_words(data, address, [i.address for i in instructions],
                                        self.derivations, self.accesses, {}, selector=self.selector,
                                        leaf_switch=self.owner_switch)
            if self.evidence["preconditions"]:
                refuse("bounded-index leaf switch requires locally proved indices")
            return self.evidence
        self.evidence = prove(data, address, sorted(instruction.address for instruction in instructions),
                              frozenset(self.derivations), frozenset(self.accesses), copies,
                              selector=self.selector, carry_callee_saved=self.carry_callee_saved,
                              forwarding=None if self.forwarding is None else self.forwarding.forwarding_facts(),
                              spills=frozenset(self.spills), callee_span=self.callee_span,
                              returned={site: {register: frozenset(offsets)
                                               for register, offsets in found.items()}
                                        for site, found in self.returned.items()},
                              callee_watch=self.callee_watch, pass_partition=self.pass_partition,
                              call_results=self.call_results, named_values=self.named_values, tables=self.tables,
                              far_jumps={instruction.address: instruction.far_jump_target
                                         for instruction in instructions
                                         if getattr(instruction, "far_jump_target", None) is not None})
        return self.evidence


def manifest_text(evidence):
    return json.dumps(evidence, sort_keys=True, separators=(",", ":"))


def precondition_lines(evidence):
    """One human-readable line per premise; the replayed report must repeat them exactly."""
    lines = []
    for row in evidence["preconditions"]:
        low, high = row["array_sp"]
        entry_low, entry_high = row["array_entry_sp"]
        lines.append(f"* stack index premise: site 0x{row['site']:08X} index {row['expression']} < "
                     f"{row['bound']}, array sp{low:+#x}..{high:+#x} "
                     f"(entry_SP{entry_low:+#x}..{entry_high:+#x}){stored_address.array_text(row)} "
                     f"s={row['scale']}, {row['kind']} "
                     f"width {row['width']}, unproved runtime premise"
                     f"{', may be owner-written' if row['may_be_owner_written'] else ''}, "
                     f"accepted by {row['discharged_by']}")
    if "frame_words" in evidence:
        import stack_index_frame_words_profile as frame_words
        lines.extend(frame_words.lines(evidence["frame_words"]))
    lines.extend(f"* stack index premise rests on: {text}"
                 for text in reviewed_rows.rests_on_lines(evidence.get("accepted") or {}))
    return lines


def suggested_entry(evidence):
    """The config entry a reviewer copies once every row has been checked against the callers."""
    entry = {"review": "<why every execution of each site keeps its index below the bound>",
             "rows": [{"site": f"0x{row['site']:08X}", "expression": row["expression"],
                       "bound": row["bound"], **stored_address.entry_arrays(row)}
                      for row in evidence["preconditions"]]}
    if "named_values" in evidence:
        entry["rests_on"] = ["<the functions and tables the review relies on (python tools/reviewed_rows.py)>"]
    return entry


def parse_premises(snapshot):
    """Parse reviewed rows, identifying invalid file input before a route can hide its refusal."""
    try:
        return _parse_premises(snapshot)
    except ValueError as error:
        raise ValueError(f"{PREMISES_PATH}: {error}") from error


def _parse_premises(snapshot):
    """Parse the decomp's reviewed premise file: {"0xADDRESS": {"review": str, "rows": [...]}}."""
    if snapshot is None:
        return {}

    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError("duplicate key in stack index premises")
            result[key] = value
        return result

    document = json.loads(snapshot, object_pairs_hook=unique)
    if not isinstance(document, dict):
        raise ValueError("stack index premises must be an object keyed by function address")
    entries = {}
    for key, entry in document.items():
        if not isinstance(key, str) or len(key) != 10 or not key.startswith("0x") or \
                key != f"0x{int(key, 16):08X}":
            raise ValueError("stack index premise keys are canonical 0xXXXXXXXX addresses")
        if not isinstance(entry, dict) or set(entry) - {"rests_on"} != {"review", "rows"} or \
                not isinstance(entry["review"], str) or not entry["review"].strip() or \
                entry["review"].strip().startswith("<") or \
                any(word in entry["review"].upper() for word in ("SCRATCH", "TODO")) or \
                not isinstance(entry["rows"], list) or not entry["rows"]:
            raise ValueError(f"stack index premise entry {key} needs a written review and its rows")
        for row in entry["rows"]:
            if not isinstance(row, dict) or set(row) - {"arrays"} != set(ROW_KEYS) or \
                    not isinstance(row["site"], str) or not isinstance(row["expression"], str) or \
                    type(row["bound"]) is not int:
                raise ValueError(f"stack index premise rows of {key} are exactly site, expression, bound")
            if "arrays" in row and not (isinstance(row["arrays"], list) and len(row["arrays"]) > 1 and all(
                    isinstance(array, list) and [type(end) for end in array] == [int, int] for array in row["arrays"])):
                raise ValueError(f"stack index premise rows of {key} list arrays only when a site indexes several")
        reviewed_rows.rests_on(entry, f"stack index premise entry {key}")
        entries[int(key, 16)] = entry
    return entries


def accept(evidence, address, premises, rom=None, functions=None):
    """Bind the reviewed entry for ``address``; refuse, printing the rows to review, without one.

    ``rom`` and ``functions``: the ROM and index the entry's ``rests_on`` items are checked against.  A route
    that passes none refuses an entry that has any."""
    generated = suggested_entry(evidence)["rows"]
    entry = premises.get(address) if premises else None
    if generated and (entry is None or entry["rows"] != generated):
        text = json.dumps({f"0x{address:08X}": suggested_entry(evidence)}, indent=2)
        raise PremiseRefusal(
            f"stack index: the premise rows of 0x{address:08X} need a reviewed entry in "
            f"{PREMISES_PATH} that repeats them exactly ("
            f"{'none found' if entry is None else 'the entry differs'}); after checking every "
            f"caller, add:\n{text}", suggested_entry(evidence))
    if not generated and entry is not None:
        raise ValueError(f"stack index: {PREMISES_PATH} lists premises 0x{address:08X} does not need")
    if entry is not None:
        where = f"stack index: the {PREMISES_PATH} entry of 0x{address:08X}"
        if "named_values" in evidence and "rests_on" not in entry:
            raise PremiseRefusal(f"{where} names a value the analysis does not derive, so it needs rests_on: the "
                                 f"functions and tables its review relies on (tools/reviewed_rows.py)",
                                 suggested_entry(evidence))
        if "rests_on" in entry and rom is None:
            raise ValueError(f"{where} has rests_on, which this route does not check")
        if rom is not None:
            try:
                reviewed_rows.check_rests_on(entry, rom, functions, where)
            except ValueError as error:
                raise PremiseRefusal(str(error), suggested_entry(evidence)) from None
    accepted = dict(evidence)
    accepted["preconditions"] = [dict(row, premise_proved=False, discharged_by=PREMISES_PATH)
                                 for row in evidence["preconditions"]]
    accepted["accepted"] = entry
    return accepted


# ---- value domain ----------------------------------------------------------------------
def ctz(value):
    return 32 if value == 0 else min(32, (value & -value).bit_length() - 1)


def norm(kind, lo, hi, modulus, ranged=False, c=None, texpr=None):
    if lo > hi:
        return None
    modulus = min(max(modulus, 0), 32)
    if lo == hi:
        modulus = 32
    else:
        step = 1 << modulus
        hi = lo + ((hi - lo) // step) * step
        if hi == lo:
            modulus = 32
    if kind == "S":
        return ("S", lo, hi, modulus)
    return ("A", lo, hi, modulus, ranged, c, texpr)


def exact_alias(offset):
    return norm("A", offset, offset, 32, False, offset, None)


def const(value):
    return ("S", value & MASK, value & MASK, 32)


def is_ranged(value):
    return value[0] == "P" or value[0] == "A" and value[4]


def join_values(left, right):
    if left == right:
        return left
    if left[0] == "P" or right[0] == "P":
        return POISON
    kinds = {left[0], right[0]}
    if kinds == {"S"}:
        modulus = min(left[3], right[3], ctz(abs(left[1] - right[1])))
        return norm("S", min(left[1], right[1]), max(left[2], right[2]), modulus)
    if kinds == {"A"}:
        if not left[4] and not right[4]:
            return OPAQUE       # differing exact aliases stay in the core's domain
        modulus = min(left[3], right[3], ctz(abs(left[1] - right[1])))
        same = left[5] == right[5] and left[6] == right[6]
        return norm("A", min(left[1], right[1]), max(left[2], right[2]), modulus, True,
                    left[5] if same else None, left[6] if same else None)
    if any(is_ranged(value) for value in (left, right)):
        return POISON
    return OPAQUE


def clip(value, lower, upper):
    """Intersect a scalar with [lower, upper], keeping its congruence; None if empty."""
    _, lo, hi, modulus = value
    step = 1 << modulus
    if lower > lo:
        lo += -(-(lower - lo) // step) * step
    if upper < hi:
        if upper < lo:
            return None
        hi = lo + ((upper - lo) // step) * step
    return norm("S", lo, hi, modulus)


def refine(condition, left, right):
    """Return (taken, fallthrough) refinements of the compared scalar.

    None marks an infeasible edge. Signed conditions refine only when both
    operands are proved non-negative, where they coincide with unsigned ones.
    """
    if left[0] != "S" or right[0] != "S":
        return left, left
    if condition in (10, 11, 12, 13):
        if left[2] > SIGNED_MAX or right[2] > SIGNED_MAX:
            return left, left
        condition = {10: 2, 11: 3, 12: 8, 13: 9}[condition]
    at_least = lambda bound: clip(left, bound, MASK) if bound <= MASK else None
    at_most = lambda bound: clip(left, 0, bound) if bound >= 0 else None
    if condition in (0, 1):
        equal = clip(left, right[1], right[2])
        different = left
        if right[1] == right[2]:
            if right[1] == left[1] == left[2]:
                different = None
            elif right[1] == left[1]:
                different = at_least(right[1] + 1)
            elif right[1] == left[2]:
                different = at_most(right[1] - 1)
        return (equal, different) if condition == 0 else (different, equal)
    if condition == 2:      # CS/HS: left >= right
        return at_least(right[1]), at_most(right[2] - 1)
    if condition == 3:      # CC/LO: left < right
        return at_most(right[2] - 1), at_least(right[1])
    if condition == 8:      # HI: left > right
        return at_least(right[1] + 1), at_most(right[2])
    if condition == 9:      # LS: left <= right
        return at_most(right[2]), at_least(right[1] + 1)
    return left, left


def wrapped(residue, modulus):
    """Any u32 value congruent to residue modulo 2**modulus (after wraparound)."""
    modulus = min(modulus, 32)
    return norm("S", residue % (1 << modulus), MASK, modulus)


def add_values(left, right):
    if left[0] == "S" and right[0] == "S":
        modulus = min(left[3], right[3])
        if left[2] + right[2] > MASK:
            return wrapped(left[1] + right[1], modulus)
        return norm("S", left[1] + right[1], left[2] + right[2], modulus)
    alias, scalar = (left, right) if left[0] == "A" else (right, left)
    return norm("A", alias[1] + scalar[1], alias[2] + scalar[2], min(alias[3], scalar[3]), True)


def shift_left(value, amount):
    if value[2] << amount <= MASK:
        return norm("S", value[1] << amount, value[2] << amount, value[3] + amount)
    return norm("S", 0, MASK - ((1 << amount) - 1), amount)


def shift_right(value, amount):
    if amount >= 32:
        return const(0)
    return norm("S", value[1] >> amount, value[2] >> amount, max(0, value[3] - amount))


def arithmetic_shift_right(value, amount):
    """ASR #amount (1..31) of a scalar that may have its sign bit set: congruence only.

    The low ``m - amount`` bits of the result are bits ``amount..m-1`` of the operand, which
    its congruence modulo 2**m fixes for every member; the sign fill only reaches higher bits.
    """
    if value[3] <= amount:
        return TOP
    return wrapped(value[1] >> amount, value[3] - amount)


def low_zeros(value):
    return min(value[3], ctz(value[1]))


def widen(old, new, thresholds, visits):
    if old is None or new == old or new[0] not in ("S", "A") or old[0] != new[0]:
        return new
    if new[0] == "S":
        lo, hi = new[1], new[2]
        if hi > old[2]:
            hi = next(t for t in thresholds if t >= hi)
        if lo < old[1] and new[3] < 32:
            # Stay in the residue class: the lowest member not below the threshold.
            step = 1 << new[3]
            lo -= ((lo - next(t for t in reversed(thresholds) if t <= lo)) // step) * step
        return norm("S", lo, hi, new[3])
    if visits <= ALIAS_WIDEN_AFTER:
        return new
    lo = -BIG if new[1] < old[1] else new[1]
    hi = BIG if new[2] > old[2] else new[2]
    return norm("A", lo, hi, new[3] if lo == new[1] and hi == new[2] else 0, True)


def classes(labels):
    """Name each register's copy class by its lowest member, so equal partitions compare equal."""
    first = {}
    return tuple(first.setdefault(label, register) for register, label in enumerate(labels))


def apart(same, registers):
    """Copy classes after each of ``registers`` is written with a value of its own."""
    if same is None:
        return None
    labels = list(same)
    for register in registers:
        labels[register] = 16 + register        # no class name is 16 or more
    return classes(labels)


class State:
    """One abstract state.  ``init`` is the must-initialised byte set as an int: bit k is the byte at
    entry-SP-1-k (``byte_mask``), so a set costs a few words however large the frame is."""
    __slots__ = ("kinds", "init", "regs", "exprs", "flags", "same")

    def __init__(self, kinds, init, regs, exprs, flags, same=None):
        self.kinds, self.init, self.regs, self.exprs, self.flags = kinds, init, regs, exprs, flags
        # same[n] == same[m]: Rn and Rm hold one value, one being an exact register copy of the
        # other with neither written since (see ``classes``).  None tracks no classes.
        self.same = same

    def key(self):
        return (self.kinds, self.init, self.regs, self.exprs, self.flags, self.same)

    def __eq__(self, other):
        return type(other) is State and self.key() == other.key()

    def copy(self):
        return State(self.kinds, self.init, list(self.regs), list(self.exprs), self.flags, self.same)

    def freeze(self):
        self.regs, self.exprs = tuple(self.regs), tuple(self.exprs)
        return self


def depth(state):
    return len(state.kinds)


def sp_alias(state):
    return exact_alias(-4 * depth(state))


def byte_mask(low, high):
    """The ``State.init`` bits of the entry-SP-relative bytes low..high-1 (low <= high <= 0)."""
    return (1 << -low) - (1 << -high)


def trim_init(init, new_depth):
    return init & byte_mask(-4 * new_depth, 0)


class Analysis:
    # False: a ranged address in R4-R11 at a call is admitted only under the #350 callee watch
    # (``callee_watch``), and refused without one (set by prove_words).
    carry_callee_saved = True

    def __init__(self, data, address, derivations, accesses, copies, *, signed_shift_congruence=False,
                 callee_watch=None):
        self.data, self.address = data, address
        self.callee_watch = callee_watch
        self.signed_shift_congruence = signed_shift_congruence
        self.end = address + len(data)
        self.derivations, self.accesses = derivations, accesses
        self.copies = copies        # call site -> (entry-SP-relative destination, byte count)
        self.checked_derivations, self.checked_accesses = set(), set()
        self.records = {}
        self.premises = {}
        self.derived = {}
        self.origins = {destination for destination, _ in copies.values()}
        self.writers = set()        # stores through non-stack addresses, and calls
        self.check = False
        # Set by prove_words in the pass-partition retry only (stack_index_pass_partition_profile).
        self.partition = None
        # Set by prove_words in the named-values attempt only (stack_index_named_values_profile): the
        # (site, register) reads that go by their name.
        self.naming = None
        # Set by prove_words in an attempt with call results only (stack_index_call_results_profile.Results).
        self.results = None
        self.switch_site = None
        self.switch_edges = ()
        # {dispatch: successors} of an owner's own jump tables, authenticated by its OwnerSwitch; set by prove_words.
        self.transfers = {}
        # The far jumps the core walk took (far_jump_profile), site -> target; set by prove_words.
        self.far_jumps = {}
        thresholds = {0, MASK}
        for bit in range(33):
            thresholds.update({(1 << bit) - 1, min(MASK, 1 << bit)})
        for site in range(address, self.end - 1, 2):
            raw = self.halfword(site)
            if raw & 0xF800 in (0x2800, 0x2000):
                value = raw & 255
                thresholds.update({max(0, value - 1), value, value + 1})
        self.thresholds = sorted(thresholds)

    def halfword(self, site):
        offset = site - self.address
        if not 0 <= offset <= len(self.data) - 2:
            refuse("instruction leaves the verified body")
        return int.from_bytes(self.data[offset:offset + 2], "little")

    def fail(self, message):
        if self.check:
            refuse(message)

    # ---- values -------------------------------------------------------
    def read(self, state, register):
        if register == 13:
            return sp_alias(state)
        if register == 15:
            refuse("program-counter operand")
        return state.regs[register]

    def expr(self, state, register):
        """The derivation expression of a scalar register, or None."""
        if register in (13, 15):
            return None
        value = state.regs[register]
        if value[0] != "S":
            return None
        if value[1] == value[2] and value[3] == 32:
            return ("c", value[1])
        return state.exprs[register]

    def address_expr(self, state, register, site):
        """The derivation of an address operand of the load at ``site``; in the named-values attempt, a
        scalar without one is named by that load."""
        found = self.expr(state, register)
        if self.naming is None or state.regs[register][0] != "S":
            return found
        return self.named(site, register, found, found is None)

    def named(self, site, register, found, wanted):
        """``found``, or the name of what ``site`` reads in ``register`` once some state there wanted it.

        One read keeps one name in every state: a register that is a constant on the first pass of a loop
        and has no derivation later would otherwise join as two different expressions.  What an earlier
        state derived without the name is stale, so a run that adds a name is made again
        (stack_index_named_values_profile.Retry)."""
        if wanted:
            self.naming.add((site, register))
        return ("read", register, site) if (site, register) in self.naming else found

    def addend_exprs(self, state, left, right, site):
        """The derivations of the two scalar operands of the addition at ``site``.  In the named-values
        attempt one operand without a derivation is named by the addition when the other operand's derivation
        reads something that is not a constant."""
        found = [self.expr(state, left), self.expr(state, right)]
        if self.naming is None:
            return found
        return [self.named(site, register, own, own is None and other is not None and variable(other))
                for register, own, other in ((left, *found), (right, *reversed(found)))]

    def frame_load_expr(self, state, site, offset, width, signed):
        """In the named-values attempt, the name of a byte or halfword the load at ``site`` reads at the fixed
        offset ``offset`` of the allocated local frame.  A whole word may be a spilled address: no name."""
        if self.naming is not None and width < 4 and offset % width == 0 and \
                self.frame_check(state, offset, offset, width, load=False) is None:
            return ("ld", width, signed, ("frame", offset), site)
        return None

    def write(self, state, register, value, expr=None):
        if register in (13, 15):
            refuse("stack-pointer or program-counter write")
        state.regs[register] = value
        state.exprs[register] = expr if value[0] == "S" else None
        state.same = apart(state.same, (register,))
        if state.flags is not None and (state.flags[0] == register or
                                        state.flags[1] == ("reg", register)):
            state.flags = None

    def copied(self, state, register, source, before):
        """After ``write``: ``register`` holds an exact copy of ``source``, so it is in the copy
        class ``source`` was in before the write (``before``); a copy onto itself keeps its class."""
        if before is not None:
            labels = list(before)
            labels[register] = before[source]
            state.same = classes(labels)

    def scalar_use(self, state, registers, what):
        """Registers read by an instruction that is no allowed ranged use."""
        for register in registers:
            if is_ranged(self.read(state, register)):
                self.fail(f"ranged stack address reaches {what}")

    def no_escape(self, state, registers, what):
        for register in registers:
            if is_ranged(state.regs[register]):
                self.fail(f"ranged stack address escapes through {what}")

    def lose_numbers(self, state, site, target):
        """Forget the range of every plain number in R4-R11 that the callee may have changed, as the buffer walk
        does (BufferCallProof.lost_numbers).  An address there is the callee-saved watch's business.  Returns the
        registers."""
        proof = self.callee_watch
        if proof is None:
            return []
        # A stronger answer established for this one transfer (frame words, through the buffer
        # and register-preservation proofs). Consume it once; other callees still use the ordinary
        # query, including other destinations resolved at the same call-via site.
        preserved = getattr(self, "_call_preservation", None)
        if preserved is not None:
            self._call_preservation = None

        def changed(callee):
            if preserved is not None and preserved[2] is not None and \
                    preserved[0] == site and preserved[1] == callee:
                return frozenset(range(4, 12)) - preserved[2]
            return proof.lost_numbers(site, callee)

        # A call-via call is lost to each callee the buffer walk resolved it to.
        callees = {callee for at, callee in getattr(proof, "call_via_records", ()) if at == site} or {target}
        lost = [register for register in sorted(frozenset().union(*(changed(callee) for callee in callees)))
                if state.regs[register][0] == "S"]
        for register in lost:
            state.regs[register], state.exprs[register] = TOP, None
        state.same = apart(state.same, lost)
        return lost

    def watch_call(self, state, site, target):
        """Check the callee for reads of R4-R11 that hold a ranged address (#350).

        A copy the callee hands back in R0-R3 or R12 must then be dead in this owner."""
        ranged = [register for register in range(4, 12) if is_ranged(state.regs[register])]
        if not ranged or self.callee_watch is None:
            return
        if self.partition is not None:
            problem = self.partition.watch(self, site, target, frozenset(ranged))
            if problem is not None:
                self.fail(problem)
            return
        problem = self.watch_problem(site, target, frozenset(ranged))
        if problem is not None:
            self.fail(problem)

    def watch_problem(self, site, target, ranged):
        """The #350 refusal of a call at ``site`` with a ranged address in the ``ranged`` registers, or None."""
        import callee_saved_watch
        checker = callee_saved_watch.checker_for(self.callee_watch)
        try:
            # The check's own walk supplies the constants at the call; this analysis's scalars
            # are carried across calls, and the check does not rely on that.
            checker.call(target, ranged, caller=self.address, site=site)
        except callee_saved_watch.WatchRefusal as error:
            return f"ranged stack address in a callee-saved register at a call: {error}"
        return None

    # ---- frame --------------------------------------------------------
    def frame_check(self, state, lo, hi, width, *, load):
        """None if every byte in [lo, hi + width) is allocated (and initialised for loads)."""
        floor = -4 * depth(state)
        if lo < floor or hi + width > 0:
            return ("index range leaves the allocated local frame "
                    f"([{lo}, {hi + width}) outside [{floor}, 0))")
        for byte in range(lo, hi + width):
            if state.kinds[(-byte - 1) // 4] != "L":
                return f"index range overlaps a saved register word at entry-SP{byte:+d}"
        if load and byte_mask(lo, hi + width) & ~state.init:
            return f"index range reads uninitialised local bytes in [{lo}, {hi + width})"
        return None

    def mark(self, state, offset, width):
        floor = -4 * depth(state)
        if floor <= offset and offset + width <= 0:
            state.init |= byte_mask(offset, offset + width)

    def extent(self, state, start, width, load):
        """Largest end (exclusive) of the array that begins at ``start``."""
        top = start
        while top < 0 and state.kinds[(-top - 1) // 4] == "L":
            top += 1
        end = min([origin for origin in self.origins if origin > start] + [top])
        if load:
            run = start
            while run < end and state.init >> (-1 - run) & 1:
                run += 1
            end = min(end, run)
        return end

    def premise(self, state, site, width, load, c, texpr, tlo, tmod, disp):
        """Admit an access under one explicit runtime premise, or refuse.

        ``tlo`` is the lowest address the access reaches and ``tmod`` its congruence: every
        reachable address must be ``start`` plus a multiple of the width, or a premise that
        only bounds the index from above would admit an always-misaligned access."""
        if c is None or texpr is None or not load and named_parts(texpr):
            return "index has no defined source (no premise can be stated)"
        if self.partition is not None and not variable(texpr):
            # One pass's exact index: a premise on it is always true or always false.
            return f"index is the constant {render(texpr)} (no premise can be stated)"
        start = c + disp
        end = self.extent(state, start, width, load)
        floor = -4 * depth(state)
        if start < floor or start % width:
            return "array start is below the frame or misaligned"
        tmax = end - width - start
        if tmax < 0:
            return "no array bytes are available at the index-zero address"
        if (tlo - start) % width or (1 << tmod) % width:
            return f"index is not provably {width}-byte aligned"
        problem = self.frame_check(state, start, start + tmax, width, load=load)
        if problem is not None:
            return problem
        scale, index = 1, texpr
        if texpr[0] == "sh" and texpr[1] == "<<":
            scale, index = 1 << texpr[3], texpr[2]
        bound = tmax // scale + 1
        if self.check:
            row = dict(
                site=site, kind="load" if load else "store", width=width,
                # v2 may state signed (>>s) expressions; the bound is on the unsigned value.
                expression=f"(u32){render(index)}" if self.signed_shift_congruence else render(index),
                bound=bound, scale=scale, loads=sorted(load_sites(index)),
                array_sp=[start + 4 * depth(state), start + 4 * depth(state) + tmax + width],
                array_entry_sp=[start, start + tmax + width])
            if self.naming is not None:
                row["names"] = named_parts(index)       # for prove_words, which is the only one to ask for names
            if self.partition is not None:
                self.partition.outcome(site, row)
            else:
                self.premises[site] = row
        return None

    def access(self, state, site, base_register, displacement, index_register, width, load,
               value_register, signed=False):
        base = self.read(state, base_register)
        index = None if index_register is None else self.read(state, index_register)
        deferred = site in self.accesses
        if index is not None and is_ranged(index):
            self.fail("ranged stack address used as an index register")
        if base[0] == "P":
            self.fail("ranged stack address of mixed provenance used as a base")
        if not load and is_ranged(self.read(state, value_register)):
            self.fail("ranged stack address escapes to memory")
        bounded = deferred or is_ranged(base)
        if self.check and self.partition is not None:
            self.partition.accesses[site] = self.partition.accesses.get(site, 0) + 1
        if bounded:
            if base[0] != "A" or index is not None and index[0] != "S":
                self.fail("deferred access lacks one stack-derived base and a scalar index")
            else:
                hull = base if index is None else add_values(base, index)
                lo, hi, modulus = hull[1] + displacement, hull[2] + displacement, hull[3]
                if base[4]:
                    c, texpr = base[5], base[6]
                    if index is not None:
                        texpr = make("bin", "add", texpr, self.expr(state, index_register))
                else:
                    c = base[1]
                    texpr = None if index is None else self.expr(state, index_register)
                problem = None
                if lo % width or lo != hi and (1 << modulus) % width:
                    problem = f"index range is not {width}-byte aligned on every path"
                else:
                    problem = self.frame_check(state, lo, hi, width, load=load)
                if problem is None:
                    if self.check:
                        self.checked_accesses.add(site)
                        record = ["load" if load else "store", width, lo, hi, modulus]
                        if self.partition is not None:
                            self.partition.outcome(site, record)
                        else:
                            previous = self.records.get(site)
                            if previous is not None and previous != record:
                                refuse("inconsistent bounded access evidence")
                            self.records[site] = record
                            self.premises.pop(site, None)
                else:
                    reason = self.premise(state, site, width, load, c, texpr, lo, modulus, displacement)
                    if reason is None:
                        if self.check:
                            self.checked_accesses.add(site)
                            self.records.pop(site, None)
                    else:
                        if self.check:
                            raise AccessRefusal(f"stack index: {problem}; {reason}")
                if not load and lo == hi and problem is None:
                    self.mark(state, lo, width)
        elif base[0] == "A" and (index is None or index[0] == "S" and index[1] == index[2]):
            offset = base[1] + displacement + (0 if index is None else index[1])
            if self.check and self.partition is not None:
                self.partition.fixed(self, state, site, offset, width, load)
            if not load:
                self.mark(state, offset, width)
            else:
                # A fixed-offset read through an exact stack alias is a reload like `ldr [sp,#k]`.
                self.origins.add(offset)
        elif not load and base[0] != "A":
            self.writers.add(site)
        if load:
            result = TOP
            if width == 1 and not signed:
                result = ("S", 0, 255, 0)
            elif width == 2 and not signed:
                result = ("S", 0, 0xFFFF, 0)
            expr = None
            if base[0] == "S":
                address = self.address_expr(state, base_register, site)
                if index_register is not None:
                    address = make("bin", "add", address, self.address_expr(state, index_register, site))
                if displacement:
                    address = make("bin", "add", address, ("c", displacement))
                expr = make("ld", width, signed, address, site)
            elif base[0] == "A" and not bounded and (index is None or index[0] == "S" and index[1] == index[2]):
                offset = base[1] + displacement + (0 if index is None else index[1])
                expr = self.frame_load_expr(state, site, offset, width, signed)
            self.write(state, value_register, result, expr)

    # ---- transfer -----------------------------------------------------
    def derive(self, state, site, destination, left, right):
        """ADDS Rd,Rn,Rm or high ADD Rd,Rm (Rd = left + right)."""
        a, b = self.read(state, left), self.read(state, right)
        deferred = site in self.derivations
        if self.check and self.partition is not None:
            self.partition.sums[site] = self.partition.sums.get(site, 0) + 1
        kinds = (a[0], b[0])
        expr = None
        if "P" in kinds:
            self.fail("ranged stack address of mixed provenance is combined")
            result = POISON
        elif kinds == ("S", "S"):
            if deferred:
                self.fail("deferred index addition has no stack-derived operand")
            result = add_values(a, b)
            expr = make("bin", "add", *self.addend_exprs(state, left, right, site))
        elif kinds in (("A", "S"), ("S", "A")):
            alias, scalar_register = (a, right) if a[0] == "A" else (b, left)
            result = add_values(a, b)
            if deferred or alias[4]:
                scalar = self.expr(state, scalar_register)
                if alias[4]:
                    result = result[:5] + (alias[5], make("bin", "add", alias[6], scalar))
                else:
                    result = result[:5] + (alias[1], scalar)
                if self.check:
                    self.checked_derivations.add(site)
                    record = [result[1], result[2], result[3]]
                    if self.partition is not None:
                        self.partition.derived.setdefault(site, []).append(record)
                    self.derived[site] = record
            elif result[1] != result[2]:
                self.fail("core and bounded analysis disagree on an exact stack alias")
            else:
                result = exact_alias(result[1])
                if self.check and self.partition is not None:
                    self.partition.fixed_sums.setdefault(site, []).append([result[1], result[2], result[3]])
        else:
            if deferred or is_ranged(a) or is_ranged(b):
                self.fail("unsupported combination of stack-derived operands")
                result = POISON
            else:
                result = TOP
        self.write(state, destination, result, expr)

    def immediate(self, state, destination, source, amount):
        value = self.read(state, source)
        expr = None
        if value[0] == "A":
            result = norm("A", value[1] + amount, value[2] + amount, value[3], value[4],
                          None if value[5] is None else value[5] + amount, value[6])
        elif value[0] == "S":
            modulus = min(value[3], ctz(abs(amount)))
            if 0 <= value[1] + amount and value[2] + amount <= MASK:
                result = norm("S", value[1] + amount, value[2] + amount, modulus)
            else:
                result = wrapped(value[1] + amount, modulus)
            if amount:
                expr = make("bin", "add" if amount > 0 else "sub", self.expr(state, source),
                            ("c", abs(amount)))
            else:
                expr = self.expr(state, source)
        else:
            result = value
        before = state.same
        self.write(state, destination, result, expr)
        if amount == 0:
            # `adds Rd, Rs, #0` (or `subs Rd, Rs, #0`) copies Rs exactly.
            self.copied(state, destination, source, before)

    def copy_site(self, state, site):
        destination, count = self.copies[site]
        floor = -4 * depth(state)
        if destination < floor or destination + count > 0:
            refuse("ROM copy destination leaves the frame")
        # The helper hands R0 back as it came.  Where only some paths copy there (certain_address), nothing is marked, and
        # R0 stays an address that may be the local, so that a store through it marks nothing either.
        if state.regs[0] != exact_alias(destination):
            return state.regs[0] if state.regs[0][0] == "O" else OPAQUE
        self.mark(state, destination, count)
        return exact_alias(destination)

    def step(self, state, site):
        """Return [(successor or EXIT, state or None)] for one instruction."""
        raw = self.halfword(site)
        state = state.copy()
        r = lambda n: n & 7
        follow = site + 2
        if site == self.switch_site or site in self.transfers:
            # The authenticated MOV PC,Rm preserves all general registers and flags.
            self.scalar_use(state, ((raw >> 3) & 15,), "a switch destination")
            return [(target, state.copy()) for target in self.successors(site)]
        if raw & 0xF800 == 0xF000:
            second = self.halfword(site + 2)
            if second & 0xF800 != 0xF800:
                refuse("unsupported long branch encoding")
            offset = ((raw & 0x7FF) << 12) | ((second & 0x7FF) << 1)
            if offset & 0x400000:
                offset -= 0x800000
            target = site + 4 + offset
            if self.address <= target < self.end:
                if self.far_jumps.get(site) == target:
                    # A far jump the core walked: PC := target, LR := its continuation; nothing else changes.
                    state.regs[14] = TOP
                    state.exprs[14] = None
                    state.same = apart(state.same, (14,))     # LR no longer holds a copy of anything
                    return [(target, state)]
                refuse("same-owner long branches are outside this policy")
            # R12 is call-clobbered, so the analysis cannot know its value after the call,
            # yet a callee need not write it: an address held there could survive the call
            # untracked.  As for R0-R3, it is refused at the call.
            self.no_escape(state, (0, 1, 2, 3, 12), "a call argument register")
            if not self.carry_callee_saved and self.callee_watch is None:
                # Callee-saved obliges a callee to restore R4-R11, not to leave them unread: without
                # the #350 callee walk below, a ranged address there is refused.
                self.no_escape(state, range(4, 12), "a callee-saved register at a call")
            self.writers.add(site)
            self.watch_call(state, site, target)
            result = None
            if site in self.copies:
                result = self.copy_site(state, site)
            elif self.results is not None:
                result = self.results(state, site, target, self.check)
            for register in (0, 1, 2, 3, 12, 14):
                state.regs[register] = TOP
                state.exprs[register] = None
            state.same = apart(state.same, (0, 1, 2, 3, 12, 14))
            self.lose_numbers(state, site, target)
            if result is not None:
                state.regs[0] = result
            if site not in self.copies:
                state.exprs[0] = make("ret", site)      # a result with a range keeps its name
            state.flags = None
            return [(site + 4, state)]
        if raw & 0xF000 == 0xD000:
            condition = (raw >> 8) & 15
            if condition >= 14:
                refuse("software interrupts and undefined encodings are outside this policy")
            displacement = raw & 0xFF
            target = site + 4 + 2 * (displacement - 256 if displacement & 0x80 else displacement)
            taken, fall = state, state
            if state.flags is not None:
                register, (kind, operand) = state.flags
                right = const(operand) if kind == "imm" else self.read(state, operand)
                # Every member of the compared register's copy class holds the compared value.
                holders = [register] if state.same is None else \
                    [n for n in range(16) if n not in (13, 15) and state.same[n] == state.same[register]]
                taken, fall = state.copy(), state.copy()
                for holder in holders:
                    taken_value, fall_value = refine(condition, state.regs[holder], right)
                    if taken is not None:
                        if taken_value is None:
                            taken = None
                        else:
                            taken.regs[holder] = taken_value
                    if fall is not None:
                        if fall_value is None:
                            fall = None
                        else:
                            fall.regs[holder] = fall_value
            return [(target, taken), (follow, fall)]
        if raw & 0xF800 == 0xE000:
            displacement = raw & 0x7FF
            return [(site + 4 + 2 * (displacement - 2048 if displacement & 0x400 else displacement), state)]
        if raw & 0xFF00 == 0x4700:
            if raw & 0x87:
                refuse("unsupported branch-exchange form")
            self.no_escape(state, RETURN_VISIBLE, "a return register")
            return [(EXIT, None)]
        if raw & 0xFE00 == 0xBC00:
            count = bin(raw & 0x1FF).count("1")
            if count > depth(state):
                refuse("pop leaves the tracked frame")
            state.kinds = state.kinds[:-count]
            state.init = trim_init(state.init, depth(state))
            for register in range(8):
                if raw & (1 << register):
                    self.write(state, register, TOP)
            if raw & 0x100:
                self.no_escape(state, RETURN_VISIBLE, "a return register")
                return [(EXIT, None)]
            return [(follow, state)]
        if raw & 0xFE00 == 0xB400:
            registers = [register for register in range(8) if raw & (1 << register)]
            if raw & 0x100:
                registers.append(14)
            self.no_escape(state, registers, "a push")
            before = depth(state)
            state.kinds = state.kinds + ("S",) * len(registers)
            state.init |= byte_mask(-4 * depth(state), -4 * before)
            return [(follow, state)]
        if raw & 0xFF00 == 0xB000:
            words = raw & 0x7F
            if raw & 0x80:
                if depth(state) + words > MAX_FRAME_WORDS:
                    refuse("frame exceeds the bounded tracked size")
                state.kinds = state.kinds + ("L",) * words
            else:
                if words > depth(state):
                    refuse("stack release leaves the tracked frame")
                state.kinds = state.kinds[:len(state.kinds) - words]
                state.init = trim_init(state.init, depth(state))
            return [(follow, state)]
        if raw & 0xF800 == 0xA800:
            offset = -4 * depth(state) + 4 * (raw & 255)
            self.origins.add(offset)
            self.write(state, r(raw >> 8), exact_alias(offset))
            return [(follow, state)]
        if raw & 0xF800 == 0x4800:
            literal = ((site + 4) & ~3) + 4 * (raw & 255)
            value = TOP
            if self.address <= literal and literal + 4 <= self.end:
                value = const(int.from_bytes(self.data[literal - self.address:literal - self.address + 4], "little"))
            self.write(state, r(raw >> 8), value)
            return [(follow, state)]
        if raw & 0xF000 == 0x5000:
            operation = (raw >> 9) & 7
            width = (4, 2, 1, 1, 4, 2, 1, 2)[operation]
            self.access(state, site, r(raw >> 3), 0, r(raw >> 6), width, operation >= 3,
                        r(raw), signed=operation in (3, 7))
            return [(follow, state)]
        if raw & 0xE000 == 0x6000:
            byte = raw & 0x1000
            width = 1 if byte else 4
            self.access(state, site, r(raw >> 3), ((raw >> 6) & 31) * width, None, width,
                        bool(raw & 0x800), r(raw))
            return [(follow, state)]
        if raw & 0xF000 == 0x8000:
            self.access(state, site, r(raw >> 3), ((raw >> 6) & 31) * 2, None, 2,
                        bool(raw & 0x800), r(raw))
            return [(follow, state)]
        if raw & 0xF000 == 0x9000:
            offset = -4 * depth(state) + 4 * (raw & 255)
            if raw & 0x800:
                # A word reloaded by a fixed SP offset is a scalar (a spill) or a constant-index
                # element; either way no premise may let a variable index range over it.  A
                # store alone is no boundary: agbcc at -O2 never spills without reloading, and
                # constant-index element stores and aggregate copy tails write array words.
                self.origins.add(offset)
                self.write(state, r(raw >> 8), TOP)
            else:
                if is_ranged(state.regs[r(raw >> 8)]):
                    self.fail("ranged stack address escapes to memory")
                self.mark(state, offset, 4)
            return [(follow, state)]
        if raw & 0xF000 == 0xC000:
            base = r(raw >> 8)
            registers = [register for register in range(8) if raw & (1 << register)]
            pointer = state.regs[base]
            if is_ranged(pointer):
                self.fail("block transfer through a ranged stack address")
            if raw & 0x800:
                if pointer[0] == "A" and pointer[1] == pointer[2]:
                    self.origins.add(pointer[1])     # a block reload of local words
                for register in registers:
                    self.write(state, register, TOP)
            else:
                self.no_escape(state, registers, "a block store")
                if pointer[0] == "A" and pointer[1] == pointer[2]:
                    self.mark(state, pointer[1], 4 * len(registers))
                elif pointer[0] != "A":
                    self.writers.add(site)
            if not (raw & 0x800 and base in registers):
                moved = pointer
                if pointer[0] == "A" and pointer[1] == pointer[2]:
                    moved = exact_alias(pointer[1] + 4 * len(registers))
                elif pointer[0] == "S" and pointer[1] == pointer[2]:
                    moved = pointer[:1] + (pointer[1] + 4 * len(registers),
                                           pointer[2] + 4 * len(registers)) + pointer[3:]
                    if moved[2] > MASK:
                        moved = TOP
                elif pointer[0] == "S":
                    moved = TOP
                self.write(state, base, moved)
            return [(follow, state)]
        if raw & 0xFC00 == 0x4400:
            operation = (raw >> 8) & 3
            destination = (raw & 7) | ((raw >> 4) & 8)
            source = (raw >> 3) & 15
            if operation == 0:
                self.derive(state, site, destination, destination, source)
            elif operation == 1:
                self.scalar_use(state, (destination, source), "a comparison")
                state.flags = (destination, ("reg", source)) if destination < 13 and source < 13 else None
                return [(follow, state)]
            elif operation == 2:
                if destination == 15:
                    if source != 14:
                        refuse("unsupported program-counter move")
                    self.no_escape(state, RETURN_VISIBLE, "a return register")
                    return [(EXIT, None)]
                value = self.read(state, source)
                if source == 13:
                    self.origins.add(value[1])
                before = state.same
                self.write(state, destination, value, None if source in (13, 15) else
                           self.expr(state, source))
                if source not in (13, 15):
                    self.copied(state, destination, source, before)
            return [(follow, state)]
        if raw & 0xFC00 == 0x4000:
            operation = (raw >> 6) & 15
            destination, source = r(raw), r(raw >> 3)
            a, b = state.regs[destination], state.regs[source]
            expr_a, expr_b = self.expr(state, destination), self.expr(state, source)
            self.scalar_use(state, (source,) if operation in (9, 15) else (destination, source),
                            "an arithmetic or logical operation")
            state.flags = None
            if operation == 10:
                state.flags = (destination, ("reg", source))
                return [(follow, state)]
            if operation in (8, 11):
                return [(follow, state)]
            result, expr = TOP, None
            if operation in ALU_EXPR:
                expr = make("bin", ALU_EXPR[operation], expr_a, expr_b)
            if a[0] == "S" and b[0] == "S":
                if operation == 0:      # each operand's known low zero bits survive
                    zeros = max(low_zeros(a), low_zeros(b))
                    result = norm("S", 0, min(a[2], b[2]), zeros) if zeros < 32 else const(0)
                elif operation in (1, 12):
                    bound = (1 << max(a[2], b[2]).bit_length()) - 1
                    zeros = min(low_zeros(a), low_zeros(b))
                    result = norm("S", 0, bound, zeros if zeros < 32 else 0)
                elif operation == 13 and a[2] * b[2] <= MASK:
                    result = norm("S", a[1] * b[1], a[2] * b[2], 0)
                elif operation == 14:
                    result = norm("S", 0, a[2], 0)
            self.write(state, destination, result, expr)
            state.flags = None
            return [(follow, state)]
        if raw & 0xE000 == 0x0000 and raw & 0x1800 != 0x1800:
            operation, amount = (raw >> 11) & 3, (raw >> 6) & 31
            destination, source = r(raw), r(raw >> 3)
            value = state.regs[source]
            if operation == 0 and amount == 0:
                before = state.same
                self.write(state, destination, value, self.expr(state, source))
                self.copied(state, destination, source, before)
            else:
                self.scalar_use(state, (source,), "a shift")
                result = TOP
                symbol = ("<<", ">>", ">>s")[operation]
                shift = amount or 32 if operation else amount
                if value[0] == "S":
                    if operation == 0:
                        result = shift_left(value, amount)
                    elif operation == 1:
                        result = shift_right(value, amount or 32)
                    elif amount and value[2] <= SIGNED_MAX:
                        result = shift_right(value, amount)
                    elif amount and self.signed_shift_congruence:
                        result = arithmetic_shift_right(value, amount)
                self.write(state, destination, result,
                           shift_expr(symbol, self.expr(state, source), shift))
            state.flags = None
            return [(follow, state)]
        if raw & 0xF800 == 0x1800:
            operation = (raw >> 9) & 3
            destination, source, third = r(raw), r(raw >> 3), r(raw >> 6)
            if operation == 0:
                self.derive(state, site, destination, source, third)
            elif operation == 1:
                self.scalar_use(state, (source, third), "a register subtraction")
                a, b = state.regs[source], state.regs[third]
                result = TOP
                if a[0] == "S" and b[0] == "S":
                    modulus = min(a[3], b[3])
                    result = norm("S", a[1] - b[2], a[2] - b[1], modulus) if a[1] >= b[2] else \
                        wrapped(a[1] - b[1], modulus)
                self.write(state, destination, result,
                           make("bin", "sub", self.expr(state, source), self.expr(state, third)))
            else:
                self.immediate(state, destination, source, third if operation == 2 else -third)
            state.flags = None
            return [(follow, state)]
        if raw & 0xE000 == 0x2000:
            operation, register, value = (raw >> 11) & 3, r(raw >> 8), raw & 255
            if operation == 0:
                self.write(state, register, const(value))
            elif operation == 1:
                self.scalar_use(state, (register,), "a comparison")
                state.flags = (register, ("imm", value))
                return [(follow, state)]
            else:
                self.immediate(state, register, register, value if operation == 2 else -value)
            state.flags = None
            return [(follow, state)]
        refuse(f"unsupported instruction 0x{raw:04x} at 0x{site:08X}")

    # ---- driver -------------------------------------------------------
    def successors(self, site):
        if site == self.switch_site:
            return self.switch_edges
        if site in self.transfers:
            return self.transfers[site]
        raw = self.halfword(site)
        if raw & 0xF800 == 0xF000:
            import far_jump_profile as far_jump
            return far_jump.raw_successors(site, self.far_jumps)
        if raw & 0xF000 == 0xD000:
            displacement = raw & 0xFF
            return (site + 4 + 2 * (displacement - 256 if displacement & 0x80 else displacement), site + 2)
        if raw & 0xF800 == 0xE000:
            displacement = raw & 0x7FF
            return (site + 4 + 2 * (displacement - 2048 if displacement & 0x400 else displacement),)
        if raw & 0xFF00 == 0x4700 or raw & 0xFF00 == 0xBD00 or raw == 0x46F7:
            return ()
        return (site + 2,)

    def reaches(self, sources):
        """Every site reachable in one or more steps from any of ``sources``."""
        seen, pending = set(), [successor for source in sources for successor in self.successors(source)]
        while pending:
            site = pending.pop()
            if site in seen or not self.address <= site < self.end:
                continue
            seen.add(site)
            pending.extend(self.successors(site))
        return seen

    def syntactic_sites(self):
        sites, pending = set(), [self.address]
        while pending:
            site = pending.pop()
            if site in sites:
                continue
            if not self.address <= site < self.end or site % 2:
                refuse("control flow leaves the verified body")
            sites.add(site)
            raw = self.halfword(site)
            if raw & 0xF800 == 0xF000:
                sites.add(site + 2)
            pending.extend(self.successors(site))
        return sites

    def join_states(self, old, new, site, visits):
        if old is None:
            return new
        if old.kinds != new.kinds:
            refuse("inconsistent frame layout at a control-flow join")
        regs = []
        for previous, incoming in zip(old.regs, new.regs):
            joined = join_values(previous, incoming)
            regs.append(widen(previous, joined, self.thresholds, visits))
        exprs = tuple(left if left == right else None for left, right in zip(old.exprs, new.exprs))
        flags = old.flags if old.flags == new.flags else None
        # Two registers stay in one copy class only if they are in one class on both paths.
        same = None if old.same is None or new.same is None else classes(tuple(zip(old.same, new.same)))
        return State(old.kinds, old.init & new.init, tuple(regs), exprs, flags, same)

    def run(self):
        exprs = tuple(("entry", n) if n < 4 else None for n in range(16))
        entry = State((), 0, tuple([TOP] * 16), exprs, None, tuple(range(16)))
        return self.fixpoint(entry)

    def fixpoint(self, entry):
        """The widened fixpoint from ``entry``, then one checked step of every state; the sites reached."""
        import stack_index_pass_partition_profile as passes
        return passes.fixpoint(self, entry)


FORWARD_PREMISE = ("unproved runtime premise: a trusted call (a callee called without stack pointer "
                   "arguments while every released word is below the caller's SP; it is not inspected), "
                   "including everything it calls, does not read a stack word below the trusted callee's "
                   "entry SP before writing it, and neither do interrupt handlers, so no released "
                   "forwarded pointer word is read")


def moves_sp_down(raw):
    """SUB SP,#imm, ADD SP,Rm or MOV SP,Rm: an SP move that does not write the words it covers."""
    if raw & 0xFF80 == 0xB080:
        return True
    return raw & 0xFC00 == 0x4400 and ((raw >> 8) & 3) in (0, 2) and (raw & 7) | ((raw >> 4) & 8) == 13


def forwarding_evidence(analysis, forwarding):
    """Bind the forwarded slots and refuse owner code that could read a released word unseen.

    A callee that forwarded a pointer leaves the word in memory below the owner's SP. The owner
    is refused if, anywhere after such a call, it moves SP down over memory without writing
    it, or passes stack pointers to a walked callee (which is not told about the word)."""
    releases = forwarding["releases"]
    after = analysis.reaches(site for site, _ in releases)
    trusted = []
    for site in sorted(after):
        raw = analysis.halfword(site)
        if moves_sp_down(raw):
            refuse("the owner moves SP down after a callee released a forwarded pointer word")
        if site in forwarding["walked"]:
            refuse("the owner passes stack pointers to a callee after a callee released a "
                   "forwarded pointer word")
        if raw & 0xF800 == 0xF000 and site not in analysis.far_jumps:
            offset = ((raw & 0x7FF) << 12) | ((analysis.halfword(site + 2) & 0x7FF) << 1)
            trusted.append([site, site + 4 + (offset - 0x800000 if offset & 0x400000 else offset)])
    return {"slots": forwarding["slots"], "released": releases, "trusted_calls": trusted,
            "trusted_callee_calls": forwarding["trusted"],
            "premise": FORWARD_PREMISE if releases else None, "premise_proved": False}


def forwarded_lines(evidence):
    """The report line for the recorded premise, when a forwarded word was released."""
    found = evidence.get("forwarded_stack_arguments")
    if not found or found["premise"] is None:
        return []
    words = ", ".join(f"entry_SP{position:+#x} after call 0x{site:08X}"
                      for site, positions in found["released"] for position in positions)
    calls = ", ".join([f"0x{site:08X}" for site, _ in found["trusted_calls"]] +
                      [f"0x{site:08X}" for _, site, _ in found["trusted_callee_calls"]]) or "none"
    return [f"* forwarded stack argument premise: released words {words}; trusted calls {calls}; "
            f"{found['premise']}"]


def prove(data, address, verified_sites, derivations, accesses, copies, *, selector=SELECTOR,
          forwarding=None, spills=frozenset(), callee_span=None, returned=None, callee_watch=None,
          carry_callee_saved=True, far_jumps=None, pass_partition=None, call_results=None, named_values=None,
          tables=None):
    import stack_index_frame_words_profile as frame_words

    def attempt(partitioned, naming=None, results=None):
        # The #350 callee walk checks each call either analysis makes.
        return frame_words.prove(functools.partial(prove_words, callee_watch=callee_watch,
                                                   carry_callee_saved=carry_callee_saved,
                                                   far_jumps=far_jumps, partitioned=partitioned,
                                                   naming=naming, results=results, tables=tables),
                                 data, address, verified_sites, derivations, accesses, copies,
                                 selector=selector, forwarding=forwarding, spills=spills,
                                 callee_span=callee_span, returned=returned or {}, proof=callee_watch)

    def ranged(results):
        run = functools.partial(attempt, results=results)
        return run(False) if pass_partition is None else pass_partition.run(run)

    def derived():
        return ranged(None) if call_results is None else \
            call_results.run(ranged, called(data, address, verified_sites))
    return derived() if named_values is None else \
        named_values.run(derived, lambda names: attempt(False, naming=names))


def called(data, address, sites):
    """{site: target} of the BL pairs at ``sites`` (instructions of the verified body) that leave the body."""
    def half(site):
        return int.from_bytes(data[site - address:site - address + 2], "little")
    found = {}
    for site in sites:
        first = half(site)
        if first & 0xF800 == 0xF000:
            offset = ((first & 0x7FF) << 12) | ((half(site + 2) & 0x7FF) << 1)
            found[site] = site + 4 + (offset - 0x800000 if offset & 0x400000 else offset)
    return {site: target for site, target in found.items() if not address <= target < address + len(data)}


def prove_words(data, address, verified_sites, derivations, accesses, copies, *, selector=SELECTOR,
                forwarding=None, analysis_type=None, leaf_switch=None, callee_watch=None,
                carry_callee_saved=True, far_jumps=None, partitioned=False, naming=None, results=None, tables=None):
    """One analysis; ``analysis_type`` (frame words) replaces the plain one when given.

    ``partitioned``: the pass-partition retry (stack_index_pass_partition_profile).
    ``naming``: the named-values attempt's names, (site, register) (stack_index_named_values_profile).
    ``results``: the call results of an attempt that has them (stack_index_call_results_profile.Results).
    ``tables``: the bound OwnerSwitch of a default-path owner with its own jump tables."""
    from scroll_wave_table_index import OWNER, ScrollWaveAnalysis
    scroll_wave = address == OWNER and selector == SELECTOR and analysis_type is None
    factory = ScrollWaveAnalysis if scroll_wave else analysis_type or Analysis
    analysis = factory(bytes(data), address, derivations, accesses, dict(copies),
                                           signed_shift_congruence=selector == SELECTOR_V2,
                                           callee_watch=callee_watch)
    if not carry_callee_saved:
        analysis.carry_callee_saved = False
    if far_jumps:
        if leaf_switch is not None:
            refuse("far jumps exclude the bounded-index leaf switch")
        analysis.far_jumps = dict(far_jumps)
    if leaf_switch is not None:
        from owner_switch_buffer_profile import OwnerSwitch
        if (type(leaf_switch) is not OwnerSwitch or selector != SELECTOR_V2 or analysis_type is not None
                or forwarding is not None or copies or leaf_switch.key[:3] != (bytes(data), address, {})
                or set(verified_sites) != leaf_switch.instructions):
            refuse("bounded-index switch requires its exact authenticated call-free owner")
        analysis.switch_site = leaf_switch.record["transfer"]
        analysis.switch_edges = tuple(leaf_switch.record["successors"])
    if tables is not None:
        # The dispatches, and the BLs inside the owner that its walk takes as jumps, from the authenticated record.
        from owner_switch_buffer_profile import OwnerSwitch
        if type(tables) is not OwnerSwitch or leaf_switch is not None or scroll_wave or \
                tables.key[:2] != (bytes(data), address) or set(verified_sites) != tables.instructions:
            refuse("a variable index beside a jump table requires the authenticated owner and its complete graph")
        analysis.transfers = tables.transfers()
        analysis.far_jumps = {**analysis.far_jumps, **tables.branches, **tables.far_jumps}
    sites = analysis.syntactic_sites()
    if sites - set(verified_sites) - {site + 2 for site in sites
                                       if analysis.halfword(site) & 0xF800 == 0xF000} or \
            set(verified_sites) - sites:
        refuse("raw Thumb CFG differs from the verified instruction set")
    if scroll_wave:
        analysis.bind(verified_sites)
    if partitioned:
        import stack_index_pass_partition_profile as passes
        if scroll_wave or leaf_switch is not None:
            refuse("the pass-partition retry excludes the scroll-wave table and the leaf switch")
        analysis.partition = passes.Partition(analysis)
    if naming is not None:
        analysis.naming = naming
    if results is not None:
        analysis.results = results
        results.start()
    states = analysis.run()
    reachable_derivations = {site for site in derivations if site in states}
    reachable_accesses = {site for site in accesses if site in states}
    if reachable_derivations - analysis.checked_derivations or \
            reachable_accesses - analysis.checked_accesses:
        refuse("a deferred stack index site was not proved")
    if not analysis.records and not analysis.premises:
        refuse("no variable stack index access to prove")
    # A field the owner may itself have written before the load is not purely the caller's.
    written = analysis.reaches(analysis.writers)
    preconditions, named = [], set()
    for _, row in sorted(analysis.premises.items()):
        loads, names = row.pop("loads"), row.pop("names", set())
        # Where a named value comes from is not derived, so this owner may have written it.
        preconditions.append(dict(row, may_be_owner_written=bool(names) or any(site in written for site in loads)))
        named |= names
    evidence = {"schema": SCHEMAS[selector],
            "accesses": [[site - address, *record] for site, record in sorted(analysis.records.items())],
            "derivations": [[site - address, *record] for site, record in sorted(analysis.derived.items())],
            "preconditions": preconditions}
    if forwarding is not None:
        evidence["forwarded_stack_arguments"] = forwarding_evidence(analysis, forwarding)
    if analysis_type is not None:
        evidence["frame_words"] = analysis.frame_words_evidence()
    if partitioned:
        evidence["pass_partitions"] = analysis.partition.passes
    if results is not None:
        evidence["call_results"] = {"results": results.evidence()}
    if naming is not None:
        import stack_index_named_values_profile as named_values
        evidence["named_values"] = named_values.evidence(named, states, analysis.halfword)
    return evidence


class StackIndexBufferProof(rom_copy.RomTableCopyBufferProof):
    """The ROM-table-copy buffer walk with variable stack indices deferred to the analysis above."""

    selector = SELECTOR

    def __init__(self, rom, mapping, index, objects, *, rodata=None, data=None, address=None):
        super().__init__(rom, mapping, index, objects, rodata=rodata, data=data, address=address)
        self.index_policy = Policy(address, len(data), self.selector)
        # The plain mapped span: frame words walk callees without charging this proof's budget.
        self.index_policy.callee_span = lambda callee: match.BufferCallProof.span(self, callee)
        self.index_policy.callee_watch = self

    def index_copies(self):
        return {site: (record["destination_offset"], record["count"])
                for site, record in self.copies.items()}

    def copy_manifest(self):
        """Struct and plain-store initialisation needs no helper; only report the copies seen."""
        if self.copies:
            return super().copy_manifest()
        return dict(schema=rom_copy.SCHEMA, helper=None, contract=rom_copy.CONTRACT, copies=[],
                    object_initializer=self.rodata, conditions=[], physical_access_proved=False,
                    nonaliasing_proved=False)


class StackIndexV2BufferProof(StackIndexBufferProof):
    """v2: buffer callees may forward the owner's frame pointers as their callees' stack arguments."""
    selector = SELECTOR_V2
    forwarded_stack_arguments = True

    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.forward_slot_records = set()   # (callee, store site, callee entry-SP offset, owner offset)
        self.forward_releases = {}           # owner call site -> owner entry-SP offsets released
        self.forward_trusted_calls = set()   # (caller, site, target) trusted under the premise
        self.walked_sites = set()
        self.index_policy.forwarding = self

    def check_call(self, address, aliases, stack, slots=None, *, site=None, **kwargs):
        """Owner-level call: record the words the walked callee released below the owner's SP."""
        result = super().check_call(address, aliases, stack, slots, site=site, **kwargs)
        self.walked_sites.add(site)
        stale = match.stale_words(result)
        if stale:
            self.forward_releases.setdefault(site, set()).update(
                position - 4 * len(stack) for position in stale)
            result = type(result)({key: value for key, value in result.items()
                                   if key not in stale.values()})
        return result

    def forwarding_facts(self):
        return {"releases": [[site, sorted(positions)] for site, positions in sorted(self.forward_releases.items())],
                "walked": frozenset(self.walked_sites),
                "slots": sorted(list(record) for record in self.forward_slot_records),
                "trusted": sorted(list(record) for record in self.forward_trusted_calls)}
