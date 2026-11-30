"""Closure slots on the default Thumb path, retried after the plain walk refuses (rule CF).

A closure is a small struct in the owner's own frame that holds the address of one of the owner's
locals and a function pointer, handed by address to a list walker that calls back through it:

    closure.argument = &found;  closure.callback = func_0809AC88;
    func_080C7CC0(list, func_0809ABE8, &closure);   /* 0809ABE8 loads both words, calls back */

The default buffer walks (`match.BufferCallProof` with stack arguments and exact call-via targets:
the plain path, the plain and function-literal data-buffer proofs and the function-buffer proof)
admit the owner's store of a frame address into its own frame word as a pointer-bearing slot, and
refuse any callee's load of that word:

    buffer access overlaps a pointer-bearing argument slot

That is the only trigger.  After it, and only then, the same walk is run once more with the
exact-word machinery of `protected_descriptor_word_profile` (the `protected-descriptor-word-v1`
selector's `word_memory`, `prune_words` and lifetime check, unchanged) on the same proof class, so
an exact aligned word load of a live closure word yields the value the owner stored there: a frame
address, whose later accesses are bounds-checked as every alias's are, or a call-target fact
(`call_via_target_profile.CallTarget`), through which the walk resolves a `_call_via_rN` call, or an
image table address (`call_via_target_profile.TableAddress`), through which it loads one.
Every walk that does not refuse at the trigger is the walk it was before.

The kill set.  Each item removes a word's value (or every word's), so a later load of it refuses:
a pointer word stays a pointer-bearing slot of the owner, so its load without a surviving value is
refused, never read as a scalar; a constant word's load without a value is an unknown scalar.

* K1, writes.  Any store that overlaps a word, of any width, through an exact frame address, by the
  owner or by a walked callee, removes its value; a block store refuses.  An exact aligned word
  store of a frame address or a known constant gives the word that value, but only the owner makes
  a new word and only the owner stores a frame address (K5): a walked callee's store of a frame
  address refuses, as the plain walk refuses it ("buffer pointers cannot be stored or spilled"); its
  store of a known constant over a constant word replaces the value, and any other store of its
  removes the value.
* K2, code that is not walked.  While any word is live every call is walked: the owner's pointer
  slots are incoming stack words of every callee, a summary (copy helper, BIOS wrapper, BIOS fill)
  refuses a call made with words, and the dead-register rule does not replace a call made with
  words (DeadStackRegisters.call).  An SWI anywhere in a walk refuses.  The one call that keeps
  the words without a walk is a compiler-runtime summary whose native proof shows no memory operand
  and SP moved only below the call's own SP and back: it returns `summary_result`, every word
  unchanged.  The rule refuses outright when the #350 callee watch records an
  escape, a dangling frame address or a stale reach of frame words.
* K3, loops.  A load of a word whose owner store lies on a cycle of the owner's control flow
  refuses.  Words join as every walk state does: a value survives a join only when it is the same
  on every edge, back edges included.
* K4, joins.  As K3: equal on every edge, or no value.
* K5, frames.  Only the owner's own stores (its span, depth 0) make words; a word outside the live
  frame is dropped at every frame change, and no frame is allocated after one is released (the
  selector's lifetime check, on the owner and on every walked callee).
* K6, stores the walk cannot place.  While a frame address is live in a word, a plain single store
  (STR, STRH, STRB) whose base is not SP, PC or a tracked frame address, and whose index and value
  are not SP, PC or a tracked frame address either, keeps every word's value, under the walk's
  standing frame premise (`standing_premise`, `untracked-pointer-frame-v1`): the frame proof already
  relies on it for the saved return address and registers, and every framed report states it.  Inside
  walked code such a base is not derived from SP: an alias cannot reach an untracked register (any
  other read of one refuses), R4-R11 frame addresses a callee inherits are the #350 callee watch's,
  and a callee's own frame addresses are bounded by its own frame proof; an escape is refused, or
  premised, and a premised escape refuses this rule (below).  The watch cannot read a closure word, so
  each call's buffer walk notes how its own subtree resolved call-via calls (``capture_*``), and that
  call's check walks a call resolved through a closure word to one target at that target instead of
  premising it; a keep is refused while the check premised any call the walk resolved through a
  closure word (``PREMISED``).  Every other store the walk cannot place
  refuses while a frame address is live in a word (a block store, a frame address as its index or
  value), and an unplaced store removes every word's value when none is.  The finished walk then
  requires the premise line in the report (``standing_premise.require``) and records the kept sites.
  ``UNPLACED.enabled = False`` restores the refusal.
* K7, call targets.  A call-target fact loaded from a word keeps the calls the stored fact had
  crossed before the store, and gains the origin ("slot", owner store site), so `call_via` checks
  those crossings when it resolves a call through it and names the slot in its target line.

A walk the retry admits records, in the buffer proof's report lines and fingerprint: the trigger,
and for every reloaded word the owner offset, the values it was reloaded with, the owner store
sites and the reload sites; only when K6 kept words, the premise and the kept store sites; and, only
when there are any, the calls the callee-saved check walked at their closure-word targets.
"""
import json
import re

NAME = "closure-slot-retry-v1"
TRIGGER = "buffer access overlaps a pointer-bearing argument slot"
LINE = "* buffer closure slot: "
SUMMARY = ("exact aligned frame words the owner stored, a frame address or a call-target fact, reloaded by "
           "exact word loads while every call is walked; any other store to a word, a store the walk cannot "
           "place, a block store and a dead-register call remove values; owner stores on a loop excluded")
# The summary of a walk in which K6 kept words across a store the walk cannot place (``UNPLACED``).
SUMMARY_KEPT = ("exact aligned frame words the owner stored, a frame address or a call-target fact, reloaded by "
                "exact word loads while every call is walked; any other store to a word, a block store and a "
                "dead-register call remove values, and a store the walk cannot place keeps every value while a "
                "frame address is live in a word, under the frame premise, and removes them otherwise; owner "
                "stores on a loop excluded")
NO_ROOT = "closure slots: a store the walk cannot place keeps words only where the report's root is known"
PREMISED = ("closure slots: a store the walk cannot place keeps words only where the callee-saved check walked "
            "every call the walk resolved through a closure word")
_CHAIN = re.compile(r"(?:buffer callee 0x[0-9A-F]{8}: )*")
_PLAIN_STORES = frozenset({"str", "strh", "strb"})


class RetryPolicy:
    """The one policy object of this rule: ``enabled = False`` restores the plain refusal."""

    def __init__(self, enabled):
        self.enabled = enabled

    def triggered(self, error):
        if not self.enabled or not isinstance(error, ValueError):
            return False
        text = str(error)
        return text[_CHAIN.match(text).end():] == TRIGGER


POLICY = RetryPolicy(True)


class UnplacedPolicy:
    """K6's one policy object: ``enabled = False`` restores the refusal of every store the walk cannot
    place while a frame address is live in a word."""

    def __init__(self, enabled):
        self.enabled = enabled


UNPLACED = UnplacedPolicy(True)


class WordResult(dict):
    """A walked callee's returned aliases, with the words it leaves (``words``)."""

    def __init__(self, aliases, words):
        super().__init__(aliases)
        self.words = tuple(sorted(words.items()))


class Slots:
    """The retried walk's closure words: the owner span, its store sites, the observed reloads and the
    stores the walk cannot place that kept every word (K6), with the decomp root the report is for."""

    def __init__(self, address, data, trigger, root=None):
        self.address, self.end, self.data = address, address + len(data), data
        self.trigger = trigger
        self.root = root
        self.stores = {}      # offset -> {owner store site}
        self.reloads = {}     # offset -> {(site, kind, value)}
        self.kept = set()     # {site of a store the walk cannot place that kept every word}
        self.chain = []       # the call sites the buffer walk is inside, outermost first
        self.captures = []    # the open captures (capture_open), innermost last

    def owned(self, site):
        return self.address <= site < self.end


def active(proof):
    return getattr(proof, "closure_slots", None) is not None


def capture_open(proof, site):
    """Start noting how the buffer walk of the call at ``site`` resolves call-via calls in that call's own
    subtree (``capture_call``), for the callee-saved check of the same call; None outside this rule."""
    if not active(proof):
        return None
    slots = proof.closure_slots
    capture = {"depth": len(slots.chain), "outcomes": {}, "valid": True}
    slots.captures.append(capture)
    slots.chain.append(site)
    return capture


def capture_close(proof, capture):
    """End ``capture``: {(chain of call sites below the captured call, site): target} for every call-via
    call there that the walk resolved through a closure word, to that one target, on every visit; {} when
    an inspection in the subtree was replaced by another proof (``capture_abort``); None outside this rule."""
    if capture is None:
        return None
    slots = proof.closure_slots
    if not slots.captures or slots.captures[-1] is not capture:
        raise ValueError("closure slots: unbalanced call capture")
    slots.captures.pop()
    slots.chain.pop()
    if not capture["valid"]:
        return {}
    return {key: next(iter(outcomes)) for key, outcomes in capture["outcomes"].items()
            if len(outcomes) == 1 and None not in outcomes}


def capture_call(proof, site, thunk, callee, constants):
    """Note one visit of the buffer walk to a call at ``site`` to ``thunk``: when it is a call-via call,
    its ``callee`` if resolved through a closure word (the fact in the thunk's register has a slot
    origin), else unresolved, in every open capture."""
    import match
    import call_via_target_profile as call_via
    if not active(proof) or not proof.closure_slots.captures or thunk not in match.RUNTIME_HELPERS.values():
        return
    fact = (constants or {}).get(match.ARM_REG_R0 + (thunk - match.RUNTIME_HELPERS["_call_via_r0"]) // 4)
    through_slot = callee != thunk and isinstance(fact, call_via.CallTarget) and \
        any(origin[0] == "slot" for origin in fact.origins)
    slots = proof.closure_slots
    for capture in slots.captures:
        capture["outcomes"].setdefault((tuple(slots.chain[capture["depth"] + 1:]), site), set()).add(
            callee if through_slot else None)


def capture_abort(proof):
    """An inspection was replaced by another proof (the dead-register rule): its records are discarded, so
    no open capture may be used."""
    if active(proof):
        for capture in proof.closure_slots.captures:
            capture["valid"] = False


def capture_snapshot(proof):
    """The open captures' visits and the calls the callee-saved check walked at closure-word targets
    (``slot_walked``), as ``capture_restore`` takes them (BufferCallProof._snapshot_ledgers): a pass that is
    aborted and walked again (a loop replay, a callee's retry) or replaced restores its ledgers, and with them
    these, so only the pass that stands leaves visits and walked calls.  None outside this rule."""
    if not active(proof):
        return None
    import callee_saved_watch as watch
    return (tuple((capture, {key: frozenset(outcomes) for key, outcomes in capture["outcomes"].items()},
                   capture["valid"]) for capture in proof.closure_slots.captures),
            frozenset(watch.checker_for(proof).slot_walked))


def capture_restore(proof, saved):
    """Return the open captures and the walked calls to ``saved`` (``capture_snapshot``), in place.  The
    captures are those open when it was taken, as each closes in a ``finally``; else this refuses.  A capture
    voided since stays void (``capture_abort``): a restore drops visits, it never makes a capture usable again."""
    if saved is None:
        return
    import callee_saved_watch as watch
    opened, walked = saved
    captures = proof.closure_slots.captures
    if len(opened) != len(captures) or any(capture is not now for (capture, _, _), now in zip(opened, captures)):
        raise ValueError("closure slots: call captures restored out of order")
    for capture, outcomes, valid in opened:
        capture["outcomes"] = {key: set(values) for key, values in outcomes.items()}
        capture["valid"] = capture["valid"] and valid
    checker = watch.checker_for(proof)
    checker.slot_walked.clear()
    checker.slot_walked.update(walked)


def summary_result(proof, words):
    """The result of a summarised call whose native proof shows no memory operand and SP moved only
    below the call's own SP and back (a pinned compiler runtime, runtime_summary_profile): every word
    survives unchanged, value, kind, origins and crossings.  Only a closure-slot walk has words."""
    if not active(proof):
        raise ValueError("closure words pass through a summary only in a closure-slot walk")
    return WordResult({}, dict(words))


def word_context(words, frame_base, root_frame):
    # No watched registers: an R4-R11 frame address at a call is the #350 callee watch's
    # (callee_saved_watch.core_check), as on every default walk.
    return dict(words=dict(words), frame_base=frame_base, root_frame=root_frame, watched=())


def prune_words(proof, words, stack):
    import protected_descriptor_word_profile as descriptor
    return descriptor.ProtectedDescriptorWordProof.prune_words(proof, words, stack)


def check_lifetime(proof, data, address, instructions):
    import protected_descriptor_word_profile as descriptor
    descriptor.ProtectedDescriptorWordProof.check_lifetime(proof, data, address, list(instructions))


def _offset(instruction, aliases, sp_offset):
    """The frame offset an exact word load or store addresses, or None."""
    import match
    memories = [operand for operand in instruction.operands if operand.type == match.ARM_OP_MEM]
    if len(memories) != 1 or memories[0].mem.index:
        return None
    memory = memories[0].mem
    base = sp_offset if memory.base == match.ARM_REG_SP else aliases.get(memory.base)
    return None if base is None else base + memory.disp


def _same(previous, fact):
    """One unchanged word: the same kind, the same value and the same value type (a call-target fact
    equals a plain int of its value, so equality alone would hide a fact's replacement)."""
    return previous is not None and previous[0] == fact[0] and type(previous[1]) is type(fact[1]) and \
        previous == fact and (not hasattr(fact[1], "origins") or
                              (previous[1].origins, previous[1].crossed) == (fact[1].origins, fact[1].crossed))


def kept_store(instruction, aliases, words):
    """K6: whether this step is a store the walk cannot place that keeps every word.

    Only where the selector's step refuses it ("unknown store can invalidate a live pointer word"): a
    frame address is live in a word, and the store is a plain single STR, STRH or STRB, without
    writeback, whose base, index and value registers are none of SP, PC and a tracked frame address.
    Every other store keeps the selector's step.  (No 16-bit ARMv4T Thumb store has writeback, a PC
    register or other than two operands; those terms are defensive.)"""
    import match
    if not UNPLACED.enabled or not any(kind == "pointer" for kind, _ in words.values()):
        return False
    operands = instruction.operands
    memories = [operand for operand in operands if operand.type == match.ARM_OP_MEM]
    values = [operand.reg for operand in operands if operand.type == match.ARM_OP_REG]
    if instruction.mnemonic not in _PLAIN_STORES or instruction.writeback or \
            len(operands) != 2 or len(memories) != 1 or len(values) != 1:
        return False
    memory = memories[0].mem
    named = (memory.base, *values) + ((memory.index,) if memory.index else ())
    return all(register not in (match.ARM_REG_SP, match.ARM_REG_PC) and register not in aliases
               for register in named)


def word_memory(proof, instruction, aliases, constants, stack, words, sp_offset, protected, *, root_frame=None):
    """The selector's exact-word step, with K5 (owner-only words), K6 (stores the walk cannot place)
    and K7 (slot call targets)."""
    import protected_descriptor_word_profile as descriptor
    import call_via_target_profile as call_via
    slots = proof.closure_slots
    if kept_store(instruction, aliases, words):
        # K6: every word keeps its value under the standing frame premise; finish requires the
        # premise line and records the site.
        slots.kept.add(instruction.address)
        return None, None, False, False
    before = dict(words)
    # Every alias this step can name is read before the step: the destination may overwrite it.
    offset = _offset(instruction, aliases, sp_offset)
    loaded, word_constant, word_load, pointer_store = descriptor.ProtectedDescriptorWordProof.word_memory(
        proof, instruction, aliases, constants, stack, words, sp_offset, protected, root_frame=root_frame)
    owner = slots.owned(instruction.address)
    if pointer_store and not owner:
        # K5 (rv-T-2 CF-1): a frame address a walked callee stores would sit in an owner word that is
        # neither a word nor a pointer slot, and a later reload would read it as an unknown scalar.
        raise ValueError("buffer pointers cannot be stored or spilled")
    for slot, fact in list(words.items()):
        if _same(before.get(slot), fact):
            continue
        if owner:
            slots.stores.setdefault(slot, set()).add(instruction.address)
        elif slot not in before or before[slot][0] != fact[0]:
            del words[slot]       # K5: a walked callee replaces a value with one of the same kind only
    if word_load:
        kind, value = ("pointer", loaded[1]) if loaded is not None else ("constant", word_constant)
        if isinstance(value, call_via.FACTS):
            stores = slots.stores.get(offset, ())
            word_constant = value = type(value)(
                value, value.origins | {("slot", site) for site in stores}, value.crossed)
        slots.reloads.setdefault(offset, set()).add((instruction.address, kind, int(value)))
    return loaded, word_constant, word_load, pointer_store


def _cyclic_sites(instructions):
    """The owner sites on a cycle of its control flow; every site when it has an indirect jump."""
    import match
    import far_jump_profile as far_jump
    by_address = {item.address: item for item in instructions}
    successors = {}
    for site, item in by_address.items():
        regs = [operand.reg for operand in item.operands if operand.type == match.ARM_OP_REG]
        if item.mnemonic == "bx" or item.mnemonic == "pop" and match.ARM_REG_PC in regs:
            successors[site] = ()
        elif item.id == match.ARM_INS_B:
            successors[site] = (item.operands[0].imm,) + (
                (site + item.size,) if item.cc not in (match.ARM_CC_AL, match.ARM_CC_INVALID) else ())
        elif match.CS_GRP_CALL in item.groups:
            successors[site] = far_jump.successors(item)     # a far jump the walk took: its target only
        elif match.ARM_REG_PC in item.regs_access()[1]:
            return set(by_address)          # an owner switch or other indirect jump: no exact CFG
        else:
            successors[site] = far_jump.successors(item)
    cyclic = set()
    for start in by_address:
        pending, seen = list(successors[start]), set()
        while pending:
            site = pending.pop()
            if site == start:
                cyclic.add(start)
                break
            if site in seen or site not in successors:
                continue
            seen.add(site)
            pending.extend(successors[site])
    return cyclic


def finish(proof, instructions):
    """The retried walk's own checks (K2 escapes, K3 owner loops, K5 owner lifetime, K6 the frame
    premise) and its record."""
    import callee_saved_watch as watch
    import standing_premise
    slots = proof.closure_slots
    items = list(instructions.values()) if isinstance(instructions, dict) else list(instructions)
    if not slots.reloads:
        raise ValueError("closure slots: the retried walk reloaded no closure word")
    premises = watch.premise_lines(proof)
    if any(watch.ESCAPE_PREMISE in line or watch.STALE_PREMISE in line or line.startswith(watch.FACT_PREFIX)
           for line in premises):
        raise ValueError("closure slots exclude escaped, dangling and stale-reach frame addresses")
    cyclic = _cyclic_sites(items)
    if any(site in cyclic for offset in slots.reloads for site in slots.stores.get(offset, ())):
        raise ValueError("closure slot reloaded from an owner store on a loop")
    check_lifetime(proof, slots.data, slots.address, items)
    checker = watch.checker_for(proof)
    if slots.kept:
        # K6 kept words across stores the walk cannot place: the report must state the premise, and the
        # callee-saved check must have premised no call the walk resolved through a closure word (it
        # walks such a call where this walk's own subtree resolved it, Checker.slot_target).
        if slots.root is None:
            raise ValueError(NO_ROOT)
        resolved = {site for (site, _), record in getattr(proof, "call_via_records", {}).items()
                    if any(origin[0] == "slot" for origin in record["origins"])}
        if any(record[0].startswith("call") and record[2] in resolved for record in checker.premises):
            raise ValueError(PREMISED)
        standing_premise.require(slots.data, slots.root, slots.address)
    proof.closure_retry = {
        "policy": NAME, "address": slots.address, "trigger": slots.trigger,
        "slots": [[offset, sorted(slots.stores.get(offset, ())),
                   [list(row) for row in sorted(slots.reloads[offset])]]
                  for offset in sorted(slots.reloads)]}
    if slots.kept:
        # Only then: every other record, and so its fingerprint and lines, is unchanged.
        proof.closure_retry["unplaced"] = {"premise": standing_premise.POLICY, "sites": sorted(slots.kept)}
    if checker.slot_walked:
        # The calls the callee-saved check walked at their closure-word targets instead of premising them.
        proof.closure_retry["checked"] = [list(row) for row in sorted(checker.slot_walked)]


def activate(proof, address, data, trigger, root=None):
    proof.closure_slots = Slots(address, data, trigger, root)
    proof.word_provenance = True
    proof.word_reads = {}


def retry(error, walk, make_proof, data, address, premises=None, *, reset=None, root=None):
    """The default path's retries of a refused walk: this rule's on its trigger, else the stack-index
    retry (default_stack_index_profile) on its own.  ``reset()`` runs before either fresh walk.
    ``root`` is the decomp root the report is for: K6 keeps words only where it is given.

    Returns (instructions, proof); a refused retry raises the plain refusal with its reason."""
    import default_stack_index_profile as default_index
    import call_via_target_profile as call_via
    if not POLICY.triggered(error):
        if reset is not None and default_index.POLICY.triggered(error):
            reset()
        return default_index.retry(error, walk, make_proof, data, address, premises)
    proof = make_proof()
    if not call_via.active(proof) or active(proof) or proof.word_provenance or \
            proof.index_policy is not None or proof.stack_index_retry is not None or not proof.stack_arguments:
        raise error           # only the default route's exact-target proofs take this retry
    if reset is not None:
        reset()
    activate(proof, address, data, TRIGGER, root=root)
    try:
        instructions = walk(proof)
        finish(proof, instructions)
    except ValueError as reason:
        raise ValueError(f"{error}; closure-slot retry: {reason}") from reason
    return instructions, proof


def walk(make_proof, run, data, address, premises, *, reset=None, root=None):
    """``run(make_proof())``, and on a trigger of either default retry that retry; (instructions, proof)."""
    proof = make_proof()
    try:
        return run(proof), proof
    except ValueError as error:
        return retry(error, run, make_proof, data, address, premises, reset=reset, root=root)


def _value(kind, value):
    return f"sp{value:+d}" if kind == "pointer" else f"0x{value:08X}"


def lines(proof):
    record = getattr(proof, "closure_retry", None)
    if record is None:
        return []
    unplaced = record.get("unplaced")
    out = [f"{LINE}`{record['policy']}` after `{record['trigger']}`: {SUMMARY_KEPT if unplaced else SUMMARY}"]
    for offset, stores, reloads in record["slots"]:
        values = sorted({(kind, value) for _, kind, value in reloads})
        out.append(f"{LINE}0x{record['address']:08X} sp{offset:+d} = "
                   f"{', '.join(f'{kind} {_value(kind, value)}' for kind, value in values)}; "
                   f"stored at {', '.join(f'0x{site:08X}' for site in stores) or 'none'}; "
                   f"reloaded at {', '.join(sorted({f'0x{site:08X}' for site, _, _ in reloads}))}")
    for function, site, target in record.get("checked", ()):
        out.append(f"{LINE}the callee-saved check walked the call at 0x{site:08X} in 0x{function:08X} at its "
                   f"closure-word target 0x{target:08X}")
    if unplaced:
        out.append(f"{LINE}0x{record['address']:08X} keeps every word across the stores the walk cannot place "
                   f"at {', '.join(f'0x{site:08X}' for site in unplaced['sites'])}, under "
                   f"`{unplaced['premise']}` (the frame premise line)")
    return out


def fingerprint_payload(proof):
    record = getattr(proof, "closure_retry", None)
    if record is None:
        return None
    return json.dumps(record, sort_keys=True, separators=(",", ":")).encode()
