"""One ROM-proved callback for a call-via site, under a reviewed per-address premise.

A function pointer read from a live heap object (a task's callback word, read by 0x08005C04 as
`ldr r3, [r0]` for `bl _call_via_r3` at 0x08005C0C) has no value the ROM fixes, so the default walk
cannot resolve the call (call_via_target_profile: no exact fact and no strict value) and refuses it
when a frame address is passed.  Which callback the object holds at one particular call is a fact
about game state that a review can prove from the ROM (the writers of the field that holds the
object, the creator that stored the callback, nothing that rewrites it).  That statement is admitted
only through a reviewed, per-address entry in the decomp's `config/call_via_premises.json`:

    {"0x0805F6EC": {"review": "<the review>", "rows": [{"call": "0x0805F6FA", "function": "0x08005C04",
      "site": "0x08005C0C", "register": "r3", "object": "r0", "offset": 0, "target": "0x08060E31"}]}}

The key is the function holding `call`.  A row says: when `function` is entered from `call`, the
value `register` holds at `site` (the `bl _call_via_rN` in `function`) is `target`, the one callback
the review proved.  The kit checks every row against the bytes and refuses the entry when anything
differs:

* `call` lies in the keyed function's indexed span and is `bl function`; `function` is a unique
  indexed Thumb entry;
* `site` lies in `function`'s span and is `bl _call_via_rN` for the row's register, a canonical
  thunk (`bx rN; mov r8, r8`);
* on every path of `function` from its entry to `site` (a forward walk joining every path; any
  control flow it cannot follow refuses), rN holds the word loaded from `[entry R<object> + offset]`
  with nothing else written to it, and no call (a `bl` out of the span, an SWI) and no store other than
  a PUSH lies on any path that reaches `site`: so the premise is about exactly that load, the word the
  object the caller passed at `call` holds when `function` is entered;
* `target` is odd and an indexed Thumb entry the call-via rule accepts (call_via_target_profile.entry:
  not a thunk or a runtime), outside both `function` and the keyed function (a callback that re-enters
  either is a recursion the walk does not model);
* each (call, site) pair is listed once in the whole file, with exactly one target.

Every row naming `site` in `function` is checked when a walk of `function` reaches `site`, whichever
call it names.  A row is used only at `site` while the walk inside `function` is the callee walk that `call`
entered (the innermost active callee walk, `BufferCallProof.call_via_entered`), and only when the
call-via rule has no exact value of its own: a fact or the calling function's strict value always
wins, and a premise never overrides one.  The resolved call is then checked as `bl target` exactly
as an exact call-via target is (its record's kind is "premise", origin the entering call): the
callback is walked from the call's state, so a callback that cannot be walked refuses as any callee
does.  Only the default route's exact plain and function-literal stack-argument proofs take entries,
the proofs that take call-via targets and fresh-block entries (call_via_target_profile.active).
Every report whose walk used a row prints the entry's review text verbatim and the row on one
`* buffer call-via reviewed premise:` line (its own field: the crossing premises of the call-via rule are
unproved ABI statements on `* buffer call-via premise:` lines) and binds both into its buffer fingerprint; a report that used none
is unchanged.
"""
import json

SCHEMA = 'call-via-premise-target-v1'
PREMISES_PATH = 'config/call_via_premises.json'
FIELD = '* buffer call-via reviewed premise'
ROW_KEYS = ('call', 'function', 'site', 'register', 'object', 'offset', 'target')


def snapshot(root):
    """The decomp's reviewed entry file, as bytes, or None when it has none."""
    from pathlib import Path
    try:
        return (Path(root) / PREMISES_PATH).read_bytes()
    except FileNotFoundError:
        return None


def applies(proof):
    """The default path's two exact stack-argument proofs that take call-via targets, with an entry file
    (call_via_target_profile.kit_match: match.py issues as __main__ and replays as match)."""
    import call_via_target_profile as call_via
    return call_via.active(proof) and getattr(proof, 'call_via_premises', None) is not None


def _hex(text, what):
    if not isinstance(text, str) or not text.startswith('0x') or len(text) != 10:
        raise ValueError(f"call-via premise: {what} is not a 0x-prefixed 32-bit address")
    return int(text, 16)


def _register(text, what, highest):
    names = tuple(f'r{n}' for n in range(highest + 1))
    if not isinstance(text, str) or text not in names:
        raise ValueError(f"call-via premise: {what} is not one of r0-r{highest}")
    return int(text[1:])


def parse(raw):
    """{function: (entry, [row])} from the entry file's bytes; ValueError on any malformed entry."""
    if raw is None:
        return {}
    if not isinstance(raw, bytes):
        raise ValueError("call-via premises must be the entry file's bytes")
    try:
        entries = json.loads(raw)
    except ValueError as error:
        raise ValueError(f"call-via premises: {PREMISES_PATH} is not JSON") from error
    if not isinstance(entries, dict):
        raise ValueError(f"call-via premises: {PREMISES_PATH} is not an object")
    parsed, pairs = {}, set()
    for key, entry in entries.items():
        function = _hex(key, 'an entry key')
        if not isinstance(entry, dict) or set(entry) != {'review', 'rows'} or \
                not isinstance(entry['review'], str) or not entry['review'].strip() or \
                not isinstance(entry['rows'], list) or not entry['rows']:
            raise ValueError(f"call-via premise 0x{function:08X}: an entry is a review text and rows")
        rows = []
        for row in entry['rows']:
            if not isinstance(row, dict) or set(row) != set(ROW_KEYS):
                raise ValueError(f"call-via premise 0x{function:08X}: a row has exactly {', '.join(ROW_KEYS)}")
            offset = row['offset']
            if type(offset) is not int or offset % 4 or not 0 <= offset <= 124:
                raise ValueError(f"call-via premise 0x{function:08X}: the offset is a word offset 0-124")
            target = _hex(row['target'], 'the target')
            if not target & 1:
                raise ValueError(f"call-via premise 0x{function:08X}: the target is an odd Thumb address")
            parsed_row = dict(call=_hex(row['call'], 'the call'), function=_hex(row['function'], 'the function'),
                              site=_hex(row['site'], 'the site'),
                              register=_register(row['register'], 'the register', 12),
                              object=_register(row['object'], 'the object register', 3),
                              offset=offset, target=target)
            pair = (parsed_row['call'], parsed_row['site'])
            if pair in pairs:
                raise ValueError(f"call-via premise 0x{function:08X}: the call 0x{pair[0]:08X} and site "
                                 f"0x{pair[1]:08X} are listed twice (a row names exactly one target)")
            pairs.add(pair)
            rows.append(parsed_row)
        parsed[function] = (entry, rows)
    return parsed


# ---- the structural check --------------------------------------------------------------------

def _decoder():
    from capstone import Cs, CS_ARCH_ARM, CS_MODE_THUMB
    decoder = Cs(CS_ARCH_ARM, CS_MODE_THUMB)
    decoder.detail = True
    return decoder


def _span(proof, function):
    """(start, end) of the unique indexed Thumb span starting at ``function``, or None."""
    import call_via_target_profile as call_via
    if call_via.entry(proof, function | 1) != function:
        return None
    span = call_via.function_of(proof, function)
    return span if span is not None and span[0] == function else None


def _instruction(proof, address, span):
    import match
    start, end = span
    if not start <= address < end - 1 or address % 2:
        return None
    return next(_decoder().disasm(proof.rom[address - match.ROM_BASE:min(address + 4, end) - match.ROM_BASE],
                                  address, 1), None)


def _bl_target(instruction):
    from capstone.arm import ARM_OP_IMM
    if instruction is None or instruction.mnemonic != 'bl' or len(instruction.operands) != 1 or \
            instruction.operands[0].type != ARM_OP_IMM:
        return None
    return instruction.operands[0].imm


def _loaded_word(proof, span, site, register):
    """((object register, offset), None) when rN holds at ``site``, on every path of the function from its
    entry, exactly the word the function loaded from ``[entry R<object> + offset]`` with no call and no store
    before it; else (None, the reason).

    A forward walk over the function's own instructions: entry R0-R3 are symbols, `ldr rD, [rB, #k]` with
    rB an entry symbol gives the word symbol, `mov`/`adds #0` copies keep it, every other write forgets its
    register (a call's register effects never matter: no call may precede the site), and joins keep a value
    only when equal on every edge.  Then, on the walked graph, no call
    (a `bl` out of the span, an SWI) and no store other than a PUSH may lie on any path that reaches the
    site: a callee could have rewritten the object's word, or an entry register held across the call could
    rest on the callee-saved ABI, and a store could have written the word itself.  Control flow other than
    `b`, conditional `b`, a call out of the span and a return (`bx`, `pop {.., pc}`) refuses."""
    import match
    from capstone.arm import ARM_INS_B, ARM_INS_BL, ARM_INS_BX, ARM_INS_POP, ARM_INS_LDR, ARM_INS_MOV, \
        ARM_INS_ADD, ARM_INS_SVC, ARM_INS_PUSH, ARM_OP_IMM, ARM_OP_MEM, ARM_OP_REG, ARM_CC_AL, ARM_CC_INVALID
    start, end = span
    numbers = {match.ARM_REG_R0 + n: n for n in range(13)}
    numbers.update({match.ARM_REG_SP: 13, match.ARM_REG_LR: 14, match.ARM_REG_PC: 15})
    states = {start: {n: ('entry', n) for n in range(4)}}
    pending, visits = [start], 0
    decoded, edges = {}, {}
    while pending:
        current = pending.pop()
        visits += 1
        if visits > 20000:
            return None, "the walk exceeds its budget"
        if current not in decoded:
            decoded[current] = _instruction(proof, current, span)
        instruction = decoded[current]
        if instruction is None:
            return None, f"no instruction at 0x{current:08X}"
        state = dict(states[current])
        operands = instruction.operands
        following = current + instruction.size
        successors = (following,)
        try:
            written = {numbers.get(register) for register in instruction.regs_access()[1]}
        except Exception:     # noqa: BLE001 - capstone cannot describe it: nothing is followed
            return None, f"an instruction at 0x{current:08X} the walk cannot describe"
        if instruction.id == ARM_INS_B:
            target = operands[0].imm
            if not start <= target < end:
                return None, f"a branch at 0x{current:08X} leaves the function"
            successors = (target,) if instruction.cc in (ARM_CC_AL, ARM_CC_INVALID) else (target, following)
        elif instruction.id == ARM_INS_BL:
            if start <= operands[0].imm < end:
                return None, f"a far jump at 0x{current:08X}"
            # a call out of the span: refused below when it lies on a path to the site
        elif instruction.id == ARM_INS_BX or instruction.id == ARM_INS_POP and 15 in written:
            successors = ()
        elif 15 in written:
            return None, f"a register branch at 0x{current:08X}"
        edges[current] = successors
        result = None
        destination = numbers.get(operands[0].reg) if operands and operands[0].type == ARM_OP_REG else None
        if instruction.id == ARM_INS_LDR and len(operands) == 2 and operands[1].type == ARM_OP_MEM and \
                not operands[1].mem.index and numbers.get(operands[1].mem.base, 13) <= 12:
            base = state.get(numbers[operands[1].mem.base])
            if base is not None and base[0] == 'entry':
                result = ('word', base[1], operands[1].mem.disp)
        elif instruction.id == ARM_INS_MOV and len(operands) == 2 and operands[1].type == ARM_OP_REG and \
                numbers.get(operands[1].reg, 13) <= 12:
            result = state.get(numbers[operands[1].reg])
        elif instruction.id == ARM_INS_ADD and len(operands) == 3 and operands[1].type == ARM_OP_REG and \
                operands[2].type == ARM_OP_IMM and operands[2].imm == 0 and numbers.get(operands[1].reg, 13) <= 12:
            result = state.get(numbers[operands[1].reg])
        for number in written:
            if number is not None:
                state.pop(number, None)
        if result is not None and destination is not None and destination <= 12:
            state[destination] = result
        for successor in successors:
            if successor not in states:
                states[successor] = state
                pending.append(successor)
            else:
                joined = {number: value for number, value in states[successor].items() if state.get(number) == value}
                if joined != states[successor]:
                    states[successor] = joined
                    pending.append(successor)
    if site not in decoded:
        return None, "the walk does not reach the site"
    # Every instruction with a path of at least one edge to the site (the site itself only on a loop).
    predecessors = {}
    for address, successors in edges.items():
        for successor in successors:
            predecessors.setdefault(successor, []).append(address)
    reaching, pending = set(), list(predecessors.get(site, ()))
    while pending:
        current = pending.pop()
        if current in reaching:
            continue
        reaching.add(current)
        pending.extend(predecessors.get(current, ()))
    for address in sorted(reaching):
        instruction = decoded[address]
        if instruction.id in (ARM_INS_BL, ARM_INS_SVC):
            return None, f"a call at 0x{address:08X} lies on a path to the site"
        if instruction.mnemonic.startswith(('str', 'stm')) and instruction.id != ARM_INS_PUSH:
            return None, f"a store at 0x{address:08X} lies on a path to the site"
    value = states[site].get(register)
    if value is None or value[0] != 'word':
        return None, "a path reaches the site with another value"
    return value[1:], None


def check(proof, function, row):
    """None after checking ``row`` of the entry keyed ``function`` against the bytes; ValueError otherwise."""
    import match
    import call_via_target_profile as call_via
    head = f"call-via premise 0x{function:08X}"
    owner = _span(proof, function)
    callee = _span(proof, row['function'])
    if owner is None or callee is None:
        raise ValueError(f"{head}: the keyed function and the row's function are unique indexed Thumb entries")
    if _bl_target(_instruction(proof, row['call'], owner)) != row['function']:
        raise ValueError(f"{head}: the call 0x{row['call']:08X} is not `bl 0x{row['function']:08X}` in the "
                         "keyed function")
    thunk = match.RUNTIME_HELPERS['_call_via_r0'] + 4 * row['register']
    if row['register'] > 12 or thunk not in match.RUNTIME_HELPERS.values() or \
            not match.thunk_is_call_via(proof.rom, thunk, row['register']) or \
            _bl_target(_instruction(proof, row['site'], callee)) != thunk:
        raise ValueError(f"{head}: the site 0x{row['site']:08X} is not `bl _call_via_r{row['register']}` in "
                         f"0x{row['function']:08X}")
    loaded, reason = _loaded_word(proof, callee, row['site'], row['register'])
    if loaded != (row['object'], row['offset']):
        raise ValueError(f"{head}: at 0x{row['site']:08X} r{row['register']} is not the word "
                         f"[entry r{row['object']} + 0x{row['offset']:X}] on every path of 0x{row['function']:08X} "
                         f"({reason or f'it holds the word [entry r{loaded[0]} + 0x{loaded[1]:X}]'})")
    target = call_via.entry(proof, row['target'])
    if target is None:
        raise ValueError(f"{head}: the target 0x{row['target']:08X} is not an indexed Thumb entry")
    if any(start <= target < end for start, end in (owner, callee)):
        raise ValueError(f"{head}: the target 0x{row['target']:08X} re-enters the keyed function or the "
                         "row's function")


def _checked(proof, function, index):
    cache = proof.call_via_premise_checked
    key = (function, index)
    if key not in cache:
        _, rows = proof.call_via_premise_entries[function]
        check(proof, function, rows[index])
        cache[key] = True
    return proof.call_via_premise_entries[function][1][index]


def value(proof, site, register):
    """(target, origin) the reviewed row gives for ``bl _call_via_r<register>`` at ``site`` in the callee walk
    the innermost active entry entered, or None.  The row is checked against the bytes first (ValueError)."""
    if not applies(proof):
        return None
    entered = getattr(proof, 'call_via_entered', None)
    if not entered:
        return None
    walked, call = entered[-1]
    found = None
    # Every row naming this site in this function is checked against the bytes, whichever call it names,
    # so a row that can never apply (another register, a call that is not `bl function`) refuses here.
    for function, (_, rows) in sorted(proof.call_via_premise_entries.items()):
        for index, row in enumerate(rows):
            if (row['function'], row['site']) != (walked, site):
                continue
            checked = _checked(proof, function, index)
            if (checked['call'], checked['register']) == (call, register):
                found = function, checked
    if found is None:
        return None
    function, checked = found
    proof.call_via_premise_uses.add((function, call, site))
    return checked['target'], ('premise', call)


def record(proof):
    uses = getattr(proof, 'call_via_premise_uses', None)
    if not uses:
        return None
    used = []
    for function, call, site in sorted(uses):
        entry, rows = proof.call_via_premise_entries[function]
        (row,) = [raw for raw, parsed in zip(entry['rows'], rows) if (parsed['call'], parsed['site']) == (call, site)]
        used.append(dict(function=function, review=entry['review'], row=row))
    return dict(schema=SCHEMA, used=used)


def fingerprint_payload(proof):
    evidence = record(proof)
    return None if evidence is None else json.dumps(evidence, sort_keys=True, separators=(',', ':')).encode()


def lines(proof):
    evidence = record(proof)
    if evidence is None:
        return []
    result = []
    for item in evidence['used']:
        row = item['row']
        result.append(f"{FIELD}: `{SCHEMA}` {row['site']} in {row['function']} entered from {row['call']} in "
                      f"0x{item['function']:08X}: _call_via_{row['register']} is the word [entry {row['object']} + "
                      f"0x{row['offset']:X}], reviewed as {row['target']}; row {json.dumps(row, sort_keys=True)}; "
                      f"review: {item['review']}")
    return result
