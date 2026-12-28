"""Typed named-data literals beside the version-2 bounded buffer proof.

Schemas for matcher paths that reach a buffer call with named data:

* ``elf-symbol-thumb-data-buffer-calls-v1`` (plain direct-call path): the
  version-2 register and stack buffer proof with bounded loop replay
  (``BufferCallProof``), exactly as ``elf-symbol-thumb-frame-buffer-calls-v2``
  runs it, beside the typed object literals ``elf-symbol-thumb-data-v1`` binds.
* ``elf-symbol-thumb-function-data-buffer-calls-v1`` (function-literal path):
  the same proof with the function-buffer restrictions
  (``FunctionBufferCallProof``), beside typed object and function literals.
* The menu list callback adds a restoring-frame proof for its two far epilogue jumps.
* ``elf-symbol-thumb-data-owner-switch-frame-v1`` (plain path, owner switch only):
  the plain path's walk of an owner whose own guarded jump table
  ``owner_switch_buffer_profile`` authenticated, when no call receives a local
  buffer.  The walk is the one the plain schema runs (fixed frame, every
  SP-derived value tracked, calls under their ABI summaries, returns re-proved);
  only that schema's demand for an inspected buffer call is not made, and the
  report says so in its buffer-calls line.  Only the shape match.py retries
  qualifies: a fixed frame and at least one call.  An owner with a stack address
  in a dead register at a call or a function literal refuses, and one with a
  summarised division runtime call keeps the plain refusal
  (``OWNER_SWITCH_FRAME.enabled = False`` restores it for every owner).
* ``elf-symbol-thumb-data-owner-switch-frame-thunks-v1``: the same walk with
  canonical ``_call_via_rN`` thunk calls, taken only beside the owner switch's
  recorded call-via provenance proof, armed for each thunk's own target
  (``owner_switch_thunk_profile``, armed outside the division leaf retry by
  ``OUTSIDE_RETRY``).  Any other thunk call refuses, and outside the retry a
  buffer-call owner takes no thunk.

Both require typed provenance for every reached RAM or ROM address-domain
literal word, as the complete-owner selectors do; untyped words in the fixed
hardware window are numbers, classified by the owner rule's
``reached-numeric-hardware-literals-v1`` class. A typed data literal is an
absolute address, never SP-derived, so the alias walk never tracks it; that
named objects do not overlap a live stack is a premise, not a check.

An owner switch with no typed object at all (``owner_switch_buffer_profile.
OWNER_SWITCH_UNTYPED``) takes the plain, frame or frame-thunks schema too: the
coverage rule above is unchanged, so its every reached RAM or ROM address word
must be the switch's own table pointer or a bound read-only initialiser word.
Its data field states that claim (``UNTYPED_SUMMARIES``) and prints no
named-object premise, which has no subject without objects.  Such an owner has
one guarded table and no far jump (``UNTYPED_SHAPE``): several tables and far
jumps stand only beside a typed object.
"""
import argparse
from contextvars import ContextVar
import hashlib
import json
from pathlib import Path
import re
import struct
import sys
import tempfile

import readonly_initializer_profile as readonly
import rom_mirror
from menu_list_frame import MenuListFrame, ADDRESS as MENU_LIST_ADDRESS

SCHEMA = "elf-symbol-thumb-data-buffer-calls-v1"
FUNCTION_SCHEMA = "elf-symbol-thumb-function-data-buffer-calls-v1"
MENU_LIST_SCHEMA = "elf-symbol-thumb-menu-list-long-branches-v1"
OWNER_SWITCH_FRAME_SCHEMA = "elf-symbol-thumb-data-owner-switch-frame-v1"
# The same walk with canonical call-via thunk calls, under the owner switch's recorded call-via provenance.
OWNER_SWITCH_FRAME_THUNKS_SCHEMA = "elf-symbol-thumb-data-owner-switch-frame-thunks-v1"
FRAME_SCHEMAS = (OWNER_SWITCH_FRAME_SCHEMA, OWNER_SWITCH_FRAME_THUNKS_SCHEMA)
SCHEMAS = (SCHEMA, FUNCTION_SCHEMA, MENU_LIST_SCHEMA) + FRAME_SCHEMAS
PREMISE = "premise, not checked: named objects do not overlap any live stack"
SUMMARIES = {
    SCHEMA: "typed ABS32 object literals beside the ROM-checked version-2 buffer proof; "
            "every reached RAM/ROM address word typed; " + PREMISE,
    MENU_LIST_SCHEMA: "typed object and function literals with two same-owner long BL jumps, restoring "
                      "frame and ROM-checked byte outputs; " + PREMISE,
    FUNCTION_SCHEMA: "typed ABS32 object and canonical function literals beside the ROM-checked "
                     "version-2 function-buffer proof; every reached RAM/ROM address word typed; " + PREMISE,
    OWNER_SWITCH_FRAME_SCHEMA: "typed ABS32 object literals beside the version-2 walk of the owner's "
                               "authenticated guarded switch, with no buffer call, call-via thunk or function "
                               "literal; every reached RAM/ROM address word typed; " + PREMISE,
    OWNER_SWITCH_FRAME_THUNKS_SCHEMA: "typed ABS32 object literals beside the version-2 walk of the owner's "
                                      "authenticated guarded switch, with no buffer call or function literal and "
                                      "its canonical call-via thunk calls under the owner switch's recorded call-via "
                                      "provenance proof; every reached RAM/ROM address word typed; " + PREMISE,
}
MARKER = "* data buffer"
# An owner switch without typed objects (owner_switch_buffer_profile.OWNER_SWITCH_UNTYPED): the same schemas, a
# summary stating that there is no object literal and what every reached address word is instead, and no
# named-object premise, which has no subject without objects.
UNTYPED_WORDS = ("every reached RAM/ROM address word is the owner switch's own table pointer or a bound read-only "
                 "initialiser word, and every other reached word a number (numeric hardware words included)")
UNTYPED_SUMMARIES = {
    SCHEMA: "no object literals beside the ROM-checked version-2 buffer proof; " + UNTYPED_WORDS,
    OWNER_SWITCH_FRAME_SCHEMA: "no object literals beside the version-2 walk of the owner's authenticated guarded "
                               "switch, with no buffer call, call-via thunk or function literal; " + UNTYPED_WORDS,
    OWNER_SWITCH_FRAME_THUNKS_SCHEMA: "no object literals beside the version-2 walk of the owner's authenticated "
                                      "guarded switch, with no buffer call or function literal and its canonical "
                                      "call-via thunk calls under the owner switch's recorded call-via provenance "
                                      "proof; " + UNTYPED_WORDS,
}

# The owner without typed objects is the one-table owner without far jumps: anything else refuses with this.
UNTYPED_SHAPE = "data-buffer evidence without typed objects requires one guarded table and no far jump"


def summary(schema, manifest):
    """The data field's text for a proved schema and manifest: an empty object list states its own claim."""
    if schema in UNTYPED_SUMMARIES and manifest.get("data") == []:
        return UNTYPED_SUMMARIES[schema]
    return SUMMARIES[schema]


CALLS_FIELD = "* data buffer calls: "
# The owner switch frame schema's own field in place of CALLS_FIELD: it has no buffer call.
FRAME_FIELD = "* data owner switch frame: "
# Its `* buffer calls:` line (match.render_report), the explicit statement that no call took a local buffer.
NO_BUFFER_CALLS = ("none: the version-2 walk of the owner switch passed no local buffer to any call; "
                   "frame, aliases, calls and returns proved as for a buffer call")
MANIFEST_FIELD = "* data buffer manifest: "
PROOF_FIELD = "* data buffer proof SHA-256: "
# Reached PC-loaded words in this window need typed provenance (the owner rule's
# RAM, I/O-to-OAM and ROM domains), apart from the numeric hardware class. A ROM
# wait-state mirror word is folded onto the ROM it names before the test.
ADDRESS_DOMAIN = rom_mirror.TYPED_DOMAIN
# owner_admission_profile.NUMERIC_HARDWARE: the I/O, palette, VRAM and OAM window.
HARDWARE_WINDOW = (0x04000000, 0x08000000)
REPLAY_TIMEOUT = 120
_replay_active = ContextVar("data_buffer_replay_active", default=False)


class OwnerSwitchFrame:
    """False restores `data-buffer evidence requires an inspected buffer call` for every owner switch."""
    enabled = True


OWNER_SWITCH_FRAME = OwnerSwitchFrame()


class OwnerSwitchHardware:
    """False restores `numeric hardware words require the exact complete owner graph` for every owner switch."""
    enabled = True


OWNER_SWITCH_HARDWARE = OwnerSwitchHardware()


class FarJumpHardware:
    """False restores `numeric hardware words require the exact complete owner graph` for an owner switch with
    far jumps."""
    enabled = True


FAR_JUMP_HARDWARE = FarJumpHardware()


class DefaultControls:
    """False restores the untyped-word refusal for every word the BIOS scalar control class below takes."""
    enabled = True


DEFAULT_CONTROLS = DefaultControls()
# The default path's BIOS scalar control class (bios_controls): a manifest without such a word has no key.
CONTROL_SCHEMA = "bios-scalar-control-words-v1"
CONTROL_CONTRACT = ("an otherwise untyped reached word is a CpuSet control, a number and not an address, when it is "
                    "a well-formed fill control (bit 24 set, no bit outside the count bits 0-20, bit 24 and bit "
                    "26), the BIOS scalar control recognisers (bios_cpuset_fill_profile.scalar_control_words, "
                    "saved_scalar_control_words) accept each of its loads on its own over the exact complete "
                    "owner graph (straight-line register copies only, read only as R2 of a direct call of the "
                    "pinned CpuSet wrapper, no copy in R0, R1 or R3 at any call) and the BIOS wrapper summary "
                    "recorded each of those calls at the owner's own call site with exactly that R2")


def calls_field(schema):
    return FRAME_FIELD if schema in FRAME_SCHEMAS else CALLS_FIELD


def owner_switch_frame(proof, calls, function_relocations, instructions):
    """Whether a walk that inspected no buffer call is the owner switch frame schema's; refuses otherwise.

    The plain path's proof, bound to an owner switch whose walk completed (owner_switch_buffer_profile
    authenticated the table from the ROM bytes and the walk covered the complete owner graph), over an
    owner with a fixed frame and at least one call (the shape match.py retries), with no stack address in a
    dead register at a call, no function literal and no summarised division runtime call.  A `_call_via_rN`
    thunk call stands only outside the division leaf retry, beside the owner switch's recorded call-via
    provenance proof armed for its target (the owner switch frame thunks schema).  The owner has one table
    and no far jump: several tables and far jumps (owner_switch_buffer_profile.TABLES, FAR_JUMPS) are
    admitted only beside an inspected buffer call.
    """
    import match
    import function_thunk_profile as thunk
    from owner_switch_buffer_profile import OwnerSwitch
    owner = getattr(proof, "owner_switch", None)
    # prove() builds the proof from this module's `match`, as OwnerSwitch requires.
    if not OWNER_SWITCH_FRAME.enabled or proof.buffer_evidence() or type(owner) is not OwnerSwitch or \
            owner.complete is not True or type(proof) is not match.BufferCallProof or proof.stack_arguments is not True or \
            not calls or not match.uses_stack_frame(instructions):
        raise ValueError("data-buffer evidence requires an inspected buffer call")
    if len(owner.layouts()) != 1 or owner.far_jumps:
        # The schema's reach is the one-table owner it was reviewed for; no report needs more.
        raise ValueError("owner switch frame proof excludes several tables and far jumps")
    if proof.dead_registers is not None and proof.dead_registers.observed():
        # A call admitted because its callee overwrites a stack address in R0-R3 still received one.
        raise ValueError("owner switch frame proof excludes stack addresses passed in dead registers")
    if match.remainder_leaf.active() and any(target in match.remainder_leaf.entries() for target in calls.values()):
        # A summarised division runtime site counts as the inspected call only under that leaf's own
        # evidence rule (signed_remainder_leaf_profile); this schema never stands in for it.
        raise ValueError("data-buffer evidence requires an inspected buffer call")
    # Every `_call_via_rN` entry, in any ROM mirror, lies in the reserved thunk range.  A thunk call stands
    # only outside the division leaf retry (whose thunks are its own rule's), beside the owner switch's
    # recorded call-via provenance proof, armed for its own target (owner_switch_thunk_profile): no register
    # a thunk target can see may hold a code address of the owner.
    import owner_switch_thunk_profile as owner_thunks
    thunks = [target for target in calls.values() if thunk.reserved(target)]
    if function_relocations or thunks and (match.remainder_leaf.active() or
                                           owner_thunks.table_pointer(proof) is None or
                                           not all(owner_thunks.armed(proof, target) for target in thunks)):
        raise ValueError("owner switch frame proof excludes call-via thunks and function literals")
    return True


def manifest_text(manifest):
    return json.dumps(manifest, sort_keys=True, separators=(",", ":"))


def fingerprint(schema, address, data, manifest, source_digest, mapping, objects, buffer_digest):
    from match_evidence import STACK_BUFFER_SCHEMA
    if schema not in SCHEMAS:
        raise ValueError("unknown data-buffer schema")
    digest = hashlib.sha256()
    for payload in (schema.encode("ascii"), STACK_BUFFER_SCHEMA.encode("ascii"),
                    address.to_bytes(4, "little"), data, manifest_text(manifest).encode("ascii"),
                    source_digest.encode("ascii"), mapping, objects, buffer_digest.encode("ascii")):
        digest.update(len(payload).to_bytes(8, "little"))
        digest.update(payload)
    return digest.hexdigest()


def report_lines(schema, address, data, manifest, source_digest, mapping, objects, buffer_digest):
    return [calls_field(schema) + summary(schema, manifest),
            f"{MANIFEST_FIELD}`{manifest_text(manifest)}`"] + \
        ([readonly.report_line(manifest[readonly.MANIFEST_KEY])] if readonly.MANIFEST_KEY in manifest else []) + \
        [f"{PROOF_FIELD}`{fingerprint(schema, address, data, manifest, source_digest, mapping, objects, buffer_digest)}`"]


def call_name(target):
    from match import RUNTIME_HELPERS
    import signed_remainder_leaf_profile as remainder_leaf
    if remainder_leaf.active() and target in remainder_leaf.entries():
        return remainder_leaf.entries()[target]  # bound only from that runtime's compiler relocations
    names = [name for name, value in RUNTIME_HELPERS.items() if value == target]
    return names[0] if names else f"func_{target:08X}"


def reached_words(data, address, instructions):
    """{offset: (value, [load sites])} for every reached PC-relative word load."""
    from match import ARM_OP_MEM, ARM_REG_PC
    words = {}
    for instruction in instructions:
        for operand in instruction.operands:
            if instruction.mnemonic == "ldr" and operand.type == ARM_OP_MEM and \
                    operand.mem.base == ARM_REG_PC and not operand.mem.index:
                offset = ((instruction.address + 4) & ~3) + operand.mem.disp - address
                if (address + offset) % 4 or not 0 <= offset <= len(data) - 4:
                    raise ValueError("reached literal is not a complete aligned caller word")
                value = struct.unpack_from("<I", data, offset)[0]
                words.setdefault(offset, (value, []))[1].append(instruction.address)
    return {offset: (value, sorted(sites)) for offset, (value, sites) in words.items()}


def _owner_graph(data, address, mapping, instructions, words, branches_expected, owner_switch):
    """(graph instructions, edges, word partition) of the exact complete owner graph, or None and the refusal.

    The graph has no table, or exactly that of owner_switch, this owner's completed switch (numeric_hardware).
    Its same-owner BLs are then exactly that switch's far default arms or its far jumps (OwnerSwitch keeps one kind
    or the other): the walk took each as a jump, and the graph gives each the same single edge, to its target.
    """
    import owner_admission_profile as owner
    import owner_graph_profile as graph
    from owner_switch_buffer_profile import OwnerSwitch
    if owner_switch is not None and (type(owner_switch) is not OwnerSwitch or owner_switch.complete is not True or
                                     owner_switch.key[:2] != (bytes(data), address)):
        return None, "numeric hardware words beside an owner switch require that owner's completed switch"
    refinement = owner.refine(data, address, mapping)
    graph_instructions, edges, branches, _, table_words = graph.graph(
        data, address, refinement, no_return=None if owner_switch is None else owner_switch.no_return("numeric words"))
    if owner_switch is None:
        expected = {}, branches_expected or {}
    else:
        far_jumps = owner_switch.far_jumps if FAR_JUMP_HARDWARE.enabled else {}
        expected = owner_switch.key[3], {**owner_switch.branches, **far_jumps}
    if (table_words, branches) != expected or set(graph_instructions) != {item.address for item in instructions}:
        return None, "numeric hardware words require the exact complete owner graph"
    partition = {"words": [{"address": address + offset, "value": value, "load_sites": sites,
                            "switch_word": False} for offset, (value, sites) in sorted(words.items())]}
    return (graph_instructions, edges, partition), None


def numeric_hardware(data, address, mapping, instructions, calls, words, remaining, *, branches_expected=None,
                     owner_switch=None):
    """The owner rule's numeric hardware class, over the exact complete owner graph.

    The graph has no table, or exactly that of owner_switch, this owner's completed switch: the table
    words it authenticated from the link (its pointer and entries, each relocated into the owner, so
    never in the window; a PC-loaded entry or pointer copy stays in ``remaining`` and refuses as an
    untyped ROM word) and its far-default arms or far jumps.  The scalar control recognizers follow
    straight fall-through runs only, so a CpuSet control that crosses the guard, the dispatch or a far
    jump is a numeric label, as in an owner without a table; the BIOS wrapper summary still proves CpuSet's R2 from
    the register value wherever the frame depends on it.
    """
    import owner_admission_profile as owner
    found, refusal = _owner_graph(data, address, mapping, instructions, words, branches_expected, owner_switch)
    if found is None:
        raise ValueError(refusal)
    graph_instructions, edges, partition = found
    return owner.numeric_hardware_words(graph_instructions, edges, calls, partition, address, remaining)


def bios_controls(data, address, mapping, instructions, calls, words, untyped, proof, *, branches_expected=None,
                  owner_switch=None):
    """The default path's BIOS scalar control class: [[offset, value, [[load, [uses]], ...]], ...] (CONTROL_CONTRACT).

    ``untyped`` holds the word offsets no earlier class took (no typed literal, no owner switch word, no numeric
    hardware word: owner_admission_profile.numeric_hardware_words leaves out every word with a load a recogniser
    accepts, so such a word reaches this class or stays untyped).  A word is a control when each of its loads,
    taken on its own, is accepted by exactly one recogniser, and every use that recogniser reports is a CpuSet
    call the BIOS wrapper summaries recorded at that site, at the owner's own call, with R2's bits exactly the
    word.  Without the exact complete owner graph or with the policy off the class takes nothing, so the word
    keeps the untyped-word refusal.
    """
    from bios_cpuset_fill_profile import ADDRESS as CPUSET, saved_scalar_control_words, scalar_control_words
    from bios_wrapper_summary_profile import COUNT_MASK, FILL, WORDS
    # A well-formed fill control only: bit 24 and no bit the summary calls reserved.  In the address domain
    # that is 0x05000000-0x051FFFFF, inside the numeric hardware window; an IWRAM, OAM or other value keeps
    # its typed-provenance refusal.
    candidates = [offset for offset in untyped if words[offset][0] & FILL and
                  not words[offset][0] & ~(COUNT_MASK | FILL | WORDS) and words[offset][1]]
    summaries = getattr(proof, "bios_summaries", None)
    if not DEFAULT_CONTROLS.enabled or not candidates or summaries is None:
        return []
    try:
        found, _ = _owner_graph(data, address, mapping, instructions, words, branches_expected, owner_switch)
    except ValueError:
        return []
    if found is None:
        return []
    graph_instructions, edges, partition = found
    # The owner's own summarised CpuSet calls: a walked callee's record (a `nested` one) is never the owner's.
    recorded = {record["site"]: record["control"] for record in summaries.memory.values()
                if record["target"] == CPUSET and "nested" not in record}
    rows = []
    for offset in candidates:
        value, sites = words[offset]
        exact = [value, 0xFFFFFFFF ^ value]
        observations = []
        for site in sites:
            row = {"address": address + offset, "value": value, "load_sites": [site], "switch_word": False}
            scalar = scalar_control_words(graph_instructions, edges, calls, {"words": [row]}, address)
            saved = saved_scalar_control_words(graph_instructions, edges, calls, {"words": [row]}, address)
            if len(scalar) + len(saved) != 1:
                break
            # scalar rows hold [load, use] pairs, saved rows [load, [uses]]: one load each here.
            ((load, uses),) = [(pair[0], [pair[1]]) for pair in scalar[0][2]] if scalar else saved[0][2]
            if load != site - address or not uses or \
                    any(recorded.get(address + use) != exact for use in uses):
                break
            observations.append([load, sorted(uses)])
        else:
            rows.append([offset, value, observations])
    return rows


def prove(data, address, rom, mapping, objects, calls, data_relocations, function_relocations=None, *,
          index=None, switch_relocations=None, dma_fills=None, premises=None, store_bound_premises=False,
          fresh_blocks=None, call_via_premises=None, watch_bounds=None, readonly_initializer=None, frame_thunks=False, root=None,
          owner_switch_literals=False):
    """The composed proof for linked bytes; returns (instructions, buffer proof, schema, manifest).

    calls maps each BL site to its target, data_relocations each typed object word
    offset to (name, value) and function_relocations each function word offset
    to (name, value), all from the exact link of the original ELF.  index is the
    function index snapshot that the plain path's default-walk summaries read
    (copy_helper_summary_profile, switch_callee_profile) and the restoring menu frame requires.
    switch_relocations, the owner's own jump table from the same link, is walked by
    owner_switch_buffer_profile on the plain path, or on the function-literal path
    with owner_switch_literals; its table pointer is that proof's word, not an
    untyped literal.
    dma_fills, a fresh dma_fill_profile.Fills, goes to the plain path's walk; the
    function-literal path has no DMA fill rule, so a DMA source store there stays refused.
    premises, the decomp's reviewed stack-index premise file, serves the default stack-index
    retry (default_stack_index_profile) of the two plain walks and of the owner switch walk below;
    the menu list frame and the map record loader keep their own walks.
    store_bound_premises, the decomp's reviewed callee store-bound file (or None without one),
    serves the reviewed store-bound retry (store_bound_premise_profile) of the plain-path walk and
    of the plain proof's owner switch walk, whose passes keep that walk's own rules (no stack-index
    retry); False, the default, leaves that rule off for callers that do not pass the file.
    readonly_initializer, the link's readonly_initializer_profile binding, types the owner's literal
    words that address the bound `.rodata` initialiser; the manifest records it.
    frame_thunks, the owner switch frame thunks schema's opt-in (match.py's retried default link and
    that schema's replay), arms the owner switch's call-via provenance outside the division leaf retry.
    owner_switch_literals, the opt-in of match.py's relinked function literals and of the replay of a report
    that states them (owner_switch_literal_profile), walks the owner's own table on the function-literal
    proof; function literals beside a table refuse without it, and it refuses without both.
    """
    import closure_slot_profile as closure
    import match
    import function_thunk_profile as thunk
    function_relocations = function_relocations or {}
    schema = FUNCTION_SCHEMA if function_relocations else SCHEMA
    if not data_relocations:
        # Only the owner's own guarded table on the plain path goes on without a typed object
        # (owner_switch_buffer_profile.OWNER_SWITCH_UNTYPED); the coverage check below still types every
        # reached RAM/ROM address word.
        from owner_switch_buffer_profile import OWNER_SWITCH_UNTYPED
        if OWNER_SWITCH_UNTYPED.enabled is not True or not switch_relocations or function_relocations:
            raise ValueError("data-buffer evidence requires typed named object relocations")
    # Function literals beside the owner's own table only with their opt-in, and the opt-in only there
    # (owner_switch_literal_profile); an owner without typed objects keeps the refusal above.
    import owner_switch_literal_profile as owner_literals
    owner_literals.check_prove(owner_switch_literals, switch_relocations, function_relocations)
    symbols = match.parse_data_symbols(objects)
    if any(name not in symbols for name, _ in data_relocations.values()):
        raise ValueError("data-buffer object relocation is not in the data symbol map")
    manifest = {
        "calls": [[site - address, call_name(target)] for site, target in sorted(calls.items())],
        "data": [[offset, name, value - symbols[name]] for offset, (name, value) in sorted(data_relocations.items())],
        "functions": [[offset, name] for offset, (name, _) in sorted(function_relocations.items())]}
    readonly_sites = {offset: readonly_initializer["base"] + addend
                      for offset, addend in readonly_initializer["sites"]} if readonly_initializer else {}
    entries = json.loads(mapping)
    if schema == FUNCTION_SCHEMA:
        # The function-literal path's own bindings: canonical function literals, direct calls,
        # canonical call-via thunks (call_via_target_profile T1), typed object words.
        bound, literals = match.function_address_bindings(data, address, rom, mapping, objects, manifest,
                                                          allow_call_thunks=True,
                                                          leaf_runtimes=match.remainder_leaf.hosts_literals())
        if bound != calls:
            raise ValueError("data-buffer calls differ from their canonical bindings")
        if address == 0x0801A518:
            from map_record_loader import MapRecordProof
            proof = MapRecordProof(data, rom, mapping, index, calls)
            rebuild = None
        else:
            # The plain path's default-walk summaries (BIOS wrappers, the pinned copy helper,
            # jump-table callees), each under its own checks; a call none of them covers is
            # walked or refused as before.
            rebuild = lambda: match.FunctionBufferCallProof(
                rom, mapping, stack_arguments=True, loop_replay=True, bios_wrappers=True,
                copy_helper_index=index, switch_callee_index=index, dead_registers=True,
                call_via_targets=True, forward_slots=True, fresh_blocks=fresh_blocks,
                stack_index_premises=premises, call_via_premises=call_via_premises, watch_bounds=watch_bounds)
            proof = rebuild()
    else:
        # The plain path's call rules: direct calls and the canonical _call_via_rN
        # thunks; the object words are bound like the function-literal path's.
        _, literals = match.function_address_bindings(
            data, address, rom, mapping, objects, dict(manifest, calls=[]), allow_empty_functions=True)
        occupied = {byte for offset in list(literals) + list(readonly_sites)
                    for byte in range(offset, offset + 4)}
        for site, target in sorted(calls.items()):
            offset = site - address
            if offset % 2 or not 0 <= offset <= len(data) - 4 or \
                    occupied & set(range(offset, offset + 4)):
                raise ValueError("data-buffer calls must be complete instructions outside literal words")
            if match.remainder_leaf.active() and target in match.remainder_leaf.entries():
                continue  # a pinned compiler runtime the walk summarises (signed_remainder_leaf_profile)
            if target in match.RUNTIME_HELPERS.values():
                if not match.thunk_is_call_via(rom, target, (target - match.RUNTIME_HELPERS["_call_via_r0"]) // 4):
                    raise ValueError("data-buffer call target does not match its runtime thunk")
            elif match.function_address_target(f"func_{target:08X}", entries, address, len(data), len(rom)) != target:
                raise ValueError("data-buffer call target is not its canonical function")
        thunk.verify_data_bindings(calls, literals, symbols, entries)
        rebuild = lambda: match.BufferCallProof(
            rom, mapping, stack_arguments=True, loop_replay=True, bios_wrappers=True,
            copy_helper_index=index, switch_callee_index=index, dead_registers=True, call_via_targets=True,
            forward_slots=True, fresh_blocks=fresh_blocks, stack_index_premises=premises,
            call_via_premises=call_via_premises, watch_bounds=watch_bounds)
        proof = rebuild()
    if proof.span(address) != data:
        raise ValueError("data-buffer caller requires an exact complete mapped span")
    frame = None
    if address == MENU_LIST_ADDRESS and schema == FUNCTION_SCHEMA:
        if switch_relocations or dma_fills is not None:
            raise ValueError("menu list has no switch table or DMA fill proof")
        frame = MenuListFrame(data, rom, mapping, index, objects, data_relocations, function_relocations)
    if switch_relocations:
        # The owner's own jump table: the plain proof takes it, or the function-literal proof with its opt-in
        # (owner_switch_buffer_profile, owner_switch_literal_profile).
        import owner_switch_buffer_profile as owner_switch
        run = lambda candidate: owner_switch.walk(candidate, data, address, calls, switch_relocations, frame_thunks,
                                                  function_literals=owner_switch_literals)
        try:
            instructions = run(proof)
        except ValueError as error:
            import default_stack_index_profile as default_index
            import store_bound_premise_profile as store_bound
            if store_bound_premises is not False and schema == SCHEMA and store_bound.triggered(error) is not None:
                # The reviewed callee store bounds, for the plain proof only: each pass is that same walk,
                # without the stack-index retry.
                instructions, proof = store_bound.retry(error, rebuild, run, data, address, premises,
                                                        store_bound_premises, stack_index=False)
            elif rebuild is not None and owner_switch.OWNER_SWITCH_INDEX.enabled:
                # A variable stack index, on either proof.  Any other refusal is raised unchanged.
                instructions, proof = default_index.retry(error, run, rebuild, data, address, premises)
            else:
                raise
    elif schema == FUNCTION_SCHEMA:
        walk = lambda candidate: match.verify_leaf_instructions(
            data, address, True, calls, buffer_proof=candidate, menu_list_frame=frame)
        # The function-literal owner's R2/R3 exit scratch (function_literal_exit_scratch_profile),
        # never with the menu list's own frame.
        run = walk if frame is not None else (lambda candidate: match.function_exit.walk(
            candidate, data, address, mapping, lambda: walk(candidate)))
        if frame is not None or rebuild is None:
            instructions = run(proof)
        else:
            try:
                instructions = run(proof)
            except ValueError as error:
                # The default retries: a variable stack index or closure words (closure_slot_profile).
                instructions, proof = closure.retry(error, run, rebuild, data, address, premises, root=root)
        if frame is not None:
            schema = MENU_LIST_SCHEMA
            manifest["restoring_menu_frame"] = frame.evidence
    else:
        plain = lambda candidate: match.verify_leaf_instructions(
            data, address, True, calls, buffer_proof=candidate, incoming_narrow_reads=True, dma_fills=dma_fills)
        # The frame-buffer owner's R2/R3 exit scratch (function_literal_exit_scratch_profile).
        run = lambda candidate: match.function_exit.walk(candidate, data, address, mapping,
                                                         lambda: plain(candidate), kind=match.function_exit.FRAME)
        # The walk keeps the joins the R12 exit join retry reads; the watch changes nothing in it.
        import r12_exit_join_profile as r12_join
        r12_join.watched(proof, address)
        try:
            instructions = run(proof)
        except ValueError as error:
            import store_bound_premise_profile as store_bound
            if store_bound_premises is not False and store_bound.triggered(error) is not None:
                # The reviewed callee store bounds (match.py's plain path and this proof's replay pass
                # the file; False leaves the rule off). Each pass's walk starts the recorder afresh.
                def fresh(candidate):
                    if dma_fills is not None:
                        dma_fills.__init__(dma_fills.rom, dma_fills.premises)
                    return run(candidate)
                instructions, proof = store_bound.retry(error, rebuild, fresh, data, address, premises,
                                                        store_bound_premises)
            else:
                # The caller keeps this recorder: either retry's walk starts it afresh.
                reset = (lambda: dma_fills.__init__(dma_fills.rom, dma_fills.premises)) if dma_fills is not None else None
                instructions, proof = closure.retry(error, run, rebuild, data, address, premises, reset=reset,
                                                    root=root)
    if not data_relocations:
        # An owner without typed objects is the one-table owner without far jumps that the untyped rule was
        # reviewed for, as the owner switch frame schema is (owner_switch_frame): several tables
        # (owner_switch_buffer_profile.TABLES) and far jumps (FAR_JUMPS) stand only beside a typed object.
        # The proof gate above requires the owner's own table, so the walk has built its owner switch.
        owner = proof.owner_switch
        if len(owner.layouts()) != 1 or owner.far_jumps:
            raise ValueError(UNTYPED_SHAPE)
    # A call-free plain-path walk with no evidence: the R12 exit join retry's record, re-derived from the
    # default plain walk's refusal as match.py meets it (r12_exit_join_profile).  Only the plain path's walk
    # above carries the watch it reads.
    import r12_exit_join_profile as r12_join
    r12_join.rederive(proof, data, address, rom, calls, root)
    import owner_switch_thunk_profile as owner_thunks
    if not proof.buffer_evidence():
        # Only the plain proof's owner switch walk, with no function literal and with any thunk call under
        # its recorded call-via provenance, goes on without one.
        owner_switch_frame(proof, calls, function_relocations, instructions)
        schema = OWNER_SWITCH_FRAME_THUNKS_SCHEMA if any(thunk.reserved(target) for target in calls.values()) \
            else OWNER_SWITCH_FRAME_SCHEMA
    elif owner_thunks.table_pointer(proof) is not None and not match.remainder_leaf.active():
        # Outside the division leaf retry the call-via provenance stands beside the frame schema only.
        raise ValueError("owner switch thunks outside the division leaf retry require the owner switch frame schema")
    elif owner_thunks.table_pointer(proof) is not None and \
            not any(target in match.remainder_leaf.entries() for target in calls.values()):
        # A division in a walked callee starts the retry too (signed_remainder_leaf_profile.CALLEE_SITES); it
        # opens the summaries only, not the thunks that stand beside the owner's own division.
        raise ValueError("owner switch thunks in the division leaf retry require a division of the owner's own")
    match.verify_data_literals(instructions, address, literals)
    thunk.verify_literal_bindings(data, address, instructions, calls, mapping, function_relocations)
    if any(thunk.reserved(target) for target in calls.values()):
        # The owner switch's table pointer, once its call-via provenance proof is recorded
        # (owner_switch_thunk_profile); every other own-span literal still refuses.
        import owner_switch_thunk_profile as owner_thunks
        thunk.verify_own_span_literals(data, address, instructions, owner_thunks.table_pointer(proof))
    # Every reached RAM/ROM address-domain word, a ROM mirror word included, is a
    # typed object or function literal, and every typed literal is a domain word
    # spelled at its canonical address; hardware-window words that are neither
    # are numbers (the owner rule's numeric hardware class).
    words = reached_words(data, address, instructions)
    domain = {offset for offset, (value, _) in words.items() if rom_mirror.typed_domain(value)}
    remaining = domain - set(literals)
    if proof.owner_switch is not None:
        # Each owner switch table pointer, read only by its own dispatch, is that layout's word;
        # the case words are never loaded by PC.
        remaining -= proof.owner_switch.pointer_words(address, words)
    # The bound read-only initialiser's literal words (readonly_initializer_profile): each must be a
    # reached literal holding its bound address, and is typed by the binding.
    if any(words.get(offset, (None,))[0] != value for offset, value in readonly_sites.items()):
        raise ValueError("read-only initialiser literal is not a reached word holding its bound address")
    remaining -= set(readonly_sites)
    hardware = []
    if any(HARDWARE_WINDOW[0] <= words[offset][0] < HARDWARE_WINDOW[1] for offset in remaining):
        import owner_admission_profile as owner
        # The menu list frame has no switch table, so at most one of the two expectations is set.
        hardware = numeric_hardware(data, address, mapping, instructions, calls, words, remaining,
                                    branches_expected=frame.BRANCHES if frame is not None else None,
                                    owner_switch=proof.owner_switch if OWNER_SWITCH_HARDWARE.enabled else None)
        if hardware:
            manifest["numeric_hardware_words"] = owner.numeric_hardware_record(hardware)
    untyped = sorted(remaining - {row[0] for row in hardware})
    # A word that is only the R2 of the owner's summarised CpuSet calls is that control, a number (bios_controls).
    controls = bios_controls(data, address, mapping, instructions, calls, words, untyped, proof,
                             branches_expected=frame.BRANCHES if frame is not None else None,
                             owner_switch=proof.owner_switch if OWNER_SWITCH_HARDWARE.enabled else None)
    if controls:
        manifest["bios_scalar_control_words"] = dict(schema=CONTROL_SCHEMA, words=controls,
                                                     contract=CONTROL_CONTRACT)
        untyped = sorted(set(untyped) - {row[0] for row in controls})
    # A word that is only the value of the owner's BIOS fills is a number (bios_fill_value_words).
    import bios_fill_value_words as fill_values
    values = fill_values.classify(data, address, mapping, instructions, calls, words, untyped, proof,
                                  branches_expected=frame.BRANCHES if frame is not None else None,
                                  owner_switch=proof.owner_switch if OWNER_SWITCH_HARDWARE.enabled else None)
    if values:
        manifest[fill_values.MANIFEST_KEY] = dict(schema=fill_values.SCHEMA, words=values,
                                                  contract=fill_values.CONTRACT)
        untyped = sorted(set(untyped) - {row[0] for row in values})
    outside = sorted(set(literals) - {offset for offset in domain if not rom_mirror.mirror(words[offset][0])})
    if untyped or outside:
        raise ValueError("data-buffer address literals require exact typed object/function coverage: " +
                         ", ".join([f"untyped word 0x{address + offset:08X} = 0x{words[offset][0]:08X}"
                                    for offset in untyped] +
                                   [f"typed word 0x{address + offset:08X} outside the address domain"
                                    for offset in outside]))
    if schema == FUNCTION_SCHEMA and address == 0x0801A518:
        manifest["record_loader"] = proof.finish()
    if readonly_initializer:
        manifest[readonly.MANIFEST_KEY] = readonly.manifest_record(readonly_initializer)
    if owner_switch_literals:
        # The report's replay relinks this owner with its literals beside the table only on this key.
        manifest[owner_literals.MANIFEST_KEY] = owner_literals.NAME
    return instructions, proof, schema, manifest


def selected(report):
    lines = report.splitlines()
    return any(line.lstrip().startswith(MARKER) for line in lines) or any(
        f"* verification: `{schema}`" in (line.strip() for line in lines) for schema in SCHEMAS)


def verify_source(root, address, data, rom, mapping, objects, source_digest, dma_fills=None, frame_thunks=False,
                  owner_switch_literals=False):
    """Recompile and relink the captured source, then rerun the composed proof.

    frame_thunks: the report states the owner switch frame thunks schema, so the link and proof opt in.
    owner_switch_literals: the report states function literals beside the owner's table
    (owner_switch_literal_profile), so the link and proof opt in; without it such an owner refuses."""
    from match import (DEFAULT_CC, DEFAULT_CPP, DEFAULT_AS, DEFAULT_OBJCOPY, DEFAULT_LD, DEFAULT_FLAGS,
                       DEFAULT_WSL_PATH, Runner, compile_object, link_calls, _run_replay_process,
                       plausibility_result)
    from match_evidence import source_paths, source_fingerprint, mapping_snapshot, data_snapshot, report_rom_path
    from inert_spin_profile import index_snapshot
    import signed_remainder_leaf_profile as remainder_leaf
    if _replay_active.get():
        raise ValueError("recursive data-buffer replay is unsupported")
    token = _replay_active.set(True)
    try:
        root = Path(root)
        selected_rom = report_rom_path(root)
        index = index_snapshot(root) if (root / "symbols/functions.txt").is_file() else None

        def unchanged():
            return source_fingerprint(root, address) == source_digest and mapping_snapshot(root) == mapping and \
                data_snapshot(root) == objects and report_rom_path(root) == selected_rom and \
                Path(selected_rom).read_bytes() == rom
        candidates = list((root / "src").rglob(f"{address:08X}.c"))
        if len(candidates) != 1 or not unchanged():
            raise ValueError("data-buffer replay inputs differ")
        args = argparse.Namespace(cc=DEFAULT_CC, cpp=DEFAULT_CPP, assembler=DEFAULT_AS,
                                  objcopy=DEFAULT_OBJCOPY, linker=DEFAULT_LD, flags=DEFAULT_FLAGS)
        (root / "build").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="ffta_data_buffer_replay_", dir=root / "build") as directory:
            captured = Path(directory)
            for path in source_paths(root, address):
                destination = captured / path.relative_to(root)
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(path.read_bytes())
            if source_fingerprint(captured, address) != source_digest:
                raise ValueError("data-buffer source snapshot differs")
            runner = Runner(DEFAULT_CC, "Ubuntu", DEFAULT_WSL_PATH, root=captured, timeout=REPLAY_TIMEOUT)
            with runner.workspace() as workspace:
                _, _, original = compile_object(runner, workspace, args, captured, address,
                                                candidates[0].relative_to(root).as_posix())
                if remainder_leaf.active():
                    remainder_leaf.namespace(runner.read_binary(f"{workspace}/f.i").decode("utf-8"))
                functions, switches = {}, {}
                binding = {}
                got, calls, literals = link_calls(runner, workspace, args, original, address, mapping,
                                                  len(rom), rom, objects, functions, switches,
                                                  allow_switch_data=True, function_literal_thunks=True,
                                                  readonly_initializer=binding, owner_switch_thunks=frame_thunks,
                                                  owner_switch_tables=True,
                                                  owner_switch_literals=owner_switch_literals)
            if got != data:
                raise ValueError("data-buffer fresh complete bytes differ")
            import default_stack_index_profile as default_index
            import store_bound_premise_profile as store_bound
            import fresh_block_profile as fresh_block
            import call_via_premise_profile as call_via_premise
            import watch_bound_profile as watch_bound
            result = prove(got, address, rom, mapping, objects, calls, literals, functions, index=index,
                           switch_relocations=switches, dma_fills=dma_fills,
                           premises=default_index.snapshot(root),
                           store_bound_premises=store_bound.snapshot(root),
                           fresh_blocks=fresh_block.snapshot(root),
                           call_via_premises=call_via_premise.snapshot(root),
                           watch_bounds=watch_bound.snapshot(root), readonly_initializer=binding or None,
                           frame_thunks=frame_thunks, root=root, owner_switch_literals=owner_switch_literals)
            checker = Path(__file__).with_name("plausible.py")
            checked = _run_replay_process([sys.executable, str(checker), "--quiet", "--addr",
                                           f"0x{address:08X}", "--json"] +
                                          [str(path) for path in source_paths(captured, address)],
                                          captured, REPLAY_TIMEOUT)
            findings, allowed = plausibility_result(checked, address)
            if findings or allowed or source_fingerprint(captured, address) != source_digest:
                raise ValueError("data-buffer captured source changed or is implausible")
        if result[2] == MENU_LIST_SCHEMA and index_snapshot(root) != index:
            raise ValueError("menu list function index changed during replay")
        if not unchanged():
            raise ValueError("data-buffer replay inputs changed")
        return result
    finally:
        _replay_active.reset(token)


# Every unindented `* ` field a data-buffer report may carry; only the replay,
# copy-summary, switch-callee, dead-register, signed-remainder, BIOS premise, BIOS non-argument register,
# BIOS call kill, BIOS nested call, DMA fill premise, DMA fill destination premise, stack-index, call-via target and
# image routine summary and spline solver site lines may repeat.
# Anything else, or any indented field, refuses.
FIELDS = ("* source", "* verification", "* source SHA-256", "* stack frame", "* buffer calls",
          "* buffer proof SHA-256", "* buffer loop replay", "* buffer copy summary", "* buffer switch callee",
          "* buffer owner switch", "* buffer owner switch thunks", "* buffer owner switch thunks premise", "* buffer owner switch exit scratch",
          "* buffer dead register", "* buffer signed remainder", "* buffer division runtime",
          "* buffer division premise", "* buffer split join",
          "* buffer released scratch", "* buffer IWRAM image", "* buffer image routine summary",
          "* buffer fresh block premise",
          "* mapping SHA-256",
          "* control flow",
          "* buffer BIOS summaries", "* buffer BIOS premise", "* buffer BIOS manifest", "* buffer BIOS non-argument register",
          "* buffer BIOS call kill", "* buffer BIOS nested call",
          "* buffer forwarded slots", "* buffer forwarded slot premise",
          # store_bound_premise_profile.lines
          "* buffer store bound", "* buffer store bound row", "* buffer store bound premise",
          # motion_wrapper_summary_profile.MotionSummaries.lines
          "* buffer motion wrapper", "* buffer motion wrapper facts", "* buffer motion wrapper site",
          "* buffer motion wrapper premise",
          # spline_summary_profile.SplineSummaries.lines
          "* buffer spline solver summary", "* buffer spline solver site", "* buffer spline solver premise",
          "* data symbols SHA-256", "* data buffer calls", "* data owner switch frame", "* data buffer manifest",
          "* read-only initialiser",
          "* data buffer proof SHA-256", "* compiler", "* verified extent", "* relocations",
          "* ROM bytes", "* compiled ", "* source plausibility", "* hand-asm allow list",
          "* DMA fills", "* DMA fill premise", "* DMA fill destination premise", "* DMA fill manifest",
          "* callee-saved premise", "* callee-saved fact",
          # call_via_target_profile.lines
          "* buffer call-via target", "* buffer call-via premise",
          # call_via_premise_profile.lines
          "* buffer call-via reviewed premise",
          # closure_slot_profile.lines
          "* buffer closure slot",
          # far_jump_profile: the root's line (match.render_report) and an inspected callee's
          "* far jumps", "* buffer far jumps",
          # function_literal_exit_scratch_profile.lines
          "* buffer function-literal exit scratch", "* buffer frame exit scratch", "* buffer frame result r1",
          # default_stack_index_profile.lines
          "* buffer stack index", "* buffer stack index access", "* buffer stack index initialisation",
          "* buffer stack index pass partition", "* buffer stack index call result",
          "* buffer stack index named values",
          "* buffer stack index premise", "* buffer stack index premise rests on",
          "* buffer stack index frame words",
          "* buffer stack index held words", "* buffer route level",
          # callee_stack_index_profile.FIELDS (callee_stack_index_profile.lines)
          "* buffer callee stack index", "* buffer callee stack index access",
          "* buffer callee stack index initialisation", "* buffer callee stack index pass partition",
          "* buffer callee stack index call result", "* buffer callee stack index named values",
          "* buffer callee stack index premise", "* buffer callee stack index premise rests on",
          "* buffer callee stack index frame words",
          # conflicted_word_profile.lines
          "* buffer conflicted word join", "* buffer released word join",
          # r12_exit_scratch_profile.lines
          "* buffer exit scratch r12",
          # r12_exit_join_profile.lines
          "* buffer r12 exit join")


def report_matches(report, root, address):
    from match import DEFAULT_CC, DEFAULT_FLAGS, uses_stack_frame
    from match_evidence import (CALL_SUMMARY, STACK_BUFFER_SUMMARY, STACK_SUMMARY, buffer_proof_lines, data_snapshot,
                                r12_exit_lines,
                                mapping_fingerprint, mapping_snapshot, report_rom_path, source_fingerprint)
    import dma_fill_profile as dma_fill
    import dma_fill_premise
    lines = report.splitlines()

    def key(line):
        return line.split(":", 1)[0]

    def single(prefix):
        matches = [line for line in lines if key(line) == key(prefix)]
        if len(matches) != 1 or not matches[0].startswith(prefix):
            raise ValueError("missing, duplicate or malformed data-buffer field")
        return matches[0][len(prefix):]

    def quoted(prefix):
        value = single(prefix)
        if len(value) < 2 or value[0] != "`" or value[-1] != "`":
            raise ValueError("malformed data-buffer quoted field")
        return value[1:-1]

    def unique(pairs):
        result = {}
        for name, value in pairs:
            if name in result:
                raise ValueError("duplicate data-buffer manifest key")
            result[name] = value
        return result

    try:
        if any(line != line.lstrip() and line.lstrip().startswith("*") for line in lines) or any(
                line.startswith("* ") and key(line) not in FIELDS for line in lines) or any(
                key(line) == "* buffer loop replay" and not line.startswith("* buffer loop replay: ")
                for line in lines):
            return False
        schema = quoted("* verification: ")
        if schema not in SCHEMAS:
            return False
        functions, objects = mapping_snapshot(root), data_snapshot(root)
        source_digest = source_fingerprint(root, address)
        paths = list((Path(root) / "src").rglob(f"{address:08X}.c"))
        if functions is None or objects is None or len(paths) != 1 or \
                quoted("* source: ") != paths[0].relative_to(root).as_posix() or \
                quoted("* source SHA-256: ") != source_digest or \
                quoted("* mapping SHA-256: ") != mapping_fingerprint(functions) or \
                quoted("* data symbols SHA-256: ") != mapping_fingerprint(objects) or \
                single("* control flow: ") not in (CALL_SUMMARY, "closed leaf CFG") or \
                single("* buffer calls: ") != (NO_BUFFER_CALLS if schema in FRAME_SCHEMAS
                                               else STACK_BUFFER_SUMMARY) or \
                quoted("* compiler: ") != f"{DEFAULT_CC} {DEFAULT_FLAGS}" or \
                single("* verified extent: ") != "complete ELF function symbol, including literal pools" or \
                single("* relocations: ") != "none" or single("* source plausibility: ") != "plausible" or \
                single("* hand-asm allow list: ") != "not listed":
            return False
        encoded = quoted("* compiled : ")
        if re.fullmatch(r"(?:[0-9a-f]{2})+", encoded) is None:
            return False
        data = bytes.fromhex(encoded)
        if single("* ROM bytes: ") != f"`{data.hex()}` ({len(data)} bytes)" or \
                f"**MATCH - byte identical** - {len(data)}/{len(data)} bytes" not in lines:
            return False
        encoded_manifest = quoted(MANIFEST_FIELD)
        manifest = json.loads(encoded_manifest, object_pairs_hook=unique)
        if manifest_text(manifest) != encoded_manifest or not isinstance(manifest, dict) or \
                single(calls_field(schema)) != summary(schema, manifest):
            return False
        selected_rom = report_rom_path(root)
        rom = Path(selected_rom).read_bytes()
        # DMA fill lines (kit #239) replay with the same rule and must equal the recomputed lines.
        dma_lines = dma_fill.report_fields(lines)
        fills = dma_fill.Fills(rom, dma_fill_premise.snapshot(root)) if dma_lines else None
        from callee_saved_watch import LINE_PREFIX, premise_lines
        import owner_switch_literal_profile as owner_literals
        instructions, proof, proved_schema, proved = verify_source(
            root, address, data, rom, functions, objects, source_digest, fills,
            frame_thunks=schema == OWNER_SWITCH_FRAME_THUNKS_SCHEMA,
            owner_switch_literals=owner_literals.replays(schema, manifest))
        if fills is not None:
            dma_fill.check_report(fills, lines)
        framed = uses_stack_frame(instructions)
        stack_lines = [line for line in lines if key(line) == "* stack frame"]
        # Only a walk the default stack-index retry or the R12 exit join retry admitted can have no call
        # (match.py's control flow line).
        called = any(item.mnemonic == "bl" and item.operands and
                     not address < item.operands[0].imm < address + len(data) for item in instructions)
        flow = CALL_SUMMARY if called or proof.stack_index_retry is None and getattr(proof, "r12_join_retry", None) is None \
            else "closed leaf CFG"
        if not (proved_schema == schema and proved == manifest and single("* control flow: ") == flow and
                stack_lines == ([f"* stack frame: {STACK_SUMMARY}"] if framed else []) and
                quoted("* buffer proof SHA-256: ") == proof.fingerprint() and
                buffer_proof_lines(lines) == proof.loop_replay_lines() + proof.bios_summary_lines() +
                r12_exit_lines(proof) and
                [line for line in lines if line.lstrip().startswith(LINE_PREFIX)] == premise_lines(proof) and
                quoted(PROOF_FIELD) == fingerprint(schema, address, data, manifest, source_digest,
                                                   functions, objects, proof.fingerprint()) and
                source_fingerprint(root, address) == source_digest and mapping_snapshot(root) == functions and
                data_snapshot(root) == objects and report_rom_path(root) == selected_rom and
                Path(selected_rom).read_bytes() == rom):
            return False
        from match_evidence import closed_report
        return closed_report(report, root, address, dict(
            schema=schema, data=data, instructions=instructions, buffer_proof=proof, mapped=True,
            control_flow=flow, data_profile=True, data_mapping=objects, data_buffer_evidence=manifest,
            dma_lines=fills.report_lines() if fills is not None else ()))
    except (OSError, ValueError, KeyError, TypeError, AttributeError, OverflowError, RecursionError,
            RuntimeError, json.JSONDecodeError):
        return False
