"""Literal words that are only the value of the owner's own BIOS fills (default path, data-buffer coverage).

The data-buffer schemas want every reached RAM or ROM address-domain literal typed: an untyped word there could be
an address.  The SDK's fill stores its value in a frame word and hands that word's address to CpuFastSet or CpuSet:

    ldr r0, =0x03FF03FF; str r0, [sp]; ldr r1, ...; ldr r2, =0x01001000; mov r0, sp; ...; bl func_08141868

0x03FF03FF (0x080D79C4, two halfwords of a tile fill in 0x080D791C) lies in the IWRAM window, but the function never
uses it as an address: it is stored once, and only the BIOS reads that store, as the unit it copies.  Such a word is
a number.  ``classify`` takes an untyped word when all of this holds over the exact complete owner graph:

1. its value is an IWRAM mirror address (``MIRRORS``: above the 32 KB of IWRAM at 0x03000000, and below the last 256
   bytes of the window, through which code names the interrupt vector).  A canonical RAM or ROM address keeps its
   typed-provenance refusal, whatever is done with it;
2. each load of it is `ldr rN, [pc, #K]` whose register is read by one instruction only, `str rN, [sp, #K]`, and is
   written again before the next call, on the straight line from the load through unconditional branches; and that
   next call is a fill the BIOS wrapper summary recorded at the owner's own call (bit 24 of R2 proved set) with the
   stored word, all four bytes, as its source;
3. nothing else reads the frame word: the owner reads it by no sp-relative load and no pop, and every frame address
   the owner forms (`mov rN, sp`, `add rN, sp, #K`) goes, unread and unchanged, on such a line into R0 of a recorded
   fill whose source it is.  Any other use of SP refuses the word.  So no callee receives a frame address, and no
   load goes through one.

As elsewhere on the default path, a callee is taken to read no stack argument its caller did not pass.  That the BIOS
reads the source only as the fill's unit is the wrapper summary's GBATEK premise, which each such report states.  The
rule adds no premise.  What the fill writes to its destination is not followed, as for any stored number.

The manifest's ``MANIFEST_KEY`` record holds each word with its loads, stores, frame words and calls; replay
recomputes it.  A manifest without such a word has no such key.  ``POLICY.enabled = False`` restores the refusal.
"""
from capstone.arm_const import ARM_REG_R0

MANIFEST_KEY = "bios_fill_value_words"
SCHEMA = "bios-fill-value-words-v1"
CONTRACT = ("an otherwise untyped reached word is the value of BIOS fills, a number and not an address, when it is an "
            "IWRAM mirror address, each of its loads is read only by one sp-relative word store and overwritten before "
            "the next call, that call is the owner's own CpuSet or CpuFastSet fill the BIOS wrapper summary recorded "
            "with the stored frame word as its source, and nothing else in the exact complete owner graph reads that "
            "frame word: no sp-relative load or pop, and every frame address formed goes only into R0 of such a fill "
            "from that word")
# Above IWRAM's 32 KB, and below the mirror of its last 256 bytes (the interrupt vector is named at 0x03FFFFFC).
MIRRORS = (0x03008000, 0x03FFFF00)


class Policy:
    """The rule's single switch; False restores the untyped-word refusal."""
    enabled = True


POLICY = Policy()


def halfword(instruction):
    return int.from_bytes(bytes(instruction.bytes[:2]), "little")


def popped(raw):
    """How many words a PUSH or POP moves."""
    return bin(raw & 0x1FF).count("1")


def depths(graph, edges, address):
    """{site: bytes the frame has below the entry SP}, or None when that differs between paths."""
    found, pending = {address: 0}, [address]
    while pending:
        site = pending.pop()
        raw, depth = halfword(graph[site]), found[site]
        if raw & 0xFE00 == 0xB400:
            depth += 4 * popped(raw)
        elif raw & 0xFE00 == 0xBC00:
            depth -= 4 * popped(raw)
        elif raw & 0xFF00 == 0xB000:
            depth += (raw & 0x7F) * (4 if raw & 0x80 else -4)
        for successor in edges[site]:
            if successor not in found:
                found[successor] = depth
                pending.append(successor)
            elif found[successor] != depth:
                return None
    return found


def line(graph, edges, calls, site):
    """The sites after ``site`` in execution order, up to and including the next call, while control goes one way
    only; a far jump (a BL into the owner) and a SWI end it."""
    seen = {site}
    while site not in calls and len(edges[site]) == 1 and edges[site][0] not in seen:
        site = edges[site][0]
        raw = halfword(graph[site])
        if site not in calls and (raw & 0xF800 == 0xF000 or raw & 0xFF00 == 0xDF00):
            return
        seen.add(site)
        yield site


def frame_reads(graph, edges, calls, depth, fills):
    """The entry-SP offsets of the words the owner loads off SP or pops, or None when it uses SP in any way but
    those, a store, a push, its frame's adjustment, and forming the address of a fill's source for that fill."""
    reads = set()
    for site, instruction in graph.items():
        raw, below = halfword(instruction), depth[site]
        if raw & 0xF800 == 0x9800:                      # ldr rN, [sp, #K]
            reads.add(4 * (raw & 0xFF) - below)
        elif raw & 0xFE00 == 0xBC00:
            reads.update(range(-below, 4 * popped(raw) - below, 4))
        elif raw & 0xF800 == 0xA800 or raw & 0xFFF8 == 0x4668:  # add rN, sp, #K; mov rN, sp
            wide = raw & 0xF800 == 0xA800
            register, word = ARM_REG_R0 + (raw >> 8 & 7 if wide else raw & 7), (4 * (raw & 0xFF) if wide else 0) - below
            for at in line(graph, edges, calls, site):
                if at in calls:
                    if register != ARM_REG_R0 or word not in fills.get(at, ()):
                        return None
                    break
                if any(register in accessed for accessed in graph[at].regs_access()):
                    return None
            else:
                return None
        elif raw & 0xFC00 == 0x4400 and 13 in (raw >> 3 & 15, raw & 7 | raw >> 4 & 8):
            return None                                 # any other instruction with SP as an operand
    return reads


def stored(graph, edges, calls, depth, fills, load):
    """(store, frame word, call) when the word loaded at ``load`` only goes into the source of the next fill."""
    number = halfword(graph[load]) >> 8 & 7
    store, word, live = None, None, True
    for at in line(graph, edges, calls, load):
        if at in calls:
            return (store, word, at) if not live and word in fills.get(at, ()) else None
        reads, writes = graph[at].regs_access()
        if live and ARM_REG_R0 + number in reads:
            raw = halfword(graph[at])
            if store is not None or raw & 0xFF00 != 0x9000 | number << 8:
                return None
            store, word = at, 4 * (raw & 0xFF) - depth[at]
        live = live and ARM_REG_R0 + number not in writes
    return None


def classify(data, address, mapping, instructions, calls, words, untyped, proof, *, branches_expected=None,
             owner_switch=None):
    """[[offset, value, [[load, store, frame word, call], ...]], ...] of the words taken: sites as owner offsets,
    each frame word as its entry-SP offset."""
    import data_buffer_profile as data_buffer
    from bios_wrapper_summary_profile import CPUFASTSET, CPUSET, FILL
    candidates = [offset for offset in untyped if MIRRORS[0] <= words[offset][0] < MIRRORS[1]]
    summaries = getattr(proof, "bios_summaries", None)
    if not POLICY.enabled or not candidates or summaries is None:
        return []
    try:
        found, _ = data_buffer._owner_graph(data, address, mapping, instructions, words, branches_expected,
                                            owner_switch)
    except ValueError:
        return []
    if found is None:
        return []
    graph, edges, _ = found
    # The owner's own recorded word fills: {call site: the entry-SP offsets of the words they read}.
    fills = {}
    for record in summaries.memory.values():
        if record["target"] in (CPUSET, CPUFASTSET) and record["control"][0] & FILL and "nested" not in record and \
                record["source"] is not None and record["source"][1] == 4:
            fills.setdefault(record["site"], set()).add(record["source"][0])
    depth = depths(graph, edges, address)
    reads = None if depth is None else frame_reads(graph, edges, calls, depth, fills)
    if reads is None:
        return []
    rows = []
    for offset in candidates:
        value, loads = words[offset]
        uses = [stored(graph, edges, calls, depth, fills, load) for load in loads]
        if all(use is not None and use[1] not in reads for use in uses):
            rows.append([offset, value, [[load - address, store - address, word, call - address]
                                         for load, (store, word, call) in zip(loads, uses)]])
    return rows
