"""kept-member-stores-v1 (kit#165): the volatile semantic check's last fallback pass.

Two rules apply in it and nowhere else: a store to exactly a volatile member that a later store of
the same member overwrites is kept out of the real compile's trace (the stripped compile drops it
as dead), and a frame address handed to an exact BIOS wrapper in one of its GBATEK address inputs
is compared by the escaped local it lies in.  0x08030E50 and 0x08137CC4 need both: their CpuSet
fill temporary sits 8 bytes deeper in the real compile, which spills the zero it reloads in a
read-modify-write window, and they store the window members twice.

A store is kept only for a pinned object the data symbol map places in ordinary RAM, and an access
between it and its overwrite through another data symbol must be placed in ordinary RAM outside that
object; a BIOS call whose frame arguments are compared by their local hands its outputs the raw
addresses; the record of a kept store states what was checked and no premise."""

import contextlib
import sys
import tempfile
import unittest
import unittest.mock as mock
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import escaped_local_extents as extents
import match
import volatile_semantics as semantics
import test_volatile_semantics as fixtures
import test_volatile_escaped_extents as frames

NAME = "func_08028C34"
SYMBOL, DECLARATION = fixtures.SYMBOL, fixtures.DECLARATION
LAYOUT = (SYMBOL, 0x3E, {0x3C: 1, 0x3D: 1})
PREPROCESSED = fixtures.PREPROCESSED + "extern void func_08000100(void *, void *, int);\n"
# the pool, .L3+0, +4, ...: other RAM objects, a second name inside the pinned object (0x0300097C is
# its +0x3C, 0x03000942 its +0x2), DMA3SAD and DMA3CNT, an enable word, a name the map lacks, ROM, EWRAM
WORDS = (SYMBOL, "data_03000E60", "data_0300097C", "data_040000D4", "data_03000942", "data_040000DC",
         "2147483687", "data_03000E70", "data_08100000", "data_02000100")
# the data symbol map of the pass (match.parse_data_symbols); data_03000E70 is not in it
OBJECTS = {SYMBOL: 0x03000940, "data_03000E60": 0x03000E60, "data_0300097C": 0x0300097C,
           "data_040000D4": 0x040000D4, "data_03000942": 0x03000942, "data_040000DC": 0x040000DC,
           "data_08100000": 0x08100000, "data_02000100": 0x02000100, "data_03003860": 0x03003860}
KEEPS = "kept volatile member stores at"
SAME_EVENTS = ("compiles to the same events but for the member stores listed as kept, which it drops where the "
               "member is stored again")
BIOS = "BIOS call frame arguments compared by their escaped local"


def asm(*body, words=WORDS):
    """fixtures.assembly with these pool words at .L3, .L3+4, ..."""
    text = fixtures.assembly(*body)
    return text.replace(f".L3:\n\t.word\t{SYMBOL}\n", ".L3:\n" + "".join(f"\t.word\t{word}\n" for word in words))


def real(*between, first=("mov\tr0, #1",), tail=("ldrb\tr0, [r4]", "mov\tr0, #2", "strb\tr0, [r4]")):
    """`sym.unknown_3C = 1;` (the kept store, instruction 5), between, `sym.unknown_3C = 2;`"""
    return asm("ldr\tr4, .L3", "add\tr4, r4, #60", "ldrb\tr0, [r4]", *first, "strb\tr0, [r4]", *between,
               *tail, "bx\tlr")


def stripped(*between):
    return asm("ldr\tr4, .L3", "add\tr4, r4, #60", *between, "mov\tr0, #2", "strb\tr0, [r4]", "bx\tlr")


def saving(text):
    """the same body keeping lr across a call: push {lr} first (one store more), pop it to return"""
    return text.replace("\tldr\tr4, .L3\n", "\tpush\t{lr}\n\tldr\tr4, .L3\n", 1).replace(
        "\tbx\tlr\n", "\tpop\t{r0}\n\tbx\tr0\n")


# (real compile, stripped compile) of what lies between the two stores
OTHER_MEMBER = (("add\tr2, r4, #1", "ldrb\tr3, [r2]", "mov\tr3, #7", "strb\tr3, [r2]"),
                ("add\tr2, r4, #1", "mov\tr3, #7", "strb\tr3, [r2]"))
DISPLAY = (("ldr\tr3, .L3", "mov\tr0, #5", "strh\tr0, [r3]"),) * 2
OTHER_OBJECT = (("ldr\tr3, .L3+4", "mov\tr0, #6", "str\tr0, [r3]"),) * 2
OTHER_BYTES = (("ldr\tr3, .L3", "add\tr3, r3, #58", "ldrh\tr0, [r3]"),) * 2
OTHER_OBJECT_LOAD = (("ldr\tr3, .L3+4", "ldr\tr0, [r3]"),) * 2
EWRAM_STORE = (("ldr\tr3, .L3+36", "mov\tr0, #6", "str\tr0, [r3]"),) * 2
# kit#165: `copy = data_0300097C;` reads the kept member through a second name;
# a store through a second name for other bytes of the object; DMA3SAD = &data_03000942 and DMA3CNT =
# enable through named registers start a transfer that reads the object; a name the map does not
# place; a load from ROM
ALIAS_LOAD = (("ldr\tr3, .L3+8", "ldrb\tr0, [r3]", "ldr\tr3, .L3+4", "strb\tr0, [r3]"),) * 2
ALIAS_STORE = (("ldr\tr3, .L3+16", "mov\tr0, #0", "strb\tr0, [r3]"),) * 2
DMA_NAMED = (("ldr\tr3, .L3+12", "ldr\tr0, .L3+16", "str\tr0, [r3]", "ldr\tr3, .L3+20", "ldr\tr0, .L3+24",
              "str\tr0, [r3]"),) * 2
UNPLACED_STORE = (("ldr\tr3, .L3+28", "mov\tr0, #6", "str\tr0, [r3]"),) * 2
ROM_LOAD = (("ldr\tr3, .L3+32", "ldr\tr0, [r3]"),) * 2
UNKNOWN_STORE = (("mov\tr0, #9", "str\tr0, [r5]"),) * 2
UNKNOWN_LOAD = (("ldr\tr0, [r5]",),) * 2
# a halfword read at the kept byte's address reads the kept byte and the next member's.  The pinned-member
# rule refuses it in the first run already, before anything is kept, so the width in Executor.load's
# exact re-read test is never what decides
WIDE_LOAD = (("ldrh\tr0, [r4]",),) * 2
CALL = (("mov\tr0, #0", "bl\tfunc_0802A2C0"),) * 2
ESCAPE = (("mov\tr0, sp", "ldr\tr3, .L3+4", "str\tr0, [r3]"),) * 2


def pair(*pieces):
    texts = real(*(line for piece in pieces for line in piece[0])), \
        stripped(*(line for piece in pieces for line in piece[1]))
    return tuple(saving(text) for text in texts) if CALL in pieces else texts


def plain(real_text, stripped_text, interfaces=None, prototypes=PREPROCESSED):
    return semantics._compare_compiles(real_text, stripped_text, prototypes, SYMBOL, DECLARATION,
                                       interfaces=interfaces)


@contextlib.contextmanager
def kept_pass(objects=OBJECTS):
    token = semantics.KEPT_PASS.set(semantics.KeptPass(objects))
    try:
        yield
    finally:
        semantics.KEPT_PASS.reset(token)


def in_pass(real_text, stripped_text, interfaces=None, objects=OBJECTS, prototypes=PREPROCESSED):
    with kept_pass(objects):
        return plain(real_text, stripped_text, interfaces, prototypes)


def part(result, kind):
    return next((entry for entry in result if isinstance(entry, kind)), None)


class KeptStoreTests(unittest.TestCase):
    def refused(self, run, reason):
        with self.assertRaises(semantics.SemanticError) as caught:
            run()
        self.assertIn(reason, str(caught.exception))

    def test_an_overwritten_member_store_is_kept_only_in_the_pass(self):
        for pieces in ((OTHER_MEMBER,), (DISPLAY,), (OTHER_OBJECT,), (OTHER_BYTES,),
                       (OTHER_MEMBER, DISPLAY, OTHER_OBJECT, OTHER_BYTES)):
            with self.subTest(pieces=pieces):
                real_text, stripped_text = pair(*pieces)
                # reality check: without the pass the stripped compile's missing store refuses
                self.refused(lambda: plain(real_text, stripped_text), "differ in observable behaviour")
                (result,) = in_pass(real_text, stripped_text)
                self.assertEqual(part(result, semantics.KeptStores), [4])
                line = semantics.record(SYMBOL, [result])
                self.assertIn(f"{KEEPS} [5] (kept-member-stores-v1): {semantics.kept_facts(SYMBOL)}", line)
                self.assertIn("read-modify-write loads at [3, ", line)

    def test_the_record_states_the_checked_facts_and_no_premise(self):
        # kit#165: no premise about who reads the member between the two stores, and no claim
        # that the two compiles behave alike; only what kept_member_stores checked
        real_text, stripped_text = pair(OTHER_MEMBER)
        (result,) = in_pass(real_text, stripped_text)
        line = semantics.record(SYMBOL, [result], perturbed=True)
        self.assertTrue(line.startswith(f"* allowlisted volatile semantics: `{SYMBOL}` stripped of volatile "
                                        f"{SAME_EVENTS}, and a compile with the pinned bytes moved follows every "
                                        "pinned access; "), line)
        self.assertNotIn("same behaviour", line)
        clause = line[line.index(KEEPS):]
        for claim in ("premise", "interrupt", "DMA", "observer"):
            self.assertNotIn(claim, clause)
        self.assertEqual(semantics.kept_facts(SYMBOL), (
            f"on each path where the member is stored again, the compile as written keeps the first store and the "
            f"stripped compile drops it; each stores exactly one member of `{SYMBOL}`, which the data symbol map "
            f"places in ordinary RAM (EWRAM or IWRAM); between it and the store that overwrites it there is no call "
            f"and no event but stores; every store there is proven apart from it, and so is every load except an "
            f"exact re-read of that member (apart: other bytes of `{SYMBOL}`, a frame slot, or a data symbol the "
            f"map places in ordinary RAM outside `{SYMBOL}`)"))
        # a result that keeps nothing keeps the behaviour claim, also beside one that keeps
        other = ("func_08010000", 1, [2], [])
        self.assertIn("compiles to the same behaviour; ", semantics.record(SYMBOL, [other]))
        for results in ([other, result], [result, other]):
            both = semantics.record(SYMBOL, results)
            self.assertIn(SAME_EVENTS, both)
            self.assertNotIn("same behaviour", both)

    def test_the_record_names_the_exact_re_read_in_a_kept_store_s_window(self):
        # `sym.unknown_3C = 1; sym.unknown_3D = 0; sym.unknown_3C = 2;`: the overwriting store's own
        # read-modify-write load reads the kept bytes, so "every load there is apart" would be false
        real_text, stripped_text = pair(OTHER_MEMBER)
        (path,) = semantics.explore(NAME, semantics.parse_assembly(real_text)[0][NAME], {NAME: (False, 0)}, "real",
                                    LAYOUT)
        (result,) = in_pass(real_text, stripped_text)
        (kept,) = part(result, semantics.KeptStores)
        store = next(item for item in path.records if item.index == kept)
        overwrite = next(item for item in path.records
                         if item.index > kept and item.kind == "store" and item.address == store.address)
        outside = semantics.KeptPass(OBJECTS).outside(SYMBOL, 0x3E)
        window = [item for item in path.records
                  if kept < item.index < overwrite.index and item.kind in ("load", "store")]
        near = [item for item in window
                if not semantics.apart(store.address, store.width, item.address, item.width, outside)]
        self.assertGreater(len(window), len(near))
        self.assertEqual([(item.kind, item.address, item.width) for item in near],
                         [("load", store.address, store.width)])
        clause = semantics.record(SYMBOL, [result]).split(KEEPS)[1]
        self.assertIn("every store there is proven apart from it, and so is every load except an exact re-read of "
                      "that member", clause)
        self.assertNotIn("every load and store there", clause)

    def test_the_record_limits_the_dropped_store_to_paths_that_store_the_member_again(self):
        # `sym.unknown_3C = 1; if (r0 == 0) sym.unknown_3C = 2;`: the stripped compile sinks the first
        # store past the branch, so on the path that skips the second store it does store the 1
        real_text = asm("ldr\tr4, .L3", "add\tr4, r4, #60", "ldrb\tr1, [r4]", "mov\tr1, #1", "strb\tr1, [r4]",
                        "cmp\tr0, #0", "bne\t.L2", "ldrb\tr1, [r4]", "mov\tr1, #2", "strb\tr1, [r4]", ".L2:",
                        "bx\tlr")
        stripped_text = asm("ldr\tr4, .L3", "add\tr4, r4, #60", "mov\tr1, #1", "cmp\tr0, #0", "bne\t.L2",
                            "mov\tr1, #2", ".L2:", "strb\tr1, [r4]", "bx\tlr")
        prototypes = PREPROCESSED.replace("func_08028C34(void)", "func_08028C34(int)")
        self.assertNotEqual(prototypes, PREPROCESSED)
        stored = [[event[3] for event in path.trace if event[0] == "store"] for path in semantics.explore(
            NAME, semantics.parse_assembly(stripped_text)[0][NAME], {NAME: (False, 1)}, "stripped", LAYOUT)]
        self.assertEqual(sorted(stored), [[1], [2]])
        (result,) = in_pass(real_text, stripped_text, prototypes=prototypes)
        self.assertEqual(part(result, semantics.KeptStores), [4])
        line = semantics.record(SYMBOL, [result])
        self.assertIn("the member stores listed as kept, which it drops where the member is stored again", line)
        self.assertIn(f"{KEEPS} [5] (kept-member-stores-v1): on each path where the member is stored again, the "
                      "compile as written keeps the first store and the stripped compile drops it; ", line)

    def test_a_store_kept_twice_in_a_row(self):
        middle = ("ldrb\tr0, [r4]", "mov\tr0, #3", "strb\tr0, [r4]")
        real_text = real(*OTHER_MEMBER[0], *middle, *DISPLAY[0])
        stripped_text = stripped(*OTHER_MEMBER[1], *DISPLAY[1])
        self.refused(lambda: plain(real_text, stripped_text), "differ in observable behaviour")
        (result,) = in_pass(real_text, stripped_text)
        self.assertEqual(part(result, semantics.KeptStores), [4, 11])

    def test_an_exact_re_read_of_a_kept_member_forwards_its_value(self):
        # `sym.unknown_3C = (sym.unknown_3D = 0);` twice, as 0x08030E50 spells its window bytes: the first
        # pair is kept, and the re-read of 0x3D between reads the kept store (a chained re-read)
        block = ("add\tr2, r4, #1", "ldrb\tr0, [r2]", "mov\tr1, #0", "strb\tr1, [r2]", "ldrb\tr0, [r2]",
                 "ldrb\tr1, [r4]", "strb\tr0, [r4]")
        real_text = asm("ldr\tr4, .L3", "add\tr4, r4, #60", *block, *block, "bx\tlr")
        stripped_text = asm("ldr\tr4, .L3", "add\tr4, r4, #60", "add\tr2, r4, #1", "mov\tr1, #0",
                            "strb\tr1, [r2]", "strb\tr1, [r4]", "bx\tlr")
        self.refused(lambda: plain(real_text, stripped_text), "differ in observable behaviour")
        (result,) = in_pass(real_text, stripped_text)
        self.assertEqual(part(result, semantics.KeptStores), [5, 8])
        self.assertEqual(result[3], [6, 13])                # the two chained re-reads of 0x3D

    def test_after_its_overwrite_its_bytes_are_free_to_read(self):
        overwrite = ("ldrb\tr0, [r4]", "mov\tr0, #2", "strb\tr0, [r4]")
        real_text = real(*OTHER_MEMBER[0], tail=overwrite + UNKNOWN_LOAD[0])
        stripped_text = asm("ldr\tr4, .L3", "add\tr4, r4, #60", *OTHER_MEMBER[1], *overwrite[1:], *UNKNOWN_LOAD[1],
                            "bx\tlr")
        (result,) = in_pass(real_text, stripped_text)
        self.assertEqual(part(result, semantics.KeptStores), [4])

    def test_an_ordinary_member_stored_twice_is_not_kept(self):
        # `display` is no volatile member: both compiles store it twice, and only the member store is kept
        real_text, stripped_text = pair(DISPLAY, OTHER_MEMBER, DISPLAY)
        (result,) = in_pass(real_text, stripped_text)
        self.assertEqual(part(result, semantics.KeptStores), [4])

    def test_a_store_the_stripped_compile_keeps_is_not_kept(self):
        real_text, _ = pair(OTHER_MEMBER)
        both = asm("ldr\tr4, .L3", "add\tr4, r4, #60", "mov\tr0, #1", "strb\tr0, [r4]", *OTHER_MEMBER[1],
                   "mov\tr0, #2", "strb\tr0, [r4]", "bx\tlr")
        self.refused(lambda: in_pass(real_text, both), "differ in observable behaviour")
        self.assertEqual(len(plain(real_text, both)), 1)    # main admits the pair as it is

    def test_what_may_see_the_kept_store_refuses(self):
        for pieces, reason in (((UNKNOWN_STORE,), "differ in observable behaviour"),
                               ((CALL,), "differ in observable behaviour"),
                               ((ESCAPE,), "differ in observable behaviour"),
                               ((OTHER_MEMBER, UNKNOWN_LOAD), "a load may read bytes of a kept volatile member store"),
                               ((OTHER_MEMBER, WIDE_LOAD), "overlaps a pinned byte of the 1-byte member at "
                                                           "g_control_flags_03000940+0x3c; only an access of exactly "
                                                           "that member")):
            with self.subTest(pieces=pieces):
                real_text, stripped_text = pair(*pieces)
                self.refused(lambda: in_pass(real_text, stripped_text), reason)

    def test_the_run_again_checks_every_proposed_store(self):
        # the proposal is only a hint: forced onto stores it would not propose, the run again refuses
        for pieces, ordinals, reason in (
                ((UNKNOWN_STORE,), {0}, "a store that may reach the bytes of the kept volatile member store at "
                                        "instruction 5 precedes the store that overwrites it"),
                ((CALL,), {1}, "a call follows the kept volatile member store at instruction 6"),
                ((ESCAPE,), {0}, "an event other than a store follows the kept volatile member store at "
                                 "instruction 5"),
                ((DISPLAY,), {1}, "a kept store is not a store of exactly one volatile member"),
                ((OTHER_MEMBER,), {0, 7}, "does not repeat its first run"),
                ((OTHER_MEMBER,), {0, 1}, "the kept volatile member store at instruction 9 is never overwritten")):
            with self.subTest(pieces=pieces, ordinals=ordinals):
                real_text, stripped_text = pair(*pieces)
                with mock.patch.object(semantics, "propose_kept", return_value=ordinals):
                    self.refused(lambda: in_pass(real_text, stripped_text), reason)

    def test_a_kept_store_needs_its_overwrite_on_its_path(self):
        once = real(tail=())
        with mock.patch.object(semantics, "propose_kept", return_value={0}):
            self.refused(lambda: in_pass(once, stripped()), "instruction 5 is never overwritten on its path")
        self.assertEqual(semantics.propose_kept(semantics.explore(
            NAME, semantics.parse_assembly(once)[0][NAME], {NAME: (False, 0)}, "real", LAYOUT)[0], LAYOUT), set())

    def test_the_run_again_must_repeat_the_first(self):
        text = pair(OTHER_MEMBER)[0]
        function = semantics.parse_assembly(text)[0][NAME]
        signatures = {NAME: (False, 0)}
        (path,) = semantics.explore(NAME, function, signatures, "real", LAYOUT)
        kept = set()
        # outside the pass nothing is kept: the path itself
        self.assertIs(semantics.kept_member_stores(NAME, function, signatures, LAYOUT, None, path, False, kept),
                      path)
        self.assertEqual(kept, set())
        with kept_pass():
            again = semantics.kept_member_stores(NAME, function, signatures, LAYOUT, None, path, False, kept)
        self.assertEqual((kept, len(again.trace), len(path.trace)), ({4}, 3, 4))      # with the return
        forged = semantics.Path(path.decisions, path.conditions, path.trace + [("return",)], path.records)
        forged.store_events = path.store_events
        with self.assertRaises(semantics.SemanticError) as caught, kept_pass():
            semantics.kept_member_stores(NAME, function, signatures, LAYOUT, None, forged, False, set())
        self.assertIn("does not repeat its first run", str(caught.exception))
        # nothing to keep: the path itself
        (other,) = semantics.explore(NAME, semantics.parse_assembly(stripped())[0][NAME], signatures, "real",
                                     LAYOUT)
        with kept_pass():
            self.assertIs(semantics.kept_member_stores(NAME, None, signatures, LAYOUT, None, other, False, set()),
                          other)

    def test_a_branch_the_run_again_cannot_decide_refuses(self):
        text = asm("ldr\tr4, .L3", "add\tr4, r4, #60", "ldrb\tr1, [r4]", "mov\tr1, #1", "strb\tr1, [r4]",
                   "cmp\tr0, #0", "beq\t.L2", "mov\tr2, #3", ".L2:", "ldrb\tr1, [r4]", "mov\tr1, #2",
                   "strb\tr1, [r4]", "bx\tlr")
        function = semantics.parse_assembly(text)[0][NAME]
        signatures = {NAME: (False, 1)}
        path = semantics.explore(NAME, function, signatures, "real", LAYOUT)[0]
        undecided = semantics.Path([], path.conditions, path.trace, path.records)
        undecided.store_events = path.store_events
        with self.assertRaises(semantics.SemanticError) as caught, kept_pass():
            semantics.kept_member_stores(NAME, function, signatures, LAYOUT, None, undecided, False, set())
        self.assertIn("branches where it did not", str(caught.exception))

    def test_the_loop_induction_executor_keeps_every_store(self):
        real_text, stripped_text = pair(OTHER_MEMBER)
        token = semantics.LOOP_INDUCTION.set({NAME: semantics.Executor})
        try:
            self.refused(lambda: in_pass(real_text, stripped_text), "differ in observable behaviour")
        finally:
            semantics.LOOP_INDUCTION.reset(token)

    def test_apart(self):
        # the first access is always the kept store: exactly a pinned member
        member = semantics.add(("sym", SYMBOL), 0x3C)
        outside = semantics.KeptPass(OBJECTS).outside(SYMBOL, 0x3E)
        unknown = ("entry", "r5")
        stack = semantics.add(semantics.SP, -8)

        def named(symbol, offset=0):
            return semantics.add(("sym", symbol), offset) if offset else ("sym", symbol)
        for other, width, expected in (
                (semantics.add(("sym", SYMBOL), 0x3D), 1, True),
                (semantics.add(("sym", SYMBOL), 0x3B), 1, True),
                (semantics.add(("sym", SYMBOL), 0x3B), 2, False),
                (member, 1, False),
                (unknown, 4, False),
                (stack, 4, True),
                (("frame", 4), 4, True),
                (semantics.add(member, ("entry", "r6")), 1, False),
                (named("data_03000E60"), 4, True),
                (named("data_02000100"), 4, True),
                (named("data_03000E60", -0x520), 1, False),          # 0x03000940: the object itself
                (named("data_0300097C"), 1, False),                   # a second name for the kept bytes
                (named("data_03000942"), 1, False),                   # a second name for other bytes of it
                (named("data_040000D4"), 4, False),                   # DMA3SAD
                (named("data_08100000"), 4, False),                   # ROM
                (named("data_03000E70"), 4, False),                   # not in the map
                (0x03000E60, 4, False)):                              # a constant address
            with self.subTest(other=other, width=width):
                self.assertEqual(semantics.apart(member, 1, other, width, outside), expected)
        # a wider kept member against the bytes after it
        self.assertFalse(semantics.apart(member, 2, semantics.add(("sym", SYMBOL), 0x3D), 1, outside))
        # without the pass's test no other name is apart
        self.assertFalse(semantics.apart(member, 1, named("data_03000E60"), 4))
        self.assertTrue(semantics.apart(member, 1, stack, 4))


class WindowPlacementTests(unittest.TestCase):
    """kit#165: what the data symbol map must prove before a store is kept"""

    def refused(self, run, reason):
        with self.assertRaises(semantics.SemanticError) as caught:
            run()
        self.assertIn(reason, str(caught.exception))

    def test_named_accesses_placed_in_ordinary_ram_outside_the_object_are_apart(self):
        for pieces in ((OTHER_OBJECT,), (OTHER_OBJECT_LOAD,), (EWRAM_STORE,),
                       (OTHER_OBJECT_LOAD, OTHER_MEMBER, EWRAM_STORE)):
            with self.subTest(pieces=pieces):
                real_text, stripped_text = pair(*pieces)
                self.refused(lambda: plain(real_text, stripped_text), "differ in observable behaviour")
                (result,) = in_pass(real_text, stripped_text)
                self.assertEqual(part(result, semantics.KeptStores), [4])

    def test_a_named_access_that_may_reach_the_object_or_start_a_transfer_refuses(self):
        # a load through a second name for the kept bytes; DMA3SAD and DMA3CNT
        # stored through named I/O registers; a second name for other bytes; a name the map lacks
        for pieces, reason in (((OTHER_MEMBER, ALIAS_LOAD), "a load may read bytes of a kept volatile member store"),
                               ((ROM_LOAD,), "a load may read bytes of a kept volatile member store"),
                               ((DMA_NAMED,), "differ in observable behaviour"),
                               ((ALIAS_STORE,), "differ in observable behaviour"),
                               ((UNPLACED_STORE,), "differ in observable behaviour")):
            with self.subTest(pieces=pieces):
                real_text, stripped_text = pair(*pieces)
                self.refused(lambda: in_pass(real_text, stripped_text), reason)
        # proposed anyway, the run again refuses each store that may reach the object
        for pieces, ordinals in (((DMA_NAMED,), {0}), ((ALIAS_STORE,), {0}), ((UNPLACED_STORE,), {0})):
            with self.subTest(pieces=pieces, forced=ordinals):
                real_text, stripped_text = pair(*pieces)
                with mock.patch.object(semantics, "propose_kept", return_value=ordinals):
                    self.refused(lambda: in_pass(real_text, stripped_text),
                                 "a store that may reach the bytes of the kept volatile member store at instruction 5")

    def test_numbered_registers_refuse_as_before(self):
        # the control of DMA_NAMED: the same DMA start with numeric register addresses
        words = (SYMBOL, "67109076", "data_03000942", "67109084", "2147483687")
        piece = ("ldr\tr3, .L3+4", "ldr\tr0, .L3+8", "str\tr0, [r3]", "ldr\tr3, .L3+12", "ldr\tr0, .L3+16",
                 "str\tr0, [r3]")
        real_text = asm("ldr\tr4, .L3", "add\tr4, r4, #60", "ldrb\tr0, [r4]", "mov\tr0, #1", "strb\tr0, [r4]",
                        *piece, "ldrb\tr0, [r4]", "mov\tr0, #2", "strb\tr0, [r4]", "bx\tlr", words=words)
        stripped_text = asm("ldr\tr4, .L3", "add\tr4, r4, #60", *piece, "mov\tr0, #2", "strb\tr0, [r4]", "bx\tlr",
                            words=words)
        self.refused(lambda: in_pass(real_text, stripped_text), "differ in observable behaviour")

    def test_the_placement_bounds(self):
        state = semantics.KeptPass({SYMBOL: 0x03000940, "low": 0x0300093C, "high": 0x0300097E, "last": 0x0300097D,
                                    "ewram": 0x0203FFFC, "iwram": 0x03007FFC, "bad": "0x03000E60"})
        outside = state.outside(SYMBOL, 0x3E)
        for symbol, width, expected in (("low", 4, True), ("low", 5, False),          # ends at the object
                                        ("high", 2, True), ("last", 2, False),         # starts at its end
                                        ("ewram", 4, True), ("ewram", 5, False),       # the end of EWRAM
                                        ("iwram", 4, True), ("iwram", 5, False),       # the end of IWRAM
                                        ("bad", 4, False)):                            # not an address
            with self.subTest(symbol=symbol, width=width):
                self.assertEqual(outside(("sym", symbol), width), expected)
        self.assertEqual(state.placed(semantics.add(("sym", "low"), -4), 4), (0x03000938, 0x0300093C))
        self.assertIsNone(state.placed(("entry", "r5"), 4))
        self.assertFalse(semantics.KeptPass({}).outside(SYMBOL, 0x3E)(("sym", "low"), 4))
        # a map that places the name but not the pinned object proves nothing apart
        self.assertFalse(semantics.KeptPass({"low": 0x0300093C}).outside(SYMBOL, 0x3E)(("sym", "low"), 4))
        for start, size, expected in ((0x03000940, 0x3E, True), (0x02000000, 0x3E, True),
                                      (0x0203FFC2, 0x3E, True), (0x0203FFC4, 0x3E, False),
                                      (0x03007FC2, 0x3E, True), (0x03007FC4, 0x3E, False),
                                      (0x01FFFFFF, 0x3E, False), (0x02FFFFF0, 0x3E, False),
                                      (0x04000000, 0x3E, False), (0x06006800, 0x3E, False)):
            with self.subTest(start=hex(start)):
                self.assertEqual(semantics.KeptPass({SYMBOL: start}).ordinary(SYMBOL, size), expected)
        self.assertFalse(semantics.KeptPass({}).ordinary(SYMBOL, 0x3E))

    def test_only_a_pinned_object_in_ordinary_ram_keeps_a_store(self):
        real_text, stripped_text = pair(OTHER_MEMBER)
        for start, kept in ((0x03000940, True), (0x02000000, True), (0x03007FC2, True), (0x03007FC4, False),
                            (0x04000000, False), (0x06006800, False), (None, False)):
            with self.subTest(start=start):
                objects = {**OBJECTS, SYMBOL: start} if start is not None else \
                    {name: address for name, address in OBJECTS.items() if name != SYMBOL}
                if kept:
                    (result,) = in_pass(real_text, stripped_text, objects=objects)
                    self.assertEqual(part(result, semantics.KeptStores), [4])
                else:
                    self.refused(lambda: in_pass(real_text, stripped_text, objects=objects),
                                 "differ in observable behaviour")


# ------------------------------------------------------------------ BIOS frame arguments

FILL = ("ldr\tr1, .L3+4", "ldr\tr2, .L3+8", "bl\tfunc_08000100")
BIOS_WORDS = (SYMBOL, "data_03003860", "16777472")


def bios_real(*window):
    """the zero spilled to sp+4 across a CpuSet fill of the 8-byte frame, reloaded in the window"""
    return asm("push\t{r4, lr}", "add\tsp, sp, #-8", "mov\tr0, sp", "mov\tr3, #0", "strh\tr3, [r0]",
               "str\tr3, [sp, #4]", *FILL, *window, "add\tsp, sp, #8", "pop\t{r4}", "pop\t{r0}", "bx\tr0",
               words=BIOS_WORDS)


def bios_stripped(*window, at="mov\tr0, sp", size=4):
    return asm("push\t{r4, lr}", f"add\tsp, sp, #-{size}", at, "mov\tr4, #0", "strh\tr4, [r0]", *FILL, *window,
               f"add\tsp, sp, #{size}", "pop\t{r4}", "pop\t{r0}", "bx\tr0", words=BIOS_WORDS)


REAL_WINDOW = ("ldr\tr1, .L3", "add\tr1, r1, #60", "ldrb\tr0, [r1]", "ldr\tr3, [sp, #4]", "strb\tr3, [r1]")
STRIPPED_WINDOW = ("ldr\tr1, .L3", "add\tr1, r1, #60", "strb\tr4, [r1]")
FILL_LOCAL = [frames.Local("fill", 0, 2, ())]
# GBATEK ("BIOS Arithmetic Functions", "BIOS Memory Copy", "BIOS Rotation/Scaling Functions", "BIOS
# Decompression Functions", "BIOS Sound Functions"): the inputs of each BIOS_CALLS entry that are addresses
GBATEK_ADDRESSES = {0x06: (), 0x08: (), 0x0A: (), 0x0B: (0, 1), 0x0C: (0, 1), 0x0E: (0, 1), 0x0F: (0, 1),
                    0x11: (0, 1), 0x12: (0, 1), 0x2A: (0,)}
# the function returns what the call leaves in r0, and the wrapper is declared to return int
INT = "int func_08028C34(void);\nextern int func_08000100(void *, void *, int);\n"


def frame_in(position, size, spill, tail=()):
    """`fill = 0;` (the local at body sp+0) handed to the wrapper in r<position>, the other two of
    r0-r2 from the pool; the real compile (size 8, spill) keeps the zero at sp+4 across the call and
    the stripped one (size 4) does not, so the address is sp-0x10 against sp-0xc"""
    others = [n for n in range(3) if n != position]
    return asm("push\t{r4, lr}", f"add\tsp, sp, #-{size}", f"mov\tr{position}, sp", "mov\tr3, #0",
               f"strh\tr3, [r{position}]", *(("str\tr3, [sp, #4]",) if spill else ()),
               f"ldr\tr{others[0]}, .L3+4", f"ldr\tr{others[1]}, .L3+8", "bl\tfunc_08000100", *tail,
               f"add\tsp, sp, #{size}", "pop\t{r4}", "pop\t{r1}", "bx\tr1", words=BIOS_WORDS)


def rom_interfaces(wrapper=b"\x0b\xdf\x70\x47", indexed=True):
    rom = bytearray(0x110)
    rom[0x100:0x104] = wrapper
    return semantics.RomInterfaces(bytes(rom), [{"rom": "0x08000100", "mode": "thumb"}] if indexed else [])


def with_models(run, real_text, stripped_text, real_locals=FILL_LOCAL, stripped_locals=FILL_LOCAL):
    models = {("real", NAME): frames.model("real", real_text, real_locals),
              ("stripped", NAME): frames.model("stripped", stripped_text, stripped_locals)}
    token = semantics.FRAME_MODELS.set(models)
    try:
        return run()
    finally:
        semantics.FRAME_MODELS.reset(token)


class BiosFrameArgumentTests(unittest.TestCase):
    def refused(self, run, reason):
        with self.assertRaises(semantics.SemanticError) as caught:
            run()
        self.assertIn(reason, str(caught.exception))

    def test_a_bios_fill_temporary_compares_by_its_local(self):
        real_text, stripped_text = bios_real(*REAL_WINDOW), bios_stripped(*STRIPPED_WINDOW)
        # main: the reload of the spill the call crossed is no constant in the window
        self.refused(lambda: plain(real_text, stripped_text, rom_interfaces()), "is a dead load of")
        # escaped-local extents: the window passes, the frame address does not (sp-0x10 against sp-0xc)
        self.refused(lambda: with_models(lambda: plain(real_text, stripped_text, rom_interfaces()), real_text,
                                         stripped_text), "real call func_08000100((sp + 0xfffffff0)")
        (result,) = with_models(lambda: in_pass(real_text, stripped_text, rom_interfaces()), real_text,
                                stripped_text)
        self.assertEqual(part(result, semantics.BiosFrameArguments),
                         ["func_08000100 SWI 0x0b CpuSet at instruction 9: argument 1 fill +0x0"])
        self.assertIsNone(part(result, semantics.KeptStores))
        line = semantics.record(SYMBOL, [result])
        self.assertIn(f"{BIOS}: func_08000100 SWI 0x0b CpuSet at instruction 9: argument 1 fill +0x0 "
                      f"(kept-member-stores-v1, premise: {semantics.KEPT_MEMBER_STORES.bios_premise})", line)
        self.assertNotIn(KEEPS, line)

    def test_only_an_exact_bios_wrapper_compares_by_local(self):
        real_text, stripped_text = bios_real(), bios_stripped()
        (result,) = with_models(lambda: in_pass(real_text, stripped_text, rom_interfaces()), real_text,
                                stripped_text)
        self.assertEqual(len(part(result, semantics.BiosFrameArguments)), 1)
        for interfaces in (None, rom_interfaces(wrapper=b"\x0b\xdf\x00\x00"), rom_interfaces(indexed=False),
                           mock.Mock(wraps=rom_interfaces())):
            with self.subTest(interfaces=interfaces):
                self.refused(lambda: with_models(lambda: in_pass(real_text, stripped_text, interfaces), real_text,
                                                 stripped_text), "differ in observable behaviour")
        # a SWI in the body is no call by name: raw, as before
        swi_real, swi_stripped = (text.replace("bl\tfunc_08000100", "swi\t11") for text in (real_text, stripped_text))
        self.refused(lambda: with_models(lambda: in_pass(swi_real, swi_stripped, rom_interfaces()), swi_real,
                                         swi_stripped), "differ in observable behaviour")

    @staticmethod
    def two(second, size=12):
        """two fills: the first escapes `a` at sp+0 in both (the origin), the second hands an address no
        store has written, so the snapshots agree and only the second call's form tells them apart; r3
        still holds what the first call left when the second is made"""
        return asm("push\t{r4, lr}", f"add\tsp, sp, #-{size}", "mov\tr0, sp", "mov\tr3, #0",
                   "strh\tr3, [r0]", *FILL, f"add\tr0, sp, #{second}", *FILL, f"add\tsp, sp, #{size}",
                   "pop\t{r4}", "pop\t{r0}", "bx\tr0", words=BIOS_WORDS)

    def test_each_part_of_the_local_form_must_agree(self):
        # the wrapper's GBATEK interface (CpuSet reads r0-r2), as _compare_with_bios's retry gives it:
        # without it the second call may read r3 (test_a_register_the_next_call_may_read_holds_the_raw_output)
        two, interfaces = self.two, rom_interfaces().with_bios()
        Local = frames.Local
        same = [Local("a", 0, 2, ()), Local("b", 4, 2, ())]
        for what, real_second, stripped_second, real_locals, stripped_locals, shown in (
                ("start", 4, 8, same, [Local("a", 0, 2, ()), Local("b", 8, 2, ())], "frame-local(0x8,"),
                ("size", 4, 4, same, [Local("a", 0, 2, ()), Local("b", 4, 4, ())], "frame-local(0x4, 0x4,"),
                ("offset", 4, 8, [Local("a", 0, 2, ()), Local("b", 4, 8, ())],
                 [Local("a", 0, 2, ()), Local("b", 4, 8, ())], "frame-local(0x4, 0x8, 0x4, 0x0)")):
            with self.subTest(what=what):
                real_text, stripped_text = two(real_second), two(stripped_second)
                self.refused(lambda: with_models(lambda: in_pass(real_text, stripped_text, interfaces),
                                                 real_text, stripped_text, real_locals, stripped_locals), shown)
        # and the same form on both sides passes
        (result,) = with_models(lambda: in_pass(two(4), two(4, size=16), interfaces), two(4),
                                two(4, size=16), same, same)
        self.assertEqual(len(part(result, semantics.BiosFrameArguments)), 2)

    def test_a_register_the_next_call_may_read_holds_the_raw_output(self):
        # kit#165: r3 holds the first fill's raw output at the second call.  With the wrapper's
        # interface derived from its ROM bytes alone the callee may read r3, so the raw frame address
        # escapes there and the run refuses; _compare_with_bios's retry, under the GBATEK interface
        # (CpuSet reads r0-r2, bios-call-inputs-v1), admits and records that interface too
        same = [frames.Local("a", 0, 2, ()), frames.Local("b", 4, 2, ())]
        real_text, stripped_text = self.two(4), self.two(4, size=16)
        self.refused(lambda: with_models(lambda: in_pass(real_text, stripped_text, rom_interfaces()), real_text,
                                         stripped_text, same, same),
                     "a stack address escapes as clobber(raw-call(0x1, (sp + 0xffffffec)")

        def retried():
            with kept_pass():
                return semantics._compare_with_bios(real_text, stripped_text, PREPROCESSED, SYMBOL, DECLARATION, None,
                                                    rom_interfaces())
        (result,) = with_models(retried, real_text, stripped_text, same, same)
        self.assertEqual(len(part(result, semantics.BiosFrameArguments)), 2)
        line = semantics.record(SYMBOL, [result])
        self.assertIn("BIOS calls by their GBATEK interfaces: func_08000100 SWI 0x0b CpuSet reads {r0, r1, r2}", line)

    def test_a_bios_call_without_a_frame_address_is_not_listed(self):
        def text(*member):
            return asm("push\t{lr}", "ldr\tr0, .L3+4", *FILL, "ldr\tr4, .L3", "add\tr4, r4, #60", *member,
                       "pop\t{r0}", "bx\tr0", words=BIOS_WORDS)
        real_text = text("ldrb\tr0, [r4]", "mov\tr0, #1", "strb\tr0, [r4]", *OTHER_MEMBER[0], "ldrb\tr0, [r4]",
                         "mov\tr0, #2", "strb\tr0, [r4]")
        stripped_text = text(*OTHER_MEMBER[1], "mov\tr0, #2", "strb\tr0, [r4]")
        (result,) = with_models(lambda: in_pass(real_text, stripped_text, rom_interfaces()), real_text,
                                stripped_text, [], [])
        self.assertEqual(part(result, semantics.KeptStores), [9])
        self.assertIsNone(part(result, semantics.BiosFrameArguments))

    def test_the_local_offset_and_alignment_must_agree(self):
        real_text = bios_real()
        wide = [frames.Local("fill", 0, 4, ())]
        # the same bytes stored, but the stripped compile hands the middle of the local
        later = bios_stripped(at="add\tr0, sp, #2")
        self.refused(lambda: with_models(lambda: in_pass(real_text, later, rom_interfaces()), real_text, later,
                                         wide, wide), "frame-local")
        # the same local at the same offset, but two bytes into the word in the stripped compile
        pair_ = [frames.Local("fill", 0, 2, ()), frames.Local("other", 2, 2, ())]
        swapped = [frames.Local("other", 0, 2, ()), frames.Local("fill", 2, 2, ())]
        self.refused(lambda: with_models(lambda: in_pass(real_text, later, rom_interfaces()), real_text, later,
                                         pair_, swapped), "frame-local(0x0, 0x2, 0x0, 0x0)")

    def test_an_unaligned_body_keeps_the_raw_address(self):
        real_text = bios_stripped(size=6)
        stripped_text = bios_stripped(size=2)
        self.refused(lambda: with_models(lambda: in_pass(real_text, stripped_text, rom_interfaces()), real_text,
                                         stripped_text), "real call func_08000100((sp + 0xfffffff2)")

    def test_both_rules_together_as_in_0x08137CC4(self):
        twice = ("ldrb\tr0, [r1]", "strb\tr3, [r1]")
        real_text = bios_real(*REAL_WINDOW, "add\tr2, r1, #1", "ldrb\tr0, [r2]", "strb\tr3, [r2]", *twice)
        stripped_text = bios_stripped(*STRIPPED_WINDOW[:2], "add\tr2, r1, #1", "strb\tr4, [r2]", "strb\tr4, [r1]")
        self.refused(lambda: with_models(lambda: plain(real_text, stripped_text, rom_interfaces()), real_text,
                                         stripped_text), "differ in observable behaviour")
        (result,) = with_models(lambda: in_pass(real_text, stripped_text, rom_interfaces()), real_text,
                                stripped_text)
        self.assertEqual(part(result, semantics.KeptStores), [13])
        self.assertEqual(len(part(result, semantics.BiosFrameArguments)), 1)


    def test_only_a_gbatek_address_input_compares_by_local(self):
        # kit#165: Div's, Sqrt's and ArcTan2's inputs are numbers, and so are CpuSet's control
        # and the affine calls' counts; a frame address there compares raw (sp-0x10 against sp-0xc)
        self.assertEqual(set(GBATEK_ADDRESSES), set(semantics.BIOS_CALLS))
        for number, (call, _) in sorted(semantics.BIOS_CALLS.items()):
            interfaces = rom_interfaces(wrapper=bytes((number, 0xDF, 0x70, 0x47)))
            for position in range(3):
                with self.subTest(call=call, position=position):
                    real_text, stripped_text = frame_in(position, 8, True), frame_in(position, 4, False)

                    def run():
                        return with_models(lambda: in_pass(real_text, stripped_text, interfaces), real_text,
                                           stripped_text)
                    if position in GBATEK_ADDRESSES[number]:
                        (result,) = run()
                        self.assertEqual(part(result, semantics.BiosFrameArguments),
                                         [f"func_08000100 SWI {number:#04x} {call} at instruction 9: argument "
                                          f"{position + 1} fill +0x0"])
                    else:
                        self.refused(run, "real call func_08000100(")

    def test_the_address_inputs_are_gbatek_s_and_the_premise_names_them(self):
        self.assertEqual(semantics.BIOS_ADDRESS_ARGUMENTS,
                         {number: tuple(f"r{n}" for n in inputs) for number, inputs in GBATEK_ADDRESSES.items()
                          if inputs})
        self.assertIn("(r0 and r1 of CpuSet, CpuFastSet, BgAffineSet, ObjAffineSet, LZ77UnCompWram and "
                      "LZ77UnCompVram; r0 of SoundGetJumpList)", semantics.KEPT_MEMBER_STORES.bios_premise)

    def test_a_frame_address_in_a_number_input_lists_nothing(self):
        # the same frame on both sides: Div(&fill) compares raw and equal, and no call is listed
        same = frame_in(0, 8, True)
        interfaces = rom_interfaces(wrapper=b"\x06\xdf\x70\x47")
        (result,) = with_models(lambda: in_pass(same, same, interfaces), same, same)
        self.assertIsNone(part(result, semantics.BiosFrameArguments))

    def test_what_the_call_leaves_in_registers_carries_the_raw_address(self):
        # kit#165: `return Div(&fill, ...)` and `return CpuSet(&fill, ...)`
        # with r0 as the BIOS leaves it (GBATEK: results or garbage in r0, r1 and r3), and r1 too
        for wrapper, tail in ((b"\x06\xdf\x70\x47", ()), (b"\x0b\xdf\x70\x47", ()),
                              (b"\x0b\xdf\x70\x47", ("mov\tr0, r1",))):
            with self.subTest(wrapper=wrapper.hex(), tail=tail):
                real_text, stripped_text = frame_in(0, 8, True, tail), frame_in(0, 4, False, tail)
                interfaces = rom_interfaces(wrapper=wrapper)
                self.refused(lambda: with_models(lambda: in_pass(real_text, stripped_text, interfaces, prototypes=INT),
                                                 real_text, stripped_text), "differ in observable behaviour")
        # the reality check: the same addresses give the same outputs, and the call is listed
        same = frame_in(0, 8, True, ("mov\tr0, r1",))
        (result,) = with_models(lambda: in_pass(same, same, rom_interfaces(), prototypes=INT), same, same)
        self.assertEqual(len(part(result, semantics.BiosFrameArguments)), 1)
        # what it leaves is no pointer: stored to RAM it escapes as no frame address escape() can place
        stored = ("ldr\tr2, .L3+4", "str\tr0, [r2]")
        real_text, stripped_text = frame_in(0, 8, True, stored), frame_in(0, 8, True, stored)
        self.refused(lambda: with_models(lambda: in_pass(real_text, stripped_text, rom_interfaces()), real_text,
                                         stripped_text), "a stack address escapes as")


# ------------------------------------------------------------------ the pass

class PassTests(unittest.TestCase):
    TEXTS = {"real": bios_real(*REAL_WINDOW), "stripped": bios_stripped(*STRIPPED_WINDOW)}
    INFO = frames.debug_info(NAME, locals_=[("variable", "fill", "int", frames.fbreg(0))])

    def debug(self, label):
        return self.TEXTS[label] + self.INFO

    def run_compare(self):
        return plain(self.TEXTS["real"], self.TEXTS["stripped"], rom_interfaces())

    def test_the_pass_admits_and_records_the_escaped_locals(self):
        refusal = semantics.SemanticError("main")
        with self.assertRaises(semantics.SemanticError) as caught:
            extents.retry(refusal, self.TEXTS, self.debug, self.run_compare)
        self.assertIs(caught.exception, refusal)
        self.assertIsNone(semantics.KEPT_PASS.get())
        results, line = extents.kept_retry(refusal, self.TEXTS, self.debug, self.run_compare)
        self.assertIsNone(semantics.KEPT_PASS.get())
        self.assertIsNone(semantics.FRAME_MODELS.get())
        self.assertEqual(len(part(results[0], semantics.BiosFrameArguments)), 1)
        self.assertIn("real `func_08028C34`: fill@+0x0/4; premised consumers: func_08000100 r0 at #8", line)

    def test_the_pass_places_with_the_data_symbol_map(self):
        texts = dict(zip(("real", "stripped"), pair(OTHER_OBJECT)))
        info = frames.debug_info(NAME, locals_=[])
        seen = []

        def compare():
            seen.append(semantics.KEPT_PASS.get().objects)
            return plain(texts["real"], texts["stripped"])
        refusal = semantics.SemanticError("main")
        for objects in (OBJECTS, lambda: OBJECTS):
            with self.subTest(objects=objects):
                results, _ = extents.kept_retry(refusal, texts, lambda label: texts[label] + info, compare,
                                                objects=objects)
                self.assertEqual(part(results[0], semantics.KeptStores), [4])
        self.assertEqual(seen, [OBJECTS, OBJECTS])
        # no map, a map without the pinned object, or the other object placed in I/O: nothing is kept
        for objects in (None, {name: address for name, address in OBJECTS.items() if name != SYMBOL},
                        {**OBJECTS, "data_03000E60": 0x04000000}):
            with self.subTest(objects=objects), self.assertRaises(semantics.SemanticError) as caught:
                extents.kept_retry(refusal, texts, lambda label: texts[label] + info, compare, objects=objects)
            self.assertIs(caught.exception, refusal)
        self.assertIsNone(semantics.KEPT_PASS.get())

    def test_the_pass_keeps_the_original_refusal(self):
        refusal = semantics.SemanticError("main")
        for policy in (extents.POLICY, semantics.KEPT_MEMBER_STORES):
            with self.subTest(policy=policy), mock.patch.object(policy, "enabled", False):
                compare = mock.Mock(side_effect=AssertionError("not reached"))
                with self.assertRaises(semantics.SemanticError) as caught:
                    extents.kept_retry(refusal, self.TEXTS, self.debug, compare)
                self.assertIs(caught.exception, refusal)
                compare.assert_not_called()
        # a pass that needs neither rule is not this pass's to admit
        with self.assertRaises(semantics.SemanticError) as caught:
            extents.kept_retry(refusal, self.TEXTS, self.debug, lambda: [("f", 1, [], [])])
        self.assertIs(caught.exception, refusal)
        # anything unproven keeps the refusal, whatever it raised
        def unavailable(label):
            raise OSError("the -g compile failed")
        for debug in (lambda label: "garbage", unavailable):
            with self.subTest(debug=debug), self.assertRaises(semantics.SemanticError) as caught:
                extents.kept_retry(refusal, self.TEXTS, debug, self.run_compare)
            self.assertIs(caught.exception, refusal)
        self.assertIsNone(semantics.KEPT_PASS.get())

    def test_match_runs_the_pass_last_and_outside_the_cpuset_selectors(self):
        import bios_cpuset_fill_profile
        import inert_spin_profile
        entry = dict(symbol=SYMBOL, declaration=DECLARATION)

        class Runner:
            @contextlib.contextmanager
            def workspace(self):
                yield "w"

            def read_binary(self, path):
                return b""
        refusal = semantics.SemanticError("main's reason")
        admitted = ([("func_08010000", 1, [], [], semantics.KeptStores([3]))], "* escaped line")
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "src").mkdir()
            (root / "src" / "08010000.c").write_text("")
            (root / "baserom.bin").write_bytes(b"\0" * 4)
            order = []

            def refuse(*arguments, **options):
                order.append("retry")
                raise refusal
            identical = mock.Mock(side_effect=lambda *a: order.append("identical"))
            kept = mock.Mock(side_effect=lambda last, *a, **k: order.append(("kept", last)) or admitted)
            patches = [
                mock.patch.object(match.plausibility, "allowlisted_volatile_used", return_value=[entry]),
                mock.patch.object(match, "mapping_snapshot", return_value="{}"),
                mock.patch.object(match, "report_rom_path", return_value=str(root / "baserom.bin")),
                mock.patch.object(match, "function_span", return_value=4),
                mock.patch.object(match, "data_snapshot", return_value='{"%s": "0x03000940"}' % SYMBOL),
                mock.patch.object(inert_spin_profile, "index_snapshot", return_value=""),
                mock.patch.object(bios_cpuset_fill_profile, "ConditionalVolatileInterfaces"),
                mock.patch.object(semantics, "RomInterfaces"),
                mock.patch.object(match, "compile_object", return_value=(b"", b"", {"text": b""})),
                mock.patch.object(semantics, "compare", side_effect=refusal),
                mock.patch.object(extents, "retry", side_effect=refuse),
                mock.patch.object(semantics, "identical_compiles", identical),
                mock.patch.object(extents, "kept_retry", kept),
            ]
            with contextlib.ExitStack() as stack:
                for patch in patches:
                    stack.enter_context(patch)
                records = match.allowlisted_volatile_semantics(root, 0x08010000, runner=Runner())
                self.assertEqual(order, ["retry", "identical", ("kept", refusal)])
                # the pass gets the data symbol map, as the escaped-local retry does
                self.assertEqual(kept.call_args.kwargs["objects"](), {SYMBOL: 0x03000940})
                self.assertIn("kept volatile member stores", records[0])
                self.assertEqual(records[1], "* escaped line")
                for selector in ("bounded-buffer-bios-fill-source-v1",
                                 "bounded-buffer-bios-fill-local-source-semantics-v1"):
                    with self.subTest(selector=selector):
                        order.clear()
                        with self.assertRaises(semantics.SemanticError) as caught:
                            match.allowlisted_volatile_semantics(root, 0x08010000, runner=Runner(),
                                                                 owner_runtime_profile=selector)
                        self.assertIs(caught.exception, refusal)
                        self.assertEqual(order, [])
                # identical-compile-v1 admits first: the pass never runs
                order.clear()
                identical.side_effect = lambda *a: order.append("identical") or semantics.IdenticalResults(["f"])
                records = match.allowlisted_volatile_semantics(root, 0x08010000, runner=Runner())
                self.assertEqual(order, ["retry", "identical"])
                self.assertIn("identical-compile-v1", records[0])


if __name__ == "__main__":
    unittest.main()
