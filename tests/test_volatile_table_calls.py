"""rom-table-call-v1: a call through a constant element of a function table in ROM, resolved to its exact callee in
the loop induction, in a retry around the check's two invocations (volatile_table_calls, volatile_loop_induction,
volatile_semantics._compare_with_tables).

0x0813C0EC calls `g_callbacks_0836D4B8[0]` (`_call_via_r2`) twice in a loop; the table's word 0 is the boot IWRAM
image's clear routine.  Opaque, the first call leaves an r3 named by its byte offset in each compile, and the second
compares it.  Resolved, the clear's pinned bytes show it never touches r3.
"""
import hashlib
import struct
import sys
import types
import unittest
from pathlib import Path
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import match
import call_via_target_profile as call_via
import iwram_image_profile as iwram
import iwram_image_summary_profile as summaries
import volatile_loop_induction as induction
import volatile_semantics as semantics
import volatile_table_calls as tables
# Modules, not their classes: importing a TestCase class would make it run here again.
import test_iwram_image_summary as image_fixture
import test_volatile_limits as limits
import test_volatile_loop_induction as T

CLEAR, FILL, COPY = 0x03005E78, 0x03005EAC, 0x03005EE8
TABLE, OWNER, BASE = image_fixture.TABLE, image_fixture.OWNER, match.ROM_BASE
LEAF = 0x08000300
R0R1, R0R2 = frozenset({"r0", "r1"}), frozenset({"r0", "r2"})
# table words after the image's three: a ROM function (odd), the same even, an address inside it, a mirror of the
# copy, an address inside the clear, the _call_via_r2 thunk, a ROM mirror of the function
EXTRA = (".word leaf + 1\n.word leaf\n.word leaf + 3\n.word 0x0300DEE9\n.word 0x03005E91\n"
         f".word 0x{image_fixture.VIA2 + 1:08X}\n.word leaf + 0x02000001\n")


def halfwords(words):
    return struct.pack(f"<{len(words)}H", *words)


def pointer(name, offset):
    return ("load", 4, semantics.add(("sym", name), offset), ("version", 0))


def counted_runs(call):
    """(interfaces.bios, wrappers, resolve) of each run of the loop induction `call` makes, in order; resolve is
    None outside _compare_with_tables"""
    runs, original = [], induction.LoopInduction._compare

    def counted(self, *rest, wrappers, met):
        state = induction.TABLE_CALLS.get()
        runs.append((bool(getattr(rest[-1], "bios", False)), wrappers, state[0] if state else None))
        return original(self, *rest, wrappers=wrappers, met=met)
    with mock.patch.object(induction.LoopInduction, "_compare", counted):
        call()
    return runs


class ImageInterfaceTests(unittest.TestCase):
    """the register interface of a pinned routine, from its bytes alone"""

    def test_the_clear_and_the_copy(self):
        self.assertEqual(tables.image_interface(image_fixture.CLEAR_BODY, CLEAR), (R0R1, R0R2, frozenset({"r0"})))
        self.assertEqual(tables.image_interface(image_fixture.COPY_BODY, COPY),
                         (frozenset({"r0", "r1", "r2"}), frozenset({"r0", "r3"}), frozenset({"r0"})))

    def test_anything_unexpected_refuses(self):
        words = list(image_fixture.CLEAR_WORDS)
        self.assertEqual((words[0], words[1], words[3], words[6], words[-2], words[-1]),
                         (0xB500, 0x1C02, 0xDD12, 0x2003, 0xBC01, 0x4700))
        for name, index, replacement in (
                ("r12 read", 1, (0x4662,)),            # mov r2, ip
                ("lr read", 1, (0x4672,)),             # mov r2, lr
                ("pc-relative load", 1, (0x4A00,)),    # ldr r2, [pc, #0]
                ("a branch out of the bytes", 3, (0xDD7F,)),
                ("a call", 6, (0xF000, 0xF800)),       # bl over movs r0, #3; ands r0, r2
                ("an unsaved r4", 6, (0x2403,)),       # movs r4, #3
                ("sp moved inside", 6, (0xB081,)),     # sub sp, #4
                ("no push at the entry", 0, (0x2000,)),
                ("r4 saved but not restored", 0, (0xB510,)),
                ("another return register", len(words) - 1, (0x4708,)),     # bx r1
                ("a pop of pc", len(words) - 2, (0xBD00,)),
                ("an SVC inside", 6, (0xDF0B,)),       # svc #0x0B
                ("a CPS inside", 6, (0xB672,)),        # cpsid i, no ARMv4T instruction
                ("a branch into the return past its pop", 3, (0xDD13,)),   # ble to the `bx r0`
                ("a branch back to the entry push", 6, (0xE7F8,))):        # b to the `push {lr}`
            changed = words[:index] + list(replacement) + words[index + len(replacement):]
            with self.subTest(name):
                self.assertEqual(len(changed), len(words))
                self.assertIsNone(tables.image_interface(halfwords(changed), CLEAR))
        self.assertIsNone(tables.image_interface(image_fixture.CLEAR_BODY[:-1], CLEAR))
        # a register move where the entry PUSH should be, with a matching POP before the return
        self.assertIsNone(tables.image_interface(halfwords([0x462C, 0xBC30, 0xBC01, 0x4700]), CLEAR))
        self.assertEqual(tables.image_interface(halfwords([0xB530, 0xBC30, 0xBC01, 0x4700]), CLEAR),
                         (frozenset(), frozenset({"r0"}), frozenset({"r0"})))
        # an argument register saved at the entry and restored before the return: only r4-r7 may be saved
        self.assertIsNone(tables.image_interface(halfwords([0xB508, 0xBC08, 0xBC01, 0x4700]), CLEAR))
        self.assertIsNotNone(tables.image_interface(halfwords([0xB510, 0xBC10, 0xBC01, 0x4700]), CLEAR))
        # push {r4, lr}; b to the `pop {r0}`, past the `pop {r4}` that restores r4
        self.assertIsNone(tables.image_interface(halfwords([0xB510, 0xE000, 0xBC10, 0xBC01, 0x4700]), CLEAR))
        self.assertIsNotNone(tables.image_interface(halfwords([0xB510, 0xE7FF, 0xBC10, 0xBC01, 0x4700]), CLEAR))
        # push {r4, lr} with no `pop {r4}` before the return, or a POP of another register there
        self.assertIsNone(tables.image_interface(halfwords([0xB510, 0x2000, 0xBC01, 0x4700]), CLEAR))
        self.assertIsNone(tables.image_interface(halfwords([0xB510, 0xBC20, 0xBC01, 0x4700]), CLEAR))

    def test_an_unconditional_branch_has_no_fall_through(self):
        # push {lr}; b past `adds r2, r1, #0`; pop {r0}; bx r0: no path reads r1 or writes r2
        self.assertEqual(tables.image_interface(halfwords([0xB500, 0xE000, 0x1C0A, 0xBC01, 0x4700]), CLEAR),
                         (frozenset(), frozenset({"r0"}), frozenset({"r0"})))
        # the same with `beq`: the path that falls through reads r1, and only that path writes r2
        self.assertEqual(tables.image_interface(halfwords([0xB500, 0xD000, 0x1C0A, 0xBC01, 0x4700]), CLEAR),
                         (frozenset({"r1"}), frozenset({"r0"}), frozenset({"r0"})))


@unittest.skipUnless(image_fixture.TOOLS, "ARM binutils required")
class ResolveTests(unittest.TestCase):
    setUp = image_fixture.WalkTests.setUp
    build = image_fixture.WalkTests.build
    rebuild = image_fixture.WalkTests.rebuild

    def built(self):
        self.build(image_fixture.owner("movs r0, #0"), after_table=EXTRA)
        self.assertEqual(self.symbols["leaf"], LEAF)
        return self.interfaces()

    def interfaces(self, rom=None, **symbols):
        return semantics.RomInterfaces(bytes(rom if rom is not None else self.rom), self.entries,
                                       data_symbols=symbols or {"g_cb": TABLE})

    def test_the_clear_routine_only(self):
        interfaces = self.built()
        image = iwram.derived(bytes(self.rom), self.entries)
        clear = tables.resolve(interfaces, pointer("g_cb", 0))
        self.assertEqual((clear.kind, clear.address, clear.interface, clear.returns),
                         ("image", CLEAR, (R0R1, R0R2), frozenset({"r0"})))
        self.assertEqual(clear.detail, f"boot IWRAM image clear routine, ROM source "
                         f"0x{image.source + CLEAR - image.destination:08X}, SHA-256 {summaries.ROUTINES[CLEAR].sha256}")
        self.assertEqual(tables.COVERED, frozenset({"clear"}))
        # the copy's entry, though its bytes are pinned and their interface reads (test_the_clear_and_the_copy):
        # the rule covers the clear only
        self.assertEqual(summaries.ROUTINES[COPY].name, "copy")
        self.assertEqual(call_via.table_word_at(bytes(self.rom), self.entries, TABLE + 4), COPY + 1)
        self.assertIsNone(tables.resolve(interfaces, pointer("g_cb", 4)))
        # the fill has no pinned bytes
        self.assertIsNone(tables.resolve(interfaces, pointer("g_cb", 8)))

    def test_an_indexed_rom_function(self):
        found = tables.resolve(self.built(), pointer("g_cb", 12))
        self.assertEqual((found.kind, found.address, found.callee, found.interface, found.returns),
                         ("rom", LEAF, "func_08000300", (frozenset(), frozenset({"r0"})), frozenset()))

    def test_other_words_stay_opaque(self):
        interfaces = self.built()
        for offset, what in ((16, "an even word"), (20, "inside a function"), (24, "a mirror of the copy"),
                             (28, "inside the clear"), (32, "a call-via thunk"), (36, "a ROM mirror"),
                             (2, "a misaligned slot"),
                             (-4, "before the table")):
            with self.subTest(what):
                self.assertIsNone(tables.resolve(interfaces, pointer("g_cb", offset)))

    def test_only_a_rom_table_mapped_outside_every_function(self):
        self.built()
        for symbols in ({"g_cb": 0x02000000}, {"g_cb": OWNER + 4}, {"g_other": TABLE}, {"g_cb": "0x08020000"}):
            with self.subTest(symbols):
                self.assertIsNone(tables.resolve(self.interfaces(**symbols), pointer("g_cb", 0)))
        # a slot that is not a whole element, even where it lands on an aligned word that resolves
        self.assertIsNone(tables.resolve(self.interfaces(g_cb=TABLE + 10), pointer("g_cb", 2)))
        self.assertEqual(tables.resolve(self.interfaces(g_cb=TABLE + 12), pointer("g_cb", 0)).address, LEAF)
        unmapped = self.interfaces()
        unmapped.data_symbols = None
        self.assertIsNone(tables.resolve(unmapped, pointer("g_cb", 0)))
        self.assertIsNone(tables.resolve(types.SimpleNamespace(rom=bytes(self.rom), functions=self.entries,
                                                               data_symbols={"g_cb": TABLE}), pointer("g_cb", 0)))
        self.assertIsNone(tables.resolve(self.interfaces(), ("load", 2, semantics.add(("sym", "g_cb"), 0), 0)))

    def test_the_image_must_be_derived_and_its_bytes_pinned(self):
        self.built()
        broken = bytearray(self.rom)
        broken[iwram.CPUSET - BASE] ^= 1
        iwram._CACHE.clear()
        self.assertIsNone(tables.resolve(self.interfaces(broken), pointer("g_cb", 0)))
        self.assertEqual(tables.resolve(self.interfaces(broken), pointer("g_cb", 12)).kind, "rom")
        image = iwram.derived(bytes(self.rom), self.entries)
        changed = bytearray(self.rom)
        changed[image.source + CLEAR - image.destination - BASE + 4] ^= 1
        self.assertIsNotNone(iwram.derived(bytes(changed), self.entries))
        self.assertIsNone(tables.resolve(self.interfaces(changed), pointer("g_cb", 0)))
        self.assertEqual(tables.resolve(self.interfaces(changed), pointer("g_cb", 12)).address, LEAF)
        self.assertEqual(tables.resolve(self.interfaces(), pointer("g_cb", 0)).address, CLEAR)

    def test_the_shared_word_reader(self):
        self.built()
        rom = bytes(self.rom)
        self.assertEqual(call_via.rom_word_at(rom, self.entries, TABLE), CLEAR + 1)
        self.assertEqual(call_via.table_word_at(rom, self.entries, TABLE + 4), COPY + 1)
        self.assertEqual(call_via.table_word_at(rom, self.entries, TABLE + 8), FILL + 1)
        self.assertIsNone(call_via.table_word_at(rom, self.entries, TABLE + 12))     # a ROM function
        self.assertIsNone(call_via.table_word_at(rom, self.entries, TABLE + 24))     # a mirror of the copy
        self.assertIsNone(call_via.table_word_at(rom, self.entries, TABLE + 28))     # inside the clear
        self.assertIsNone(call_via.rom_word_at(rom, self.entries, OWNER + 4))       # inside the owner
        self.assertIsNone(call_via.rom_word_at(rom, self.entries, TABLE + 2))
        self.assertIsNone(call_via.table_word_at(rom, self.entries, TABLE, image=lambda: None))
        proof = image_fixture.WalkTests.proof(self)
        for offset in range(0, 40, 4):
            self.assertEqual(call_via.table_word(proof, TABLE + offset),
                             call_via.table_word_at(rom, self.entries, TABLE + offset), offset)
        with mock.patch.object(call_via.TABLES, "enabled", False):
            self.assertIsNone(call_via.table_word(proof, TABLE))


SCALARS = "typedef unsigned char u8;\ntypedef unsigned short u16;\ntypedef unsigned int u32;\n"
PREPROCESSED = (SCALARS + T.PREPROCESSED + "typedef void (*Callback)(void *, u32);\nextern Callback g_cb[];\n"
                "void clear_twice(void *p)\n{\n    g_cb[0](p, 16);\n    g_cb[0](p, 16);\n}\n")
# the qualifier's dead load before the loop: the real compile is longer there, so every call after it lies two bytes
# further on than in the stripped compile
LONGER = ("ldr\tr1, .L3", "add\tr1, r1, #@P@", ("real", "ldrb\tr2, [r1]"), "mov\tr2, #1", "strb\tr2, [r1]")
TABLE_CALL = ("ldr\tr2, .L3+4", "ldr\tr2, [r2]", "mov\tr0, r6", "mov\tr1, #16", "bl\t_call_via_r2")
TWICE = T.FRAME + LONGER + T.loop(*TABLE_CALL, *TABLE_CALL, start="r5") + T.END
# a pinned store in the loop whose dead read-modify-write load is in r3, which only the calls after it cross
DEAD = T.FRAME + LONGER + T.loop("ldr\tr1, .L3", "add\tr1, r1, #@P@", ("real", "ldrb\tr3, [r1]"), "mov\tr2, #1",
                                 "strb\tr2, [r1]", *TABLE_CALL, *TABLE_CALL, start="r5") + T.END
ONCE = T.FRAME + T.loop(*TABLE_CALL, start="r5") + T.MEMBER + T.END


def compiles(body):
    return tuple(text.replace(f".word\t{T.SYMBOL}\n", f".word\t{T.SYMBOL}\n\t.word\tg_cb\n")
                 for text in T.compiles(body))


@unittest.skipUnless(image_fixture.TOOLS, "ARM binutils required")
class CheckTests(unittest.TestCase):
    setUp = image_fixture.WalkTests.setUp
    build = image_fixture.WalkTests.build
    rebuild = image_fixture.WalkTests.rebuild
    interfaces = ResolveTests.interfaces

    def compare(self, body, interfaces=None):
        if not hasattr(self, "rom"):
            self.build(image_fixture.owner("movs r0, #0"), after_table=EXTRA)
        real, stripped, perturbed = compiles(body)
        return semantics.compare(real, stripped, PREPROCESSED, T.SYMBOL, T.DECLARATION, perturbed,
                                 interfaces or self.interfaces())

    def refused(self, body, interfaces=None):
        with self.assertRaises(semantics.SemanticError) as caught:
            self.compare(body, interfaces)
        return str(caught.exception)

    def test_the_second_call_no_longer_compares_a_register_the_clear_never_touches(self):
        (result,) = self.compare(TWICE)
        text = semantics.record(T.SYMBOL, [result], perturbed=True)
        image = iwram.derived(bytes(self.rom), self.entries)
        source = image.source + CLEAR - image.destination
        self.assertIn(
            f"ROM-table calls: g_cb[0] at instructions [12, 17] -> 0x{CLEAR:08X} (boot IWRAM image clear routine, "
            f"ROM source 0x{source:08X}, SHA-256 {summaries.ROUTINES[CLEAR].sha256}) ({tables.NAME}; "
            f"{iwram.POLICY_NAME}, premise: {iwram.PREMISE}; callee premise for the boot IWRAM image clear routine "
            f"0x{CLEAR:08X} at instructions [12, 17]: {tables.IMAGE_CALLEE_PREMISE})", text)
        self.assertIn(f"({induction.NAME}, premise: {induction.PREMISE})", text)

    def test_without_the_rule_the_call_site_difference_refuses(self):
        with mock.patch.object(induction.POLICY, "rom_table_calls", False):
            first = self.refused(TWICE)
        self.assertIn("relational loop induction (kit#137): ", first)
        # a table the ROM does not fix keeps that refusal, word for word
        self.assertEqual(self.refused(TWICE, self.interfaces(g_cb=0x02000000)), first)
        self.assertEqual(self.refused(TWICE, self.interfaces(g_cb=TABLE + 8)), first)     # the fill: not pinned
        # the copy: pinned, but not a routine the rule covers; its entry keeps the call opaque
        self.assertEqual(self.refused(TWICE, self.interfaces(g_cb=TABLE + 4)), first)
        unmapped = self.interfaces()
        unmapped.data_symbols = None
        self.assertEqual(self.refused(TWICE, unmapped), first)

    def test_a_dead_load_crosses_the_resolved_call_on_its_interface(self):
        (result,) = self.compare(DEAD)
        text = semantics.record(T.SYMBOL, [result], perturbed=True)
        self.assertIn(f"callee interfaces from ROM: boot IWRAM image clear routine 0x{CLEAR:08X} reads {{r0, r1}} "
                      "writes {r0, r2}", text)
        self.assertIn("ROM-table calls: g_cb[0] at instructions [17, 22]", text)

    def test_a_unit_admitted_without_it_keeps_its_record(self):
        (result,) = self.compare(ONCE)
        self.assertNotIn("ROM-table calls", semantics.record(T.SYMBOL, [result], perturbed=True))

    def test_only_after_the_plain_comparison_refused(self):
        # (interfaces.bios, wrappers, resolve) per induction run; no BIOS wrapper here, so no bios retry
        self.assertEqual(counted_runs(lambda: self.compare(TWICE)), [(False, False, False), (False, False, True)])
        self.assertEqual(counted_runs(lambda: self.compare(ONCE)), [(False, False, False)])
        # a refusal that met no call the ROM fixes (the fill has no pinned bytes) is not run again
        self.assertEqual(counted_runs(lambda: self.refused(TWICE, self.interfaces(g_cb=TABLE + 8))),
                         [(False, False, False)])
        self.assertIsNone(induction.TABLE_CALLS.get())

    def test_a_second_refusal_keeps_the_first(self):
        # a value set apart after the calls and handed to a callee the ROM does not index: the retry, past the
        # table calls, refuses there; the check's message is the first refusal's
        body = T.FRAME + LONGER + T.loop(*TABLE_CALL, *TABLE_CALL, ("real", "mov\tr7, #5"),
                                         ("stripped", "mov\tr7, #6"), "mov\tr0, r7", "bl\tfunc_0802A2C0",
                                         start="r5") + T.END
        with mock.patch.object(induction.POLICY, "rom_table_calls", False):
            first = self.refused(body)
        real, stripped, perturbed = compiles(body)
        token = induction.TABLE_CALLS.set((True, None))
        try:
            with self.assertRaises(semantics.SemanticError) as caught:
                semantics._compare_with_bios(real, stripped, PREPROCESSED, T.SYMBOL, T.DECLARATION, perturbed,
                                             self.interfaces())
        finally:
            induction.TABLE_CALLS.reset(token)
        self.assertNotEqual(str(caught.exception), first)
        self.assertEqual(self.refused(body), first)


# an unindexed word of the synthetic ROM after its functions: a table of one callee (LayeringTests)
SYNTHETIC_TABLE = 0x080002C0
# push {lr}; bl func_08000274 (SWI 0x0F ObjAffineSet); pop {r0}; bx r0: a ROM callee that calls a BIOS wrapper
WRAPPED = (0x08000290, [0xB500, ("bl", 0x08000274), 0xBC01, 0x4700])
CALLBACK = (SCALARS + limits.BIOS_PREPROCESSED + "typedef void (*Callback)(u32);\nextern Callback g_cb[];\n"
            "void use_cb(u32 v)\n{\n    g_cb[0](v);\n}\n")
WRAPPER_CALL = ("mov\tr2, #0", "mov\tr3, #0", "mov\tr0, r6", "mov\tr1, r7", "bl\tfunc_08000270")
CALLBACK_CALL = ("ldr\tr2, .L3+4", "ldr\tr2, [r2]", "mov\tr0, r6", "bl\t_call_via_r2")
# the LZ77 wrapper's r1-r3, named by its call site, reach the opaque table call's compared registers: kit main admits
# it in bios-call-inputs-v1's retry, with the wrapper rule
BESIDE = T.FRAME + LONGER + T.loop(*WRAPPER_CALL, *CALLBACK_CALL, start="r5") + T.END
# the wrapper's r3 stored after the table call: only the wrapper rule and the table rule together keep it equal
STORED = T.FRAME + LONGER + T.loop(*WRAPPER_CALL, *CALLBACK_CALL, "str\tr3, [r6, #4]", start="r5") + T.END


def synthetic(callee=0x08000240):
    """the synthetic ROM of the BIOS wrapper tests with SYNTHETIC_TABLE holding `callee` + 1, mapped as g_cb"""
    import synthetic_thumb_rom
    image, rows = synthetic_thumb_rom.image(T.CALLEES + limits.WRAPPERS + (WRAPPED,), 0x300)
    rom = bytearray(image)
    struct.pack_into("<I", rom, SYNTHETIC_TABLE - BASE, callee + 1)
    return semantics.RomInterfaces(bytes(rom), rows, data_symbols={"g_cb": SYNTHETIC_TABLE})


class LayeringTests(unittest.TestCase):
    """the retry's place: around the plain comparison and bios-call-inputs-v1's retry (with the BIOS wrapper rule
    inside it), so a unit either admits keeps its record, and both run again, in that order, with the table calls
    resolved"""

    def check(self, body, rule=True, callee=0x08000240):
        real, stripped, perturbed = compiles(body)
        with mock.patch.object(induction.POLICY, "rom_table_calls", rule):
            (result,) = semantics.compare(real, stripped, CALLBACK, T.SYMBOL, T.DECLARATION, perturbed,
                                          synthetic(callee))
        return semantics.record(T.SYMBOL, [result], perturbed=True)

    def refused(self, body, rule=True):
        with self.assertRaises(semantics.SemanticError) as caught:
            self.check(body, rule)
        return str(caught.exception)

    def test_a_unit_the_bios_retry_admits_keeps_its_record(self):
        text = self.check(BESIDE)
        self.assertEqual(text, self.check(BESIDE, rule=False))
        self.assertIn(f"BIOS calls by their GBATEK interfaces: func_08000270 SWI 0x11 LZ77UnCompWram reads "
                      f"{{r0, r1}} ({semantics.BIOS_NAME}", text)
        self.assertIn(f"BIOS wrappers returning through lr: func_08000270 (SWI 0x11 LZ77UnCompWram) "
                      f"({induction.WRAPPER_NAME}", text)
        self.assertNotIn(tables.NAME, text)

    def test_noting_a_table_call_leaves_the_bios_record_alone(self):
        # the table's callee calls another BIOS wrapper; noting the call looks the callee up, which must not add
        # that wrapper to the record of a pass the call took no part in
        text = self.check(BESIDE, callee=WRAPPED[0])
        self.assertEqual(text, self.check(BESIDE, rule=False, callee=WRAPPED[0]))
        self.assertNotIn("func_08000274", text)
        self.assertNotIn(tables.NAME, text)

    def test_the_wrapper_rule_and_the_table_rule_together(self):
        text = self.check(STORED)
        self.assertIn(f"ROM-table calls: g_cb[0] at instructions [16] -> 0x08000240 (func_08000240) ({tables.NAME})",
                      text)
        self.assertIn(f"({semantics.BIOS_NAME}, premise: {semantics.BIOS_PREMISE})", text)
        self.assertIn(f"({induction.WRAPPER_NAME}, premise: {induction.WRAPPER_PREMISE})", text)
        self.assertIn("relational loop induction (kit#137)", self.refused(STORED, rule=False))

    def test_the_order_of_the_passes(self):
        # (interfaces.bios, wrappers, resolve): the plain comparison, bios-call-inputs-v1's retry and its wrapper
        # pass, all with the table call opaque; only then the same three with it resolved
        self.assertEqual(counted_runs(lambda: self.check(BESIDE)),
                         [(False, False, False), (True, False, False), (True, True, False)])
        self.assertEqual(counted_runs(lambda: self.check(STORED)),
                         [(False, False, False), (True, False, False), (True, True, False),
                          (False, False, True), (True, False, True), (True, True, True)])


class OrderTests(unittest.TestCase):
    """match.py: the check (volatile_semantics.compare, which holds the table retry), then the escaped-local
    retry, then identical-compile-v1"""

    def test_an_admission_in_the_retry_must_name_a_resolved_call(self):
        refusal = semantics.SemanticError("the first refusal")
        resolved = ("func_08028C34", 1, [], [], induction.Loops([], tables={("g_cb[0]", "target"): {3}}))
        for second, admitted in ((("func_08028C34", 1, [], [], induction.Loops([])), False), (resolved, True)):
            def invocations(*arguments):
                state = induction.TABLE_CALLS.get()
                if not state[0]:
                    state[1].add("a resolvable table call")
                    raise refusal
                return [second]
            with self.subTest(admitted=admitted), \
                    mock.patch.object(semantics, "_compare_with_bios", side_effect=invocations):
                if admitted:
                    self.assertEqual(semantics.compare("", "", "", T.SYMBOL, T.DECLARATION, "", None), [second])
                else:
                    with self.assertRaises(semantics.SemanticError) as caught:
                        semantics.compare("", "", "", T.SYMBOL, T.DECLARATION, "", None)
                    self.assertIs(caught.exception, refusal)

    def test_before_the_escaped_local_retry_and_identical_compiles(self):
        import contextlib
        import tempfile
        import escaped_local_extents
        entry = dict(symbol=T.SYMBOL, declaration=T.DECLARATION)
        refusal, order = semantics.SemanticError("the first refusal"), []

        class Runner:
            @contextlib.contextmanager
            def workspace(self):
                yield "w"

            def read_binary(self, path):
                return b""

        def invocations(*arguments):
            # both invocations of the check (_compare_with_bios); the opaque one meets a resolvable table call
            state = induction.TABLE_CALLS.get()
            order.append("outside" if state is None else "resolved" if state[0] else "opaque")
            if state is not None and not state[0]:
                state[1].add("a resolvable table call")
            raise refusal

        def escaped(*arguments, **options):
            order.append("escaped-local retry")
            raise refusal

        def identical(*arguments):
            order.append("identical-compile-v1")
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "src").mkdir()
            (root / "src" / "08010000.c").write_text("")
            (root / "baserom.bin").write_bytes(b"\0" * 4)
            patches = (
                mock.patch.object(match.plausibility, "allowlisted_volatile_used", return_value=[entry]),
                mock.patch.object(match, "mapping_snapshot", return_value="[]"),
                mock.patch.object(match, "report_rom_path", return_value=str(root / "baserom.bin")),
                mock.patch.object(match, "data_snapshot", return_value=""),
                mock.patch.object(match, "compile_object", return_value=(b"", b"", {"text": b""})),
                mock.patch.object(semantics, "_compare_with_bios", side_effect=invocations),
                mock.patch.object(escaped_local_extents, "retry", side_effect=escaped),
                mock.patch.object(semantics, "identical_compiles", side_effect=identical))
            for rule, expected in ((True, ["opaque", "resolved", "escaped-local retry", "identical-compile-v1"]),
                                   (False, ["outside", "escaped-local retry", "identical-compile-v1"])):
                order.clear()
                with self.subTest(rule=rule), contextlib.ExitStack() as stack:
                    for patch in patches + (mock.patch.object(induction.POLICY, "rom_table_calls", rule),):
                        stack.enter_context(patch)
                    with self.assertRaises(semantics.SemanticError) as caught:
                        match.allowlisted_volatile_semantics(root, 0x08010000, runner=Runner())
                    self.assertIs(caught.exception, refusal)
                    self.assertEqual(order, expected)


class FallbackTests(unittest.TestCase):
    """the arms that leave a call opaque without a derivable ROM"""

    def test_a_rom_function_without_an_index_row_interface_or_return_form(self):
        interfaces = types.SimpleNamespace(rom=b"", functions=[])
        with mock.patch.object(call_via, "entry", side_effect=ValueError("bad row")):
            self.assertIsNone(tables.rom_target(interfaces, LEAF + 1))
        interfaces = mock.Mock(rom=b"", functions=[], return_value=None)
        with mock.patch.object(call_via, "entry", return_value=LEAF):
            self.assertIsNone(tables.rom_target(interfaces, LEAF + 1))          # no ROM interface
            interfaces.return_value = (frozenset(), frozenset({"r0"}))
            with mock.patch.object(induction, "popped_return_registers", return_value=None):
                self.assertIsNone(tables.rom_target(interfaces, LEAF + 1))      # no return form
            with mock.patch.object(induction, "popped_return_registers", return_value=frozenset()):
                found = tables.rom_target(interfaces, LEAF + 1)
                self.assertEqual((found.kind, found.callee, found.returns), ("rom", "func_08000300", frozenset()))
                self.assertIsNone(tables.rom_target(interfaces, LEAF + 3))      # not the row's own entry

    def test_a_pointer_that_is_not_a_word_load(self):
        context = induction.Context("f", {"real": ""}, "s", {}, induction.POLICY)
        self.assertIsNone(context.table_target(("arg", 1), None))
        self.assertIsNone(tables.pointer_slot(("load", 4, ("arg", 1), 0)))
        self.assertEqual(tables.pointer_slot(pointer("g_cb", 8)), ("g_cb", 8))

    def test_the_record_states_the_image_premise_only_for_an_image_routine(self):
        rom = tables.Target("rom", LEAF, "func_08000300", (frozenset(), frozenset({"r0"})), (), "func_08000300")
        image = tables.Target("image", CLEAR, "boot IWRAM image clear routine 0x03005E78", (R0R1, R0R2), {"r0"},
                              "clear detail")
        self.assertEqual(tables.describe({("g_a[1]", rom): {7, 3}}),
                         f"ROM-table calls: g_a[1] at instructions [3, 7] -> 0x{LEAF:08X} (func_08000300) "
                         f"({tables.NAME})")
        text = tables.describe({("g_b[0]", image): {9}, ("g_a[1]", rom): {3}})
        self.assertTrue(text.startswith(f"ROM-table calls: g_a[1] at instructions [3] -> 0x{LEAF:08X} (func_08000300); "
                                        f"g_b[0] at instructions [9] -> 0x{CLEAR:08X} (clear detail) ({tables.NAME}; "
                                        f"{iwram.POLICY_NAME}, premise: {iwram.PREMISE}; callee premise for the "
                                        "boot IWRAM image clear routine 0x03005E78 at instructions [9]: "), text)
        self.assertEqual(text.count("callee premise for the"), 1)


class HookTests(unittest.TestCase):
    """InductionExecutor.table_call on its own"""
    TARGET = tables.Target("image", CLEAR, "clear", (R0R1, R0R2), {"r0"}, "detail")

    def executor(self, resolve, found=TARGET):
        executor = object.__new__(induction.InductionExecutor)
        executor.label, executor.name, executor.interfaces = "real", "func_08028C34", None
        executor.context = types.SimpleNamespace(table_calls=resolve, tables_met=None if resolve else set(),
                                                 table_target=lambda pointer, interfaces: found)
        return executor

    def test_the_retry_resolves(self):
        executor, record = self.executor(True), types.SimpleNamespace()
        self.assertEqual(executor.table_call(("via", pointer("g_cb", 0)), 2, record, "bl"), (R0R1, R0R2))
        self.assertIs(record.table_call, self.TARGET)

    def test_a_wider_prototype_refuses(self):
        with self.assertRaisesRegex(semantics.SemanticError, "the 3-argument prototype of the called table names "
                                    "a register clear does not read"):
            self.executor(True).table_call(("via", pointer("g_cb", 0)), 3, types.SimpleNamespace(), "bl")

    def test_earlier_passes_only_note_a_call_the_prototype_agrees_with(self):
        executor, record = self.executor(False), types.SimpleNamespace()
        self.assertIsNone(executor.table_call(("via", pointer("g_cb", 0)), 3, record, "bl"))
        self.assertEqual(executor.context.tables_met, set())
        self.assertIsNone(executor.table_call(("via", pointer("g_cb", 0)), 2, record, "bl"))
        self.assertEqual(executor.context.tables_met, {self.TARGET})
        self.assertFalse(hasattr(record, "table_call"))
        self.assertIsNone(self.executor(False, None).table_call(("via", pointer("g_cb", 0)), 2, record, "bl"))

    def test_outside_the_policy_nothing_is_looked_up(self):
        executor = self.executor(False)
        executor.context.tables_met = None
        executor.context.table_target = None        # would raise if called
        self.assertIsNone(executor.table_call(("via", pointer("g_cb", 0)), 2, types.SimpleNamespace(), "bl"))

    def test_the_plain_executor_keeps_the_callee_opaque(self):
        self.assertIsNone(object.__new__(semantics.Executor).table_call(("via", pointer("g_cb", 0)), 2, None, "bl"))

    def test_the_switch_is_on_the_policy(self):
        self.assertIs(induction.LoopInduction.rom_table_calls, True)


if __name__ == "__main__":
    unittest.main()
