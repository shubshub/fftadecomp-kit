"""identical-compile-v1: a unit the volatile rules refuse is admitted when the qualifier changed nothing in it.

The rule runs only after every other route of the semantic check has refused, and never under the CpuSet
selectors.  It needs the real and stripped compiles to be the same text, the source to reach the object only
as `symbol.member` (plausible's member and whole-object passes with nothing admitted, and unnamed_routes'
list of what is allowed, each refusing on its own), and no write to a volatile member, directly or through a
GNU C lvalue.  The compiled tests issue a 0813D518-shaped source (kit#585's fixture: a scroll member read
inside a loop and carried across its back edge, which the induction refuses) through match.py, replay its
report, and check that a write to a volatile member, even an all-ones `|=`, changes the compile (the write
guard is defence in depth over the identity).
"""
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "tests"))
import plausible
import volatile_semantics as semantics
import test_volatile_loop_induction as T
import test_volatile_rules_issuance as issuance
import test_data_buffer_calls as calls

SYMBOL, DECLARATION = T.SYMBOL, T.DECLARATION

# a pinned read kept across the back edge of a loop with an unknown count: the plain explorer meets its
# bound, and the induction refuses the object value at the back edge (0813D518's refusal)
CARRIED = T.FRAME + ("mov\tr5, #0",) + T.loop("ldr\tr1, .L3", "add\tr1, r1, #@P@", "ldrb\tr2, [r1]",
                                              "cmp\tr2, #0", "beq\t.L20", "mov\tr5, r2", ".L20:",
                                              "mov\tr0, r5", "bl\tfunc_0802A2C0") + T.END
SOURCE = "void func_08028C34(void)\n{\n    x = " + SYMBOL + ".unknown_3C;\n}\n"


def pair(body=CARRIED):
    real, stripped, perturbed = T.compiles(body)
    return real, stripped, perturbed


# where the object is linked, and the first address past it (DECLARATION's 0x3E bytes)
ADDRESS, PAST = 0x03000940, 0x0300097E


def admitted(source=SOURCE, real=None, stripped=None, address=ADDRESS):
    if real is None:
        real, stripped, _ = pair()
    return semantics.identical_compiles(real, stripped, T.PREPROCESSED + source, SYMBOL, DECLARATION, address)


class IdenticalCompileTests(unittest.TestCase):
    def test_the_rules_refuse_the_carried_read(self):
        # the premise of every test below: kit main refuses this unit
        real, stripped, perturbed = pair()
        self.assertEqual(real, stripped)
        with self.assertRaises(semantics.SemanticError) as caught:
            semantics.compare(real, stripped, T.PREPROCESSED, SYMBOL, DECLARATION, perturbed)
        self.assertIn("holds an address, an object value or a poisoned value at the back edge", str(caught.exception))

    def test_identical_compiles_are_admitted_with_their_record(self):
        results = admitted()
        self.assertIsInstance(results, semantics.IdenticalResults)
        self.assertEqual(list(results), ["func_08028C34"])
        self.assertEqual(semantics.record(SYMBOL, results, perturbed=True),
                         f"* allowlisted volatile semantics: `{SYMBOL}` stripped of volatile compiles to identical code "
                         f"(identical-compile-v1): `func_08028C34` the same instruction for instruction and pool "
                         "word for pool word, the source writes no volatile member and names the object only by "
                         "its members, so the qualifier changed no access")

    def test_one_instruction_apart_is_not_identical(self):
        real, stripped, _ = pair(CARRIED[:1] + (("real", "mov\tr6, r6"),) + CARRIED[1:])
        self.assertNotEqual(real, stripped)
        self.assertIsNone(admitted(real=real, stripped=stripped))
        # an operand
        real, stripped, _ = pair(CARRIED[:1] + (("real", "mov\tr6, #1"), ("stripped", "mov\tr6, #2")) + CARRIED[1:])
        self.assertIsNone(admitted(real=real, stripped=stripped))

    def test_a_pool_word_apart_is_not_identical(self):
        real, stripped, _ = pair()
        self.assertIsNone(admitted(real=real, stripped=stripped.replace(f".word\t{SYMBOL}", f".word\t{SYMBOL}+4")))

    def test_text_outside_the_functions_apart_is_not_identical(self):
        real, stripped, _ = pair()
        self.assertIsNone(admitted(real=real, stripped=stripped + "\t.comm\tdata_02000000,4,4\n"))

    def test_another_function_set_is_not_identical(self):
        real, stripped, _ = pair()
        other = T.assembly("bx\tlr", name="func_08028D00")
        self.assertIsNone(admitted(real=real + other, stripped=stripped))
        self.assertIsNone(admitted(real=real + other, stripped=stripped + other.replace("bx\tlr", "mov\tpc, lr")))
        self.assertEqual(list(admitted(real=real + other, stripped=stripped + other)),
                         ["func_08028C34", "func_08028D00"])

    def test_a_label_apart_is_not_identical(self):
        # the same instructions with the branch target one instruction later: another program
        real, stripped, _ = pair()
        moved = stripped.replace(".L20:\n\tmov\tr0, r5\n", "\tmov\tr0, r5\n.L20:\n")
        self.assertNotEqual(moved, stripped)
        self.assertIsNone(admitted(real=real, stripped=moved))

    def test_a_comment_apart_is_not_identical(self):
        # the compiles are compared as text: what the parser drops (comments, directives) counts too
        real, stripped, _ = pair()
        noted = stripped.replace("\tbx\tr0\n", "\tbx\tr0\t@ return\n", 1)
        self.assertNotEqual(noted, stripped)
        self.assertEqual(semantics.parse_assembly(noted)[0], semantics.parse_assembly(stripped)[0])
        self.assertIsNone(admitted(real=real, stripped=noted))

    def test_a_unit_without_functions_is_not_admitted(self):
        empty = "\t.code\t16\n.text\n"
        self.assertIsNone(admitted(real=empty, stripped=empty))

    def test_an_unparsable_compile_is_not_admitted(self):
        # ARM-mode code, which parse_assembly refuses: identical, but not readable
        real, stripped, _ = pair()
        arm = real.replace("\t.code\t16", "\t.code\t32")
        self.assertNotEqual(arm, real)
        with self.assertRaises(semantics.SemanticError):
            semantics.parse_assembly(arm)
        self.assertIsNone(admitted(real=arm, stripped=arm))

    def test_numbers_inside_the_object(self):
        # an address written as a number names no symbol, so no rule of the check follows it
        self.assertEqual(semantics.members(DECLARATION)[1], PAST - ADDRESS)
        for number in (hex(ADDRESS), hex(PAST - 1), hex(ADDRESS + 0x3C).upper().replace("X", "x") + "u",
                       str(ADDRESS + 0x3C), str(ADDRESS + 0x3D) + "UL"):
            with self.subTest(number=number):
                source = ("void func_08028C34(int v)\n{\n    *(unsigned char *)" + number + " = v;\n    x = " +
                          SYMBOL + ".unknown_3C;\n}\n")
                self.assertIsNone(admitted(source))
                (found,) = semantics.numbered_addresses(source, "", ADDRESS, PAST - ADDRESS)
                self.assertEqual(found, "literal " + number)
        for number in (hex(ADDRESS - 1), hex(PAST), "0"):
            with self.subTest(number=number):
                source = ("void func_08028C34(int v)\n{\n    *(unsigned char *)" + number + " = v;\n    x = " +
                          SYMBOL + ".unknown_3C;\n}\n")
                self.assertIsNotNone(admitted(source))

    def test_words_inside_the_object(self):
        # agbcc folds `0x03000900 + 0x7C` into one literal word: the compile shows what the source hides
        real, stripped, _ = pair()
        for word, inside in (("0x0300097c", True), (str(ADDRESS), True), ("-1", False), (str(PAST), False),
                             ("0x0300093f", False), (f"{SYMBOL}+4", False)):
            with self.subTest(word=word):
                worded = real.replace(f".L3:\n\t.word\t{SYMBOL}\n", f".L3:\n\t.word\t{SYMBOL}\n\t.word\t{word}\n")
                self.assertNotEqual(worded, real)
                self.assertEqual(admitted(real=worded, stripped=worded) is None, inside)
                self.assertEqual(bool(semantics.numbered_addresses("", worded, ADDRESS, PAST - ADDRESS)), inside)

    def test_an_unplaced_object_is_not_admitted(self):
        self.assertIsNone(admitted(address=None))

    def test_the_switch_keeps_the_refusal(self):
        with mock.patch.object(semantics.IDENTICAL_COMPILES, "enabled", False):
            self.assertIsNone(admitted())


class SourceRuleTests(unittest.TestCase):
    """what the source may do with the object: every use by member name, no volatile member written"""

    def check(self, statement):
        return admitted("void func_08028C34(int i, unsigned char *p)\n{\n    " + statement + "\n}\n")

    def test_reads_and_ordinary_member_writes(self):
        for statement in (f"x = {SYMBOL}.unknown_3C;",
                          f"if ({SYMBOL}.unknown_3C == 1) x = 2;",
                          f"if ({SYMBOL}.unknown_3C <= 4 && {SYMBOL}.unknown_3D != 0) x = 2;",
                          f"x = {SYMBOL}.unknown_3C >= 2;",
                          f"x = ({SYMBOL}.unknown_3C) + 1;",
                          f"x = {SYMBOL}.unknown_3D & 3;",
                          f"{SYMBOL}.display = 1;",
                          f"{SYMBOL}.display |= 0x40;",
                          f"{SYMBOL}.display++;",
                          f"--{SYMBOL}.display;",
                          f"{SYMBOL}.unknown_02[3] = 1;",
                          f"x = {SYMBOL}.unknown_02[0x39];",
                          f"p[{SYMBOL}.unknown_3C] = 0;"):
            with self.subTest(statement=statement):
                self.assertIsNotNone(self.check(statement))

    def test_writes_to_a_volatile_member(self):
        for statement in (f"{SYMBOL}.unknown_3C = 0xff;",
                          f"{SYMBOL}.unknown_3C = 1;",
                          f"{SYMBOL}.unknown_3D |= 1;",
                          f"{SYMBOL}.unknown_3D &= ~1;",
                          f"{SYMBOL}.unknown_3C += 2;",
                          f"{SYMBOL}.unknown_3C <<= 1;",
                          f"{SYMBOL}.unknown_3C >>= 1;",
                          f"{SYMBOL}.unknown_3C ^= 1;",
                          f"{SYMBOL}.unknown_3C -= 1;",
                          f"{SYMBOL}.unknown_3C *= 3;",
                          f"{SYMBOL}.unknown_3C /= 3;",
                          f"{SYMBOL}.unknown_3C %= 3;",
                          f"{SYMBOL}.unknown_3C++;",
                          f"{SYMBOL}.unknown_3D--;",
                          f"++{SYMBOL}.unknown_3C;",
                          f"--{SYMBOL}.unknown_3D;",
                          f"({SYMBOL}.unknown_3C) = 1;",
                          f"(({SYMBOL}.unknown_3C))++;",
                          f"++(({SYMBOL}.unknown_3C));",
                          f"x = ({SYMBOL}.unknown_3C = 1);",
                          f"x = {SYMBOL}.display; {SYMBOL}.unknown_3C = x;"):
            with self.subTest(statement=statement):
                self.assertIsNone(self.check(statement))
                self.assertTrue(semantics.pinned_member_writes(statement, SYMBOL, DECLARATION))

    def test_routes_to_a_pinned_byte_without_its_name(self):
        for statement in (f"x = {SYMBOL}.unknown_02[0x3A];",          # out of bounds: unknown_3C
                          f"{SYMBOL}.unknown_02[0x3A] = 0xff;",
                          f"x = {SYMBOL}.unknown_02[i];",             # a variable index
                          f"{SYMBOL}.unknown_02[i] = 1;",
                          f"p = &{SYMBOL}.display;",                  # an address
                          f"p = (unsigned char *)&{SYMBOL};",
                          f"func_0802A2C0((int)&{SYMBOL});",
                          f"x = sizeof {SYMBOL};",                    # a whole-object use
                          f"x = {SYMBOL};"):
            with self.subTest(statement=statement):
                self.assertIsNone(self.check(statement))

    def test_words_before_the_object(self):
        # review round 1: `&` past a GNU keyword kept the lvalue and passed member_provenance;
        # unnamed_routes admits only an operator or keyword it lists, so every other word refuses
        for statement in (f"p = &__real__ {SYMBOL}.display;",
                          f"p = &__real {SYMBOL}.display;",
                          f"p = &__imag__ {SYMBOL}.display;",
                          f"p = &__extension__ {SYMBOL}.display;",
                          f"p = &(__real__ ({SYMBOL}.display));",
                          f"x = __real__ {SYMBOL}.unknown_3C;",
                          f"x = i & {SYMBOL}.unknown_3C;",          # one token cannot tell `&`'s two uses apart
                          f"x = sizeof {SYMBOL}.unknown_3C;",
                          f"x = __alignof__({SYMBOL}.display);",
                          f"x = __alignof__ ({SYMBOL}.display);",
                          f"x = __builtin_constant_p({SYMBOL}.unknown_3C);",
                          f"x = __extension__ ({SYMBOL}.unknown_3C);",
                          f"{{ __typeof__({SYMBOL}.display) y; }}",
                          f"{{ __typeof__(({SYMBOL}.display)) y; }}",
                          f"x = i {SYMBOL}.unknown_3C;",            # a word that names no call
                          # review round 2: the object inside a comma group, a conditional or a cast lvalue
                          f"p = &__real__ (i, {SYMBOL}.display);",
                          f"p = &__real (i, {SYMBOL}.display);",
                          f"p = &__extension__ (i, {SYMBOL}.display);",
                          f"p = &(i, {SYMBOL}.display);",
                          f"p = &(i, (i, {SYMBOL}.display));",
                          f"p = &(i ? {SYMBOL}.display : {SYMBOL}.display);",
                          f"p = &(unsigned short){SYMBOL}.display;",
                          f"p = &((unsigned short)(i, {SYMBOL}.display));",
                          f"p = &__real__ (unsigned short)(i ? {SYMBOL}.display : 0);"):
            with self.subTest(statement=statement):
                self.assertIsNone(self.check(statement))
                self.assertTrue(semantics.unnamed_routes(statement, SYMBOL, DECLARATION))

    def test_the_alias_store_of_review_round_1(self):
        # bg0cnt's bytes reached through display's address: the compiles are identical (the alias is not
        # qualified), so only the lexical passes can refuse it
        source = ("void func_08028C34(unsigned short v)\n{\n    unsigned short *p = &__real__ " + SYMBOL +
                  ".display;\n    p[1] = v;\n}\n")
        self.assertIsNone(admitted(source))
        self.assertEqual(semantics.unnamed_routes(source, SYMBOL, DECLARATION),
                         [f"`__real__ {SYMBOL}`: not a value context"])

    def test_call_arguments(self):
        for statement in (f"func_0802A2C0({SYMBOL}.unknown_3C);",
                          f"func_0802A2C0(({SYMBOL}.unknown_3C));",
                          f"func_0802A300(i, {SYMBOL}.unknown_3C, {SYMBOL}.unknown_02[2], 0, 0);",
                          f"x = func_08000230({SYMBOL}.unknown_3D) + func_08000240({SYMBOL}.display);",
                          f"func_0802A300(i, (i, {SYMBOL}.unknown_3C), 0, 0, 0);",
                          f"func_0802A2C0(i ? {SYMBOL}.unknown_3C : 0);",
                          f"x = (i, {SYMBOL}.unknown_3C);",
                          f"x = (unsigned short){SYMBOL}.display;",
                          f"if ((unsigned char){SYMBOL}.unknown_3C == 1) x = 2;",
                          f"if (i) {SYMBOL}.display = 1;",
                          f"x = i ? {SYMBOL}.unknown_3C : {SYMBOL}.unknown_3D;"):
            with self.subTest(statement=statement):
                self.assertEqual(semantics.unnamed_routes(statement, SYMBOL, DECLARATION), [])
                self.assertIsNotNone(self.check(statement))

    def test_what_translation_unit_refuses(self):
        # review round 3: an assembler label names the object without its token, and a digraph closes a
        # bracket the walker does not read; translation_unit fails closed on both, so R-ID does too
        for spelling in ("__asm__", "__asm", "asm"):
            source = (f'extern unsigned short alias_display[] {spelling}("{SYMBOL}");\n'
                      "unsigned short func_08028C34(unsigned short v)\n{\n    alias_display[1] = v;\n"
                      f"    return {SYMBOL}.display;\n}}\n")
            with self.subTest(spelling=spelling):
                with self.assertRaises(semantics.SemanticError):
                    semantics.translation_unit(T.PREPROCESSED + source)
                self.assertIsNone(admitted(source))
        with mock.patch.object(plausible, "access_context", return_value=None):
            self.assertIsNone(self.check(f"p = &__real__ (p[0 :>, {SYMBOL}.display);"))
            self.assertIsNone(self.check(f"x = p<:0:> + {SYMBOL}.unknown_3C;"))
            self.assertIsNotNone(self.check(f"x = p[0] + {SYMBOL}.unknown_3C;"))

    def test_more_than_a_members_value(self):
        for statement, finding in ((f"x = {SYMBOL}.display[0];", ".display[`: more than the member's value"),
                                   (f"x = {SYMBOL}.unknown_02;", ".unknown_02` not indexed by one literal"),
                                   (f"p = {SYMBOL}.unknown_02 + 1;", ".unknown_02` not indexed by one literal"),
                                   (f"x = {SYMBOL}.unknown_02[i + 1];", ".unknown_02` not indexed by one literal"),
                                   (f"x = {SYMBOL}.unknown_02[1 + i];", ".unknown_02` not indexed by one literal"),
                                   (f"x = {SYMBOL}.unknown_02[0x39 | i];", ".unknown_02` not indexed by one literal"),
                                   (f"x = {SYMBOL}.unknown_02[-1];", ".unknown_02` not indexed by one literal"),
                                   (f"x = {SYMBOL}.unknown_02[1][0];", ".unknown_02[`: more than the member's"),
                                   (f"x = {SYMBOL}.unknown_02[0x3A];", ".unknown_02` not indexed by one literal "
                                                                       "inside its 58 elements"),
                                   (f"x = {SYMBOL}.unknown_3C.y;", ".unknown_3C.`: more than the member's value"),
                                   (f"x = {SYMBOL}.nothing;", "` used without a member"),
                                   (f"x = {SYMBOL};", "` used without a member")):
            with self.subTest(statement=statement):
                self.assertIsNone(self.check(statement))
                (found,) = semantics.unnamed_routes(statement, SYMBOL, DECLARATION)
                self.assertIn(finding, found)

    def test_each_pass_refuses_on_its_own(self):
        # plausible's passes and unnamed_routes are independent: with either one off, the other refuses
        # every route it is meant to (unnamed_routes all of them)
        routes = (f"p = &{SYMBOL}.display;", f"p = (unsigned char *)&{SYMBOL};", f"x = {SYMBOL}.unknown_02[0x3A];",
                  f"x = {SYMBOL}.unknown_02[i];", f"x = sizeof {SYMBOL};", f"x = {SYMBOL};")
        groups = (f"p = &__real__ (i, {SYMBOL}.display);", f"p = &__real (i, {SYMBOL}.display);",
                  f"p = &__extension__ (i, {SYMBOL}.display);", f"p = &(i, {SYMBOL}.display);",
                  f"p = &(unsigned short){SYMBOL}.display;", f"p = &__real__ {SYMBOL}.display;")
        lexical = ("x = i & " + SYMBOL + ".unknown_3C;",)
        with mock.patch.object(plausible, "member_provenance", return_value=[]), \
                mock.patch.object(plausible, "whole_object_uses", return_value=[]), \
                mock.patch.object(plausible, "access_context", return_value=None):
            self.assertIsNotNone(self.check(f"x = {SYMBOL}.unknown_3C;"))
            for statement in routes + groups + lexical:
                with self.subTest(statement=statement, plausible=False):
                    self.assertIsNone(self.check(statement))
        with mock.patch.object(semantics, "unnamed_routes", return_value=[]):
            self.assertIsNotNone(self.check(f"x = {SYMBOL}.unknown_3C;"))
            for statement in routes + groups:
                with self.subTest(statement=statement, plausible=True):
                    self.assertIsNone(self.check(statement))
        # the access walk on its own, with member_provenance and whole_object_uses off
        with mock.patch.object(semantics, "unnamed_routes", return_value=[]), \
                mock.patch.object(plausible, "member_provenance", return_value=[]), \
                mock.patch.object(plausible, "whole_object_uses", return_value=[]):
            for statement in groups:
                with self.subTest(statement=statement, walk=True):
                    self.assertIsNone(self.check(statement))

    def test_writes_through_a_gnu_lvalue(self):
        for statement, written in ((f"(i ? {SYMBOL}.unknown_3C : {SYMBOL}.unknown_3D) = 0xff;",
                                    ["unknown_3C", "unknown_3D"]),
                                   (f"++(i ? {SYMBOL}.unknown_3C : {SYMBOL}.display);", ["unknown_3C"]),
                                   (f"(i, {SYMBOL}.unknown_3D) |= 1;", ["unknown_3D"]),
                                   (f"((unsigned char){SYMBOL}.unknown_3C) = 1;", ["unknown_3C"]),
                                   (f"(({SYMBOL}.unknown_3C + 0))--;", ["unknown_3C"]),
                                   # review round 2: an unparenthesised conditional, assigned as a whole
                                   (f"i ? {SYMBOL}.unknown_3C : {SYMBOL}.unknown_3D = 0xff;",
                                    ["unknown_3C", "unknown_3D"]),
                                   (f"i ? {SYMBOL}.unknown_3C : x |= 1;", ["unknown_3C"])):
            with self.subTest(statement=statement):
                self.assertEqual(semantics.pinned_member_writes(statement, SYMBOL, DECLARATION), written)
                self.assertIsNone(self.check(statement))

    def test_a_group_a_keyword_or_call_opens_is_not_an_lvalue(self):
        for statement in (f"if ({SYMBOL}.unknown_3C) ++i;",
                          f"while ({SYMBOL}.unknown_3D) --i;",
                          f"switch ({SYMBOL}.unknown_3C) {{ case 1: ++i; }}",
                          f"if (func_08000230({SYMBOL}.unknown_3C)) ++i;",
                          f"func_0802A2C0({SYMBOL}.unknown_3C); ++i;",
                          f"x = i ? {SYMBOL}.unknown_3C : {SYMBOL}.unknown_3D; y = 1;",
                          f"func_0802A300(i ? {SYMBOL}.unknown_3C : 0, y = 1, 0, 0, 0);",
                          f"if (i ? {SYMBOL}.unknown_3C : 0) x = 1;",
                          f"x = i ? {SYMBOL}.unknown_3C : (y = 1);"):
            with self.subTest(statement=statement):
                self.assertEqual(semantics.pinned_member_writes(statement, SYMBOL, DECLARATION), [])
                self.assertIsNotNone(self.check(statement))

    def test_the_declaration_and_a_second_one(self):
        # its own `} symbol ;` is not a use (as whole_object_uses reads it); a second declaration is
        uses = "void func_08028C34(void)\n{\n    x = " + SYMBOL + ".unknown_3C;\n}\n"
        self.assertEqual(semantics.unnamed_routes(DECLARATION + "\n" + uses, SYMBOL, DECLARATION), [])
        self.assertIsNotNone(admitted(DECLARATION + "\n" + uses))
        self.assertEqual(semantics.unnamed_routes(DECLARATION + "\n" + DECLARATION + "\n" + uses, SYMBOL,
                                                  DECLARATION), [f"`{SYMBOL}` used without a member"])

    def test_a_typed_pointer_or_copy_is_not_admitted(self):
        pointer = ("void func_08028C34(void)\n{\n    __typeof__(" + SYMBOL + ") *control = &" + SYMBOL + ";\n"
                   "    x = control->unknown_3C;\n}\n")
        self.assertIsNone(admitted(pointer))
        copy = ("typedef struct { unsigned char unknown_00[4]; __typeof__(" + SYMBOL + ") control; } State;\n"
                "void func_08028C34(State *state)\n{\n    state->control = " + SYMBOL + ";\n}\n")
        self.assertIsNone(admitted(copy))

    def test_comments_and_strings_do_not_count(self):
        self.assertIsNotNone(self.check(f"/* {SYMBOL}.unknown_3C = 1; */ x = 1;"))
        self.assertIsNotNone(self.check(f'p = "{SYMBOL}.unknown_3C = 1";'))

    def test_the_declaration_is_not_a_use(self):
        self.assertEqual(semantics.pinned_member_writes(DECLARATION, SYMBOL, DECLARATION), [])
        self.assertEqual(semantics.unnamed_routes(DECLARATION, SYMBOL, DECLARATION), [])


class SelectorTests(unittest.TestCase):
    def test_the_cpuset_selectors_keep_their_refusal(self):
        # under the bounded-buffer BIOS fill selectors a refusal of the check stays final, as it does
        # for the escaped-local retry (test_volatile_escaped_extents)
        import contextlib
        import bios_cpuset_fill_profile
        import escaped_local_extents
        import inert_spin_profile
        import match
        entry = dict(symbol=SYMBOL, declaration=DECLARATION)

        class Runner:
            @contextlib.contextmanager
            def workspace(self):
                yield "w"

            def read_binary(self, path):
                return b""
        refusal = semantics.SemanticError("main's reason")
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "src").mkdir()
            (root / "src" / "08010000.c").write_text("")
            (root / "baserom.bin").write_bytes(b"\0" * 4)
            spy = mock.Mock(return_value=None)
            patches = [
                mock.patch.object(match.plausibility, "allowlisted_volatile_used", return_value=[entry]),
                mock.patch.object(match, "mapping_snapshot", return_value="{}"),
                mock.patch.object(match, "report_rom_path", return_value=str(root / "baserom.bin")),
                mock.patch.object(match, "function_span", return_value=4),
                mock.patch.object(match, "data_snapshot", return_value=""),
                mock.patch.object(inert_spin_profile, "index_snapshot", return_value=""),
                mock.patch.object(bios_cpuset_fill_profile, "ConditionalVolatileInterfaces"),
                mock.patch.object(semantics, "RomInterfaces"),
                mock.patch.object(match, "compile_object", return_value=(b"", b"", {"text": b""})),
                mock.patch.object(semantics, "compare", side_effect=refusal),
                mock.patch.object(escaped_local_extents, "retry", side_effect=refusal),
                mock.patch.object(semantics, "identical_compiles", spy),
            ]
            with contextlib.ExitStack() as stack:
                for patch in patches:
                    stack.enter_context(patch)
                for selector, tried in ((None, True), ("bounded-buffer-bios-fill-source-v1", False),
                                        ("bounded-buffer-bios-fill-local-source-semantics-v1", False)):
                    with self.subTest(selector=selector):
                        spy.reset_mock()
                        with self.assertRaises(semantics.SemanticError) as caught:
                            match.allowlisted_volatile_semantics(root, 0x08010000, runner=Runner(),
                                                                 owner_runtime_profile=selector)
                        self.assertIs(caught.exception, refusal)
                        self.assertEqual(spy.called, tried)


# kit#585's shape with a count the loop cannot know: x carries bg0hofs plus a byte across the back edge,
# which the induction refuses, and agbcc compiles the read the same way with and without the qualifier
CARRIED_SOURCE = """extern void func_08000400(short x);

void func_08000200(const unsigned char *active, int count)
{
    short x = 0;
    int i;

    for (i = 0; i < count; i++) {
        if (active[i])
            x = g_control_flags_03000940.bg0hofs + active[i];
        func_08000400(x);
    }
}
"""
# the same unit writing a volatile member: agbcc gives even an all-ones `|=` its read-modify-write load
# under the qualifier here, so the compiles differ and the write guard is not what refuses it
ALL_ONES_SOURCE = CARRIED_SOURCE.replace("        func_08000400(x);\n",
                                         "        func_08000400(x);\n"
                                         "        g_control_flags_03000940.bldcnt_lo |= 0xff;\n")
# the carried read with a numbered store to bg0cnt (+0x02) beside it: the compiles are identical (the store
# is not qualified), so only numbered_addresses refuses it
NUMBERED_SOURCE = CARRIED_SOURCE.replace("        func_08000400(x);\n",
                                         "        func_08000400(x);\n"
                                         "        *(unsigned short *)0x03000942 = count;\n")
# the carried read beside a store through an assembler label for the object (review round 3)
LABELLED_SOURCE = ("extern unsigned short alias_display[] __asm__(\"g_control_flags_03000940\");\n" +
                   CARRIED_SOURCE.replace("        func_08000400(x);\n",
                                          "        func_08000400(x);\n        alias_display[1] = count;\n"))
# one read, which the rules admit on their own
PLAIN_SOURCE = """unsigned char func_08000200(void)
{
    return g_control_flags_03000940.bldcnt_lo;
}
"""


@unittest.skipUnless(calls.tools_present(), "fixed compiler and ARM tools required")
class IssuedTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="volatile_identical_", dir=scratch)
        cls.base = Path(cls.temporary.name)

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def semantics_of(self, root):
        import match
        with mock.patch.dict(os.environ, FFTA_ROM=str(Path(root) / "baserom.bin")):
            return match.allowlisted_volatile_semantics(Path(root), 0x08000200)

    def test_the_carried_read_is_issued_and_replayed(self):
        root = issuance.tree(self.base / "carried", CARRIED_SOURCE)
        report = issuance.issued(self, root)
        self.assertIn(f"`{SYMBOL}` stripped of volatile compiles to identical code (identical-compile-v1): "
                      "`func_08000200` the same instruction for instruction", report)
        self.assertTrue(issuance.replayed(self, root))
        # a record that names another rule is refused on replay
        path = root / "docs/match/08000200.md"
        path.write_text(report.replace("(identical-compile-v1)", "(identical-compile-v2)"))
        self.assertFalse(issuance.replayed(self, root))

    def test_kit_main_refuses_the_carried_read(self):
        root = issuance.tree(self.base / "main", CARRIED_SOURCE)
        with mock.patch.object(semantics.IDENTICAL_COMPILES, "enabled", False), \
                self.assertRaises(semantics.SemanticError) as caught:
            self.semantics_of(root)
        self.assertIn("relational loop induction (kit#137)", str(caught.exception))

    def test_a_write_to_a_volatile_member_changes_the_compile(self):
        root = issuance.tree(self.base / "ones", ALL_ONES_SOURCE)
        seen = []
        original = semantics.identical_compiles

        def spy(real, stripped, *rest):
            seen.append(real == stripped)
            return original(real, stripped, *rest)
        with mock.patch.object(semantics, "identical_compiles", spy), \
                self.assertRaises(semantics.SemanticError):
            self.semantics_of(root)
        # the rules refused, and the rule saw the qualifier's read-modify-write load in the real compile
        self.assertEqual(seen, [False])

    def test_a_numbered_store_into_the_object_is_refused(self):
        root = issuance.tree(self.base / "numbered", NUMBERED_SOURCE)
        seen = []
        original = semantics.numbered_addresses

        def spy(*arguments):
            seen.append(original(*arguments))
            return seen[-1]
        with mock.patch.object(semantics, "numbered_addresses", spy), \
                self.assertRaises(semantics.SemanticError) as caught:
            self.semantics_of(root)
        ((literal, word),) = seen
        self.assertEqual(literal, "literal 0x03000942")
        self.assertEqual(int(word.split()[1], 0), 0x03000942)
        self.assertIn("relational loop induction (kit#137)", str(caught.exception))

    def test_a_store_through_an_assembler_label_is_refused(self):
        root = issuance.tree(self.base / "labelled", LABELLED_SOURCE)
        seen = []
        original = semantics.identical_compiles

        def spy(real, stripped, *rest):
            seen.append(real == stripped)
            return original(real, stripped, *rest)
        with mock.patch.object(semantics, "identical_compiles", spy), \
                self.assertRaises(semantics.SemanticError):
            self.semantics_of(root)
        self.assertEqual(seen, [True])

    def test_a_unit_the_rules_admit_keeps_their_record(self):
        root = issuance.tree(self.base / "plain", PLAIN_SOURCE)
        with mock.patch.object(semantics, "identical_compiles", side_effect=AssertionError("not reached")):
            (record,) = self.semantics_of(root)
        self.assertIn("`func_08000200` agrees on 1 path", record)
        self.assertNotIn("identical-compile-v1", record)


if __name__ == "__main__":
    unittest.main()
