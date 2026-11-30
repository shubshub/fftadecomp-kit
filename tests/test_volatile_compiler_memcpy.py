"""kit#410: a `bl memcpy` in a unit that never spells memcpy is agbcc's own block move.

agbcc copies a block it cannot move by pieces with a call to the external `memcpy`
(gcc/expr.c: emit_block_move for a struct assignment, an aggregate initialiser or a builtin
it expands as a block move, emit_push_insn for the stack part of a struct argument,
expand_assignment for a struct result), passing destination, source and byte count in
r0-r2.  When the preprocessed unit never contains `memcpy` and nothing gave it an arity,
the semantic check models that call as C's three-argument memcpy, untrusted and with no
void-pointer parameter, requires a nonzero constant count, and lists the calls in the
record.  A unit that spells memcpy anywhere after preprocessing keeps its own
declaration, or none.
"""
import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import match
import plausible
import volatile_semantics as semantics
import test_volatile_semantics as fixtures
import test_volatile_loop_induction as loops
import test_volatile_typed_copy as typed

SYMBOL, DECLARATION = fixtures.SYMBOL, fixtures.DECLARATION
UNIT = "typedef unsigned char u8;\nvoid func_08028C34(u8 *a, const u8 *b);\n"
# the shipped workaround: a declaration the source never calls
DECLARED = UNIT + "extern void *memcpy(void *, const void *, unsigned long);\n"
MODEL = ("the unit never spells memcpy, so each is agbcc's own block move, modelled as C's three-argument "
         "`void *memcpy(void *, const void *, size_t)` and untrusted, as a call to a declared extern is")
NO_PROTOTYPE = ("real compile of func_08028C34: the callee has no prototype with a fixed argument list, so its "
                "arguments cannot be compared at `bl\t{callee}`")
ADDRESS = ("real compile of func_08028C34: the address of g_control_flags_03000940 is passed to a call at "
           "`bl\tmemcpy`")
COUNT = ("real compile of func_08028C34: a compiler memcpy the source never names copies a non-constant count "
         "at `bl\tmemcpy`")


def calls(indices, counts):
    """the record's kit#410 part"""
    return f", compiler memcpy calls (kit#410) at {indices} with byte counts {counts}: {MODEL}"


def move(*before, count="mov\tr2, #8", frame=False, pool=()):
    """`sym.unknown_3C = 1; copy(a, b)`: the read-modify-write store, then the compiler's
    memcpy(a, b, count) with a and b still in r0 and r1"""
    head = ("push\t{lr}", "add\tsp, sp, #-8") if frame else ("push\t{lr}",)
    tail = ("add\tsp, sp, #8", "pop\t{r0}", "bx\tr0") if frame else ("pop\t{r0}", "bx\tr0")
    text = fixtures.assembly(*head, "ldr\tr3, .L3", "add\tr3, r3, #60", "ldrb\tr2, [r3]", "mov\tr2, #1",
                             "strb\tr2, [r3]", *before, count, "bl\tmemcpy", *tail)
    return text.replace(f".word\t{SYMBOL}\n", f".word\t{SYMBOL}\n" + "".join(f"\t.word\t{word}\n" for word in pool))


def strip(real):
    """the stripped compile: the qualifier's read-modify-write load gone"""
    return real.replace("ldrb\tr2, [r3]\n\t", "")


class ModelTests(unittest.TestCase):
    def compare(self, real, stripped=None, unit=UNIT, perturbed=None, **options):
        return semantics._compare_compiles(real, strip(real) if stripped is None else stripped, unit, SYMBOL,
                                           DECLARATION, perturbed, **options)

    def record(self, real, **options):
        return semantics.record(SYMBOL, self.compare(real, **options))

    def refusal(self, real, **options):
        with self.assertRaises(semantics.SemanticError) as caught:
            self.compare(real, **options)
        return str(caught.exception)

    def test_the_compiler_s_block_move_is_modelled_and_recorded(self):
        # the model is the workaround declaration's, call for call: the records agree but for the
        # kit#410 part, which names each call (instruction 8, 8 bytes)
        self.assertEqual(self.record(move()), self.record(move(), unit=DECLARED) + calls([8], [8]))
        self.assertNotIn("kit#410", self.record(move(), unit=DECLARED))
        self.assertEqual(self.compare(move())[0][-1], [(7, 8)])
        self.assertIsInstance(self.compare(move())[0][-1], semantics.CompilerMemcpyCalls)
        # two calls, with their own counts, and a count agbcc loads from the pool
        two = move("mov\tr2, #8", "bl\tmemcpy", count="mov\tr2, #10")
        self.assertEqual(self.record(two), self.record(two, unit=DECLARED) + calls([8, 10], [8, 10]))
        large = move(count="ldr\tr2, .L3+4", pool=("0x200",))
        self.assertEqual(self.record(large), self.record(large, unit=DECLARED) + calls([8], [512]))
        # the layout-perturbed compile sees the same model
        perturbed = self.compare(move(), perturbed=move().replace("#60", "#61"))
        self.assertEqual(semantics.record(SYMBOL, perturbed), self.record(move(), unit=DECLARED) + calls([8], [8]))

    def test_a_unit_that_spells_memcpy_keeps_the_refusal(self):
        # the spelling test reads the preprocessed text, literals, directives and line markers
        # included, so anything that could name the callee leaves it unprototyped
        for name, extra in (("an unprototyped declaration", "extern void *memcpy();\n"),
                            ("__builtin_memcpy", "void g(u8 *a, u8 *b) { __builtin_memcpy(a, b, 8); }\n"),
                            ("a string literal", "static const char name[] = \"memcpy\";\n"),
                            ("a pragma", "#pragma weak memcpy\n"),
                            ("a longer identifier", "extern int my_memcpy_table;\n"),
                            ("a line marker", "# 1 \"include/memcpy.h\"\n")):
            with self.subTest(spelling=name):
                self.assertEqual(self.refusal(move(), unit=UNIT + extra), NO_PROTOTYPE.format(callee="memcpy"))

    def test_the_count_is_a_nonzero_constant(self):
        for name, count in (("a register", "mov\tr2, r4"), ("zero", "mov\tr2, #0"),
                            ("an address", "ldr\tr2, .L3")):
            with self.subTest(count=name):
                self.assertEqual(self.refusal(move(count=count)), COUNT)
        # every call is checked, not only a path's first one
        self.assertEqual(self.refusal(move("mov\tr2, #8", "bl\tmemcpy", count="mov\tr2, r4")), COUNT)
        # and in every compile: the stripped and the layout-perturbed one refuse with their own label
        self.assertEqual(self.refusal(move(), stripped=strip(move(count="mov\tr2, r4"))),
                         COUNT.replace("real compile", "stripped compile"))
        self.assertEqual(self.refusal(move(), perturbed=move(count="mov\tr2, r4").replace("#60", "#61")),
                         COUNT.replace("real compile", "layout-perturbed compile"))
        # the workaround's declaration has no such condition
        self.compare(move(count="mov\tr2, r4"), unit=DECLARED)

    def test_only_r0_to_r2_are_compared(self):
        # r2 is the third argument: a count that differs between the compiles refuses
        stripped = strip(move()).replace("mov\tr2, #8", "mov\tr2, #10")
        self.assertEqual(self.refusal(move(), stripped=stripped),
                         "func_08028C34: the real and stripped compiles differ in observable behaviour (path 1, "
                         "event 2: real call memcpy(arg(0x0), arg(0x1), 0x8), stripped call memcpy(arg(0x0), "
                         "arg(0x1), 0xa))")
        # r3 is no argument: a value only it holds may differ
        real, stripped = move("mov\tr3, #1"), strip(move("mov\tr3, #2"))
        self.assertEqual(semantics.record(SYMBOL, self.compare(real, stripped=stripped)),
                         semantics.record(SYMBOL, self.compare(real, stripped=stripped, unit=DECLARED)) +
                         calls([9], [8]))

    def test_r3_counts_as_read(self):
        # untrusted: the read-modify-write load left in r3 may be a hidden argument, as before a
        # declared extern's call
        real = fixtures.assembly("push\t{lr}", "ldr\tr0, .L3", "add\tr0, r0, #60", "ldrb\tr3, [r0]", "mov\tr2, #1",
                                 "strb\tr2, [r0]", "mov\tr0, r4", "mov\tr1, r5", "mov\tr2, #8", "bl\tmemcpy",
                                 "pop\t{r0}", "bx\tr0")
        stripped = real.replace("ldrb\tr3, [r0]\n\t", "")
        refusal = self.refusal(real, stripped=stripped)
        self.assertIn("might take as an argument", refusal)
        self.assertEqual(refusal, self.refusal(real, stripped=stripped, unit=DECLARED))
        # overwritten before the call, the load is the read-modify-write one
        cleared = real.replace("mov\tr2, #8", "mov\tr2, #8\n\tmov\tr3, #0")
        self.assertEqual(self.record(cleared, stripped=cleared.replace("ldrb\tr3, [r0]\n\t", "")),
                         self.record(cleared, stripped=cleared.replace("ldrb\tr3, [r0]\n\t", ""), unit=DECLARED) +
                         calls([11], [8]))

    def test_frame_addresses_reach_it_as_they_reach_a_declared_extern(self):
        # a frame address as the destination (an initialiser's copy) or in r3
        for name, before in (("r0", "mov\tr0, sp"), ("r3", "mov\tr3, sp")):
            with self.subTest(register=name):
                real = move(before, frame=True)
                self.assertEqual(self.record(real), self.record(real, unit=DECLARED) + calls([10], [8]))

    def test_the_object_s_address_keeps_rule_t_s_route(self):
        # no void-pointer parameter: the whole object as the source (08125DE8's shape) refuses, where
        # the declaration's `const void *` admits it under rule U
        whole = fixtures.assembly("push\t{r4, lr}", "mov\tr4, r0", "ldr\tr3, .L3", "add\tr3, r3, #60",
                                  "ldrb\tr2, [r3]", "mov\tr2, #1", "strb\tr2, [r3]", "mov\tr0, r4", "ldr\tr1, .L3",
                                  "mov\tr2, #62", "bl\tmemcpy", "pop\t{r4}", "pop\t{r0}", "bx\tr0")
        self.assertEqual(self.refusal(whole), ADDRESS)
        self.assertIn("whole-object arguments (kit#375): `&g_control_flags_03000940` (+0x0) as the void-pointer "
                      "argument 2 of memcpy", self.record(whole, unit=DECLARED))
        # nor as the destination, where the declaration's `void *` admits it as well
        into = whole.replace("mov\tr0, r4\n\tldr\tr1, .L3", "ldr\tr0, .L3\n\tmov\tr1, r4")
        self.assertEqual(self.refusal(into), ADDRESS)
        self.assertIn("whole-object arguments (kit#375): `&g_control_flags_03000940` (+0x0) as the void-pointer "
                      "argument 1 of memcpy", self.record(into, unit=DECLARED))
        # a member's address on either side refuses with the declaration too
        for name, text in (("source", whole), ("destination", into)):
            member = text.replace("ldr\tr1, .L3\n", "ldr\tr1, .L3\n\tadd\tr1, r1, #2\n") \
                if name == "source" else text.replace("ldr\tr0, .L3\n", "ldr\tr0, .L3\n\tadd\tr0, r0, #2\n")
            with self.subTest(member=name):
                self.assertNotEqual(member, text)
                self.assertEqual(self.refusal(member), ADDRESS)
                self.assertEqual(self.refusal(member, unit=DECLARED), ADDRESS)

    def test_the_record_lists_every_path_s_calls(self):
        # `n = a ? 12 : 8; copy(a, b, n)`: one call, a count on each path, both listed
        both = fixtures.assembly("push\t{lr}", "ldr\tr3, .L3", "add\tr3, r3, #60", "ldrb\tr2, [r3]", "mov\tr2, #1",
                                 "strb\tr2, [r3]", "cmp\tr0, #0", "beq\t.L10", "mov\tr2, #8", "b\t.L11", ".L10:",
                                 "mov\tr2, #12", ".L11:", "bl\tmemcpy", "pop\t{r0}", "bx\tr0")
        self.assertEqual(self.record(both), self.record(both, unit=DECLARED) + calls([12, 12], [8, 12]))
        # a call that only one path makes, whichever path the walk takes first
        one = fixtures.assembly("push\t{lr}", "ldr\tr3, .L3", "add\tr3, r3, #60", "ldrb\tr2, [r3]", "mov\tr2, #1",
                                "strb\tr2, [r3]", "cmp\tr0, #0", "beq\t.L10", "mov\tr2, #8", "bl\tmemcpy", ".L10:",
                                "pop\t{r0}", "bx\tr0")
        flipped = one.replace("beq\t.L10", "bne\t.L10")
        for name, text in (("taken", one), ("not taken", flipped)):
            with self.subTest(branch=name):
                self.assertEqual(self.record(text), self.record(text, unit=DECLARED) + calls([10], [8]))

    def test_only_the_real_compile_s_calls_are_modelled(self):
        # a call only the stripped or the permuted compile makes has no prototype
        alone = fixtures.assembly("push\t{lr}", "ldr\tr3, .L3", "add\tr3, r3, #60", "ldrb\tr2, [r3]", "mov\tr2, #1",
                                  "strb\tr2, [r3]", "pop\t{r0}", "bx\tr0")
        self.assertEqual(self.refusal(alone, stripped=strip(move())),
                         NO_PROTOTYPE.format(callee="memcpy").replace("real compile", "stripped compile"))
        self.assertEqual(self.refusal(alone, perturbed=move().replace("#60", "#61")),
                         NO_PROTOTYPE.format(callee="memcpy").replace("real compile", "layout-perturbed compile"))

    def test_other_library_calls_keep_the_refusal(self):
        for callee in ("memset", "memmove", "bcopy", "__aeabi_memcpy"):
            with self.subTest(callee=callee):
                self.assertEqual(self.refusal(move().replace("bl\tmemcpy", f"bl\t{callee}")),
                                 NO_PROTOTYPE.format(callee=callee))

    def test_rule_t_fills_the_prototype_first(self):
        # under the copy80 binding the save is rule T's, with its void-pointer parameters, and the
        # kit#410 model does not run: no part and no count condition
        token = semantics.COMPILER_COPY.set(typed.BINDING)
        try:
            results = semantics._compare_compiles(typed.body(), typed.body(), typed.PREPROCESSED, SYMBOL,
                                                  DECLARATION, typed.body(read="ldrb\tr0, [r4, #161]"))
        finally:
            semantics.COMPILER_COPY.reset(token)
        line = semantics.record(SYMBOL, results, perturbed=True)
        self.assertIn("typed copies (kit#375): `" + SYMBOL + "` saved to ", line)
        self.assertNotIn("kit#410", line)
        self.assertFalse(any(isinstance(part, semantics.CompilerMemcpyCalls) for part in results[0]))

    def test_the_composition_route_keeps_the_refusal(self):
        # the overwritten-store composition prints its own record, which could not name the calls
        perturbed = move().replace("#60", "#61")
        self.assertEqual(self.refusal(move(), perturbed=perturbed, _ordinary_overwrite=True),
                         NO_PROTOTYPE.format(callee="memcpy"))
        ((name, proof),) = self.compare(move(), unit=DECLARED, perturbed=perturbed, _ordinary_overwrite=True)
        self.assertEqual((name, proof["result"]), ("func_08028C34", (1, [3], [], [], [])))

    def test_loop_induction_sees_the_model(self):
        # `do copy(p, q, 8) while (--n); sym.unknown_3C = 1;`: past the bound, proved by induction
        body = loops.FRAME + loops.loop("mov\tr0, r5", "mov\tr1, r6", "mov\tr2, #8", "bl\tmemcpy") + \
            loops.MEMBER + loops.END
        real, stripped, perturbed = loops.compiles(body)
        with self.assertRaises(semantics.BoundExceeded):
            semantics._compare_compiles(real, stripped, loops.PREPROCESSED, SYMBOL, DECLARATION, perturbed)
        declared = semantics.record(SYMBOL, semantics.compare(
            real, stripped, loops.PREPROCESSED + "extern void *memcpy(void *, const void *, unsigned long);\n",
            SYMBOL, DECLARATION, perturbed))
        self.assertIn(", loops by relational induction at instructions [3]", declared)
        self.assertEqual(semantics.record(SYMBOL, semantics.compare(real, stripped, loops.PREPROCESSED, SYMBOL,
                                                                    DECLARATION, perturbed)),
                         declared.replace(", loops by", calls([6], [8]) + ", loops by"))


HEADER = fixtures.HEADER
ISSUE = ("extern void func_08003558(int offset, u8 layer);\nvoid func_08028C34(void)\n{\n"
         "    u16 a[4] = {0, 1, 2, 3};\n\n    g_control_flags_03000940.winin_lo = 0;\n"
         "    func_08003558(a[2], 2);\n}\n")
BLOCK = "typedef unsigned int u32;\nstruct Block { u32 w[16]; };\n"
ASSIGN = (BLOCK + "void func_08028C34(struct Block *a, struct Block *b)\n{\n    *a = *b;\n"
          "    g_control_flags_03000940.winin_lo = 0;\n}\n")
WORKAROUND = "extern void *memcpy(void *, const void *, unsigned long);\n"


@unittest.skipUnless(Path(os.path.expandvars(match.DEFAULT_CC)).is_file() and
                     shutil.which("cpp") and shutil.which("arm-none-eabi-as") and
                     shutil.which("arm-none-eabi-objcopy"), "fixed compiler required")
class CompiledTests(unittest.TestCase):
    """the real check through cpp and agbcc"""

    @classmethod
    def setUpClass(cls):
        cls.directory = tempfile.TemporaryDirectory()
        cls.root = Path(cls.directory.name)
        entry = plausible.volatile_allow_entries()[0]
        for name in ("config", "src", "include"):
            (cls.root / name).mkdir()
        (cls.root / "config" / "data_symbols.json").write_text(json.dumps({entry["symbol"]: entry["address"]}))
        (cls.root / entry["header"]).write_text(HEADER.format(declaration=entry["declaration"].replace("; ", ";\n    ")))

    @classmethod
    def tearDownClass(cls):
        cls.directory.cleanup()

    def check(self, text, model=True):
        """the records of the source; model=False runs it as if kit#410's model did not exist"""
        (self.root / "src" / "08028C34.c").write_text('#include "control_flags.h"\n' + text)
        with mock.patch.dict(os.environ, FFTA_ROM=str(self.root / "baserom.bin")), \
                mock.patch.object(semantics, "compiler_memcpy", semantics.compiler_memcpy if model else
                                  lambda names, signatures, preprocessed: False):
            return match.allowlisted_volatile_semantics(self.root, 0x08028C34)

    def refusal(self, text, **options):
        with self.assertRaises(semantics.SemanticError) as caught:
            self.check(text, **options)
        return str(caught.exception)

    def test_the_issue_s_reproducer_and_a_struct_assignment(self):
        # an aggregate initialiser copied from .rodata (8 bytes into the frame) and `*a = *b`
        # (64 bytes): each passes as the workaround's declaration makes it pass, and refuses without
        # the model
        for name, text, part in (("initialiser", ISSUE, calls([6], [8])), ("assignment", ASSIGN, calls([3], [64]))):
            with self.subTest(copy=name):
                (record,) = self.check(text)
                (declared,) = self.check(WORKAROUND + text)
                self.assertEqual(record, declared + part)
                self.assertEqual(self.refusal(text, model=False), NO_PROTOTYPE.format(callee="memcpy"))

    def test_a_builtin_expanded_as_a_block_move(self):
        # agbcc expands strcpy of a string of known length as a block move (expr.c, BUILT_IN_STRCPY
        # into emit_block_move): a 50-character literal is a 51-byte memcpy the unit never spells
        text = ("extern char *strcpy(char *, const char *);\nextern void func_0802A2C0(char *);\n"
                "void func_08028C34(void)\n{\n    char buf[64];\n\n"
                "    strcpy(buf, \"0123456789012345678901234567890123456789abcdefghij\");\n"
                "    g_control_flags_03000940.winin_lo = 0;\n    func_0802A2C0(buf);\n}\n")
        (record,) = self.check(text)
        (declared,) = self.check(WORKAROUND + text)
        self.assertEqual(record, declared + calls([6], [51]))
        self.assertEqual(self.refusal(text, model=False), NO_PROTOTYPE.format(callee="memcpy"))

    def test_a_comment_does_not_spell_memcpy(self):
        # cpp drops comments, so a mention in one does not block the model
        (declared,) = self.check(WORKAROUND + ASSIGN)
        for comment in ("/* agbcc copies the block with memcpy */\n", "// memcpy\n"):
            with self.subTest(comment=comment):
                (record,) = self.check(comment + ASSIGN)
                self.assertEqual(record, declared + calls([3], [64]))

    def test_a_macro_or_token_paste_spells_memcpy_after_preprocessing(self):
        # the source never contains the word, its preprocessed text does: the test reads the
        # preprocessed text, so the callee stays unprototyped
        body = ("void func_08028C34(struct Block *a, struct Block *b)\n{\n    CAT(__builtin_mem, cpy)(a, b, 64);\n"
                "    g_control_flags_03000940.winin_lo = 0;\n}\n")
        for name, text in (("an object-like paste", "#define CPY mem##cpy\nextern void *CPY();\n" + ASSIGN),
                           ("a function-like paste", "#define CAT(a, b) a##b\nextern void *CAT(mem, cpy)();\n" +
                            ASSIGN),
                           ("a pasted __builtin_memcpy call", "#define CAT(a, b) a##b\n" + BLOCK + body)):
            with self.subTest(spelling=name):
                self.assertNotIn("memcpy", text)
                self.assertEqual(self.refusal(text), NO_PROTOTYPE.format(callee="memcpy"))
        # spelled directly, the same
        self.assertEqual(self.refusal(BLOCK + body.replace("CAT(__builtin_mem, cpy)", "__builtin_memcpy")),
                         NO_PROTOTYPE.format(callee="memcpy"))

    def test_a_struct_argument_and_a_struct_result(self):
        # emit_push_insn copies a by-value struct's stack part with memcpy, and the model takes
        # that call; but the callee itself never passes: a prototype with a struct parameter is
        # refused, and an unprototyped one has no arity.  A struct result (expand_assignment)
        # is refused at the function's own prototype.
        big = "typedef unsigned int u32;\nstruct Big { u32 w[32]; };\n"
        call = ("void func_08028C34(struct Big *p)\n{\n    take(*p);\n"
                "    g_control_flags_03000940.winin_lo = 0;\n}\n")
        self.assertEqual(self.refusal(big + "extern void take(struct Big s);\n" + call),
                         "a parameter of take is not one scalar or pointer word")
        self.assertEqual(self.refusal(big + "extern void take();\n" + call), NO_PROTOTYPE.format(callee="take"))
        self.assertEqual(self.refusal(big + "extern void take();\n" + call, model=False),
                         NO_PROTOTYPE.format(callee="memcpy"))
        self.assertEqual(self.refusal(big + "struct Big func_08028C34(struct Big *p)\n{\n"
                                            "    g_control_flags_03000940.winin_lo = 0;\n    return *p;\n}\n"),
                         "func_08028C34 returns a value that is not one scalar or pointer word")

    def test_a_unit_that_defines_memcpy_keeps_its_own(self):
        # its definition is its prototype; the model does not run
        (record,) = self.check("void *memcpy(void *d, const void *s, unsigned long n)\n{\n    return d;\n}\n" +
                               ASSIGN)
        self.assertIn("; `memcpy` agrees on 1 path", record)
        self.assertNotIn("kit#410", record)


if __name__ == "__main__":
    unittest.main()
