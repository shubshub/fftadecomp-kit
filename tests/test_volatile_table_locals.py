"""A call table bound to a local that is only called by index (volatile_semantics.table_binding).

08140310 writes `const BufferCopier08140310 *copy = data_0836D4BC; copy[0](...);`, and only that
spelling compiles to the ROM: the same calls written `data_0836D4BC[0](...)` are 4 bytes shorter.
indirect_signature types a call through a table only when every use of the table is a direct call,
so the binding refused.  Now a use `L = table;` passes when every occurrence of L is its declaration
as a pointer to the table's element type, such an assignment, or a direct call `L[K](...)`; the
executor still proves each call's target is a word loaded from the table.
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
import test_volatile_indirect_calls as indirect

SYMBOL = fixtures.SYMBOL
TYPEDEF = indirect.TYPEDEF
CONST = "typedef void (*Callback)(void *, u32);\nextern Callback const g_cb[];\n"
OTHER = "typedef void (*Other)(void *, u32);\n"
USED = "used other than as its declaration, an assignment of g_cb or a direct call"


def signature(declarations, call, bound=None, prefix=""):
    text = indirect.source(declarations, call).replace("void func_08028C34(void)",
                                                       prefix + "void func_08028C34(void)")
    code = semantics.translation_unit(text)
    return semantics.indirect_signature(code, semantics.file_scope(code), "g_cb", text, bound)


class BindingTests(unittest.TestCase):
    def bound(self, declarations, call, prefix=""):
        bound = set()
        self.assertEqual(signature(declarations, call, bound, prefix), (False, 2, 0))
        return bound

    def refused(self, declarations, call, reason, prefix=""):
        bound = set()
        result = signature(declarations, call, bound, prefix)
        self.assertIsInstance(result, str)
        self.assertIn(reason, result)
        self.assertEqual(bound, set())

    def test_a_local_bound_to_the_table_and_called_by_index(self):
        self.assertEqual(self.bound(TYPEDEF, "Callback *copy = g_cb;\n    copy[0](0, 5);"), {"copy"})
        for declaration in ("const Callback *copy", "Callback const *copy"):
            with self.subTest(declaration=declaration):
                self.assertEqual(self.bound(CONST, f"{declaration} = g_cb;\n    copy[0](0, 5);\n    copy[0](1, 2);"),
                                 {"copy"})
        # 08140310's second block: a declaration, then an assignment statement, in an inner scope
        self.assertEqual(self.bound(CONST, "const Callback *copy = g_cb;\n    copy[0](0, 5);\n"
                                           "    {\n        const Callback *copy;\n        copy = g_cb;\n"
                                           "        copy[0](1, 2);\n    }"), {"copy"})
        # two locals, each bound only to the table, and direct calls beside them
        self.assertEqual(self.bound(CONST, "const Callback *a = g_cb;\n    const Callback *b = g_cb;\n"
                                           "    a[0](0, 5);\n    b[0](1, 2);\n    g_cb[0](3, 4);"), {"a", "b"})

    def test_the_local_must_point_to_the_element_type_with_its_qualifiers(self):
        self.refused(CONST, "Callback *copy = g_cb;\n    copy[0](0, 5);", "does not point to g_cb's element type")
        self.refused(TYPEDEF, "const Callback *copy = g_cb;\n    copy[0](0, 5);",
                     "does not point to g_cb's element type")
        self.refused(TYPEDEF, "volatile Callback *copy = g_cb;\n    copy[0](0, 5);",
                     "does not point to g_cb's element type")
        for declaration in ("const Other *copy", "const Callback * const copy", "static const Callback *copy",
                            "const Callback **copy", "const void *copy"):
            with self.subTest(declaration=declaration):
                self.refused(OTHER + CONST, f"{declaration} = g_cb;\n    copy[0](0, 5);", USED)
        # one declarator only: the table followed by a comma is no binding
        self.refused(CONST, "const Callback *copy = g_cb, *other;\n    copy[0](0, 5);", "other than as a direct call")
        self.refused(CONST, "const Callback *other, *copy = g_cb;\n    copy[0](0, 5);", USED)
        # the `R (*name[])(...)` declarator types no element for a local to point to; its return type is no
        # element type either
        for declaration in ("void (*const *copy)(void *, u32)", "const void *copy", "void *copy"):
            with self.subTest(declaration=declaration):
                self.refused("extern void (*const g_cb[])(void *, u32);\n",
                             f"{declaration} = g_cb;\n    copy[0](0, 5);", "other than as a direct call")

    def test_the_local_holds_the_table_and_nothing_else(self):
        for uses in ("copy = g_other;", "copy = &g_cb[1];", "copy++;", "copy += 1;", "f(copy);",
                     "g_store = copy;", "if (copy == 0) return;", "(*copy)(0, 5);", "copy[n](0, 5);",
                     "copy[0](0);", "(&copy)[0][0](0, 5);", "copy = (const Callback *)g_cb;",
                     "if (n) copy = g_cb;", "copy->x;"):
            with self.subTest(uses=uses):
                declarations = CONST + "extern Callback const g_other[];\nextern const Callback *g_store;\n" \
                    "extern void f(const Callback *);\nextern int n;\n"
                result = signature(declarations, "const Callback *copy = g_cb;\n    copy[0](0, 5);\n    " + uses)
                self.assertIsInstance(result, str)
        # the table used beside the binding other than by a call
        for uses in ("copy = g_cb + 1;", "f(g_cb);", "copy = g_cb[0];"):
            with self.subTest(uses=uses):
                result = signature(CONST + "extern void f(const Callback *);\n",
                                   "const Callback *copy = g_cb;\n    " + uses)
                self.assertIn("other than as a direct call", result)
        sized = "typedef void (*Callback)(void *, u32);\nextern Callback const g_cb[2];\n"
        self.assertIn("indexes outside the array",
                      signature(sized, "const Callback *copy = g_cb;\n    copy[2](0, 5);"))
        # the index is read from the original text: a character literal is no digit
        self.assertIn("not written as digits",
                      signature(CONST, "const Callback *copy = g_cb;\n    copy['\\0'](0, 5);"))

    def test_the_local_is_declared_in_a_body_and_named_nowhere_else(self):
        # a parameter of the name, or a global of it
        self.refused(CONST, "copy = g_cb;\n    copy[0](0, 5);", "also named outside a body",
                     prefix="extern void g(const Callback *copy);\n")
        self.refused(CONST, "copy = g_cb;\n    copy[0](0, 5);", "also named outside a body",
                     prefix="const Callback *copy;\n")
        # assigned but never declared as such in a body
        self.refused(CONST, "copy = g_cb;\n    copy[0](0, 5);", "not declared as a pointer to its element type")

    def test_a_member_of_the_local_s_name_is_refused(self):
        bound = "const Callback *copy = g_cb;\n    copy[0](0, 5);\n    "
        inside = "also named inside a struct, union, enum or initialiser"
        # a struct or union in the body with a member of the name, called through `.` or `->` or only
        # declared: the member's declaration is no declaration of the local (review finding)
        for call in ("struct { const Callback *copy; } s;\n    " + bound + "s.copy[0](0, 5);",
                     "struct { const Callback *copy; } s, *p = &s;\n    " + bound + "p->copy[0](0, 5);",
                     "struct { const Callback *copy; } s;\n    " + bound + "s.copy = 0;",
                     "struct __attribute__((packed)) { const Callback *copy; } s;\n    " + bound + "s.copy = 0;",
                     "union { const Callback *copy; int n; } u;\n    " + bound + "u.n = 0;",
                     bound + "void (*v[1])(void *, u32) = { copy[0] };"):
            with self.subTest(call=call):
                self.refused(CONST, call, inside)
        # a member access of the name whose struct the text does not define is refused by itself
        for call in ("struct S *p;\n    " + bound + "p->copy[0](0, 5);",
                     "extern struct S g_t;\n    " + bound + "g_t.copy[0](0, 5);"):
            with self.subTest(call=call):
                self.refused(CONST, call, "a member of that name is used")
        # a member at file scope, used through a pointer or only declared: body_uses counts its braces
        for prefix, use in (("struct S { const Callback *copy; };\nextern struct S *g_s;\n", "g_s->copy[0](0, 5);"),
                            ("struct S { const Callback *copy; };\n", "g_cb[0](1, 2);"),
                            ("union U { int copy; };\n", "g_cb[0](1, 2);")):
            with self.subTest(prefix=prefix):
                self.refused(CONST, bound + use, "outside a function body", prefix=prefix)
        # blocks of every statement kind still hold the local
        self.assertEqual(self.bound(CONST, "const Callback *copy = g_cb;\n    if (n) {\n        copy[0](0, 5);\n"
                                           "    } else {\n        copy[0](1, 2);\n    }\n    do {\n"
                                           "        copy[0](2, 3);\n    } while (n);\n    switch (n) {\n"
                                           "    case 1: {\n        copy[0](3, 4);\n    }\n    }",
                                    prefix="extern int n;\n"), {"copy"})

    def test_without_the_element_type_the_binding_refuses_as_before(self):
        refusal = (None, "{name} is used other than as a direct call through its declared type")
        with mock.patch.object(semantics, "table_binding", lambda *_: refusal):
            self.assertIn("other than as a direct call",
                          signature(CONST, "const Callback *copy = g_cb;\n    copy[0](0, 5);"))


REAL = indirect.REAL
STRIPPED = indirect.STRIPPED


class ExecutorTests(unittest.TestCase):
    def test_the_record_names_the_bound_local(self):
        preprocessed = indirect.source(CONST, "const Callback *copy = g_cb;\n    copy[0](0, 5);")
        (result,) = indirect.compare(preprocessed=preprocessed)
        self.assertEqual(result[-1], ["g_cb as 2 arguments, bound in the source to the local `copy`"])
        self.assertIn("indirect calls typed by declaration: g_cb as 2 arguments, bound in the source to the "
                      "local `copy`", semantics.record(SYMBOL, [result]))
        # a direct call keeps its text
        (result,) = indirect.compare()
        self.assertEqual(result[-1], ["g_cb as 2 arguments"])

    def test_the_executor_still_proves_the_target(self):
        # the thunk register loaded from somewhere other than a word of the table
        real = REAL.replace("ldr\tr2, .L3+4\n\tldr\tr2, [r2]", "mov\tr2, r4")
        preprocessed = indirect.source(CONST, "const Callback *copy = g_cb;\n    copy[0](0, 5);")
        with self.assertRaises(semantics.SemanticError) as caught:
            indirect.compare(real, real.replace("ldrb\tr1, [r3]\n\t", ""), preprocessed)
        self.assertIn("is not a word loaded from a typed function-pointer object", str(caught.exception))


@unittest.skipUnless(Path(os.path.expandvars(match.DEFAULT_CC)).is_file() and
                     shutil.which("cpp") and shutil.which("arm-none-eabi-as") and
                     shutil.which("arm-none-eabi-objcopy"), "fixed compiler required")
class CompiledTableLocalTests(unittest.TestCase):
    """through agbcc: 08140310's two bindings pass; the same calls through a copied pointer do not"""

    DECLARATIONS = ("typedef void (*Copier)(void *destination, const void *source, u32 size);\n"
                    "typedef void (*Filler)(void *destination, u32 size, u32 value);\n"
                    "extern Filler const g_fillers[];\nextern Copier const g_copiers[];\n"
                    "extern u8 g_buffer[];\nextern u8 g_palette[];\n")

    @classmethod
    def setUpClass(cls):
        cls.directory = tempfile.TemporaryDirectory()
        cls.root = Path(cls.directory.name)
        entry = plausible.volatile_allow_entries()[0]
        for name in ("config", "src", "include"):
            (cls.root / name).mkdir()
        (cls.root / "config" / "data_symbols.json").write_text(json.dumps({entry["symbol"]: entry["address"]}))
        declaration = entry["declaration"].replace("; ", ";\n    ")
        (cls.root / entry["header"]).write_text(fixtures.HEADER.format(declaration=declaration))

    @classmethod
    def tearDownClass(cls):
        cls.directory.cleanup()

    def check(self, body):
        (self.root / "src" / "08028C34.c").write_text(
            '#include "control_flags.h"\ntypedef unsigned int u32;\n' + self.DECLARATIONS +
            "void func_08028C34(u32 fade)\n{\n" + body + "\n}\n")
        with mock.patch.dict(os.environ, FFTA_ROM=str(self.root / "baserom.bin")):
            return match.allowlisted_volatile_semantics(self.root, 0x08028C34)

    BODY = (f"    const Copier *copy = g_copiers;\n\n    {SYMBOL}.bldy_lo = fade;\n"
            "    copy[0](g_buffer, g_palette, 0x20);\n    if (fade == 0) {\n"
            "        const Filler *fill = g_fillers;\n        const Copier *copy;\n\n"
            "        fill[0](g_buffer + 0x100, 0x200, 0xFF);\n        fill[0](g_buffer, 0x200, 0xFF);\n"
            "        copy = g_copiers;\n        copy[0](g_buffer, g_palette, 0x200);\n    }")

    def test_the_bound_locals_pass(self):
        (record,) = self.check(self.BODY)
        self.assertIn("g_copiers as 3 arguments, bound in the source to the local `copy`", record)
        self.assertIn("g_fillers as 3 arguments, bound in the source to the local `fill`", record)

    def test_neighbouring_spellings_are_refused(self):
        for old, new in (("const Copier *copy = g_copiers;", "const Copier *copy = &g_copiers[0];"),
                         ("const Copier *copy = g_copiers;", "Copier const *copy = g_copiers; copy++;"),
                         ("copy = g_copiers;", "copy = g_copiers; g_palette[0] = (u32)copy;")):
            with self.subTest(new=new), self.assertRaises(semantics.SemanticError) as caught:
                self.check(self.BODY.replace(old, new, 1))
            self.assertIn("other than", str(caught.exception))


if __name__ == "__main__":
    unittest.main()
