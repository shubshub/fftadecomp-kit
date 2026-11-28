"""zero-length-member: an unread zero-length array member in a type used only for stack objects is steering.

080E1EE0's steering variant added `u8 end[0];` to a stack struct `{ u16 first; u16 second; u32 word; }` so that
agbcc gives it BLKmode instead of DImode; nothing reads the member and nothing of it is in the ROM.  A type the
file reaches through a pointer, a parameter, a cast, an extern or a file-scope object is the layout of data that
lives elsewhere, and an unread trailing member documents it (the merged and parked sources have such types), so
those are never flagged.
"""
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
TOOLS = Path(__file__).resolve().parents[1] / "tools"
sys.path.insert(0, str(TOOLS))
import plausible
import translation_unit
import argparse
import io
from contextlib import redirect_stdout
from unittest.mock import patch
sys.path.insert(0, str(Path(__file__).resolve().parent))
import match
import test_inert_collapse as fixtures
import test_addressed_signed_runtime_profile as addressed_fixtures

# rv-plaus's variants: the 080E1EE0 stack struct with its trailing member spelt each way
ZL = """#define ZERO 0
extern void use(void *, int);
void func_08010000(int a, int b, int c)
{
    struct { unsigned short first; unsigned short second; unsigned int word; MEMBER } fill;
    fill.first = a;
    fill.second = b;
    fill.word = c;
    use(&fill.second, fill.first + fill.word);
}
"""

TYPES = "typedef unsigned char u8;\ntypedef unsigned short u16;\ntypedef unsigned int u32;\n"
STEERED = TYPES + """extern void func_08141868(u32 *word, const void *destination, u32 control);
u32 func_080E1EE0(void)
{
    struct {
        u16 first;
        u16 second;
        u32 word;
        u8 end[0];
    } fill;
    u16 *first = &fill.first;
    u16 *second = &fill.second;

    *first = 0;
    *second = 0;
    fill.word = 0;
    func_08141868(&fill.word, 0, 0x01000010);
    return fill.first;
}
"""


def flagged(text):
    return [(line, rule) for line, rule, _, _ in plausible.check_text(text, data_symbols={})
            if rule == "zero-length-member"]


def line_of(text, needle):
    return text[:text.index(needle)].count("\n") + 1


class ZeroLengthMemberTests(unittest.TestCase):
    def test_the_steered_stack_struct_is_flagged(self):
        self.assertEqual(flagged(STEERED), [(line_of(STEERED, "end[0]"), "zero-length-member")])
        self.assertEqual(flagged(STEERED.replace("        u8 end[0];\n", "")), [])

    def test_a_stack_only_type_is_flagged_however_it_is_spelt(self):
        for text in (
                "void f(void) { struct { u16 a; u32 w; u8 end[0]; } fill; fill.a = 1; }\n",
                "void f(void) { struct { u16 a; u8 end[]; } fill; fill.a = 1; }\n",
                "void f(void) { struct { u16 a; u8 end[0x0]; } fill; fill.a = 1; }\n",
                "void f(void) { union { u32 w; u8 end[0]; } fill; fill.w = 1; }\n",
                "typedef struct { u16 a; u32 w; u8 end[0]; } Fill;\nvoid f(void) { Fill fill; fill.a = 1; }\n",
                "typedef struct { u16 a; u32 w; u8 end[0]; } Fill;\nvoid f(void) { Fill fill[2]; fill[0].a = 1; }\n",
                "typedef struct { u16 a; u32 w; u8 end[0]; } Fill;\nvoid f(void) { Fill fill = {0}; fill.a = 1; }\n",
                # sizeof creates no object
                "typedef struct { u16 a; u32 w; u8 end[0]; } Fill;\nvoid f(u32 *x) { Fill fill; *x = sizeof(Fill); }\n",
                "struct Fill { u16 a; u32 w; u8 end[0]; };\nvoid f(void) { struct Fill fill; fill.a = 1; }\n",
                "void f(void) { typedef struct { u16 a; u8 end[0]; } Fill; Fill fill; fill.a = 1; }\n",
                # a nested body is judged once, with its outermost aggregate
                "void f(void) { struct { struct { u16 a; u8 end[0]; } inner; u16 b; } outer; outer.b = 1; }\n"):
            with self.subTest(text=text):
                text = TYPES + text
                self.assertEqual(flagged(text), [(line_of(text, "end["), "zero-length-member")])

    def test_a_member_that_is_read_or_a_type_reached_elsewhere_is_not(self):
        for text in (
                # the member is named
                "void f(void) { struct { u16 a; u8 end[0]; } fill; fill.end[0] = 1; }\n",
                "typedef struct { u16 a; u8 end[0]; } Fill;\nvoid f(u8 **p) { Fill fill; *p = fill.end; }\n",
                "typedef struct { u16 a; u8 end[0]; } Fill;\n"
                "void f(u32 *x) { Fill fill; fill.a = 1; *x = __builtin_offsetof(Fill, end); }\n",
                # the type is reached through a pointer, a parameter, a cast, an extern or a global
                "void f(void *p) { struct { u16 a; u8 end[0]; } *q = p; q->a = 1; }\n",
                "typedef struct { u16 a; u8 end[0]; } Fill;\nvoid f(Fill *p) { Fill fill; fill.a = p->a; }\n",
                "typedef struct { u16 a; u8 end[0]; } Fill;\nvoid f(void *p) { Fill fill; fill.a = ((Fill *)p)->a; }\n",
                "typedef struct { u16 a; u8 end[0]; } Fill;\nextern Fill g_fill;\nvoid f(void) { Fill fill; fill.a = 1; }\n",
                "struct Fill { u16 a; u8 end[0]; } g_fill;\nvoid f(void) { struct Fill fill; fill.a = 1; }\n",
                "typedef struct { u16 a; u8 end[0]; } Fill;\nFill g_fill;\nvoid f(void) { g_fill.a = 1; }\n",
                "void f(void) { static struct { u16 a; u8 end[0]; } fill; fill.a = 1; }\n",
                "typedef struct { u16 a; u8 end[0]; } Fill;\nvoid f(void) { static Fill fill; fill.a = 1; }\n",
                "typedef struct { u16 a; u8 end[0]; } Fill;\n"
                "void f(void *p) { Fill fill; Fill *q = p; fill.a = q->a; }\n",
                "typedef struct { u16 a; u8 end[0]; } Fill;\n"
                "void f(void) { void g(Fill x); Fill fill; fill.a = 1; g(fill); }\n",
                "typedef struct { u16 a; u8 end[0]; } Inner;\n"
                "void f(void) { struct { Inner inner; u16 b; } outer; outer.b = 1; }\n",
                # a nested type reached through a pointer, or nested in a static object
                "void f(void *p) { struct { struct In { u16 a; u8 end[0]; } inner; u16 b; } outer;\n"
                "    struct In *q = p; outer.b = q->a; }\n",
                "void f(void) { static struct { struct { u16 a; u8 end[0]; } inner; u16 b; } outer; outer.b = 1; }\n",
                # no object at all
                "typedef struct { u16 a; u8 end[0]; } Fill;\nvoid f(void) { }\n"):
            with self.subTest(text=text):
                self.assertEqual(flagged(TYPES + text), [])

    def test_the_merged_and_parked_layout_types_are_not_flagged(self):
        # reduced from src/08005C54.c, Parked/080CCFB8 and src/080D5E80.c: unread or read trailing members of
        # types reached through a parameter
        for text in (
                "typedef struct { u16 count; u8 *buffer; u8 entries[0]; } TransferPayload;\n"
                "u8 f(TransferPayload *state) { return state->count; }\n",
                "typedef struct { u8 unknown_00[7]; u8 category; u8 flags[0]; /* +0x08 */ } Unit;\n"
                "u8 f(Unit *unit) { const u8 *flags = (const u8 *)unit + 8; return flags[0] + unit->category; }\n",
                "struct Resource { u16 flags; u16 offset; u8 data[0]; } __attribute__((packed));\n"
                "const void *f(const struct Resource *header) { return header->data; }\n"):
            with self.subTest(text=text):
                self.assertEqual(flagged(TYPES + text), [])

    def test_a_zero_bound_is_flagged_however_it_is_written(self):
        for member in ("unsigned char end[0];", "unsigned char end[0u];", "unsigned char end[0UL];",
                       "unsigned char end[1 - 1];", "unsigned char pad0,end[0];", "unsigned char end[00];",
                       "unsigned char end[0x0u];", "unsigned char end[(0)];", "unsigned char end[2 >> 2];",
                       "unsigned char end[3 & 4];", "unsigned char end[1][0];", "unsigned char end[0][4];",
                       "unsigned char end[ZERO][0];", "unsigned char (end[0]);", "unsigned char (end)[0];",
                       "unsigned char *end[0];", "unsigned char end[0] __attribute__((aligned(4)));",
                       "unsigned char end [ 0 ] ;", "unsigned char end[sizeof one[0]][0];",
                       "unsigned int bits : 1; unsigned char end[0];",
                       "unsigned int bits : 1, end2 : 2; unsigned char end[0];"):
            with self.subTest(member=member):
                text = "static const unsigned char one[1];\n" + ZL.replace("MEMBER", member)
                self.assertEqual(flagged(text), [(line_of(text, "struct {"), "zero-length-member")])

    def test_a_nonzero_or_unknown_bound_is_not_flagged_here(self):
        # a bound that names anything is the compiler's to size (match.py's unit check): a macro may be defined
        # either way under #if, or redefined, and the file cannot say which
        for member in ("", "unsigned char end[1];", "unsigned char end[1u];", "unsigned char end[2 - 1];",
                       "unsigned char end[2][3];", "unsigned char end[ZERO];", "unsigned char end[ZERO + 1];",
                       "unsigned char end[4 * ZERO];", "unsigned char end[ZERO][2];",
                       "unsigned char end[sizeof one[0] - 1];", "unsigned char end['a' - 'a'];",
                       "unsigned char end[HEADER_ZERO];", "unsigned char end[sizeof(int) - 4];",
                       "unsigned char end[(int)0];", "unsigned char end[Z(1)];", "unsigned char end[1 ? 0 : 1];",
                       "unsigned char end[1 / 0];", "unsigned char end[~0 + 1];",
                       "unsigned char end[0x80000000u * 2];", "unsigned char end[08];"):
            with self.subTest(member=member):
                self.assertEqual(flagged(ZL.replace("MEMBER", member)), [])
        # not array members: a pointer to an array, and subscripts in a bit-field width or an attribute
        for member in ("unsigned char (*end)[0];", "unsigned int bits : sizeof one[0];",
                       "unsigned int bits : 1 ? sizeof one[0] : 2, more : 3;",
                       "unsigned int word2 __attribute__((aligned(sizeof one[0])));"):
            with self.subTest(member=member):
                text = "static const unsigned char one[1];\n" + ZL.replace("MEMBER", member)
                self.assertEqual(flagged(text), [])
        # the array of one has no zero-length member at all (rv-plaus's zl_array1)
        text = ("extern void use(void *, int);\nvoid f(int a, int b, int c)\n{\n"
                "    struct { unsigned short first; unsigned short second; unsigned int word; } fill[1];\n"
                "    fill[0].first = a;\n    use(&fill[0].second, fill[0].first);\n}\n")
        self.assertEqual(flagged(text), [])

    def test_constant_values(self):
        for expression, value in (
                ("0u", 0), ("0x10UL", 16), ("010", 8), ("08", None), ("7 / 2", 3), ("7 % 2", 1), ("1 / 0", None),
                ("1 % 0", None), ("1 << 32", None), ("4 >> 32", None), ("-0", 0),
                # a negative value, a wrap or an overflow is left to the compiler: int and unsigned disagree there
                ("-7 / 2", None), ("-1u / 2", None), ("~0 + 1", None), ("0xFFFFFFFFu + 1", None),
                ("0x80000000u * 2", None), ("1 << 31", None), ("0 - 1 + 1", None),
                ("!1", None), ("1 == 0", None), ("2 ** 3", None),
                ("(1 | 2) ^ 3", 0), ("6 & 1", 0), ("4 >> 3", 0), ("0 * 4", 0),
                # names and nested subscripts
                ("ZERO", None), ("ZERO - ZERO", None), ("sizeof(int)", None), ("(int)0", None),
                ("sizeof one[0] - 1", None), ("x[0]", None), ("", None), ("1.0", None), ("1 ? 0 : 1", None)):
            with self.subTest(expression=expression):
                self.assertEqual(plausible.constant_value(expression), value)

    def test_the_pedantic_diagnostics_are_parsed(self):
        output = ("src/08010000.c: In function `func_08010000':\n"
                  "src/08010000.c:6: warning: ANSI C forbids zero-size array `end'\n"
                  "include/zero.h:3: ANSI C forbids zero-size array `tail'\n"
                  "src/08010000.c:7: warning: ANSI C forbids something else `end'\n"
                  "src/08010000.c:8: warning: structure has no members\n"
                  "src/08010000.c:9: union has no members\n"
                  "src/08010000.c:10: warning: structure has no named members\n")
        self.assertEqual(translation_unit.diagnostics(output),
                         [("src/08010000.c", 6, "end"), ("include/zero.h", 3, "tail"), ("src/08010000.c", 8, None),
                          ("src/08010000.c", 9, None)])


def unit(*files):
    """a preprocessed unit of (name, text) files, with cpp's line markers"""
    return "".join(f'# 1 "{name}"\n{text}' for name, text in files)


ARRAY = "src/a.c:{line}: warning: ANSI C forbids zero-size array `{name}'\n"
EMPTY = "src/a.c:{line}: warning: structure has no members\n"


class UnitZeroSizeTests(unittest.TestCase):
    """translation_unit.zero_size_candidates over a preprocessed unit and the diagnostics agbcc gives for it
    (whether anything reads a candidate is the compiler's to say: CompiledBoundTests)"""

    def found(self, text, output, files=None):
        return [found[:3] for found in
                translation_unit.zero_size_candidates(unit(*(files or [("src/a.c", text)])), output)]

    def test_every_spelling_the_compiler_sizes_is_found(self):
        stack = "void f(void) {\n    struct { unsigned short a; MEMBER } fill;\n    fill.a = 1;\n}\n"
        for head, member, output in (
                # rv-plaus's probes: a typedef of a zero-size array, a struct of only zero-size members, an empty struct
                ("typedef unsigned char Empty[0];\n", "Empty end;", ARRAY.format(line=1, name="Empty")),
                ("struct Z { unsigned char e[0]; };\n", "struct Z end;", ARRAY.format(line=1, name="e")),
                ("\n", "struct { } end;", EMPTY.format(line=3)),
                # through a second typedef, an array of the zero-size type, a typedef'd empty struct
                ("typedef unsigned char Empty[0];\ntypedef Empty Again;\n", "Again end;",
                 ARRAY.format(line=1, name="Empty")),
                ("typedef unsigned char Empty[0];\n", "Empty end[3];", ARRAY.format(line=1, name="Empty")),
                ("typedef struct { } Nothing;\n", "Nothing end;", EMPTY.format(line=1)),
                ("union U { struct Z { unsigned char e[0]; } z; };\n", "union U end;", ARRAY.format(line=1, name="e")),
                # a tag declaration in a body declares no member
                ("struct Z { unsigned char e[0]; struct W; };\n", "struct Z end;", ARRAY.format(line=1, name="e")),
                # a bound behind a macro: the unit has it expanded, agbcc sized it
                ("\n", "unsigned char end[N];", ARRAY.format(line=3, name="end")),
                ("\n", "unsigned char *end[0];", ARRAY.format(line=3, name="end")),
                ("\n", "unsigned char (end)[0];", ARRAY.format(line=3, name="end")),
                # only the named array on the diagnosed line
                ("\n", "unsigned char other[4]; unsigned char end[0];", ARRAY.format(line=3, name="end"))):
            with self.subTest(head=head, member=member):
                text = head + stack.replace("MEMBER", member)
                self.assertEqual(self.found(text, output), [("src/a.c", line_of(text, member), "end")])
        # an empty struct inside a struct with another member: only the empty one is zero-size, and its member x
        text = "\n" + stack.replace("MEMBER", "struct { struct { } x; int b; } end;")
        self.assertEqual(self.found(text, EMPTY.format(line=3)), [("src/a.c", 3, "x")])

    def test_a_pointer_a_nonzero_size_or_another_declaration_is_not(self):
        stack = "void f(void) {\n    struct { unsigned short a; MEMBER } fill;\n    fill.a = 1;\n}\n"
        for head, member, output in (
                ("typedef unsigned char Empty[0];\n", "Empty *end;", ARRAY.format(line=1, name="Empty")),
                ("\n", "unsigned char (*end)[0];", ARRAY.format(line=3, name="end")),
                ("struct Z { unsigned char e[0]; unsigned short b; };\n", "struct Z end;", ARRAY.format(line=1, name="e")),
                ("\n", "struct { int : 3; } end;", "src/a.c:3: warning: structure has no named members\n"),
                # the diagnostic names another declaration: a local array, or a member of a pointer-reached type
                ("void g(void) { unsigned char end[0]; }\n", "unsigned char end[4];", ARRAY.format(line=1, name="end")),
                ("struct R { unsigned short a; unsigned char end[0]; };\nvoid h(struct R *r);\n",
                 "unsigned char end[4];", ARRAY.format(line=1, name="end")),
                # an empty struct the diagnostic does not name
                ("struct E { };\n", "struct { } end;", EMPTY.format(line=1)),
                # no diagnostic at all
                ("typedef unsigned char Empty[1];\n", "Empty end;", "")):
            with self.subTest(head=head, member=member):
                self.assertEqual(self.found(head + stack.replace("MEMBER", member), output), [])

    def test_a_candidate_is_deleted_whole_or_as_one_declarator(self):
        stack = "void f(void) {\n    struct { unsigned short a; MEMBER } fill;\n    fill.a = 1;\n}\n"
        for member, left in (("unsigned char end[0];", ""), ("unsigned char pad, end[0];", "unsigned char pad;"),
                             ("unsigned char end[0], pad;", "unsigned char pad;"),
                             ("unsigned char *end[0], *pad;", "unsigned char *pad;"),
                             ("struct { } end;", "")):
            with self.subTest(member=member):
                text = "\n" + stack.replace("MEMBER", member)
                output = EMPTY.format(line=3) if "{ }" in member else ARRAY.format(line=3, name="end")
                preprocessed = unit(("src/a.c", text))
                ((_, _, name, start, stop),) = translation_unit.zero_size_candidates(preprocessed, output)
                deleted = preprocessed[:start] + " " * (stop - start) + preprocessed[stop:]
                self.assertEqual("".join(deleted.split()), "".join(unit(("src/a.c", "\n" + stack.replace(
                    "MEMBER", left))).split()))

    def test_the_unread_and_stack_only_tests_hold_for_the_whole_unit(self):
        header = "struct H { unsigned short a; unsigned char end[0]; };\n"
        local = "void f(void) {\n    struct H fill;\n    fill.a = 1;\n}\n"
        output = "include/h.h:1: warning: ANSI C forbids zero-size array `end'\n"
        # a header's type used only as a local of the source: the header residual of the file-at-a-time scan
        self.assertEqual(self.found(None, output, [("include/h.h", header), ("src/a.c", local)]),
                         [("include/h.h", 1, "end")])
        for source in ("void g(struct H *p);\n" + local, "struct H g_h;\n" + local):
            with self.subTest(source=source):
                self.assertEqual(self.found(None, output, [("include/h.h", header), ("src/a.c", source)]), [])

    def test_the_command_line_refuses_it(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "steered.c"
            path.write_text(STEERED)
            run = subprocess.run([sys.executable, str(TOOLS / "plausible.py"), "--strict", str(path)],
                                 capture_output=True, text=True, cwd=directory,
                                 env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))
            self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
            self.assertIn("zero-length-member", run.stdout)



A = 0x08010000
HEADER_ZL = """#include "zero.h"
extern void use(void *, int);
void func_08010000(int a, int b, int c)
{
    struct { unsigned short first; unsigned short second; unsigned int word; MEMBER } fill;
    fill.first = a;
    fill.second = b;
    fill.word = c;
    use(&fill.second, fill.first + fill.word);
}
"""

# a leaf (match.py needs a callee index for a call) storing through a parameter
HEADER_LEAF = """#include "zero.h"
void func_08010000(unsigned int *out, int a, int b, int c)
{
    struct { unsigned short first; unsigned short second; unsigned int word; MEMBER } fill;
    fill.first = a;
    fill.second = b;
    fill.word = c;
    *out = fill.first + fill.second + fill.word;
}
"""


@unittest.skipUnless(fixtures.COMPILER, "agbcc, cpp and binutils are needed")
class CompiledBoundTests(unittest.TestCase):
    """a bound only the compiler can size: match.py compiles the unit with -pedantic"""

    def root(self, member, header):
        root = fixtures.scratch(self, "zero_size_")
        fixtures.tree(root, HEADER_ZL.replace("MEMBER", member))
        (root / "include/zero.h").write_text(header)
        return root

    def test_a_zero_the_header_supplies_is_found(self):
        line = line_of(HEADER_ZL, "MEMBER")
        for member, header in (("unsigned char end[HEADER_ZERO];", "#define HEADER_ZERO 0\n"),
                               ("unsigned char end[NONE];", "enum { NONE };\n"),
                               ("unsigned char end[sizeof(int) - 4];", "\n"),
                               ("unsigned char end[(int)0];", "\n")):
            with self.subTest(member=member):
                root = self.root(member, header)
                findings = match.unit_findings(root, A)
                self.assertEqual(len(findings), 1, findings)
                self.assertTrue(findings[0].startswith(f"src/{A:08X}.c:{line}: ERROR: zero-length-member: `end`"),
                                findings)
                self.assertEqual(match.unit_check(root, A, None), findings[0])
        # rv-plaus's probes through a typedef, a struct of zero-size members and an empty struct, in a header
        for member, header in (("Empty end;", "typedef unsigned char Empty[0];\n"),
                               ("struct Z end;", "struct Z { unsigned char e[0]; };\n"),
                               ("struct { } end;", "\n")):
            with self.subTest(member=member):
                findings = match.unit_findings(self.root(member, header), A)
                self.assertEqual(len(findings), 1, findings)
                self.assertTrue(findings[0].startswith(f"src/{A:08X}.c:{line}: ERROR: zero-length-member: `end`"),
                                findings)
        # a header's struct used only as the source's local
        root = fixtures.scratch(self, "zero_size_")
        fixtures.tree(root, HEADER_ZL.replace("struct { unsigned short first; unsigned short second; unsigned int word; MEMBER }",
                                              "struct H"))
        (root / "include/zero.h").write_text("struct H { unsigned short first; unsigned short second; "
                                             "unsigned int word; unsigned char end[0]; };\n")
        (finding,) = match.unit_findings(root, A)
        self.assertTrue(finding.startswith("include/zero.h:1: ERROR: zero-length-member: `end`"), finding)

    def test_a_unit_larger_than_one_argument_is_judged(self):
        # a unit is mostly shared headers: one of over 200 KB, more than Linux lets one argument carry (128 KiB),
        # is written to the pedantic and the deletion compiles without a command line carrying it
        bulk = "".join(f"extern int unknown_{index:05d};\n" for index in range(8000))
        self.assertGreater(len(bulk), 200_000)
        line = line_of(HEADER_ZL, "MEMBER")
        findings = match.unit_findings(self.root("unsigned char end[HEADER_ZERO];", "#define HEADER_ZERO 0\n" + bulk),
                                       A)
        self.assertEqual(len(findings), 1, findings)
        self.assertTrue(findings[0].startswith(f"src/{A:08X}.c:{line}: ERROR: zero-length-member: `end`"), findings)
        self.assertEqual(match.unit_findings(self.root("unsigned char end[1];", bulk), A), [])
        root = self.root("unsigned char end[HEADER_ZERO];", "#define HEADER_ZERO 0\n" + bulk)
        self.assertEqual(match.unit_check(root, A, None), findings[0])

    def test_the_census_probes_are_found(self):
        # rv-plaus's census probes: every one is a zero-size array to agbcc, and none is decided in the file
        line = line_of(HEADER_ZL, "MEMBER")
        for member, header in (
                ("unsigned char end[N];", "#if 1\n#define N 0\n#else\n#define N 1\n#endif\n"),
                ("unsigned char end[N];", "#ifdef UNDEFINED_THING\n#define N 1\n#else\n#define N 0\n#endif\n"),
                ("unsigned char end[N];", "#define N 0\n#undef N\n#define N 1\n#undef N\n#define N 0\n"),
                ("unsigned char end[sizeof one[0] - 1];", "static const unsigned char one[1];\n"),
                ("unsigned char end[Z(1)];", "#define Z(x) 0\n"),
                ("unsigned char end['a' - 'a'];", "\n")):
            with self.subTest(member=member, header=header):
                root = self.root(member, header)
                findings = match.unit_findings(root, A)
                self.assertEqual(len(findings), 1, findings)
                self.assertTrue(findings[0].startswith(f"src/{A:08X}.c:{line}: ERROR: zero-length-member: `end`"),
                                findings)
        # the same macros in the source itself (rv-plaus's zc_cond_macro): undecided, and found
        root = fixtures.scratch(self, "zero_size_")
        fixtures.tree(root, "#if 1\n#define N 0\n#else\n#define N 1\n#endif\n" +
                      HEADER_ZL.replace("MEMBER", "unsigned char end[N];"))
        (root / "include/zero.h").write_text("\n")
        (finding,) = match.unit_findings(root, A)
        self.assertIn("zero-length-member: `end`", finding)

    def test_a_nonzero_bound_or_a_read_member_is_not(self):
        for member, header, source in (
                ("unsigned char end[HEADER_ZERO];", "#define HEADER_ZERO 1\n", HEADER_ZL),
                ("unsigned char end[NONE];", "enum { ZERO, NONE };\n", HEADER_ZL),
                ("unsigned char end[HEADER_ZERO];", "#define HEADER_ZERO 0\n",
                 HEADER_ZL.replace("fill.word = c;", "fill.word = c + fill.end[0];"))):
            with self.subTest(member=member, header=header):
                root = fixtures.scratch(self, "zero_size_")
                fixtures.tree(root, source.replace("MEMBER", member))
                (root / "include/zero.h").write_text(header)
                self.assertEqual(match.unit_findings(root, A), [])
                self.assertIsNone(match.unit_check(root, A, None))

    def test_a_diagnostic_decides_only_its_own_member(self):
        # agbcc names every zero-size array: one in a type reached through a pointer, or one in the header at the
        # same line number, is not the undecided member of the same name
        reached = HEADER_ZL.replace("extern void use(void *, int);\n",
                                    "typedef struct { unsigned short a; unsigned char end[0]; } Ref;\n"
                                    "extern void use(void *, int);\nextern void take(Ref *);\n")
        for source, header in ((reached, "#define HEADER_ZERO 1\n"),
                               (HEADER_ZL, "#define HEADER_ZERO 1\n\n\n\nstruct H { unsigned char end[0]; };\n")):
            with self.subTest(header=header):
                self.assertEqual(line_of(HEADER_ZL, "MEMBER"), 5)
                root = fixtures.scratch(self, "zero_size_")
                fixtures.tree(root, source.replace("MEMBER", "unsigned char end[HEADER_ZERO];"))
                (root / "include/zero.h").write_text(header)
                self.assertEqual(match.unit_findings(root, A), [])

    def test_the_compiler_decides_what_is_read(self):
        # rv-plaus's zc_name_collision: another struct's `end` is read, which a name search took for this one
        collision = ("struct Other { int end; };\nint other(struct Other *o) { return o->end; }\n" +
                     HEADER_ZL.replace("MEMBER", "unsigned char end[0];"))
        root = fixtures.scratch(self, "zero_size_")
        fixtures.tree(root, collision)
        (root / "include/zero.h").write_text("\n")
        (finding,) = match.unit_findings(root, A)
        self.assertTrue(finding.startswith(f"src/{A:08X}.c:{line_of(collision, 'end[0]')}: ERROR: zero-length-member"),
                        finding)
        # read, through the member itself or offsetof: the unit does not compile without it
        for source in (collision.replace("fill.word = c;", "fill.word = c + fill.end[0];"),
                       collision.replace("fill.word = c;", "fill.word = c + (unsigned int)&((__typeof__(fill) *)0)->end;")):
            with self.subTest(source=source):
                (root / f"src/{A:08X}.c").write_text(source)
                self.assertEqual(match.unit_findings(root, A), [])
        # one of several declarators, first or later, is deleted alone
        for member in ("unsigned char pad, end[0];", "unsigned char end[0], pad;"):
            with self.subTest(member=member):
                (root / f"src/{A:08X}.c").write_text(HEADER_ZL.replace("MEMBER", member))
                (finding,) = match.unit_findings(root, A)
                self.assertIn("zero-length-member: `end`", finding)

    def test_a_pedantic_error_still_reads_the_unit(self):
        # 080D499C's non-constant initialiser of an automatic array is an error under -pedantic; the unit still
        # parses, so nothing is found in it, and a zero-size member after it still is
        initialised = ("extern unsigned short g_flags[];\n"
                       "short func_08010000(unsigned char a, unsigned char b)\n{\n"
                       "    short offsets[2][2] = {{g_flags[5], g_flags[6]}, {g_flags[7], g_flags[8]}};\n"
                       "    return offsets[a][b];\n}\n")
        root = fixtures.scratch(self, "zero_size_")
        fixtures.tree(root, initialised)
        self.assertEqual(match.unit_findings(root, A), [])
        self.assertIsNone(match.unit_check(root, A, None))
        member = initialised + ("void func_08010004(int a)\n{\n    struct { unsigned short first; unsigned char end[0]; } "
                                "fill;\n    fill.first = a;\n}\n")
        (root / f"src/{A:08X}.c").write_text(member)
        (finding,) = match.unit_findings(root, A)
        self.assertTrue(finding.startswith(f"src/{A:08X}.c:{line_of(member, 'end[0]')}: ERROR: zero-length-member"),
                        finding)

    def test_a_crash_is_a_failure(self):
        # agbcc crashed on some units under -fsyntax-only: any exit status but 0 or 1 fails the check
        root = self.root("", "\n")
        real = match.Runner.sh

        def crashing(runner, command):
            return "Segmentation fault\nagbcc exit 139\n" if " -pedantic " in command else real(runner, command)
        with patch.object(match.Runner, "sh", crashing):
            with self.assertRaisesRegex(RuntimeError, "agbcc .*-pedantic failed"):
                match.unit_findings(root, A)
            self.assertRegex(match.unit_check(root, A, None), r"^unit check: agbcc .*-pedantic failed")

    def test_every_unit_is_compiled(self):
        # the check runs on every source, with no prefilter: a failing compile is a finding
        root = self.root("", "\n")
        self.assertEqual(match.unit_findings(root, A), [])
        with patch.object(match, "preprocess_source", side_effect=RuntimeError("ran")):
            self.assertEqual(match.unit_check(root, A, None), "unit check: ran")

    def test_main_refuses_the_identical_source(self):
        root = fixtures.scratch(self, "zero_size_")
        fixtures.tree(root, HEADER_LEAF.replace("MEMBER", "unsigned char end[HEADER_ZERO];"))
        (root / "include/zero.h").write_text("#define HEADER_ZERO 0\n")
        args = argparse.Namespace(cc=match.DEFAULT_CC, cpp=match.DEFAULT_CPP, assembler=match.DEFAULT_AS,
                                  objcopy=match.DEFAULT_OBJCOPY, linker=match.DEFAULT_LD, flags=match.DEFAULT_FLAGS)
        runner = match.Runner(args.cc, "Ubuntu", match.DEFAULT_WSL_PATH, root=str(root))
        with runner.workspace() as workspace:
            _, text, image = match.compile_object(runner, workspace, args, str(root), A, f"src/{A:08X}.c")
        (symbol,) = [item for item in image["symbols"] if item["name"] == f"func_{A:08X}"]
        data = text[:symbol["size"]]
        mapping, index = addressed_fixtures.indexes(
            [{"rom": f"0x{A:08X}", "end": f"0x{A + len(data):08X}", "mode": "thumb", "instrs": len(data) // 2}])
        (root / "config/functions.json").write_bytes(mapping)
        (root / "symbols/functions.txt").write_bytes(index)
        rom = bytearray(A - match.ROM_BASE + 0x100)
        rom[A - match.ROM_BASE:A - match.ROM_BASE + len(data)] = data
        (root / "baserom.bin").write_bytes(bytes(rom))
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            status, output = fixtures.run_main(["--root", str(root), f"{A:08X}"])
        output = f"{output}\n{status}"
        self.assertNotIn("verdict MATCH", output)
        self.assertIn("zero-length-member: `end` is a zero-size member (agbcc -pedantic)", output)
        self.assertIn("bytes   identical", output)
        self.assertIn("source  IMPLAUSIBLE", output)



def selector_report(address):
    """a selector's canonical MATCH report for the fixture ROM (zeros at `address`): one verification line, the ROM
    bytes the standing frame premise check reads, the plausible-source line records follow, and the verdict"""
    return (f"# match report - 0x{address:08X}\n\n* verification: `test-selector-v1`\n"
            "* ROM bytes: `00000000` (4 bytes)\n* source plausibility: plausible\n\n"
            "**MATCH - byte identical** - 4/4 bytes\n")


@unittest.skipUnless(fixtures.COMPILER, "agbcc, cpp and binutils are needed")
class SelectorUnitTests(unittest.TestCase):
    """a selector-issued source: main() hands the selector a UnitDiagnostics record in its args, a selector
    build that compiles the source as written through compile_object fills it, and issue_with_volatile_records
    judges it after the selector's MATCH"""

    def root(self, member):
        root = fixtures.scratch(self, "zero_size_selector_")
        fixtures.tree(root, HEADER_LEAF.replace("MEMBER", member))
        # the bound and the typedef are in a header: plausible.py's literal scan cannot size the member
        (root / "include/zero.h").write_text("#define HEADER_ZERO 0\ntypedef unsigned char Empty[HEADER_ZERO];\n")
        mapping, index = addressed_fixtures.indexes(
            [{"rom": f"0x{A:08X}", "end": f"0x{A + 0x40:08X}", "mode": "thumb", "instrs": 0x20}])
        (root / "config/functions.json").write_bytes(mapping)
        (root / "symbols/functions.txt").write_bytes(index)
        (root / "baserom.bin").write_bytes(bytes(A - match.ROM_BASE + 0x100))
        return root

    def selector(self, compiles, status=0, returns=0, prints=True):
        """a selector's issue: its build compiles the source through compile_object with the args it is given
        (or, with `compiles` false, builds some other way), then it writes its report and prints its verdict"""
        seen = []

        def issue(root, address, args):
            seen.append(args)
            if compiles:
                runner = match.Runner(args.cc, "Ubuntu", match.DEFAULT_WSL_PATH, root=str(root))
                with runner.workspace() as workspace:
                    match.compile_object(runner, workspace, args, str(root), address, f"src/{address:08X}.c")
            if status:
                print("verdict NOT VERIFIED - the selector refused")
                return status
            Path(root, "docs/match", f"{address:08X}.md").write_text(selector_report(address))
            if prints:
                print("bytes   identical\nverdict MATCH - byte identical")
            return returns
        return issue, seen

    def run_selector(self, root, issue):
        import owner_admission_profile
        with patch.object(owner_admission_profile, "issue", issue), \
                patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            status, output = fixtures.run_main(["--root", str(root), "--owner-runtime-profile",
                                                "restoring-owner-runtime-v1", f"{A:08X}"])
        return f"{output}\n{status}"

    def test_a_typedef_zero_size_member_is_implausible(self):
        root = self.root("Empty end;")
        issue, seen = self.selector(compiles=True)
        output = self.run_selector(root, issue)
        self.assertEqual(len(seen), 1)
        self.assertIsInstance(seen[0].unit_diagnostics, match.UnitDiagnostics)
        self.assertNotIn("verdict MATCH", output)
        self.assertIn("zero-length-member: `end` is a zero-size member (agbcc -pedantic)", output)
        self.assertIn("source    IMPLAUSIBLE", output)
        self.assertIn("bytes   identical", output)
        self.assertFalse((root / "docs/match" / f"{A:08X}.md").exists())

    def test_a_selector_that_returns_none_is_judged(self):
        for prints in (True, False):
            with self.subTest(prints=prints):
                root = self.root("Empty end;")
                issue, _ = self.selector(compiles=True, returns=None, prints=prints)
                output = self.run_selector(root, issue)
                self.assertNotIn("verdict MATCH", output)
                self.assertIn("zero-length-member: `end` is a zero-size member (agbcc -pedantic)", output)
                self.assertFalse((root / "docs/match" / f"{A:08X}.md").exists())

    def test_a_read_typedef_member_keeps_the_match(self):
        root = self.root("Empty end;")
        source = root / f"src/{A:08X}.c"
        source.write_text(source.read_text().replace("*out = fill.first", "*out = (unsigned int)fill.end + fill.first"))
        issue, _ = self.selector(compiles=True)
        output = self.run_selector(root, issue)
        self.assertIn("verdict MATCH - byte identical", output)
        self.assertNotIn("IMPLAUSIBLE", output)
        self.assertTrue((root / "docs/match" / f"{A:08X}.md").exists())

    def test_a_refused_selector_is_not_judged(self):
        root = self.root("Empty end;")
        issue, _ = self.selector(compiles=True, status=1)
        with patch.object(match, "unit_compile_findings", side_effect=AssertionError("judged")) as judged:
            output = self.run_selector(root, issue)
        judged.assert_not_called()
        self.assertIn("verdict NOT VERIFIED - the selector refused", output)

    def test_only_the_addressed_source_as_written_fills_the_record(self):
        root = self.root("Empty end;")
        args = argparse.Namespace(cc=match.DEFAULT_CC, cpp=match.DEFAULT_CPP, assembler=match.DEFAULT_AS,
                                  objcopy=match.DEFAULT_OBJCOPY, linker=match.DEFAULT_LD, flags=match.DEFAULT_FLAGS)
        runner = match.Runner(args.cc, "Ubuntu", match.DEFAULT_WSL_PATH, root=str(root))
        source = f"src/{A:08X}.c"
        for unit, rewrite in ((match.UnitDiagnostics(A + 4), None), (match.UnitDiagnostics(A), lambda text: text)):
            with runner.workspace() as workspace:
                match.compile_object(runner, workspace, argparse.Namespace(**{**vars(args), "unit_diagnostics": unit}),
                                     str(root), A, source, rewrite=rewrite)
            self.assertEqual(list(unit), [])
        unit = match.UnitDiagnostics(A)
        flags = argparse.Namespace(**{**vars(args), "unit_diagnostics": unit})
        for _ in range(2):
            with runner.workspace() as workspace:
                match.compile_object(runner, workspace, flags, str(root), A, source, thumb=False)
        (preprocessed,) = unit
        self.assertIn("Empty end;", preprocessed)
        self.assertEqual((vars(unit.args), unit.thumb), (vars(args), False))

    def test_filling_the_record_runs_no_command(self):
        # a selector that records its runner's commands (as the compiler-orphan profile's evidence does) records
        # the same commands at issue, with the record, and at replay, without it: the -pedantic pass is the
        # check's, on a runner of its own
        root = self.root("Empty end;")
        args = argparse.Namespace(cc=match.DEFAULT_CC, cpp=match.DEFAULT_CPP, assembler=match.DEFAULT_AS,
                                  objcopy=match.DEFAULT_OBJCOPY, linker=match.DEFAULT_LD, flags=match.DEFAULT_FLAGS)
        logs = []
        for unit in (match.UnitDiagnostics(A), None):
            commands = []

            class Recording(match.Runner):
                def sh(self, command):
                    commands.append(command)
                    return super().sh(command)
            runner = Recording(args.cc, "Ubuntu", match.DEFAULT_WSL_PATH, root=str(root))
            with runner.workspace() as workspace:
                given = argparse.Namespace(**{**vars(args), "unit_diagnostics": unit}) if unit is not None else args
                match.compile_object(runner, workspace, given, str(root), A, f"src/{A:08X}.c")
                logs.append([command.replace(workspace, "<workspace>") for command in commands])
            if unit is not None:
                self.assertEqual(len(unit), 1)
        self.assertEqual(logs[0], logs[1])
        self.assertFalse(any("-pedantic" in command for command in logs[0]))

    def test_a_selector_whose_report_carries_records_is_judged(self):
        # the records path: the selector's report gains the allowlisted volatile records, then the unit is judged
        record = "* allowlisted volatile: `REG_TEST` read at 0x08010000 (a test record)"
        for read in (False, True):
            with self.subTest(read=read):
                root = self.root("Empty end;")
                if read:
                    source = root / f"src/{A:08X}.c"
                    source.write_text(source.read_text().replace("*out = fill.first",
                                                                 "*out = (unsigned int)fill.end + fill.first"))
                issue, _ = self.selector(compiles=True)

                def reported(root, address, args):
                    status = issue(root, address, args)
                    Path(root, "docs/match", f"{address:08X}.md").write_text(selector_report(address))
                    return status
                args = argparse.Namespace(cc=match.DEFAULT_CC, cpp=match.DEFAULT_CPP, assembler=match.DEFAULT_AS,
                                          objcopy=match.DEFAULT_OBJCOPY, linker=match.DEFAULT_LD,
                                          flags=match.DEFAULT_FLAGS, emit=None, no_write=False, label=None,
                                          mode="thumb", unit_diagnostics=match.UnitDiagnostics(A))
                output = io.StringIO()
                with redirect_stdout(output), patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
                    try:
                        status = match.issue_with_volatile_records(reported, root, A, args, [record],
                                                                   match.source_fingerprint(root, A))
                    except SystemExit as stop:
                        status = stop.code
                text = f"{output.getvalue()}\n{status}"
                report = root / "docs/match" / f"{A:08X}.md"
                if read:
                    self.assertEqual(status, 0, text)
                    self.assertIn("verdict MATCH - byte identical", text)
                    self.assertIn(record, report.read_text())
                else:
                    self.assertNotIn("verdict MATCH", text)
                    self.assertIn("zero-length-member: `end` is a zero-size member (agbcc -pedantic)", text)
                    self.assertFalse(report.exists())

    def test_a_build_without_compile_object_is_not_judged(self):
        # the documented residual: a selector that builds some other way leaves the record empty
        root = self.root("Empty end;")
        issue, seen = self.selector(compiles=False)
        with patch.object(match, "unit_compile_findings", side_effect=AssertionError("judged")) as judged:
            output = self.run_selector(root, issue)
        judged.assert_not_called()
        self.assertEqual(list(seen[0].unit_diagnostics), [])
        self.assertIn("verdict MATCH - byte identical", output)


# match.py as status.py, regenerations and CI run it: a script, so it is __main__, while a selector's profile calls
# the compile_object of the `import match` copy it imports itself.  The profile's issue is replaced by a build that
# compiles through that copy, as every compile_object profile does; the route through main() is the real one.
SCRIPT_DRIVER = """import runpy, sys
from pathlib import Path
tools, root, address, returns = sys.argv[1], sys.argv[2], int(sys.argv[3], 16), sys.argv[4]
sys.path.insert(0, tools)
import owner_admission_profile


def issue(root, address, args):
    import match    # the profiles' copy, not the __main__ that runs
    assert match.__name__ == "match" and sys.modules["__main__"].__dict__.get("main") is not match.main
    runner = match.Runner(args.cc, "Ubuntu", match.DEFAULT_WSL_PATH, root=str(root))
    with runner.workspace() as workspace:
        match.compile_object(runner, workspace, args, str(root), address, f"src/{address:08X}.c")
    Path(root, "docs/match", f"{address:08X}.md").write_text(
        f"# match report - 0x{address:08X}\\n\\n* verification: `test-selector-v1`\\n"
        "* ROM bytes: `00000000` (4 bytes)\\n* source plausibility: plausible\\n\\n"
        "**MATCH - byte identical** - 4/4 bytes\\n")
    print("bytes   identical\\nverdict MATCH - byte identical")
    return {"zero": 0, "none": None, "one": 1}[returns]


owner_admission_profile.issue = issue
sys.argv = [tools + "/match.py", "--root", root, f"{address:08X}", "--owner-runtime-profile",
            "restoring-owner-runtime-v1"]
runpy.run_path(tools + "/match.py", run_name="__main__")
"""


@unittest.skipUnless(fixtures.COMPILER, "agbcc, cpp and binutils are needed")
class ScriptSelectorUnitTests(unittest.TestCase):
    """the selector unit check with match.py run as a script, in a process of its own"""

    def run_script(self, member, returns="zero", read=False):
        root = SelectorUnitTests.root(self, member)
        if read:
            source = root / f"src/{A:08X}.c"
            source.write_text(source.read_text().replace("*out = fill.first",
                                                         "*out = (unsigned int)fill.end + fill.first"))
        driver = root / "build/driver.py"
        driver.write_text(SCRIPT_DRIVER)
        result = subprocess.run([sys.executable, str(driver), str(TOOLS), str(root), f"{A:08X}", returns],
                                cwd=root, capture_output=True, text=True, timeout=600,
                                env={**os.environ, "FFTA_ROM": str(root / "baserom.bin")})
        return root, result.returncode, result.stdout + result.stderr

    def test_an_unread_typedef_member_is_implausible(self):
        for returns in ("zero", "none", "one"):
            with self.subTest(returns=returns):
                root, status, output = self.run_script("Empty end;", returns)
                self.assertNotEqual(status, 0, output)
                self.assertNotIn("verdict MATCH", output)
                self.assertIn("zero-length-member: `end` is a zero-size member (agbcc -pedantic)", output)
                self.assertIn("source    IMPLAUSIBLE", output)
                self.assertFalse((root / "docs/match" / f"{A:08X}.md").exists())

    def test_a_read_member_keeps_the_match(self):
        root, status, output = self.run_script("Empty end;", read=True)
        self.assertEqual(status, 0, output)
        self.assertIn("verdict MATCH - byte identical", output)
        self.assertNotIn("IMPLAUSIBLE", output)
        self.assertTrue((root / "docs/match" / f"{A:08X}.md").exists())


@unittest.skipUnless(os.environ.get("FFTA_UNIT_CHECK_ROOT") and fixtures.COMPILER,
                     "requires a decomp root with the USA game (FFTA_UNIT_CHECK_ROOT) and agbcc")
class ScriptRealSelectorTests(unittest.TestCase):
    """tools/match.py run as a script through an unmodified selector (owner_admission_profile's
    canonical-integer-scalar-source-v1 for 0x080D2EE8, rv-plaus's probe), on a copy of a decomp root's source"""

    ADDRESS = 0x080D2EE8

    def run_variant(self, probe):
        root = Path(os.environ["FFTA_UNIT_CHECK_ROOT"])
        game = fixtures.scratch(self, "zero_size_rom_")
        for name in ("include", "config", "symbols", "baserom.bin"):
            (game / name).symlink_to(root / name)
        for name in ("src", "docs/match", "build"):
            (game / name).mkdir(parents=True)
        (source,) = root.joinpath("src").rglob(f"{self.ADDRESS:08X}.c")
        text = source.read_text()
        if probe:
            head = text.index(f"func_{self.ADDRESS:08X}(void)\n{{")
            definition = text.rindex("\n", 0, head) + 1
            body = text.index("{", head) + 1
            text = (text[:definition] + "typedef unsigned char ZlProbe[0];\n\n" + text[definition:body] +
                    "\n    struct { ZlProbe end; } zl_probe;" + (" (void)zl_probe.end;" if probe == "read" else "") +
                    text[body:])
        (game / f"src/{self.ADDRESS:08X}.c").write_text(text)
        result = subprocess.run([sys.executable, str(TOOLS / "match.py"), "--root", str(game),
                                 f"{self.ADDRESS:08X}", "--owner-runtime-profile",
                                 "canonical-integer-scalar-source-v1", "--no-write"],
                                cwd=game, capture_output=True, text=True, timeout=900,
                                env={**os.environ, "FFTA_ROM": str(root / "baserom.bin")})
        return result.returncode, result.stdout + result.stderr

    def test_the_selector_source_is_judged(self):
        status, output = self.run_variant(None)
        self.assertEqual(status, 0, output)
        self.assertIn("verdict MATCH - byte identical", output)
        status, output = self.run_variant("unread")
        self.assertNotIn("verdict MATCH", output)
        self.assertIn("zero-length-member: `end` is a zero-size member (agbcc -pedantic)", output)
        status, output = self.run_variant("read")
        self.assertEqual(status, 0, output)
        self.assertIn("verdict MATCH - byte identical", output)


class RunnerWriteTests(unittest.TestCase):
    """Runner.write_binary, which writes the checked unit and compile_object's rewritten unit, writes its bytes
    exactly, the last one included, both directly and through the shell's standard input as it does under WSL"""

    DATA = bytes(range(256)) * 600 + "é}".encode("utf-8")    # every byte value, over 128 KiB, no final newline

    def written(self, runner, root):
        path = root / "f.i"
        runner.write_binary(str(path), self.DATA)
        return path.read_bytes()

    def test_the_bytes_are_written_exactly(self):
        root = fixtures.scratch(self, "write_binary_")
        runner = match.Runner(match.DEFAULT_CC, "Ubuntu", "", root=str(root))
        self.assertIsNone(runner.wsl)
        self.assertEqual(self.written(runner, root), self.DATA)

    def test_the_bytes_are_written_exactly_through_standard_input(self):
        # the WSL branch, on a POSIX shell: the stand-in for `wsl -e bash -lc` drops the `cd /mnt/c/...` that only
        # WSL can resolve and runs the rest, so the bytes reach `cat` on standard input as they would under WSL
        root = fixtures.scratch(self, "write_binary_")
        runner = match.Runner(match.DEFAULT_CC, "Ubuntu", "", root=str(root))
        runner.wsl = ["bash", "-c", 'eval "${0#*&& }"']
        self.assertEqual(self.written(runner, root), self.DATA)
        runner.wsl = ["bash", "-c", "cat > /dev/null; exit 3"]
        with self.assertRaises(RuntimeError):
            runner.write_binary(str(root / "g.i"), self.DATA)


REPLAY = """import sys
sys.path.insert(0, sys.argv[1])
import match_evidence
print(match_evidence.report_matches(open(sys.argv[2], encoding="utf-8").read(), sys.argv[3], int(sys.argv[4], 16)))
"""


@unittest.skipUnless(os.environ.get("FFTA_UNIT_CHECK_ROOT") and fixtures.COMPILER,
                     "requires a decomp root with the USA game (FFTA_UNIT_CHECK_ROOT) and agbcc")
class OrphanReportReplayTests(unittest.TestCase):
    """a compiler-orphan report, whose evidence lists every command its build runs, issued by match.py as a script
    with the unit check and replayed as status.py --verify replays it: issue and replay must run the same commands"""

    ADDRESS = 0x08000460

    def test_an_issued_orphan_report_replays(self):
        import match_evidence
        root = Path(os.environ["FFTA_UNIT_CHECK_ROOT"])
        game = fixtures.scratch(self, "zero_size_orphan_")
        for name in ("include", "config", "symbols", "baserom.bin"):
            (game / name).symlink_to(root / name)
        for name in ("src", "docs/match", "build"):
            (game / name).mkdir(parents=True)
        (source,) = root.joinpath("src").rglob(f"{self.ADDRESS:08X}.c")
        (game / f"src/{self.ADDRESS:08X}.c").write_bytes(source.read_bytes())
        saved = (root / "docs/match" / f"{self.ADDRESS:08X}.md").read_text(encoding="utf-8")
        arguments = list(match_evidence.saved_selectors(saved).arguments)
        self.assertIn("compiler-orphan-address-constants-O0-v1", arguments)
        environment = {**os.environ, "FFTA_ROM": str(root / "baserom.bin")}
        issued = subprocess.run([sys.executable, str(TOOLS / "match.py"), "--root", str(game),
                                 f"{self.ADDRESS:08X}", *arguments], cwd=game, capture_output=True, text=True,
                                timeout=900, env=environment)
        self.assertEqual(issued.returncode, 0, issued.stdout + issued.stderr)
        self.assertIn("verdict MATCH - byte identical", issued.stdout)
        report = game / "docs/match" / f"{self.ADDRESS:08X}.md"
        # status.py --verify's replay of a complete-owner report: match_evidence.report_matches, in a process of its own
        replay = subprocess.run([sys.executable, "-c", REPLAY, str(TOOLS), str(report), str(game),
                                 f"{self.ADDRESS:08X}"], cwd=game, capture_output=True, text=True, timeout=900,
                                env=environment)
        self.assertEqual(replay.stdout.strip(), "True", replay.stdout + replay.stderr)
        verified = subprocess.run([sys.executable, str(TOOLS / "status.py"), "--root", str(game), "--verify"],
                                  cwd=game, capture_output=True, text=True, timeout=900, env=environment)
        # the game holds one source, so the library units' proving functions are missing; the source verifies
        self.assertIn("| Functions matched | 1 / ", verified.stdout, verified.stdout + verified.stderr)
        problems = [line.strip() for line in verified.stderr.splitlines() if line.startswith("  ")]
        self.assertTrue(problems and all(re.fullmatch(r"library unit .*: proving function 0x[0-9A-F]{8} is not "
                                                      r"verified", problem) for problem in problems), verified.stderr)
        self.assertNotIn("-pedantic", report.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
