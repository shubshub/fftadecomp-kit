"""goto-loop: a backward goto that builds what a do/while or for would express is a suspect.

081137BC's steering variant replaced a helper's `for (i = 0; i < count; i++)` with `i = 0; again: ...
if (++i < count) goto again;`.  agbcc's loop passes do not see a loop built from a goto, so the live ranges and the
allocation come out different, and the variant matched byte for byte with plausible.py --strict clean.  A ROM-citing
justification clears it, as it clears identical arms.  The backward gotos on decomp main are not loops of this shape:
a shared exit in another block (080C1920) and the SDK sound library's CgbSound state machine (08145CAC).
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
TOOLS = Path(__file__).resolve().parents[1] / "tools"
sys.path.insert(0, str(TOOLS))
import plausible
sys.path.insert(0, str(Path(__file__).resolve().parent))
import match
import test_inert_collapse as fixtures

TYPES = "typedef unsigned char u8;\n"
STEERED = TYPES + """extern void func_08001234(void *object, u8 frame);
static inline void drop(void **objects, u8 frame, u8 count)
{
    u8 i;

    i = 0;
again:
    func_08001234(objects[i], frame);
    if (++i < count) goto again;
}
"""


def flagged(text):
    return [(line, severity) for line, rule, severity, _ in plausible.check_text(text, data_symbols={})
            if rule == "goto-loop"]


def line_of(text, needle):
    return text[:text.index(needle)].count("\n") + 1


def fn(body):
    return TYPES + "void f(int *x, int a, u8 n) {\n    u8 i = 0;\n" + body + "}\n"


class GotoLoopTests(unittest.TestCase):
    def test_the_steered_loop_is_a_suspect_at_its_label(self):
        self.assertEqual(flagged(STEERED), [(line_of(STEERED, "again:"), "suspect")])

    def test_each_hand_built_loop_shape_is_flagged(self):
        for body in (
                "again:\n    x[i] = 0;\n    if (++i < n) goto again;\n",
                # for (;;)
                "again:\n    *x = 0;\n    goto again;\n",
                # braces around the goto alone do not hide it
                "again:\n    x[i] = 0;\n    if (++i < n) { goto again; }\n",
                "again:\n    x[i] = 0;\n    if (++i >= n) return; else goto again;\n",
                "again:\n    x[i] = 0;\n    if (x[(u8)(i + 1)] != 0) goto again;\n",
                # case and default inside the loop are not labels between
                "again:\n    switch (a) {\n    default:\n        *x = 0;\n    }\n    if (++i < n) goto again;\n",
                # a bare compound statement hides neither the goto nor the label (rv-plaus's g2, g3)
                "again:\n    x[i] = 0;\n    { if (++i < n) goto again; }\n",
                "    {\n    again:\n        x[i] = 0;\n    }\n    if (++i < n) goto again;\n",
                "    { {\n    again:\n        x[i] = 0;\n    } }\n    { { if (++i < n) goto again; } }\n",
                "    a = 1;\n    {\n    again:\n        x[i] = 0;\n        { if (++i < n) goto again; }\n    }\n",
                "start:\n    {\n    again:\n        x[i] = 0;\n    }\n    if (++i < n) goto again;\n",
                # empty statements and a label no goto names change nothing (rv-plaus's g9, g10)
                "again:\n    x[i] = 0;\n    if (++i < n) { ; goto again; }\n",
                "again:\n    x[i] = 0;\n    if (++i < n) { goto again; ; }\n",
                "again:\n    x[i] = 0;\n    if (++i < n) { ;; goto again; }\n",
                "again:\n    x[i] = 0;\nnext:\n    if (++i < n) goto again;\n",
                "again:\n    x[i] = 0;\nnext:\nlast:\n    ;\n    if (++i < n) goto again;\n"):
            with self.subTest(body=body):
                text = fn(body)
                self.assertEqual(flagged(text), [(line_of(text, "again:"), "suspect")])

    def test_a_justification_that_cites_the_rom_clears_it(self):
        loop = "again:\n    x[i] = 0;\n    if (++i < n) goto again;\n"
        cited = fn("    /* plausible: the ROM's loop at 0x08113800 is not hoisted, as no for loop leaves it */\n" + loop)
        self.assertEqual(flagged(cited), [])
        for comment in ("    /* plausible: the ROM's loop is not hoisted */\n",
                        "    /* the ROM's loop at 0x08113800 is not hoisted */\n"):
            with self.subTest(comment=comment):
                text = fn(comment + loop)
                self.assertEqual(flagged(text), [(line_of(text, "again:"), "suspect")])

    def test_gotos_that_build_no_loop_of_that_shape_are_not_flagged(self):
        for text in (
                # forward: an early exit
                fn("    if (!x) goto out;\n    *x = 0;\nout:\n    return;\n"),
                # a shared exit in another block (080C1920)
                TYPES + "int f(int a, int b) {\n    if (a) {\n    found:\n        return 1;\n    }\n"
                        "    if (b) goto found;\n    return 0;\n}\n",
                # a state machine: two gotos to one label, a goto in another block, a body with a second
                # statement, a label in between (08145CAC)
                fn("again:\n    *x = 0;\n    if (a) goto again;\n    if (*x) goto again;\n"),
                fn("again:\n    *x = 0;\n    while (a) { if (*x) goto again; a--; }\n"),
                fn("again:\n    *x = 0;\n    if (a) { a--; goto again; }\n"),
                fn("    if (n) goto middle;\nagain:\n    *x = 0;\nmiddle:\n    *x = 1;\n    if (a) goto again;\n"),
                # a body with a statement besides the goto, empty statements aside
                fn("again:\n    *x = 0;\n    if (a) { ; a--; goto again; }\n"),
                # case and default are not labels a goto can name
                fn("    switch (a) {\n    case 1:\n        *x = 0;\n    default:\n        break;\n    }\n"),
                # a structured loop, and a goto under one (not the do/while or for (;;) shape)
                fn("    for (i = 0; i < n; i++)\n        x[i] = 0;\n"),
                fn("again:\n    *x = 0;\n    while (a--) goto again;\n"),
                # a body is not a bare compound statement: a label in an else or a loop body stays there
                fn("    if (a) *x = 1;\n    else {\n    again:\n        *x = 0;\n    }\n    if (++i < n) goto again;\n"),
                fn("    while (a) {\n    again:\n        *x = 0;\n        a--;\n    }\n    if (++i < n) goto again;\n"),
                fn("    do {\n    again:\n        *x = 0;\n    } while (--a);\n    if (++i < n) goto again;\n")):
            with self.subTest(text=text):
                self.assertEqual(flagged(text), [])

    def test_the_command_line_refuses_it(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "steered.c"
            path.write_text(STEERED)
            run = subprocess.run([sys.executable, str(TOOLS / "plausible.py"), str(path)],
                                 capture_output=True, text=True, cwd=directory,
                                 env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))
            self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
            self.assertIn("goto-loop", run.stdout)



MACRO = """#define REPEAT_WHILE(c, label) if (c) goto label
void func_08010000(int *p, int count)
{
    int i = 0;
COMMENT
again:
    p[i] = i * 3;
    REPEAT_WHILE(++i < count, again);
}
"""


@unittest.skipUnless(fixtures.COMPILER, "agbcc, cpp and binutils are needed")
class PreprocessedUnitTests(unittest.TestCase):
    """a loop built from a goto behind a statement macro (rv-plaus's g11): seen in the preprocessed unit"""

    def findings(self, source, header="\n"):
        root = fixtures.scratch(self, "goto_unit_")
        fixtures.tree(root, source)
        (root / "include/loop.h").write_text(header)
        return match.unit_findings(root, 0x08010000)

    def test_a_macro_hidden_loop_is_a_suspect(self):
        source = MACRO.replace("COMMENT\n", "")
        self.assertEqual(flagged(source), [])
        (finding,) = self.findings(source)
        self.assertTrue(finding.startswith(f"src/08010000.c:{line_of(source, 'again:')}: SUSPECT: goto-loop: "),
                        finding)
        # the macro in a header, the loop in the source
        header, body = source.split("\n", 1)
        (finding,) = self.findings('#include "loop.h"\n' + body, header + "\n")
        self.assertIn(": SUSPECT: goto-loop: `again:`", finding)

    def test_a_cited_or_structured_loop_is_not(self):
        cited = MACRO.replace("COMMENT", "    /* plausible: the ROM's loop at 0x08113800 is not hoisted by a for loop */")
        self.assertEqual(self.findings(cited), [])
        uncited = MACRO.replace("COMMENT", "    /* plausible: the ROM's loop is not hoisted by a for loop */")
        self.assertEqual(len(self.findings(uncited)), 1)
        self.assertEqual(self.findings("void func_08010000(int *p, int count)\n{\n    int i = 0;\n"
                                       "    do {\n        p[i] = i * 3;\n    } while (++i < count);\n}\n"), [])


if __name__ == "__main__":
    unittest.main()
