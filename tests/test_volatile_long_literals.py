"""agbcc's `.long` literal words in the volatile semantic check (0813E348: a double constant).

agbcc writes a double constant's pool entry as `.long high, low`.  The check's parser takes `.long`
as one or more 32-bit literal words, exactly as it takes `.word` (data, checked like every literal
word), and refuses literal data that execution could reach by falling through to it.
"""

import json
import os
import re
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
import volatile_loop_induction as induction
import volatile_semantics as semantics
import test_volatile_jump_tables as tables
import test_volatile_semantics as base

SYMBOL = base.SYMBOL
DOUBLE = ".long\t0x3ff4cccc, 0xcccccccd"          # 1.3, as agbcc writes it


def as_long(text):
    """every `.word X` line written `.long X`"""
    return re.sub(r"\t\.word\t", "\t.long\t", text)


def parsed(text):
    """parse_assembly's result with each function's label sets spelled out (Labels compares as a dict)"""
    functions, outside = semantics.parse_assembly(text)
    return {name: (instructions, dict(labels), sorted(labels.code), sorted(labels.aligned), sorted(labels.far),
                   pools) for name, (instructions, labels, pools) in functions.items()}, outside


def compare16(real, stripped):
    return semantics._compare_compiles(real, stripped, base.PREPROCESSED, SYMBOL, base.DECLARATION16)


def outcome(compare, *texts):
    try:
        return "ok", compare(*texts)
    except semantics.SemanticError as error:
        return "refused", str(error).replace(".long", ".word")


class LongLiteralTests(unittest.TestCase):
    def refused(self, text, reason):
        with self.assertRaises(semantics.SemanticError) as caught:
            semantics.parse_assembly(text)
        self.assertIn(reason, str(caught.exception))

    def test_a_double_constant_is_two_pool_words(self):
        real = base.assembly("ldr\tr1, .L3", "ldr\tr2, .L3+4", "ldr\tr3, .L3+8", "ldrh\tr0, [r1, #56]",
                             "bx\tlr").replace(f".word\t{SYMBOL}\n", f".word\t{SYMBOL}\n\t{DOUBLE}\n")
        (_, labels, pools), = semantics.parse_assembly(real)[0].values()
        self.assertEqual(pools[".L3"][1:], [0x3FF4CCCC, 0xCCCCCCCD])
        self.assertIn(".L3", labels.aligned)
        # Exactly the two `.word` lines: the same pools, labels and verdict.
        words = real.replace(DOUBLE, ".word\t0x3ff4cccc\n\t.word\t0xcccccccd")
        self.assertEqual(parsed(words), parsed(real))
        self.assertEqual(base.compare(real, real), base.compare(words, words))

    def test_long_is_taken_exactly_as_word(self):
        # Each fixture, with every literal word written `.long`, parses and compares as it does with
        # `.word`, symbol operands included: the object's address (`.long g_control_flags_03000940`) is
        # still the literal the check follows, and any other symbol is still not it.
        real = base.assembly("ldr\tr1, .L3", "ldrh\tr0, [r1, #56]", "bx\tlr")
        other = real.replace(f".word\t{SYMBOL}", ".word\tg_other_03000000")
        rmw = base.assembly("ldr\tr1, .L3", "ldr\tr0, .L3+4", "ldrh\tr2, [r1, #4]", "strh\tr0, [r1, #4]",
                            "bx\tlr").replace(f".word\t{SYMBOL}\n", f".word\t{SYMBOL}\n\t.word\t0x1F08\n")
        cases = [(base.compare, (real, real)), (base.compare, (other, other)),
                 (base.compare, (real, real.replace("ldrh\tr0, [r1, #56]\n\t", ""))),
                 (compare16, (rmw, rmw.replace("ldrh\tr2, [r1, #4]\n\t", ""))),
                 (tables.compare, (tables.assembly(),)),
                 (tables.compare, (tables.assembly(guard=("mov\tr0, #1",)),))]
        for number, (compare, texts) in enumerate(cases):
            with self.subTest(case=number):
                for text in texts:
                    self.assertIn("\t.word\t", text)
                    self.assertEqual(parsed(as_long(text)), parsed(text))
                self.assertEqual(outcome(compare, *(as_long(text) for text in texts)), outcome(compare, *texts))
        # The symbol operand is what the check follows: the dead load before a store to a volatile
        # member is the object's read-modify-write load through `.long g_control_flags_03000940`, and
        # no access of the object at all through another symbol's literal.
        store = base.assembly("ldr\tr1, .L3", "ldrb\tr2, [r1, #60]", "mov\tr0, #1", "strb\tr0, [r1, #60]",
                              "bx\tlr")
        elsewhere = store.replace(f".word\t{SYMBOL}", ".word\tg_other_03000000")
        loads = {}
        for name, text in (("object", store), ("other", elsewhere)):
            stripped = text.replace("ldrb\tr2, [r1, #60]\n\t", "")
            self.assertEqual(outcome(base.compare, as_long(text), as_long(stripped)),
                             outcome(base.compare, text, stripped))
            ((_, _, loads[name], *_),) = base.compare(as_long(text), as_long(stripped))
        self.assertEqual(loads, {"object": [1], "other": []})

    def test_literal_data_is_never_executed(self):
        # Data that execution could fall into: after an ordinary instruction, after a conditional
        # branch, or at the entry.  The parser drops data from the instruction stream, so each would
        # be skipped, not executed; both directives refuse.
        for directive in (".word", ".long"):
            for body in (("mov\tr0, #1", ".L7:", f"{directive}\t0x1234", "bx\tlr"),
                         ("cmp\tr0, #0", "beq\t.L8", ".L7:", f"{directive}\t0x1234", ".L8:", "bx\tlr"),
                         ("bl\tfunc_0802A2C0", ".L7:", f"{directive}\t0x1234", "bx\tlr"),
                         ("pop\t{r4}", ".L7:", f"{directive}\t0x1234", "bx\tlr"),
                         ("mov\tr0, pc", ".L7:", f"{directive}\t0x1234", "bx\tlr"),
                         ("add\tr0, pc", ".L7:", f"{directive}\t0x1234", "bx\tlr"),
                         # a call with a comment (agbcc -dp form), and a far-jump marker with more text,
                         # are calls: only `@ far jump` itself marks agbcc's far jump
                         ("bl\tfunc_0802A2C0\t@ 12 call_insn", ".L7:", f"{directive}\t0x1234", "bx\tlr"),
                         ("bl\t.L8\t@ far jump x", ".L7:", f"{directive}\t0x1234", ".L8:", "bx\tlr"),
                         (".L7:", f"{directive}\t0x1234", "bx\tlr")):
                with self.subTest(directive=directive, body=body):
                    self.refused(base.assembly(*body), "literal data in the executable path")
        # After an instruction that never falls through, data is a pool; `.align` and labels between
        # change nothing.
        for barrier in (("b\t.L8",), ("bx\tlr",), ("pop\t{r4, pc}",), ("mov\tpc, r0",), ("add\tpc, r0",),
                        ("bl\t.L8\t@ far jump",)):
            for directive in (".word", ".long"):
                with self.subTest(barrier=barrier, directive=directive):
                    text = base.assembly(*barrier, ".align\t2, 0", ".L7:", f"{directive}\t0x1234", ".L8:",
                                         "bx\tlr")
                    (_, _, pools), = semantics.parse_assembly(text)[0].values()
                    self.assertEqual(pools[".L7"], [0x1234])

    def test_every_function_starts_where_execution_enters(self):
        # The second function of a compile starts at its own entry, whatever the first one ended with.
        first = base.assembly("bx\tlr")
        for directive in (".word", ".long"):
            with self.subTest(directive=directive):
                second = base.assembly(".L7:", f"{directive}\t0x1234", "bx\tlr", name="func_08028D00")
                self.refused(first + second, "literal data in the executable path")
                pool = base.assembly("bx\tlr", ".L7:", f"{directive}\t0x1234", name="func_08028D00")
                self.assertEqual(len(semantics.parse_assembly(first + pool)[0]), 2)

    def test_misaligned_or_partial_long_words(self):
        # A jump table of `.long` entries is the `.word` table: known aligned after `.align 2, 0`,
        # and refused without it, as `.word` is.
        table = tuple(line.replace(".word", ".long") for line in tables.TABLE)
        self.assertEqual(tables.compare(tables.assembly(table=table)), tables.compare(tables.assembly()))
        unaligned = (".L13:", ".L12:", ".word\t.L11", ".L11:")     # no `.align 2, 0` before the table
        for entries in (table, tables.TABLE):
            with self.subTest(entries=entries[0]), self.assertRaises(semantics.SemanticError) as caught:
                tables.compare(tables.assembly(pool=unaligned, table=entries))
            self.assertIn("not known to start on a word boundary", str(caught.exception))
        # A literal load addresses whole words of the list, as for `.word`.
        double = lambda load: base.assembly("ldr\tr1, .L3", load, "ldrh\tr0, [r1, #56]", "bx\tlr").replace(
            f".word\t{SYMBOL}\n", f".word\t{SYMBOL}\n\t{DOUBLE}\n")
        for load in ("ldr\tr2, .L3+2", "ldr\tr2, .L3+6", "ldr\tr2, .L3+12"):
            with self.subTest(load=load), self.assertRaises(semantics.SemanticError) as caught:
                base.compare(double(load), double(load))
            self.assertIn("literal load outside a pool", str(caught.exception))

    def test_only_word_lists_of_plain_literals(self):
        for line in (".long", ".long\t1,", ".long\t, 1", ".long\t1.3", ".long\t0x10 * 2", ".long\t1, 2.5",
                     ".word\t1, 2"):
            with self.subTest(line=line):
                with self.assertRaises(semantics.SemanticError) as caught:
                    semantics.parse_assembly(base.assembly("bx\tlr", ".align\t2, 0", ".L7:", line))
                self.assertRegex(str(caught.exception), "unsupported literal word")
        # Every other data directive is still outside the model.
        for line in (".short\t1", ".hword\t1", ".2byte\t1", ".byte\t1", ".4byte\t1", ".int\t1", ".quad\t1",
                     ".8byte\t1", ".longx\t1"):
            with self.subTest(line=line):
                self.refused(base.assembly("bx\tlr", ".align\t2, 0", ".L7:", line),
                             "unsupported directive inside a function")

    def test_loop_induction_counts_long_words(self):
        name = "func_08028C34"
        text = base.assembly("ldr\tr1, .L3", "ldrh\tr0, [r1, #56]", "bx\tlr", ".align\t2, 0", ".L7:", DOUBLE,
                             ".L9:", "bx\tlr")
        offsets = induction.byte_offsets(text, name, 4)
        words = induction.byte_offsets(text.replace(DOUBLE, ".word\t0x3ff4cccc\n\t.word\t0xcccccccd"), name, 4)
        self.assertEqual(offsets, words)
        self.assertEqual(offsets[3] - offsets[2], 2 + 2 + 8)        # bx, the pad to a word, two words


@unittest.skipUnless(Path(os.path.expandvars(match.DEFAULT_CC)).is_file() and
                     shutil.which("cpp") and shutil.which("arm-none-eabi-as") and
                     shutil.which("arm-none-eabi-objcopy"), "fixed compiler required")
class CompiledLongLiteralTests(unittest.TestCase):
    """the real check through agbcc on a function that stores a double constant"""

    @classmethod
    def setUpClass(cls):
        cls.directory = tempfile.TemporaryDirectory()
        cls.root = Path(cls.directory.name)
        entry = plausible.volatile_allow_entries()[0]
        for name in ("config", "src", "include"):
            (cls.root / name).mkdir()
        (cls.root / "config" / "data_symbols.json").write_text(json.dumps({entry["symbol"]: entry["address"]}))
        declaration = entry["declaration"].replace("; ", ";\n    ")
        (cls.root / entry["header"]).write_text(base.HEADER.format(declaration=declaration))

    @classmethod
    def tearDownClass(cls):
        cls.directory.cleanup()

    def check(self, body):
        (self.root / "src" / "08028C34.c").write_text(
            '#include "control_flags.h"\nextern double g_value_02000000;\n'
            f"void func_08028C34(void)\n{{\n{body}\n}}\n")
        with mock.patch.dict(os.environ, FFTA_ROM=str(self.root / "baserom.bin")):
            return match.allowlisted_volatile_semantics(self.root, 0x08028C34)

    def test_a_double_constant_passes(self):
        body = f"{SYMBOL}.winin_hi = 0x13; g_value_02000000 = 1.3;"
        (record,) = self.check(body)
        self.assertTrue(record.startswith("* allowlisted volatile semantics: "), record)
        # The compile holds the double as `.long`: without it the check refuses at that line.
        with mock.patch.object(semantics, "LITERAL_DATA", re.compile(r"\.(word)\b(.*)")), \
                self.assertRaises(semantics.SemanticError) as caught:
            self.check(body)
        self.assertIn("unsupported directive inside a function: `.long", str(caught.exception))


if __name__ == "__main__":
    unittest.main()
