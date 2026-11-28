"""The two volatile rules over agbcc's `.long` literal words and its alignment padding.

The branch-proven constant rule (test_volatile_branch_constants) reads `cmp rN, #K` and the branch
after it as adjacent.  That holds only because padding and literal data where an instruction falls
through are refused (test_volatile_padding, test_volatile_long_literals): GAS fills an `.align` with
`lsl r0, r0, #0`, which the hardware runs between the two and which rewrites the flags.

The table-bound local rule (test_volatile_table_locals) follows the table's pool word, which agbcc
can write as `.long g_cb` or inside a `.long` list; it gives the verdict and record of `.word g_cb`.
"""
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import volatile_semantics as semantics
import test_volatile_indirect_calls as indirect
import test_volatile_semantics as base

SYMBOL = base.SYMBOL
CONST = "typedef void (*Callback)(void *, u32);\nextern Callback const g_cb[];\n"


def tested_store(*between):
    """`if (sym.unknown_3D != 0) sym.unknown_3D = 1; else sym.unknown_3D = 0;` as agbcc spells it, the
    zero stored from the tested register, with `between` placed between the compare and the branch"""
    return base.assembly("ldr\tr4, .L3", "add\tr4, r4, #61", "ldrb\tr0, [r4]", "add\tr2, r0, #0",
                         "cmp\tr2, #0", *between, "beq\t.L10", "ldrb\tr1, [r4]", "mov\tr1, #1",
                         "strb\tr1, [r4]", "b\t.L11", ".L10:", "ldrb\tr1, [r4]", "strb\tr2, [r4]", ".L11:",
                         "bx\tlr")


def stripped(real):
    """the stripped compile: the same code without the read-modify-write loads"""
    return real.replace("\tldrb\tr1, [r4]\n", "")


class PaddingBetweenTestAndBranchTests(unittest.TestCase):
    def test_the_adjacent_test_proves_the_stored_constant(self):
        record = semantics.record(SYMBOL, base.compare(tested_store(), stripped(tested_store())))
        self.assertIn("branch-proven constant stores: `strb r2, [r4]`", record)

    def test_padding_or_data_between_the_compare_and_the_branch_refuses_at_parse(self):
        for between in ((".align\t2, 0",), (".align\t2",), (".L7:", ".word\t1"), (".L7:", ".long\t1")):
            with self.subTest(between=between):
                real = tested_store(*between)
                for check in (lambda: semantics.parse_assembly(real),
                              lambda: base.compare(real, stripped(real))):
                    with self.assertRaises(semantics.SemanticError) as caught:
                        check()
                    self.assertIn("in the executable path", str(caught.exception))


class LongCallTableTests(unittest.TestCase):
    PREPROCESSED = indirect.source(CONST, "const Callback *copy = g_cb;\n    copy[0](0, 5);")
    SPELLINGS = {
        ".long g_cb": ("\t.word\tg_cb\n", "\t.long\tg_cb\n"),
        ".long SYM, g_cb": (f"\t.word\t{SYMBOL}\n\t.word\tg_cb\n", f"\t.long\t{SYMBOL}, g_cb\n"),
    }

    def test_a_long_pool_word_binds_the_table_as_a_word_does(self):
        words = indirect.compare(indirect.REAL, indirect.STRIPPED, self.PREPROCESSED)
        record = semantics.record(SYMBOL, words)
        self.assertIn("indirect calls typed by declaration: g_cb as 2 arguments, bound in the source to the "
                      "local `copy`", record)
        for name, (old, new) in self.SPELLINGS.items():
            with self.subTest(spelling=name):
                real, plain = indirect.REAL.replace(old, new), indirect.STRIPPED.replace(old, new)
                self.assertNotIn("\t.word\tg_cb\n", real + plain)
                longs = indirect.compare(real, plain, self.PREPROCESSED)
                self.assertEqual(longs, words)
                self.assertEqual(semantics.record(SYMBOL, longs), record)


if __name__ == "__main__":
    unittest.main()
