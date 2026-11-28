"""shubshub/fftadecomp-kit#501: alignment padding in the volatile semantic check runs only where no
instruction falls through.

GAS pads an `.align` with zero halfwords, `lsl r0, r0, #0`, which the parser leaves out of the
instruction stream: the model would resume after the padding while the hardware runs it (and sets
the flags).  So an `.align` (or any other directive) must start where no instruction falls through,
as literal data must (test_volatile_long_literals).
"""

import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import volatile_semantics as semantics
import test_volatile_jump_tables as tables
import test_volatile_semantics as base

REASON = "alignment or another directive in the executable path"


class PaddingTests(unittest.TestCase):
    def refused(self, text, reason=REASON):
        with self.assertRaises(semantics.SemanticError) as caught:
            semantics.parse_assembly(text)
        self.assertIn(reason, str(caught.exception))

    def test_padding_after_an_instruction_that_falls_through_is_refused(self):
        for directive in (".align\t2, 0", ".align\t2", ".pool", ".ltorg"):
            for body in (("mov\tr0, #1", directive, "bx\tlr"),
                         ("cmp\tr0, #0", "beq\t.L8", ".L7:", directive, ".L8:", "bx\tlr"),
                         ("bl\tfunc_0802A2C0", ".L7:", directive, "bx\tlr"),
                         ("pop\t{r4}", directive, "bx\tlr"),
                         ("bl\tfunc_0802A2C0\t@ 12 call_insn", directive, "bx\tlr"),
                         ("bl\t.L8\t@ far jump x", directive, ".L8:", "bx\tlr"),
                         (directive, "bx\tlr")):
                with self.subTest(directive=directive, body=body):
                    self.refused(base.assembly(*body))
            # the second function of a compile starts at its own entry, whatever the first ended with
            with self.subTest(directive=directive, function="second"):
                self.refused(base.assembly("bx\tlr") + base.assembly(directive, "bx\tlr", name="func_08028D00"))

    def test_padding_after_a_barrier_is_alignment(self):
        for barrier in (("b\t.L8",), ("bx\tlr",), ("pop\t{r4, pc}",), ("mov\tpc, r0",), ("add\tpc, r0",),
                        ("bl\t.L8\t@ far jump",)):
            with self.subTest(barrier=barrier):
                text = base.assembly(*barrier, ".L7:", ".align\t2, 0", ".L8:", "bx\tlr")
                (instructions, labels, _), = semantics.parse_assembly(text)[0].values()
                self.assertEqual(len(instructions), 2)
                self.assertIn(".L8", labels.code)
                self.assertNotIn(".L7", labels.code)

    def test_the_issue_repro_is_refused(self):
        # shubshub/fftadecomp-kit#501: a pool between case .L6's `mov r2, #2` and its store; the
        # hardware runs the padding and the word 0x700A as `strb r2, [r1]`, a second store.
        cases = tables.CASES[:10] + (".L40:", ".align\t2, 0", ".L41:", ".word\t0x700A") + tables.CASES[10:]
        self.assertEqual(cases[9], "mov\tr2, #2")
        with self.assertRaises(semantics.SemanticError) as caught:
            tables.compare(tables.assembly(cases=cases), tables.stripped(tables.assembly(cases=cases)).replace(
                ".word\t0x700A", ".word\t0"))
        self.assertIn(f"{REASON}: `.align\t2, 0`", str(caught.exception))
        # without the alignment, the word itself is the data in the path
        cases = tables.CASES[:10] + (".L41:", ".word\t0x700A") + tables.CASES[10:]
        self.refused(tables.assembly(cases=cases), "literal data in the executable path: `.word\t0x700A`")


if __name__ == "__main__":
    unittest.main()
