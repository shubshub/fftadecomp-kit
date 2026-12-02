"""bios-wrapper-return-v1: an exact BIOS wrapper `svc #n; bx lr` returns through lr in the loop induction.

The ROM control flow behind a callee's return form does not close over an SWI, so what an exact
wrapper leaves in r0-r3, its result included, is named by the call's byte offset in each compile.
A compile one instruction longer before the call (the qualifier's read-modify-write load here) then
disagrees with the stripped one.  Only inside bios-call-inputs-v1's retry, the check's second
invocation, and only where the induction refuses there after meeting such a wrapper, is it run again with the
wrapper's return site read from its bytes; a unit either pass admits without it keeps its record, a
run that refuses again keeps the first refusal, and the record names each wrapper with its premise.
08113918's Div calls are the case in the ROM.
"""
import sys
import unittest
from pathlib import Path
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import volatile_loop_induction as induction
import volatile_semantics as semantics
import test_volatile_loop_induction as T
import test_volatile_limits as limits

FRAME, END, loop = T.FRAME, T.END, T.loop
# a read-modify-write of the member before the loop: the real compile is one instruction longer there,
# so every call after it lies two bytes further on than in the stripped compile
LONGER = ("ldr\tr1, .L3", "add\tr1, r1, #@P@", ("real", "ldrb\tr2, [r1]"), "mov\tr2, #1", "strb\tr2, [r1]")


def stored(callee, *before):
    """the wrapper's result stored through an argument in a loop with an unknown count"""
    return FRAME + LONGER + loop(*before, "mov\tr0, r6", "mov\tr1, r7", f"bl\tfunc_{callee}",
                                 "str\tr0, [r6, #4]", start="r5") + END


CLAUSE = ("BIOS wrappers returning through lr: func_08000270 (SWI 0x11 LZ77UnCompWram) "
          f"({induction.WRAPPER_NAME}, premise: {induction.WRAPPER_PREMISE})")


class PremiseTests(unittest.TestCase):
    def test_the_premise_says_what_gbatek_does_and_what_it_assumes(self):
        self.assertEqual(induction.WRAPPER_PREMISE,
                         "an exact `svc #n; bx lr` wrapper returns through lr: the BIOS returns to the instruction "
                         "after the SWI and keeps R2 and R4-R14 unchanged (GBATEK, BIOS Functions), and the values "
                         "it leaves in R0, R1 and R3 do not depend on the caller's return address")


class WrapperReturnTests(limits.BiosBase):
    def test_the_result_of_a_wrapper_call(self):
        body = stored("08000270")
        real, stripped, perturbed = T.compiles(body)
        with self.assertRaises(semantics.BoundExceeded):
            semantics._compare_compiles(real, stripped, limits.BIOS_PREPROCESSED, T.SYMBOL, T.DECLARATION,
                                        perturbed, self.interfaces())
        (result,) = self.compare_bios(body)
        self.assertEqual(result[0], "func_08028C34")
        text = semantics.record(T.SYMBOL, [result], perturbed=True)
        self.assertIn(f"({induction.NAME}, premise: {induction.PREMISE}), {CLAUSE}", text)
        # admitted in bios-call-inputs-v1's retry, which names the wrapper's inputs as well
        self.assertIn("BIOS calls by their GBATEK interfaces: func_08000270 SWI 0x11 LZ77UnCompWram reads "
                      f"{{r0, r1}} ({semantics.BIOS_NAME}, premise: {semantics.BIOS_PREMISE})", text)

    def test_only_in_the_bios_retry(self):
        # the plain pass refuses without a second run; the retry's interfaces admit with the rule
        real, stripped, perturbed = T.compiles(stored("08000270"))
        arguments = (real, stripped, limits.BIOS_PREPROCESSED, T.SYMBOL, T.DECLARATION, perturbed)
        runs = []
        original = induction.LoopInduction._compare

        def counted(self, *rest, wrappers, met):
            runs.append(wrappers)
            return original(self, *rest, wrappers=wrappers, met=met)
        with mock.patch.object(induction.LoopInduction, "_compare", counted):
            with self.assertRaises(semantics.SemanticError):
                semantics._compare_bounded(*arguments, self.interfaces())
            self.assertEqual(runs, [False])
            (result,) = semantics._compare_bounded(*arguments, self.interfaces().with_bios())
        self.assertEqual(runs, [False, False, True])
        self.assertTrue(any(getattr(part, "wrappers", None) == [("func_08000270", 0x11)] for part in result))

    def test_a_unit_the_bios_retry_admits_keeps_its_record(self):
        # review round 1: two wrapper calls an iteration, which kit main admits in bios-call-inputs-v1's
        # retry; a wrapper rerun in the plain pass would have admitted it first, under another record
        call = ("mov\tr0, r6", "mov\tr1, r7", "bl\tfunc_08000270")
        body = FRAME + LONGER + loop(*call, *call, start="r5") + END
        with mock.patch.object(induction.POLICY, "bios_wrapper_returns", False):
            (main,) = self.compare_bios(body)
        (result,) = self.compare_bios(body)
        text = semantics.record(T.SYMBOL, [result], perturbed=True)
        self.assertEqual(text, semantics.record(T.SYMBOL, [main], perturbed=True))
        self.assertIn(semantics.BIOS_NAME, text)
        self.assertNotIn(induction.WRAPPER_NAME, text)

    def test_no_second_run_without_a_wrapper(self):
        # a refusal by the induction in the retry's pass that met no wrapper is not run again: a pinned
        # byte carried across the back edge (test_volatile_identical_compile's CARRIED)
        body = FRAME + ("mov\tr5, #0",) + loop("ldr\tr1, .L3", "add\tr1, r1, #@P@", "ldrb\tr2, [r1]",
                                               "cmp\tr2, #0", "beq\t.L20", "mov\tr5, r2", ".L20:",
                                               "mov\tr0, r5", "bl\tfunc_0802A2C0") + END
        real, stripped, perturbed = T.compiles(body)
        runs = []
        original = induction.LoopInduction._compare

        def counted(self, *rest, wrappers, met):
            runs.append(wrappers)
            return original(self, *rest, wrappers=wrappers, met=met)
        with mock.patch.object(induction.LoopInduction, "_compare", counted), \
                self.assertRaises(semantics.SemanticError) as caught:
            semantics._compare_bounded(real, stripped, limits.BIOS_PREPROCESSED, T.SYMBOL, T.DECLARATION,
                                       perturbed, self.interfaces().with_bios())
        self.assertIn("at the back edge", str(caught.exception))
        self.assertEqual(runs, [False])

    def test_kit_main_names_the_result_by_its_call_site(self):
        with mock.patch.object(induction.POLICY, "bios_wrapper_returns", False):
            message = self.refused_bios(stored("08000270"), "relational loop induction (kit#137)")
        self.assertIn("site(", message)

    def test_a_check_that_passes_without_it_keeps_its_record(self):
        # the same loop with the compiles the same size before the call: no rerun, no clause
        body = FRAME + loop("mov\tr0, r6", "mov\tr1, r7", "bl\tfunc_08000270", "str\tr0, [r6, #4]",
                            start="r5") + T.MEMBER + END
        (result,) = self.compare_bios(body)
        self.assertNotIn(induction.WRAPPER_NAME, semantics.record(T.SYMBOL, [result], perturbed=True))

    def test_a_second_refusal_keeps_the_first(self):
        # r3, which ObjAffineSet reads (so every run compares it), differs as well: the rerun refuses
        # too, and the message is the first run's
        body = stored("08000274", ("real", "mov\tr3, #5"), ("stripped", "mov\tr3, #6"))
        with mock.patch.object(induction.POLICY, "bios_wrapper_returns", False):
            first = self.refused_bios(body, "relational loop induction (kit#137)")
        self.assertEqual(self.refused_bios(body, "relational loop induction (kit#137)"), first)

    def test_a_second_refusal_in_the_retry_keeps_the_first(self):
        # inside bios-call-inputs-v1's retry: the first run refuses on the wrapper's site-named result, the
        # rerun (its result named by the callee) on r3, which ObjAffineSet reads and the compiles set apart;
        # the retry's own refusal is the first run's
        body = FRAME + LONGER + loop("mov\tr0, r6", "mov\tr1, r7", "bl\tfunc_08000270", "str\tr0, [r6, #4]",
                                     ("real", "mov\tr3, #5"), ("stripped", "mov\tr3, #6"), "mov\tr0, r6",
                                     "mov\tr1, r7", "bl\tfunc_08000274", start="r5") + END
        real, stripped, perturbed = T.compiles(body)
        arguments = (real, stripped, limits.BIOS_PREPROCESSED, T.SYMBOL, T.DECLARATION, perturbed)

        def refusal():
            with self.assertRaises(semantics.SemanticError) as caught:
                semantics._compare_bounded(*arguments, self.interfaces().with_bios())
            return str(caught.exception)
        with mock.patch.object(induction.POLICY, "bios_wrapper_returns", False):
            first = refusal()
        original = induction.LoopInduction._compare

        def eager(self, *rest, wrappers, met):
            return original(self, *rest, wrappers=True, met=met)
        with mock.patch.object(induction.LoopInduction, "_compare", eager):
            rerun = refusal()
        self.assertNotEqual(first, rerun)
        self.assertEqual(refusal(), first)

    def test_other_callees_beside_an_exact_wrapper(self):
        # the retry runs because the exact LZ77 wrapper was met; a callee beside it that is not an exact
        # wrapper of the table keeps its site-named result, and the unit stays refused
        for other in ("08000278", "0800027C"):
            body = FRAME + LONGER + loop("mov\tr0, r6", "mov\tr1, r7", "bl\tfunc_08000270", "str\tr0, [r6, #4]",
                                         "mov\tr0, r6", "mov\tr1, r7", f"bl\tfunc_{other}", "str\tr0, [r6, #8]",
                                         start="r5") + END
            with self.subTest(other=other):
                self.refused_bios(body, "relational loop induction (kit#137)")

    def test_an_svc_outside_the_table(self):
        self.refused_bios(stored("08000278"), "relational loop induction (kit#137)")

    def test_not_an_exact_wrapper(self):
        self.refused_bios(stored("0800027C"), "relational loop induction (kit#137)")

    def test_an_arm_row(self):
        self.refused_bios(stored("08000270"), "relational loop induction (kit#137)", self.interfaces("arm"))

    def test_two_rows_at_the_wrapper(self):
        self.refused_bios(stored("08000270"), "relational loop induction (kit#137)",
                          self.interfaces(extra=[{"rom": "0x08000270", "mode": "thumb"}]))

    def test_without_rom_interfaces(self):
        real, stripped, perturbed = T.compiles(stored("08000270"))
        with self.assertRaises(semantics.SemanticError):
            semantics.compare(real, stripped, limits.BIOS_PREPROCESSED, T.SYMBOL, T.DECLARATION, perturbed, None)


class LoopsRecordTests(unittest.TestCase):
    def test_a_record_with_wrappers_only(self):
        loops = induction.Loops([], wrappers=[("func_08000270", 0x11)])
        self.assertTrue(loops)
        self.assertEqual(loops.describe(), CLAUSE)
        self.assertEqual(induction.Loops([], escaped=[4], wrappers=[("func_08000270", 0x11)]).describe(), CLAUSE)

    def test_joins_and_wrappers(self):
        self.assertEqual(induction.Loops([], joins=[7], wrappers=[("func_08000270", 0x11)]).describe(),
                         f"paths merged at instructions [7] ({induction.NAME}, premise: {induction.PREMISE}), "
                         + CLAUSE)

    def test_a_record_without_wrappers_keeps_its_text(self):
        self.assertEqual(induction.Loops([3]).describe(),
                         f"loops by relational induction at instructions [3] ({induction.NAME}, premise: "
                         f"{induction.PREMISE})")
        self.assertEqual(induction.Loops([3, 9], joins=[5], escaped=[3]).describe(),
                         f"loops by relational induction at instructions [3, 9], paths merged at instructions [5], "
                         f"cuts entered with the frame escaped at instructions [3] ({induction.NAME}, premise: "
                         f"{induction.PREMISE})")
        self.assertEqual(induction.Loops([], joins=[5]).describe(),
                         f"paths merged at instructions [5] ({induction.NAME}, premise: {induction.PREMISE})")
        self.assertFalse(induction.Loops([]))
        self.assertFalse(induction.Loops([], escaped=[3]))

    def test_each_wrapper_is_named_with_its_swi(self):
        text = induction.Loops([3], wrappers=[("func_08000270", 0x11), ("func_08000274", 0x0F)]).describe()
        self.assertIn("func_08000270 (SWI 0x11 LZ77UnCompWram), func_08000274 (SWI 0x0f ObjAffineSet) (", text)


class WrapperReturnMutantTests(limits.BiosBase):
    def test_with_the_rule_in_the_first_run(self):
        # applied before any refusal, the rule names wrappers in records that never needed it
        original = induction.LoopInduction._compare

        def eager(self, *arguments, wrappers, met):
            return original(self, *arguments, wrappers=True, met=met)
        body = FRAME + loop("mov\tr0, r6", "mov\tr1, r7", "bl\tfunc_08000270", "str\tr0, [r6, #4]",
                            start="r5") + T.MEMBER + END
        with mock.patch.object(induction.LoopInduction, "_compare", eager):
            (result,) = self.compare_bios(body)
        self.assertIn(induction.WRAPPER_NAME, semantics.record(T.SYMBOL, [result], perturbed=True))


if __name__ == "__main__":
    unittest.main()
