"""Absorbed decisions: in the loop induction's joining run, a decision an opened join absorbed stops counting toward
the per-path decision bound (volatile_loop_induction, LoopInduction.absorbed_decisions).

0x0813C0EC tests forty event flags in a row, each in its own joined block: every path then carries one decision per
block although only the last few still split the paths.  The bound stays a fail-fast cost bound: decisions made
before the path reaches a join still count, and a run that never meets the bound is unchanged.
"""
import sys
import types
import unittest
from pathlib import Path
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import volatile_loop_induction as induction
import volatile_semantics as semantics
import test_volatile_loop_induction as T

FRAME, END, MEMBER, CALL, diamonds = T.FRAME, T.END, T.MEMBER, T.CALL, T.diamonds

# six joined if-statements: one decision each, every one absorbed by its own join
JOINED = FRAME + diamonds(6) + CALL + MEMBER + END


def chain(count, register="r2", first=50):
    """an if-else-if chain of `count` tests that rejoins only after the last: a path through its final arm makes
    every decision before any join absorbs one"""
    tests = tuple(line for n in range(count) for line in (f"cmp\t{register}, #{n + 1}", f"beq\t.L{first + n}"))
    arms = tuple(line for n in range(count) for line in (f".L{first + n}:", f"add\tr1, r1, #{n + 1}",
                                                         f"b\t.L{first + count}"))
    return tests + ("add\tr1, r1, #9", f"b\t.L{first + count}") + arms + (f".L{first + count}:",)


# two absorbed diamonds, then a chain of four live decisions
CHAINED = FRAME + diamonds(2) + chain(4) + CALL + MEMBER + END
# an outer test whose join is the last: three absorbed diamonds and a chain of three inside it; the outer decision
# stays live on the path through the inside until that path reaches the outer join
NESTED = FRAME + ("cmp\tr2, #0", "beq\t.L90") + diamonds(3) + chain(3, register="r3") + (".L90:",) + CALL + \
    MEMBER + END


class AbsorbedDecisionTests(T.Base):
    def setUp(self):
        for name, value in (("MAX_PATHS", 8), ("MAX_DECISIONS", 3)):
            patcher = mock.patch.object(semantics, name, value)
            patcher.start()
            self.addCleanup(patcher.stop)

    def test_six_joined_ifs_pass_a_bound_of_three(self):
        self.bounded(JOINED)
        (result,) = self.compare(JOINED)
        text = semantics.record(T.SYMBOL, [result], perturbed=True)
        self.assertIn("paths merged at instructions [5, 8, 11, 14, 17, 20]", text)
        self.assertNotIn("absorb", text)

    def test_without_the_rule_the_joining_run_meets_the_bound(self):
        with mock.patch.object(induction.POLICY, "absorbed_decisions", False):
            message = self.refused(JOINED, "more than 3 unknown branch conditions on one path")
        self.assertIn("relational loop induction (kit#137): real compile of func_08028C34: more than 3", message)

    def test_live_decisions_before_a_join_still_count(self):
        # the chain's last arm needs four live decisions: refused at a bound of three, admitted at four
        self.refused(CHAINED, "more than 3 unknown branch conditions on one path")
        with mock.patch.object(semantics, "MAX_DECISIONS", 4):
            self.bounded(CHAINED)
            (result,) = self.compare(CHAINED)
        self.assertIn("paths merged at instructions", semantics.record(T.SYMBOL, [result], perturbed=True))

    def test_a_decision_before_the_join_stays_live(self):
        # the outer decision and the chain's three: four live at a bound of three, so refused; admitted at four
        self.refused(NESTED, "more than 3 unknown branch conditions on one path")
        with mock.patch.object(semantics, "MAX_DECISIONS", 4):
            (result,) = self.compare(NESTED)
        self.assertIn("paths merged at instructions", semantics.record(T.SYMBOL, [result], perturbed=True))

    def test_a_loop_cut_run_counts_every_decision(self):
        # no join opens in a loop-cut run, so nothing is absorbed: the loop's own run is unchanged
        body = FRAME + T.loop() + MEMBER + END
        with mock.patch.object(semantics, "MAX_DECISIONS", 32):
            (result,) = self.compare(body)
        self.assertEqual(result[:4], ("func_08028C34", 2, [7], []))


class BoundTests(unittest.TestCase):
    """InductionExecutor.decision_bound_reached on its own: the count it compares with MAX_DECISIONS"""

    def executor(self, decisions, absorbed, *, joining=True, enabled=True):
        executor = object.__new__(induction.InductionExecutor)
        executor.context = types.SimpleNamespace(joining=joining, absorbed_decisions=enabled)
        executor.decisions, executor.absorbed = [True] * decisions, set(range(absorbed))
        return executor

    def test_only_live_decisions_count_in_the_joining_run(self):
        with mock.patch.object(semantics, "MAX_DECISIONS", 5):
            self.assertFalse(self.executor(9, 5).decision_bound_reached())     # 4 live
            self.assertTrue(self.executor(10, 5).decision_bound_reached())     # 5 live
            self.assertTrue(self.executor(5, 0).decision_bound_reached())

    def test_every_decision_counts_outside_it(self):
        with mock.patch.object(semantics, "MAX_DECISIONS", 5):
            for options in (dict(joining=False), dict(enabled=False)):
                self.assertTrue(self.executor(5, 4, **options).decision_bound_reached(), options)
                self.assertFalse(self.executor(4, 4, **options).decision_bound_reached(), options)

    def test_the_plain_executor_counts_every_decision(self):
        executor = object.__new__(semantics.Executor)
        with mock.patch.object(semantics, "MAX_DECISIONS", 2):
            executor.decisions = [True, False]
            self.assertTrue(executor.decision_bound_reached())
            executor.decisions = [True]
            self.assertFalse(executor.decision_bound_reached())

    def test_the_switch_is_on_the_policy(self):
        self.assertIs(induction.LoopInduction.absorbed_decisions, True)
        context = induction.Context("f", {"real": ""}, "s", {}, induction.POLICY)
        self.assertTrue(context.absorbed_decisions)
        with mock.patch.object(induction.POLICY, "absorbed_decisions", False):
            self.assertFalse(induction.Context("f", {"real": ""}, "s", {}, induction.POLICY).absorbed_decisions)


if __name__ == "__main__":
    unittest.main()
