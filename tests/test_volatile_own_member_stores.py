"""Own-member stores: a store behind a barrier that puts a pinned member's own content back into that member is not
hidden pinned content (volatile_loop_induction, obligation 7, LoopInduction.own_member_stores).

0x0813C0EC's block 10 (`winin_lo &= ~0x20; winin_hi |= 0x20;`) inside a joined block: without the rule every
later join's barrier hides those stores, each join is given up and the paths multiply.  Content of another member,
content read at another offset or width, and a member's content stored anywhere else still count.  A loop's cut and
back edge ask the same question of their barriers, so the rule applies there too.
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

FRAME, END, MEMBER, CALL = T.FRAME, T.END, T.MEMBER, T.CALL
OBJECT = ("sym", T.SYMBOL)


def blocks(*update, count=4, first=30):
    """`count` if-blocks in a row, each updating the object through r1 and rejoining before the next; r1-r3 are
    reset after each update, so no call is handed the object's address and no member's content is live in a
    register at a join"""
    return tuple(line for n in range(count) for line in
                 (f"cmp\tr0, #{n + 1}", f"beq\t.L{first + n}", "ldr\tr1, .L3", *update, "mov\tr1, r5",
                  "mov\tr2, #0", "mov\tr3, #0", f".L{first + n}:"))


# `unknown_3C &= ~0x20` in each block: the member's own content back into it
OWN = ("ldrb\tr2, [r1, #@P@]", "mov\tr3, #32", "bic\tr2, r2, r3", ("real", "ldrb\tr3, [r1, #@P@]"),
       "strb\tr2, [r1, #@P@]")
# `unknown_3C = unknown_3D & ~0x20`: another member's content
OTHER = ("ldrb\tr2, [r1, #@Q@]", ("real", "ldrb\tr3, [r1, #@P@]"), "mov\tr3, #32", "bic\tr2, r2, r3",
         "strb\tr2, [r1, #@P@]")
# `unknown_3D = unknown_3C`: a member's content into another member
MOVED = ("ldrb\tr2, [r1, #@P@]", ("real", "ldrb\tr3, [r1, #@Q@]"), "strb\tr2, [r1, #@Q@]")
# `unknown_3C |= unknown_02[0]`: the member's own content and an unpinned member's
UNPINNED = ("ldrb\tr2, [r1, #@P@]", "ldrb\tr3, [r1, #2]", "orr\tr2, r2, r3", ("real", "ldrb\tr3, [r1, #@P@]"),
            "strb\tr2, [r1, #@P@]")
OWN_TEXT = "pinned members' own content stored back behind a barrier at offsets [0x3c]"


def body(update):
    return FRAME + blocks(*update) + CALL + MEMBER + END


PATHS = "relational loop induction (kit#137): func_08028C34 has more than 8 paths; the semantic check is bounded"


class OwnMemberStoreTests(T.Base):
    def setUp(self):
        patcher = mock.patch.object(semantics, "MAX_PATHS", 8)
        patcher.start()
        self.addCleanup(patcher.stop)

    def refused(self, body):
        """refused at the path bound inside the induction: the joins were given up"""
        self.bounded(body)
        with self.assertRaises(semantics.SemanticError) as caught:
            self.compare(body)
        self.assertIn(PATHS, str(caught.exception))

    def test_a_members_own_update_in_joined_blocks(self):
        self.bounded(body(OWN))
        (result,) = self.compare(body(OWN))
        text = semantics.record(T.SYMBOL, [result], perturbed=True)
        self.assertIn("paths merged at instructions", text)
        self.assertIn("pinned members' own content stored back behind a barrier at offsets [0x3c]", text)

    def test_without_the_rule_every_join_is_given_up(self):
        with mock.patch.object(induction.POLICY, "own_member_stores", False):
            self.refused(body(OWN))

    def test_another_members_content_still_counts(self):
        self.refused(body(OTHER))

    def test_a_members_content_in_another_member_still_counts(self):
        self.refused(body(MOVED))

    def test_a_record_without_such_a_store_keeps_its_text(self):
        (result,) = self.compare(FRAME + T.diamonds(4) + CALL + MEMBER + END)
        self.assertNotIn("own content", semantics.record(T.SYMBOL, [result], perturbed=True))

    def test_an_unpinned_members_content_beside_its_own(self):
        # only the value's pinned loads must read the member itself; a load of unknown_02 is no pinned content
        (result,) = self.compare(body(UNPINNED))
        self.assertIn(OWN_TEXT, semantics.record(T.SYMBOL, [result], perturbed=True))
        with mock.patch.object(induction.POLICY, "own_member_stores", False):
            self.refused(body(UNPINNED))


class LoopBarrierTests(T.Base):
    """the barriers of a loop ask InductionExecutor.behind as a join's do: the rule applies at a loop's back edge
    and at its cut, with no join in the function"""

    def test_a_members_own_update_inside_a_loop(self):
        looped = FRAME + T.loop("ldr\tr1, .L3", *OWN) + MEMBER + END
        (result,) = self.compare(looped)
        text = semantics.record(T.SYMBOL, [result], perturbed=True)
        self.assertIn("loops by relational induction at instructions [3]", text)
        self.assertNotIn("paths merged", text)
        self.assertIn(OWN_TEXT, text)
        with mock.patch.object(induction.POLICY, "own_member_stores", False):
            self.refused(looped, "the loop leaves the content of a pinned member in memory its barrier would hide")

    def test_a_members_own_update_before_a_loop(self):
        looped = FRAME + ("ldr\tr1, .L3", *OWN, "mov\tr1, r5", "mov\tr2, #0", "mov\tr3, #0") + T.loop() + \
            MEMBER + END
        (result,) = self.compare(looped)
        text = semantics.record(T.SYMBOL, [result], perturbed=True)
        self.assertNotIn("paths merged", text)
        self.assertIn(OWN_TEXT, text)
        with mock.patch.object(induction.POLICY, "own_member_stores", False):
            self.refused(looped, "the content of a pinned member is in memory the loop's barrier would hide")


def at(offset):
    return semantics.add(OBJECT, offset)


def load(offset, width=1):
    return ("load", width, at(offset), ("barrier", 1))


class StoreShapeTests(unittest.TestCase):
    """InductionExecutor.own_member_store on its own: offsets 0x3C and 0x3D are pinned bytes"""

    def executor(self, enabled=True):
        executor = object.__new__(induction.InductionExecutor)
        executor.context = types.SimpleNamespace(own_member_stores=enabled)
        executor.symbol, executor.size, executor.pinned = T.SYMBOL, 0x3E, {0x3C: 1, 0x3D: 1}
        return executor

    def store(self, offset, value, width=1):
        return ("store", width, at(offset), value, 3, False, True)

    def test_the_members_own_content(self):
        executor = self.executor()
        for value in (load(0x3C), ("and", load(0x3C), 0xDF), ("orr", ("and", load(0x3C), 0xDF), ("arg", 1)), 7,
                      ("orr", load(0x3C), load(0x02))):     # an unpinned member's content beside its own
            self.assertTrue(executor.own_member_store(self.store(0x3C, value)), value)

    def test_anything_else(self):
        executor = self.executor()
        for entry in (self.store(0x3C, load(0x3D)),                         # another member
                      self.store(0x3C, ("orr", load(0x3C), load(0x3D))),    # and another member
                      self.store(0x3C, load(0x3C, 2)),                      # read at another width
                      self.store(0x3C, load(0x3C), width=2),                # stored at another width
                      self.store(0x3C, load(0x3C, 2), width=2),             # both wider than the member
                      self.store(0x3D, load(0x3C)),                         # into another member
                      self.store(0x00, load(0x00, 2), width=2),             # not a pinned member
                      ("store", 1, ("arg", 1), load(0x3C), 3, False, True)):  # not the object
            self.assertFalse(executor.own_member_store(entry), entry)
        self.assertFalse(self.executor(enabled=False).own_member_store(self.store(0x3C, load(0x3C))))

    def test_the_switch_is_on_the_policy(self):
        self.assertIs(induction.LoopInduction.own_member_stores, True)
        with mock.patch.object(induction.POLICY, "own_member_stores", False):
            self.assertFalse(induction.Context("f", {"real": ""}, "s", {}, induction.POLICY).own_member_stores)
        self.assertTrue(induction.Context("f", {"real": ""}, "s", {}, induction.POLICY).own_member_stores)


if __name__ == "__main__":
    unittest.main()
