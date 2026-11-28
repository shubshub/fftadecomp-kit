"""agbcc far jumps beside the owner switch (owner_switch_buffer_profile.FAR_JUMPS, the kit's X1 rule).

Assembled owners are walked with owner_switch_buffer_profile.walk under the plain stack-argument proof
(test_owner_switch_thunks' fixture), so each hostile LR flow and target can be written down directly.
"""
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "tests"))
import far_jump_profile as far_jump
import owner_switch_buffer_profile as owner_switch
# Modules, not their classes: importing a TestCase class would make it run here again.
import test_owner_switch_tables as tables
import test_owner_switch_thunks as thunks

A = thunks.A
PROLOGUE = "push {r4, lr}\nsub sp, #8\nadds r4, r1, #0\n"
EPILOGUE = "add sp, #8\npop {r4}\npop {r1}\nbx r1\n"


def caller(*, case0="mov r0, sp\nmovs r1, #0\nbl callee\nbl tail", case1="movs r0, #1\nbl tail",
           case2="add r0, sp, #4\nmovs r1, #0\nbl callee\nbl tail", extra="", tail=EPILOGUE,
           guard="cmp r0, #2\nbhi default\n"):
    """caller(index, out): a three-entry guarded table whose cases reach the shared tail by BL."""
    return (PROLOGUE + guard +
            "dispatch: lsls r0, r0, #2\nldr r1, pointer\nadds r0, r0, r1\nldr r0, [r0]\nmov pc, r0\n"
            ".balign 4, 0\npointer: .word table\ntable: .word case0, case1, case2\n"
            f"case0: {case0}\ncase1: {case1}\ncase2: {case2}\n"
            f"default: movs r0, #0\n{extra}tail: {tail}")


class AssembledFarJumpTests(unittest.TestCase):
    setUp = thunks.AssembledProvenanceTests.setUp
    fixture = thunks.AssembledProvenanceTests.fixture
    plain = thunks.AssembledProvenanceTests.plain
    walk = thunks.AssembledProvenanceTests.walk
    linked = tables.AssembledTablesTests.linked

    def owner(self, **parts):
        return self.fixture(body=caller(**parts))

    def assertFarJumpRefused(self, message, f=None, **parts):
        with self.assertRaisesRegex(ValueError, message):
            self.walk(f if f is not None else self.owner(**parts), active=False)

    # Admitted.

    def test_bls_to_a_shared_tail_are_far_jumps(self):
        f = self.owner()
        calls, words = self.linked(f)
        proof = self.plain(f)
        walked = owner_switch.walk(proof, f["data"], A, calls, words)
        owner = proof.owner_switch
        tail = f["symbols"]["tail"]
        self.assertEqual(owner.branches, {})
        self.assertEqual(set(owner.far_jumps.values()), {tail})
        self.assertEqual(len(owner.far_jumps), 3)
        record = owner.evidence()
        self.assertEqual(record["far_jumps"], dict(policy=far_jump.SCHEMA, edges=[
            [site - A, tail - A] for site in sorted(owner.far_jumps)]))
        self.assertNotIn("far_default", record)
        line, = owner.lines()
        self.assertIn("; " + owner_switch.FAR_JUMPS_RULE.format(schema=far_jump.SCHEMA, count=3), line)
        # The walk took each through X1's own branch: its instructions are marked for every successor rule.
        self.assertEqual({item.address: item.far_jump_target for item in walked
                          if getattr(item, "far_jump_target", None) is not None}, owner.far_jumps)
        self.assertEqual(far_jump.record(walked, A), record["far_jumps"]["edges"])

    def test_several_tables_take_far_jumps(self):
        f = self.fixture(body=tables.caller(arm1="bl done"))
        proof = self.walk(f, active=False)
        record = proof.owner_switch.evidence()
        self.assertEqual(record["policy"], owner_switch.TABLES_NAME)
        self.assertEqual([edge[1] for edge in record["far_jumps"]["edges"]], [f["symbols"]["done"] - A])
        line, = proof.owner_switch.lines()
        self.assertNotIn("no local BL", line)
        self.assertIn(owner_switch.FAR_JUMPS_RULE.format(schema=far_jump.SCHEMA, count=1), line)

    def test_the_far_default_is_kept_as_before(self):
        # Every BL reaches the guard's own default: the far default rule takes them, not X1.
        f = self.owner(guard="cmp r0, #2\nbls dispatch\nbl default\n", case0="movs r0, #1\nb tail",
                       case1="movs r0, #2\nb tail", case2="movs r0, #3\nb tail")
        proof = self.walk(f, active=False)
        record = proof.owner_switch.evidence()
        self.assertIn("far_default", record)
        self.assertNotIn("far_jumps", record)
        self.assertEqual(proof.owner_switch.far_jumps, {})

    def test_the_walk_is_repeatable(self):
        f = self.owner()
        first = self.walk(f, active=False)
        second = self.walk(f, active=False)
        self.assertEqual(first.fingerprint(), second.fingerprint())
        self.assertEqual(first.owner_switch.evidence(), second.owner_switch.evidence())

    # Refused: LR read after a far jump.

    def test_a_same_owner_call_that_returns_through_lr_refuses(self):
        # A real subroutine call: LR left the walk's return registers at the BL, so its `bx lr` is an
        # unproved indirect transfer to the walk, before the LR-dead proof would see the read.
        self.assertFarJumpRefused(r"non-leaf indirect control flow requires linked CFG verification|"
                                  r"far jump: the continuation in LR is read at 0x",
                                  case1="movs r0, #1\nbl sub\nb tail", extra="sub: movs r0, #2\nbx lr\n")

    def test_a_push_of_lr_after_a_far_jump_refuses(self):
        self.assertFarJumpRefused(r"far jump: the continuation in LR is read at 0x",
                                  case1="movs r0, #1\nbl sub", extra="sub: push {lr}\npop {r2}\nb tail\n")

    def test_lr_read_after_a_join_refuses(self):
        # case1 reaches the join by a far jump, case2 by falling through; the join reads LR.
        self.assertFarJumpRefused(r"far jump: the continuation in LR is read at 0x",
                                  case1="movs r0, #1\nbl join", case2="add r0, sp, #4\nmovs r1, #0\nbl callee",
                                  extra="join: mov r2, lr\nb tail\n")

    # Refused: the target.

    def test_a_bl_into_the_middle_of_a_bl_pair_refuses(self):
        self.assertFarJumpRefused("structural inventory is not closed|instruction boundary|middle of an instruction",
                                  case1="movs r0, #1\nbl pair + 2", extra="pair: bl callee\nb tail\n")

    def test_a_bl_into_the_table_refuses(self):
        self.assertFarJumpRefused("structural inventory is not closed|instruction boundary|overlaps the switch",
                                  case1="movs r0, #1\nbl table")

    def test_a_bl_to_another_symbols_start_refuses(self):
        f = self.owner()
        rows = json.loads(f["mapping"])
        tail = f["symbols"]["tail"]
        rows.append(dict(rom=f"0x{tail:08X}", end=f"0x{tail + 2:08X}", mode="thumb", instrs=1))
        calls, words = self.linked(f)
        f = dict(f, mapping=json.dumps(rows).encode())
        # The refinement already ends the owner at the indexed start; the far-jump check itself is
        # pinned by test_the_owner_graph_must_hold_every_target.
        with self.assertRaisesRegex(ValueError, "structural inventory is not closed|targets a symbol start"):
            owner_switch.walk(self.plain(f), f["data"], A, calls, words)

    def test_the_owner_graph_must_hold_every_target(self):
        f = self.owner()
        proof = self.walk(f, active=False)
        instructions, _ = proof.owner_switch.graph
        branches = dict(proof.owner_switch.far_jumps)
        site = min(branches)
        for name, forged, message in (
                ("target outside the graph", {**branches, site: A + len(f["data"]) - 2},
                 "canonical pair to an owner instruction"),
                ("a call site", {**branches}, "canonical pair to an owner instruction")):
            with self.subTest(name=name):
                calls = {site: branches[site]} if name == "a call site" else {}
                with self.assertRaisesRegex(ValueError, message):
                    owner_switch.far_jumps(instructions, A, A + len(f["data"]), forged, calls, frozenset())
        with self.assertRaisesRegex(ValueError, "targets a symbol start"):
            owner_switch.far_jumps(instructions, A, A + len(f["data"]), branches, {}, frozenset(branches.values()))
        # The canonical pair itself, its target dropped from the decoded owner instructions (as a table,
        # pool or pointer word is never one): the target check refuses on its own.
        target = branches[site]
        decoded = {at: item for at, item in instructions.items() if at != target}
        with self.assertRaisesRegex(ValueError, "canonical pair to an owner instruction"):
            owner_switch.far_jumps(decoded, A, A + len(f["data"]), branches, {}, frozenset())

    def test_the_owner_switch_checks_mapped_starts_itself(self):
        # A mapped start at the shared tail already ends the real refinement there
        # (test_a_bl_to_another_symbols_start_refuses); under a refinement that ignores it, the owner
        # switch's own start check refuses the far jumps to it.
        import analyze
        f = self.owner()
        calls, words = self.linked(f)
        tail = f["symbols"]["tail"]
        rows = json.loads(f["mapping"])
        rows.append(dict(rom=f"0x{tail:08X}", end=f"0x{tail + 2:08X}", mode="thumb", instrs=1))
        f = dict(f, mapping=json.dumps(rows).encode())
        refine = analyze.refine_function

        def forced(data, address, functions, *args, **kwargs):
            return refine(data, address, [row for row in functions if int(row["rom"], 16) != tail], *args, **kwargs)
        with patch.object(analyze, "refine_function", forced), self.assertRaisesRegex(
                ValueError, r"owner switch far jump at 0x[0-9A-F]{8} targets a symbol start"):
            owner_switch.walk(self.plain(f), f["data"], A, calls, words)

    def test_a_walk_that_takes_other_far_jumps_refuses(self):
        # The walk re-derives each target; a forged authenticated set differs from it.
        f = self.owner()
        calls, words = self.linked(f)
        real = owner_switch.far_jumps

        def forged(instructions, address, end, branches, calls, starts):
            jumps = real(instructions, address, end, branches, calls, starts)
            site = min(jumps)
            return {**jumps, site: jumps[site] + 2}
        with patch.object(owner_switch, "far_jumps", forged), self.assertRaisesRegex(
                ValueError, "owner switch far jump differs from its authenticated owner graph"):
            owner_switch.walk(self.plain(f), f["data"], A, calls, words)

    def test_a_walk_that_takes_fewer_far_jumps_refuses(self):
        # An authenticated site the walk never takes as a far jump (here an instruction that is no BL):
        # the taken set must equal the authenticated one.
        f = self.owner()
        calls, words = self.linked(f)
        real = owner_switch.far_jumps
        default = f["symbols"]["default"]

        def forged(instructions, address, end, branches, calls, starts):
            jumps = real(instructions, address, end, branches, calls, starts)
            return {**jumps, default: min(jumps.values())}
        with patch.object(owner_switch, "far_jumps", forged), self.assertRaisesRegex(
                ValueError, "owner switch walk took far jumps other than its authenticated ones"):
            owner_switch.walk(self.plain(f), f["data"], A, calls, words)

    # The policies.

    def test_the_disabled_policies_refuse_as_before(self):
        for policy in (owner_switch.FAR_JUMPS, far_jump.POLICY):
            with self.subTest(policy=type(policy).__name__), patch.object(policy, "enabled", False):
                self.assertFarJumpRefused("owner switch excludes local BL control")

    def test_the_owner_switch_frame_schema_takes_no_far_jump(self):
        # With no buffer call, data_buffer_profile.owner_switch_frame keeps the one-table owner without
        # local BLs it was reviewed for: far jumps need an inspected buffer call, as several tables do.
        import data_buffer_profile as data_buffer
        import match
        f = self.owner(case0="movs r0, #0\nmovs r1, #0\nbl callee\nbl tail",
                       case2="movs r0, #2\nmovs r1, #0\nbl callee\nbl tail")
        calls, words = self.linked(f)
        proof = self.plain(f)
        instructions = owner_switch.walk(proof, f["data"], A, calls, words)
        self.assertFalse(proof.buffer_evidence())
        self.assertEqual(len(proof.owner_switch.far_jumps), 3)
        self.assertEqual(len(proof.owner_switch.layouts()), 1)
        self.assertTrue(match.uses_stack_frame(instructions))
        with self.assertRaisesRegex(ValueError, "owner switch frame proof excludes several tables and far jumps"):
            data_buffer.owner_switch_frame(proof, calls, {}, instructions)

    def test_the_bounded_index_leaf_takes_no_far_jump(self):
        from stack_index_precondition_profile import StackIndexV2BufferProof
        f = self.owner(case0="movs r0, #2\nbl tail", case2="movs r0, #3\nbl tail")
        calls, words = self.linked(f)
        self.assertEqual(calls, {})
        proof = StackIndexV2BufferProof(f["rom"], f["mapping"], f["index"], b"{}", data=f["data"], address=A)
        with self.assertRaisesRegex(ValueError, "owner switch excludes local BL control"):
            owner_switch.OwnerSwitch(proof, f["data"], A, calls, words)


if __name__ == "__main__":
    unittest.main()
