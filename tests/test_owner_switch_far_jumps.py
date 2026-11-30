"""agbcc far jumps beside the owner switch (owner_switch_buffer_profile.FAR_JUMPS, the kit's far-jump rule).

Assembled owners are walked with owner_switch_buffer_profile.walk under the plain stack-argument proof
(test_owner_switch_thunks' fixture), so each hostile LR flow and target can be written down directly.
"""
import json
import os
from pathlib import Path
import runpy
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "tests"))
import far_jump_profile as far_jump
import owner_switch_buffer_profile as owner_switch
# Modules, not their classes: importing a TestCase class would make it run here again.
import test_data_buffer_calls as data_calls
import test_owner_switch_far_default as far_default
import test_owner_switch_shared_far_default as shared_far_default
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
        # The walk took each through the far-jump rule's own branch: its instructions are marked for every
        # successor rule.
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
        # Every BL reaches the guard's own default: the far default rule takes them, not the far-jump rule.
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

    def test_the_walk_checks_each_far_jump_target_against_the_tables_itself(self):
        # Every hostile target above refuses first in the refinement. Under the refinement of a
        # same-sized clean two-table owner (its closure and descriptors are byte-identical apart from the
        # target), the walk's own selector-bound check refuses a far jump into the second table's guard or
        # dispatch, or into the first dispatch.
        import analyze
        clean = self.fixture(body=tables.caller(arm1="bl done"))
        calls, words = self.linked(clean)
        refine = analyze.refine_function
        for target in ("guard2", "dispatch2", "dispatch + 4"):
            with self.subTest(target=target):
                hostile = self.fixture(body=tables.caller(arm1=f"bl {target}"))
                self.assertEqual(len(hostile["data"]), len(clean["data"]))
                self.assertNotEqual(hostile["data"], clean["data"])

                def forced(data, *args, _hostile=hostile["data"], **kwargs):
                    return refine(clean["data"] if data == _hostile else data, *args, **kwargs)
                with patch.object(analyze, "refine_function", forced):
                    with self.assertRaisesRegex(ValueError,
                                                "switch selector bound is bypassed by an unverified predecessor edge"):
                        owner_switch.walk(self.plain(hostile), hostile["data"], A, calls, words)
                    # The clean owner walks under the same patch.
                    owner_switch.walk(self.plain(clean), clean["data"], A, calls, words)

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
        import struct
        f = self.owner(case0="movs r0, #0\nmovs r1, #0\nbl callee\nbl tail",
                       case1="ldr r3, objword\nldr r3, [r3]\nstr r3, [r4]\nbl tail",
                       case2="movs r0, #2\nmovs r1, #0\nbl callee\nbl tail",
                       tail=EPILOGUE + ".balign 4, 0\nobjword: .word 0x02001000\n")
        calls, words = self.linked(f)
        proof = self.plain(f)
        instructions = owner_switch.walk(proof, f["data"], A, calls, words)
        self.assertFalse(proof.buffer_evidence())
        self.assertEqual(len(proof.owner_switch.far_jumps), 3)
        self.assertEqual(len(proof.owner_switch.layouts()), 1)
        self.assertTrue(match.uses_stack_frame(instructions))
        frame = "owner switch frame proof excludes several tables and far jumps"
        with self.assertRaisesRegex(ValueError, frame):
            data_buffer.owner_switch_frame(proof, calls, {}, instructions)
        # The composed typed-data proof refuses at the same check.
        offset = max(at for at in range(0, len(f["data"]) - 3, 4)
                     if struct.unpack_from("<I", f["data"], at)[0] == 0x02001000)
        with self.assertRaisesRegex(ValueError, frame):
            data_buffer.prove(f["data"], A, f["rom"], f["mapping"], b'{"gObj": "0x02001000"}', calls,
                              {offset: ("gObj", 0x02001000)}, None, index=f["index"], switch_relocations=words)

    def test_the_bounded_index_leaf_takes_no_far_jump(self):
        from stack_index_precondition_profile import StackIndexV2BufferProof
        f = self.owner(case0="movs r0, #2\nbl tail", case2="movs r0, #3\nbl tail")
        calls, words = self.linked(f)
        self.assertEqual(calls, {})
        proof = StackIndexV2BufferProof(f["rom"], f["mapping"], f["index"], b"{}", data=f["data"], address=A)
        with self.assertRaisesRegex(ValueError, "owner switch excludes local BL control"):
            owner_switch.OwnerSwitch(proof, f["data"], A, calls, words)


# A two-table owner whose first guard reaches the second switch past case 0's 2 KB of calls: agbcc
# writes that guard's default branch as a far BL, which beside two tables is an owner switch far jump.
TWO_TABLES_FAR = (far_default.FAR_SWITCH[:far_default.FAR_SWITCH.index("u32 func_08000200")] + """\
u32 func_08000200(u32 phase, u32 value)
{
    u16 buffer[4];

    switch (phase) {
    case 0:
        C64(1) C64(70) C64(140) C64(210)
        data_02000000[2] = buffer[0];
        break;
    case 1:
        data_02000000[0] = 5;
        break;
    case 2:
        func_08004000(2, buffer);
        data_02000000[3] = buffer[3];
        break;
    case 3:
        data_02000000[4] = 7;
        break;
    case 4:
        data_02000000[1] = 3;
        break;
    }
    switch (value) {
    case 0:
        return 7;
    case 1:
        data_02000000[5] = 1;
        return 9;
    case 2:
        return 11;
    case 3:
        data_02000000[6] = 2;
        return 12;
    case 4:
        return 13;
    }
    return 0;
}
""")


@unittest.skipUnless(data_calls.tools_present(), "fixed compiler and ARM tools required")
class OwnerSwitchRouteReachTests(unittest.TestCase):
    """The far-jump rule's successor-site reach check (test_far_jumps.FarJumpNativeTests, default routes) on
    the routes whose owner switch walk takes far jumps: each is issued and replayed in process under a profiler, and
    every successor-computing kit function it runs must honour far jumps (not SELECTOR)."""

    ROUTES = (("far default off", "far", far_default.FAR_SWITCH % dict(parameters="", before=""), "FAR_DEFAULT"),
              ("shared far default off", "shared",
               shared_far_default.SHARED_SWITCH % dict(parameters="", before=""), "SHARED_FAR_DEFAULT"),
              ("two tables", "tables", TWO_TABLES_FAR, None))

    @classmethod
    def setUpClass(cls):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="owner_switch_far_routes_", dir=scratch)
        import functools
        import match
        cls.roots = {}
        for _, name, source, _ in cls.ROUTES:
            # The fixture links as main's own link does: only that link takes several tables.
            link = functools.partial(match.link_calls, owner_switch_tables=True) if name == "tables" else match.link_calls
            with patch.object(match, "link_calls", link):
                cls.roots[name] = far_default.build_far(Path(cls.temporary.name) / name, source)

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def test_owner_switch_far_jump_routes_reach_only_classified_successor_sites(self):
        import contextlib
        import match_evidence as evidence
        import test_far_jumps as x1
        tools = str(ROOT / "tools")
        reached = {}
        route = None

        def profile(frame, event, argument):
            if event == "call" and frame.f_code.co_filename.startswith(tools):
                reached.setdefault(f"{Path(frame.f_code.co_filename).name}:{frame.f_code.co_name}", set()).add(route)
        for route, name, _, off in self.ROUTES:
            root = self.roots[name]
            report_path = root / "docs/match/08000200.md"
            with contextlib.ExitStack() as stack:
                if off is not None:
                    stack.enter_context(patch.object(getattr(owner_switch, off), "enabled", False))
                stack.enter_context(patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")))
                stack.enter_context(patch.object(sys, "argv", ["match.py", "--root", str(root), "0x08000200"]))
                sys.setprofile(profile)
                try:
                    runpy.run_path(str(ROOT / "tools/match.py"), run_name="__main__")
                except SystemExit as stop:
                    self.assertIn(stop.code, (None, 0), (route, stop.code))
                finally:
                    sys.setprofile(None)
                report = report_path.read_text()
                lines = report.splitlines()
                # Not vacuous: the route issued the far-jump rule's own line and an owner switch line
                # naming the far jumps.
                self.assertTrue(any(line.startswith(far_jump.LINE) for line in lines), route)
                owner_line, = [line for line in lines if line.startswith(owner_switch.LINE)]
                self.assertIn(f"far jumps ({far_jump.SCHEMA}): ", owner_line, route)
                if name == "tables":
                    self.assertIn(f"`{owner_switch.TABLES_NAME}` 0x08000200: 2 tables (", owner_line)
                sys.setprofile(profile)
                try:
                    replayed = evidence.report_matches(report, root, data_calls.A)
                finally:
                    sys.setprofile(None)
                self.assertTrue(replayed, route)
        found = x1.scan()
        sites = {site: sorted(routes) for site, routes in reached.items() if site in found}
        # Each of the three routes ran under the profiler and reached the callee argument walk and the
        # shared far-jump successor rule, so none of them is checked vacuously.
        routes = ["far default off", "shared far default off", "two tables"]
        for site in ("match.py:_check_arguments", "far_jump_profile.py:successors"):
            self.assertEqual(sites.get(site), sorted(routes), site)
        self.assertEqual({site: routes for site, routes in sites.items()
                          if x1.SUCCESSOR_SITES.get(site) not in x1.DEFAULT_ROUTE_KINDS}, {})


if __name__ == "__main__":
    unittest.main()
