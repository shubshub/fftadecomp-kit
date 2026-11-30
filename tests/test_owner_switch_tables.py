"""Several guarded jump tables in one owner switch (owner_switch_buffer_profile.TABLES).

AssembledTablesTests walk assembled two-table owners with owner_switch_buffer_profile.walk under the
plain stack-argument proof, so each hostile control flow and pointer read can be written down directly.
CompiledTablesTests compile natural C callers with the fixed agbcc (test_signed_remainder_leaf's
fixture) and run match.py end to end, on the plain typed-data path and in the division leaf retry.
"""
import os
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "tests"))
import match
import match_evidence as evidence
import data_buffer_profile as data_buffer
import owner_switch_buffer_profile as owner_switch
import owner_switch_thunk_profile as owner_thunks
import signed_remainder_leaf_profile as leaf
# Modules, not their classes: importing a TestCase class would make it run here again.
import test_data_buffer_calls as data_calls
import test_owner_switch_thunks as thunks
import test_signed_remainder_leaf as base

A = thunks.A


def caller(*, first="mov r0, sp\nmovs r1, #0\nbl callee", middle="", first_guard="cmp r0, #2\nbhi second\n",
           second_guard="cmp r0, #1\nguard2: bhi default\n", second_table_pool="",
           arm0="movs r0, #1", arm1="movs r0, #2", prologue="push {r4, r5, lr}\nsub sp, #8\n"
           "adds r4, r1, #0\nadds r5, r0, #0\n"):
    """caller(index, out): a three-entry guarded table, then a two-entry one on index - 1."""
    return (prologue + first_guard +
            "dispatch: lsls r0, r0, #2\nldr r1, pointer\nadds r0, r0, r1\nldr r0, [r0]\nmov pc, r0\n"
            ".balign 4, 0\npointer: .word table\ntable: .word case0, case1, case2\n"
            f"case0: {first}\nb second\ncase1: ldr r3, [r4]\nb second\ncase2: add r0, sp, #4\nmovs r1, #0\nbl callee\n"
            f"second: {middle}subs r0, r5, #1\n{second_guard}"
            "dispatch2: lsls r0, r0, #2\nldr r1, pointer2\nadds r0, r0, r1\nldr r0, [r0]\nmov pc, r0\n"
            f".balign 4, 0\n{second_table_pool}pointer2: .word table2\ntable2: .word arm0, arm1\n"
            f"arm0: {arm0}\nb done\narm1: {arm1}\nb done\n"
            "default: movs r0, #0\ndone: add sp, #8\npop {r4, r5}\npop {r1}\nbx r1\n")


class AssembledTablesTests(unittest.TestCase):
    setUp = thunks.AssembledProvenanceTests.setUp
    fixture = thunks.AssembledProvenanceTests.fixture
    plain = thunks.AssembledProvenanceTests.plain
    walk = thunks.AssembledProvenanceTests.walk

    def linked(self, f):
        """The owner graph's calls and table words, with the pool rule as OwnerSwitch refines it."""
        import json
        import analyze
        import interposed_pool_switch as pool
        import owner_graph_profile as graph
        refinement = analyze.refine_function(f["data"], A, json.loads(f["mapping"]), max_bytes=len(f["data"]),
                                             max_instructions=len(f["data"]) // 2, rom_end=0x09000000,
                                             same_owner_long_branches=True, interposed_pool_switch=pool.POLICY.enabled)
        _, _, _, calls, words = graph.graph(f["data"], A, refinement)
        return calls, words

    def two(self, **parts):
        return self.fixture(body=caller(**parts))

    def assertTablesRefused(self, message, active=False, **parts):
        with self.assertRaisesRegex(ValueError, message):
            self.walk(self.two(**parts), active=active)

    # Admitted.

    def test_two_tables_are_admitted_and_recorded(self):
        f = self.two()
        proof = self.walk(f, active=False)
        record = proof.owner_switch.evidence()
        self.assertEqual(record["policy"], owner_switch.TABLES_NAME)
        self.assertNotIn("switch", record)
        self.assertEqual([table["switch"]["bound"] for table in record["tables"]], [2, 1])
        line, = proof.owner_switch.lines()
        self.assertRegex(line, r"^\* buffer owner switch: `guarded-switch-owner-tables-v1` 0x08010000: 2 tables "
                               r"\(dispatch at 0x0801[0-9A-F]{4}, bound 2, 3 successors, table [0-9a-f]{16}; "
                               r"dispatch at 0x0801[0-9A-F]{4}, bound 1, 2 successors, table [0-9a-f]{16}\); "
                               + re.escape(owner_switch.TABLES_POINTER_RULE) + "; no local BL$")
        self.assertTrue(proof.buffer_evidence())

    def test_each_transfer_takes_only_its_own_table(self):
        f = self.two()
        proof = self.walk(f, active=False)
        symbols = f["symbols"]
        _, words = self.linked(f)
        layouts, transfers, _ = owner_switch.walk_tables(proof.owner_switch, f["data"], A, words)
        self.assertEqual(len(layouts), 2)
        first, second = sorted(transfers)
        self.assertEqual(set(transfers[first]), {symbols["case0"], symbols["case1"], symbols["case2"]})
        self.assertEqual(set(transfers[second]), {symbols["arm0"], symbols["arm1"]})
        self.assertEqual([table["successors"] for table in proof.owner_switch.record["tables"]],
                         [list(transfers[first]), list(transfers[second])])

    def test_a_pool_table_keeps_its_pool_bytes_reserved(self):
        # The second table behind its dispatch's literal pool (interposed_pool_switch): a word the
        # owner reads before the dispatch sits between the transfer and the table pointer.
        import interposed_pool_switch as pool
        f = self.two(middle="ldr r2, poolword\n", second_table_pool="poolword: .word 0x02000000\n",
                     second_guard="cmp r0, #1\nguard2: bls dispatch2\nb default\n")
        proof = self.walk(f, active=False)
        first, second = proof.owner_switch.record["tables"]
        self.assertNotIn("pool_policy", first["switch"])
        self.assertEqual(second["switch"]["pool_policy"], pool.NAME)
        _, words = self.linked(f)
        _, _, reserved = owner_switch.walk_tables(proof.owner_switch, f["data"], A, words)
        layout = second["switch"]
        self.assertEqual(reserved, set(range(A + layout["dispatch"] + 10, A + layout["literal"])))
        self.assertTrue(reserved)
        line, = proof.owner_switch.lines()
        self.assertIn(", " + pool.RULE.format(words=layout["interposed_words"]) + ")", line)

    def test_scalar_words_in_any_table_refuse(self):
        # The second table's descriptor given scalar words nothing reads (interposed, not the pool
        # rule's): the owner switch refuses it as it refuses a lone table with them.
        import analyze
        f = self.two()
        calls, words = self.linked(f)
        refine = analyze.refine_function

        def scalar(*args, **kwargs):
            refinement = refine(*args, **kwargs)
            refinement["word_switches"][1] = dict(refinement["word_switches"][1], interposed_words=2)
            return refinement
        with patch.object(analyze, "refine_function", scalar), self.assertRaisesRegex(
                ValueError, "owner switch requires one guarded table without scalar words"):
            owner_switch.walk(self.plain(f), f["data"], A, calls, words)

    def test_only_the_default_path_links_take_several_tables(self):
        # selected_switch_layout and call_bindings stay strict by default (test_multiple_switch_owner_
        # prerequisite pins that); main's link and the data-buffer replay's link opt in.
        f = self.two()
        _, words = self.linked(f)
        with self.assertRaisesRegex(ValueError, "switch words must describe an adjacent table and forward local cases"):
            match.selected_switch_layout(f["data"], A, words)
        layout = match.selected_switch_layout(f["data"], A, words, owner_switch_tables=True)
        self.assertEqual(layout["policy"], owner_switch.TABLES_NAME)
        self.assertEqual([switch["bound"] for switch in layout["switches"]], [2, 1])
        with patch.object(owner_switch.TABLES, "enabled", False), self.assertRaisesRegex(
                ValueError, "switch words must describe an adjacent table and forward local cases"):
            match.selected_switch_layout(f["data"], A, words, owner_switch_tables=True)
        with self.assertRaisesRegex(ValueError, "opt-in must be Boolean"):
            match.selected_switch_layout(f["data"], A, words, owner_switch_tables=1)

    def test_the_walk_is_repeatable(self):
        f = self.two()
        first = self.walk(f, active=False).owner_switch.evidence()
        self.assertEqual(self.walk(f, active=False).owner_switch.evidence(), first)

    # Refused.

    def test_a_branch_into_the_second_guard_refuses(self):
        # case0 enters the second table's guard without its comparison: the refinement refuses.
        self.assertTablesRefused("structural inventory is not closed", first="mov r0, sp\nbl callee\nb guard2")

    def test_the_walk_checks_every_table_guard_itself(self):
        # The same bypass with the refinement of a same-sized clean owner forced (its closure and
        # descriptors are byte-identical apart from the branch): the walk's own check of the second
        # table's guard refuses.
        import analyze
        clean = self.two(first="mov r0, sp\nbl callee\nb second")
        calls, words = self.linked(clean)
        hostile = self.two(first="mov r0, sp\nbl callee\nb guard2")
        self.assertEqual(len(hostile["data"]), len(clean["data"]))
        self.assertNotEqual(hostile["data"], clean["data"])
        refine = analyze.refine_function

        def forced(data, *args, **kwargs):
            return refine(clean["data"] if data == hostile["data"] else data, *args, **kwargs)
        with patch.object(analyze, "refine_function", forced):
            with self.assertRaisesRegex(ValueError, "switch selector bound is bypassed by an unverified predecessor edge"):
                owner_switch.walk(self.plain(hostile), hostile["data"], A, calls, words)
            # The clean owner walks under the same patch.
            owner_switch.walk(self.plain(clean), clean["data"], A, calls, words)

    def test_a_branch_into_the_second_dispatch_refuses(self):
        # Entering the dispatch itself: the refinement finds no closed table there.
        self.assertTablesRefused("structural inventory is not closed", first="mov r0, sp\nbl callee\nb dispatch2")

    def test_a_second_guard_that_does_not_bound_its_table_refuses(self):
        # A guard that admits index 2 into a two-entry table is no table at all.
        self.assertTablesRefused("structural inventory is not closed", second_guard="cmp r0, #2\nbhi default\n")

    # The owner switch's far jumps (owner_switch_buffer_profile.FAR_JUMPS, the far-jump rule on the owner walk) take
    # these BLs; with that rule off, this rule's own refusal stands (test_owner_switch_far_jumps).
    @patch.object(owner_switch.FAR_JUMPS, "enabled", False)
    def test_a_local_bl_beside_two_tables_refuses(self):
        self.assertTablesRefused("owner switch excludes local BL control", arm1="bl done")

    # The owner switch's far jumps (owner_switch_buffer_profile.FAR_JUMPS, the far-jump rule on the owner walk) take
    # these BLs; with that rule off, this rule's own refusal stands (test_owner_switch_far_jumps).
    @patch.object(owner_switch.FAR_JUMPS, "enabled", False)
    def test_a_far_default_arm_beside_two_tables_refuses(self):
        # The first table's own far default arm (bls dispatch; bl default) is a local BL too.
        self.assertTablesRefused("owner switch excludes local BL control",
                                 first_guard="cmp r0, #2\nbls dispatch\nbl second\n")

    # The two tests above' inputs with the owner switch far jumps on: each BL is the far-jump rule's
    # `bl .Ln`, admitted beside both tables (test_owner_switch_far_jumps pins the record and the line);
    # the same input with LR read at the target refuses.
    FAR_JUMP_INPUTS = (("test_a_local_bl_beside_two_tables_refuses", dict(arm1="bl done"), "done"),
                       ("test_a_far_default_arm_beside_two_tables_refuses",
                        dict(first_guard="cmp r0, #2\nbls dispatch\nbl second\n"), "second"))

    def test_the_far_jumps_take_these_inputs(self):
        for name, change, label in self.FAR_JUMP_INPUTS:
            with self.subTest(name=name):
                f = self.two(**change)
                owner = self.walk(f, active=False).owner_switch
                self.assertEqual(len(owner.layouts()), 2)
                self.assertEqual(owner.branches, {})
                self.assertEqual(list(owner.far_jumps.values()), [f["symbols"][label]])

    def test_each_input_with_lr_read_at_its_target_still_refuses(self):
        for name, change, label in self.FAR_JUMP_INPUTS:
            edited = {key: text.replace(f"bl {label}", f"bl read_{label}") for key, text in change.items()}
            with self.subTest(name=name), self.assertRaisesRegex(
                    ValueError, "far jump: the continuation in LR is read at 0x"):
                self.walk(self.fixture(body=caller(**edited) + f"read_{label}: mov r2, lr\nb {label}\n"), active=False)

    def test_the_disabled_policy_refuses_as_before(self):
        with patch.object(owner_switch.TABLES, "enabled", False):
            self.assertTablesRefused("owner switch requires one guarded table without scalar words")

    def test_the_owner_switch_frame_schema_keeps_one_table(self):
        # With no buffer call, data_buffer_profile.owner_switch_frame used to take a clean two-table owner.
        # That schema keeps the one table it was reviewed for (test_owner_switch_frame admits it), so several
        # tables need an inspected buffer call; the composed proof refuses at the same check.
        import struct
        f = self.fixture(body=caller(first="movs r0, #0\nmovs r1, #0\nbl callee")
                         .replace("case1: ldr r3, [r4]\n", "case1: ldr r3, objword\nldr r3, [r3]\nstr r3, [r4]\n")
                         .replace("case2: add r0, sp, #4\n", "case2: movs r0, #1\n")
                         + ".balign 4, 0\nobjword: .word 0x02001000\n")
        calls, words = self.linked(f)
        proof = self.plain(f)
        instructions = owner_switch.walk(proof, f["data"], A, calls, words)
        self.assertFalse(proof.buffer_evidence())
        self.assertEqual(len(proof.owner_switch.layouts()), 2)
        self.assertTrue(match.uses_stack_frame(instructions))
        frame = "owner switch frame proof excludes several tables and far jumps"
        with self.assertRaisesRegex(ValueError, frame):
            data_buffer.owner_switch_frame(proof, calls, {}, instructions)
        offset = max(at for at in range(0, len(f["data"]) - 3, 4)
                     if struct.unpack_from("<I", f["data"], at)[0] == 0x02001000)
        with self.assertRaisesRegex(ValueError, frame):
            data_buffer.prove(f["data"], A, f["rom"], f["mapping"], b'{"gObj": "0x02001000"}', calls,
                              {offset: ("gObj", 0x02001000)}, None, index=f["index"], switch_relocations=words)

    def test_an_owner_without_a_table_still_refuses(self):
        straight = self.fixture(body="push {lr}\nsub sp, #8\nmov r0, sp\nbl callee\nadd sp, #8\npop {r1}\nbx r1")
        with self.assertRaisesRegex(ValueError, "owner switch requires one guarded table without scalar words"):
            self.walk(straight, active=False)

    def test_more_tables_than_the_budget_refuse(self):
        with patch.object(owner_switch, "MAX_TABLES", 1):
            self.assertTablesRefused("owner switch requires one guarded table without scalar words")

    def test_a_forged_table_record_refuses_in_the_walk(self):
        f = self.two()
        proof = self.walk(f, active=False)
        _, words = self.linked(f)
        for key, value, message in (("bound", 0, "layout differs"), ("successors", [], "transfer differs"),
                                    ("transfer", 0, "transfer differs")):
            with self.subTest(field=key):
                import copy
                owner = copy.copy(proof.owner_switch)
                owner.record = copy.deepcopy(proof.owner_switch.record)
                table = owner.record["tables"][1]
                (table["switch"] if key == "bound" else table)[key] = value
                with self.assertRaisesRegex(ValueError, message):
                    owner_switch.walk_tables(owner, f["data"], A, words)
        with self.assertRaisesRegex(ValueError, "differ from their linked relocations"):
            owner_switch.walk_tables(proof.owner_switch, f["data"], A, dict(list(words.items())[:-1]))

    def test_each_table_pointer_is_exempt_only_when_its_dispatch_is_its_only_reader(self):
        f = self.two()
        proof = self.walk(f, active=False)
        owner = proof.owner_switch
        pointers = [layout["literal"] for layout in owner.layouts()]
        dispatches = [A + layout["dispatch"] + 2 for layout in owner.layouts()]
        words = {pointer: (A + pointer, [site]) for pointer, site in zip(pointers, dispatches)}
        self.assertEqual(owner.pointer_words(A, words), set(pointers))
        # A second reader of the second pointer, or the first table's dispatch reading it, keeps it untyped.
        for readers in ([dispatches[1], dispatches[1] + 40], [dispatches[0]], []):
            with self.subTest(readers=readers):
                forged = {**words, pointers[1]: (A + pointers[1], readers)}
                self.assertEqual(owner.pointer_words(A, forged), {pointers[0]})

    def test_the_thunk_proof_seeds_and_guards_every_dispatch(self):
        # Clean thunks after either table are admitted; the second dispatch's registers are code-derived.
        proof = self.walk(self.two(arm0=thunks.CLEAN), active=True)
        self.assertEqual(len(proof.owner_switch.record["thunks"]["sites"]), 1)
        self.assertIsInstance(owner_thunks.table_pointer(proof), frozenset)
        self.assertEqual(owner_thunks.table_pointer(proof),
                         frozenset(layout["literal"] for layout in proof.owner_switch.layouts()))
        for register in (0, 1):
            with self.subTest(register=register):
                self.assertTablesRefused(rf"may hold a code address of the owner at 0x[0-9A-F]{{8}} \(r{register}\)",
                                         active=True, arm0=f"bl via{register}")
        # A Thumb literal load reads forward only: the extra readers sit before each pointer.
        self.assertTablesRefused("table pointer has a reader other than its dispatch", active=True,
                                 arm0=thunks.CLEAN, prologue="push {r4, r5, lr}\nsub sp, #8\n"
                                 "ldr r3, pointer\nadds r4, r1, #0\nadds r5, r0, #0\n")
        self.assertTablesRefused("table pointer has a reader other than its dispatch", active=True,
                                 arm0=thunks.CLEAN, middle="ldr r3, pointer2\n")

    def test_the_thunk_proof_core_refuses_duplicate_or_missing_dispatches(self):
        f = self.two()
        proof = self.walk(f, active=False)
        instructions, edges = proof.owner_switch.graph
        first, second = proof.owner_switch.layouts()
        for layouts in ([], [first, first]):
            with self.subTest(count=len(layouts)):
                with self.assertRaisesRegex(ValueError, "exact owner graph"):
                    owner_thunks.prove(f["data"], A, instructions, edges, layouts, {})
        self.assertEqual(owner_thunks.prove(f["data"], A, instructions, edges, [first, second], {})["sites"], [])


class IndexedLeafTests(unittest.TestCase):
    """The bounded-index leaf (stack_index_precondition_profile) keeps exactly one table."""

    def setUp(self):
        import test_owner_switch_buffers as switch_fixture
        self.switch_fixture = switch_fixture
        self.assembler = switch_fixture.OwnerSwitchTests()
        self.assembler.setUp()
        self.addCleanup(self.assembler.doCleanups)

    def test_the_bounded_index_leaf_keeps_one_table(self):
        import json
        import owner_admission_profile as owner
        import stack_index_precondition_profile as stack_index
        body = """push {r4,lr}
            sub sp,#4
            mov r2,sp
            movs r3,#0
            strb r3,[r2]
            strb r3,[r2,#1]
            strb r3,[r2,#2]
            cmp r0,#2
            bhi inspect
            lsls r0,r0,#2
            ldr r1,pointer
            adds r0,r0,r1
            ldr r0,[r0]
            mov pc,r0
            .balign 4,0
        pointer: .word table
        table: .word first,second,third
        first: movs r1,#1
            b inspect
        second: movs r1,#2
            b inspect
        third: movs r1,#3
            cmp r1,#1
            bhi inspect
            lsls r0,r1,#2
            ldr r1,pointer2
            adds r0,r0,r1
            ldr r0,[r0]
            mov pc,r0
            .balign 4,0
        pointer2: .word table2
        table2: .word arm0,arm1
        arm0: movs r1,#4
            b inspect
        arm1: movs r1,#5
        inspect: ldr r4,named
        next: mov r0,sp
            adds r1,r0,r3
            ldrb r0,[r1]
            ldrb r1,[r4]
            adds r3,#1
            cmp r3,#2
            ble next
            movs r0,#0
            add sp,#4
            pop {r4}
            pop {r1}
            bx r1
            .balign 4,0
        named: .word 0x02002000"""
        fixture = self.assembler.fixture(body=body)
        calls, words = self.assembler.linked(fixture)
        A0 = self.switch_fixture.A
        arguments = dict(fixture, address=A0, selector=stack_index.SELECTOR_V2,
                         objects=json.dumps({"data_table": "0x02002000"}).encode(),
                         bindings=dict(calls=[[s - A0, f"func_{d:08X}"] for s, d in sorted(calls.items())],
                                       switches=[list(row) for row in sorted(words.items())], functions=[],
                                       data=[[len(fixture["data"]) - 4, "data_table", 0]]))
        with self.assertRaisesRegex(ValueError, "owner switch requires one guarded table without scalar words"):
            owner.verify(**arguments)


class LinkLayoutTests(unittest.TestCase):
    """The link-time partition, with a stand-in single-table check."""

    @staticmethod
    def table(groups):
        def check(words):
            if sorted(words) not in groups:
                raise ValueError("not a table")
            return dict(literal=min(words), relocations=sorted(words.items()))
        return check

    def test_a_unique_partition_gives_every_table(self):
        words = {0: 4, 4: 40, 8: 42, 16: 20, 20: 60}
        layout = owner_switch.link_layout(words, self.table([[0, 4, 8], [16, 20]]))
        self.assertEqual(layout["policy"], owner_switch.TABLES_NAME)
        self.assertEqual([switch["literal"] for switch in layout["switches"]], [0, 16])

    def test_an_ambiguous_or_incomplete_partition_refuses(self):
        words = {0: 4, 4: 40, 8: 42, 12: 44}
        # The first: either split completes, so neither may be taken.
        for groups in ([[0, 4], [0, 4, 8, 12], [8, 12]], [[0, 4], [0, 4, 8]], [[0, 4, 8]], []):
            with self.subTest(groups=groups):
                with self.assertRaisesRegex(ValueError, "no unique complete guarded-table partition"):
                    owner_switch.link_layout(words, self.table(groups))

    def test_one_table_is_not_several(self):
        with self.assertRaisesRegex(ValueError, "at least two tables"):
            owner_switch.link_layout({0: 4, 4: 40}, self.table([[0, 4]]))

    def test_the_table_budget_is_bounded(self):
        words = {8 * index + offset: 8 * index + 4 for index in range(owner_switch.MAX_TABLES + 1)
                 for offset in (0, 4)}
        groups = [[8 * index, 8 * index + 4] for index in range(owner_switch.MAX_TABLES + 1)]
        with self.assertRaisesRegex(ValueError, "exceed their budget"):
            owner_switch.link_layout(words, self.table(groups))
        self.assertEqual(len(owner_switch.link_layout(
            {key: value for key, value in words.items() if key < 8 * owner_switch.MAX_TABLES},
            self.table(groups))["switches"]), owner_switch.MAX_TABLES)

    def test_the_disabled_policy_refuses(self):
        with patch.object(owner_switch.TABLES, "enabled", False):
            with self.assertRaisesRegex(ValueError, "enabled policy"):
                owner_switch.link_layout({0: 4, 4: 40}, self.table([[0, 4]]))


TWO_TABLES = base.HEADER + """extern void func_08000400(u16 value, u16 *out);
u32 func_08000200(u32 phase, int value, void (*hook)(int, int))
{
    u16 buffer[4];
    u32 result = 0;

    switch (phase) {
    case 0:
        func_08000400(1, buffer);
        result = buffer[0]%(division)s;
        break;
    case 1:
        data_02000000[0] = 5;
        hook(value, 1);
        result = 1;
        break;
    case 2:
        func_08000400(2, buffer);
        result = buffer[3];
        break;
    case 3:
        hook(2, value);
        result = 3;
        break;
    case 4:
        data_02000000[1] = 3;
        result = 2;
        break;
    }
    switch (value) {
    case 0: return result + 7;
    case 1: hook(8, 0); return 9;
    case 2: return result + 11;
    case 3: data_02000000[2] = 1; return 12;
    case 4: return 13;
    }
    return result;
}
"""
THREE_TABLES = TWO_TABLES.replace("    return result;\n}", """    switch (result) {
    case 0: return 21;
    case 1: data_02000000[3] = 4; return 22;
    case 2: return 23;
    case 3: hook(9, 0); return 24;
    case 4: return 25;
    }
    return result;
}""")




def without_hook(source):
    """The same owner with no indirect call: outside the division retry a call-via thunk still refuses."""
    for old, new in (("        hook(value, 1);\n", "        data_02000000[4] = value;\n"), ("        hook(2, value);\n", ""),
                     ("    case 1: hook(8, 0); return 9;\n", "    case 1: data_02000000[5] = 8; return 9;\n"),
                     ("    case 3: hook(9, 0); return 24;\n", "    case 3: data_02000000[6] = 9; return 24;\n"),
                     (", void (*hook)(int, int))", ")")):
        source = source.replace(old, new)
    assert "hook" not in source
    return source


def table_lines(report):
    return [line for line in report.splitlines() if line.startswith(owner_switch.LINE + ":")]


@unittest.skipUnless(data_calls.tools_present(), "fixed compiler and ARM tools required")
class CompiledTablesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.runtime = base.approved_rom()
        if cls.runtime is None:
            raise unittest.SkipTest("FFTA_ROM must reference the approved ROM")
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="owner_switch_tables_c_", dir=scratch)
        cls.base = Path(cls.temporary.name)
        cls.roots, cls.results = {}, {}
        for name, source in (("plain", without_hook(TWO_TABLES % dict(division=""))),
                             ("modsi3", TWO_TABLES % dict(division=" + value % 7")),
                             ("three", without_hook(THREE_TABLES % dict(division="")))):
            cls.roots[name] = cls.fixture(name, source)
            cls.results[name] = base.run(cls.roots[name])

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    @classmethod
    def fixture(cls, name, source):
        return base.build(cls.base / name, source, [("func_08000400", base.STORES)], runtime=cls.runtime,
                          objects=data_calls.OBJECTS)

    def replays(self, report, root):
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            return evidence.report_matches(report, root, base.A)

    def assertTables(self, name, count):
        code, output, report = self.results[name]
        self.assertEqual(code, 0, output)
        self.assertIn("verdict MATCH - byte identical", output)
        self.assertEqual(data_calls.verification(report), data_buffer.SCHEMA)
        line, = table_lines(report)
        self.assertIn(f"`{owner_switch.TABLES_NAME}` 0x08000200: {count} tables (", line)
        self.assertTrue(self.replays(report, self.roots[name]))
        return report

    def test_two_tables_on_the_plain_typed_data_path(self):
        report = self.assertTables("plain", 2)
        self.assertNotIn(leaf.RETRY, self.results["plain"][1])
        self.assertEqual(thunks.thunk_lines(report), [])

    def test_two_tables_and_a_thunk_in_the_division_leaf_retry(self):
        report = self.assertTables("modsi3", 2)
        line, = thunks.thunk_lines(report)
        self.assertRegex(line, r"call-via at 0x0800[0-9A-F]{4} \(r\d+\)")
        self.assertTrue(any("__modsi3" in row for row in report.splitlines()
                            if row.startswith(("* buffer division runtime", "* buffer signed remainder"))))

    def test_three_tables(self):
        self.assertTables("three", 3)

    def test_check_report_reproduces_the_saved_report(self):
        for name in ("plain", "modsi3"):
            with self.subTest(name=name):
                code, output, _ = base.run(self.roots[name], "--check-report", "--no-write")
                self.assertEqual(code, 0, output)
                self.assertIn("report  identical to the saved docs/match/08000200.md", output)

    def test_forged_table_lines_fail_replay(self):
        _, _, report = self.results["modsi3"]
        line, = table_lines(report)
        for forged in (line.replace("2 tables", "1 tables"), line.replace("bound 4", "bound 5", 1),
                       line.replace(owner_switch.TABLES_NAME, owner_switch.POLICY),
                       line.replace("; no local BL", "")):
            with self.subTest(forged=forged[:80]):
                self.assertNotEqual(forged, line)
                self.assertFalse(self.replays(report.replace(line, forged), self.roots["modsi3"]))
        self.assertFalse(self.replays(report.replace(line + "\n", ""), self.roots["modsi3"]))

    def test_the_disabled_policy_refuses_as_before_and_fails_replay(self):
        for name in ("plain", "modsi3"):
            with self.subTest(name=name), patch.object(owner_switch.TABLES, "enabled", False):
                code, output = base.cli(self.roots[name])
                self.assertIsInstance(code, str, output)
                self.assertIn("switch words must describe an adjacent table and forward local cases", code)
                self.assertFalse(self.replays(self.results[name][2], self.roots[name]))

    def test_the_buffer_free_switch_walk_refuses_several_tables(self):
        _, _, report = self.results["plain"]
        with self.assertRaisesRegex(ValueError, "invalid switch descriptor"):
            match.verify_switches(b"\0" * 8, base.A, b"", b"[]",
                                  {"calls": [], "switch": {"policy": owner_switch.TABLES_NAME, "switches": []}})


if __name__ == "__main__":
    unittest.main()
