"""One call loop without an exit beside the owner switch (owner_switch_endless_loop).

Assembled owners are walked with owner_switch_buffer_profile.walk under the plain and the function-literal proof
(test_owner_switch_thunks' fixture), so each hostile region can be written down directly.  Compiled owners run
through match.py: issuance, --check-report and the replay CI makes.
"""
import json
import os
from pathlib import Path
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
import owner_graph_profile as graph
import owner_switch_buffer_profile as owner_switch
import owner_switch_endless_loop as endless_loop
import owner_switch_literal_profile as owner_literals
# Modules, not their classes: importing a TestCase class would make it run here again.
import test_data_buffer_calls as data_calls
import test_owner_switch_far_jumps as far_jumps
import test_owner_switch_tables as tables
import test_owner_switch_thunks as thunks
import test_signed_remainder_leaf as base

A = thunks.A
STRICT = "^" + endless_loop.STRICT + "$"
# The reset request of 0x0803197C's case 68: a call, two byte stores, then a loop of one call.
LOOP = "bl child\nmovs r1, #0xa3\nstrb r1, [r4]\nmovs r1, #0x5d\nstrb r1, [r4, #1]\nspin: bl child\nb spin"
DEFAULT = "movs r0, #0"


def caller(*, case0="mov r0, sp\nmovs r1, #0\nbl callee\nb done", case1=LOOP,
           case2="add r0, sp, #4\nmovs r1, #0\nbl callee\nb done", default=DEFAULT + "\nb done", tail="",
           prologue="push {r4, r5, lr}\nsub sp, #8\nadds r4, r1, #0\nadds r5, r2, #0\n",
           epilogue="add sp, #8\npop {r4, r5}\npop {r1}\nbx r1\n", table="case0, case1, case2",
           guard="bls dispatch\nb default"):
    """caller(index, out, value): a three-entry guarded table; case1 is the call loop without an exit."""
    return (prologue + f"cmp r0, #2\n{guard}\n"
            "dispatch: lsls r0, r0, #2\nldr r1, pointer\nadds r0, r0, r1\nldr r0, [r0]\nmov pc, r0\n"
            f".balign 4, 0\npointer: .word table\ntable: .word {table}\n"
            f"case0: {case0}\ncase1: {case1}\ncase2: {case2}\ndefault: {default}\ndone: {epilogue}{tail}")


@unittest.skipUnless(thunks.tools_present(), "fixed ARM tools required")
class AssembledEndlessLoopTests(unittest.TestCase):
    setUp = thunks.AssembledProvenanceTests.setUp
    fixture = thunks.AssembledProvenanceTests.fixture
    plain = thunks.AssembledProvenanceTests.plain

    def literal_proof(self, f):
        return match.FunctionBufferCallProof(
            f["rom"], f["mapping"], stack_arguments=True, loop_replay=True, bios_wrappers=True,
            copy_helper_index=f["index"], switch_callee_index=f["index"], dead_registers=True,
            call_via_targets=True, forward_slots=True)

    def linked(self, f):
        """The calls and table words of the owner's graph, whatever its regions: not the rule's own judgement."""
        import analyze
        refinement = analyze.refine_function(f["data"], A, json.loads(f["mapping"]), max_bytes=len(f["data"]),
                                             max_instructions=len(f["data"]) // 2, rom_end=0x09000000,
                                             same_owner_long_branches=True)
        _, _, _, calls, words = graph.graph(f["data"], A, refinement, no_return=lambda *found: None)
        return calls, words

    def walk(self, f, literals=False):
        calls, words = self.linked(f)
        proof = self.literal_proof(f) if literals else self.plain(f)
        owner_switch.walk(proof, f["data"], A, calls, words, function_literals=literals)
        return proof

    def owner(self, **parts):
        callee = {name: parts.pop(name) for name in ("callee", "child") if name in parts}
        return self.fixture(body=caller(**parts), **callee)

    def assertRefused(self, message=STRICT, **parts):
        f = self.owner(**parts)
        for literals in (False, True):
            with self.subTest(literals=literals), self.assertRaisesRegex(ValueError, message):
                self.walk(f, literals)

    # Admitted.

    def test_the_loop_is_admitted_recorded_and_stated_on_both_hosts(self):
        f = self.owner()
        at = f["symbols"]
        for literals in (False, True):
            with self.subTest(literals=literals):
                proof = self.walk(f, literals)
                record = proof.owner_switch.evidence()
                self.assertEqual(record[endless_loop.KEY], dict(
                    policy=endless_loop.NAME, entry=at["case1"], head=at["spin"], branch=at["spin"] + 4,
                    calls=[at["case1"], at["spin"]]))
                line, = proof.owner_switch.lines()
                clause = (f"; endless call loop (guarded-switch-endless-call-loop-v1): the instructions "
                          f"0x{at['case1']:08X}-0x{at['spin'] + 4:08X} reach no return; a case of the table enters "
                          f"them at the first only, they fall through to 0x{at['spin'] + 4:08X}, which branches back to "
                          f"0x{at['spin']:08X}, with calls at 0x{at['case1']:08X}, 0x{at['spin']:08X}; checked like every "
                          "other instruction; since none of them returns, what a return must show is not claimed for them")
                self.assertEqual(line.count(clause), 1, line)
                self.assertEqual(line.endswith("; " + owner_literals.RULE), literals)

    def test_a_loop_without_a_prefix_is_admitted(self):
        # The case itself is the loop's head.
        f = self.owner(case1="spin: bl child\nb spin")
        found = self.walk(f).owner_switch.evidence()[endless_loop.KEY]
        self.assertEqual((found["entry"], found["head"]), (f["symbols"]["spin"],) * 2)

    def test_two_table_words_may_name_the_loop(self):
        f = self.owner(table="case0, case1, case1", case2="nop", default=DEFAULT + "\nb done")
        self.assertIn(endless_loop.KEY, self.walk(f).owner_switch.evidence())

    def test_far_jumps_beside_the_loop(self):
        # 0x0803197C has 106 of them.  Here two cases reach the shared tail by BL.
        far = far_jumps.caller(case1="spin: bl child", guard="cmp r0, #2\nbls dispatch\nb default\n")
        self.assertEqual(far.count("case1: spin: bl child\n"), 1)
        f = self.fixture(body=far.replace("case1: spin: bl child\n", "case1: spin: bl child\nb spin\n"))
        for literals in (False, True):
            with self.subTest(literals=literals):
                record = self.walk(f, literals).owner_switch.evidence()
                self.assertEqual(len(record["far_jumps"]["edges"]), 2)
                self.assertEqual(record[endless_loop.KEY]["head"], f["symbols"]["spin"])

    def test_the_fingerprint_binds_the_record(self):
        proof = self.walk(self.owner())
        before = proof.fingerprint()
        record = proof.owner_switch.evidence()[endless_loop.KEY]
        record["head"] -= 2
        self.assertNotEqual(proof.fingerprint(), before)

    def test_an_owner_without_such_a_loop_keeps_its_record_and_line(self):
        f = self.owner(case1="movs r0, #1\nb done")
        proof = self.walk(f)
        with patch.object(endless_loop.POLICY, "enabled", False):
            off = self.walk(f)
        self.assertNotIn(endless_loop.KEY, proof.owner_switch.evidence())
        self.assertEqual((proof.fingerprint(), proof.owner_switch.lines()), (off.fingerprint(), off.owner_switch.lines()))
        self.assertNotIn("endless", proof.owner_switch.lines()[0])

    # Refused: another shape.  Every one keeps the text of today.

    def test_every_other_region_without_a_return_refuses(self):
        for name, case in (
                ("a spin without a call", "spin: b spin"),
                ("a prefix call, then a spin", "bl child\nspin: b spin"),
                ("a cycle without a call", "bl child\nspin: adds r0, #1\nb spin"),
                ("a store in the cycle", "spin: strb r0, [r4]\nbl child\nb spin"),
                ("a head before the prefix's store", "spin: movs r1, #1\nstrb r1, [r4]\nbl child\nb spin"),
                ("a push in the prefix", "push {r0}\nspin: bl child\nb spin"),
                ("a push in the cycle", "spin: push {r0}\nbl child\nb spin"),
                ("a frame grown in the prefix", "sub sp, #8\nspin: bl child\nb spin"),
                ("a frame released in the prefix", "add sp, #8\nspin: bl child\nb spin"),
                ("two cycles", "spin: bl child\ncmp r0, #0\nbeq spin\nb spin"),
                ("a branch in the prefix", "cmp r5, #0\nbeq spin\nmovs r1, #1\nspin: bl child\nb spin"),
                ("a jump over a gap", "bl child\nb spin\n.balign 4, 0\n.word 0\nspin: bl child\nb spin"),
                ("a call of the owner itself", "spin: bl caller\nb spin")):
            with self.subTest(case=name):
                message = STRICT if name != "a call of the owner itself" else "."
                self.assertRefused(message, case1=case)

    def test_a_pop_or_a_swi_or_a_pc_write_in_the_region_refuses(self):
        for name, case in (("pop", "pop {r1}\nspin: bl child\nb spin"), ("swi", "spin: svc #5\nbl child\nb spin"),
                           ("mov sp", "mov sp, r5\nspin: bl child\nb spin")):
            with self.subTest(case=name):
                self.assertRefused(".", case1=case)

    def test_a_loop_closed_by_a_far_jump_refuses(self):
        self.assertRefused(STRICT, case1="spin: bl child\nbl spin")

    def test_two_regions_refuse(self):
        self.assertRefused(case0="again: bl child\nb again")
        # The same when they are neighbours.
        self.assertRefused(case1="spin: bl child\nb spin", case2="again: bl child\nb again")

    def test_a_region_entered_in_its_middle_refuses(self):
        # A second case is the prefix's second instruction, or the loop's own head.
        for name, case in (("the prefix", "bl child\ncase3: movs r1, #1\nstrb r1, [r4]\nspin: bl child\nb spin"),
                           ("the head", "bl child\nmovs r1, #1\nstrb r1, [r4]\ncase3: spin: bl child\nb spin")):
            with self.subTest(entered=name):
                self.assertRefused(case1=case, table="case0, case1, case3", case2="nop",
                                   default=DEFAULT + "\nb done")

    def test_a_region_that_the_dispatch_does_not_enter_alone_refuses(self):
        # The default block; a branch of another case into the case that loops; a loop no case names.
        self.assertRefused(case1="movs r0, #1\nb done", default=LOOP, guard="bhi default")
        enter = "cmp r5, #0\nbne %s\nmovs r0, #1\nb done"
        self.assertRefused(case2=enter % "case1")
        self.assertRefused(case1="movs r0, #1\nb done", case2=enter % "wait", tail="wait: " + LOOP)

    def test_a_loop_beside_two_tables_refuses(self):
        body = tables.caller(arm1="spin: bl child")
        self.assertEqual(body.count("arm1: spin: bl child\nb done\n"), 1)
        f = self.fixture(body=body.replace("arm1: spin: bl child\nb done\n", "arm1: spin: bl child\nb spin\n"))
        for literals in (False, True):
            with self.subTest(literals=literals), self.assertRaisesRegex(ValueError, STRICT):
                self.walk(f, literals)
        # The loop in a case of the first table.
        first = tables.caller(first="spin: bl child")
        self.assertEqual(first.count("case0: spin: bl child\nb second\n"), 1)
        with self.assertRaisesRegex(ValueError, STRICT):
            self.walk(self.fixture(body=first.replace("case0: spin: bl child\nb second\n", "case0: spin: bl child\nb spin\n")))
        # Two tables without the loop are two tables as before.
        self.assertEqual(self.walk(self.fixture(body=tables.caller())).owner_switch.evidence()["policy"],
                         owner_switch.TABLES_NAME)

    def test_the_loops_calls_are_plain_indexed_functions(self):
        # A call-via thunk, in the loop or its prefix.
        for case in ("spin: movs r3, #0\nbl via3\nb spin", "movs r3, #0\nbl via3\nspin: bl child\nb spin"):
            self.assertRefused(STRICT, case1=case)

    def test_an_owner_without_any_return_refuses(self):
        # Every way through the owner ends in the one region.
        self.assertRefused("structural inventory is not closed|" + endless_loop.STRICT,
                           case0="mov r0, sp\nmovs r1, #0\nbl callee\nb case1", case2="b case1", default="b case1",
                           epilogue="movs r0, #0\n")

    # Refused by the walk itself: what the loop does is checked for every pass.

    # r3 is sp or sp+20, one past the tracked frame, where two ways meet before the dispatch, and every other case
    # writes r3 first.
    PARTS = dict(prologue="push {r4, r5, lr}\nsub sp, #8\nadds r4, r1, #0\nadds r5, r2, #0\nmov r3, sp\ncmp r2, #0\n"
                          "beq go\nadd r3, sp, #20\ngo: nop\n",
                 case0="movs r3, #0\nmov r0, sp\nmovs r1, #0\nbl callee\nb done",
                 case2="movs r3, #0\nmovs r0, #2\nb done", default="movs r3, #0\nmovs r0, #0\nb done")

    def test_an_alias_read_in_the_loop_is_checked_with_both_its_offsets(self):
        for name, wait in (("in the prefix", "ldrb r1, [r3]\nspin: bl child\nb spin"),
                           ("in the cycle", "spin: ldrb r1, [r3]\nbl child\nb spin")):
            with self.subTest(read=name):
                self.assertRefused("stack-alias access is unaligned or outside the tracked frame", case1=wait, **self.PARTS)

    def test_the_liveness_at_a_join_never_looks_into_the_loop(self):
        # It stops at the dispatch's `mov pc`, the loop's only entry, and calls the register live there: the walk keeps
        # both offsets apart although every case writes r3 first.  From inside the loop it meets the loop's call.
        f = self.owner(case1="spin: movs r3, #0\nbl child\nb spin", **self.PARTS)
        real, asked = match.stack_alias_overwritten_before_use, []

        def watched(data, address, successor, register, decoder, **options):
            dead = real(data, address, successor, register, decoder, **options)
            asked.append((successor, register, dead))
            return dead
        with patch.object(match, "stack_alias_overwritten_before_use", watched):
            proof = self.walk(f)
        self.assertIn((f["symbols"]["go"], match.ARM_REG_R0 + 3, False), asked)
        self.assertEqual([entry for entry in asked if entry[2]], [])
        self.assertEqual({key[1] for key in proof.split_joins}, {f["symbols"]["go"]})
        # The control: one that took the dispatch for a write would drop r3, and with it the check of a read.
        read = self.owner(case1="ldrb r1, [r3]\nspin: bl child\nb spin", **self.PARTS)
        with patch.object(match, "stack_alias_overwritten_before_use", lambda *found, **options: True):
            self.assertEqual(self.walk(read).split_joins, {})

    def test_the_link_register_read_in_the_loop_after_a_far_jump_refuses(self):
        # A far jump before the dispatch leaves its continuation in LR, and the loop's prefix reads LR.
        import far_jump_profile as far_jump
        parts = dict(prologue="push {r4, r5, lr}\nsub sp, #8\nadds r4, r1, #0\nbl go\nnop\ngo: nop\n",
                     case1="mov r1, lr\nspin: bl child\nb spin")
        f = self.owner(**parts)
        with self.assertRaisesRegex(ValueError, "far jump: the continuation in LR is read at 0x"):
            self.walk(f)
        real = far_jump.check_dead
        with patch.object(far_jump, "check_dead", lambda instructions, edges, branches: real(
                {site: instructions[f["symbols"]["spin"]] if site == f["symbols"]["case1"] else item
                 for site, item in instructions.items()}, edges, branches)):
            self.walk(f)                                # the control: a check that skips the loop admits it

    def test_a_callee_saved_alias_is_read_after_the_loops_call_as_anywhere_else(self):
        # r5 = sp or sp+20 where two ways meet before the dispatch.
        parts = dict(prologue="push {r4, r5, lr}\nsub sp, #8\nadds r4, r1, #0\nmov r5, sp\ncmp r2, #0\nbeq go\n"
                              "add r5, sp, #20\ngo: nop\n")
        self.assertRefused("stack-alias access is unaligned or outside the tracked frame",
                           case1="spin: bl child\nldrb r1, [r5]\nb spin", **parts)
        self.walk(self.owner(case1="spin: bl child\nb spin", **parts))

    def test_a_pointer_that_moves_on_every_pass_refuses(self):
        # The callee returns its argument plus two: exact on the first pass, another offset on the second.
        self.assertRefused("join|outside", case1="mov r0, sp\nspin: bl callee\nb spin",
                           callee="movs r1, #5\nstrb r1, [r0]\nadds r0, #2\nbx lr",
                           case0="movs r0, #1\nb done", case2="movs r0, #2\nb done")

    def test_a_frame_address_that_only_a_first_pass_hands_back_is_seen(self):
        # r0 is a number on the first pass; the callee returns the frame address it was given in r1, so from the
        # second pass on r0 holds one, and the callee writes twenty bytes above it.
        parts = dict(case0="movs r0, #1\nb done", case2="movs r0, #2\nb done", case1="movs r0, #0\nmov r1, sp\n"
                     "spin: bl callee\nmov r1, sp\nb spin")
        wild = "cmp r0, #0\nbeq skip\nmovs r2, #1\nstr r2, [r0, #20]\nskip: adds r0, r1, #0\nbx lr"
        f = self.owner(callee=wild, **parts)
        for literals in (False, True):
            with self.subTest(literals=literals), self.assertRaises(ValueError) as refused:
                self.walk(f, literals)
            self.assertNotIn(endless_loop.STRICT, str(refused.exception))

    def test_a_callee_that_uses_the_owners_register_refuses(self):
        # r5 holds a frame address across the loop's call, and the callee writes through it.
        uses = dict(prologue="push {r4, r5, lr}\nsub sp, #8\nadds r4, r1, #0\nmov r5, sp\n",
                    case1="spin: bl child\nb spin")
        self.assertRefused("callee-saved|watched|frame address", child="movs r0, #0\nstr r0, [r5, #12]\nbx lr", **uses)
        # A stack address reaches the loop's callee, so the callee is walked; without one it is an ordinary call.
        self.walk(self.owner(child="bx lr", **uses))

    def test_a_stack_argument_past_the_frame_in_the_loop_refuses(self):
        self.assertRefused("outside allocated local words", case1="spin: add r0, sp, #8\nbl callee\nb spin")

    # Only the owner switch asks.

    def test_a_walked_callee_with_the_loop_refuses(self):
        # The owner hands a local to a callee that may wait forever.
        self.assertRefused("no path to a verified return|no verified return", case1="movs r0, #1\nb done",
                           callee="cmp r1, #0\nbeq out\nwait: bl child\nb wait\nout: bx lr")

    def test_an_owner_without_a_table_refuses(self):
        f = self.fixture(body="push {r4, lr}\nsub sp, #8\ncmp r0, #0\nbeq done\nmov r0, sp\nmovs r1, #0\nbl callee\n"
                              "spin: bl child\nb spin\ndone: add sp, #8\npop {r4}\npop {r1}\nbx r1\n")
        calls, _ = self.linked(f)
        for proof in (self.plain(f), self.literal_proof(f)):
            with self.assertRaisesRegex(ValueError, STRICT):
                match.verify_leaf_instructions(f["data"], A, True, calls, buffer_proof=proof)

    def test_a_loop_the_owner_graph_did_not_record_refuses_in_the_walk(self):
        f = self.owner()
        real = owner_switch.OwnerSwitch.__init__

        def forged(owner, *arguments, **options):
            real(owner, *arguments, **options)
            owner.endless = None
        with patch.object(owner_switch.OwnerSwitch, "__init__", forged), self.assertRaisesRegex(
                ValueError, "owner switch endless call loop differs from its owner graph"):
            self.walk(f)

    def test_the_loops_callee_is_walked_only_when_a_stack_address_reaches_it(self):
        self.assertEqual(sorted(self.walk(self.owner()).dependencies), [thunks.B])
        proof = self.walk(self.owner(case1="spin: mov r0, sp\nmovs r1, #0\nbl child\nb spin",
                                     child="movs r1, #0\nstrb r1, [r0]\nbx lr"))
        self.assertEqual(sorted(proof.dependencies), [thunks.B, thunks.C])

    def test_the_record_needs_a_return_a_region_and_one_dispatch(self):
        f, seen = self.owner(), []
        real = endless_loop.record

        def watched(*arguments):
            seen.append(arguments)
            return real(*arguments)
        with patch.object(endless_loop, "record", watched):
            self.walk(f)
        instructions, edges, returns, calls, ordinary, dispatches = seen[0]
        self.assertEqual(real(*seen[0]), real(*seen[1]))
        region = endless_loop.without_return(edges, returns)
        kept = {site: tuple(to for to in successors if to not in region) for site, successors in edges.items()
                if site not in region}
        for name, arguments in (("no return", (instructions, edges, frozenset(), calls, ordinary, dispatches)),
                                ("no such region", (instructions, kept, returns, calls, ordinary, dispatches)),
                                ("no dispatch", (instructions, edges, returns, calls, ordinary, [])),
                                ("two dispatches", (instructions, edges, returns, calls, ordinary, dispatches * 2)),
                                ("no plain call", (instructions, edges, returns, calls, lambda target: False, dispatches))):
            with self.subTest(case=name), self.assertRaisesRegex(ValueError, STRICT):
                real(*arguments)

    def test_the_numeric_words_graph_must_give_the_owners_record(self):
        f = self.owner()
        proof = self.walk(f)
        owner = proof.owner_switch
        items = list(owner.graph[0].values())
        ask = lambda: data_buffer._owner_graph(f["data"], A, f["mapping"], items, {}, None, owner)
        self.assertIsNone(ask()[1])
        owner.endless = dict(owner.endless, head=owner.endless["entry"])
        with self.assertRaisesRegex(ValueError, "owner switch endless call loop differs from its owner graph"):
            ask()

    def test_every_other_user_of_the_owner_graph_keeps_the_refusal(self):
        import owner_admission_profile as owner
        f = self.owner()
        with self.assertRaisesRegex(ValueError, STRICT):
            graph.graph(f["data"], A, owner.refine(f["data"], A, f["mapping"]))

    def test_the_disabled_policy_refuses_as_before(self):
        with patch.object(endless_loop.POLICY, "enabled", False):
            self.assertRefused()

    # The record is one record.

    def test_the_walk_must_judge_the_same_region(self):
        f = self.owner()
        real, seen = endless_loop.record, []

        def forged(*arguments):
            found = real(*arguments)
            seen.append(found)
            return dict(found, head=found["entry"] - 2) if len(seen) == 2 else found
        with patch.object(endless_loop, "record", forged), self.assertRaisesRegex(
                ValueError, "owner switch endless call loop differs from its owner graph"):
            self.walk(f)
        self.assertEqual(len(seen), 2)

    def test_a_walk_that_met_no_such_region_refuses(self):
        # The owner graph gave a record the walk never judged.
        f = self.owner(case1="movs r0, #1\nb done")
        real = owner_switch.OwnerSwitch.__init__

        def forged(owner, *arguments, **options):
            real(owner, *arguments, **options)
            owner.endless, owner.endless_graphs = dict(entry=A), {"owner graph"}
        with patch.object(owner_switch.OwnerSwitch, "__init__", forged), self.assertRaisesRegex(
                ValueError, "owner switch walk differs from the complete owner graph"):
            self.walk(f)


class RegionTests(unittest.TestCase):
    """without_return against a search from every node, on random graphs."""

    def test_random_graphs(self):
        import random
        chosen = random.Random(20261224)
        some = 0
        for _ in range(400):
            size = chosen.randrange(2, 14)
            edges = {node: tuple(sorted({chosen.randrange(size) for _ in range(chosen.choice((0, 1, 1, 2)))}))
                     for node in range(size)}
            returns = frozenset(node for node in edges if not edges[node] and chosen.random() < 0.8)
            expected = set()
            for start in edges:
                seen, pending = set(), [start]
                while pending:
                    node = pending.pop()
                    if node not in seen:
                        seen.add(node)
                        pending.extend(edges[node])
                if not seen & returns:
                    expected.add(start)
            some += bool(expected) and expected != set(edges)
            self.assertEqual(endless_loop.without_return(edges, returns), expected)
        self.assertGreater(some, 100)


@unittest.skipUnless(data_calls.tools_present(), "fixed compiler and ARM tools required")
class CompiledEndlessLoopTests(unittest.TestCase):
    """match.py's default path on compiled owners, on both hosts."""

    DECLARATIONS = ("extern void func_08000400(u16 value, u16 *out);\n"
                    "extern void func_08000500(void (*hook)(void));\n"
                    "extern void func_08000600(void);\n")
    CALLEES = [("func_08000400", base.STORES), ("func_08000500", "bx lr"), ("func_08000600", "bx lr")]
    PLAIN = base.HEADER + DECLARATIONS + """u32 func_08000200(u32 value, u32 phase)
{
    u16 buffer[4];

    func_08000400(value, buffer);
    data_02000000[0] = buffer[3];
    switch (phase) {
    case 0:
        return buffer[1];
    case 1:
        func_08000600();
        data_02000000[1] = 0xA3;
        for (;;)
            func_08000600();
    case 2:
        return buffer[2] + 1;
    case 3:
        return value + 3;
    case 4:
        return 9;
    }
    return buffer[0];
}
"""
    SOURCES = {
        "plain": PLAIN,
        "literal": PLAIN.replace("    data_02000000[0]", "    func_08000500(func_08000600);\n    data_02000000[0]"),
        "division": PLAIN.replace("    data_02000000[0]", "    func_08000500(func_08000600);\n    data_02000000[0]")
        .replace("return value + 3;", "return value % 10;"),
        # A numeric hardware word: its class reads the owner graph once more.
        "hardware": PLAIN.replace("return value + 3;", "*(u16 *)0x05000202 = value;\n        return 3;"),
        "spin": PLAIN.replace("            func_08000600();\n    case 2", "            ;\n    case 2"),
        "store": PLAIN.replace("            func_08000600();\n    case 2",
                               "        {\n            func_08000600();\n            data_02000000[2]++;\n        }\n"
                               "    case 2"),
    }

    @classmethod
    def setUpClass(cls):
        cls.runtime = base.approved_rom()
        if cls.runtime is None:
            raise unittest.SkipTest("FFTA_ROM must reference the approved ROM")
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="owner_switch_endless_", dir=scratch)
        cls.roots = {name: base.build(Path(cls.temporary.name) / name, source, cls.CALLEES, runtime=cls.runtime)
                     for name, source in cls.SOURCES.items()}
        cls.runs = {name: base.run(root) for name, root in cls.roots.items()}

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def replays(self, name, report):
        root = self.roots[name]
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            return evidence.report_matches(report, str(root), base.A)

    def admitted(self, name, schema):
        code, output, report = self.runs[name]
        self.assertEqual(code, 0, output)
        self.assertIn("verdict MATCH - byte identical", output)
        self.assertEqual(data_calls.verification(report), schema)
        line, = [line for line in report.splitlines() if line.startswith(owner_switch.LINE + ":")]
        self.assertIn(f"; endless call loop ({endless_loop.NAME}): the instructions 0x", line)
        self.assertTrue(self.replays(name, report))
        code, output, _ = base.run(self.roots[name], "--check-report", "--no-write")
        self.assertEqual(code, 0, output)
        self.assertIn("identical to the saved docs/match/08000200.md", output)
        return report, line

    def test_the_plain_owner_matches_and_replays(self):
        self.admitted("plain", data_buffer.SCHEMA)

    def test_the_owner_with_a_function_literal_matches_and_replays(self):
        self.admitted("literal", data_buffer.FUNCTION_SCHEMA)

    def test_the_division_leaf_retry_matches_and_replays(self):
        self.admitted("division", data_buffer.FUNCTION_SCHEMA)

    def test_numeric_hardware_words_beside_the_loop(self):
        report, _ = self.admitted("hardware", data_buffer.SCHEMA)
        self.assertIn('"numeric_hardware_words"', report)

    def test_other_endless_regions_keep_the_refusal(self):
        for name in ("spin", "store"):
            with self.subTest(owner=name):
                code, output, report = self.runs[name]
                self.assertNotEqual(code, 0, output)
                self.assertIsNone(report)
                self.assertIn(endless_loop.STRICT, output)

    def test_forged_reports_and_a_replay_without_the_rule_fail(self):
        report, line = self.admitted("plain", data_buffer.SCHEMA)
        start = line.index("; endless call loop")
        end = line.index("is not claimed for them", start) + len("is not claimed for them")
        for name, forged in (("clause removed", line[:start] + line[end:]),
                             ("another head", line.replace("branches back to 0x080", "branches back to 0x081")),
                             ("another claim", line.replace("is not claimed for them", "is proved for them"))):
            with self.subTest(forgery=name):
                self.assertNotEqual(forged, line)
                self.assertFalse(self.replays("plain", report.replace(line, forged)))
        with patch.object(endless_loop.POLICY, "enabled", False):
            self.assertFalse(self.replays("plain", report))
            code, output = base.cli(self.roots["plain"])
            self.assertIn(endless_loop.STRICT, str(code) + output)


if __name__ == "__main__":
    unittest.main()
