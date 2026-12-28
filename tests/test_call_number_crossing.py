"""A number a buffer walk keeps in R4-R11 over a call.  A callee the walk inspects may change the register, so the
number survives only if neither that callee nor one it calls writes it, or if the callee provably restores it.  A
proved change counts for every call, and the stack-index analysis loses the same numbers (DefaultRoute)."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import callee_restores
import closure_slot_profile as closure_slots
import descriptor_disjunctive_alias_profile as disjunctive
import match
# The module only: importing its TestCase classes would run them here again.
import test_default_stack_index as index_tests
import stack_index_frame_words_profile as frame_words
import stack_index_precondition_profile as stack_index

BASE = match.ROM_BASE
ENTER = ("push {r4, lr}\nsub sp, #16\nmovs r1, #0\nstr r1, [sp]\nstr r1, [sp, #4]\nstr r1, [sp, #8]\n"
         "str r1, [sp, #12]\n")
LEAVE = "movs r0, #0\nmovs r2, #0\nadd sp, #16\npop {r4}\npop {r1}\nbx r1"
READER = "ldr r1, [r0]\nbx lr"
CHANGES = "movs r0, #0\nmovs r4, #20\nbx lr"
KEEPS = "movs r0, #0\nbx lr"
# It returns the address of a local, which callee_restores does not follow, and changes R4.
OPAQUE = "sub sp, #4\nmov r1, sp\nadd sp, #4\nmovs r4, #20\nmovs r0, #0\nbx lr"
OWNER_INDEX = "stack-alias index is not a known constant"
CALLEE_INDEX = "buffer index is not a known scalar constant"


def owner(between, before="movs r4, #0\n"):
    """An owner that indexes its own 16-byte array with R4 after ``between``."""
    return f"{ENTER}{before}mov r0, sp\n{between}\nmovs r1, #0\nmov r2, sp\nstr r1, [r2, r4]\nmov r0, sp\nbl reader\n{LEAVE}"


# An owner that hands its array to `callee`, which indexes it with R4 after its own call of `inner`.
PASSES = f"{ENTER}mov r0, sp\nbl callee\nmov r0, sp\nbl reader\n{LEAVE}"


def indexes(between):
    return (f"push {{r4, r5, lr}}\nadds r5, r0, #0\nmovs r4, #0\n{between}\nmovs r1, #0\nstr r1, [r5, r4]\n"
            "pop {r4, r5}\npop {r1}\nbx r1")


class CallNumberCrossing(unittest.TestCase):
    def walk(self, owner_text, callee=KEEPS, inner=KEEPS, deep=KEEPS, **options):
        bodies = dict(owner=owner_text, callee=callee, inner=inner, deep=deep, reader=READER)
        text = ".syntax unified\n.arch armv4t\n.thumb\n.text\n"
        for number, (name, body) in enumerate(bodies.items()):
            text += f".org {number * 0x100}\n.global {name}, {name}_end\n{name}:\n{body}\n.align 2\n{name}_end:\n"
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", Path(match.__file__).parents[1] / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="call_numbers_", dir=scratch) as directory:
            Path(directory, "f.s").write_text(text)
            for command in (["arm-none-eabi-as", "-mthumb-interwork", "f.s", "-o", "f.o"],
                            ["arm-none-eabi-ld", f"-Ttext={BASE:#x}", "-e", "owner", "f.o", "-o", "f.elf"],
                            ["arm-none-eabi-objcopy", "-O", "binary", "--only-section=.text", "f.elf", "f.bin"]):
                subprocess.run(command, check=True, cwd=directory, capture_output=True)
            at = {symbol["name"]: symbol["value"] for symbol in
                  match.elf_image(Path(directory, "f.elf").read_bytes())["symbols"]}
            rom = Path(directory, "f.bin").read_bytes()
        mapping = json.dumps([dict(rom=f"0x{at[name]:08X}", end=f"0x{at[name + '_end']:08X}", mode="thumb")
                              for name in bodies]).encode()
        proof = match.BufferCallProof(rom, mapping, stack_arguments=True, loop_replay=True, bios_wrappers=True,
                                      dead_registers=True, call_via_targets=True, forward_slots=True)
        for name, value in options.items():
            setattr(proof, name, value)
        match.verify_leaf_instructions(rom[:at["owner_end"] - BASE], BASE, True, buffer_proof=proof,
                                       call_resolver=proof.target, incoming_narrow_reads=True)
        return proof

    def refused(self, message, *bodies, **named):
        with self.assertRaisesRegex(ValueError, message):
            self.walk(*bodies, **named)

    def test_a_walked_callee_that_changes_the_register(self):
        self.refused(OWNER_INDEX, owner("bl inner"), inner=CHANGES)
        self.refused(CALLEE_INDEX, PASSES, callee=indexes("bl inner"), inner=CHANGES)

    def test_a_walked_callee_that_leaves_the_register_alone(self):
        self.walk(owner("bl inner"))
        self.walk(PASSES, callee=indexes("bl inner"))

    def test_a_change_two_calls_down(self):
        through = "push {lr}\nbl deep\npop {r1}\nbx r1"
        self.refused(OWNER_INDEX, owner("bl inner"), inner=through, deep=CHANGES)
        self.refused(CALLEE_INDEX, PASSES, callee=indexes("bl inner"), inner=through, deep=CHANGES)
        self.walk(owner("bl inner"), inner=through)

    def test_a_walked_callee_that_writes_and_restores_the_register(self):
        restores = "push {r4, lr}\nmovs r4, #20\nmovs r0, #0\npop {r4}\npop {r1}\nbx r1"
        swapped = "push {r4, r5, lr}\nmovs r4, #20\nmovs r5, #20\nmovs r0, #0\npop {r3, r5}\npop {r1}\nbx r1"
        self.walk(owner("bl inner"), inner=restores)
        self.walk(PASSES, callee=indexes("bl inner"), inner=restores)
        self.refused(OWNER_INDEX, owner("bl inner"), inner=swapped)
        self.refused(CALLEE_INDEX, PASSES, callee=indexes("bl inner"), inner=swapped)
        # Restored here, changed one call down.
        self.walk(owner("bl inner"), inner=restores.replace("movs r0, #0", "bl deep"), deep=CHANGES)

    def test_a_walked_callee_the_proof_cannot_follow(self):
        # It writes r4 and hands the address of a local to a function of its own.
        passes = ("push {r4, lr}\nsub sp, #4\nmov r4, sp\nadds r0, r4, #0\nbl deep\nmovs r0, #0\nadd sp, #4\npop {r4}\n"
                  "pop {r1}\nbx r1")
        self.refused(OWNER_INDEX, owner("bl inner"), inner=passes)
        # Where it only stores through the address itself, the proof follows it.
        self.walk(owner("bl inner"), inner=passes.replace("adds r0, r4, #0\nbl deep", "movs r0, #0\nstr r0, [r4]"))

    def test_a_callee_walked_with_exact_returns_records_what_it_writes(self):
        for inner, written in ((KEEPS, ()), (f"movs r1, #0\n{CHANGES}", (match.ARM_REG_R0 + 4,))):
            plain = self.walk(owner("bl inner\nmovs r4, #0"), inner=inner)
            # The proof whose walks keep the exact pointers of each return apart.
            rows = [(int(row["rom"], 16), int(row["end"], 16)) for row in plain.entries]
            index = "".join(f"{at:08X} {end:08X} {end - at:5d} {(end - at) // 2:3d} return\n" for at, end in rows)
            mapping = [dict(row, instrs=(end - at) // 2) for row, (at, end) in zip(plain.entries, rows)]
            proof = disjunctive.DescriptorDisjunctiveAliasProof(plain.rom, json.dumps(mapping).encode(), index.encode(), None)
            result = proof.check_arguments(BASE + 0x200, {match.ARM_REG_R0: -16}, [(None, None, True)] * 4, {}, frozenset(),
                                           frame_base=-16, root_frame=BASE, words={}, watched=())
            self.assertEqual(len(result.alternatives), 1)
            self.assertEqual(proof.callee_clobbers.get(BASE + 0x200), frozenset(written))

    def test_an_inspection_replaced_by_the_dead_register_proof(self):
        # The callee overwrites R0 unread and stores its own SP: the inspection refuses, the dead-register proof
        # admits the call, and it says nothing of R4.
        escapes = "movs r0, #0\nmov r1, sp\nstr r1, [r6]\nbx lr"
        changes = escapes.replace("bx lr", "movs r4, #20\nbx lr")
        for inner in (escapes, changes):
            proof = self.walk(owner("bl inner\nmovs r4, #0"), inner=inner)
            self.assertIn("dead register", " ".join(proof.loop_replay_lines()))
        self.refused(OWNER_INDEX, owner("bl inner"), inner=changes)

    def test_which_registers_lose_their_number(self):
        r4, r5, site, inner = match.ARM_REG_R0 + 4, match.ARM_REG_R0 + 5, BASE + 0x40, BASE + 0x200
        follows = self.walk(owner("bl inner"), inner="push {r4, lr}\nmovs r4, #20\nmovs r5, #20\npop {r4}\npop {r1}\nbx r1")
        opaque = self.walk(owner("bl reader"), inner=OPAQUE)
        self.assertIsNotNone(callee_restores.survival(opaque, inner).reason)
        everything = frozenset(range(4, 12))
        for proof, written, replaced, lost in (
                # The proof decides, whatever the walk did.
                (follows, None, False, {5}), (follows, {r4, r5}, False, {5}), (follows, None, True, {5}),
                # Without a proof: what the walk saw written, everything after a replaced inspection, or the ABI premise.
                (opaque, {r4}, False, {4}), (opaque, None, True, everything), (opaque, None, False, set())):
            with self.subTest(written=written, replaced=replaced, lost=lost):
                proof.callee_clobbers = {} if written is None else {inner: frozenset(written)}
                proof.replaced_inspections = {(site, inner)} if replaced else {(site + 4, inner)}
                self.assertEqual(proof.lost_numbers(site, inner), lost)
        fact = match.call_via.CallTarget(0x08000301)
        opaque.replaced_inspections, known = {(site, inner)}, {r4: 7, r5: fact}
        opaque.finish_call_constants(known, {}, site=site, target=inner)
        self.assertEqual({register: int(value) for register, value in known.items()}, {r5: int(fact)})

    def test_an_admitted_inspection_that_gives_way_is_recorded_too(self):
        # The dead-register proof is preferred to an inspection that needed a premise; which one is forced here.
        proof = self.walk(owner("bl inner"))
        call = lambda: proof.check_arguments(BASE + 0x200, {match.ARM_REG_R0: -16}, [(None, None, True)] * 4, {},
                                             frozenset(), site=BASE + 0x40)
        for preferred in (False, True):
            with patch.object(proof.dead_registers, "prefer", return_value=preferred):
                call()
            self.assertEqual((BASE + 0x40, BASE + 0x200) in proof.replaced_inspections, preferred)

    def test_a_callee_neither_inspected_nor_followed_keeps_the_abi_premise(self):
        self.walk(owner("bl inner").replace("mov r0, sp\nbl inner", "movs r0, #0\nbl inner"), inner=OPAQUE)

    def test_a_call_on_one_path_only(self):
        self.refused(OWNER_INDEX, owner("ldr r3, [r0]\ncmp r3, #1\nbeq 1f\nbl inner\n1:"), inner=CHANGES)
        self.refused(OWNER_INDEX, owner("bl inner\nmov r0, sp\nldr r3, [r0]\ncmp r3, #1\nbeq 1f\nmovs r4, #0\n1:"),
                     inner=CHANGES)

    def test_a_number_set_again_after_the_call(self):
        self.walk(owner("bl inner\nmovs r4, #4"), inner=CHANGES)


class DefaultRoute(unittest.TestCase):
    """The same through the default route, where a refusal of the walks starts the stack-index analysis."""
    CALLEE = 0x08014000
    READS = (0x7801, 0x2000)                                    # ldrb r1, [r0]; movs r0, #0
    CHANGES_R4 = 0x2414                                         # movs r4, #20

    def route(self, *callee, high=False):
        # r4 (or r8) = 4; r0 = sp; bl CALLEE; strb r3, [sp + the number]: inside the owner's 8 bytes.
        number, back = ((0x2404, 0x46a0), (0x4644,)) if high else ((0x2404,), ())
        save, restore = ((0x4644, 0xb410), (0xbc08, 0x4698)) if high else ((), ())
        code = [0xb510, *save, 0xb082, *index_tests.ZERO_FRAME, *number, 0x4668, self.CALLEE, *back,
                0x2301, 0x4669, 0x550b, 0x2000, 0xb002, *restore, 0xbc10, 0xbc02, 0x4708]
        with patch.dict(index_tests.copy_tests.CALLEES, {self.CALLEE: list(callee)}):
            return index_tests.walk(code)[1]

    def refused(self, *callee, **options):
        with self.assertRaisesRegex(ValueError, "default stack-index retry: stack index: index range leaves the "
                                                "allocated local frame"):
            self.route(*callee, **options)

    def test_a_callee_that_keeps_or_restores_the_register(self):
        self.route(*self.READS, 0x4770)
        self.route(0xb510, *self.READS, self.CHANGES_R4, 0xbc10, 0xbc02, 0x4708)

    def test_a_callee_that_changes_the_register(self):
        self.refused(*self.READS, self.CHANGES_R4, 0x4770)
        # push {r4, r5, lr}; ...; pop {r3, r5}: another register gets the saved word.
        self.refused(0xb530, *self.READS, self.CHANGES_R4, 0xbc28, 0xbc02, 0x4708)
        # Restored on one path only: cmp r1, #0; beq over `pop {r4}; b`; add sp, #4.
        self.refused(0xb510, *self.READS, self.CHANGES_R4, 0x2900, 0xd001, 0xbc10, 0xe000, 0xb001, 0xbc02, 0x4708)

    def test_a_high_register(self):
        saves = (0xb510, 0x4644, 0xb410, *self.READS, self.CHANGES_R4, 0x46a0)      # push {r4, lr}; mov r4, r8; push {r4}
        self.route(*saves, 0xbc08, 0x4698, 0xbc10, 0xbc02, 0x4708, high=True)       # pop {r3}; mov r8, r3
        self.refused(*saves, 0xbc08, 0x46a0, 0xbc10, 0xbc02, 0x4708, high=True)     # pop {r3}; mov r8, r4

    def test_a_changed_register_is_no_copy_of_another_any_more(self):
        # r5 = r4 = the argument; bl CALLEE; cmp r4, #7; bhi out; strb r3, [sp + r5]: the test says nothing of r5
        # once the callee has set r4 to 1.
        code = [0xb530, 0xb082, *index_tests.ZERO_FRAME, 0x1c04, 0x1c25, 0x4668, self.CALLEE, 0x2c07, 0xd802, 0x2301,
                0x4669, 0x554b, 0x2000, 0xb002, 0xbc30, 0xbc02, 0x4708]
        with patch.dict(index_tests.copy_tests.CALLEES, {self.CALLEE: [*self.READS, 0x4770]}):
            index_tests.walk(code)
        with patch.dict(index_tests.copy_tests.CALLEES, {self.CALLEE: [*self.READS, 0x2401, 0x4770]}), \
                self.assertRaisesRegex(ValueError, "default stack-index retry: stack index: "):
            index_tests.walk(code)

    def test_what_the_index_analysis_forgets_at_a_call(self):
        asked, address = [], ("A", 0, 0, 32)
        lost = {0x08010000: {4, 5}, 0x08020000: {6}, 0x08141BCC: set()}
        proof = SimpleNamespace(call_via_records={(0x40, 0x08010000): {}, (0x40, 0x08020000): {}, (0x50, 0x08010000): {}},
                                lost_numbers=lambda site, callee: asked.append((site, callee)) or frozenset(lost[callee]))
        number = stack_index.const(3)
        for site, target, changed in ((0x40, 0x08141BCC, {4, 6}), (0x60, 0x08010000, {4}), (0x60, 0x08141BCC, set())):
            state = SimpleNamespace(regs=[number] * 16, exprs=["e"] * 16, same=None)
            state.regs[5] = address                             # never an unknown number: it could reach the frame unseen
            stack_index.Analysis.lose_numbers(SimpleNamespace(callee_watch=proof), state, site, target)
            self.assertEqual({n for n in range(16) if state.regs[n] == stack_index.TOP}, changed)
            self.assertEqual({n for n in range(16) if state.exprs[n] is None}, changed)
            self.assertEqual(state.regs[5], address)
        # A resolved call-via call asks about its callees, any other call about its target.
        self.assertEqual(set(asked), {(0x40, 0x08010000), (0x40, 0x08020000), (0x60, 0x08010000), (0x60, 0x08141BCC)})

    def test_the_plain_analysis_forgets_a_range(self):
        # r4 = r0 & 3; bl CALLEE; ldrb r0, [sp + r4]: a range, which no buffer walk knows (P2 of kit #493).
        code = [0xb510, 0xb084, 0x2100, 0x9100, 0x9101, 0x9102, 0x9103, 0x2403, 0x4004, 0x2000, self.CALLEE,
                0x4669, 0x5d08, 0xb004, 0xbc10, 0xbc02, 0x4708]
        with patch.dict(index_tests.copy_tests.CALLEES, {self.CALLEE: [0x2000, 0x4770]}):
            lines = " ".join(index_tests.walk(code)[1].loop_replay_lines())
            self.assertIn("stack index", lines)
            self.assertNotIn("frame words", lines)
        with patch.dict(index_tests.copy_tests.CALLEES, {self.CALLEE: [0x24c8, 0x4770]}), \
                self.assertRaisesRegex(ValueError, "default stack-index retry: stack index: "):
            index_tests.walk(code)

    def test_the_frame_words_analysis_forgets_the_same_numbers(self):
        # The local at sp+12 holds the address of the one at sp+4, so only the frame-words analysis can admit the
        # owner: r4 = r0 & 3; bl CALLEE; ldrb r0, [sp + r4] (P1 of kit #493).
        code = [0xb510, 0xb084, 0x2100, 0x9100, 0x9101, 0x9102, 0xab01, 0x9303, 0x2300, 0x2403, 0x4004, 0x2000, self.CALLEE,
                0x4669, 0x5d08, 0xb004, 0xbc10, 0xbc02, 0x4708]
        with patch.dict(index_tests.copy_tests.CALLEES, {self.CALLEE: [0x2000, 0x4770]}):
            self.assertIn("frame words", " ".join(index_tests.walk(code)[1].loop_replay_lines()))
        with patch.dict(index_tests.copy_tests.CALLEES, {self.CALLEE: [0x24c8, 0x4770]}), \
                self.assertRaisesRegex(ValueError, "stack index"):
            index_tests.walk(code)

    def test_a_lost_number_loses_its_identity(self):
        proof = SimpleNamespace(call_via_records={}, lost_numbers=lambda site, callee: frozenset({4, 5}))
        analysis = object.__new__(frame_words.FrameWordsAnalysis)
        analysis.callee_watch = proof
        state = SimpleNamespace(regs=[stack_index.const(3)] * 16, exprs=["e"] * 16, same=None, ids=[7] * 13)
        state.regs[5] = ("A", 0, 0, 32)
        analysis.lose_numbers(state, 0x40, 0x08010000)
        self.assertEqual(state.ids, [None if n == 4 else 7 for n in range(13)])

    def test_a_proved_change_counts_without_an_inspection(self):
        # The callee gets no stack address: no walk inspects it.
        code = lambda callee: [0xb510, 0xb082, *index_tests.ZERO_FRAME, 0x2404, 0x2000, callee, 0x2301, 0x4669, 0x550b,
                               0x2000, *index_tests.EPILOGUE]
        for body, admitted in (((0x2000, 0x4770), True), ((0x2000, self.CHANGES_R4, 0x4770), False)):
            with patch.dict(index_tests.copy_tests.CALLEES, {self.CALLEE: list(body)}):
                if admitted:
                    index_tests.walk(code(self.CALLEE))
                else:
                    with self.assertRaisesRegex(ValueError, "stack-alias index is not a known constant"):
                        index_tests.walk(code(self.CALLEE))

    def test_a_forgotten_number_can_also_admit(self):
        # The limit of the change.  A call that passes no address, to a callee that no walk can follow (a SWI), keeps
        # the ABI premise, although this one returns r4 changed and the owner then stores at sp + r4.  Only while
        # known closure words are live is every callee walked (closure_slot_profile).
        reader, opaque = self.CALLEE, 0x08014800
        clear = (0x2000, 0x2100, 0x2200, 0x2300)
        reads, changes_r5 = (0x6801, 0x2000, 0x2100, 0x4770), (0x6801, 0x2507, 0x2000, 0x2100, 0x4770)

        def route(r5, reader_body, argument):
            # sub sp, #32; r5; r4 = 4; words 0 and 1 = &local, r5; reader(sp); words 0 and 1 = r5, r5;
            # opaque(argument); str r2, [sp + r4]
            code = [0xb5f0, 0xb088, r5, 0x2404, 0xa906, 0x9100, 0x9501, 0xa800, *clear[1:], reader, 0x9500, 0x9501, argument,
                    *clear[1:], opaque, 0x4669, 0x2200, 0x510a, *clear, 0xb008, 0xbcf0, 0xbc02, 0x4708]
            callees = {reader: list(reader_body), opaque: [*clear, 0xdf05, 0x2430, 0x4770]}
            with patch.dict(index_tests.copy_tests.CALLEES, callees):
                env = index_tests.copy_tests.environment(code)
            proof = lambda: match.BufferCallProof(
                env["rom"], env["mapping"], stack_arguments=True, loop_replay=True, bios_wrappers=True, dead_registers=True,
                copy_helper_index=env["index"], switch_callee_index=env["index"], call_via_targets=True, forward_slots=True)
            run = lambda proof: match.verify_leaf_instructions(
                env["data"], index_tests.OWNER, True, buffer_proof=proof, call_resolver=proof.target, incoming_narrow_reads=True)
            closure_slots.walk(proof, run, env["data"], index_tests.OWNER, None)

        zero, unknown, nothing, local = 0x2500, 0x1c05, 0x2000, 0xa806
        route(unknown, reads, nothing)                              # r5 was never known: no known words
        route(zero, changes_r5, nothing)                            # r5 = 0 was forgotten: none either
        for case, reason in (
                # Known words: the callee is walked.
                ((zero, reads, nothing), "0x08014800: non-leaf calls and interrupts require linked CFG verification$"),
                # No known words, but it gets an address: the dead-register proof takes over, and says nothing of r4.
                ((zero, changes_r5, local), "closure-slot retry: stack-alias index is not a known constant$"),
                ((unknown, reads, local), "closure-slot retry: stack-alias index is not a known constant$")):
            with self.subTest(case=case), self.assertRaisesRegex(ValueError, reason):
                route(*case)


if __name__ == "__main__":
    unittest.main()
