"""Pointer-bearing local words that disagree at a join, kept as conflicted (conflicted_word_profile).

Fixtures are assembled Thumb owners and callees; the native tests compile C with the fixed compiler.
No game ROM is needed.
"""
import json
import os
from pathlib import Path
import subprocess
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
import conflicted_word_profile as conflicted

BASE = match.ROM_BASE
JOIN = "inconsistent possible pointer offsets at control-flow join"
POP = "pointer-bearing local words cannot be popped"
PARTIAL = "partial access to a pointer-bearing local word"
OUTSIDE = "buffer access is unaligned or outside allocated local words"
# Every callee and `leaf` overwrite R1, so the frame address the owner passed in R1 does not come back.
CALLEE = "movs r1, #0\nbx lr"
# push {r4, lr}; sub sp, #16: sp+0 = entry-24 (the outgoing fifth argument), sp+8 = -16, sp+12 = -12.
# Each path stores a different local address into the argument word and calls; they meet at `join`.
TWO = ("push {r4, lr}\nsub sp, #16\ncmp r0, #0\nbeq second\nadd r1, sp, #8\nstr r1, [sp]\nbl callee\nb join\n"
       "second:\nadd r1, sp, #12\nstr r1, [sp]\nbl callee\njoin:\n{after}\nadd sp, #16\npop {r4}\npop {r1}\nbx r1")
# Three paths with three addresses (0x080EF638's shape): sp+4 = -20 on the third.
THREE = ("push {r4, lr}\nsub sp, #16\ncmp r0, #0\nbeq second\ncmp r0, #1\nbeq third\nadd r1, sp, #8\n"
         "str r1, [sp]\nbl callee\nb join\nsecond:\nadd r1, sp, #12\nstr r1, [sp]\nbl callee\nb join\n"
         "third:\nadd r1, sp, #4\nstr r1, [sp]\nbl callee\njoin:\n{after}\nadd sp, #16\npop {r4}\npop {r1}\nbx r1")
# The same word reaches a loop head with two values; the loop body is {body}.  The fixtures leave frame
# addresses only in R4, which the epilogue restores: one in R0-R3 at the return refuses on its own.
LOOP = ("push {r4, lr}\nsub sp, #16\nmovs r2, #3\ncmp r0, #0\nbeq second\nadd r1, sp, #8\nstr r1, [sp]\n"
        "bl callee\nb head\nsecond:\nadd r1, sp, #12\nstr r1, [sp]\nbl callee\nhead:\n{body}\nsubs r2, #1\n"
        "bne head\nadd sp, #16\npop {r4}\npop {r1}\nbx r1")
WORD = -24


def two(after):
    return TWO.replace("{after}", after)


class Fixtures(unittest.TestCase):
    """Assembled owner, callee, `leaf` and `relay`, walked by a default stack-argument proof."""

    def setUp(self):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix="conflicted_words_", dir=scratch)
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        environment = patch.dict(os.environ, {"FFTA_ROM": str(self.root / "baserom.bin")})
        environment.start()
        self.addCleanup(environment.stop)

    def build(self, caller, callee=CALLEE, relay="bx lr"):
        # A third function, `leaf`, for callees that call on, and a fourth, `relay`.
        text = (".syntax unified\n.arch armv4t\n.thumb\n.text\n"
                ".global caller, caller_end, callee, callee_end, leaf, leaf_end, relay, relay_end\n"
                f"caller:\n{caller}\n.align 2\n.ltorg\ncaller_end:\n.org 0x100\ncallee:\n{callee}\n.align 2\n"
                f".ltorg\ncallee_end:\n.org 0x200\nleaf:\n{CALLEE}\nleaf_end:\n.org 0x300\nrelay:\n{relay}\n"
                "relay_end:\n")
        (self.root / "fixture.s").write_text(text)
        for command in (
                ["arm-none-eabi-as", "-mthumb-interwork", str(self.root / "fixture.s"), "-o", str(self.root / "f.o")],
                ["arm-none-eabi-ld", "-Ttext=0x08000000", "-e", "caller", str(self.root / "f.o"),
                 "-o", str(self.root / "f.elf")],
                ["arm-none-eabi-objcopy", "-O", "binary", "--only-section=.text", str(self.root / "f.elf"),
                 str(self.root / "baserom.bin")]):
            subprocess.run(command, check=True, capture_output=True)
        image = match.elf_image((self.root / "f.elf").read_bytes())
        self.symbols = {symbol["name"]: symbol["value"] for symbol in image["symbols"]}
        self.rom = (self.root / "baserom.bin").read_bytes()
        self.mapping = json.dumps([{"rom": f"0x{self.symbols[name]:08X}", "end": f"0x{self.symbols[name + '_end']:08X}",
                                    "mode": "thumb"} for name in ("caller", "callee", "leaf", "relay")]).encode()
        self.body = self.rom[:self.symbols["caller_end"] - BASE]

    def walk(self, caller, callee=CALLEE, proof_type=match.BufferCallProof, stack_arguments=True,
             forward_slots=True, relay="bx lr", **options):
        self.build(caller, callee, relay)
        proof = proof_type(self.rom, self.mapping, stack_arguments=stack_arguments, loop_replay=True,
                           forward_slots=forward_slots, **options)
        match.verify_leaf_instructions(self.body, BASE, True, buffer_proof=proof, call_resolver=proof.target,
                                       incoming_narrow_reads=proof_type is match.BufferCallProof)
        return proof

    def refused(self, message, caller, callee=CALLEE, **options):
        """The walk refuses with exactly ``message``."""
        with self.assertRaises(ValueError) as caught:
            self.walk(caller, callee, **options)
        self.assertEqual(str(caught.exception), message)

    def join_address(self, label_index=-1):
        # The join is the target of the last forward `b` the fixture assembles.
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        targets = sorted({instruction.operands[0].imm for instruction in decoder.disasm(self.body, BASE)
                          if instruction.mnemonic == "b" and instruction.operands[0].imm > instruction.address})
        return targets[label_index]



class ConflictedWordTests(Fixtures):
    # Admitted ---------------------------------------------------------------------------------

    def test_a_dead_disagreeing_argument_word_is_kept_conflicted_and_recorded(self):
        proof = self.walk(two(""))
        join = self.join_address()
        self.assertEqual(proof.conflicted_joins, {(BASE, join, WORD, -16), (BASE, join, WORD, -12)})
        (line,) = [line for line in proof.loop_replay_lines() if line.startswith(conflicted.LINE)]
        self.assertEqual(line, f"{conflicted.LINE}`{conflicted.SCHEMA}` walk 0x{BASE:08X} join 0x{join:08X} keeps "
                               "word entry_SP-0x18 (holding entry_SP-0x10 or entry_SP-0xc) as conflicted "
                               "pointer-bearing words: no load, stack-alias access, POP or call before a store or "
                               "PUSH writes them")
        # The rule is what admits it: off, the join refuses as before.
        with patch.object(conflicted.POLICY, "enabled", False):
            self.refused(JOIN, two(""))

    def test_three_offsets_meeting_at_one_join_are_all_recorded(self):
        proof = self.walk(THREE.replace("{after}", ""))
        joins = {record[1] for record in proof.conflicted_joins}
        self.assertEqual(len(joins), 1)
        self.assertEqual({record[3] for record in proof.conflicted_joins}, {-16, -12, -20})
        self.assertEqual({record[2] for record in proof.conflicted_joins}, {WORD})

    def test_a_store_ends_the_conflict_and_calls_and_reads_follow(self):
        for after in ("movs r0, #0\nstr r0, [sp]\nbl callee\nldr r0, [sp]",
                      "add r0, sp, #8\nstr r0, [sp]\nbl callee\nldr r4, [sp]\nldrh r0, [r4]"):
            with self.subTest(after=after):
                proof = self.walk(two(after))
                self.assertEqual({record[2] for record in proof.conflicted_joins}, {WORD})

    def test_a_push_over_the_released_word_writes_it(self):
        registers = "{r0, r1, r2, r3}"
        after = f"add sp, #16\npush {registers}\npop {registers}\nbl callee\n"
        self.assertEqual({record[2] for record in self.walk(two(after + f"push {registers}")).conflicted_joins}, {WORD})
        self.refused(OUTSIDE, two(f"add sp, #16\nbl callee\npush {registers}"))        # nothing wrote the word
        # The frame may be taken again by a PUSH only: SUB SP after a call refuses, though nothing reads the words here.
        self.refused("SP moves down after a call, over words the callee may have left there", two(after + "sub sp, #16"))

    def test_words_that_agree_and_words_on_one_path_are_merged_as_before(self):
        # Both paths store sp+8: one exact offset, no record and no line.
        same = TWO.replace("add r1, sp, #12", "add r1, sp, #8").replace("{after}", "ldr r4, [sp]\nldrh r0, [r4]")
        proof = self.walk(same)
        self.assertEqual(proof.conflicted_joins, set())
        self.assertFalse([line for line in proof.loop_replay_lines() if line.startswith(conflicted.LINE)])
        # One path also stores sp+12 into the word at sp+4: kept as a possible pointer with its one offset.
        one = TWO.replace("add r1, sp, #12\nstr r1, [sp]", "add r1, sp, #8\nstr r1, [sp]\nadd r1, sp, #12\n"
                          "str r1, [sp, #4]").replace("{after}", "ldr r4, [sp, #4]\nldrh r0, [r4]")
        self.assertEqual(self.walk(one).conflicted_joins, set())

    def test_the_fingerprint_binds_the_records_only_when_there_are_some(self):
        proof = self.walk(two("movs r0, #0\nstr r0, [sp]"))
        records = set(proof.conflicted_joins)
        self.assertEqual(len(records), 2)
        bound = proof.fingerprint()
        self.assertEqual(json.loads(conflicted.fingerprint_payload(proof)),
                         [conflicted.SCHEMA, [list(record) for record in sorted(records)], []])
        # Another offset at the same join is another fingerprint.
        proof.conflicted_joins.add((BASE, sorted(records)[0][1], WORD, -8))
        self.assertNotEqual(proof.fingerprint(), bound)
        # Without records the fingerprint is the one the proof had before this rule existed.
        proof.conflicted_joins.clear()
        self.assertIsNone(conflicted.fingerprint_payload(proof))
        cleared = proof.fingerprint()
        self.assertNotEqual(cleared, bound)
        with patch.object(conflicted, "fingerprint_payload", lambda proof: None):
            self.assertEqual(proof.fingerprint(), cleared)

    # Refused: every observation kind ----------------------------------------------------------

    # The walk reaches the code after the join first with one path's exact word (it is a fixpoint walk),
    # so each observation below is admitted there and refused when the conflicted state arrives.

    def test_loading_the_word_refuses(self):
        self.refused(conflicted.READ, two("ldr r4, [sp]"))
        # The same load of a word both paths agree on is admitted.
        self.walk(TWO.replace("add r1, sp, #12", "add r1, sp, #8").replace("{after}", "ldr r4, [sp]"))

    def test_any_stack_alias_access_to_the_word_refuses(self):
        for after in ("mov r4, sp\nldr r4, [r4]", "mov r4, sp\nstr r0, [r4]",
                      "add r4, sp, #4\nsubs r4, #4\nldr r4, [r4]", "mov r4, sp\nmovs r3, #0\nldr r4, [r4, r3]",
                      "mov r4, sp\nldmia r4!, {r0}\nmovs r0, #0", "mov r4, sp\nstmia r4!, {r0}",
                      "add r4, sp, #4\nsubs r4, #4\nstmia r4!, {r0}"):
            with self.subTest(after=after):
                self.refused(conflicted.ALIAS_ACCESS, two(after))

    def test_an_stm_whose_second_word_is_the_word_refuses(self):
        # The fifth argument at sp+4 (entry-20) this time: a two-word STM from sp reaches it second.
        at4 = TWO.replace("str r1, [sp]", "str r1, [sp, #4]").replace("{after}", "mov r4, sp\nstmia r4!, {r0, r2}")
        self.refused(conflicted.ALIAS_ACCESS, at4)

    def test_a_word_that_disagrees_at_a_split_key_is_conflicted(self):
        # R2 is live at `join` with sp+4 on path A and sp+8 on B and C, so B and C meet on one split key
        # (split_join_profile), where their argument words disagree: the split merge keeps it conflicted.
        source = ("push {r4, lr}\nsub sp, #16\nmovs r1, #0\nstr r1, [sp, #4]\nstr r1, [sp, #8]\n"
                  "str r1, [sp, #12]\ncmp r0, #0\nbeq b1\nadd r2, sp, #4\nb join\nb1:\ncmp r0, #1\nbeq c1\n"
                  "add r2, sp, #8\nadd r1, sp, #12\nstr r1, [sp]\nb join\nc1:\nadd r2, sp, #8\nadd r1, sp, #4\n"
                  "str r1, [sp]\njoin:\nldrh r0, [r2]\nmovs r0, #0\nmovs r1, #0\nmovs r2, #0\nadd sp, #16\n"
                  "pop {r4}\npop {r1}\nbx r1")
        proof = self.walk(source)
        self.assertTrue(proof.split_joins)
        self.assertEqual({(record[2], record[3]) for record in proof.conflicted_joins}, {(WORD, -12), (WORD, -20)})
        with patch.object(conflicted.POLICY, "enabled", False):
            self.refused(JOIN, source)

    def test_a_partial_access_refuses_as_for_every_pointer_bearing_word(self):
        # Refused already at the first, exact visit, by the walk's own rule.
        for after in ("mov r4, sp\nldrh r0, [r4, #2]", "mov r4, sp\nstrb r0, [r4, #3]"):
            with self.subTest(after=after):
                self.refused(PARTIAL, two(after))

    def test_an_access_to_a_neighbour_word_is_not_an_observation(self):
        self.walk(two("mov r4, sp\nmovs r0, #0\nstr r0, [r4, #4]\nldr r0, [r4, #4]"))

    def test_popping_the_word_refuses(self):
        self.refused(POP, two("pop {r2}\npush {r2}"))

    def test_a_call_while_the_word_is_held_refuses(self):
        for after in ("bl callee", "movs r0, #0\nbl callee", "movs r0, #0\nbl leaf"):
            with self.subTest(after=after):
                self.refused(conflicted.CALL, two(after))

    def test_releasing_the_word_does_not_end_it(self):
        # Re-allocated by SUB SP, it is still conflicted.
        self.refused(conflicted.READ, two("add sp, #16\nsub sp, #16\nldr r4, [sp]"))
        # A call after the release refuses at the first, exact visit already: the walk's call check
        # passes every pointer-bearing word to the callee, and one below SP is outside the frame.
        self.refused(OUTSIDE, two("add sp, #16\nbl callee\nsub sp, #16"))

    def test_a_loop_carried_conflict_refuses_an_observation_in_the_body(self):
        proof = self.walk(LOOP.replace("{body}", "adds r0, #1"))
        self.assertEqual({record[3] for record in proof.conflicted_joins}, {-16, -12})
        self.refused(conflicted.READ, LOOP.replace("{body}", "ldr r4, [sp]"))
        self.refused(conflicted.CALL, LOOP.replace("{body}", "bl callee"))

    def test_a_callee_walk_keeps_and_records_its_own_conflicted_word(self):
        # The owner passes a frame address in R0, so the callee is inspected (its own core walk); the
        # callee branches on R1 and calls `leaf`.
        owner = "push {lr}\nsub sp, #8\nmov r0, sp\nbl callee\nadd sp, #8\npop {r0}\nbx r0"
        inner = lambda after: two(after).replace("cmp r0, #0", "cmp r1, #0").replace("bl callee", "bl leaf")
        proof = self.walk(owner, inner(""))
        self.assertEqual({record[0] for record in proof.conflicted_joins}, {self.symbols["callee"]})
        self.assertEqual({record[3] for record in proof.conflicted_joins}, {-16, -12})
        self.refused("buffer callee 0x08000100: " + conflicted.READ, owner, inner("ldr r4, [sp]"))
        self.refused("buffer callee 0x08000100: " + conflicted.CALL, owner, inner("bl leaf"))

    # Where the rule does not apply ------------------------------------------------------------

    def test_a_proof_without_the_default_forwarding_keeps_the_join_refusal(self):
        self.refused(JOIN, two(""), forward_slots=False)

    def test_the_rule_needs_the_default_proof_conditions(self):
        proof = match.BufferCallProof(b"", b"[]", stack_arguments=True, forward_slots=True)
        self.assertTrue(conflicted.applies(proof, True, True, None, None, None, False))
        for arguments in ((None, True, True, None, None, None, False),
                          (match.BufferCallProof(b"", b"[]", stack_arguments=True), True, True, None, None, None,
                           False),
                          (proof, False, True, None, None, None, False),
                          (proof, True, False, None, None, None, False),
                          (proof, True, True, {}, None, None, False),
                          (proof, True, True, None, object(), None, False),
                          (proof, True, True, None, None, object(), False),
                          (proof, True, True, None, None, None, True)):
            with self.subTest(arguments=arguments[1:]):
                self.assertFalse(conflicted.applies(*arguments))
        with patch.object(conflicted.POLICY, "enabled", False):
            self.assertFalse(conflicted.applies(proof, True, True, None, None, None, False))
        # A function-buffer proof with the default forwarding qualifies too.
        function_proof = self.walk(two(""), proof_type=match.FunctionBufferCallProof)
        self.assertEqual({record[2] for record in function_proof.conflicted_joins}, {WORD})

    # The ledger -------------------------------------------------------------------------------

    def test_a_restored_snapshot_drops_records_made_since(self):
        proof = match.BufferCallProof(b"", b"[]", stack_arguments=True, forward_slots=True)
        proof.conflicted_joins.add((BASE, BASE + 8, WORD, -16))
        saved = proof._snapshot_ledgers()
        proof.conflicted_joins.add((BASE + 0x100, BASE + 0x108, -20, -12))
        self.assertEqual(proof._unclassified_since(saved), [])
        proof._restore_ledgers(saved)
        self.assertEqual(proof.conflicted_joins, {(BASE, BASE + 8, WORD, -16)})
        self.assertEqual(match.LEDGER_KINDS["conflicted_joins"], "evidence")

    def test_the_conflicted_value_is_never_a_number(self):
        value = conflicted.CONFLICTED
        for use in (lambda: value + 4, lambda: 4 + value, lambda: value - 4, lambda: value % 4, lambda: -value,
                    lambda: value < 0, lambda: 0 <= value, lambda: int(value), lambda: [0][value],
                    lambda: bool(value), lambda: value & 3, lambda: value >> 2):
            with self.assertRaisesRegex(ValueError, conflicted.USE):
                use()
        self.assertIs(conflicted.CONFLICTED, value)
        self.assertNotEqual(value, -16)
        self.assertEqual({value: 1}[conflicted.CONFLICTED], 1)

    def test_the_merge_records_each_offset_once_and_keeps_the_rest_exact(self):
        proof = match.BufferCallProof(b"", b"[]", stack_arguments=True, forward_slots=True)
        joins = conflicted.Joins(proof, BASE)
        merged = joins.merge(((-24, -16), (-20, -8)), ((-28, -4), (-24, -12), (-20, -8)), BASE + 0x40)
        self.assertEqual(merged, ((-28, -4), (-24, conflicted.CONFLICTED), (-20, -8)))
        self.assertEqual(proof.conflicted_joins, {(BASE, BASE + 0x40, -24, -16), (BASE, BASE + 0x40, -24, -12)})
        # A third offset meeting the conflicted word at the join is recorded there, and only it.
        self.assertEqual(joins.merge(merged, ((-24, -20),), BASE + 0x40), merged)
        self.assertEqual(proof.conflicted_joins, {(BASE, BASE + 0x40, -24, -16), (BASE, BASE + 0x40, -24, -12),
                                                  (BASE, BASE + 0x40, -24, -20)})
        # A conflicted word reaching an exact one (a later pass after the join) records nothing.
        before = set(proof.conflicted_joins)
        self.assertEqual(joins.merge(((-24, -16),), ((-24, conflicted.CONFLICTED),), BASE + 0x42),
                         ((-24, conflicted.CONFLICTED),))
        self.assertEqual(proof.conflicted_joins, before)
        # Equal offsets and a conflicted word meeting a conflicted word stay as they are, unrecorded.
        self.assertEqual(joins.merge(((-24, conflicted.CONFLICTED), (-20, -8)),
                                     ((-24, conflicted.CONFLICTED), (-20, -8)), BASE + 0x44),
                         ((-24, conflicted.CONFLICTED), (-20, -8)))
        self.assertEqual(proof.conflicted_joins, before)


# Released forwarded words ------------------------------------------------------------------------

# `callee` forwards the owner's frame address it gets in R0 as the fifth argument of `leaf` and then
# releases that word (ADD SP): the owner gets a released word at callee entry-12, owner entry-36, that
# holds the address it passed.
FORWARDER = "push {lr}\nsub sp, #8\nstr r0, [sp]\nmovs r0, #0\nbl leaf\nadd sp, #8\npop {r0}\nbx r0"
# Each path passes a different local address, so the released word disagrees at `join`.
RELEASING = ("push {r4, lr}\nsub sp, #16\ncmp r0, #0\nbeq second\n{first}add r0, sp, #8\nbl callee\nb join\n"
             "second:\n{second}add r0, sp, #12\nbl callee\njoin:\n{after}\nadd sp, #16\npop {r4}\npop {r1}\nbx r1")
RELEASED = -36


def releasing(after="", first="", second=""):
    return RELEASING.replace("{first}", first).replace("{second}", second).replace("{after}", after)


class ReleasedWordTests(Fixtures):
    """A released word that disagrees at a join nothing else takes.  In the plain walk a forward join is
    kept apart by the split-join rule first, so these fixtures turn that rule off (as the stack-index
    retry's policy does); the native test below meets the join under that policy."""

    def setUp(self):
        super().setUp()
        import split_join_profile as split_join
        policy = patch.object(split_join.POLICY, "enabled", False)
        policy.start()
        self.addCleanup(policy.stop)

    def test_a_disagreeing_released_word_is_kept_with_no_value_and_recorded(self):
        proof = self.walk(releasing(), FORWARDER)
        join = self.join_address()
        self.assertEqual(proof.released_joins, {(BASE, join, RELEASED, -16), (BASE, join, RELEASED, -12)})
        self.assertEqual(proof.conflicted_joins, set())
        (line,) = [line for line in proof.loop_replay_lines() if line.startswith(conflicted.RELEASED_LINE)]
        self.assertEqual(line, f"{conflicted.RELEASED_LINE}`{conflicted.SCHEMA}` walk 0x{BASE:08X} join "
                               f"0x{join:08X} keeps released word entry_SP-0x24 (holding entry_SP-0x10 or "
                               "entry_SP-0xc) with no known value: never read, as no released word is, and never "
                               "passed to a call the walk inspects")
        self.assertEqual(json.loads(conflicted.fingerprint_payload(proof)),
                         [conflicted.SCHEMA, [], [list(record) for record in sorted(proof.released_joins)]])
        with patch.object(conflicted.RELEASED_POLICY, "enabled", False):
            self.refused(JOIN, releasing(), FORWARDER)

    def test_the_split_join_rule_takes_the_join_first(self):
        import split_join_profile as split_join
        with patch.object(split_join.POLICY, "enabled", True):
            proof = self.walk(releasing(), FORWARDER)
        self.assertEqual(proof.released_joins, set())
        self.assertTrue(proof.split_joins)

    def test_a_trusted_call_after_the_join_is_admitted_under_the_forwarded_premise(self):
        proof = self.walk(releasing("movs r0, #0\nbl leaf"), FORWARDER)
        self.assertEqual({record[2] for record in proof.released_joins}, {RELEASED})
        self.assertTrue(proof.forward_trusted_calls)

    def test_a_call_the_walk_inspects_refuses_while_the_word_has_no_value(self):
        # Each callee gets a frame address, so it is walked and would inherit the word: `leaf` would hand
        # it back, `relay` would pass it on, and the forwarder would overwrite it.  None is reached.
        for after in ("add r0, sp, #4\nbl leaf\nmovs r0, #0", "add r0, sp, #4\nbl relay",
                      "add r0, sp, #4\nbl callee"):
            with self.subTest(after=after):
                self.refused(conflicted.RELEASED_CALL, releasing(after), FORWARDER,
                             relay="push {lr}\nbl leaf\npop {r0}\nbx r0")
        # With the rule off the join itself refuses first.
        with patch.object(conflicted.RELEASED_POLICY, "enabled", False):
            self.refused(JOIN, releasing("add r0, sp, #4\nbl leaf\nmovs r0, #0"), FORWARDER)

    def test_a_register_that_still_disagrees_keeps_the_refusal(self):
        # R4 holds two frame addresses at the join and is read there: only released words may disagree.
        self.refused(JOIN, releasing("ldr r0, [r4]\nmovs r0, #0", "add r4, sp, #0\n", "add r4, sp, #4\n"),
                     FORWARDER)
        # And with no released word at all, with or without the default forwarding.
        for forward_slots in (True, False):
            with self.subTest(forward_slots=forward_slots):
                self.refused(JOIN, releasing("ldr r0, [r4]\nmovs r0, #0", "add r4, sp, #0\n", "add r4, sp, #4\n"),
                             forward_slots=forward_slots)

    def test_the_released_merge_keeps_registers_and_live_slots_exact(self):
        base = match.FORWARD_STALE_BASE
        proof = match.BufferCallProof(b"", b"[]", stack_arguments=True, forward_slots=True)
        joins = conflicted.Joins(proof, BASE)
        r4 = match.ARM_REG_R0 + 4
        merged = joins.merge_released(((r4, -20), (base - 36, -16)),
                                      ((r4, -20), (base - 36, -12), (base - 40, -8)),
                                      BASE + 0x40, base)
        self.assertEqual(merged, ((base - 40, -8), (base - 36, conflicted.CONFLICTED), (r4, -20)))
        self.assertEqual(proof.released_joins, {(BASE, BASE + 0x40, -36, -16), (BASE, BASE + 0x40, -36, -12)})
        # A register, or a live forwarded slot (a negative key above the released range), that disagrees:
        # no merge, and nothing recorded, even beside a released word that disagrees too.
        # The walk's states are sorted by key, so a released word (the lowest keys) comes first.
        for key in (r4, -12):
            with self.subTest(key=key):
                self.assertIsNone(joins.merge_released(((base - 44, -16), (key, -20)),
                                                       ((base - 44, -12), (key, -24)), BASE + 0x50, base))
        self.assertEqual({record[1] for record in proof.released_joins}, {BASE + 0x40})
        self.assertEqual(proof.conflicted_joins, set())

    def test_only_a_word_without_a_value_counts_as_unknown(self):
        base = match.FORWARD_STALE_BASE
        self.assertFalse(conflicted.unknown_released({}))
        self.assertFalse(conflicted.unknown_released({base - 12: -16, base - 16: -20}))
        self.assertTrue(conflicted.unknown_released({base - 12: -16, base - 16: conflicted.CONFLICTED}))

    def test_the_released_rule_needs_the_default_proof_conditions(self):
        proof = match.BufferCallProof(b"", b"[]", stack_arguments=True, forward_slots=True)
        self.assertTrue(conflicted.released_applies(proof, True, True, None, None, False))
        for arguments in ((None, True, True, None, None, False),
                          (match.BufferCallProof(b"", b"[]", stack_arguments=True), True, True, None, None, False),
                          (proof, False, True, None, None, False),
                          (proof, True, False, None, None, False),
                          (proof, True, True, {}, None, False),
                          (proof, True, True, None, object(), False),
                          (proof, True, True, None, None, True)):
            with self.subTest(arguments=arguments[1:]):
                self.assertFalse(conflicted.released_applies(*arguments))
        with patch.object(conflicted.RELEASED_POLICY, "enabled", False):
            self.assertFalse(conflicted.released_applies(proof, True, True, None, None, False))
        # The frame-word rule stays off under a variable stack-index policy; this one does not.
        self.assertFalse(conflicted.applies(proof, True, True, None, None, object(), False))

    def test_a_restored_snapshot_drops_released_records_made_since(self):
        proof = match.BufferCallProof(b"", b"[]", stack_arguments=True, forward_slots=True)
        proof.released_joins.add((BASE, BASE + 8, RELEASED, -16))
        saved = proof._snapshot_ledgers()
        proof.released_joins.add((BASE, BASE + 8, RELEASED, -12))
        self.assertEqual(proof._unclassified_since(saved), [])
        proof._restore_ledgers(saved)
        self.assertEqual(proof.released_joins, {(BASE, BASE + 8, RELEASED, -16)})
        self.assertEqual(match.LEDGER_KINDS["released_joins"], "evidence")


NATIVE_C = """typedef unsigned short u16;
extern void func_08000400(int a, int b, int c, int d, u16 *out);
extern void func_08000500(int a, int b, int c, int d, u16 *out);
void func_08000200(int value)
{
    u16 first[2];
    u16 second[2];

    if (value)
        func_08000400(1, 2, 3, 4, first);
    else
        func_08000500(1, 2, 3, 4, second);
}
"""
# Each callee writes both halfwords of its fifth argument.
WRITER = "ldr r0, [sp]\nmovs r1, #0\nstrh r1, [r0]\nstrh r1, [r0, #2]\nbx lr"


def tools_present():
    import shutil
    return Path(os.path.expandvars(match.DEFAULT_CC)).is_file() and \
        all(shutil.which(tool) for tool in (match.DEFAULT_AS, match.DEFAULT_LD, match.DEFAULT_OBJCOPY))


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class ConflictedWordNativeTests(unittest.TestCase):
    """An agbcc-compiled owner through match.py on the default path, replayed by report_matches."""

    def setUp(self):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix="conflicted_words_native_", dir=scratch)
        self.addCleanup(directory.cleanup)
        self.base = Path(directory.name)

    def test_two_calls_with_two_local_arrays_match_and_replay(self):
        import test_data_buffer_calls as data_calls
        root = data_calls.build(self.base / "two", NATIVE_C,
                                [("func_08000400", WRITER), ("func_08000500", WRITER)])
        code, output, report = data_calls.run(root)
        self.assertEqual(code, 0, output)
        lines = report.splitlines()
        self.assertIn(f"* verification: `{evidence.STACK_BUFFER_SCHEMA}`", lines)
        (line,) = [line for line in lines if line.startswith(conflicted.LINE)]
        self.assertIn(" keeps word entry_SP-", line)
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            self.assertTrue(evidence.report_matches(report, root, data_calls.A))
            self.assertFalse(evidence.report_matches(report.replace(line + "\n", ""), root, data_calls.A))
            with patch.object(conflicted.POLICY, "enabled", False):
                self.assertFalse(evidence.report_matches(report, root, data_calls.A))
        disabled = subprocess.run(
            [sys.executable, "-c", "import runpy, sys; sys.path.insert(0, sys.argv[1]); import conflicted_word_profile; "
             "conflicted_word_profile.POLICY.enabled = False; sys.argv = sys.argv[2:]; "
             "runpy.run_path(sys.argv[0], run_name='__main__')", str(ROOT / "tools"),
             str(ROOT / "tools/match.py"), "--root", str(root), "--no-write", "0x08000200"],
            capture_output=True, text=True, env=dict(os.environ, FFTA_ROM=str(root / "baserom.bin")), timeout=600)
        self.assertNotEqual(disabled.returncode, 0, disabled.stdout)
        self.assertIn(JOIN, disabled.stdout + disabled.stderr)


RELEASED_C = """typedef unsigned short u16;
extern void func_08000400(u16 *out);
extern void func_08000500(u16 *out);
void func_08000200(int value, int index)
{
    u16 first[4];
    u16 second[4];

    if (value)
        func_08000400(first);
    else
        func_08000500(second);
    first[index & 3] = value;
}
"""
# Both callees forward their argument as the fifth argument of func_08000600 and release that word.
FORWARDING = "push {lr}\nsub sp, #8\nstr r0, [sp]\nmovs r0, #0\nbl func_08000600\nadd sp, #8\npop {r0}\nbx r0"


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class ReleasedWordNativeTests(unittest.TestCase):
    """An agbcc-compiled owner whose variable index needs the default stack-index retry, under whose policy
    the released words of two forwarding callees meet at a join."""

    def setUp(self):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix="released_words_native_", dir=scratch)
        self.addCleanup(directory.cleanup)
        self.base = Path(directory.name)

    def test_two_forwarding_calls_then_a_variable_index_match_and_replay(self):
        import default_stack_index_profile as default_index
        import test_data_buffer_calls as data_calls
        root = data_calls.build(self.base / "released", RELEASED_C,
                                [("func_08000400", FORWARDING), ("func_08000500", FORWARDING),
                                 ("func_08000600", CALLEE)])
        code, output, report = data_calls.run(root)
        self.assertEqual(code, 0, output)
        lines = report.splitlines()
        (line,) = [line for line in lines if line.startswith(conflicted.RELEASED_LINE)]
        self.assertIn(" keeps released word entry_SP-", line)
        self.assertTrue([line for line in lines if default_index.NAME in line], report)
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            self.assertTrue(evidence.report_matches(report, root, data_calls.A))
            self.assertFalse(evidence.report_matches(report.replace(line + "\n", ""), root, data_calls.A))
            with patch.object(conflicted.RELEASED_POLICY, "enabled", False):
                self.assertFalse(evidence.report_matches(report, root, data_calls.A))
        disabled = subprocess.run(
            [sys.executable, "-c", "import runpy, sys; sys.path.insert(0, sys.argv[1]); import conflicted_word_profile; "
             "conflicted_word_profile.RELEASED_POLICY.enabled = False; sys.argv = sys.argv[2:]; "
             "runpy.run_path(sys.argv[0], run_name='__main__')", str(ROOT / "tools"),
             str(ROOT / "tools/match.py"), "--root", str(root), "--no-write", "0x08000200"],
            capture_output=True, text=True, env=dict(os.environ, FFTA_ROM=str(root / "baserom.bin")), timeout=600)
        self.assertNotEqual(disabled.returncode, 0, disabled.stdout)
        self.assertIn(JOIN, disabled.stdout + disabled.stderr)


if __name__ == "__main__":
    unittest.main()
