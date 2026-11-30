"""A walked callee's own variable stack index, retried on the default path (callee_stack_index_profile).

Fixtures are assembled Thumb owners and callees; the native tests compile the owner with the fixed
compiler.  No game ROM is needed.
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
import callee_stack_index_profile as callee_index
import default_stack_index_profile as default_index
import test_conflicted_word_joins as fixtures

BASE = match.ROM_BASE
CALLEE = BASE + 0x100
MATERIALIZATION = "unsupported stack-address materialization"
OUTSIDE = "buffer access is unaligned or outside allocated local words"
# The owner passes its local at sp+4 (entry-8) in {pointer}, and its incoming R0 on as the index; it clears
# {pointer} after the call (a callee that leaves it alone hands the frame address back in it).
OWNER = ("push {lr}\nsub sp, #8\n{setup}add {pointer}, sp, #4\nbl callee\nmovs {pointer}, #0\nadd sp, #8\n"
         "pop {r0}\nbx r0")
# The callee fills a four-halfword table at sp through {base}, reads t[{index}] (a variable stack index
# into its own frame: `add r0, sp`), stores the result through {pointer}{store} and clears {base} (an own
# frame address left in R0-R3 at a return refuses on its own).
TABLE = ("push {lr}\nsub sp, #8\nmov {base}, sp\nmovs r2, #1\nstrh r2, [{base}]\nmovs r2, #2\n"
         "strh r2, [{base}, #2]\nmovs r2, #4\nstrh r2, [{base}, #4]\nmovs r2, #8\nstrh r2, [{base}, #6]\n{index}"
         "add r0, sp\nldrh r0, [r0]\nstrh r0, [{pointer}{store}]\nmovs {base}, #0\nadd sp, #8\npop {r1}\nbx r1")
MASKED = "movs r2, #3\nands r0, r2\nlsls r0, r0, #1\n"                  # (r0 & 3) * 2: in range by value ranges
BYTE = "lsls r0, r0, #24\nlsrs r0, r0, #24\nlsls r0, r0, #1\n"         # (u8)r0 * 2: needs a premise row


# A callee that passes its own frame address on to the table callee (its core walk inspects that call).
RELAY = "push {lr}\nsub sp, #8\nmov r1, sp\nbl callee\nadd sp, #8\npop {r0}\nbx r0"


def owner(pointer="r1", setup=""):
    return OWNER.replace("{pointer}", pointer).replace("{setup}", setup)


def table(index=MASKED, pointer="r1", store=""):
    return TABLE.replace("{index}", index).replace("{pointer}", pointer).replace("{store}", store) \
        .replace("{base}", "r1" if pointer == "r3" else "r3")


def entry(site, expression, bound=4, address=CALLEE):
    return json.dumps({f"0x{address:08X}": {
        "review": "fixture entry: the test owner passes an index the bound admits",
        "rows": [{"site": f"0x{site:08X}", "expression": expression, "bound": bound}]}}).encode()


class CalleeIndexTests(fixtures.Fixtures):
    def site(self, mnemonic, operands=None, base=CALLEE):
        """The address of the callee's first ``mnemonic`` (with exactly ``operands``, when given)."""
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        end = self.symbols["callee_end"]
        found = [(instruction.address, instruction.mnemonic, instruction.op_str)
                 for instruction in decoder.disasm(self.rom[base - BASE:end - BASE], base)]
        for address, name, text in found:
            if name == mnemonic and (operands is None or text == operands):
                return address
        raise AssertionError(f"no {mnemonic} {operands} in the fixture callee: {found}")

    def ldrh_site(self):
        """The callee's variable-index load, `ldrh r0, [r0]`."""
        return self.site("ldrh", operands="r0, [r0]")

    # Admitted ---------------------------------------------------------------------------------

    def test_an_index_proved_by_value_ranges_is_retried_and_recorded(self):
        proof = self.walk(owner(), table())
        (key,) = proof.callee_index_retries
        record = json.loads(key)
        self.assertEqual((record["policy"], record["address"], record["trigger"]),
                         (callee_index.NAME, CALLEE, MATERIALIZATION))
        self.assertEqual(record["evidence"]["preconditions"], [])
        self.assertEqual(len(record["evidence"]["accesses"]), 1)
        lines = [line for line in proof.loop_replay_lines() if line.startswith(callee_index.PREFIX)]
        self.assertTrue(lines[0].startswith(f"* buffer callee stack index: 0x{CALLEE:08X}: `{callee_index.NAME}` "
                                            f"after `{MATERIALIZATION}`: "))
        self.assertEqual(lines[1:], [f"* buffer callee stack index access: 0x{CALLEE:08X}: site "
                                     f"0x{self.ldrh_site():08X} load width 2 entry_SP-0xc..-0x6 step 2^1, proved"])
        self.assertTrue({line.split(":", 1)[0] for line in lines} <= set(callee_index.FIELDS))
        self.assertFalse(match._ledger_premised("callee_index_retries", set(), {key}))
        # The rule is what admits it: off, the inspection's refusal stands.
        with patch.object(callee_index.POLICY, "enabled", False):
            self.refused(f"buffer callee 0x{CALLEE:08X}: {MATERIALIZATION}", owner(), table())

    def test_a_premise_row_needs_the_callee_s_reviewed_entry(self):
        self.build(owner(), table(BYTE))
        site = self.ldrh_site()
        with self.assertRaises(ValueError) as caught:
            self.walk(owner(), table(BYTE))
        self.assertIn("the premise rows of 0x08000100 need a reviewed entry", str(caught.exception))
        self.assertIn(f'"site": "0x{site:08X}"', str(caught.exception))
        proof = self.walk(owner(), table(BYTE), stack_index_premises=entry(site, "(u32)(entry_R0 & 255)"))
        (key,) = proof.callee_index_retries
        (row,) = json.loads(key)["evidence"]["preconditions"]
        self.assertEqual((row["site"], row["expression"], row["bound"]), (site, "(u32)(entry_R0 & 255)", 4))
        self.assertTrue(match._ledger_premised("callee_index_retries", set(), {key}))
        (premise,) = [line for line in proof.loop_replay_lines() if " stack index premise: " in line]
        self.assertTrue(premise.startswith(f"* buffer callee stack index premise: 0x{CALLEE:08X}: site "
                                           f"0x{site:08X} index (u32)(entry_R0 & 255) < 4"))
        # A differing entry refuses.
        with self.assertRaisesRegex(ValueError, "the entry differs"):
            self.walk(owner(), table(BYTE), stack_index_premises=entry(site, "(u32)(entry_R0 & 255)", bound=3))

    def test_a_retry_nested_in_another_callee_is_that_callee_s(self):
        # `relay` passes its own frame address to the table callee, so its own core walk inspects the call.
        relay = RELAY
        proof = self.walk(owner().replace("bl callee", "bl relay"), table(), relay=relay)
        self.assertEqual({json.loads(key)["address"] for key in proof.callee_index_retries}, {CALLEE})

    def test_the_proof_s_own_policy_is_restored(self):
        class Elsewhere:
            def applies(self, address, data):
                return False
        elsewhere = Elsewhere()
        self.build(owner(), table())
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True,
                                      forward_slots=True)
        proof.index_policy = elsewhere
        match.verify_leaf_instructions(self.body, BASE, True, buffer_proof=proof, call_resolver=proof.target,
                                       incoming_narrow_reads=True)
        self.assertIs(proof.index_policy, elsewhere)
        self.assertEqual(len(proof.callee_index_retries), 1)
        # A refused retry restores it too.
        self.build(owner(), table(BYTE))
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True,
                                      forward_slots=True)
        proof.index_policy = elsewhere
        with self.assertRaises(ValueError):
            match.verify_leaf_instructions(self.body, BASE, True, buffer_proof=proof, call_resolver=proof.target,
                                           incoming_narrow_reads=True)
        self.assertIs(proof.index_policy, elsewhere)
        self.assertEqual(proof.callee_index_retries, set())

    def test_the_refused_walk_s_records_do_not_stay(self):
        # The callee passes one of two own addresses to a forwarder (`relay`) on two paths, so a released word
        # disagrees at its join, and indexes its table by a constant on one path and by (r1 & 3) * 2 on the
        # other.  Its plain walk keeps the second path apart there (a split-join record), and only that path
        # meets the unknown index, which refuses.  The retry (no split joins under the policy) keeps the word
        # with no value instead, and only the retried walk's records stand.
        middle = ("push {r4, lr}\nsub sp, #16\nadds r4, r1, #0\ncmp r1, #0\nbeq second\nadd r0, sp, #8\n"
                  "bl relay\nmovs r3, #4\nb join\nsecond:\nadd r0, sp, #12\nbl relay\nmovs r3, #3\nands r3, r4\n"
                  "lsls r3, r3, #1\njoin:\nmov r2, sp\nmovs r0, #1\nstrh r0, [r2]\nmovs r0, #2\nstrh r0, [r2, #2]\n"
                  "movs r0, #4\nstrh r0, [r2, #4]\nmovs r0, #8\nstrh r0, [r2, #6]\nldrh r0, [r2, r3]\nmovs r2, #0\n"
                  "movs r3, #0\nadd sp, #16\npop {r4}\npop {r1}\nbx r1")
        source = owner("r2", setup="movs r1, #0\n")
        with patch.object(callee_index.POLICY, "enabled", False), self.assertRaises(ValueError) as caught:
            self.walk(source, middle, relay=fixtures.FORWARDER)
        self.assertEqual(str(caught.exception), "buffer callee 0x08000100: stack-alias index is not a known constant")
        proof = self.walk(source, middle, relay=fixtures.FORWARDER)
        self.assertEqual({json.loads(key)["address"] for key in proof.callee_index_retries}, {CALLEE})
        self.assertEqual({record[0] for record in proof.released_joins}, {CALLEE})
        self.assertEqual(proof.split_joins, {})

    def test_the_retry_policy_is_the_callee_s_with_the_owner_retry_s_checks(self):
        # While the retried walk runs, the proof's policy is the default retry's, scoped to the callee, with
        # the proof's premise file, the #350 watch and the mapped span the owner retry gives it.
        self.build(owner(), table())
        premises = entry(CALLEE + 0x20, "(u32)(entry_R0 & 255)")
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True,
                                      forward_slots=True, stack_index_premises=premises)
        data = proof.span(CALLEE)
        seen = {}

        def walk():
            policy = proof.index_policy
            seen.update(type=type(policy), applies=policy.applies(CALLEE, data), other=policy.applies(BASE, data),
                        premises=policy.premises, watch=policy.callee_watch, span=policy.callee_span(CALLEE))
            policy.evidence = {"preconditions": [], "accesses": [], "derivations": []}
            return ["instructions"]
        instructions, record = callee_index.retry(proof, CALLEE, data, walk, ValueError(MATERIALIZATION),
                                                  frozenset())
        self.assertEqual(instructions, ["instructions"])
        self.assertEqual(seen, dict(type=default_index.IndexPolicy, applies=True, other=False, premises=premises,
                                    watch=proof, span=data))
        self.assertIsNone(proof.index_policy)
        self.assertEqual((record["address"], record["trigger"], record["copies"]), (CALLEE, MATERIALIZATION, []))

    def test_a_ranged_address_kept_in_r4_across_a_call_goes_through_the_callee_saved_watch(self):
        # The table address plus the index is copied to R4 and used after a call to `leaf`, which leaves R4
        # alone: the #350 watch walks `leaf` and admits the call; a `leaf` that writes R4 refuses.
        middle = ("push {r4, lr}\nsub sp, #8\nmov r3, sp\nmovs r2, #1\nstrh r2, [r3]\nmovs r2, #2\n"
                  "strh r2, [r3, #2]\nmovs r2, #4\nstrh r2, [r3, #4]\nmovs r2, #8\nstrh r2, [r3, #6]\n" + MASKED +
                  "add r0, sp\nadds r4, r0, #0\nbl leaf\nldrh r0, [r4]\nmovs r3, #0\nadd sp, #8\npop {r4}\n"
                  "pop {r1}\nbx r1")
        proof = self.walk(owner(), middle)
        self.assertEqual(len(proof.callee_index_retries), 1)
        with self.assertRaises(ValueError) as caught:
            self.walk(owner(), middle.replace("bl leaf", "bl relay"), relay="movs r4, #0\nbx lr")
        self.assertTrue(str(caught.exception).startswith(f"buffer callee 0x{CALLEE:08X}: {MATERIALIZATION}; "
                                                         "callee stack-index retry: "), str(caught.exception))

    # Caller frame addresses -------------------------------------------------------------------

    def test_a_write_through_the_caller_pointer_is_checked_by_the_argument_walk(self):
        # R3 carries the caller's entry-8 (0x080035A8's shape at 0x0811A1AC's call).  In bounds, the write
        # is admitted; past the caller's frame, or over its saved LR, the argument walk refuses it.
        self.walk(owner("r3"), table(pointer="r3"))
        for store in (", #8", ", #4"):
            with self.subTest(store=store):
                self.refused(f"buffer callee 0x{CALLEE:08X}: {OUTSIDE}", owner("r3"), table(pointer="r3",
                                                                                            store=store))

    def test_a_premise_row_may_not_use_a_caller_pointer_as_a_value(self):
        # The index is the low byte of R1.  With R1 the caller's frame address that is a bound on an
        # address, refused; with R1 a scalar (the pointer in R2) the same reviewed row is admitted.
        index = "lsls r0, r1, #24\nlsrs r0, r0, #24\nlsls r0, r0, #1\n"
        self.build(owner("r1"), table(index, pointer="r2"))
        premises = entry(self.ldrh_site(), "(u32)(entry_R1 & 255)")
        self.refused(f"buffer callee 0x{CALLEE:08X}: {MATERIALIZATION}; callee stack-index retry: "
                     f"{callee_index.SCALAR}", owner("r1"), table(index, pointer="r2"),
                     stack_index_premises=premises)
        scalar = owner("r2", setup="movs r1, #2\n")
        proof = self.walk(scalar, table(index, pointer="r2"), stack_index_premises=premises)
        self.assertEqual(len(proof.callee_index_retries), 1)

    def test_a_premise_row_may_load_through_a_caller_pointer(self):
        # The index is a byte the callee reads through R1, the caller's pointer: the argument walk checks
        # the read, and the row names R1 only as a load address.
        index = "ldrb r0, [r1, #1]\nlsls r0, r0, #1\n"
        self.build(owner("r1"), table(index, pointer="r1"))
        load = self.site("ldrb")
        premises = entry(self.ldrh_site(), f"(u32)u8[(entry_R1 + 1)]@0x{load:08X}")
        proof = self.walk(owner("r1"), table(index, pointer="r1"), stack_index_premises=premises)
        (key,) = proof.callee_index_retries
        (row,) = json.loads(key)["evidence"]["preconditions"]
        self.assertEqual(row["expression"], f"(u32)u8[(entry_R1 + 1)]@0x{load:08X}")

    def test_the_caller_pointer_check_reads_the_rendered_rows(self):
        def evidence_of(*expressions):
            return {"preconditions": [{"expression": expression} for expression in expressions]}
        admitted = ("(u32)(entry_R0 & 255)", "u8[entry_R1]@0x08000110", "(u32)u8[(entry_R1 + 3)]@0x08000110",
                    "u16[(entry_R1 - 16)]@0x08000110", "u8[(entry_R2 + 3)]@0x08000110")
        callee_index.check_caller_pointers(evidence_of(*admitted), frozenset({1}))
        callee_index.check_caller_pointers(evidence_of("(u32)(entry_R1 & 255)"), frozenset({0, 2, 3}))
        for refused in ("(u32)(entry_R1 & 255)", "(entry_R1 + u8[entry_R1]@0x08000110)",
                        "u8[(entry_R1 + entry_R0)]@0x08000110", "u8[((entry_R1 + 3) + 1)]@0x08000110",
                        "(u8[(entry_R1 + 3)]@0x08000110 + entry_R1)"):
            with self.subTest(refused=refused), self.assertRaisesRegex(ValueError, callee_index.SCALAR):
                callee_index.check_caller_pointers(evidence_of("(u32)(entry_R0 & 255)", refused), frozenset({1}))

    # Where the rule does not apply ------------------------------------------------------------

    def test_a_refusal_from_a_callee_further_in_is_not_retried_here(self):
        # The table callee needs a premise row it has no entry for, so its own retry refuses; `relay`'s
        # inspection (its core walk inspects the call) gets that refusal with the callee's prefix, which is
        # no trigger, and is not retried itself.
        relay = RELAY
        with self.assertRaises(ValueError) as caught:
            self.walk(owner().replace("bl callee", "bl relay"), table(BYTE), relay=relay)
        self.assertEqual(str(caught.exception).count("callee stack-index retry"), 1)
        self.assertTrue(str(caught.exception).startswith(
            f"buffer callee 0x{BASE + 0x300:08X}: buffer callee 0x{CALLEE:08X}: {MATERIALIZATION}; "
            "callee stack-index retry: "))

    def test_a_proof_without_the_default_forwarding_keeps_the_refusal(self):
        self.refused(f"buffer callee 0x{CALLEE:08X}: {MATERIALIZATION}", owner(), table(), forward_slots=False)
        proof = match.BufferCallProof(b"", b"[]", stack_arguments=True)
        self.assertFalse(callee_index.applies(proof))
        self.assertEqual(callee_index.inspect_context(proof, {match.ARM_REG_R0 + 3: -8}), {})
        forwarding = match.BufferCallProof(b"", b"[]", stack_arguments=True, forward_slots=True)
        words = match.BufferCallProof(b"", b"[]", stack_arguments=True, forward_slots=True)
        words.word_provenance = True            # as closure_slot_profile.activate sets it
        self.assertFalse(callee_index.applies(words))
        self.assertFalse(callee_index.triggered(words, ValueError(MATERIALIZATION)))
        self.assertTrue(callee_index.applies(forwarding))
        self.assertEqual(callee_index.inspect_context(forwarding, {match.ARM_REG_R0 + 3: -8,
                                                                   match.ARM_REG_R0 + 4: -12, -16: -8}),
                         {"caller_pointers": frozenset({3})})
        error = ValueError(MATERIALIZATION)
        self.assertTrue(callee_index.triggered(forwarding, error))
        self.assertFalse(callee_index.triggered(proof, error))
        self.assertFalse(callee_index.triggered(forwarding, ValueError(f"buffer callee 0x{CALLEE:08X}: "
                                                                       f"{MATERIALIZATION}")))
        self.assertFalse(callee_index.triggered(forwarding, RuntimeError(MATERIALIZATION)))
        for trigger in default_index.TRIGGERS:
            self.assertTrue(callee_index.triggered(forwarding, ValueError(trigger)))
        with patch.object(callee_index.POLICY, "enabled", False):
            self.assertFalse(callee_index.triggered(forwarding, error))

    # The ledger -------------------------------------------------------------------------------

    def test_a_restored_snapshot_drops_retries_recorded_since(self):
        proof = match.BufferCallProof(b"", b"[]", stack_arguments=True, forward_slots=True)
        saved = proof._snapshot_ledgers()
        row = {"site": 1, "expression": "(u32)(entry_R0 & 255)", "bound": 4}
        proof.callee_index_retries.add(json.dumps({"address": 1, "evidence": {"preconditions": []}}))
        self.assertEqual(proof._unclassified_since(saved), [])
        self.assertEqual(proof._premised_since(saved), [])
        proof.callee_index_retries.add(json.dumps({"address": 2, "evidence": {"preconditions": [row]}}))
        self.assertEqual(proof._premised_since(saved), ["callee_index_retries"])
        proof._restore_ledgers(saved)
        self.assertEqual(proof.callee_index_retries, set())

    def test_the_fingerprint_binds_the_retries_only_when_there_are_some(self):
        proof = self.walk(owner(), table())
        bound = proof.fingerprint()
        records = set(proof.callee_index_retries)
        self.assertEqual(json.loads(callee_index.fingerprint_payload(proof)),
                         [callee_index.NAME, [json.loads(key) for key in sorted(records)]])
        proof.callee_index_retries.clear()
        self.assertIsNone(callee_index.fingerprint_payload(proof))
        cleared = proof.fingerprint()
        self.assertNotEqual(cleared, bound)
        with patch.object(callee_index, "fingerprint_payload", lambda proof: None):
            self.assertEqual(proof.fingerprint(), cleared)


# The owner shapes of the default routes, each handing its local to the table callee func_08000400:
# the plain stack buffer, a typed-data buffer, a function literal with and without a data object, and a
# typed-data owner's guarded jump table (owner_switch_buffer_profile: its cases 0 and 2 make the call).
# Each route builds its proof and replays it with the premise file.
HEADER = "typedef unsigned short u16;\n"
OWNERS = {
    "plain": HEADER + """extern void func_08000400(int index, u16 *out);
u16 func_08000200(int index)
{
    u16 out[2];

    func_08000400(index, out);
    return out[0];
}
""",
    "data": HEADER + """extern u16 data_02000000[];
extern void func_08000400(int index, u16 *out);
void func_08000200(int index)
{
    u16 out[2];

    func_08000400(index, out);
    data_02000000[0] = out[0];
}
""",
    "literal-data": HEADER + """extern u16 data_02000000[];
extern void func_08000500(void);
extern void func_08000400(int index, u16 *out, void (*callback)(void));
void func_08000200(int index)
{
    u16 out[2];

    func_08000400(index, out, func_08000500);
    data_02000000[0] = out[0];
}
""",
    "literal": HEADER + """extern void func_08000500(void);
extern void func_08000400(int index, u16 *out, void (*callback)(void));
u16 func_08000200(int index)
{
    u16 out[2];

    func_08000400(index, out, func_08000500);
    return out[0];
}
""",
    "switch": HEADER + """extern u16 data_02000000[];
extern void func_08000400(int index, u16 *out);
int func_08000200(int phase, int index)
{
    u16 out[2];

    switch (phase) {
    case 0:
        func_08000400(index, out);
        return out[0];
    case 1:
        data_02000000[0] = 5;
        return 1;
    case 2:
        func_08000400(index + 1, out);
        return out[0] + 2;
    case 3:
        return 7;
    case 4:
        data_02000000[1] = 3;
        return 2;
    }
    return 0;
}
""",
}


@unittest.skipUnless(fixtures.tools_present(), "fixed compiler and ARM tools required")
class CalleeIndexNativeTests(unittest.TestCase):
    """agbcc-compiled owners whose callee indexes its own stack table, through match.py and replayed."""

    def setUp(self):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix="callee_stack_index_native_", dir=scratch)
        self.addCleanup(directory.cleanup)
        self.base = Path(directory.name)

    def disabled(self, root):
        return subprocess.run(
            [sys.executable, "-c", "import runpy, sys; sys.path.insert(0, sys.argv[1]); "
             "import callee_stack_index_profile; callee_stack_index_profile.POLICY.enabled = False; "
             "sys.argv = sys.argv[2:]; runpy.run_path(sys.argv[0], run_name='__main__')", str(ROOT / "tools"),
             str(ROOT / "tools/match.py"), "--root", str(root), "--no-write", "0x08000200"],
            capture_output=True, text=True, env=dict(os.environ, FFTA_ROM=str(root / "baserom.bin")), timeout=600)

    def build(self, name, callee):
        import test_data_buffer_calls as data_calls
        if name == "switch":
            # Linked with the owner's own jump table, as match.py's default path links it.
            import test_owner_switch_buffers as owner_switch
            return owner_switch.build_switch(self.base / name, OWNERS[name], callee)
        callees = [("func_08000400", callee)]
        if name.startswith("literal"):
            callees.append(("func_08000500", "bx lr"))
        return data_calls.build(self.base / name, OWNERS[name], callees)

    def check(self, root):
        import test_data_buffer_calls as data_calls
        code, output, report = data_calls.run(root)
        self.assertEqual(code, 0, output)
        lines = [line for line in report.splitlines()
                 if line.startswith(callee_index.PREFIX) and line.split(": ")[1] == "0x08000400"]
        self.assertTrue(lines, report)
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            self.assertTrue(evidence.report_matches(report, root, data_calls.A))
            self.assertFalse(evidence.report_matches(report.replace(lines[0] + "\n", ""), root, data_calls.A))
            with patch.object(callee_index.POLICY, "enabled", False):
                self.assertFalse(evidence.report_matches(report, root, data_calls.A))
        disabled = self.disabled(root)
        self.assertNotEqual(disabled.returncode, 0, disabled.stdout)
        self.assertIn(f"buffer callee 0x08000400: {MATERIALIZATION}", disabled.stdout + disabled.stderr)
        return report

    def test_a_callee_table_index_proved_in_range_matches_and_replays(self):
        self.check(self.build("plain", table()))

    def test_a_callee_table_index_under_its_reviewed_entry_matches_and_replays_on_every_route(self):
        import test_data_buffer_calls as data_calls
        for name in OWNERS:
            with self.subTest(route=name):
                root = self.build(name, table(BYTE))
                code, output, _ = data_calls.run(root)
                self.assertNotEqual(code, 0)
                self.assertIn("the premise rows of 0x08000400 need a reviewed entry", output)
                suggested = json.loads(output[output.index("add:\n") + len("add:\n"):output.rindex("}") + 1])
                (row,) = suggested["0x08000400"]["rows"]
                self.assertEqual((row["expression"], row["bound"]), ("(u32)(entry_R0 & 255)", 4))
                (root / "config/stack_index_premises.json").write_bytes(
                    entry(int(row["site"], 16), row["expression"], address=0x08000400))
                report = self.check(root)
                self.assertIn(f"* buffer callee stack index premise: 0x08000400: site {row['site']} index "
                              "(u32)(entry_R0 & 255) < 4", report)
                if name == "switch":
                    self.assertIn("* buffer owner switch: ", report)

    def test_an_entry_for_a_callee_that_needs_no_rows_refuses_when_the_report_is_made_on_every_route(self):
        # The replay reads the premise file (data_buffer_profile.verify_source); a route that made the report
        # without it would admit a report its replay then refuses.
        import test_data_buffer_calls as data_calls
        for name in OWNERS:
            with self.subTest(route=name):
                root = self.build(name, table())
                code, output, report = data_calls.run(root)
                self.assertEqual(code, 0, output)
                self.assertNotIn("* buffer callee stack index premise", report)
                (root / "config/stack_index_premises.json").write_bytes(
                    entry(0x08000400, "(u32)(entry_R0 & 255)", address=0x08000400))
                code, output, report = data_calls.run(root)
                self.assertNotEqual(code, 0)
                self.assertIsNone(report)
                self.assertIn("stack_index_premises.json lists premises 0x08000400 does not need", output)


if __name__ == "__main__":
    unittest.main()
