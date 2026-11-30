"""The dead-register proof kept over an inspection that admits the call with a premise (dead_register.prefer).

The fixtures are test_iwram_image's: one assembled image with the boot path, so a call-via call into the boot
IWRAM image is resolved and walked (a premise rule: the image is the ROM's copy, unmodified).  In each, the owner
passes its frame in R3 to func_c.  Where func_c writes R3 before reading it, the dead-register proof covers the
call: an inspection that admits it only with a premise gives way to it, its records are dropped and the
callee-saved checker is rolled back; the released-scratch rule's ledgers stay.  Each owner first passes its frame
to func_b, which writes it: an inspected buffer call, without which the inspection of func_c is kept (it would be
the proof's only buffer call).
"""
import json
import sys
from pathlib import Path
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "tests"))
import match
import iwram_image_profile as iwram
import callee_saved_watch as watch
import test_iwram_image as fixture

R2, R3, DESTINATION = fixture.R2, fixture.R3, fixture.DESTINATION
QUIET = f"0x{DESTINATION:08X} + (img_quiet - img_start) + 1"

# rv-137-2's PF1, verbatim: D returns its own frame in R2 (a release); C overwrites the owner's R3 unread,
# hands D its frame, clears R2 and calls an image routine with its frame; E writes [R0, #8].
FUNC_D = "push {lr}\nsub sp, #8\nmovs r1, #1\nstrh r1, [r0]\nmov r2, sp\nadd sp, #8\npop {r0}\nbx r0"
FUNC_C = (f"push {{lr}}\nsub sp, #8\nmovs r3, #0\nmov r0, sp\nbl func_d\nmovs r2, #0\nmov r0, sp\n"
          f"ldr r2, ={QUIET}\nbl 0x{R2:08X}\nadd sp, #8\npop {{r0}}\nbx r0\n.ltorg")
FUNC_E = "str r1, [r0, #8]\nbx lr"
OWNER = ("push {r4, lr}\nsub sp, #8\nmov r3, sp\nbl func_c\nbl func_d\nadds r0, r2, #0\nbl func_e\n"
         "add sp, #8\npop {r4}\npop {r0}\nbx r0")
# Control: the owner never calls D again (the preference is then harmless).
OWNER_CONTROL = "push {r4, lr}\nsub sp, #8\nmov r3, sp\nbl func_c\nadd sp, #8\npop {r4}\npop {r0}\nbx r0"
# An inspected buffer call made first (PF1's owners, as rv-137-2 wrote them, have none).
FUNC_B = "movs r1, #0\nstr r1, [r0]\nbx lr"
EVIDENCE = "mov r0, sp\nbl func_b\n"


def with_evidence(body):
    """`body` with the call of func_b right after its frame is set up."""
    return body.replace("sub sp, #8\n", "sub sp, #8\n" + EVIDENCE, 1)


def owner(*calls, keep=False, evidence=True):
    """An owner that passes its frame in R3 to each of `calls`; `keep`: also in R4, used after them;
    `evidence`: after a call of func_b with its frame."""
    body = "push {r4, lr}\nsub sp, #8\n" + (EVIDENCE if evidence else "") + ("mov r4, sp\n" if keep else "")
    body += "".join(f"mov r3, sp\nbl {name}\n" for name in calls)
    body += "movs r1, #0\nstr r1, [r4]\n" if keep else ""
    return body + "add sp, #8\npop {r4}\npop {r0}\nbx r0\n.ltorg"


def image_call(prefix=""):
    """A callee that overwrites R3 unread (after `prefix`) and gives img_quiet its frame through _call_via_r2,
    keeping its frame in R4 across it (so the checker walks the image call too); `c_call` labels the call."""
    return (f"push {{r4, lr}}\nsub sp, #8\n{prefix}movs r3, #0\nmov r4, sp\nmov r0, sp\nldr r2, ={QUIET}\n"
            f"c_call:\nbl 0x{R2:08X}\nmovs r1, #0\nstr r1, [r4]\nadd sp, #8\npop {{r4}}\npop {{r0}}\nbx r0\n.ltorg\n"
            ".global c_call")


class DeadRegisterPreferenceTests(unittest.TestCase):
    setUp = fixture.IwramImageTests.setUp
    build_text = fixture.IwramImageTests.build_text
    prove = fixture.IwramImageTests.prove

    def build_functions(self, owner_body, functions):
        fixture.IwramImageTests.build_functions(self, owner_body, dict(functions, func_b=FUNC_B))

    def dead_sites(self, proof):
        return {site for site, _, _ in proof.dead_registers.calls}

    def site_of(self, name):
        """The owner's `bl name`."""
        from capstone import Cs, CS_ARCH_ARM, CS_MODE_THUMB
        body = bytes(self.rom[fixture.OWNER - fixture.BASE:self.symbols["owner_end"] - fixture.BASE])
        return [instruction.address for instruction in Cs(CS_ARCH_ARM, CS_MODE_THUMB).disasm(body, fixture.OWNER)
                if instruction.mnemonic == "bl" and instruction.op_str == f"#0x{self.symbols[name]:x}"]

    def test_a_premise_bearing_inspection_gives_way_to_the_dead_register_proof(self):
        # 0x0811E1F8's shape: the inspection admits func_c only by walking its image call (and the checker
        # walks it too, func_c's frame being in R4).  The call needs no premise: the report has the
        # dead-register row and nothing of the image call.
        self.build_functions(owner("func_c"), {"func_c": image_call()})
        proof = self.prove()
        self.assertEqual(self.dead_sites(proof), set(self.site_of("func_c")))
        self.assertEqual(iwram.calls(proof), set())
        self.assertFalse([record for record in watch.checker_for(proof).premises if self.symbols["c_call"] in record])
        # The same again: the choice is made from the proof alone.
        again = self.prove()
        self.assertEqual(again.dead_registers.lines(), proof.dead_registers.lines())

    def test_a_callee_that_reads_the_address_keeps_its_inspection(self):
        # No premise-free route: func_c stores through R3 first, so the inspection and its image call stand.
        self.build_functions(owner("func_c"), {"func_c": image_call("movs r1, #0\nstr r1, [r3]\n")})
        proof = self.prove()
        self.assertEqual(self.dead_sites(proof), set())
        self.assertIn(self.symbols["c_call"], {site for site, _ in iwram.calls(proof)})

    def test_a_premise_free_inspection_is_kept(self):
        # func_c overwrites R3 unread but its inspection states no premise: it is kept as it is.
        self.build_functions(owner("func_c"), {"func_c": "push {lr}\nmovs r3, #0\nmovs r0, #0\npop {r1}\nbx r1"})
        proof = self.prove()
        self.assertEqual(self.dead_sites(proof), set())

    def test_an_inspection_that_hands_back_a_release_is_kept(self):
        # func_c makes its image call, then returns func_d's released frame in R2: the owner is handed a
        # released address (the released-scratch rule marks R2 after the call; the owner clears it), so the
        # inspection stands.
        func_c = (f"push {{lr}}\nsub sp, #8\nmovs r3, #0\nmov r0, sp\nldr r2, ={QUIET}\nc_call:\nbl 0x{R2:08X}\n"
                  "mov r0, sp\nbl func_d\nadd sp, #8\npop {r0}\nbx r0\n.ltorg\n.global c_call")
        body = with_evidence(
            "push {r4, lr}\nsub sp, #8\nmov r3, sp\nbl func_c\nmovs r2, #0\nadd sp, #8\npop {r4}\npop {r0}\nbx r0")
        self.build_functions(body, {"func_c": func_c, "func_d": FUNC_D})
        proof = self.prove()
        self.assertEqual(self.dead_sites(proof), set())
        self.assertIn(self.symbols["c_call"], {site for site, _ in iwram.calls(proof)})

    def test_each_call_decides_by_itself(self):
        # Two covered calls: func_c's inspection needs the image rule, func_f's states nothing.
        self.build_functions(owner("func_c", "func_f"),
                             {"func_c": image_call(), "func_f": "push {lr}\nmovs r3, #0\npop {r1}\nbx r1"})
        proof = self.prove()
        self.assertEqual(self.dead_sites(proof), set(self.site_of("func_c")))

    def test_pf1_a_release_the_dropped_inspection_recorded_still_marks_a_later_call(self):
        # rv-137-2's PF1: the owner calls D again, unwalked, and hands D's R2 to E.  The inspection of func_c
        # recorded D's release; the dead-register proof replaces that inspection, but the release stays, so
        # the read of R2 after the second call is refused, as it is with the inspection kept.
        # Its owners are as written, after an inspected call of func_b, so that the preference can apply.
        functions = {"func_c": FUNC_C, "func_d": FUNC_D, "func_e": FUNC_E}
        self.build_functions(with_evidence(OWNER), functions)
        with self.assertRaisesRegex(ValueError, "released callee frame address"):
            self.prove()
        # Control: without the later call the preference applies, and D's release is still recorded.
        self.build_functions(with_evidence(OWNER_CONTROL), functions)
        proof = self.prove()
        self.assertEqual(self.dead_sites(proof), set(self.site_of("func_c")))
        self.assertIn(self.symbols["func_d"], {row[0] for row in proof.released_scratch})
        # As written (func_c's the only buffer call): refused the same way, and the control keeps its inspection.
        self.build_functions(OWNER, functions)
        with self.assertRaisesRegex(ValueError, "released callee frame address"):
            self.prove()
        self.build_functions(OWNER_CONTROL, functions)
        self.assertEqual(self.dead_sites(self.prove()), set())

    def test_the_only_buffer_call_keeps_its_inspection(self):
        # Dropping it would leave the proof with no inspected buffer call, which refuses.
        self.build_functions(owner("func_c", evidence=False), {"func_c": image_call()})
        proof = self.prove()
        self.assertEqual(self.dead_sites(proof), set())
        self.assertTrue(proof.buffer_evidence())

    def test_a_release_reaches_a_later_inspected_callee(self):
        # As PF1, but the second call of D is made by func_g, which the owner inspects (it is given the
        # owner's frame in R1, which it clears unread before calling D, so D is not walked there): func_g's
        # read of D's R2 is refused there.
        func_g = ("push {r4, lr}\nmovs r0, #0\nmovs r1, #0\nbl func_d\nadds r0, r2, #0\nbl func_e\npop {r4}\n"
                  "pop {r0}\nbx r0")
        body = with_evidence("push {r4, lr}\nsub sp, #8\nmov r3, sp\nbl func_c\nmovs r0, #0\nmov r1, sp\nbl func_g\n"
                             "add sp, #8\npop {r4}\npop {r0}\nbx r0")
        self.build_functions(body, {"func_c": FUNC_C, "func_d": FUNC_D, "func_e": FUNC_E, "func_g": func_g})
        with self.assertRaisesRegex(ValueError, "released callee frame address"):
            self.prove()

    def test_each_premise_rule_of_the_proof_counts(self):
        # A fresh-block row used, a boot-image call walked, a call-via target resting on a crossed call.
        self.build_functions(owner("func_c"), {"func_c": "push {lr}\nmovs r3, #0\nmovs r0, #0\npop {r1}\nbx r1"})
        proof = self.prove()
        saved = proof._snapshot_ledgers()
        self.assertFalse(proof._premised_since(saved))
        site = self.site_of("func_c")[0]
        for grow in (lambda: proof.fresh_block_uses.add((site, site + 2, site + 4)),
                     lambda: proof.iwram_image_calls.add((site, DESTINATION)),
                     lambda: proof.call_via_records.setdefault((site, site + 1), {"premises": []})["premises"].append(
                         [site, site + 1, 3, "crossed"])):
            grow()
            self.assertTrue(proof._premised_since(saved))
            proof._restore_ledgers(saved)
            self.assertFalse(proof._premised_since(saved))

    def prove_default(self):
        """prove() with the default path's plain stack-buffer proof (copy and switch summaries, forwarded slots), a
        store-bound pass attached, and records an earlier pass left in its store-bound and motion ledgers."""
        import store_bound_premise_profile as store_bound
        rom, mapping = bytes(self.rom), json.dumps(self.entries).encode()
        body = rom[fixture.OWNER - fixture.BASE:self.symbols["owner_end"] - fixture.BASE]
        proof = match.BufferCallProof(rom, mapping, stack_arguments=True, loop_replay=True, bios_wrappers=True,
                                      copy_helper_index=b"", switch_callee_index=b"", dead_registers=True,
                                      call_via_targets=True, forward_slots=True)
        proof.store_bounds = store_bound.StoreBounds(fixture.OWNER, {(fixture.OWNER, fixture.OWNER): None})
        proof.store_bounds.refusing[(fixture.OWNER, fixture.OWNER)] = 1
        proof.motion_summaries.observations["earlier"] = {}
        match.verify_leaf_instructions(body, fixture.OWNER, True, buffer_proof=proof, call_resolver=proof.target,
                                       incoming_narrow_reads=True)
        return proof

    def test_the_ledger_kinds_name_every_ledger(self):
        self.assertEqual(set(match.LEDGER_KINDS), set(match.Ledgers._fields))
        self.assertLessEqual(set(match.LEDGER_KINDS.values()), {"premise", "evidence", "kept"})

    def test_each_ledger_kind(self):
        # Each premise-bearing record counts, and no evidence record does, on the default path's proof with the
        # store-bound and motion ledgers (their earlier records are no change).
        self.build_functions(owner("func_c"), {"func_c": "push {lr}\nmovs r3, #0\nmovs r0, #0\npop {r1}\nbx r1"})
        proof = self.prove_default()
        # Every ledger already holds a record (rv-137-2): a field read in the wrong place, empty at the time,
        # would otherwise pass.
        early = fixture.OWNER
        proof.loop_replays.setdefault(early, set()).add((early, (), (), ((early, 4),), (), ()))
        proof.bios_summaries.scalar[early] = {}
        proof.call_via_records[(early, early + 1)] = {"premises": [[early, early + 1, 3, "crossed"]]}
        proof.forward_trusted_calls.add((0, early, early + 1))
        proof.forward_releases.setdefault(early, set()).add(-8)
        proof.forward_callee_releases.add(early)
        proof.store_bounds.pruned[(early, early + 2, early)] = 1
        proof.iwram_image_calls.add((early, DESTINATION))
        proof.fresh_block_uses.add((early, early + 2, early + 4))
        proof.released_calls[(early, early, early, (2,))] = {}
        proof.released_unmarked.add((early, 3))
        saved = proof._snapshot_ledgers()
        self.assertEqual(proof._premised_since(saved), [])
        self.assertEqual(proof._released_calls_since(saved), set())
        site = self.site_of("func_c")[0]
        proof.released_calls[(site, site, site, (2,))] = {}
        self.assertEqual(proof._released_calls_since(saved), {(site, site, site, (2,))})
        proof._restore_ledgers(saved)
        self.assertEqual(set(proof.released_calls), {(early, early, early, (2,))})
        premise = dict(
            loop_replays=lambda: proof.loop_replays.setdefault(site, set()).add((site, (), (), ((site, 4),), (), ())),
            bios=lambda: proof.bios_summaries.scalar.update({site: {}}),
            call_via_records=lambda: proof.call_via_records.setdefault((site, site + 1), {"premises": []})[
                "premises"].append([site, site + 1, 3, "crossed"]),
            forward_trusted_calls=lambda: proof.forward_trusted_calls.add((0, site, site + 1)),
            forward_releases=lambda: proof.forward_releases.setdefault(site, set()).add(-4),
            forward_callee_releases=lambda: proof.forward_callee_releases.add(site),
            store_bounds=lambda: proof.store_bounds.pruned.update({(site, site + 2, site): 1}),
            motion=lambda: proof.motion_summaries.observations.update({"site": {}}),
            iwram_image_calls=lambda: proof.iwram_image_calls.add((site, DESTINATION)),
            fresh_block_uses=lambda: proof.fresh_block_uses.add((site, site + 2, site + 4)))
        evidence = dict(
            loop_replays=lambda: proof.loop_replays.setdefault(site, set()).add((site, (), (), (), ((site, 1),), ())),
            dependencies=lambda: proof.dependencies.update({site: b""}),
            call_via_records=lambda: proof.call_via_records.setdefault((site, site + 1), {"premises": []}),
            forward_slot_records=lambda: proof.forward_slot_records.add((site, site, 0, 0)),
            forward_reserved_records=lambda: proof.forward_reserved_records.add((site, (-8,))),
            split_joins=lambda: proof.split_joins.update({(site, site, 0, 0, 0): None}),
            dead=lambda: proof.dead_registers.calls.update({(site, site, ()): {}}),
            copies=lambda: proof.copy_summaries.observations.update({"site": {}}),
            switches=lambda: proof.switch_callees.records.update({site: {}}))
        for kind, grows in (("premise", premise), ("evidence", evidence)):
            for name, grow in grows.items():
                with self.subTest(kind=kind, ledger=name):
                    grow()
                    self.assertEqual(proof._premised_since(saved), [name] if kind == "premise" else [])
                    proof._restore_ledgers(saved)
                    self.assertEqual(proof._premised_since(saved), [])

    def test_a_ledger_without_a_kind_is_unclassified(self):
        # Neither premise nor evidence: it is named apart when it changed, and only then (as is a kind that is
        # none of the three).
        self.build_functions(owner("func_c"), {"func_c": "push {lr}\nmovs r3, #0\nmovs r0, #0\npop {r1}\nbx r1"})
        proof = self.prove_default()
        saved = proof._snapshot_ledgers()
        with patch.dict(match.LEDGER_KINDS):
            del match.LEDGER_KINDS["dependencies"]
            self.assertEqual(proof._unclassified_since(saved), [])
            proof.dependencies[self.site_of("func_c")[0]] = b""
            self.assertEqual(proof._unclassified_since(saved), ["dependencies"])
            self.assertEqual(proof._premised_since(saved), [])
            match.LEDGER_KINDS["dependencies"] = "premises"
            self.assertEqual(proof._unclassified_since(saved), ["dependencies"])
            self.assertEqual(proof._premised_since(saved), [])
        self.assertEqual(proof._unclassified_since(saved), [])
        self.assertEqual(proof._premised_since(saved), [])

    def test_an_inspection_that_changed_an_unclassified_ledger_is_kept(self):
        # T1's shape, with the dependencies ledger unclassified: func_c's inspection records its span there.
        # Replacing the inspection would restore that ledger, and a ledger the code cannot place may be one a
        # later step refuses by (rv-137-2), so the inspection and its image call stand.
        self.build_functions(owner("func_c"), {"func_c": image_call()})
        with patch.dict(match.LEDGER_KINDS):
            del match.LEDGER_KINDS["dependencies"]
            proof = self.prove()
        self.assertEqual(self.dead_sites(proof), set())
        self.assertIn(self.symbols["c_call"], {site for site, _ in iwram.calls(proof)})
        self.assertIn(self.symbols["func_c"], proof.dependencies)

    def test_the_preference_with_store_bound_and_motion_ledgers(self):
        # T1's shape on the default path's proof, whose snapshots carry the store-bound and motion ledgers with
        # an earlier pass's records: the inspection gives way, and those records stay as they were.
        self.build_functions(owner("func_c"), {"func_c": image_call()})
        proof = self.prove_default()
        self.assertEqual(self.dead_sites(proof), set(self.site_of("func_c")))
        self.assertEqual(iwram.calls(proof), set())
        self.assertEqual(proof.store_bounds.refusing, {(fixture.OWNER, fixture.OWNER): 1})
        self.assertEqual(proof.store_bounds.pruned, {})
        self.assertEqual(set(proof.motion_summaries.observations), {"earlier"})

    def test_a_store_bound_or_motion_premise_is_not_premise_free(self):
        # func_c's inspection states nothing of its own, but a store bound or a motion wrapper summary recorded
        # during it (as when func_c replays a reviewed row callee, or calls a pinned wrapper) is a premise: the
        # dead-register proof is kept, and the record goes with the inspection.
        self.build_functions(owner("func_c"), {"func_c": "push {lr}\nmovs r3, #0\nmovs r0, #0\npop {r1}\nbx r1"})
        callee = self.symbols["func_c"]
        original = match.BufferCallProof._replayed_arguments
        for ledger, record in (
                ("store_bounds", lambda proof: proof.store_bounds.pruned.update({(callee, callee, 0): 1})),
                ("motion", lambda proof: proof.motion_summaries.observations.update({"func_c": {}}))):
            def replayed(proof, address, *args, **kwargs):
                result = original(proof, address, *args, **kwargs)
                if address == callee:
                    record(proof)
                return result
            with self.subTest(ledger=ledger):
                self.assertEqual(self.dead_sites(self.prove_default()), set())
                with patch.object(match.BufferCallProof, "_replayed_arguments", replayed):
                    proof = self.prove_default()
                self.assertEqual(self.dead_sites(proof), set(self.site_of("func_c")))
                self.assertEqual(proof.store_bounds.pruned, {})
                self.assertEqual(set(proof.motion_summaries.observations), {"earlier"})

    def test_a_dropped_inspection_leaves_no_cached_callee_saved_result(self):
        # rv-137-2's P1, at this rule: func_c (covered) keeps its frame in R4 across func_t, whose call through
        # _call_via_r3 (a target loaded from memory) the checker premises; that premise alone makes the
        # inspection premise-bearing, so it is dropped.  The owner then keeps its own frame in R4 across func_t
        # with the same arguments: that check computes func_t again and states the premise.
        zero = "movs r0, #0\nmovs r1, #0\nmovs r2, #0\nmovs r3, #0\n"
        func_t = (f"push {{lr}}\nldr r3, =0x02000050\nldr r3, [r3]\nt_call:\nbl 0x{R3:08X}\npop {{r1}}\nbx r1\n"
                  ".ltorg\n.global t_call")
        func_c = (f"push {{r4, lr}}\nsub sp, #8\nmov r4, sp\n{zero}bl func_t\nmovs r1, #0\nstr r1, [r4]\n"
                  "add sp, #8\npop {r4}\npop {r0}\nbx r0")
        body = with_evidence(f"push {{r4, lr}}\nsub sp, #8\nmov r3, sp\nbl func_c\nmov r4, sp\n{zero}bl func_t\n"
                             "movs r1, #0\nstr r1, [r4]\nadd sp, #8\npop {r4}\npop {r0}\nbx r0")
        self.build_functions(body, {"func_t": func_t, "func_c": func_c})
        proof = self.prove()
        self.assertEqual(self.dead_sites(proof), set(self.site_of("func_c")))
        self.assertTrue([record for record in watch.checker_for(proof).premises if self.symbols["t_call"] in record],
                        "admitted without the premise func_t's unresolved call needs")

    def test_a_boot_image_call_of_the_callee_saved_walk_alone_counts(self):
        # func_c keeps its frame in R4 across func_t2, which it gives nothing in R0-R3 (so the buffer walk does
        # not inspect func_t2).  func_t2 hands that frame to img_quiet: only the callee-saved walk walks the
        # image call.  That alone makes the inspection premise-bearing, and the rollback drops the call.
        func_t2 = (f"push {{lr}}\nadds r0, r4, #0\nldr r2, ={QUIET}\nt2_call:\nbl 0x{R2:08X}\npop {{r1}}\nbx r1\n"
                   ".ltorg\n.global t2_call")
        func_c = ("push {r4, lr}\nsub sp, #8\nmov r4, sp\nmovs r0, #0\nmovs r1, #0\nmovs r2, #0\nmovs r3, #0\n"
                  "bl func_t2\nmovs r1, #0\nstr r1, [r4]\nadd sp, #8\npop {r4}\npop {r0}\nbx r0")
        self.build_functions(owner("func_c"), {"func_c": func_c, "func_t2": func_t2})
        proof = self.prove()
        self.assertEqual(self.dead_sites(proof), set(self.site_of("func_c")))
        self.assertEqual({call for call in iwram.calls(proof) if call[0] == self.symbols["t2_call"]}, set())

    def test_an_inspection_that_marks_a_call_is_kept(self):
        # func_c hands func_d's released R2 to func_k, which overwrites it first (a call the released-scratch
        # rule marks), then makes its image call: the inspection stands.
        func_c = (f"push {{lr}}\nsub sp, #8\nmovs r3, #0\nmov r0, sp\nbl func_d\nbl func_k\nmov r0, sp\n"
                  f"ldr r2, ={QUIET}\nbl 0x{R2:08X}\nadd sp, #8\npop {{r0}}\nbx r0\n.ltorg")
        self.build_functions(owner("func_c"), {"func_c": func_c, "func_d": FUNC_D, "func_k": "movs r2, #0\nbx lr"})
        proof = self.prove()
        self.assertTrue(proof.released_calls)
        self.assertEqual(self.dead_sites(proof), set())

    def test_the_owners_own_callee_saved_check_of_the_call_is_kept(self):
        # The owner keeps its frame in R4 across func_c.  Its own callee-saved check of that call runs after
        # the call's inspection is settled, so what it states of func_c's image call stays.
        self.build_functions(owner("func_c", keep=True), {"func_c": image_call()})
        proof = self.prove()
        self.assertEqual(self.dead_sites(proof), set(self.site_of("func_c")))
        stated = {record for record in watch.checker_for(proof).premises if self.symbols["c_call"] in record} | \
            {call for call in iwram.calls(proof) if call[0] == self.symbols["c_call"]}
        self.assertTrue(stated, "the owner's callee-saved check of func_c left nothing")


if __name__ == "__main__":
    unittest.main()
