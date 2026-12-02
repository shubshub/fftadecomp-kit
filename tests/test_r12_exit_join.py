"""A call-free body refused only because IP holds its own frame address on some paths (r12_exit_join_profile).

The walk tests need only the assembler.  The subprocess tests compile C with the fixed compiler, run
match.py as issuance does (as __main__) and replay the report.  No game ROM is needed.
"""
import argparse
import json
import os
import re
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
import r12_exit_join_profile as r12_join
import r12_exit_scratch_profile as r12_exit
import return_scratch_profile as scratch

BASE = match.ROM_BASE
TRIGGER = r12_join.TRIGGER
RETURN_TRIGGER = r12_join.RETURN_TRIGGER
R12, R3 = match.ARM_REG_R12, match.ARM_REG_R0 + 3
BINUTILS = all(subprocess.run(["which", tool], capture_output=True).returncode == 0
               for tool in ("arm-none-eabi-as", "arm-none-eabi-ld", "arm-none-eabi-objcopy"))
EPILOGUE = "add sp, #8\npop {r4}\npop {r1}\nbx r1"


def shape(after="", hoist="mov ip, sp", copy="mov r2, ip", epilogue=EPILOGUE, entry="", order="return"):
    """push {r4, lr}; sub sp, #8 (the local is entry_SP-16..-8); an empty range (r0 == 0) skips the loop;
    the loop path hoists the local's base (`hoist`), stores through a copy it then overwrites, and both
    paths meet at `join`, where `after` runs before the return.

    The plain walk stores a state at a successor when it follows the edge and walks the fall-through
    first.  With `order` "join" the empty range branches straight to the join, so the join holds its
    state before the loop exits into it (the join refusal); with "return" it branches to a `b join` placed
    after the return, so the loop path walks on to the return holding IP first (the R12 return refusal)."""
    head, tail = ("beq join\n", "") if order == "join" else ("beq empty\n", "\nempty:\nb join")
    *frame, last = epilogue.split("\n")
    return (f"push {{r4, lr}}\nsub sp, #8\n{entry}cmp r0, #0\n{head}{hoist}\nmovs r1, #3\nloop:\n{copy}\n"
            f"strh r1, [r2]\nmovs r2, #0\nsubs r1, #1\nbne loop\njoin:\n{after}movs r0, #0\n" +
            "\n".join(frame) + f"\nexit:\n{last}{tail}")


ORDERS = {"join": TRIGGER, "return": RETURN_TRIGGER}


class Stub:
    """A proof that carries only what `record` reads."""

    def __init__(self, sites, joins, address=BASE, evidence=False):
        self.r12_exit_scratch = set(sites)
        self.r12_join_watch = r12_join.Watch(address)
        self.r12_join_watch.joins = {join if len(join) == 3 else (*join, frozenset()) for join in joins}
        self.evidence = evidence

    def buffer_evidence(self):
        return self.evidence


@unittest.skipUnless(BINUTILS, "ARM binutils required")
class WalkTests(unittest.TestCase):
    def setUp(self):
        scratch_dir = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch_dir.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix="r12_join_", dir=scratch_dir)
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def build(self, owner):
        text = (".syntax unified\n.arch armv4t\n.thumb\n.text\n.global owner, owner_end, join, loop, exit, call\n"
                f"owner:\n{owner}\nowner_end:\n")
        (self.root / "f.s").write_text(text)
        for command in (
                ["arm-none-eabi-as", "-mthumb-interwork", str(self.root / "f.s"), "-o", str(self.root / "f.o")],
                ["arm-none-eabi-ld", "-Ttext=0x08000000", "-e", "owner", str(self.root / "f.o"),
                 "-o", str(self.root / "f.elf")],
                ["arm-none-eabi-objcopy", "-O", "binary", "--only-section=.text", str(self.root / "f.elf"),
                 str(self.root / "f.bin")]):
            subprocess.run(command, check=True, capture_output=True)
        self.symbols = {s["name"]: s["value"] for s in match.elf_image((self.root / "f.elf").read_bytes())["symbols"]}
        self.rom = (self.root / "f.bin").read_bytes()
        self.mapping = json.dumps([{"rom": f"0x{BASE:08X}", "end": f"0x{self.symbols['owner_end']:08X}",
                                    "mode": "thumb"}]).encode()
        return self.rom[:self.symbols["owner_end"] - BASE]

    def make_proof(self):
        """The default path's stack-argument proof, as match.py's call-free retry makes it."""
        return match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True,
                                     bios_wrappers=True, dead_registers=True)

    def run_walk(self, body, narrow=True):
        return lambda proof: match.verify_leaf_instructions(body, BASE, True, {}, buffer_proof=proof,
                                                            incoming_narrow_reads=narrow)

    def default_branch(self, body, calls=None, error=None):
        """match.py's call-free plain branch: the plain walk, then this rule's retry on its trigger or the
        plain refusal (the stack-index retry raises every refusal that is not one of its own triggers)."""
        calls = {} if calls is None else calls
        error = r12_join.plain_refusal(body, BASE, self.rom, None) if error is None else error
        if error is None:
            return None
        if r12_join.triggered(error, body, BASE, calls) is None:
            raise error
        _, proof = r12_join.retry(error, self.run_walk(body), self.make_proof, body, BASE, calls, self.rom, None)
        return proof

    def walked(self, body):
        """A watched stack-argument walk of `body` without the retry (as the data-buffer proof walks)."""
        proof = r12_join.watched(self.make_proof(), BASE)
        self.run_walk(body)(proof)
        return proof

    def returns(self):
        """The owner's return, `bx r1` (or `pop {r4, pc}`)."""
        return self.symbols["exit"]

    def assert_plain_refusal_stands(self, body, text=None):
        error = r12_join.plain_refusal(body, BASE, self.rom, None)
        self.assertIs(type(error), ValueError)
        if text is not None:
            self.assertEqual(str(error), text)
        with self.assertRaises(ValueError) as raised:
            self.default_branch(body, error=error)
        self.assertIs(raised.exception, error)
        return error

    # The plain walk's refusals -------------------------------------------------------------------

    def test_the_plain_walk_refuses_at_the_join_or_the_return_by_walk_order(self):
        for order, text in ORDERS.items():
            with self.subTest(order=order):
                body = self.build(shape(order=order))
                proof = match.BufferCallProof(self.rom, None, loop_replay=True, bios_wrappers=True)
                with self.assertRaises(ValueError) as raised:
                    match.verify_leaf_instructions(body, BASE, True, {}, buffer_proof=proof,
                                                   incoming_narrow_reads=True, return_scratch=scratch.ReturnScratch())
                error = raised.exception
                self.assertIs(type(error), ValueError)
                self.assertEqual(str(error), text)
                self.assertEqual(r12_join.triggered(error, body, BASE, {}), order)
                if order == "join":
                    successor, previous, incoming = getattr(error, r12_join.JOIN)
                    self.assertEqual(successor, self.symbols["join"])
                    self.assertEqual(sorted([previous, incoming]), [(), ((R12, -16),)])

    # Admitted ----------------------------------------------------------------------------------

    def test_the_retry_admits_records_prints_and_binds_in_either_order(self):
        for order, text in ORDERS.items():
            with self.subTest(order=order):
                body = self.build(shape(order=order))
                proof = self.default_branch(body)
                site, join = self.returns(), self.symbols["join"]
                self.assertEqual(proof.r12_join_retry, {
                    "policy": r12_join.NAME, "address": BASE, "trigger": text, "joins": [join], "offset": -16,
                    "returns": [site]})
                self.assertEqual(r12_exit.sites(proof), [(site, -16)])
                self.assertTrue(proof.buffer_evidence())
                line = (f"* buffer r12 exit join: `default-r12-exit-join-retry-v1` after `{text}`: "
                        "a call-free body whose plain walk refused only because r12 (ip) holds an own-frame address "
                        "on the paths through the joins below and not on the others; r12 is dead from each join to "
                        "the returns below (no read, no call), the plain walk admits with only r12 allowed to die at "
                        "those returns, and the stack-argument walk carries it there as a tracked alias; "
                        f"joins 0x{join:08X}; r12 entry_SP-16; returns 0x{site:08X}")
                self.assertEqual([item for item in proof.loop_replay_lines() if item.startswith(r12_join.FIELD)],
                                 [line])
                bound = proof.fingerprint()
                proof.r12_join_retry = dict(proof.r12_join_retry, offset=-12)
                self.assertNotEqual(proof.fingerprint(), bound)
                proof.r12_join_retry = None
                self.assertNotEqual(proof.fingerprint(), bound)
                self.assertFalse(proof.buffer_evidence())
                self.assertEqual([item for item in proof.loop_replay_lines()
                                  if item.startswith(r12_join.FIELD)], [])

    def test_a_pop_pc_return_is_admitted_too(self):
        body = self.build(shape(epilogue="add sp, #8\npop {r4, pc}"))
        proof = self.default_branch(body)
        self.assertEqual(proof.r12_join_retry["returns"], [self.returns()])
        self.assertEqual(r12_exit.sites(proof), [(self.returns(), -16)])

    def test_the_plain_re_run_is_match_pys_plain_walk(self):
        """The plain root walk of match.py's call-free branch: a version-1 proof without a function map, the
        incoming narrow reads, a DMA fill recorder under the root's premises and an R2/R3 ledger."""
        import dma_fill_profile as dma_fill
        body = self.build(shape())
        seen = {}

        def spy(data, address, thumb, calls, **options):
            seen.update(data=data, address=address, thumb=thumb, calls=calls, **options)
            raise ValueError("spy")
        import dma_fill_premise
        with patch.object(match, "verify_leaf_instructions", spy), \
                patch.object(dma_fill_premise, "snapshot", lambda root: b"premises of " + root.encode()):
            self.assertEqual(str(r12_join.plain_refusal(body, BASE, self.rom, "root")), "spy")
        self.assertEqual(sorted(seen), ["address", "buffer_proof", "calls", "data", "dma_fills",
                                        "incoming_narrow_reads", "return_scratch", "thumb"])
        self.assertEqual((seen["data"], seen["address"], seen["thumb"], seen["calls"], seen["incoming_narrow_reads"]),
                         (body, BASE, True, {}, True))
        proof = seen["buffer_proof"]
        self.assertIs(type(proof), match.BufferCallProof)
        self.assertEqual((proof.stack_arguments, proof.loop_replay, proof.bios_summaries is not None),
                         (False, True, True))
        self.assertIs(type(seen["dma_fills"]), dma_fill.Fills)
        self.assertEqual((seen["dma_fills"].rom, seen["dma_fills"].premises), (self.rom, b"premises of root"))
        # Without a decomp root (a direct walk), no reviewed premises.
        with patch.object(match, "verify_leaf_instructions", spy):
            r12_join.plain_refusal(body, BASE, self.rom, None)
        self.assertIsNone(seen["dma_fills"].premises)
        self.assertIs(type(seen["return_scratch"]), scratch.ReturnScratch)

    def test_called_lists_only_the_bl_sites(self):
        from capstone import Cs, CS_ARCH_ARM, CS_MODE_THUMB
        body = self.build(shape(after="call:\nbl owner\n"))
        decoder = Cs(CS_ARCH_ARM, CS_MODE_THUMB)
        decoder.detail = True
        # The body has beq, bne, b and one bl.
        self.assertEqual(r12_join.called(list(decoder.disasm(body, BASE))), {self.symbols["call"]: BASE})

    def test_the_watch_records_only_the_roots_one_sided_r12_joins(self):
        def state(*aliases):
            return (frozenset(), (), tuple(sorted(aliases)))
        watch = r12_join.Watch(BASE)
        one, other = BASE + 2, BASE + 4
        # A straight line re-propagated: one predecessor, never a join, whatever the states.
        watch.observe(BASE, one, BASE + 8, None, state())
        watch.observe(BASE, one, BASE + 8, state(), state((R12, -16)))
        self.assertEqual(watch.joins, set())
        watch.observe(BASE + 0x100, other, BASE + 8, state(), state((R12, -16)))   # another function's walk
        watch.observe(BASE, other, BASE + 8, None, state((R12, -16)))              # the first state there
        watch.observe(BASE, other, BASE + 8, state((R12, -16)), state((R12, -16)))  # both sides
        watch.observe(BASE, other, BASE + 8, state((R12, -12)), state((R12, -16)))  # both sides, two offsets
        watch.observe(BASE, other, BASE + 8, state(), state((R3, -16)))            # another register
        self.assertEqual(watch.joins, set())
        watch.observe(BASE, other, BASE + 8, state((R12, -16)), state())
        watch.observe(BASE, one, BASE + 10, None, state((R3, -8)))
        watch.observe(BASE, other, BASE + 10, state((R3, -8)), state((R3, -8), (R12, -20)))
        watch.observe(BASE, other, BASE + 10, state((R3, -8)), state((R12, -20)))
        self.assertEqual(watch.joins, {(BASE + 8, -16, frozenset()), (BASE + 10, -20, frozenset()),
                                       (BASE + 10, -20, frozenset({R3}))})

    def test_the_watch_changes_nothing_in_the_walk(self):
        for order in ORDERS:
            with self.subTest(order=order):
                body = self.build(shape(order=order))
                bare, watched = self.make_proof(), r12_join.watched(self.make_proof(), BASE)
                listing = lambda instructions: [(item.address, bytes(item.bytes)) for item in instructions]
                self.assertEqual(listing(self.run_walk(body)(bare)), listing(self.run_walk(body)(watched)))
                self.assertEqual(bare.fingerprint(), watched.fingerprint())
                self.assertEqual(bare.loop_replay_lines(), watched.loop_replay_lines())
                self.assertEqual(watched.r12_join_watch.joins, {(self.symbols["join"], -16, frozenset())})

    def test_rederive_gives_the_issuance_record(self):
        for order in ORDERS:
            with self.subTest(order=order):
                body = self.build(shape(order=order))
                issued = self.default_branch(body)
                fresh = self.walked(body)
                self.assertFalse(fresh.buffer_evidence())
                self.assertTrue(r12_join.rederive(fresh, body, BASE, self.rom, {}, None))
                self.assertEqual(fresh.r12_join_retry, issued.r12_join_retry)
                self.assertEqual(fresh.loop_replay_lines(), issued.loop_replay_lines())
                self.assertEqual(fresh.fingerprint(), issued.fingerprint())

    def test_rederive_leaves_other_walks_alone(self):
        body = self.build(shape())
        proof = self.walked(body)
        self.assertFalse(r12_join.rederive(proof, body, BASE, self.rom, {BASE + 4: BASE + 0x100}, None))
        unwatched = self.make_proof()
        self.run_walk(body)(unwatched)
        self.assertFalse(r12_join.rederive(unwatched, body, BASE, self.rom, {}, None))
        with patch.object(r12_join.POLICY, "enabled", False):
            self.assertFalse(r12_join.rederive(proof, body, BASE, self.rom, {}, None))
        proof.stack_index_retry = {"policy": "another record"}
        self.assertFalse(r12_join.rederive(proof, body, BASE, self.rom, {}, None))
        version1 = r12_join.watched(match.BufferCallProof(self.rom, self.mapping, loop_replay=True,
                                                          bios_wrappers=True), BASE)
        self.assertFalse(r12_join.rederive(version1, body, BASE, self.rom, {}, None))
        for proof in (unwatched, version1):
            self.assertIsNone(proof.r12_join_retry)
        # IP on every path: the plain walk refuses at the return, the walk sees no one-sided join.
        everywhere = self.build(shape(entry="mov ip, sp\n"))
        proof = self.walked(everywhere)
        self.assertFalse(r12_join.rederive(proof, everywhere, BASE, self.rom, {}, None))
        # No IP at all: the plain walk admits.
        plain = self.build(shape(hoist="movs r1, #0", copy="mov r2, sp"))
        self.assertIsNone(r12_join.plain_refusal(plain, BASE, self.rom, None))
        proof = self.walked(plain)
        self.assertFalse(r12_join.rederive(proof, plain, BASE, self.rom, {}, None))
        self.assertIsNone(proof.r12_join_retry)

    def test_a_write_of_ip_after_the_join_ends_its_life(self):
        # IP is overwritten after the join: the plain walk's own discharge admits it.
        for order in ORDERS:
            with self.subTest(order=order):
                body = self.build(shape(after="movs r3, #0\nmov ip, r3\n", order=order))
                self.assertIsNone(r12_join.plain_refusal(body, BASE, self.rom, None))

    # Trigger misses and shapes that are not this rule's: the plain refusal stands unchanged ------

    def test_ip_read_after_the_join_keeps_the_plain_refusal(self):
        for order in ORDERS:
            for after in ("mov r0, ip\n", "mov r3, ip\nldrh r0, [r3]\n"):
                with self.subTest(order=order, after=after):
                    self.assert_plain_refusal_stands(self.build(shape(after=after, order=order)), ORDERS[order])

    def test_ip_escaping_to_memory_keeps_the_plain_refusal(self):
        for order in ORDERS:
            with self.subTest(order=order):
                self.assert_plain_refusal_stands(self.build(shape(entry="adds r4, r0, #0\n",
                                                                  after="mov r3, ip\nstr r3, [r4]\n", order=order)))

    def test_another_register_alone_keeps_the_plain_refusal(self):
        for order in ORDERS:
            with self.subTest(order=order):
                self.assert_plain_refusal_stands(self.build(shape(hoist="mov r3, sp", copy="adds r2, r3, #0",
                                                                  order=order)))

    def test_another_register_used_after_the_join_keeps_the_plain_refusal(self):
        # R3 differs at the join and is read after it: the plain walk could not discharge it either.
        for order in ORDERS:
            with self.subTest(order=order):
                self.assert_plain_refusal_stands(self.build(shape(hoist="mov ip, sp\nmov r3, sp",
                                                                  after="ldrh r0, [r3]\nmovs r3, #0\n", order=order)),
                                                 ORDERS[order])

    def test_another_register_overwritten_after_the_join_is_the_plain_discharge(self):
        for order, text in ORDERS.items():
            with self.subTest(order=order):
                body = self.build(shape(hoist="mov ip, sp\nmov r3, sp", after="movs r3, #0\n", order=order))
                self.assertEqual(str(r12_join.plain_refusal(body, BASE, self.rom, None)), text)
                proof = self.default_branch(body)
                self.assertEqual((proof.r12_join_retry["joins"], proof.r12_join_retry["offset"]),
                                 ([self.symbols["join"]], -16))
                self.assertEqual(proof.r12_join_watch.joins, {(self.symbols["join"], -16, frozenset({R3}))})

    def test_ip_with_another_register_keeps_the_plain_refusal(self):
        for order in ORDERS:
            with self.subTest(order=order):
                self.assert_plain_refusal_stands(self.build(shape(hoist="mov ip, sp\nmov r3, sp", order=order)))

    def test_a_loop_after_the_join_that_never_reads_ip_is_dead_and_one_that_does_keeps_the_refusal(self):
        # Liveness (match.stack_alias_overwritten_before_use): no pass of the first loop observes IP, so the
        # retry admits it; the second copies IP on each pass, so the plain refusal stands.
        for order, text in ORDERS.items():
            with self.subTest(order=order):
                body = self.build(shape(after="again:\nsubs r0, #1\nbne again\n", order=order))
                found = self.default_branch(body).r12_join_retry
                self.assertEqual((found["trigger"], found["joins"], found["returns"]),
                                 (text, [self.symbols["join"]], [self.returns()]))
                self.assert_plain_refusal_stands(self.build(shape(after="again:\nmov r3, ip\nsubs r0, #1\n"
                                                                        "bne again\nmovs r3, #0\n", order=order)),
                                                 text)

    def test_ip_on_every_path_keeps_the_return_refusal(self):
        # IP holds the address on every path: no join, the plain walk refuses at the return.
        for order in ORDERS:
            with self.subTest(order=order):
                self.assert_plain_refusal_stands(self.build(shape(entry="mov ip, sp\n", order=order)),
                                                 RETURN_TRIGGER)

    def test_the_policy_switch_restores_the_plain_refusal(self):
        for order, text in ORDERS.items():
            with self.subTest(order=order), patch.object(r12_join.POLICY, "enabled", False):
                self.assert_plain_refusal_stands(self.build(shape(order=order)), text)

    # Trigger conditions one by one, on a synthetic refusal of the admitted body -----------------

    def refusal(self, previous, incoming, join=None):
        return r12_join.join_refusal(self.symbols["join"] if join is None else join, previous, incoming)

    def test_the_trigger_needs_one_of_the_two_carried_refusals(self):
        body = self.build(shape())
        self.assertEqual(r12_join.triggered(self.refusal({}, {R12: -16}), body, BASE, {}), "join")
        self.assertEqual(r12_join.triggered(self.refusal({R12: -16}, {}), body, BASE, {}), "join")
        self.assertEqual(r12_join.triggered(ValueError(RETURN_TRIGGER), body, BASE, {}), "return")
        self.assertIsNone(r12_join.triggered(ValueError(TRIGGER), body, BASE, {}))
        carried = getattr(self.refusal({}, {R12: -16}), r12_join.JOIN)
        for kind, text in ((ValueError, "unsupported stack-alias use or escape"),
                           (type("Refusal", (ValueError,), {}), TRIGGER),
                           (type("Refusal", (ValueError,), {}), RETURN_TRIGGER),
                           (ValueError, scratch.ESCAPE),
                           (ValueError, f"{scratch.ESCAPE}: r12 at a walked callee's return")):
            with self.subTest(kind=kind.__name__, text=text):
                error = kind(text)
                setattr(error, r12_join.JOIN, carried)
                self.assertIsNone(r12_join.triggered(error, body, BASE, {}))
        self.assertIsNone(r12_join.triggered(None, body, BASE, {}))

    def test_the_trigger_needs_a_call_free_body(self):
        body = self.build(shape())
        for error in (self.refusal({}, {R12: -16}), ValueError(RETURN_TRIGGER)):
            self.assertIsNone(r12_join.triggered(error, body, BASE, {BASE + 4: BASE + 0x100}))

    def test_the_join_trigger_needs_r12_on_one_side_below_the_entry_sp_and_alone(self):
        body = self.build(shape())
        for previous, incoming in (({R12: -12}, {R12: -16}), ({}, {R12: 0}), ({}, {R12: 4}),
                                   ({}, {R12: ("pointer", -16)}), ({}, {R3: -16}),
                                   ({}, {R12: -16, R3: -16}), ({R3: -8}, {R12: -16, R3: -4})):
            with self.subTest(previous=previous, incoming=incoming):
                self.assertIsNone(r12_join.triggered(self.refusal(previous, incoming), body, BASE, {}))
        # A register that agrees on both sides does not count as differing, and one written (`movs r0, #0`)
        # after the join before any use is the plain walk's own discharge.
        self.assertEqual(r12_join.triggered(self.refusal({R3: -8}, {R12: -16, R3: -8}), body, BASE, {}), "join")
        self.assertEqual(r12_join.triggered(self.refusal({}, {R12: -16, match.ARM_REG_R0: -16}), body, BASE, {}),
                         "join")

    def test_the_join_trigger_needs_r12_dead_to_every_exit(self):
        for after in ("mov r0, ip\n", "swi #6\n", "bl owner\n", "again:\nmov r3, ip\nsubs r0, #1\nbne again\n"):
            with self.subTest(after=after):
                body = self.build(shape(after=after))
                self.assertIsNone(r12_join.triggered(self.refusal({}, {R12: -16}), body, BASE, {}))
        # An exit through IP itself reads it.
        body = self.build(shape(epilogue="add sp, #8\npop {r4}\npop {r1}\nbx ip"))
        self.assertIsNone(r12_join.triggered(self.refusal({}, {R12: -16}), body, BASE, {}))

    # The retried walk's checks ---------------------------------------------------------------------

    def test_the_record_checks_the_retried_walk(self):
        body = self.build(shape())
        site, join = self.returns(), self.symbols["join"]
        self.assertEqual(r12_join.record(Stub({(site, -16)}, {(join, -16)}), body, BASE, TRIGGER, self.rom,
                                         None)["returns"], [site])
        for stub, reason in ((Stub({(site, -16)}, {(join, -16)}, evidence=True), "other buffer evidence"),
                             (Stub((), {(join, -16)}), "leaves no own-frame address"),
                             (Stub({(site, -12)}, {(join, -16)}), "more than one frame address"),
                             (Stub({(site, -16)}, {(join, -16), (join, -12)}), "more than one frame address"),
                             (Stub({(site, 4)}, {(join, 4)}), "no own-frame address below"),
                             (Stub({(site, -16), (BASE, -16)}, {(join, -16)}), "not reached from a join"),
                             (Stub({(BASE, -16)}, {(join, -16)}), "not dead from a join"),
                             (Stub({(site, -16)}, {(join, -16), (self.symbols["loop"], -16)}),
                              "not dead from a join"),
                             (Stub({(site, -16)}, {(join, -16)}, address=BASE + 2), "no watch of its own"),
                             (Stub({(site, -16)}, {(join, -16, frozenset({R3}))}), "another register's alias")):
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                r12_join.record(stub, body, BASE, TRIGGER, self.rom, None)
        with self.assertRaises(r12_join.Unrelated):
            r12_join.record(Stub({(site, -16)}, ()), body, BASE, TRIGGER, self.rom, None)
        # R0 is written (`movs r0, #0`) after the join before any use: the plain walk's own discharge.
        self.assertEqual(r12_join.record(Stub({(site, -16)}, {(join, -16, frozenset({match.ARM_REG_R0}))}), body,
                                         BASE, TRIGGER, self.rom, None)["joins"], [join])
        unwatched = Stub({(site, -16)}, {(join, -16)})
        unwatched.r12_join_watch = None
        with self.assertRaisesRegex(ValueError, "no watch of its own"):
            r12_join.record(unwatched, body, BASE, TRIGGER, self.rom, None)

    def test_a_refused_retry_names_the_plain_refusal_first(self):
        # A proof without the r12 ledger refuses at the root's return.
        unstated = lambda: type("Profile", (match.BufferCallProof,), {})(self.rom, self.mapping, stack_arguments=True)
        body = self.build(shape(order="join"))
        error = r12_join.plain_refusal(body, BASE, self.rom, None)
        with self.assertRaisesRegex(ValueError, f"^{TRIGGER}; default r12 exit join retry: .*does not state"):
            r12_join.retry(error, self.run_walk(body, narrow=False), unstated, body, BASE, {}, self.rom, None)
        # The return-triggered walk refuses at the return before it reaches the join: the shape is not
        # established, so the plain refusal stands as it is.
        body = self.build(shape(order="return"))
        error = r12_join.plain_refusal(body, BASE, self.rom, None)
        with self.assertRaises(ValueError) as raised:
            r12_join.retry(error, self.run_walk(body, narrow=False), unstated, body, BASE, {}, self.rom, None)
        self.assertIs(raised.exception, error)

    def test_the_retry_needs_a_fresh_stack_argument_proof(self):
        body = self.build(shape())
        error = r12_join.plain_refusal(body, BASE, self.rom, None)
        version1 = lambda: match.BufferCallProof(self.rom, self.mapping, loop_replay=True, bios_wrappers=True)

        def used():
            proof = self.make_proof()
            proof.r12_join_retry = {"policy": "earlier"}
            return proof
        for make in (version1, used, lambda: self.walked(body)):
            with self.assertRaisesRegex(ValueError, "requires a fresh stack-argument buffer proof"):
                r12_join.retry(error, self.run_walk(body), make, body, BASE, {}, self.rom, None)

    def test_a_miss_raises_the_plain_refusal_itself(self):
        # Not a trigger: raised as it is, even for a body the retry would admit.
        body = self.build(shape())
        error = ValueError("unsupported stack-alias use or escape")
        with self.assertRaises(ValueError) as raised:
            r12_join.retry(error, self.run_walk(body), self.make_proof, body, BASE, {}, self.rom, None)
        self.assertIs(raised.exception, error)
        for order in ORDERS:
            with self.subTest(order=order):
                body = self.build(shape(after="mov r0, ip\n", order=order))
                error = r12_join.plain_refusal(body, BASE, self.rom, None)
                with self.assertRaises(ValueError) as raised:
                    r12_join.retry(error, self.run_walk(body), self.make_proof, body, BASE, {}, self.rom, None)
                self.assertIs(raised.exception, error)

    # Condition 6: the rest of the body under the plain walk modulo R12 ------------------------------

    def modulo(self, returns=None, offset=-16, address=BASE):
        return r12_join.Modulo(address, {"policy": r12_join.NAME, "joins": [self.symbols["join"]], "offset": offset,
                                         "returns": [self.returns()] if returns is None else returns})

    def test_the_modulo_lets_r12_alone_die_at_the_records_returns(self):
        join, site, other = BASE + 8, BASE + 20, BASE + 22
        modulo = r12_join.Modulo(BASE, {"joins": [join], "offset": -16, "returns": [site, other]})
        exits = frozenset({site, other})
        # Any merge point: the plain walk re-checks a discharge at every instruction after the join.
        for successor in (join, join + 2, BASE + 2):
            self.assertEqual(modulo.exit_sites(BASE, successor, R12, ({}, {R12: -16})), exits)
        self.assertEqual(modulo.exit_sites(BASE, join, R12, ({R12: -16}, {R3: -8})), exits)
        for args in ((BASE + 2, join, R12, ({}, {R12: -16})),             # another function's walk
                     (BASE, join, R3, ({}, {R3: -16})),                   # another register
                     (BASE, join, match.ARM_REG_R0, ({}, {R12: -16})),
                     (BASE, join, R12, ({R12: -12}, {R12: -16})),         # another offset on one side
                     (BASE, join, R12, ({}, {R12: -12})),
                     (BASE, join, R12, ({}, {R12: -16.0})),               # equal, but not an exact offset
                     (BASE, join, R12, ({}, {R12: ("pointer", -16)}))):
            with self.subTest(args=args):
                self.assertEqual(modulo.exit_sites(*args), frozenset())
        aliases = {R12: -16, R3: -8}
        for at in (site, other):
            self.assertIs(modulo.states(BASE, at, aliases), True)
        for args in ((BASE + 2, site, aliases), (BASE, other + 2, aliases), (BASE, join, aliases),
                     (BASE, site, {R12: -12, R3: -8}), (BASE, site, {R12: -16.0}), (BASE, site, {R3: -8})):
            with self.subTest(args=args):
                self.assertIs(modulo.states(*args), False)

    def test_the_plain_walk_modulo_r12_changes_only_r12_at_the_records_returns(self):
        for order, text in ORDERS.items():
            with self.subTest(order=order):
                body = self.build(shape(order=order))
                self.assertEqual(str(r12_join.plain_refusal(body, BASE, self.rom, None)), text)
                self.assertIsNone(r12_join.plain_refusal(body, BASE, self.rom, None, self.modulo()))
                # Only the record's returns, offset and function: the walk refuses as it would without it.
                for modulo in (self.modulo(returns=[]), self.modulo(returns=[self.returns() + 2]),
                               self.modulo(offset=-12), self.modulo(address=BASE + 2)):
                    with self.subTest(returns=sorted(modulo.returns), offset=modulo.offset, address=modulo.address):
                        self.assertEqual(str(r12_join.plain_refusal(body, BASE, self.rom, None, modulo)), text)
        # R12 read after the join: no exit makes a read dead.
        body = self.build(shape(after="mov r0, ip\n", order="join"))
        self.assertEqual(str(r12_join.plain_refusal(body, BASE, self.rom, None, self.modulo())), TRIGGER)

    def test_the_modulo_is_only_on_the_default_plain_thumb_walk(self):
        body = self.build(shape())
        plain = lambda: match.BufferCallProof(self.rom, None, loop_replay=True, bios_wrappers=True)
        lookalike = type("Modulo", (), {"exit_sites": r12_join.Modulo.exit_sites,
                                        "states": r12_join.Modulo.states})
        subclass = type("Profile", (match.BufferCallProof,), {})
        for name, make, modulo, thumb in (
                ("stack-argument proof", self.make_proof, self.modulo(), True),
                ("proof subclass", lambda: subclass(self.rom, None), self.modulo(), True),
                ("not a Modulo", plain, lookalike(), True),
                ("ARM walk", plain, self.modulo(), False)):
            with self.subTest(name=name):
                proof = make()
                proof.r12_modulo = modulo
                with self.assertRaisesRegex(ValueError, "^the plain walk modulo r12 is only the default path's "
                                                        "plain Thumb walk$"):
                    match.verify_leaf_instructions(body, BASE, thumb, {}, buffer_proof=proof)
        proof = plain()
        proof.r12_modulo = self.modulo()
        match.verify_leaf_instructions(body, BASE, True, {}, buffer_proof=proof)

    def test_the_plain_re_run_carries_the_modulo_on_its_proof(self):
        body = self.build(shape())
        seen = []

        def spy(data, address, thumb, calls, **options):
            seen.append(options["buffer_proof"].r12_modulo)
            raise ValueError("spy")
        modulo = self.modulo()
        with patch.object(match, "verify_leaf_instructions", spy):
            r12_join.plain_refusal(body, BASE, self.rom, None)
            r12_join.plain_refusal(body, BASE, self.rom, None, modulo)
        self.assertEqual(seen, [None, modulo])

    def test_the_record_needs_the_plain_walk_modulo_r12(self):
        # Case (a): r3 holds a frame address on one side of a second join and is stored through.
        body = self.build(shape(after=DIAMOND + "strh r0, [r3]\nmovs r3, #0\n"))
        stub = Stub({(self.returns(), -16)}, {(self.symbols["join"], -16)})
        with self.assertRaisesRegex(ValueError, f"^the plain walk modulo r12 refuses: {TRIGGER}$"):
            r12_join.record(stub, body, BASE, TRIGGER, self.rom, None)
        # The same record on the rule's own shape is admitted; the walk takes the decomp root (its DMA premises).
        body = self.build(shape())
        stub = Stub({(self.returns(), -16)}, {(self.symbols["join"], -16)})
        seen, real = [], r12_join.plain_refusal

        def spy(data, address, rom, root, modulo=None):
            seen.append((root, modulo is not None and (modulo.address, sorted(modulo.returns), modulo.offset)))
            return real(data, address, rom, None, modulo)
        with patch.object(r12_join, "plain_refusal", spy):
            self.assertEqual(r12_join.record(stub, body, BASE, TRIGGER, self.rom, "root")["offset"], -16)
        self.assertEqual(seen, [("root", (BASE, [self.returns()], -16))])

    def test_a_later_join_the_plain_walk_refuses_keeps_its_refusal(self):
        """Cases (a), (b) and (c): a second join, after the R12 one, where r3 differs and is
        used.  The plain walk refuses that join without the IP hoist; the stack-argument walk merges it
        (possible aliases, a split join) and admitted the hoisted body before condition 6."""
        for name, after in SECOND.items():
            for order, text in ORDERS.items():
                with self.subTest(case=name, order=order):
                    control = self.build(shape(after=after, hoist="movs r1, #0", copy="mov r2, sp", order=order))
                    self.assertEqual(str(r12_join.plain_refusal(control, BASE, self.rom, None)), TRIGGER)
                    body = self.build(shape(after=after, order=order))
                    self.walked(body)                 # the stack-argument walk alone admits it
                    error = r12_join.plain_refusal(body, BASE, self.rom, None)
                    if order == "return" and name != "two offsets":
                        # The walk reaches the second join before the return: not this rule's trigger.
                        self.assert_plain_refusal_stands(body, TRIGGER)
                        continue
                    self.assertEqual(r12_join.triggered(error, body, BASE, {}), order)
                    with self.assertRaises(ValueError) as raised:
                        self.default_branch(body, error=error)
                    self.assertEqual(str(raised.exception), f"{text}; default r12 exit join retry: the plain walk "
                                                            f"modulo r12 refuses: {TRIGGER}")

    def test_a_later_refusal_at_no_join_keeps_its_refusal(self):
        # A frame address spilled to a local word: the stack-argument walk tracks the word, the plain walk
        # refuses the spill (the refusal the walk would have met after the R12 one).
        for after in SPILLS:
            for order in ORDERS:
                with self.subTest(after=after, order=order):
                    control = self.build(shape(after=after, hoist="movs r1, #0", copy="mov r2, sp", order=order))
                    self.assertEqual(str(r12_join.plain_refusal(control, BASE, self.rom, None)), ESCAPE)
                    body = self.build(shape(after=after, order=order))
                    self.walked(body)
                    if order == "return":
                        # The walk reaches the spill before the return: not this rule's trigger.
                        self.assert_plain_refusal_stands(body, ESCAPE)
                        continue
                    with self.assertRaises(ValueError) as raised:
                        self.default_branch(body)
                    self.assertEqual(str(raised.exception), f"{TRIGGER}; default r12 exit join retry: the plain walk "
                                                            f"modulo r12 refuses: {ESCAPE}")

    def test_a_later_join_the_plain_walk_discharges_is_admitted(self):
        # A second join where another register differs and is overwritten before use: the plain walk's own
        # discharge, so the plain walk modulo R12 admits and so does the retry.
        for after in (DIAMOND + "movs r3, #0\n", "cmp r4, #1\nbne skip\nadd r2, sp, #4\nskip:\nmovs r2, #0\n"):
            for order, text in ORDERS.items():
                with self.subTest(after=after, order=order):
                    control = self.build(shape(after=after, hoist="movs r1, #0", copy="mov r2, sp", order=order))
                    self.assertIsNone(r12_join.plain_refusal(control, BASE, self.rom, None))
                    body = self.build(shape(after=after, order=order))
                    found = self.default_branch(body).r12_join_retry
                    self.assertEqual((found["trigger"], found["joins"], found["returns"]),
                                     (text, [self.symbols["join"]], [self.returns()]))


DIAMOND = "cmp r4, #1\nbne skip\nadd r3, sp, #4\nskip:\n"
# Cases (a), (b) and (c), each followed by shape()'s `movs r0, #0`.
SECOND = {"store": DIAMOND + "strh r0, [r3]\nmovs r3, #0\n",
          "load": DIAMOND + "ldrh r0, [r3]\nmovs r3, #0\n",
          "two offsets": "cmp r4, #1\nbne other\nadd r3, sp, #4\nb skip\nother:\nmov r3, sp\nskip:\nstrh r0, [r3]\n"
                         "movs r3, #0\n"}
SPILLS = ("add r3, sp, #0\nstr r3, [sp, #4]\nmovs r3, #0\n",
          "add r3, sp, #0\nstr r3, [sp, #4]\nldr r3, [sp, #4]\nstrh r0, [r3]\nmovs r3, #0\n")
ESCAPE = "unsupported stack-alias use or escape"


# The 0x081465E8 shape from natural C: agbcc hoists the local's base into IP before the loop, which an
# empty range skips, and never rewrites it.  The single-term spelling `(rgb[0] << 0)` also leaves the
# base in R2 at the join: that stays refused (two registers differ).
HEAD = ("typedef unsigned short u16;\ntypedef signed short s16;\ntypedef unsigned char u8;\n"
        "typedef signed char s8;\n"
        "typedef struct { u16 color; s16 step[3]; s8 delta[3]; u8 unknown_0B; } Fade;\n")
LOOP = """    for (index = first; index <= last; index++) {
        s16 rgb[3];
        s8 amount;
        s8 direction;

        rgb[0] = (PALETTE[index] >> 0) & 0x1F;
        amount = FADES[index].delta[0];
        direction = 1;
        if (amount < 0) {
            amount = -amount;
            direction = -1;
        }
        FADES[index].step[0] -= amount;
        while (FADES[index].step[0] < 0) {
            rgb[0] += direction;
            FADES[index].step[0] += duration;
        }
        PALETTE[index] = (rgb[0] << 0) | (rgb[0] << 10);
    }
    timer[0]--;
}
"""
DATA_C = (HEAD + "extern u16 data_02000000[];\nextern Fade data_02000100[];\n"
          "void func_08000200(u16 *timer, u16 first, u16 last, u8 duration)\n{\n    u16 index;\n\n" +
          LOOP.replace("PALETTE", "data_02000000").replace("FADES", "data_02000100"))
DATA_OBJECTS = {"data_02000000": "0x02000000", "data_02000100": "0x02000100"}
TWO_REGISTERS_C = DATA_C.replace(" | (rgb[0] << 10);", ";")
PLAIN_C = (HEAD + "struct Anim { u16 timer; u16 first; u16 last; u16 duration; u16 *palette; Fade *fades; };\n"
           "void func_08000200(struct Anim *anim)\n{\n    u16 index;\n    u16 *palette = anim->palette;\n"
           "    Fade *fades = anim->fades;\n    u16 first = anim->first;\n    u16 last = anim->last;\n"
           "    u8 duration = anim->duration;\n    u16 *timer = &anim->timer;\n\n" +
           LOOP.replace("PALETTE", "palette").replace("FADES", "fades"))

try:
    from test_data_buffer_calls import A, build as data_buffer_tree, run as run_match, tools_present
    import match_evidence
except ImportError:            # pragma: no cover - the sibling fixtures are part of the suite
    tools_present = lambda: False


def plain_tree(root, source):
    """A tree for a call-free caller with no relocations at 0x08000200 (no link step)."""
    root = Path(root)
    for name in ("src", "include", "config", "symbols", "build"):
        (root / name).mkdir(parents=True, exist_ok=True)
    (root / "src/08000200.c").write_text(source)
    (root / "include/types.h").write_text("/* fixture */\n")
    (root / "config/data_symbols.json").write_bytes(b"{}")
    args = argparse.Namespace(cc=match.DEFAULT_CC, cpp=match.DEFAULT_CPP, assembler=match.DEFAULT_AS,
                              objcopy=match.DEFAULT_OBJCOPY, linker=match.DEFAULT_LD, flags=match.DEFAULT_FLAGS)
    runner = match.Runner(match.DEFAULT_CC, root=root, wsl_path=match.DEFAULT_WSL_PATH, timeout=120)
    with runner.workspace() as workspace:
        obj, text, _ = match.compile_object(runner, workspace, args, root, A, "src/08000200.c")
        code = match.function_bytes(obj, text, "func_08000200", A, True)
    rom = bytearray(0x1000)
    rom[A - BASE:A - BASE + len(code)] = code
    (root / "config/functions.json").write_bytes(json.dumps(
        [{"rom": f"0x{A:08X}", "end": f"0x{A + len(code):08X}", "mode": "thumb"}]).encode())
    (root / "symbols/functions.txt").write_text(f"{A:08X} {A + len(code):08X} {len(code)} 0 return\n")
    (root / "baserom.bin").write_bytes(bytes(rom))
    return root


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class SubprocessTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch_dir = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch_dir.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="r12_join_sub_", dir=scratch_dir)
        cls.base = Path(cls.temporary.name)

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def replays(self, text, root):
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            return match_evidence.report_matches(text, root, A)

    def check_issued(self, root, schema):
        code, output, text = run_match(root)
        self.assertEqual(code, 0, output[-2000:])
        self.assertIn(f"* verification: `{schema}`", text)
        self.assertIn("* control flow: closed leaf CFG\n", text)
        joins = [line for line in text.splitlines() if line.startswith(r12_join.FIELD + ":")]
        exits = [line for line in text.splitlines() if line.startswith(r12_exit.FIELD + ":")]
        self.assertEqual((len(joins), len(exits)), (1, 1), text)
        self.assertRegex(joins[0], rf"^\* buffer r12 exit join: `{r12_join.NAME}` after "
                                   rf"`({re.escape(TRIGGER)}|{re.escape(RETURN_TRIGGER)})`: .*; joins 0x[0-9A-F]{{8}}"
                                   rf"(, 0x[0-9A-F]{{8}})*; r12 entry_SP-\d+; returns 0x[0-9A-F]{{8}}$")
        self.assertRegex(exits[0], rf"^\* buffer exit scratch r12: `{r12_exit.SCHEMA}` .*; `0x[0-9A-F]{{8}} r12 -\d+`$")
        self.assertTrue(self.replays(text, root))
        # The replays re-run the plain walk with the decomp root's reviewed DMA fill premises, as match.py does:
        # once bare (the trigger), once modulo r12 (condition 6) with the record's offset and returns.
        seen, real = [], r12_join.plain_refusal

        def spy(data, address, rom, premises_root, modulo=None):
            seen.append((Path(premises_root), None if modulo is None else
                         (modulo.address, modulo.offset, tuple(sorted(modulo.returns)))))
            return real(data, address, rom, premises_root, modulo)
        with patch.object(r12_join, "plain_refusal", spy):
            self.assertTrue(self.replays(text, root))
        record = re.search(r"; r12 entry_SP(-\d+); returns (0x[0-9A-F]{8})$", joins[0])
        self.assertTrue(seen)
        self.assertEqual(set(seen), {(Path(root), None), (Path(root), (A, int(record.group(1)),
                                                                       (int(record.group(2), 16),)))})
        # Every edit of either line, or dropping it, refuses; so does replaying with the rule switched off.
        for line in (joins[0], exits[0]):
            with self.subTest(line=line[:40]):
                self.assertFalse(self.replays(text.replace(line + "\n", ""), root))
                edited = line.replace(" r12 entry_SP-", " r12 entry_SP-1").replace(" r12 -", " r12 -1")
                self.assertNotEqual(edited, line)
                self.assertFalse(self.replays(text.replace(line, edited), root))
        with patch.object(r12_join.POLICY, "enabled", False):
            self.assertFalse(self.replays(text, root))
        return text

    def test_a_data_buffer_body_is_admitted_at_issuance_and_bound_in_replay(self):
        root = data_buffer_tree(self.base / "data", DATA_C, [("func_08000400", "bx lr")], objects=DATA_OBJECTS)
        self.check_issued(root, "elf-symbol-thumb-data-buffer-calls-v1")

    def test_a_relocation_free_body_is_admitted_at_issuance_and_bound_in_replay(self):
        root = plain_tree(self.base / "plain", PLAIN_C)
        self.check_issued(root, match_evidence.STACK_BUFFER_SCHEMA)

    def test_ip_and_another_register_at_the_join_stay_refused(self):
        root = data_buffer_tree(self.base / "two", TWO_REGISTERS_C, [("func_08000400", "bx lr")],
                                objects=DATA_OBJECTS)
        code, output, text = run_match(root)
        self.assertNotEqual(code, 0)
        self.assertIsNone(text)
        self.assertIn(f"compile failed:\n{TRIGGER}\n", output)
        self.assertNotIn("r12 exit join retry", output)


if __name__ == "__main__":
    unittest.main()
