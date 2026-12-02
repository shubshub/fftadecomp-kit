"""Canonical call-via thunks beside the division leaf retry's owner switch (owner_switch_thunk_profile).

AssembledProvenanceTests walk assembled owners with owner_switch_buffer_profile.walk under the
retry's plain stack-argument proof, so every hostile register flow can be written down directly.
CompiledThunkSwitchTests compile natural C callers with the fixed agbcc (test_signed_remainder_leaf's
fixture: the pinned runtimes and thunks from the approved ROM) and run match.py end to end.
"""
import json
import os
from pathlib import Path
import re
import struct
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
import data_buffer_profile as data_buffer
import function_thunk_profile as function_thunk
import owner_switch_buffer_profile as owner_switch
import owner_switch_thunk_profile as owner_thunks
import dead_register
import signed_remainder_leaf_profile as leaf
# Modules, not their classes: importing a TestCase class would make it run here again.
import test_data_buffer_calls as data_calls
import test_signed_remainder_leaf as base

A, B, C = 0x08010000, 0x08010100, 0x08010200
CALLEE = "movs r1, #5\nstrh r1, [r0, #2]\nmovs r0, #0\nbx lr"
ROM_END = function_thunk.END
THUNK_SETS = "".join(f".thumb_set via{register}, 0x{function_thunk.START + 4 * register | 1:08X}\n"
                     for register in range(15))
# A clean thunk call: the register comes from memory through the caller's own pointer (r4).
# The dispatch leaves the case address in r0 and the table base in r1: a clean thunk call clears both.
CLEAN = "movs r0, #0\nmovs r1, #0\nldr r3, [r4]\nbl via3"


def tools_present():
    return data_calls.tools_present()


@unittest.skipUnless(tools_present(), "fixed ARM tools required")
class AssembledProvenanceTests(unittest.TestCase):
    def setUp(self):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        self.temporary = tempfile.TemporaryDirectory(prefix="owner_switch_thunks_", dir=scratch)
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)

    def fixture(self, *, case0="mov r0, sp\nmovs r1, #0\nbl callee", case1=CLEAN,
                case2="add r0, sp, #4\nmovs r1, #0\nbl callee",
                prologue="push {r4, lr}\nsub sp, #8\nadds r4, r1, #0\n",
                epilogue="add sp, #8\npop {r4}\npop {r1}\nbx r1\n", body=None, callee=CALLEE, child="bx lr"):
        """caller(index, out): test_owner_switch_buffers' three-entry guarded table, thunks indexed."""
        caller = (prologue + "cmp r0, #2\nbhi default\n"
                  "dispatch: lsls r0, r0, #2\nldr r1, pointer\nadds r0, r0, r1\nldr r0, [r0]\nmov pc, r0\n"
                  ".balign 4, 0\npointer: .word table\ntable: .word case0, case1, case2\n"
                  f"case0: {case0}\nb done\ncase1: {case1}\nb done\ncase2: {case2}\nb done\n"
                  "default: movs r0, #0\ndone: " + epilogue)
        if body is not None:
            caller = body
        assembly = self.root / "fixture.s"
        assembly.write_text(".syntax unified\n.arch armv4t\n.thumb\n.text\n" + THUNK_SETS +
                            ".global caller, caller_end, callee, callee_end, child, child_end\n"
                            f"caller:\n{caller}\ncaller_end:\n.org 0x100\n"
                            f"callee:\n{callee}\ncallee_end:\n.org 0x200\n"
                            f"child:\n{child}\nchild_end:\n")
        for command in (
                [match.DEFAULT_AS, "-mthumb-interwork", str(assembly), "-o", str(self.root / "f.o")],
                [match.DEFAULT_LD, f"-Ttext=0x{A:08X}", "-e", "caller", str(self.root / "f.o"),
                 "-o", str(self.root / "f.elf")],
                [match.DEFAULT_OBJCOPY, "-O", "binary", "--only-section=.text", str(self.root / "f.elf"),
                 str(self.root / "rom.bin")]):
            subprocess.run(command, check=True, capture_output=True)
        image = match.elf_image((self.root / "f.elf").read_bytes())
        symbols = {symbol["name"]: symbol["value"] for symbol in image["symbols"]}
        rows = [dict(rom=f"0x{symbols[name]:08X}", end=f"0x{symbols[name + '_end']:08X}", mode="thumb", instrs=0)
                for name in ("caller", "callee", "child")]
        rows += [dict(rom=f"0x{start:08X}", end=f"0x{start + 2:08X}", mode="thumb", instrs=1)
                 for start in sorted(match.RUNTIME_HELPERS.values())]
        binary = (self.root / "rom.bin").read_bytes()
        rom = bytearray(ROM_END - match.ROM_BASE)
        rom[A - match.ROM_BASE:A - match.ROM_BASE + len(binary)] = binary
        for register in range(15):
            struct.pack_into("<HH", rom, match.RUNTIME_HELPERS[f"_call_via_r{register}"] - match.ROM_BASE,
                             0x4700 | register << 3, 0x46C0)
        index = "".join(f"{int(row['rom'], 16):08X} {int(row['end'], 16):08X} "
                        f"{int(row['end'], 16) - int(row['rom'], 16)} {row['instrs']} return\n" for row in rows).encode()
        return dict(data=binary[:symbols["caller_end"] - A], rom=bytes(rom), mapping=json.dumps(rows).encode(),
                    index=index, symbols=symbols)

    def plain(self, f):
        return match.BufferCallProof(
            f["rom"], f["mapping"], stack_arguments=True, loop_replay=True, bios_wrappers=True,
            copy_helper_index=f["index"], switch_callee_index=f["index"], dead_registers=True,
            call_via_targets=True, forward_slots=True)

    def linked(self, f):
        import analyze
        import owner_graph_profile as graph
        refinement = analyze.refine_function(f["data"], A, json.loads(f["mapping"]), max_bytes=len(f["data"]),
                                             max_instructions=len(f["data"]) // 2, rom_end=0x09000000,
                                             same_owner_long_branches=True)
        _, _, _, calls, words = graph.graph(f["data"], A, refinement)
        return calls, words

    def walk(self, f, active=True):
        calls, words = self.linked(f)
        if active:
            with leaf.activated():
                proof = self.plain(f)
                owner_switch.walk(proof, f["data"], A, calls, words)
        else:
            proof = self.plain(f)
            owner_switch.walk(proof, f["data"], A, calls, words)
        return proof

    def assertProvenanceRefused(self, message, **parts):
        with self.assertRaisesRegex(ValueError, message):
            self.walk(self.fixture(**parts))

    # Admitted.

    def test_a_thunk_through_a_loaded_register_is_admitted_and_recorded(self):
        f = self.fixture()
        proof = self.walk(f)
        record = proof.owner_switch.evidence()
        site = next(site for site, target in self.linked(f)[0].items() if target == function_thunk.START + 12)
        self.assertEqual(record["thunks"], dict(schema=owner_thunks.SCHEMA, sites=[[site, 3]], closed=[],
                                                premises=[]))
        self.assertEqual(len(proof.loop_replay_lines()), 2)
        lines = proof.loop_replay_lines()
        self.assertEqual(lines[1], f"{owner_thunks.LINE}: `{owner_thunks.SCHEMA}` call-via at 0x{site:08X} (r3): "
                                   f"{owner_thunks.RULE}")
        self.assertEqual(owner_thunks.table_pointer(proof), record["switch"]["literal"])

    def test_clean_flows_are_admitted(self):
        for name, case in (
                ("overwritten before the call", "adds r3, r0, #0\nmovs r0, #0\nmovs r1, #0\nldr r3, [r4]\nbl via3"),
                ("constant in an argument", "ldr r2, [r4]\nmovs r0, #1\nmovs r1, #2\nbl via2"),
                ("a callee result with clean arguments",
                 "movs r0, #0\nmovs r1, #0\nbl child\nadds r3, r0, #0\nbl via3"),
                ("the stale case word compared only", "cmp r0, #0\n" + CLEAN)):
            with self.subTest(name=name):
                proof = self.walk(self.fixture(case1=case))
                self.assertIn("thunks", proof.owner_switch.evidence())

    def test_the_fingerprint_binds_the_thunk_record(self):
        proof = self.walk(self.fixture())
        before = proof.fingerprint()
        proof.owner_switch.record["thunks"]["sites"][0][1] = 2
        self.assertNotEqual(proof.fingerprint(), before)

    def test_the_walk_is_repeatable(self):
        f = self.fixture()
        first, second = self.walk(f), self.walk(f)
        self.assertEqual(first.fingerprint(), second.fingerprint())
        self.assertEqual(first.loop_replay_lines(), second.loop_replay_lines())

    # The provenance proof's refusals.

    def test_a_dispatch_register_as_the_thunk_register_refuses(self):
        for name, case in (("case word", "bl via0"), ("table base", "bl via1"),
                           ("copy", "adds r3, r0, #0\nbl via3"), ("arithmetic", "adds r3, r1, #4\nbl via3"),
                           ("high copy", "mov r12, r0\nmov r3, r12\nbl via3"),
                           ("load through the table base", "ldr r3, [r1, #4]\nbl via3"),
                           ("after a compare", "cmp r0, #4\nadds r2, r0, #0\nbl via2")):
            with self.subTest(name=name):
                self.assertProvenanceRefused("owner switch thunk register may hold a code address", case1=case)

    def test_a_link_register_after_a_call_refuses(self):
        self.assertProvenanceRefused("owner switch thunk register may hold a code address",
                                     case1="movs r0, #0\nbl child\nmov r3, lr\nbl via3")

    def test_a_callee_result_is_an_unknown_value_under_its_own_premise_line(self):
        # The ordinary-call premise, stated per relying site: child (`bx lr`) receives the case address
        # and the table base and hands r0 back; the walk takes a callee's results as unknown values, as
        # T1/T2 trust a thunk through any callee result.  The owner's own flow stays closed: the
        # callee-saved and LR cases refuse.
        f = self.fixture(case1="bl child\nbl via0")
        proof = self.walk(f)
        site = next(site for site, target in self.linked(f)[0].items() if target == f["symbols"]["child"])
        record = proof.owner_switch.evidence()["thunks"]
        self.assertEqual(record["premises"], [[site, f["symbols"]["child"], [[0, ["case address"]], [1, ["table base"]]]]])
        self.assertEqual(record["closed"], [])
        lines = proof.loop_replay_lines()
        self.assertEqual(len(lines), 3)
        self.assertEqual(lines[2], f"{owner_thunks.PREMISE_LINE}: call at 0x{site:08X} to 0x{f['symbols']['child']:08X} "
                                   f"receives r0 (case address), r1 (table base): {owner_thunks.PREMISE}")

    def test_a_call_whose_callee_writes_the_arguments_first_is_closed(self):
        for child, method, extra in (("movs r0, #0\nmovs r1, #0\nbx lr", "entry", {}),
                                     ("push {lr}\nbl callee\npop {r0}\nbx r0", "through calls",
                                      dict(callee="movs r0, #0\nmovs r1, #0\nbx lr", case0="movs r0, #0",
                                           case2="movs r0, #0"))):
            with self.subTest(method=method):
                f = self.fixture(case1="bl child\n" + CLEAN, child=child, **extra)
                proof = self.walk(f)
                site = next(site for site, target in self.linked(f)[0].items() if target == f["symbols"]["child"])
                record = proof.owner_switch.evidence()["thunks"]
                (closed,) = record["closed"]
                body = dead_register.sha(proof.span(f["symbols"]["child"]))
                self.assertEqual(closed[:5], [site, f["symbols"]["child"], [0, 1], method, body])
                self.assertEqual(bool(closed[5]), method == "through calls")
                self.assertEqual(record["premises"], [])
                lines = proof.loop_replay_lines()
                self.assertEqual(len(lines), 2)
                self.assertIn(f"; {owner_thunks.CLOSED} at 0x{site:08X} (0x{f['symbols']['child']:08X} r0/r1, "
                              f"{method}, body {body[:16]}", lines[1])
                if method == "through calls":
                    self.assertIn("; followed: BL 0x", lines[1])
                    # Without the kit's through-calls retry the site keeps its premise.
                    with patch.object(dead_register.THROUGH_CALLS, "enabled", False):
                        record = self.walk(f).owner_switch.evidence()["thunks"]
                    self.assertEqual(record["closed"], [])
                    self.assertEqual([premise[:2] for premise in record["premises"]], [[site, f["symbols"]["child"]]])

    def test_an_inspected_callee_cannot_launder_a_dispatch_register(self):
        # rv-W8T M1: the callee receives a frame address, so the walk models its memory; the stale
        # table base it stores into the frame would come back as the thunk target.
        for callee in ("str r1, [r0]\nmovs r0, #0\nbx lr",
                       "strh r1, [r0]\nlsrs r1, r1, #16\nstrh r1, [r0, #2]\nmovs r0, #0\nbx lr"):
            with self.subTest(callee=callee):
                self.assertProvenanceRefused(r"refuses a code-derived r1 \(table base\) at the inspected call at 0x",
                                             case0="movs r0, #0", case2="movs r0, #0", callee=callee,
                                             case1="mov r0, sp\nbl callee\nldr r3, [sp]\nbl via3")

    def test_an_inspected_callee_cannot_launder_a_callee_saved_register(self):
        # rv-W8T N1: the walked callee reads and stores the owner's r4 or r8.
        for callee, keep in (("str r4, [r0]\nmovs r0, #0\nbx lr", "adds r4, r1, #0"),
                             ("mov r1, r8\nstr r1, [r0]\nmovs r0, #0\nbx lr", "mov r8, r1")):
            with self.subTest(callee=callee):
                self.assertProvenanceRefused(
                    r"refuses a code-derived r(4|8) \(table base\) at the inspected call at 0x",
                    case0="movs r0, #0", case2="movs r0, #0", callee=callee,
                    case1=f"{keep}\nmov r0, sp\nmovs r1, #0\nbl callee\nldr r3, [sp]\nmovs r0, #0\nmovs r1, #0\nbl via3")

    def test_a_callee_saved_register_at_a_call(self):
        # rv-W8T N2: a thunk's unknown target sees r4-r11 too, so it refuses; an ordinary call keeps the
        # callee-saved premise on its own line.
        self.assertProvenanceRefused(r"thunk call hands a code-derived r4 \(table base\) to its target",
                                     case1="adds r4, r1, #0\nmovs r0, #0\nmovs r1, #0\nldr r3, [sp]\nbl via3")
        f = self.fixture(case1="adds r4, r1, #0\nmovs r0, #0\nmovs r1, #0\nbl child\nmovs r4, #0\n" + CLEAN,
                         child="str r4, [r0]\nbx lr")
        proof = self.walk(f)
        site = next(site for site, target in self.linked(f)[0].items() if target == f["symbols"]["child"])
        record = proof.owner_switch.evidence()["thunks"]
        self.assertEqual(record["premises"], [[site, f["symbols"]["child"], [[4, ["table base"]]]]])
        self.assertEqual(record["closed"], [])
        self.assertEqual(proof.loop_replay_lines()[2],
                         f"{owner_thunks.PREMISE_LINE}: call at 0x{site:08X} to 0x{f['symbols']['child']:08X} "
                         f"receives r4 (table base): {owner_thunks.PREMISE}")
        # The dead-register proof closes the argument; the callee-saved r4 keeps its premise.
        f = self.fixture(case1="adds r4, r1, #0\nmovs r0, #0\nbl child\nmovs r4, #0\n" + CLEAN,
                         child="movs r1, #0\nbx lr")
        proof = self.walk(f)
        site = next(site for site, target in self.linked(f)[0].items() if target == f["symbols"]["child"])
        record = proof.owner_switch.evidence()["thunks"]
        self.assertEqual([entry[:4] for entry in record["closed"]], [[site, f["symbols"]["child"], [1], "entry"]])
        self.assertEqual(record["premises"], [[site, f["symbols"]["child"], [[4, ["table base"]]]]])

    def test_a_thunk_call_cannot_hand_a_code_derived_argument(self):
        # rv-W8T M2: the unknown target receives r0-r3 and r12.
        for case, named in (("ldr r3, [r4]\nbl via3", r"r0 \(case address\), r1 \(table base\)"),
                            ("mov r12, r0\n" + CLEAN, r"r12 \(case address\)"),
                            ("adds r2, r1, #4\n" + CLEAN, r"r2 \(table base\)")):
            with self.subTest(case=case):
                self.assertProvenanceRefused(f"owner switch thunk call hands a code-derived {named} to its target",
                                             case1=case)

    def test_a_summarised_runtime_result_keeps_its_operand_kinds(self):
        # A division runtime's result is a function of its operands (table base / 1 is the table base):
        # given child as a summarised runtime, its result keeps the kinds; as an ordinary call it is the
        # premise.
        f = self.fixture(case1="adds r0, r1, #0\nbl child\nadds r3, r0, #0\nmovs r0, #0\nmovs r1, #0\nbl via3")
        proof = self.walk(f)
        self.assertEqual(len(proof.owner_switch.evidence()["thunks"]["premises"]), 1)
        instructions, edges = proof.owner_switch.graph
        layout = [proof.owner_switch.record["switch"]]
        sites = {site: register for site, register in proof.owner_switch.record["thunks"]["sites"]}
        with self.assertRaisesRegex(ValueError, r"thunk register may hold a code address of the owner at 0x[0-9A-F]+ \(r3\)"):
            owner_thunks.prove(f["data"], A, instructions, edges, layout, sites,
                               runtimes=frozenset((f["symbols"]["child"],)))
        # A summarised runtime that receives a code-derived r2 is no premise site (rv-W8T R13): its
        # results carry the kinds, and here the owner clears them before a clean thunk call.
        f = self.fixture(case1="adds r2, r1, #0\nmovs r0, #0\nmovs r1, #0\nbl child\nmovs r0, #0\nmovs r1, #0\n"
                               "movs r2, #0\nmovs r3, #0\nmov r12, r3\nldr r3, [r4]\nbl via3")
        proof = self.walk(f)
        site = next(site for site, target in self.linked(f)[0].items() if target == f["symbols"]["child"])
        self.assertEqual([premise[:2] for premise in proof.owner_switch.evidence()["thunks"]["premises"]],
                         [[site, f["symbols"]["child"]]])
        instructions, edges = proof.owner_switch.graph
        sites = {site: register for site, register in proof.owner_switch.record["thunks"]["sites"]}
        self.assertEqual(owner_thunks.prove(f["data"], A, instructions, edges, layout, sites,
                                            runtimes=frozenset((f["symbols"]["child"],)))["relying"], [])

    def test_a_join_keeps_either_path(self):
        self.assertProvenanceRefused("owner switch thunk register may hold a code address",
                                     case1="cmp r4, #0\nbeq 1f\nadds r3, r0, #0\nb 2f\n1:\nldr r3, [r4]\n"
                                           "2:\nmovs r0, #0\nmovs r1, #0\nbl via3")
        self.assertProvenanceRefused("owner switch thunk register may hold a code address",
                                     case1="cmp r4, #0\nbeq 1f\nldr r3, [r4]\nb 2f\n1:\nadds r3, r0, #0\n"
                                           "2:\nmovs r0, #0\nmovs r1, #0\nbl via3")

    def test_a_callee_saved_register_keeps_its_taint_across_calls(self):
        f = self.fixture(prologue="push {r4, r5, lr}\nsub sp, #8\nadds r4, r1, #0\n",
                         epilogue="add sp, #8\npop {r4, r5}\npop {r1}\nbx r1\n",
                         case1="adds r5, r0, #0\nmovs r0, #0\nbl child\nadds r3, r5, #0\nbl via3")
        with self.assertRaisesRegex(ValueError, "owner switch thunk register may hold a code address"):
            self.walk(f)

    def test_a_stored_code_address_refuses(self):
        for name, case in (("word", "str r0, [r4]\nldr r3, [r4]\nbl via3"),
                           ("halfword base", "strh r4, [r1]\n" + CLEAN),
                           ("block", "adds r2, r4, #0\nstmia r2!, {r1}\n" + CLEAN)):
            with self.subTest(name=name):
                self.assertProvenanceRefused("owner switch thunk proof refuses a stored code address", case1=case)
        # A store in a case with no thunk call is refused too: the proof covers the whole owner.
        self.assertProvenanceRefused("owner switch thunk proof refuses a stored code address",
                                     case0="str r1, [r4]", case1=CLEAN)

    def test_a_second_table_pointer_reader_refuses(self):
        # Thumb literal loads reach forward only: the second reader sits before the dispatch.
        self.assertProvenanceRefused("owner switch table pointer has a reader other than its dispatch",
                                     prologue="push {r4, lr}\nsub sp, #8\nadds r4, r1, #0\nldr r2, pointer\n",
                                     case1="adds r3, r2, #0\nbl via3")

    def test_the_analysis_core_refuses_bad_inputs(self):
        f = self.fixture()
        proof = self.walk(f)
        instructions, edges = proof.owner_switch.graph
        layout = [proof.owner_switch.record["switch"]]
        site, register = proof.owner_switch.record["thunks"]["sites"][0]
        for name, sites in (("wrong register", {site: 2}), ("not a call", {A: 3}), ("register 13", {site: 13})):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "exact owner graph and its thunk sites"):
                owner_thunks.prove(f["data"], A, instructions, edges, layout, sites)
        with self.assertRaisesRegex(ValueError, "exact owner graph"):
            owner_thunks.prove(f["data"], A, instructions, {**edges, A + len(f["data"]): ()}, layout, {site: 3})
        self.assertEqual(owner_thunks.prove(f["data"], A, instructions, edges, layout, {site: 3}),
                         dict(schema=owner_thunks.SCHEMA, sites=[[site, 3]], relying=[]))
        # A dispatch that is not the five-op sequence (one of its instructions missing from the graph).
        gone = A + layout[0]["dispatch"] + 4
        short = {address: item for address, item in instructions.items() if address != gone}
        rerouted = {address: tuple(gone + 2 if successor == gone else successor for successor in successors)
                    for address, successors in edges.items() if address != gone}
        with self.assertRaisesRegex(ValueError, "five-op dispatch"):
            owner_thunks.prove(f["data"], A, short, rerouted, layout, {site: 3})

    def test_the_analysis_core_refuses_a_program_counter_read(self):
        # The refinement and the walk both refuse `add rN, pc` and `adr` before the proof could see
        # them; the proof refuses them on its own as well (capstone reports no PC read for `adr`), so
        # it never depends on either.  Here the clean case's `ldr r3, [r4]` is replaced, in the
        # proof's input only, at the same address.
        f = self.fixture()
        proof = self.walk(f)
        instructions, edges = proof.owner_switch.graph
        layout = [proof.owner_switch.record["switch"]]
        sites = {site: register for site, register in proof.owner_switch.record["thunks"]["sites"]}
        site = next(address for address, item in instructions.items()
                    if item.mnemonic == "ldr" and item.op_str == "r3, [r4]")
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        replaced = dict(instructions)
        for raw, form in (("7b44", ("add", "r3, pc")), ("01a3", ("adr", "r3, #4")), ("00a3", ("adr", "r3, #0"))):
            with self.subTest(form=form):
                replaced[site] = next(decoder.disasm(bytes.fromhex(raw), site))
                self.assertEqual((replaced[site].mnemonic, replaced[site].op_str), form)
                with self.assertRaisesRegex(ValueError, "refuses a program-counter read"):
                    owner_thunks.prove(f["data"], A, replaced, edges, layout, sites)
        with self.assertRaisesRegex(ValueError, "structural inventory is not closed|program-counter"):
            self.walk(self.fixture(case1="add r3, pc\nbl via3"))

    def test_the_analysis_core_seeds_every_register_the_dispatch_writes(self):
        # The authenticated layout writes the case word into the accumulator, which `lsls` and `adds`
        # write too; the proof's contract is every register the sequence writes, layout aside.  Here
        # the case word goes to r2 (`ldr r2, [r0]; mov pc, r2`), in the proof's input only.
        f = self.fixture(case1="movs r0, #0\nmovs r1, #0\nbl via2")
        proof = self.walk(f)
        instructions, edges = proof.owner_switch.graph
        layout = [proof.owner_switch.record["switch"]]
        sites = {site: register for site, register in proof.owner_switch.record["thunks"]["sites"]}
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        word, transfer = A + layout[0]["dispatch"] + 6, A + layout[0]["dispatch"] + 8
        replaced = dict(instructions)
        replaced[word] = next(decoder.disasm(bytes.fromhex("0268"), word))
        replaced[transfer] = next(decoder.disasm(bytes.fromhex("9746"), transfer))
        self.assertEqual([(replaced[site].mnemonic, replaced[site].op_str) for site in (word, transfer)],
                         [("ldr", "r2, [r0]"), ("mov", "pc, r2")])
        with self.assertRaisesRegex(ValueError, "owner switch thunk register may hold a code address"):
            owner_thunks.prove(f["data"], A, replaced, edges, layout, sites)

    def test_a_retry_proof_walked_outside_the_retry_is_not_armed(self):
        f = self.fixture()
        calls, words = self.linked(f)
        with leaf.activated():
            proof = self.plain(f)
        self.assertTrue(leaf.is_summaries(proof.runtime_summaries))
        with self.assertRaisesRegex(ValueError, "switch evidence excludes fixed frames and runtime call thunks"):
            owner_switch.walk(proof, f["data"], A, calls, words)
        self.assertIsNone(proof.owner_switch.thunks)

    def test_only_the_plain_proof_is_armed(self):
        f = self.fixture()
        calls, _ = self.linked(f)
        owner = self.walk(f).owner_switch
        with leaf.activated():
            other = match.FunctionBufferCallProof(f["rom"], f["mapping"], stack_arguments=True, loop_replay=True,
                                                  dead_registers=True, call_via_targets=True, forward_slots=True)
            other.runtime_summaries = leaf.summaries(f["rom"], f["mapping"], f["index"])
            other.owner_switch = owner
            owner.thunks = None
            owner_thunks.arm(owner, other, calls)
            self.assertIsNone(owner.thunks)
            plain = self.plain(f)
            plain.owner_switch = owner
            owner_thunks.arm(owner, plain, calls)
            self.assertIsNotNone(owner.thunks)

    # Unarmed owners keep every refusal.

    def test_outside_the_retry_the_walk_refuses_as_before(self):
        with self.assertRaisesRegex(ValueError, "switch evidence excludes fixed frames and runtime call thunks"):
            self.walk(self.fixture(), active=False)

    def test_the_disabled_policy_refuses_as_before(self):
        with patch.object(owner_thunks.THUNKS, "enabled", False), \
                self.assertRaisesRegex(ValueError, "switch evidence excludes fixed frames and runtime call thunks"):
            self.walk(self.fixture())

    def test_a_noncanonical_thunk_refuses(self):
        with self.assertRaisesRegex(ValueError, "canonical _call_via_r0.._call_via_r12"):
            self.walk(self.fixture(case1="movs r0, #0\nmovs r1, #0\nldr r3, [r4]\nbl via13"))

    def test_an_owner_without_thunks_has_no_record(self):
        proof = self.walk(self.fixture(case1="movs r0, #1"))
        self.assertNotIn("thunks", proof.owner_switch.evidence())
        self.assertIsNone(proof.owner_switch.thunks)
        self.assertIsNone(owner_thunks.table_pointer(proof))
        self.assertEqual(len(proof.loop_replay_lines()), 1)

    def test_only_an_armed_owner_admits_a_thunk(self):
        f = self.fixture()
        proof = self.walk(f)
        target = function_thunk.START + 12
        self.assertTrue(owner_thunks.armed(proof, target))
        self.assertFalse(owner_thunks.armed(proof, function_thunk.START + 8))  # r2: not one of its sites
        self.assertFalse(owner_thunks.armed(self.plain(f), target))
        with patch.object(owner_thunks.THUNKS, "enabled", False):
            self.assertFalse(owner_thunks.armed(proof, target))
            self.assertIsNone(owner_thunks.table_pointer(proof))
        # A record that differs from the proved one exempts nothing.
        proof.owner_switch.record["thunks"] = dict(proof.owner_switch.record["thunks"], sites=[])
        self.assertIsNone(owner_thunks.table_pointer(proof))

    def test_the_link_admits_only_canonical_thunks_in_the_retry(self):
        name, target = "_call_via_r3", function_thunk.START + 12
        with leaf.activated():
            self.assertTrue(owner_thunks.link_admits(name, target, {}, None, False))
            for label, arguments in (("function literals", (name, target, {0: ("func_08000401", 0x08000401)},
                                                            None, False)),
                                     ("switch thunk selector", (name, target, {}, "switch-thunks-v1", False)),
                                     ("function-thunk profile", (name, target, {}, None, True)),
                                     ("wrong address", (name, target + 4, {}, None, False)),
                                     ("r13", ("_call_via_r13", function_thunk.START + 52, {}, None, False))):
                with self.subTest(label=label):
                    self.assertFalse(owner_thunks.link_admits(*arguments))
            with patch.object(owner_thunks.THUNKS, "enabled", False):
                self.assertFalse(owner_thunks.link_admits(name, target, {}, None, False))
        self.assertFalse(owner_thunks.link_admits(name, target, {}, None, False))

    def test_the_own_span_check_exempts_only_the_proved_table_pointer(self):
        f = self.fixture()
        proof = self.walk(f)
        instructions = list(proof.owner_switch.graph[0].values())
        function_thunk.verify_own_span_literals(f["data"], A, instructions, owner_thunks.table_pointer(proof))
        with self.assertRaisesRegex(ValueError, "thunk literals cannot name the caller's own bytes"):
            function_thunk.verify_own_span_literals(f["data"], A, instructions, None)


# A switch owner with a buffer call, typed data, a callback through a thunk and one division.  The callback
# takes two arguments, so neither argument register still holds a dispatch register at the thunk call.
SWITCH_THUNK = base.HEADER + """extern void func_08000400(u16 value, u16 *out);
u32 func_08000200(u32 phase, int value, void (*hook)(int, int))
{
    u16 buffer[4];

    switch (phase) {
    case 0:
        func_08000400(1, buffer);
        return buffer[0] + %(division)s;
    case 1:
        data_02000000[0] = 5;
        hook(value, 1);
        return 1;
    case 2:
        func_08000400(2, buffer);
        return buffer[3];
    case 3:
        hook(2, value);
        return 3;
    case 4:
        data_02000000[1] = 3;
        return 2;
    }
    return 0;
}
"""
DIVISIONS = (("__modsi3", "value % 7"), ("__divsi3", "value / 10"), ("__udivsi3", "(u32)value / 264"),
             ("__umodsi3", "(u32)value % 40"))
# The same owner with a function literal beside the table and the thunk.
LITERAL = SWITCH_THUNK.replace("extern void func_08000400(u16 value, u16 *out);",
                               "extern void func_08000400(u16 value, u16 *out);\n"
                               "extern void func_08000500(int value);\nextern void (*data_02000010)(int);") \
    .replace("        data_02000000[0] = 5;\n", "        data_02000000[0] = 5;\n        data_02000010 = func_08000500;\n")


def thunk_lines(report):
    return [line for line in report.splitlines() if line.startswith(owner_thunks.LINE)]


@unittest.skipUnless(data_calls.tools_present(), "fixed compiler and ARM tools required")
class CompiledThunkSwitchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.runtime = base.approved_rom()
        if cls.runtime is None:
            raise unittest.SkipTest("FFTA_ROM must reference the approved ROM")
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="owner_switch_thunks_c_", dir=scratch)
        cls.base = Path(cls.temporary.name)
        cls.roots, cls.results = {}, {}
        for name, division in DIVISIONS:
            cls.roots[name] = cls.fixture(name, SWITCH_THUNK % dict(division=division))
            cls.results[name] = base.run(cls.roots[name])

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    @classmethod
    def fixture(cls, name, source, callees=(("func_08000400", base.STORES),), objects=data_calls.OBJECTS):
        return base.build(cls.base / name, source, list(callees), runtime=cls.runtime, objects=objects)

    def replays(self, report, root):
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            return evidence.report_matches(report, root, base.A)

    def test_each_runtime_beside_a_thunk_and_the_table_is_admitted(self):
        for name, _ in DIVISIONS:
            with self.subTest(runtime=name):
                code, output, report = self.results[name]
                self.assertEqual(code, 0, output)
                self.assertIn("verdict MATCH - byte identical", output)
                self.assertEqual(data_calls.verification(report), data_buffer.SCHEMA)
                line, = thunk_lines(report)
                self.assertRegex(line, r"^\* buffer owner switch thunks: `owner-switch-call-via-provenance-v1` "
                                       r"call-via at 0x0800[0-9A-F]{4} \(r\d+\), 0x0800[0-9A-F]{4} \(r\d+\): ")
                self.assertTrue(any(name in row for row in report.splitlines()
                                    if row.startswith(("* buffer division runtime", "* buffer signed remainder"))))
                self.assertTrue(self.replays(report, self.roots[name]))

    def test_check_report_reproduces_the_saved_report(self):
        code, output, _ = base.run(self.roots["__modsi3"], "--check-report", "--no-write")
        self.assertEqual(code, 0, output)
        self.assertIn("report  identical to the saved docs/match/08000200.md", output)

    def test_a_premise_line_is_issued_and_replayed(self):
        # A one-argument call leaves the dispatch's table base in r1; its callee never writes r1, so
        # the site keeps one premise line, which the data-buffer replay must know and reproduce.
        source = (SWITCH_THUNK % dict(division="value % 7")).replace(
            "extern void func_08000400(u16 value, u16 *out);",
            "extern void func_08000400(u16 value, u16 *out);\nextern void func_08000500(int value);").replace(
            "        data_02000000[1] = 3;\n        return 2;", "        func_08000500(3);\n        return 2;")
        root = self.fixture("premise", source, callees=(("func_08000400", base.STORES), ("func_08000500", "bx lr")))
        code, output, report = base.run(root)
        self.assertEqual(code, 0, output)
        premise, = [line for line in report.splitlines() if line.startswith(owner_thunks.PREMISE_LINE + ":")]
        self.assertRegex(premise, r"call at 0x0800[0-9A-F]{4} to 0x08000500 receives r1 \(table base\): ")
        self.assertTrue(self.replays(report, root))
        self.assertFalse(self.replays(report.replace(premise + "\n", ""), root))
        self.assertFalse(self.replays(report.replace("r1 (table base)", "r1 (case address)"), root))

    def test_forged_thunk_lines_fail_replay(self):
        _, _, report = self.results["__udivsi3"]
        lines = report.splitlines()
        at = next(i for i, line in enumerate(lines) if line.startswith(owner_thunks.LINE))
        for change, edited in (
                ("removed", lines[:at] + lines[at + 1:]),
                ("register", lines[:at] + [re.sub(r"\(r(\d+)\)", lambda m: f"(r{int(m[1]) ^ 1})", lines[at], 1)] +
                 lines[at + 1:]),
                ("site", lines[:at] + [re.sub(r"0x0800([0-9A-F]{4}) \(", lambda m: f"0x0800{int(m[1], 16) + 2:04X} (",
                                              lines[at], 1)] + lines[at + 1:]),
                ("schema", lines[:at] + [lines[at].replace("provenance-v1", "provenance-v2")] + lines[at + 1:]),
                ("duplicated", lines[:at + 1] + lines[at:])):
            with self.subTest(change=change):
                self.assertFalse(self.replays("\n".join(edited) + "\n", self.roots["__udivsi3"]))

    def test_a_thunk_line_on_an_owner_without_thunks_fails_replay(self):
        root = self.fixture("no_thunk", base.SWITCH % dict(remainder="value % 41"))
        code, output, report = base.run(root)
        self.assertEqual(code, 0, output)
        self.assertEqual(thunk_lines(report), [])
        _, _, other = self.results["__modsi3"]
        lines = report.splitlines()
        at = next(i for i, line in enumerate(lines) if line.startswith(owner_switch.LINE)) + 1
        forged = lines[:at] + thunk_lines(other) + lines[at:]
        self.assertFalse(self.replays("\n".join(forged) + "\n", root))

    def test_the_disabled_policy_keeps_the_plain_refusal_and_fails_replay(self):
        with patch.object(owner_thunks.THUNKS, "enabled", False):
            code, output = base.cli(self.roots["__divsi3"])
            self.assertIsInstance(code, str)
            self.assertTrue(code.endswith(f"{leaf.DIVISION_RETRY}switch evidence excludes object, callback and "
                                          "runtime-thunk bindings"), code)
            _, _, report = self.results["__divsi3"]
            self.assertFalse(self.replays(report, self.roots["__divsi3"]))

    def test_without_a_division_runtime_the_owner_is_not_retried(self):
        root = self.fixture("no_division", SWITCH_THUNK % dict(division="value"))
        code, output, report = base.run(root)
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertIn("switch evidence excludes object, callback and runtime-thunk bindings", output)
        self.assertNotIn(leaf.DIVISION_RETRY, output)
        self.assertNotIn(leaf.RETRY, output)

    def test_a_local_pointer_runtime_operand_still_refuses(self):
        root = self.fixture("pointer", SWITCH_THUNK % dict(division="(u32)buffer / 264u"))
        code, output, report = base.run(root)
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertIn(leaf.DIVISION_RETRY, output)
        self.assertIn("local pointer in R0, R1 or LR", output)

    def test_an_addressed_runtime_spelling_is_not_retried(self):
        source = (SWITCH_THUNK % dict(division="func_08142950(value, 7)")).replace(
            "u32 func_08000200", "extern int func_08142950(int, int);\nu32 func_08000200")
        root = self.fixture("addressed", source)
        code, output, report = base.run(root)
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        self.assertNotIn(leaf.RETRY, output)
        self.assertNotIn(leaf.DIVISION_RETRY, output)

    def test_a_second_table_refuses_without_the_tables_policy(self):
        # With owner_switch_buffer_profile.TABLES this owner is admitted (test_owner_switch_tables).
        source = (SWITCH_THUNK % dict(division="value % 7")).replace(
            "    return 0;\n}", "    switch (value) {\n    case 0: return 7;\n    case 1: hook(8, 0); return 9;\n"
            "    case 2: return 11;\n    case 3: data_02000000[2] = 1; return 12;\n    case 4: return 13;\n    }\n"
            "    return 0;\n}")
        root = self.fixture("two_tables", source)
        with patch.object(owner_switch.TABLES, "enabled", False):
            code, output = base.cli(root)
        self.assertIsInstance(code, str, output)
        self.assertIn(leaf.RETRY, code)
        self.assertIn("switch words must describe an adjacent table and forward local cases", code)

    def test_a_function_literal_beside_the_table_and_thunk_still_refuses(self):
        objects = dict(data_calls.OBJECTS, data_02000010="0x02000010")
        root = self.fixture("literal", LITERAL % dict(division="value % 7"),
                            callees=(("func_08000400", base.STORES), ("func_08000500", "bx lr")), objects=objects)
        code, output, report = base.run(root)
        self.assertNotEqual(code, 0, output)
        self.assertIsNone(report)
        # Inside the retry the function-literal buffer proofs host the summaries (leaf.LITERALS), so the owner
        # reaches main's function-literal link check, which refuses the callback's _call_via_rN call beside the
        # switch table.  Without LITERALS the retry refuses it as before.
        self.assertIn(leaf.RETRY + "function-address evidence does not support runtime call thunks\n", output)
        with patch.object(leaf.LITERALS, "enabled", False):
            code, output = base.cli(root)
        self.assertIsInstance(code, str, output)
        self.assertRegex(code, re.escape(leaf.RETRY) + ".*(switch evidence|function literals)")
        self.assertNotIn("function-address evidence does not support runtime call thunks", code)


if __name__ == "__main__":
    unittest.main()
