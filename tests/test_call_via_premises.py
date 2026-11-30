"""One ROM-proved callback for a call-via site, under a reviewed per-address row (call_via_premise_profile).

The fixture is the 0x08005C04 shape, assembled and linked at 0x08000000: the owner hands a sender a
heap task in R0 and its own frame message in R1; the sender reads the task's word 0 and calls it
through `_call_via_r3` with the message.  The ROM cannot fix the callback, so without a reviewed row
the walk refuses the call.  No game ROM is needed.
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
import match
import call_via_premise_profile as premise
import call_via_target_profile as call_via

BASE = match.ROM_BASE
R3 = match.RUNTIME_HELPERS["_call_via_r3"]
REVIEW = "Reviewed: the task in the owner's field is only ever created with this callback, and nothing rewrites word 0."

# The owner: a heap task in R0, its 8-byte frame message in R1, one call of the sender (two with `second`).
OWNER = """push {{lr}}
    sub sp, #8
    ldr r0, =0x02000000
    mov r1, sp
call:
    bl sender
    {second}
    add sp, #8
    pop {{r0}}
    bx r0
    .ltorg"""
SECOND = "ldr r0, =0x02000040\nmov r1, sp\ncall2:\nbl sender"
# The 0x08005C04 shape: r3 = word 0 of the task in r0, then `bl _call_via_r3` with the message in r1.
SENDER = """push {{lr}}
    adds r2, r0, #0
    adds r2, #0x18
    ldr r3, [r0]
site:
    bl 0x{thunk:08X}
    pop {{r1}}
    bx r1"""
CALLBACK = "movs r2, #1\nstrh r2, [r1]\nbx lr"
# A callback that writes past the owner's 8-byte message: walking it must refuse.
OVERRUN = "movs r2, #1\nstr r2, [r1, #8]\nbx lr"


@unittest.skipUnless(all(subprocess.run(["which", tool], capture_output=True).returncode == 0
                         for tool in ("arm-none-eabi-as", "arm-none-eabi-ld", "arm-none-eabi-objcopy")),
                     "ARM binutils required")
class CallViaPremiseTests(unittest.TestCase):
    def setUp(self):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix="call_via_premise_", dir=scratch)
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def build(self, sender=SENDER, second="", thunk="bx r3\nnop"):
        functions = dict(owner=OWNER.format(second=second), sender=sender.format(thunk=R3), callback=CALLBACK,
                         overrun=OVERRUN, other="bx lr")
        labels = [label for name in functions for label in (name, name + "_end")]
        labels += ["call", "site"] + (["call2"] if "call2:" in second else [])
        text = ".syntax unified\n.arch armv4t\n.thumb\n.text\n.global " + ", ".join(labels) + "\n"
        for index, (name, body) in enumerate(functions.items()):
            text += f".org 0x{0x100 * index:x}\n{name}:\n{body}\n{name}_end:\n"
        if "site:" not in sender:
            text += "site:\n"
        text += f".org 0x{R3 - BASE:x}\n{thunk}\n"
        (self.root / "f.s").write_text(text)
        for command in (
                ["arm-none-eabi-as", "-mthumb-interwork", str(self.root / "f.s"), "-o", str(self.root / "f.o")],
                ["arm-none-eabi-ld", "-Ttext=0x08000000", "-e", "owner", str(self.root / "f.o"),
                 "-o", str(self.root / "f.elf")],
                ["arm-none-eabi-objcopy", "-O", "binary", "--only-section=.text", str(self.root / "f.elf"),
                 str(self.root / "f.bin")]):
            subprocess.run(command, check=True, capture_output=True)
        image = match.elf_image((self.root / "f.elf").read_bytes())
        self.symbols = {symbol["name"]: symbol["value"] for symbol in image["symbols"]}
        self.rom = (self.root / "f.bin").read_bytes()
        rows = [{"rom": f"0x{self.symbols[name]:08X}", "end": f"0x{self.symbols[name + '_end']:08X}",
                 "mode": "thumb"} for name in functions]
        rows.append({"rom": f"0x{R3:08X}", "end": f"0x{R3 + 2:08X}", "mode": "thumb"})
        self.mapping = json.dumps(rows).encode()

    def row(self, **changes):
        row = {"call": f"0x{self.symbols['call']:08X}", "function": f"0x{self.symbols['sender']:08X}",
               "site": f"0x{self.symbols['site']:08X}", "register": "r3", "object": "r0", "offset": 0,
               "target": f"0x{self.symbols['callback'] + 1:08X}"}
        row.update(changes)
        return row

    def entry(self, *rows, **changes):
        return {f"0x{self.symbols['owner']:08X}": {"review": REVIEW, "rows": list(rows) or [self.row(**changes)]}}

    def prove(self, entries=None, *, kind=match.BufferCallProof):
        raw = None if entries is None else json.dumps(entries).encode()
        proof = kind(self.rom, self.mapping, stack_arguments=True, loop_replay=True, bios_wrappers=True,
                     dead_registers=True, call_via_targets=True, call_via_premises=raw)
        body = self.rom[:self.symbols["owner_end"] - BASE]
        match.verify_leaf_instructions(body, BASE, True, buffer_proof=proof, call_resolver=proof.target,
                                       incoming_narrow_reads=True)
        return proof

    def refused(self, pattern, entries):
        with self.assertRaisesRegex(ValueError, pattern):
            self.prove(entries)

    # Admitted ------------------------------------------------------------------

    def test_the_reviewed_row_walks_the_one_proved_callback(self):
        self.build()
        proof = self.prove(self.entry())
        owner, call, site = self.symbols["owner"], self.symbols["call"], self.symbols["site"]
        self.assertEqual(proof.call_via_premise_uses, {(owner, call, site)})
        callback = self.symbols["callback"]
        via = [line for line in call_via.lines(proof) if f"_call_via_r3 = 0x{callback + 1:08X} -> 0x{callback:08X}" in line]
        self.assertEqual(len(via), 1, call_via.lines(proof))
        self.assertIn(f"(premise; origins premise 0x{call:08X};", via[0])
        line, = premise.lines(proof)
        self.assertTrue(line.startswith(f"{premise.FIELD}: `{premise.SCHEMA}` 0x{site:08X} in "
                                        f"0x{self.symbols['sender']:08X} entered from 0x{call:08X} in 0x{owner:08X}: "
                                        "_call_via_r3 is the word [entry r0 + 0x0], reviewed as "
                                        f"0x{callback + 1:08X}; row "), line)
        self.assertTrue(line.endswith(f"review: {REVIEW}"), line)
        self.assertIn(line, proof.loop_replay_lines())
        self.assertIn(callback, proof.dependencies)
        self.assertNotIn(self.symbols["overrun"], proof.dependencies)

    def test_the_fingerprint_binds_the_review_and_the_row(self):
        self.build()
        bound = self.prove(self.entry()).fingerprint()
        self.assertEqual(self.prove(self.entry()).fingerprint(), bound)
        entry = self.entry()
        (value,) = entry.values()
        value["review"] = REVIEW + " "
        self.assertNotEqual(self.prove(entry).fingerprint(), bound)

    def test_an_unused_row_leaves_the_report_unchanged(self):
        exact = SENDER.replace("ldr r3, [r0]", "ldr r3, =callback + 1").replace("bx r1", "bx r1\n.ltorg")
        self.build(sender=exact)
        plain = self.prove(None)
        with_row = self.prove(self.entry(target=f"0x{self.symbols['other'] + 1:08X}", offset=0))
        self.assertEqual(with_row.call_via_premise_uses, set())
        self.assertEqual(premise.lines(with_row), [])
        self.assertEqual(with_row.fingerprint(), plain.fingerprint())

    # Refused -------------------------------------------------------------------

    def test_without_a_row_the_call_refuses_as_before(self):
        self.build()
        for entries in (None, {}):
            with self.subTest(entries=entries), self.assertRaises(ValueError):
                self.prove(entries)

    def test_a_wrong_target_is_walked_not_trusted(self):
        self.build()
        self.refused("outside allocated local words",
                     self.entry(target=f"0x{self.symbols['overrun'] + 1:08X}"))

    def test_two_possible_targets_refuse(self):
        self.build()
        first = self.row()
        second = self.row(target=f"0x{self.symbols['other'] + 1:08X}")
        cases = [{f"0x{self.symbols['owner']:08X}": {"review": REVIEW, "rows": [first, second]}},
                 {f"0x{self.symbols['owner']:08X}": {"review": REVIEW, "rows": [first]},
                  f"0x{self.symbols['other']:08X}": {"review": REVIEW, "rows": [second]}},
                 self.entry(dict(first, target=[first["target"], second["target"]])),
                 self.entry({key: value for key, value in dict(first, targets=[first["target"]]).items()
                             if key != "target"})]
        for entries in cases:
            with self.subTest(entries=entries), self.assertRaises(ValueError):
                premise.parse(json.dumps(entries).encode())
            with self.subTest(entries=entries), self.assertRaises(ValueError):
                self.prove(entries)

    def test_a_target_that_reenters_refuses(self):
        self.build()
        for name in ("sender", "owner"):
            with self.subTest(name):
                self.refused("re-enters", self.entry(target=f"0x{self.symbols[name] + 1:08X}"))

    def test_an_even_or_unindexed_target_refuses(self):
        self.build()
        self.refused("odd Thumb address", self.entry(target=f"0x{self.symbols['callback']:08X}"))
        self.refused("not an indexed Thumb entry", self.entry(target=f"0x{self.symbols['callback'] + 3:08X}"))

    def test_the_row_applies_only_in_the_walk_its_call_entered(self):
        self.build(second=SECOND)
        # A row for the first call leaves the second one with no value: it refuses.
        with self.assertRaises(ValueError):
            self.prove(self.entry())
        # Rows for both calls admit it, one use each.
        proof = self.prove(self.entry(self.row(), self.row(call=f"0x{self.symbols['call2']:08X}")))
        self.assertEqual(proof.call_via_premise_uses,
                         {(self.symbols["owner"], self.symbols[name], self.symbols["site"]) for name in ("call", "call2")})

    def test_a_row_for_another_call_is_not_used(self):
        self.build()
        self.refused("is not `bl", self.entry(call=f"0x{self.symbols['call'] + 4:08X}"))
        # A well-formed row whose call is not the one that entered the walk is never consulted.
        self.build(second=SECOND)
        proof_rows = self.entry(self.row(call=f"0x{self.symbols['call2']:08X}"))
        with self.assertRaises(ValueError):
            self.prove(proof_rows)

    def test_a_walk_entered_by_no_call_or_another_call_matches_no_row(self):
        # The row's call must be the call that entered the walk: a walk entered with no call site, or from
        # another address, matches no row even though the function, site and register agree.
        self.build()
        proof = self.prove_proof()
        site, call, sender = self.symbols["site"], self.symbols["call"], self.symbols["sender"]
        proof.call_via_entered[:] = [(sender, call)]
        self.assertEqual(premise.value(proof, site, 3), (self.symbols["callback"] + 1, ("premise", call)))
        for via in (None, 0, call - 4, call + 4):
            with self.subTest(via=via):
                proof.call_via_entered[:] = [(sender, via)]
                self.assertIsNone(premise.value(proof, site, 3))
        proof.call_via_entered[:] = []

    def test_the_register_must_be_the_word_the_row_names(self):
        self.build()
        self.refused("is not the word", self.entry(offset=4))
        self.refused("is not the word", self.entry(object="r1"))
        variants = {
            "another offset": SENDER.replace("ldr r3, [r0]", "ldr r3, [r0, #4]"),
            "a changed word": SENDER.replace("ldr r3, [r0]", "ldr r3, [r0]\nadds r3, #2"),
            "another path": SENDER.replace("ldr r3, [r0]", "ldr r3, [r0]\ncmp r2, #0\nbeq site\nldr r3, [r1]"),
            "a loop through the call": """push {{r4, lr}}
    movs r4, #2
loop:
    ldr r3, [r0]
site:
    bl 0x{thunk:08X}
    subs r4, #1
    bne loop
    pop {{r4}}
    pop {{r1}}
    bx r1""",
            # A far jump anywhere refuses, even on a path that never reaches the site.
            "a far jump": """push {{lr}}
    cmp r1, #0
    beq skip
    bl far
far:
    pop {{r1}}
    bx r1
skip:
    ldr r3, [r0]
site:
    bl 0x{thunk:08X}
    pop {{r1}}
    bx r1""",
        }
        for name, sender in variants.items():
            with self.subTest(name):
                self.build(sender=sender)
                with self.assertRaisesRegex(ValueError, "is not the word"):
                    premise.check(self.prove_proof(), self.symbols["owner"], premise.parse(
                        json.dumps(self.entry()).encode())[self.symbols["owner"]][1][0])

    REFUSED_WORDS = {
        # (shapes from the independent review) entry R0 is caller-clobbered at a call
        "the object register crosses a call": SENDER.replace("ldr r3, [r0]", "bl other\nldr r3, [r0]"),
        "a double load": SENDER.replace("ldr r3, [r0]", "ldr r3, [r0]\nldr r3, [r3]"),
        "a moved object register": SENDER.replace("ldr r3, [r0]", "adds r0, #4\nldr r3, [r0]"),
        "the register overwritten": SENDER.replace("ldr r3, [r0]", "ldr r3, [r0]\nmovs r3, #1"),
        "a register offset": SENDER.replace("ldr r3, [r0]", "movs r3, #0\nldr r3, [r0, r3]"),
        "a halfword": SENDER.replace("ldr r3, [r0]", "ldrh r3, [r0]"),
        # the object pointer kept in R4 across a call: the callee may have rewritten the word
        "the object held in r4 across a call": """push {{r4, lr}}
    adds r4, r0, #0
    bl other
    ldr r3, [r4]
site:
    bl 0x{thunk:08X}
    pop {{r4}}
    pop {{r1}}
    bx r1""",
        # a call after the load, with the word kept in R4 across it
        "the word held in r4 across a call": """push {{r4, lr}}
    ldr r4, [r0]
    bl other
    adds r3, r4, #0
site:
    bl 0x{thunk:08X}
    pop {{r4}}
    pop {{r1}}
    bx r1""",
        # the word the function itself just stored
        "a store into the word before the load": SENDER.replace("ldr r3, [r0]", "str r2, [r0]\nldr r3, [r0]"),
        "a store elsewhere before the load": SENDER.replace("ldr r3, [r0]", "strb r2, [r1, #3]\nldr r3, [r0]"),
        "a store after the load": SENDER.replace("ldr r3, [r0]", "ldr r3, [r0]\nstr r2, [r1]"),
        "an SWI before the load": SENDER.replace("ldr r3, [r0]", "swi #0x0b\nldr r3, [r0]"),
        "a block store before the load": SENDER.replace("ldr r3, [r0]", "stmia r2!, {{r1}}\nldr r3, [r0]"),
        # a three-operand add of a nonzero immediate is not a copy of the object register
        "an offset copy of the object register": SENDER.replace("ldr r3, [r0]", "adds r2, r0, #4\nldr r3, [r2]"),
    }
    ADMITTED_WORDS = {
        "a copy of the object register": SENDER.replace("ldr r3, [r0]", "adds r2, r0, #0\nmovs r0, #0\n"
                                                        "ldr r3, [r2]"),
        "a mov copy": SENDER.replace("ldr r3, [r0]", "mov r12, r0\nmov r3, r12\nldr r3, [r3]"),
        # a store and a call after the site do not reach it
        "a store and a call after the site": SENDER.replace("    pop {{r1}}\n", "    str r2, [r1]\n    bl other\n"
                                                            "    pop {{r1}}\n"),
    }

    def checked(self):
        parsed = premise.parse(json.dumps(self.entry()).encode())[self.symbols["owner"]][1][0]
        return premise.check(self.prove_proof(), self.symbols["owner"], parsed)

    def test_the_word_check_refuses_every_other_value(self):
        for name, sender in self.REFUSED_WORDS.items():
            with self.subTest(name):
                self.build(sender=sender)
                with self.assertRaisesRegex(ValueError, "is not the word"):
                    self.checked()

    def test_the_word_check_names_the_call_or_store(self):
        for name, pattern in (("the object held in r4 across a call", "a call at 0x[0-9A-F]{8} lies on a path"),
                              ("a store into the word before the load", "a store at 0x[0-9A-F]{8} lies on a path"),
                              ("a store after the load", "a store at 0x[0-9A-F]{8} lies on a path"),
                              ("an SWI before the load", "a call at 0x[0-9A-F]{8} lies on a path")):
            with self.subTest(name):
                self.build(sender=self.REFUSED_WORDS[name])
                with self.assertRaisesRegex(ValueError, pattern):
                    self.checked()

    def test_the_word_check_follows_exact_copies(self):
        for name, sender in self.ADMITTED_WORDS.items():
            with self.subTest(name):
                self.build(sender=sender)
                self.assertIsNone(self.checked())

    def test_the_line_field_is_not_the_crossing_premise_field(self):
        self.assertEqual(premise.FIELD, "* buffer call-via reviewed premise")
        self.assertFalse(call_via.PREMISE_LINE.startswith(premise.FIELD + ":"))
        self.assertFalse((premise.FIELD + ":").startswith(call_via.PREMISE_LINE))
        import data_buffer_profile
        self.assertIn(premise.FIELD, data_buffer_profile.FIELDS)

    def prove_proof(self):
        return match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, call_via_targets=True,
                                     call_via_premises=json.dumps(self.entry()).encode())

    def test_the_site_must_be_the_thunk_call_of_the_row_register(self):
        self.build()
        # Checked in the walk: every row naming the site the walk reached.
        self.refused("is not `bl _call_via_r2`", self.entry(register="r2"))
        # Rows naming another site or function are never consulted by this walk; the check refuses them.
        for row, message in ((self.row(site=f"0x{self.symbols['site'] - 2:08X}"), "is not `bl _call_via_r3`"),
                             (self.row(function=f"0x{self.symbols['sender'] + 2:08X}"), "unique indexed Thumb entries"),
                             (self.row(function=f"0x{self.symbols['callback']:08X}"), "is not `bl 0x")):
            with self.subTest(message), self.assertRaisesRegex(ValueError, message):
                parsed = premise.parse(json.dumps(self.entry(row)).encode())[self.symbols["owner"]][1][0]
                premise.check(self.prove_proof(), self.symbols["owner"], parsed)

    def test_the_thunk_must_be_canonical(self):
        self.build(thunk="bx r2\nnop")
        with self.assertRaisesRegex(ValueError, "is not `bl _call_via_r3`"):
            premise.check(self.prove_proof(), self.symbols["owner"],
                          premise.parse(json.dumps(self.entry()).encode())[self.symbols["owner"]][1][0])

    def test_the_row_needs_the_walk_of_its_own_function(self):
        self.build()
        proof = self.prove_proof()
        site, call = self.symbols["site"], self.symbols["call"]
        for entered, expected in (([], None), ([(self.symbols["owner"], call)], None),
                                  ([(self.symbols["sender"], call + 2)], None),
                                  ([(self.symbols["sender"], call)], (self.symbols["callback"] + 1, ("premise", call))),
                                  ([(self.symbols["sender"], call), (self.symbols["callback"], site)], None)):
            with self.subTest(entered=entered):
                proof.call_via_entered[:] = entered
                self.assertEqual(premise.value(proof, site, 3), expected)
                self.assertIsNone(premise.value(proof, site, 2))
        proof.call_via_entered[:] = []

    def test_an_exact_value_wins_over_a_row(self):
        # A literal (the walk's own call-target fact) and a word of ROM at a fixed address (the calling
        # function's strict value): the row, which would not even pass its check here, is never consulted.
        variants = {
            "fact": SENDER.replace("ldr r3, [r0]", "ldr r3, =callback + 1").replace("bx r1", "bx r1\n.ltorg"),
            "strict": SENDER.replace("ldr r3, [r0]", "ldr r2, =table\nldr r3, [r2]").replace(
                "bx r1", "bx r1\n.align 2\ntable:\n.word callback + 1\n.ltorg"),
        }
        for name, sender in variants.items():
            with self.subTest(name):
                self.build(sender=sender)
                proof = self.prove(self.entry(target=f"0x{self.symbols['overrun'] + 1:08X}"))
                self.assertEqual(proof.call_via_premise_uses, set())
                self.assertIn(self.symbols["callback"], proof.dependencies)
                self.assertNotIn(self.symbols["overrun"], proof.dependencies)
                kinds = [line for line in call_via.lines(proof) if "_call_via_r3 = " in line]
                self.assertEqual(len(kinds), 1, kinds)
                self.assertIn("(fact;" if name == "fact" else "(in-function;", kinds[0])

    def test_malformed_entries_refuse(self):
        self.build()
        good = self.entry()
        (key, value), = good.items()
        row = value["rows"][0]
        cases = [b"not json", b"[]", json.dumps({"8000000": value}).encode(),
                 json.dumps({key: {"review": " ", "rows": value["rows"]}}).encode(),
                 json.dumps({key: {"review": REVIEW, "rows": []}}).encode(),
                 json.dumps({key: dict(value, extra=1)}).encode(),
                 json.dumps({key: {"review": REVIEW, "rows": [dict(row, extra=1)]}}).encode(),
                 json.dumps({key: {"review": REVIEW, "rows": [dict(row, register="r13")]}}).encode(),
                 json.dumps({key: {"review": REVIEW, "rows": [dict(row, object="r4")]}}).encode(),
                 json.dumps({key: {"review": REVIEW, "rows": [dict(row, offset=2)]}}).encode(),
                 json.dumps({key: {"review": REVIEW, "rows": [dict(row, offset=128)]}}).encode(),
                 json.dumps({key: {"review": REVIEW, "rows": [dict(row, offset="0")]}}).encode(),
                 json.dumps({key: {"review": REVIEW, "rows": [dict(row, call="0x800000")]}}).encode(),
                 json.dumps({key: {"review": REVIEW, "rows": value["rows"] * 2}}).encode()]
        for raw in cases:
            with self.subTest(raw=raw[:80]), self.assertRaises(ValueError):
                premise.parse(raw)
        self.assertEqual(premise.parse(None), {})

    def test_only_the_default_stack_argument_proofs_take_entries(self):
        self.build()
        raw = json.dumps(self.entry()).encode()

        class Other(match.BufferCallProof):
            pass
        for make in (lambda: Other(self.rom, self.mapping, stack_arguments=True, call_via_targets=True,
                                   call_via_premises=raw),
                     lambda: match.BufferCallProof(self.rom, self.mapping, call_via_targets=True,
                                                   call_via_premises=raw),
                     lambda: match.BufferCallProof(self.rom, self.mapping, stack_arguments=True,
                                                   call_via_premises=raw)):
            with self.assertRaisesRegex(ValueError, "call-via premises require"):
                make()
        self.assertTrue(premise.applies(match.FunctionBufferCallProof(
            self.rom, self.mapping, stack_arguments=True, call_via_targets=True, call_via_premises=raw)))
        self.assertFalse(premise.applies(match.BufferCallProof(
            self.rom, self.mapping, stack_arguments=True, call_via_targets=True)))

    def test_an_aborted_pass_leaves_no_use(self):
        self.build()
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, call_via_targets=True,
                                      call_via_premises=json.dumps(self.entry()).encode())
        saved = proof._snapshot_ledgers()
        proof.call_via_premise_uses.add((1, 2, 3))
        self.assertEqual(proof._premised_since(saved), ["call_via_premise_uses"])
        proof._restore_ledgers(saved)
        self.assertEqual(proof.call_via_premise_uses, set())

    def test_the_entered_walks_unwind_after_a_refusal(self):
        self.build()
        proof = match.BufferCallProof(self.rom, self.mapping, stack_arguments=True, loop_replay=True,
                                      call_via_targets=True,
                                      call_via_premises=json.dumps(self.entry(
                                          target=f"0x{self.symbols['overrun'] + 1:08X}")).encode())
        body = self.rom[:self.symbols["owner_end"] - BASE]
        with self.assertRaises(ValueError):
            match.verify_leaf_instructions(body, BASE, True, buffer_proof=proof, call_resolver=proof.target,
                                           incoming_narrow_reads=True)
        self.assertEqual(proof.call_via_entered, [])

    # Mutants -------------------------------------------------------------------

    def test_without_the_row_lookup_the_call_refuses(self):
        self.build()
        with patch.object(premise, "value", lambda *args: None), self.assertRaises(ValueError):
            self.prove(self.entry())

    def test_without_the_check_a_wrong_row_would_pass(self):
        self.build()
        with patch.object(premise, "check", lambda proof, function, row: None):
            self.prove(self.entry(offset=4))      # the check is what refuses it

    def test_without_the_entered_walk_a_row_would_apply_to_another_call(self):
        self.build(second=SECOND)
        rows = self.entry()
        real = premise.value

        def any_call(proof, site, register):
            entered, proof.call_via_entered[:] = list(proof.call_via_entered), [
                (walked, self.symbols["call"]) for walked, _ in proof.call_via_entered]
            try:
                return real(proof, site, register)
            finally:
                proof.call_via_entered[:] = entered
        with patch.object(premise, "value", any_call):
            self.prove(rows)                      # the entering call is what refuses it


def _keyword_calls():
    """(file, line, callee text, {keyword: value node}) for every call in the kit's tools."""
    import ast
    for path in sorted((ROOT / "tools").glob("*.py")):
        for node in ast.walk(ast.parse(path.read_text())):
            if isinstance(node, ast.Call):
                yield (path.name, node.lineno, ast.unparse(node.func),
                       {keyword.arg: keyword.value for keyword in node.keywords})


class WiringTests(unittest.TestCase):
    def test_every_construction_with_fresh_blocks_takes_the_call_via_premises(self):
        # The reviewed call-via premise entries go where the fresh-block entries go, under the same
        # condition: the default route's proofs that take call-via targets, and their replays.  The one
        # call that takes them without fresh-block entries is the owner switch's issuance (next test).
        import ast
        found = []
        for name, line, callee, keywords in _keyword_calls():
            if "fresh_blocks" not in keywords and "call_via_premises" not in keywords:
                continue
            found.append((name, line))
            with self.subTest(path=name, line=line):
                self.assertIn("call_via_premises", keywords)
                if "fresh_blocks" not in keywords:
                    self.assertEqual((name, callee), ("match.py", "data_buffer.prove"))
                    self.assertIn("switch_relocations", keywords)
                    continue
                fresh, premises = keywords["fresh_blocks"], keywords["call_via_premises"]
                if isinstance(fresh, ast.IfExp):
                    self.assertIsInstance(premises, ast.IfExp)
                    self.assertEqual(ast.dump(premises.test), ast.dump(fresh.test))
                    self.assertIsInstance(premises.orelse, ast.Constant)
                    self.assertIsNone(premises.orelse.value)
                else:
                    self.assertNotIsInstance(premises, ast.IfExp)
        self.assertEqual(len(found), 10, found)

    def test_every_data_buffer_proof_issued_or_replayed_takes_the_call_via_premises(self):
        # data_buffer_profile.verify_source replays every route with the entry file, so every issuance
        # passes it too, the owner switch's included: a report issued without the rows would be refused
        # by its own replay wherever a row applies.
        import ast
        proves = [(name, keywords) for name, _, callee, keywords in _keyword_calls()
                  if (name, callee) in (("match.py", "data_buffer.prove"), ("data_buffer_profile.py", "prove"))]
        self.assertEqual(sorted(name for name, _ in proves), ["data_buffer_profile.py"] + ["match.py"] * 3)
        for name, keywords in proves:
            with self.subTest(path=name):
                self.assertIn("call_via_premises", keywords)
                self.assertNotIsInstance(keywords["call_via_premises"], ast.IfExp)

    def test_every_function_buffer_replay_passes_both_files(self):
        import ast
        calls = []
        for path in sorted((ROOT / "tools").glob("*.py")):
            for node in ast.walk(ast.parse(path.read_text())):
                if isinstance(node, ast.Call) and getattr(node.func, "id", None) == "verify_function_buffers":
                    calls.append((path.name, len(node.args)))
        self.assertEqual(sorted(calls), [("match.py", 8), ("match_evidence.py", 8)])


class IssuingCopyTests(unittest.TestCase):
    def test_proofs_of_the_issuing_copy_of_match_take_the_rule(self):
        # match.py issues reports as __main__ loaded from its own file and replays them as the imported
        # match: proofs of both count (call_via_target_profile.kit_match).  Only the definitions are run.
        import types
        main = sys.modules["__main__"]
        copy = types.ModuleType("__main__")
        copy.__file__ = match.__file__
        source = Path(match.__file__).read_text().replace('if __name__ == "__main__":', "if False:")
        sys.modules["__main__"] = copy
        try:
            exec(compile(source, match.__file__, "exec"), copy.__dict__)
            for kind in ("BufferCallProof", "FunctionBufferCallProof"):
                with self.subTest(kind):
                    proof = getattr(copy, kind)(bytes(0x1000), "[]", stack_arguments=True, call_via_targets=True,
                                                call_via_premises=b"{}")
                    self.assertTrue(premise.applies(proof))
                    self.assertFalse(premise.applies(getattr(copy, kind)(bytes(0x1000), "[]", stack_arguments=True)))
        finally:
            sys.modules["__main__"] = main


OWNER_C = """typedef unsigned short u16;
extern void func_08000400(void *task, u16 *message);
void func_08000200(void *task)
{
    u16 message[4];

    message[0] = 0x103;
    func_08000400(task, message);
}
"""
NATIVE_SENDER = f"push {{lr}}\nadds r2, r0, #0\nadds r2, #0x18\nldr r3, [r0]\nbl 0x{R3:08X}\npop {{r1}}\nbx r1"
NATIVE_CALLBACK = "movs r2, #1\nstrh r2, [r1]\nbx lr"
# A typed-data owner with its own guarded jump table (owner_switch_buffer_profile), whose case 0 sends the
# message: match.py issues it through the owner switch's data-buffer proof.
SWITCH_OWNER_C = """typedef unsigned short u16;
extern u16 data_02000000[];
extern void func_08000400(void *task, u16 *message);
int func_08000200(int phase, void *task)
{
    u16 message[4];

    switch (phase) {
    case 0:
        message[0] = 0x103;
        func_08000400(task, message);
        return message[0];
    case 1:
        data_02000000[0] = 5;
        return 1;
    case 2:
        data_02000000[1] = 6;
        return 3;
    case 3:
        return 7;
    case 4:
        data_02000000[1] = 3;
        return 2;
    }
    return 0;
}
"""

try:
    from test_data_buffer_calls import A, build as data_buffer_tree, run as run_match, tools_present
    from test_call_via_targets import index_thunks
    import match_evidence
except ImportError:            # pragma: no cover - the sibling fixtures are part of the suite
    tools_present = lambda: False


def _bl_to(rom, start, length, target):
    from capstone import Cs, CS_ARCH_ARM, CS_MODE_THUMB
    found = [i.address for i in Cs(CS_ARCH_ARM, CS_MODE_THUMB).disasm(rom[start - BASE:start - BASE + length], start)
             if i.mnemonic == "bl" and int(i.op_str.lstrip("#"), 16) == target]
    assert len(found) == 1, found
    return found[0]


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class SubprocessTests(unittest.TestCase):
    def test_the_row_applies_on_the_owner_switch_route(self):
        # The owner's own jump table goes through match.py's owner-switch data-buffer issuance; the report's
        # replay (data_buffer_profile.verify_source) reads the entry file on every route, so the issuance
        # must as well.  Linked with the owner's table as test_owner_switch_buffers.build_switch links it.
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        real = match.link_calls

        def with_switch(*args, **kwargs):
            if len(args) < 11 and "switch_relocations" not in kwargs:
                kwargs.update(switch_relocations={}, allow_switch_data=True)
            return real(*args, **kwargs)

        with tempfile.TemporaryDirectory(prefix="call_via_premise_switch_", dir=scratch) as directory:
            with patch.object(match, "link_calls", with_switch):
                root = index_thunks(data_buffer_tree(Path(directory) / "tree", SWITCH_OWNER_C,
                                                     [("func_08000400", NATIVE_SENDER),
                                                      ("func_08000500", NATIVE_CALLBACK)], large=True))
            code, output, text = run_match(root)
            self.assertNotEqual(code, 0, output[-2000:])          # no row: the call-via call refuses
            rom = (root / "baserom.bin").read_bytes()
            call = _bl_to(rom, A, 0x100, 0x08000400)
            site = _bl_to(rom, 0x08000400, 0x20, R3)
            entry = {f"0x{A:08X}": {"review": REVIEW, "rows": [{
                "call": f"0x{call:08X}", "function": "0x08000400", "site": f"0x{site:08X}", "register": "r3",
                "object": "r0", "offset": 0, "target": "0x08000501"}]}}
            (root / "config/call_via_premises.json").write_text(json.dumps(entry))
            code, output, text = run_match(root)
            self.assertEqual(code, 0, output[-2000:])
            self.assertIn("* buffer owner switch: ", text)
            lines = [line for line in text.splitlines() if line.startswith(premise.FIELD + ":")]
            self.assertEqual(len(lines), 1, text)
            self.assertIn(f"entered from 0x{call:08X} in 0x{A:08X}", lines[0])
            with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
                self.assertTrue(match_evidence.report_matches(text, root, A))
                edited = "".join(line + "\n" for line in text.splitlines() if not line.startswith(premise.FIELD))
                self.assertFalse(match_evidence.report_matches(edited, root, A))
                (root / "config/call_via_premises.json").write_text("{}")
                self.assertFalse(match_evidence.report_matches(text, root, A))

    def test_the_row_applies_at_issuance_and_in_replay(self):
        # match.py as a subprocess issues the report as __main__ on the plain stack-argument route; the
        # replay fails without the premise line, with another review text or without the row.
        from capstone import Cs, CS_ARCH_ARM, CS_MODE_THUMB
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="call_via_premise_sub_", dir=scratch) as directory:
            root = index_thunks(data_buffer_tree(Path(directory) / "tree", OWNER_C,
                                                 [("func_08000400", NATIVE_SENDER),
                                                  ("func_08000500", NATIVE_CALLBACK)], large=True))
            code, output, text = run_match(root)
            self.assertNotEqual(code, 0, output[-2000:])          # no row: the call-via call refuses
            rom = (root / "baserom.bin").read_bytes()
            owner = list(Cs(CS_ARCH_ARM, CS_MODE_THUMB).disasm(rom[A - BASE:A - BASE + 0x40], A))
            call = next(i.address for i in owner if i.mnemonic == "bl")
            sender = list(Cs(CS_ARCH_ARM, CS_MODE_THUMB).disasm(rom[0x400:0x420], 0x08000400))
            site = next(i.address for i in sender if i.mnemonic == "bl")
            entry = {f"0x{A:08X}": {"review": REVIEW, "rows": [{
                "call": f"0x{call:08X}", "function": "0x08000400", "site": f"0x{site:08X}", "register": "r3",
                "object": "r0", "offset": 0, "target": "0x08000501"}]}}
            (root / "config/call_via_premises.json").write_text(json.dumps(entry))
            code, output, text = run_match(root)
            self.assertEqual(code, 0, output[-2000:])
            lines = [line for line in text.splitlines() if line.startswith(premise.FIELD + ":")]
            self.assertEqual(len(lines), 1, text)
            self.assertIn(f"`{premise.SCHEMA}`", lines[0])
            with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
                self.assertTrue(match_evidence.report_matches(text, root, A))
                edited = "".join(line + "\n" for line in text.splitlines() if not line.startswith(premise.FIELD))
                self.assertFalse(match_evidence.report_matches(edited, root, A))
                entry[f"0x{A:08X}"]["review"] = REVIEW + " Changed."
                (root / "config/call_via_premises.json").write_text(json.dumps(entry))
                self.assertFalse(match_evidence.report_matches(text, root, A))
                (root / "config/call_via_premises.json").write_text("{}")
                self.assertFalse(match_evidence.report_matches(text, root, A))


if __name__ == "__main__":
    unittest.main()
