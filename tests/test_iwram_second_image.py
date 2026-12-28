"""Call-via calls into the second IWRAM image: the code part of a block a task copies (iwram_image_profile).

The fixture is test_iwram_image's, with the block's copier at its pinned address and a block of variables, five
routines and a table.  The last test derives the image from the game's bytes in ``FFTA_ROM`` (skipped without it).
"""
import hashlib
import json
import os
from pathlib import Path
import struct
import sys
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "tests")]
import match
import callee_saved_watch as watch
import iwram_image_profile as iwram
import test_iwram_image as boot

BASE, R2 = match.ROM_BASE, boot.R2
BLOCK, BLOCK_ROM, SECOND_TABLE = 0x03005F28, 0x08030000, 0x08020100
CALLEE = 0x08038000                          # a ROM function
VARIABLES = 16
ROUTINES = ("two_clear", "two_far", "two_r4", "two_calls", "two_unlisted")
SECOND = f"""two_start:
    .space {VARIABLES}
two_clear:
    push {{lr}}
    adds r2, r0, #0
    cmp r1, #0
    ble 2f
1:  movs r0, #0
    strb r0, [r2]
    adds r2, #1
    subs r1, #1
    bgt 1b
2:  pop {{r0}}
    bx r0
two_far:
    movs r0, #0
    str r0, [r3, #64]
    bx lr
two_r4:
    movs r4, #1
    bx lr
two_calls:
    push {{lr}}
    bl two_clear
    pop {{r0}}
    bx r0
two_unlisted:
    movs r0, #0
    bx lr
two_table:
    .balign 4
    .word 1, 2
two_end:
"""
BOOT_CALL = f"ldr r0, =0x{boot.TABLE:08X}\nldr r2, [r0]\nldr r0, =0x02000000\nmovs r1, #8\nbl 0x{R2:08X}\n"


def assembly(owner_body, *, copier="", block=f"0x{BLOCK:08X}", control="((two_end - two_start) / 2)", callee="nop"):
    text = boot.assembly(owner_body)
    words = "".join(f".word 0x{BLOCK:08X} + ({name} - two_start) + 1\n" for name in ROUTINES)
    second = f""".org 0x{SECOND_TABLE - BASE:x}
{words}
.org 0x{BLOCK_ROM - BASE:x}
{SECOND}
.org 0x{CALLEE - BASE:x}
callee:
{callee}
callee_end:
.org 0x{iwram.INSTALLER - BASE:x}
installer:
    push {{lr}}
    ldr r2, =two_control
    ldr r0, =two_start
    ldr r1, ={block}
    {copier or 'nop'}
    ldr r2, two_control
.org 0x{iwram.INSTALL_SITE - BASE:x}
    bl cpuset
    pop {{r1}}
    bx r1
    .ltorg
    .balign 4
two_control:
    .word {control}
"""
    before = ".org 0x14186C\n"
    assert text.count(before) == 1
    names = ", ".join(("callee", "callee_end", "two_start", "two_end", "two_table", *ROUTINES))
    return text.replace(before, second + before).replace(".global owner,", f".global {names}, owner,")


def owner(entry="two_clear", *, first="", after="movs r3, #0\nstr r3, [sp]", load=None):
    """A frame address is live in R3 across a call through R2, read from the second table's word for ``entry``."""
    fetch = f"ldr r0, =0x{SECOND_TABLE:08X}\nldr r2, [r0, #{4 * ROUTINES.index(entry)}]" if load is None else \
        f"ldr r2, ={load}"
    return (f"push {{r4, lr}}\nsub sp, #8\n{first}mov r3, sp\n{fetch}\nldr r0, =0x02000000\nmovs r1, #8\n"
            f"bl 0x{R2:08X}\n{after}\nadd sp, #8\npop {{r4}}\npop {{r0}}\nbx r0\n.ltorg")


@unittest.skipUnless(boot.IwramImageTests, "ARM binutils required")
class SecondImageTests(unittest.TestCase):
    def setUp(self):
        boot.IwramImageTests.setUp(self)
        self.with_second = iwram.second_activated()          # the retry's walk, unless a test leaves it
        self.with_second.__enter__()
        self.addCleanup(self.leave)

    def leave(self):
        """Walk as before the retry from here on."""
        if self.with_second is not None:
            self.with_second.__exit__(None, None, None)
            self.with_second = None

    build_text = boot.IwramImageTests.build_text
    prove = boot.IwramImageTests.prove

    def build(self, owner_body, **options):
        (self.root / "f.s").write_text(assembly(owner_body, **options))
        self.build_text()
        at = lambda name: self.symbols[name] & ~1
        ends = [*(at(name) for name in ROUTINES[1:]), at("two_table")]
        self.rows = {name: dict(rom=f"0x{at(name):08X}", end=f"0x{end:08X}", mode="thumb")
                     for name, end in zip(ROUTINES, ends) if name != "two_unlisted"}
        self.entries += self.rows.values()

    def walk(self, owner_body, **options):
        self.build(owner_body, **options)
        return self.prove()

    def runs_at(self, name):
        return BLOCK + (self.symbols[name] & ~1) - BLOCK_ROM

    def second(self):
        return iwram.derive_second(bytes(self.rom), self.entries)

    # ---- the derivation ------------------------------------------------------------------------

    def test_only_the_code_part_is_an_image(self):
        self.build(owner())
        image = self.second()
        # Neither the variables before the first routine nor what follows the last indexed one.
        self.assertEqual((image.destination, image.source), (BLOCK + VARIABLES, BLOCK_ROM + VARIABLES))
        self.assertEqual(image.end, self.runs_at("two_unlisted"))
        self.assertEqual(image.routines, {self.runs_at(name) for name in ROUTINES if name != "two_unlisted"})
        code = bytes(self.rom[image.source - BASE:image.source - BASE + image.length])
        self.assertEqual(image.evidence["sha256"], hashlib.sha256(code).hexdigest())
        self.assertEqual(image.evidence["entries"], [[SECOND_TABLE + 4 * n, self.runs_at(name) + 1]
                                                     for n, name in enumerate(ROUTINES) if name != "two_unlisted"])
        for address in (BLOCK, BLOCK + VARIABLES - 2, image.destination + 2, image.end):
            self.assertFalse(image.names(address), hex(address))

    def test_every_part_of_the_copy_is_checked(self):
        self.build(owner())
        self.second()
        site = iwram.INSTALL_SITE - BASE
        good = bytes(self.rom)
        for what, offset, value, message in (
                ("a branch before the call", site - 6, 0xE7FE, "does not run straight"),
                ("a return before the call", site - 6, 0x4770, "does not run straight"),
                ("no call at the site", site, 0x46C0, "")):
            with self.subTest(what), self.assertRaisesRegex(ValueError, message):
                self.rom = bytearray(good)
                struct.pack_into("<H", self.rom, offset, value)
                self.second()
        for what, options, message in (
                ("a call before it", dict(copier="bl leaf"), "does not run straight"),
                ("a fill", dict(control="0x01000010"), "not a plain copy"),
                ("an empty copy", dict(control="0"), "not a ROM source and an IWRAM destination"),
                ("a copy to EWRAM", dict(block="0x02000000"), "not a ROM source and an IWRAM destination"),
                ("an unknown source", dict(copier="ldr r0, [r1]"), "literal constants"),
                ("a copy over the boot image", dict(block=f"0x{boot.DESTINATION - 8:08X}"), "beside it"),
                ("a copy that ends in it", dict(block=f"0x{boot.DESTINATION - 40:08X}"), "beside it")):
            with self.subTest(what):
                self.build(owner(), **options)
                with self.assertRaisesRegex(ValueError, message):
                    self.second()

    def test_the_index_rows_of_the_block_are_checked(self):
        self.build(owner())
        plain = [row for row in self.entries if row not in self.rows.values()]
        with self.assertRaisesRegex(ValueError, "no indexed Thumb routine"):
            iwram.derive_second(bytes(self.rom), plain)
        end = self.symbols["two_end"]
        for size, good in ((0, True), (2, False)):
            past = dict(self.rows["two_calls"], end=f"0x{end + size:08X}")
            with self.subTest(past=size):
                if good:
                    self.assertEqual(iwram.derive_second(bytes(self.rom), [*plain, past]).end, BLOCK + end - BLOCK_ROM)
                else:
                    with self.assertRaisesRegex(ValueError, "no indexed Thumb routine"):
                        iwram.derive_second(bytes(self.rom), [*plain, past])
        arm = dict(self.rows["two_clear"], mode="arm")
        self.assertEqual(iwram.derive_second(bytes(self.rom), [*plain, arm, self.rows["two_r4"]]).routines,
                         {self.runs_at("two_r4")})

    def test_without_the_boot_image_there_is_no_second(self):
        self.build(owner())
        self.rom[0:4] = struct.pack("<I", 0xEA00002F)
        with self.assertRaisesRegex(ValueError, "needs the boot image"):
            self.second()
        with self.assertRaisesRegex(ValueError, "non-leaf indirect control flow"):
            self.prove()

    # ---- a call --------------------------------------------------------------------------------

    def test_a_call_is_walked_over_the_copied_bytes(self):
        proof = self.walk(owner())
        clear = self.runs_at("two_clear")
        self.assertEqual({target for _, target in proof.iwram_image_calls}, {clear})
        image = self.second()
        start = image.source - BASE
        self.assertEqual(proof.dependencies[clear], bytes(self.rom[start:start + image.length]))
        line, = iwram.lines(proof)
        self.assertTrue(line.startswith(f"{iwram.FIELD}: `{iwram.SECOND_NAME}` 0x{image.destination:08X}-"), line)
        self.assertIn(f"-> 0x{clear:08X}; ", line)
        self.assertTrue(line.endswith(f"premise: {iwram.SECOND_PREMISE}"), line)
        self.assertNotIn(iwram.POLICY_NAME, line)
        self.assertIn(line, proof.loop_replay_lines())

    def test_the_copied_bytes_are_checked_by_the_buffer_rules(self):
        with self.assertRaisesRegex(ValueError, "outside allocated local words"):
            self.walk(owner("two_far"))
        self.walk(owner("two_far", after="movs r3, #0").replace("mov r3, sp\n", "movs r3, #0\n"))

    def test_the_callee_saved_check_walks_it_too(self):
        # A frame address is in R4 across the call: two_r4 destroys it, two_clear keeps it.
        body = lambda entry: owner(entry, first="mov r4, sp\n", after="movs r3, #0\nstr r3, [r4]")
        self.walk(body("two_clear"))
        with self.assertRaisesRegex(ValueError, "r4|R4|callee"):
            self.walk(body("two_r4"))

    def test_only_a_routines_entry_is_a_target(self):
        self.build(owner())
        at = self.runs_at
        targets = {"the entry (control)": (at("two_clear") + 1, True), "a mirror of it": (at("two_clear") + 0x8001, True),
                   "ARM": (at("two_clear"), False), "inside a routine": (at("two_clear") + 3, False),
                   "a routine with no row": (at("two_unlisted") + 1, False), "a variable": (BLOCK + 1, False),
                   "the table": (at("two_table") + 1, False)}
        for what, (value, admitted) in targets.items():
            with self.subTest(what):
                self.build(owner(load=f"0x{value:08X}"))
                if admitted:
                    self.prove()
                else:
                    with self.assertRaisesRegex(ValueError, "non-leaf indirect control flow"):
                        self.prove()

    def test_the_policy_switch_restores_the_refusal(self):
        self.build(owner())
        self.prove()
        with patch.object(iwram.POLICY, "enabled", False), \
                self.assertRaisesRegex(ValueError, "non-leaf indirect control flow"):
            self.prove()

    def test_a_call_between_two_routines_refuses(self):
        with self.assertRaisesRegex(ValueError, "not unique aligned Thumb ROM code"):
            self.walk(owner("two_calls"))

    def test_a_call_to_a_routine_the_walk_has_already_named_is_followed(self):
        name = lambda entry: (f"mov r3, sp\nldr r0, =0x{SECOND_TABLE:08X}\nldr r2, [r0, #{4 * ROUTINES.index(entry)}]\n"
                              f"ldr r0, =0x02000000\nmovs r1, #8\nbl 0x{R2:08X}\n")
        proof = self.walk(owner("two_calls", first=name("two_clear")))
        self.assertLessEqual({self.runs_at("two_clear"), self.runs_at("two_calls")}, set(proof.dependencies))
        with self.assertRaisesRegex(ValueError, "not unique aligned Thumb ROM code"):
            self.walk(owner("two_clear", first=name("two_calls")))          # named only afterwards

    def test_the_callee_saved_check_refuses_a_call_between_two_routines(self):
        # The check in its mode that walks image code, on a ROM callee that calls the routine while its caller holds a
        # frame address in R4.
        for entry, message in (("two_clear", None), ("two_calls", "watched registers reach a call target that is not "
                                                                  "unique aligned Thumb code")):
            with self.subTest(entry):
                self.build(owner(), callee=(
                    f"push {{r4, lr}}\nldr r0, =0x{SECOND_TABLE:08X}\nldr r2, [r0, #{4 * ROUTINES.index(entry)}]\n"
                    f"ldr r0, =0x02000000\nmovs r1, #8\nmovs r3, #0\nbl 0x{R2:08X}\npop {{r4}}\npop {{r0}}\nbx r0\n.ltorg"))
                self.entries.append(dict(rom=f"0x{CALLEE:08X}", end=f"0x{self.symbols['callee_end']:08X}", mode="thumb"))
                proof = match.BufferCallProof(bytes(self.rom), json.dumps(self.entries).encode(), stack_arguments=True,
                                              call_via_targets=True)
                checker = watch.checker_for(proof)
                checker._image_mode(True)
                if message is None:
                    self.assertEqual(checker._call(CALLEE, {4}), {})
                    self.assertEqual({target for _, target in proof.iwram_image_watch_calls}, {self.runs_at(entry)})
                else:
                    with self.assertRaisesRegex(ValueError, message):
                        checker._call(CALLEE, {4})

    # ---- the retry -----------------------------------------------------------------------------

    def wanted(self, run):
        """(what ``run`` returned or its refusal, the routines of the second image a walk met on the way)."""
        token = iwram._WANTED.set([])
        try:
            try:
                return run(), iwram._WANTED.get()
            except ValueError as error:
                return str(error), iwram._WANTED.get()
        finally:
            iwram._WANTED.reset(token)

    def test_without_the_retry_the_image_does_not_count(self):
        self.build(owner())
        self.leave()
        refusal, wanted = self.wanted(self.prove)
        self.assertIn("non-leaf indirect control flow", refusal)
        self.assertEqual(set(wanted), {self.runs_at("two_clear")})
        with patch.object(iwram, "derived_second", return_value=None):
            self.assertEqual(self.wanted(self.prove), (refusal, []))                  # as without the rule

    def test_an_admitted_function_keeps_its_proof(self):
        # As in 0808F414: a callee, called while R4 holds a frame address, passes the callee-saved check only in the
        # check's second mode, and that mode walks on through the caller to a call into the second image.
        callee = boot.IwramImageTests.FORGOTTEN_CALLBACK + "\n.balign 4\n.global func_cb\nfunc_cb:\nbx lr"
        body = (f"push {{r4, lr}}\nsub sp, #8\nmov r4, sp\nbl callee\nmovs r3, #0\n"
                f"ldr r0, =0x{SECOND_TABLE:08X}\nldr r2, [r0]\nldr r0, =0x02000000\nmovs r1, #8\nbl 0x{R2:08X}\n"
                "movs r3, #0\nstr r3, [r4]\nadd sp, #8\npop {r4}\npop {r0}\nbx r0\n.ltorg")
        self.build(body, callee=callee)
        inner, end = self.symbols["func_cb"] & ~1, self.symbols["callee_end"]
        self.entries += [dict(rom=f"0x{CALLEE:08X}", end=f"0x{inner:08X}", mode="thumb"),
                         dict(rom=f"0x{inner:08X}", end=f"0x{end:08X}", mode="thumb")]
        stated = lambda proof: (proof.fingerprint(), proof.loop_replay_lines(), watch.premise_lines(proof))
        forced = self.prove()
        self.leave()
        proof, wanted = self.wanted(self.prove)
        with patch.object(iwram, "derived_second", return_value=None):
            before = stated(self.prove())
        self.assertEqual(stated(proof), before)
        self.assertEqual(set(wanted), {self.runs_at("two_clear")})
        self.assertFalse(iwram.second_stated("\n".join(iwram.lines(proof))))
        # The control: with the image from the start, the same function would state its premise.
        self.assertTrue(iwram.second_stated("\n".join(iwram.lines(forced))))

    def test_only_the_default_routes_proofs_take_the_image(self):
        self.build(owner())
        make = lambda **options: match.BufferCallProof(bytes(self.rom), json.dumps(self.entries).encode(), **options)
        value = self.runs_at("two_clear") + 1
        self.assertEqual(iwram.name(make(stack_arguments=True, call_via_targets=True), value), value - 1)
        self.assertIsNone(iwram.name(make(stack_arguments=True), value))
        self.assertEqual(iwram.name(make(stack_arguments=True), boot.DESTINATION + 1), boot.DESTINATION)

    def test_when_the_whole_proof_runs_again(self):
        self.leave()
        runs = []

        def main(outcomes, wants):
            def run():
                active, outcome = iwram.second_active(), outcomes[len(runs)]
                runs.append(active)
                if wants and not active:
                    iwram._WANTED.get().append(self.id())
                if isinstance(outcome, BaseException):
                    raise outcome
                return outcome
            return run
        refused = lambda text: SystemExit(iwram.REFUSED + text)
        for what, outcomes, wants, result, passes in (
                ("admitted", [0], True, 0, [False]), ("different bytes", [1], True, 1, [False]),
                ("refused, no call into the image", [refused("a")], False, iwram.REFUSED + "a", [False]),
                ("refused, then admitted", [refused("a"), 0], True, 0, [False, True]),
                ("refused twice", [refused("a"), refused("b")], True,
                 f"{iwram.REFUSED}a", [False, True]),
                ("another exit", [SystemExit("no such address")], True, "no such address", [False]),
                ("a clean exit", [SystemExit(0)], True, 0, [False]),
                ("a clean exit of the retry", [refused("a"), SystemExit(0)], True, 0, [False, True])):
            with self.subTest(what):
                runs.clear()
                try:
                    found = iwram.with_second_retry(main(outcomes, wants))
                except SystemExit as stop:
                    found = stop.code
                self.assertEqual((found, runs), (result, passes))
                self.assertFalse(iwram.second_active())
                self.assertIsNone(iwram._WANTED.get())

    def test_which_reports_replay_with_the_image(self):
        proof = self.walk(owner())
        line, = iwram.lines(proof)
        self.assertTrue(iwram.second_stated(f"# match report\n{line}\n"))
        self.assertFalse(iwram.second_stated(f"# match report\n{line.replace(iwram.SECOND_NAME, iwram.POLICY_NAME)}\n"))
        self.assertFalse(iwram.second_stated(f"# match report\ntext {line}\n"))

    def test_match_py_and_the_replay_use_the_retry(self):
        import runpy
        runs = []
        with patch.object(iwram, "with_second_retry", lambda main: runs.append(main.__name__) or 0), \
                self.assertRaises(SystemExit) as stop:
            runpy.run_path(str(ROOT / "tools" / "match.py"), run_name="__main__")
        self.assertEqual((stop.exception.code, runs), (0, ["main"]))
        import library_units
        import match_evidence
        line, = iwram.lines(self.walk(owner()))
        self.leave()
        verdict = "* verdict: **MATCH - byte identical**\n"
        for report, expected in ((f"{verdict}{line}\n", [True]), (verdict, [False])):
            runs.clear()
            with patch.object(match_evidence, "valid_match_verdict", return_value=True), \
                    patch.object(library_units, "report_admitted",
                                 lambda *_: runs.append(iwram.second_active())):
                self.assertFalse(match_evidence._report_matches(report, self.root, 0x08000000))
            self.assertEqual(runs, expected)
        self.assertFalse(iwram.second_active())

    # ---- the record ----------------------------------------------------------------------------

    def test_each_image_states_its_own_calls_and_premise(self):
        both = self.walk(owner(first="mov r3, sp\n" + BOOT_CALL))
        first, second = iwram.lines(both)
        self.assertIn(f"`{iwram.POLICY_NAME}`", first)
        self.assertTrue(first.endswith(iwram.PREMISE))
        self.assertIn(f"`{iwram.SECOND_NAME}`", second)
        self.assertTrue(second.endswith(iwram.SECOND_PREMISE))
        self.assertEqual([item["calls"][0][1] for item in iwram.records(both)],
                         [boot.DESTINATION, self.runs_at("two_clear")])
        self.assertEqual([len(item["calls"]) for item in iwram.records(both)], [1, 1])

    def test_a_report_with_boot_calls_only_keeps_its_record(self):
        proof = self.walk(owner(first="mov r3, sp\n" + BOOT_CALL).split("mov r3, sp\nldr r0, =0x0802010")[0] +
                          "movs r3, #0\nstr r3, [sp]\nadd sp, #8\npop {r4}\npop {r0}\nbx r0\n.ltorg")
        record = json.loads(iwram.fingerprint_payload(proof))
        self.assertEqual(record["policy"], iwram.POLICY_NAME)
        self.assertEqual(set(record), {"policy", "path", "source", "destination", "length", "unit", "sha256", "words",
                                       "premise", "calls"})
        self.assertEqual(len(iwram.lines(proof)), 1)

    def test_the_fingerprint_binds_the_second_record(self):
        proof = self.walk(owner())
        bound, evidence = proof.fingerprint(), iwram.second(proof).evidence
        for key, value in (("sha256", "0" * 64), ("words_sha256", "0" * 64), ("entries", []), ("copy", [0, 0, 0])):
            with self.subTest(key), patch.dict(evidence, {key: value}):
                self.assertNotEqual(proof.fingerprint(), bound)
        with patch.object(iwram, "SECOND_PREMISE", iwram.SECOND_PREMISE + "."):
            self.assertNotEqual(proof.fingerprint(), bound)
        self.assertEqual(proof.fingerprint(), bound)


@unittest.skipUnless(os.environ.get("FFTA_ROM") and Path(os.environ["FFTA_ROM"]).is_file(), "FFTA_ROM required")
class GameTests(unittest.TestCase):
    def test_the_games_second_copy(self):
        rom = Path(os.environ["FFTA_ROM"]).read_bytes()
        rows = [(0x08A38D24, 0x08A38E9E), (0x08A39720, 0x08A39734), (0x08A398B8, 0x08A398DC),
                (iwram.CPUSET, iwram.CPUSET + 4)]
        image = iwram.derive_second(rom, [dict(rom=f"0x{a:08X}", end=f"0x{b:08X}", mode="thumb") for a, b in rows])
        self.assertEqual((image.destination, image.end, image.source), (0x03006170, 0x03006D28, 0x08A38D24))
        self.assertEqual(image.evidence["copy"], [0x08A38ADC, 0x03005F28, 0xE40])
        self.assertEqual(image.evidence["entries"],
                         [[0x0839401C, 0x03006171], [0x08394038, 0x03006B6D], [0x08394054, 0x03006D05]])
        table = struct.unpack_from("<15I", rom, 0x39401C)
        self.assertTrue(all(word & 1 and image.contains(word & ~1) for word in table))
        # No other place in the ROM holds one of the table's words, aligned or not.
        self.assertEqual([rom.count(struct.pack("<I", word)) for word in table], [1] * 15)


class RouteCompositionTests(unittest.TestCase):
    """Current route ordering and replay switches, without a compiler fixture."""

    def run_route(self, outcomes, wanted=True):
        import route_levels
        self.runs = []

        def main():
            state = (route_levels.active(), iwram.second_active())
            self.runs.append(state)
            if wanted and iwram._WANTED.get() is not None:
                iwram._WANTED.get().append(0x03006170)
            outcome = outcomes[state]
            if isinstance(outcome, BaseException):
                raise outcome
            return outcome

        try:
            return route_levels.run(lambda: iwram.with_second_retry(main))
        finally:
            self.assertEqual((route_levels.active(), iwram.second_active(), iwram._WANTED.get()), (0, False, None))

    def test_first_admission_and_image_admission(self):
        self.assertEqual(self.run_route({(0, False): 0}), 0)
        self.assertEqual(self.runs, [(0, False)])
        self.assertEqual(self.run_route({(0, False): SystemExit(iwram.REFUSED + "image"), (0, True): 0}), 0)
        self.assertEqual(self.runs, [(0, False), (0, True)])

    def test_existing_level_runs_without_the_image(self):
        first = SystemExit(iwram.REFUSED + "default stack-index retry: first")
        self.assertEqual(self.run_route({(0, False): first, (0, True): SystemExit(iwram.REFUSED + "second"),
                                        (1, False): 0}), 0)
        self.assertEqual(self.runs, [(0, False), (0, True), (1, False)])
        self.assertEqual(self.run_route({(0, False): first, (1, False): 0}, wanted=False), 0)
        self.assertEqual(self.runs, [(0, False), (1, False)])

    def test_failed_retries_preserve_the_original_refusal(self):
        first = SystemExit(iwram.REFUSED + "default stack-index retry: first")
        with self.assertRaises(SystemExit) as stop:
            self.run_route({(0, False): first, (0, True): SystemExit(iwram.REFUSED + "second"),
                            (1, False): SystemExit(iwram.REFUSED + "third")})
        self.assertIs(stop.exception, first)
        self.assertEqual(self.runs, [(0, False), (0, True), (1, False)])

    def test_retry_cannot_trigger_a_later_level(self):
        first = SystemExit(iwram.REFUSED + "image")
        with self.assertRaises(SystemExit) as stop:
            self.run_route({(0, False): first,
                            (0, True): SystemExit(iwram.REFUSED + "default stack-index retry: second")})
        self.assertIs(stop.exception, first)
        self.assertEqual(self.runs, [(0, False), (0, True)])

    def test_row_diagnostics_and_fatal_exits_are_never_hidden(self):
        for at in ((0, False), (0, True), (1, False)):
            for diagnostic in (iwram.REFUSED + "need a reviewed entry in config/stack_index_premises.json",
                               iwram.REFUSED + "config/stack_index_premises.json: malformed",
                               "fatal compiler error", 2, 0, None):
                with self.subTest(at=at, diagnostic=diagnostic):
                    fatal = SystemExit(diagnostic)
                    outcomes = {(0, False): SystemExit(iwram.REFUSED + "default stack-index retry: first"),
                                (0, True): SystemExit(iwram.REFUSED + "second"), (1, False): fatal}
                    outcomes[at] = fatal
                    with self.assertRaises(SystemExit) as stop:
                        self.run_route(outcomes)
                    self.assertIs(stop.exception, fatal)
                    self.assertEqual(self.runs[-1], at)

    def test_unexpected_exceptions_restore_state(self):
        for at in ((0, False), (0, True), (1, False)):
            failure = RuntimeError("bug")
            outcomes = {(0, False): SystemExit(iwram.REFUSED + "default stack-index retry: first"),
                        (0, True): SystemExit(iwram.REFUSED + "second"), (1, False): failure}
            outcomes[at] = failure
            with self.assertRaises(RuntimeError) as stop:
                self.run_route(outcomes)
            self.assertIs(stop.exception, failure)

    def test_replay_selects_one_mode_and_restores_its_caller(self):
        import library_units
        import match_evidence
        import route_levels
        verdict = "* verdict: **MATCH - byte identical**\n"
        second_line = f"{iwram.FIELD}: `{iwram.SECOND_NAME}` fixture"
        for level, second, expected in ((0, False, (0, False)), (0, True, (0, True)),
                                        (1, False, (1, False)), (1, True, None)):
            report = verdict + (route_levels.line(level) + "\n" if level else "") + (second_line if second else "")
            for outer_level, outer_second in ((0, False), (1, True)):
                runs = []
                with self.subTest(level=level, second=second, outer=(outer_level, outer_second)), \
                        route_levels.switched(outer_level), iwram.second_activated(outer_second), \
                        patch.object(match_evidence, "valid_match_verdict", return_value=True), \
                        patch.object(library_units, "report_admitted",
                                     lambda *_: runs.append((route_levels.active(), iwram.second_active()))):
                    self.assertFalse(match_evidence._report_matches(report, ROOT, 0x08000000))
                    self.assertEqual(runs, [] if expected is None else [expected])
                    self.assertEqual((route_levels.active(), iwram.second_active()), (outer_level, outer_second))
        for line in (route_levels.line(1) + "\n" + route_levels.line(1), "* buffer route level: 99 unknown"):
            with patch.object(match_evidence, "valid_match_verdict", return_value=True), \
                    patch.object(library_units, "report_admitted") as admitted:
                self.assertFalse(match_evidence._report_matches(verdict + line + "\n" + second_line, ROOT, 0x08000000))
                admitted.assert_not_called()


if __name__ == "__main__":
    unittest.main()
