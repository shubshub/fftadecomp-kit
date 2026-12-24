"""callee_restores.survival: which of R4-R11 a callee may hand back changed."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import bios_wrapper_summary_profile as bios
import callee_restores
import match
import named_data_buffer_profile as named_data

BASE = match.ROM_BASE
ALL = frozenset(range(4, 12))


class Rom(match.BufferCallProof):
    """A proof over functions given as Thumb source, ``at`` their names' addresses."""

    def __init__(self, **bodies):
        text = ".syntax unified\n.arch armv4t\n.thumb\n.text\n"
        for name, body in bodies.items():
            text += f".balign 4\n.global {name}, {name}_end\n{name}:\n{body}\n{name}_end:\n"
        with tempfile.TemporaryDirectory(prefix="restores_") as directory:
            Path(directory, "f.s").write_text(text)
            for command in (["arm-none-eabi-as", "-mthumb-interwork", "f.s", "-o", "f.o"],
                            ["arm-none-eabi-ld", f"-Ttext={BASE:#x}", "-e", "f", "f.o", "-o", "f.elf"],
                            ["arm-none-eabi-objcopy", "-O", "binary", "--only-section=.text", "f.elf", "f.bin"]):
                subprocess.run(command, check=True, cwd=directory, capture_output=True)
            at = {symbol["name"]: symbol["value"] for symbol in
                  match.elf_image(Path(directory, "f.elf").read_bytes())["symbols"]}
            rom = Path(directory, "f.bin").read_bytes()
        self.rows = [dict(rom=f"0x{at[name]:08X}", end=f"0x{at[name + '_end']:08X}", mode="thumb",
                          instrs=(at[name + "_end"] - at[name]) // 2) for name in bodies]
        super().__init__(rom, json.dumps(self.rows).encode())
        self.at = at


class CalleeRestores(unittest.TestCase):
    def ask(self, f, **others):
        rom = Rom(f=f, **others)
        return callee_restores.survival(rom, rom.at["f"])

    def changed(self, numbers, f, **others):
        with self.subTest(f=f):
            answer = self.ask(f, **others)
            self.assertEqual(answer, (frozenset(numbers), None, frozenset()))

    def unproved(self, reason, f, **others):
        with self.subTest(f=f):
            answer = self.ask(f, **others)
            self.assertEqual((answer.changed, answer.swis), (ALL, frozenset()))
            self.assertRegex(answer.reason, reason)

    def test_a_register_nobody_writes(self):
        self.changed((), "adds r0, r4, r5\nbx lr")
        self.changed((4,), "movs r4, #20\nbx lr")
        self.changed((8,), "mov r8, r0\nbx lr")

    def test_a_register_saved_and_restored(self):
        self.changed((), "push {r4, r5, lr}\nmovs r4, #1\nmovs r5, #2\npop {r4, r5}\npop {r1}\nbx r1")
        self.changed((), "push {r4, lr}\nmovs r4, #1\npop {r4, pc}")

    def test_a_high_register_saved_through_low_ones(self):
        # agbcc's prologue and epilogue for r8 and r9.
        body = ("push {{r4, r5, r6, r7, lr}}\nmov r7, r9\nmov r6, r8\npush {{r6, r7}}\nmovs r6, #0\nmov r8, r0\n"
                "mov r9, r0\npop {{r3, r4}}\nmov r8, {}\nmov r9, {}\npop {{r4, r5, r6, r7}}\npop {{r1}}\nbx r1")
        self.changed((), body.format("r3", "r4"))
        self.changed((8, 9), body.format("r4", "r3"))
        self.changed((9,), body.format("r3", "r3"))
        self.changed((8,), body.format("r5", "r4"))

    def test_a_value_moved_and_stored_by_other_means(self):
        self.changed((), "adds r1, r4, #0\nmovs r4, #1\nmovs r1, r1\nadds r4, r1, #0\nbx lr")
        self.changed((4,), "adds r1, r4, #1\nmovs r4, #1\nadds r4, r1, #0\nbx lr")
        self.changed((4,), "adds r1, r4, #0\nadds r1, r1, r0\nadds r4, r1, #0\nbx lr")
        self.changed((), "sub sp, #8\nstr r4, [sp, #4]\nmovs r4, #1\nldr r4, [sp, #4]\nadd sp, #8\nbx lr")
        self.changed((4,), "sub sp, #8\nstr r4, [sp, #4]\nmovs r4, #1\nldr r4, [sp]\nadd sp, #8\nbx lr")
        # A word that SP has passed is no longer the function's.
        self.changed((4,), "push {r4}\nadd sp, #4\nsub sp, #4\nmovs r4, #1\npop {r4}\nbx lr")
        # A register the call may change does not carry the value over it.
        self.changed((4,), "push {lr}\nadds r2, r4, #0\nmovs r4, #1\nbl g\nadds r4, r2, #0\npop {r1}\nbx r1", g="bx lr")
        self.changed((), "push {r5, lr}\nadds r5, r4, #0\nmovs r4, #1\nbl g\nadds r4, r5, #0\npop {r5}\npop {r1}\nbx r1",
                     g="bx lr")

    def test_a_return_is_the_entry_lr_at_the_entry_sp(self):
        self.unproved("not its return", "push {r4, lr}\npop {r4}\nbx lr")
        self.unproved("not its return", "push {r0, lr}\npop {r1}\nbx r1")
        self.unproved("not its return", "push {r0}\npop {pc}")
        self.unproved("not its return", "push {lr}\nbl g\nadd sp, #4\nbx lr", g="bx lr")
        self.unproved("releases past its entry SP", "add sp, #4\nbx lr")
        self.unproved("pops past its entry SP", "pop {r1}\nbx r1")
        self.unproved("different stack depths", "cmp r0, #0\nbeq 1f\npush {r4}\n1:\nbx lr")
        self.unproved("leaves its mapped span", "movs r4, #1")

    def test_a_push_and_a_pop_of_other_words(self):
        self.changed((4,), "push {r4, r5, lr}\nmovs r4, #1\npop {r3, r5}\npop {r1}\nbx r1")
        self.changed((4, 5), "push {r4, r5, lr}\nsub sp, #4\npop {r4, r5}\npop {r1}\npop {r1}\nbx r1")
        self.changed((4,), "push {r4, lr}\nmovs r4, #1\nadd sp, #4\npop {r1}\nbx r1")
        self.changed((5,), "push {r4, lr}\npop {r5}\npop {r1}\nbx r1")
        # Pushed after it was written: the word is not the entry value.
        self.changed((4,), "movs r4, #1\npush {r4, lr}\npop {r4}\npop {r1}\nbx r1")

    def test_a_saved_word_that_is_overwritten(self):
        self.changed((4,), "push {r4, lr}\nstr r0, [sp]\npop {r4}\npop {r1}\nbx r1")
        self.changed((), "push {r4, lr}\nsub sp, #4\nstr r0, [sp]\nadd sp, #4\npop {r4}\npop {r1}\nbx r1")
        # g writes the first word above its entry SP: f's saved r4, or f's local below it.
        writes = "str r0, [sp]\nbx lr"
        self.changed((4,), "push {r4, lr}\nbl g\npop {r4}\npop {r1}\nbx r1", g=writes)
        self.changed((), "push {r4, lr}\nsub sp, #4\nbl g\nadd sp, #4\npop {r4}\npop {r1}\nbx r1", g=writes)

        # Two calls down: g keeps its return address in r5, and h writes the word at g's entry SP.
        over = dict(g="mov r5, lr\nbl h\nbx r5", h=writes)
        self.changed((4,), "push {r4, r5, lr}\nbl g\npop {r4, r5}\npop {r1}\nbx r1", **over)
        self.changed((), "push {r4, r5, lr}\nsub sp, #4\nbl g\nadd sp, #4\npop {r4, r5}\npop {r1}\nbx r1", **over)
        # Where h can reach g's own saved LR, nothing is proved.
        self.unproved("not its return", "push {lr}\nbl g\npop {r1}\nbx r1", g="push {lr}\nbl h\npop {r1}\nbx r1", h=writes)

    def test_a_saved_word_overwritten_on_one_path(self):
        for body in ("beq 1f\nstr r0, [sp]\n1:", "beq 1f\nb 2f\n1:\nstr r0, [sp]\n2:"):
            self.changed((4,), f"push {{r4, lr}}\ncmp r0, #0\n{body}\nmovs r4, #1\npop {{r4}}\npop {{r1}}\nbx r1")

    def test_loops_and_literals_are_followed(self):
        self.changed((), "1:\nsubs r0, #1\nbeq 2f\nb 1b\n2:\nbx lr")
        self.changed((4,), "1:\nsubs r0, #1\nbeq 2f\nmovs r4, #1\nb 1b\n2:\nbx lr")
        self.changed((), "ldr r0, 1f\nadr r1, 1f\nbx lr\n.balign 4\n1:\n.word 0x03000000")
        self.changed((4,), "ldr r4, 1f\nbx lr\n.balign 4\n1:\n.word 0x03000000")

    def test_a_path_that_does_not_restore(self):
        self.changed((4,), "push {r4, lr}\ncmp r0, #0\nbeq 1f\npop {r4}\npop {r1}\nbx r1\n1:\npop {r3}\npop {r1}\n"
                           "movs r4, #0\nbx r1")
        self.changed((4,), "cmp r0, #0\nbeq 1f\nmovs r4, #0\n1:\nbx lr")
        self.changed((6,), "1:\nadds r6, #1\nsubs r0, #1\nbne 1b\nbx lr")

    def test_a_change_further_down(self):
        through = "push {lr}\nbl g\npop {r1}\nbx r1"
        self.changed((4,), through, g="movs r4, #20\nbx lr")
        self.changed((), through, g="movs r0, #20\nbx lr")
        self.changed((4,), through, g=through.replace("g", "h"), h="movs r4, #20\nbx lr")
        # f saves what g changes.
        self.changed((), "push {r4, lr}\nbl g\npop {r4}\npop {r1}\nbx r1", g="movs r4, #20\nbx lr")

    def test_what_the_walk_cannot_follow_proves_nothing(self):
        self.unproved("not its return", "bx r3")
        self.unproved("uses SP or PC", "mov pc, r3")
        self.unproved("uses SP or PC", "sub sp, #4\nmov r0, sp\nadd sp, #4\nbx lr")
        self.unproved("recursive", "push {lr}\nbl g\npop {r1}\nbx r1", g="push {lr}\nbl f\npop {r1}\nbx r1")
        # A call into the middle of g, which has no row of its own.
        self.unproved("no mapped span", "push {lr}\nbl inside\npop {r1}\nbx r1", g="nop\ninside:\nnop\nbx lr")
        self.unproved("not ARMv4T", ".short 0xB2E4\nbx lr")              # uxtb r4, r4
        self.unproved("not ARMv4T", ".short 0xF8C2, 0x0008\nbx lr")      # str.w r0, [r2, #8]
        self.unproved("no mapped span", "push {lr}\nbl 1f\npop {pc}\n1:\nnop\nbx lr")
        self.unproved("SWI 6", "svc #6\nbx lr")
        self.unproved("SWI 11", "push {lr}\nbl g\npop {r1}\nbx r1", g="svc #0x0b\nbx lr")

    def division(self, f, swis=(6,), pinned=None, number=6, **others):
        """The answer for ``f`` where ``g`` is pinned as a division wrapper (with other bytes, if given)."""
        rom = Rom(f=f, **others)
        data = rom.span(rom.at["g"]) if pinned is None else pinned
        with patch.dict(bios.WRAPPERS, {rom.at["g"]: ("Div", number, data)}):
            return callee_restores.survival(rom, rom.at["f"], swis), rom.at["g"]

    def test_the_bios_division_only_when_asked_and_then_named(self):
        through, wrapper = "push {r4, lr}\nmovs r4, #1\nbl g\npop {r4}\npop {r1}\nbx r1", "svc #6\nadds r0, r1, #0\nbx lr"
        answer, g = self.division(through, g=wrapper)
        self.assertEqual(answer, (frozenset(), None, frozenset({(g, 6)})))
        answer, g = self.division("push {lr}\nbl h\npop {r1}\nbx r1", g=wrapper, h=through)
        self.assertEqual(answer.swis, {(g, 6)})
        self.assertRegex(self.division(through, swis=(), g=wrapper)[0].reason or "proved", "SWI 6")
        # What it leaves in R0-R3 is no entry value.
        copied = "push {lr}\nadds r2, r5, #0\nmovs r5, #1\nbl g\nadds r5, r2, #0\npop {r1}\nbx r1"
        self.assertEqual(self.division(copied, g=wrapper)[0].changed, {5})
        # The premise is not used, and not named, where the proof without it succeeds.
        self.assertEqual(self.division("movs r4, #1\nbx lr", g=wrapper)[0], ({4}, None, frozenset()))

    def test_the_bios_division_only_in_a_pinned_wrapper(self):
        through, wrapper = "push {lr}\nbl g\npop {r1}\nbx r1", "svc #6\nbx lr"
        for answer in (self.division(through, g=wrapper, pinned=b"\x06\xdf\x70\x47\0\0")[0],
                       self.division("svc #6\nbx lr", g=wrapper)[0],
                       self.division("push {lr}\nsvc #6\nbl g\npop {r1}\nbx r1", g=wrapper)[0],
                       self.division(through, g=wrapper, number=7)[0]):
            self.assertEqual((answer.changed, answer.swis), (ALL, frozenset()))
            self.assertRegex(answer.reason or "proved", "SWI 6")
        self.assertRegex(self.division(through, g="svc #7\nbx lr", number=7)[0].reason or "proved", "SWI 7")
        self.assertEqual({at: row[1:] for at, row in bios.WRAPPERS.items() if row[1] == 6},
                         {0x08141870: (6, bytes.fromhex("06df7047")), 0x08141874: (6, bytes.fromhex("06df081c7047"))})

    def test_no_other_swi_can_be_allowed(self):
        rom = Rom(f="bx lr")
        for swis in ((7,), (11,), (6, 11)):
            with self.subTest(swis), self.assertRaisesRegex(ValueError, "only SWI 6"):
                callee_restores.survival(rom, rom.at["f"], swis)

    def test_recursion_and_deep_nesting_are_refused_not_followed(self):
        through = "push {{lr}}\nbl {}\npop {{r1}}\nbx r1"
        self.unproved("callee 0x08000000 is recursive", through.format("f"))
        self.unproved("callee 0x08000000 is recursive", through.format("g"), g=through.format("h"), h=through.format("f"))
        # One callee inside the other: the last depth that is followed, and the first that is not.
        limit = callee_restores.MAX_CALLEES
        for count in (limit, limit + 1, 4 * limit):
            chain = {f"g{n}": through.format(f"g{n + 1}") for n in range(1, count - 1)}
            answer = self.ask(through.format("g1"), **chain, **{f"g{count - 1}": "movs r4, #1\nbx lr"})
            self.assertEqual((answer.changed, answer.reason),
                             ({4}, None) if count <= limit else (ALL, "too many nested callees"), count)

    def test_an_address_outside_the_rom_is_asked_about_anew(self):
        rom, image, asked, resolved = Rom(f="bx lr"), 0x03000100, [], [False]

        def span(proof, address):
            asked.append(address)
            return bytes.fromhex("01267047") if address == image and resolved[0] else None      # movs r6, #1; bx lr

        with patch.object(match.iwram_image, "span", span):
            for now in (False, True, False, True):
                resolved[0] = now
                self.assertEqual(callee_restores.survival(rom, image).changed, frozenset({6}) if now else ALL)
            # A ROM function's bytes never change: it is read once.
            for _ in range(3):
                self.assertEqual(callee_restores.survival(rom, rom.at["f"]).changed, frozenset())
        self.assertEqual(asked.count(rom.at["f"]), 1)

    def test_a_question_is_no_dependency_of_the_report(self):
        # The named-data proofs count each function they are asked for and stop at a budget.
        rom = Rom(f="push {lr}\nbl g\npop {r1}\nbx r1", g="movs r4, #1\nbx lr")
        index = "".join(f"{row['rom'][2:]} {row['end'][2:]} {row['instrs'] * 2:5d} {row['instrs']:3d} return\n" for row in rom.rows)
        proof = named_data.NamedDataBufferProof(rom.rom, json.dumps(rom.rows).encode(), index.encode(), None)
        proof.dependency_budget = 0
        self.assertEqual(callee_restores.survival(proof, rom.at["f"]).changed, {4})
        self.assertEqual((proof.requested, proof.dependencies, proof.records), (set(), {}, {}))

    def test_an_answer_does_not_depend_on_earlier_questions(self):
        rom = Rom(**{f"f{n}": f"movs r{4 + n % 4}, #1\nbx lr" for n in range(80)})
        for n in range(80):
            self.assertEqual(callee_restores.survival(rom, rom.at[f"f{n}"]).changed, frozenset({4 + n % 4}))
        for budget in ("MAX_CALLEES", "MAX_STEPS"):
            with self.subTest(budget), patch.object(callee_restores, budget, 1):
                self.unproved("too", "push {lr}\nbl g\npop {r1}\nbx r1", g="bx lr")


if __name__ == "__main__":
    unittest.main()
