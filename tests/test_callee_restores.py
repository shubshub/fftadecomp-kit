"""callee_restores.survival: which of R4-R11 a callee may hand back changed."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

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
            self.assertEqual((answer.changed, answer.reason), (frozenset(numbers), None))

    def unproved(self, reason, f, **others):
        with self.subTest(f=f):
            answer = self.ask(f, **others)
            self.assertEqual(answer.changed, ALL)
            self.assertRegex(answer.reason, reason)

    def test_a_register_nobody_writes(self):
        self.changed((), "adds r0, r4, r5\nbx lr")
        self.changed((4,), "movs r4, #20\nbx lr")
        self.changed((8,), "mov r8, r0\nbx lr")

    def test_a_register_saved_and_restored(self):
        self.changed((), "push {r4, r5, lr}\nmovs r4, #1\nmovs r5, #2\npop {r4, r5}\npop {r1}\nbx r1")
        self.changed((), "push {r4, lr}\nmovs r4, #1\npop {r4, pc}")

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
        self.unproved("indirect branch", "bx r3")
        self.unproved("uses SP or PC", "sub sp, #4\nmov r0, sp\nadd sp, #4\nbx lr")
        self.unproved("recursive", "push {lr}\nbl g\npop {r1}\nbx r1", g="push {lr}\nbl f\npop {r1}\nbx r1")
        # A call into the middle of g, which has no row of its own.
        self.unproved("no mapped span", "push {lr}\nbl inside\npop {r1}\nbx r1", g="nop\ninside:\nnop\nbx lr")
        self.unproved("SWI 11", "svc #0x0b\nbx lr")
        self.unproved("SWI 11", "push {lr}\nbl g\npop {r1}\nbx r1", g="svc #0x0b\nbx lr")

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


if __name__ == "__main__":
    unittest.main()
