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
            self.assertEqual(answer, callee_restores.Survival(frozenset(numbers), None, frozenset()))

    def unproved(self, reason, f, **others):
        with self.subTest(f=f):
            answer = self.ask(f, **others)
            self.assertEqual((answer.changed, answer.swis, answer.image), (ALL, frozenset(), frozenset()))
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
        self.unproved("uses SP or PC", "sub sp, #4\nmov r0, sp\nadd r0, sp\nadd sp, #4\nbx lr")
        self.unproved("uses SP or PC", "sub sp, #4\ncmp r0, sp\nadd sp, #4\nbx lr")
        self.unproved("recursive", "push {lr}\nbl g\npop {r1}\nbx r1", g="push {lr}\nbl f\npop {r1}\nbx r1")
        # A call into the middle of g, which has no row of its own.
        self.unproved("no mapped span", "push {lr}\nbl inside\npop {r1}\nbx r1", g="nop\ninside:\nnop\nbx lr")
        self.unproved("not ARMv4T", ".short 0xB2E4\nbx lr")              # uxtb r4, r4
        self.unproved("not ARMv4T", ".short 0xF8C2, 0x0008\nbx lr")      # str.w r0, [r2, #8]
        self.unproved("no mapped span", "push {lr}\nbl 1f\npop {pc}\n1:\nnop\nbx lr")
        self.unproved("SWI 6", "svc #6\nbx lr")
        self.unproved("SWI 11", "push {lr}\nbl g\npop {r1}\nbx r1", g="svc #0x0b\nbx lr")

    # f's frame: two words of locals, then the entry R4 at sp+8, R5 at sp+12 and LR at sp+16.
    FRAME = "push {{r4, r5, lr}}\nsub sp, #8\nmovs r4, #1\nmovs r5, #1\n{}\nadd sp, #8\npop {{r4, r5}}\npop {{r1}}\nbx r1"

    def framed(self, numbers, body, **others):
        self.changed(numbers, self.FRAME.format(body), **others)

    def unframed(self, reason, body, **others):
        self.unproved(reason, self.FRAME.format(body), **others)

    def test_a_store_through_an_address_of_the_frame(self):
        # The lowest and the highest byte of each saved word, and its neighbours; the address formed in each way.
        for form, at in (("mov r0, sp", 0), ("add r0, sp, #4", 4), ("movs r0, #2\nadd r0, sp", 2), ("mov r8, sp\nmov r0, r8", 0),
                         ("add r0, sp, #16\nsubs r0, #14", 2), ("mov r1, sp\nadds r1, #1\nadds r0, r1, #3", 4),
                         ("add r1, sp, #8\nsubs r0, r1, #4", 4)):
            lost = frozenset({8} if "r8" in form else ())
            for size, store in ((1, "strb"), (2, "strh"), (4, "str")):
                for place in range(at, 16, size):
                    if place % size or place - at > 31 * size:
                        continue
                    hit = {4 + (place - 8) // 4} if place >= 8 else set()
                    for address in (f"r0, #{place - at}", "r0, r3", "r3, r0"):
                        body = f"{form}\nmovs r3, #{place - at}\nmovs r2, #0\n{store} r2, [{address}]\nmovs r0, #0\nmovs r1, #0"
                        body += "\nmov r8, r0" if "r8" in form else ""
                        self.framed(lost | hit, body)
        # The entry LR in the last word: not a return any more.
        self.unframed("not its return", "mov r0, sp\nstrb r1, [r0, #19]\nmovs r0, #0")

    def test_a_load_through_an_address_of_the_frame(self):
        self.framed((), "mov r0, sp\nldr r4, [r0, #8]\nldrb r1, [r0, #9]\nldrh r2, [r0]\nmovs r3, #2\nldrsh r0, [r0, r3]")
        # The entry value itself is found through the address, and only where it lies.
        over = "push {{r4}}\nmovs r4, #1\nmov r0, sp\nldr r4, [r0{}]\nmovs r0, #0\nadd sp, #4\nbx lr"
        self.changed((), over.format(""))
        self.changed((4,), over.format(", #4"))
        self.changed((4,), over.format("").replace("ldr r4", "ldrb r4"))
        # A part of the entry value in a word is not the entry value.
        for store in ("strb", "strh"):
            self.framed((4,), f"mov r0, sp\nldr r4, [sp, #8]\n{store} r4, [r0]\nmovs r4, #1\nldr r4, [sp]\nstr r4, [sp, #8]\nmovs r0, #0")
        self.framed((), "mov r0, sp\nldr r4, [sp, #8]\nstr r4, [r0]\nmovs r4, #1\nldr r4, [sp]\nstr r4, [sp, #8]\nmovs r0, #0")
        # An incoming stack argument may be read.
        self.framed((), "add r0, sp, #20\nldrb r0, [r0, #3]")

    def test_an_address_of_the_frame_at_an_unknown_place(self):
        unknown = "at a place that is unknown or outside it"
        for body in ("mov r0, sp\ncmp r1, #0\nbeq 1f\nadds r0, #4\n1:\nstr r2, [r0]",
                     "movs r0, #0\ncmp r1, #0\nbeq 1f\nmov r0, sp\n1:\nstr r2, [r0]",
                     "mov r0, sp\ncmp r1, #0\nbeq 1f\nadds r0, r2, #0\n1:\nstr r2, [r0]",
                     "cmp r1, #0\nbeq 1f\nmov r0, sp\nb 2f\n1:\nadds r0, r2, #0\n2:\nldr r0, [r0]",
                     "mov r0, sp\n1:\nstr r2, [r0]\nadds r0, #4\nsubs r1, #1\nbne 1b", "mov r0, sp\nstr r2, [r0, r1]",
                     "mov r1, sp\nstr r2, [r0, r1]", "mov r0, sp\nmov r1, sp\nstr r2, [r0, r1]", "mov r0, sp\nldr r0, [r0, r1]",
                     "add r0, sp, #20\nstr r2, [r0]", "add r0, sp, #20\nstrb r2, [r0]", "mov r0, sp\nsubs r0, #4\nstr r2, [r0]",
                     "mov r0, sp\nsubs r0, #4\nldr r0, [r0]", "add r0, sp, #4\nadds r0, #1\nstrh r2, [r0]",
                     "mov r0, sp\nadds r0, #2\nldr r0, [r0]", "add r0, sp, #16\nadds r0, #2\nstr r2, [r0]"):
            self.unframed(unknown, body + "\nmovs r0, #0\nmovs r1, #0")

    def test_an_address_of_the_frame_put_to_another_use(self):
        for body in ("mov r0, sp\nadds r0, r0, r1", "mov r1, sp\nadds r0, r0, r1", "mov r0, sp\nlsls r0, r0, #1", "mov r0, sp\nmvns r0, r0",
                     "mov r0, sp\ncmp r0, r1", "mov r0, sp\nstmia r0!, {r1}", "mov r0, sp\nldmia r0!, {r1}", "mov r0, sp\nstmia r1!, {r0}",
                     "mov r0, sp\nmov r8, r0\nadd r0, r8", "mov r1, sp\nands r0, r1", "mov r0, sp\nmov lr, r0\nmovs r0, #0\nadd r0, lr"):
            self.unframed("computes with an address", body + "\nmovs r0, #0\nmovs r1, #0")
        for store in ("str r0, [r1]", "strb r0, [r1]", "str r0, [r1, r2]", "str r0, [sp]", "str r0, [sp, #20]", "push {r0}\nadd sp, #4",
                      "push {r0, r1}\nadd sp, #8", "str r0, [r0]", "strh r0, [r0]", "strb r0, [r0, #4]"):
            self.unframed("stores an address of its own frame", f"mov r0, sp\n{store}\nmovs r0, #0")

    def test_an_address_of_the_frame_that_is_still_held(self):
        for body in ("mov r0, sp", "mov r12, sp", "mov r7, sp", "mov lr, sp", "mov r0, sp\ncmp r1, #0\nbeq 1f\nmovs r0, #0\n1:"):
            self.unframed("returns with an address of its own frame", body)
        for body in ("mov r0, sp", "mov r3, sp", "mov r4, sp", "mov r0, sp\nmov r8, r0\nmovs r0, #0", "mov r3, sp\nmov r12, r3\nmovs r3, #0",
                     "mov r0, sp\ncmp r1, #0\nbeq 1f\nmovs r0, #0\n1:", "mov r5, sp\nmov lr, r5\nmovs r5, #0"):
            self.unframed("calls with an address of its own frame", body + "\nbl g\nmovs r4, #0\nmov r8, r4", g="bx lr")
        self.framed((), "mov r0, sp\nstrh r1, [r0]\nmovs r0, #0\nbl g\nmov r1, sp\nldrh r1, [r1]", g="movs r1, #1\nbx lr")
        answer, _ = self.division("push {lr}\nbl g\npop {r1}\nbx r1", g="mov r0, sp\nsvc #6\nbx lr")
        self.assertRegex(answer.reason or "proved", "calls with an address of its own frame")

    def test_a_constant_only_from_the_rom_and_the_callee(self):
        # f adds a loaded word to SP and stores there: a saved word ends only if the word is known to be 8 or 12.
        body = "ldr r1, 9f\n{}\nadd r1, sp\nstr r0, [r1]\nmovs r1, #0\nb 8f\n.balign 4\n9:\n.word {}\n8:"
        self.framed((4,), body.format("ldr r1, [r1]", "table"), table=".word 8")
        self.framed((5,), body.format("ldr r1, [r1, #4]", "table"), table=".word 8, 12")
        self.framed((), body.format("ldr r1, [r1]\nsubs r1, #4", "table"), table=".word 8")
        self.framed((5,), body.format("movs r2, #4\nldr r1, [r1, r2]", "table"), table=".word 8, 12")
        for load, at in (("ldr r1, [r1]", "0x03000000"), ("ldr r1, [r1]", "0x0A000000"), ("ldrh r1, [r1]", "table"), ("ldr r1, [r1]", "table + 2"),
                         ("ldr r1, [r1]", "table + 0x1000"), ("adds r1, r1, r2", "4"), ("ldr r1, [r1, r2]", "table")):
            self.unframed("uses SP or PC", body.format(load, at), table=".word 8, 12")

    def test_no_constant_is_left_in_a_scratch_register(self):
        body = "movs {0}, #8\n{1}\nadd {0}, sp\nstr r1, [{0}]\nmovs r0, #0"
        self.framed((4,), body.format("r0", "nop"))
        self.unframed("uses SP or PC", body.format("r0", "bl g"), g="bx lr")
        self.framed((4,), body.format("r5", "bl g") + "\nmovs r5, #0", g="bx lr")
        self.unframed("uses SP or PC", body.format("r5", "bl g") + "\nmovs r5, #0", g="movs r5, #1\nbx lr")
        for number in (0, 1, 2, 3, 12):
            wrapper = (f"push {{r4}}\nmovs r2, #0\n{'mov r12, r2' if number == 12 else f'movs r{number}, #0'}\nsvc #6\nadd r{number}, sp\n"
                       f"movs r2, #0\nmov r{number if number == 12 else 8}, r2\npop {{r4}}\nbx lr")
            answer, _ = self.division("push {lr}\nbl g\npop {r1}\nbx r1", g=wrapper)
            self.assertRegex(answer.reason or "proved", "uses SP or PC", number)

    def test_every_instruction_reads_and_writes_what_its_encoding_says(self):
        """The registers that ``step`` learns from the decoder, against the formats of the ARMv4T manual."""
        def formats(raw):
            low, second, third, eighth, high, source = raw & 7, raw >> 3 & 7, raw >> 6 & 7, raw >> 8 & 7, raw & 7 | raw >> 4 & 8, raw >> 3 & 15
            if raw < 0x1C00:
                return ({second, third} if raw >= 0x1800 else {second}), {low}
            if raw >> 12 == 0xC:
                listed = {number for number in range(8) if raw >> number & 1}
                return ({eighth}, listed | {eighth}) if raw & 0x800 else (listed | {eighth}, {eighth})
            if 0x2800 <= raw < 0x3000:
                return {eighth}, set()
            if 0x4000 <= raw < 0x4400:
                operation = raw >> 6 & 15
                return ({second} if operation in (9, 15) else {low, second}), (set() if operation in (8, 10, 11) else {low})
            if 0x4400 <= raw < 0x4600:
                return {high, source}, ({high} if raw < 0x4500 else set())
            return None

        compared = 0
        for raw in range(0x10000):
            expected = formats(raw)
            instruction = next(callee_restores.frame_words.DECODER.disasm(raw.to_bytes(2, "little"), BASE, count=1), None)
            if expected is None or instruction is None or not callee_restores.armv4t.instruction(instruction):
                continue
            compared += 1
            self.assertEqual(tuple({callee_restores.frame_words.REGISTER[register] for register in registers} - {16}
                                   for registers in instruction.regs_access()), expected, f"{raw:04X} {instruction.mnemonic} {instruction.op_str}")
        self.assertGreater(compared, 13000)

    # f calls what R3 names, which it reads from the word 9.
    VIA = "push {{r4, r5, lr}}\nmovs r4, #1\nmovs r5, #1\nldr r3, 9f\n{}\nbl via3\npop {{r4, r5}}\npop {{r1}}\nbx r1\n.balign 4\n9:\n.word {}"
    THUNK = "bx r3\nmov r8, r8"

    def test_a_call_through_a_register_with_one_constant_target(self):
        def ask(numbers, g, middle="", word="g + 1", **others):
            self.changed(numbers, self.VIA.format(middle, word), g=g, via3=self.THUNK, **others)

        ask((), "movs r0, #1\nbx lr")
        ask((6,), "movs r6, #1\nbx lr")
        ask((4,), "str r0, [sp]\nbx lr")                             # over f's saved R4
        ask((6,), "movs r6, #1\nbx lr", "ldr r3, [r3]", "table", table=".word g + 1")
        ask((6,), "movs r6, #1\nbx lr", "movs r2, #4\nldr r3, [r3, r2]", "table", table=".word 0, g + 1")
        ask((6,), "movs r6, #1\nbx lr", "subs r3, #4", "g + 5")
        ask((6,), "movs r6, #1\nbx lr", "cmp r0, #0\nbeq 1f\nldr r3, 9f\n1:")
        # Kept over a call in a register that the callee restores.
        ask((6,), "movs r6, #1\nbx lr", "adds r5, r3, #0\nbl h\nadds r3, r5, #0", h="push {r5}\nmovs r5, #0\npop {r5}\nbx lr")
        for number in (0, 1, 2, 4, 7, 8, 12):
            keep = {number} if number in (7, 8) else set()
            self.changed(keep | {6}, self.VIA.format(f"{'mov' if number > 7 else 'adds'} r{number}, r3{'' if number > 7 else ', #0'}", "g + 1").replace("via3", "via"),
                         g="movs r6, #1\nbx lr", via=f"bx r{number}\nmov r8, r8")

    def test_a_call_through_a_register_with_no_one_target(self):
        def ask(reason, middle="", word="g + 1", thunk=self.THUNK, **others):
            self.unproved(reason, self.VIA.format(middle, word), g="bx lr", h="movs r6, #1\nbx lr", via3=thunk, **others)

        none = "calls through R3, which holds no one Thumb address"
        ask(none, word="g")                                         # ARM state
        ask(none, "ldr r3, [r3]", "0x03000000")
        ask(none, "ldr r3, [r3]", "table", table=".balign 4\n.word g")
        ask(none, "adds r3, r3, r0")
        ask(none, "ldrh r3, [r3]", "table", table=".word g + 1")
        ask(none, "bl h")                                           # R3 does not survive a call
        ask(none, "adds r6, r3, #0\nbl h\nadds r3, r6, #0")          # nor does R6 this one
        ask(none, "cmp r0, #0\nbeq 1f\nadr r3, 8f\nldr r3, [r3]\nb 1f\n.balign 4\n8:\n.word h + 1\n1:")
        ask("not its return", thunk="bx r3\nmovs r0, r0")            # not the thunk of the library
        ask("not its return", thunk="mov r8, r8\nbx r3\nmov r8, r8")
        ask("no mapped span", word="g + 0x101")
        ask("no mapped span", word="g + 0x02000001")
        for address in (0x02000001, 0x03000101, 0x03007F01, 0x00000101):
            ask(f"calls 0x{address & ~1:08X}, which is not in the ROM", word=hex(address))
        ask("recursive", word="f + 1")
        ask("calls with an address of its own frame", "mov r0, sp")

    def test_a_function_that_only_returns_is_no_thunk(self):
        self.changed((), "push {lr}\nbl g\npop {r1}\nbx r1", g="bx lr\nmov r8, r8")

    def division(self, f, swis=(6,), pinned=None, number=6, **others):
        """The answer for ``f`` where ``g`` is pinned as a division wrapper (with other bytes, if given)."""
        rom = Rom(f=f, **others)
        data = rom.span(rom.at["g"]) if pinned is None else pinned
        with patch.dict(bios.WRAPPERS, {rom.at["g"]: ("Div", number, data)}):
            return callee_restores.survival(rom, rom.at["f"], swis), rom.at["g"]

    def test_the_bios_division_only_when_asked_and_then_named(self):
        through, wrapper = "push {r4, lr}\nmovs r4, #1\nbl g\npop {r4}\npop {r1}\nbx r1", "svc #6\nadds r0, r1, #0\nbx lr"
        answer, g = self.division(through, g=wrapper)
        self.assertEqual(answer, callee_restores.Survival(frozenset(), None, frozenset({(g, 6)})))
        answer, g = self.division("push {lr}\nbl h\npop {r1}\nbx r1", g=wrapper, h=through)
        self.assertEqual(answer.swis, {(g, 6)})
        self.assertRegex(self.division(through, swis=(), g=wrapper)[0].reason or "proved", "SWI 6")
        # What it leaves in R0-R3 is no entry value.
        copied = "push {lr}\nadds r2, r5, #0\nmovs r5, #1\nbl g\nadds r5, r2, #0\npop {r1}\nbx r1"
        self.assertEqual(self.division(copied, g=wrapper)[0].changed, {5})
        # The premise is not used, and not named, where the proof without it succeeds.
        self.assertEqual(self.division("movs r4, #1\nbx lr", g=wrapper)[0],
                         callee_restores.Survival(frozenset({4}), None, frozenset()))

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

    def test_a_constant_of_a_function_outside_the_rom(self):
        # Its own word says where it stores: over its saved R4, or beside it.
        body = "push {{r4}}\nsub sp, #4\nldr r1, 9f\nadd r1, sp\nstr r0, [r1]\nmovs r1, #0\nadd sp, #4\npop {{r4}}\nbx lr\n.balign 4\n9:\n.word {}"
        for word, changed in ((0, ()), (4, (4,))):
            rom = Rom(f=body.format(word))
            code = rom.span(rom.at["f"])
            with patch.object(match.iwram_image, "span", lambda proof, address: code if address == 0x03000100 else None):
                answer = callee_restores.survival(rom, 0x03000100)
                self.assertEqual((answer.changed, answer.reason), (frozenset(changed), None))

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
