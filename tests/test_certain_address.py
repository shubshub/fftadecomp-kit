"""A frame address that only some paths have: what a store or a load through it may not conclude (certain_address)."""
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
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "tests")]
import certain_address
import closure_slot_profile as closure_slots
import conditional_local_buffer_profile as conditional
import match
import owner_admission_profile as owner_admission
import protected_descriptor_word_profile as descriptor
# Modules only: importing their TestCase classes would run them here again.
import test_closure_slots as closures
import test_copy_helper_summary as copies
import test_data_buffer_calls as data_calls
import test_default_stack_index as stack_index
import stack_index_precondition_profile as stack_values
import test_static_callback_buffer as callbacks
from test_call_via_targets import index_thunks

BASE = match.ROM_BASE
R0, R2, R4, LR = match.ARM_REG_R0, match.ARM_REG_R2, match.ARM_REG_R0 + 4, match.ARM_REG_LR
KEY = certain_address.KEY
BINUTILS = all(subprocess.run(["which", tool], capture_output=True).returncode == 0
               for tool in ("arm-none-eabi-as", "arm-none-eabi-ld", "arm-none-eabi-objcopy"))

# The owner has 16 bytes of locals: an array at sp, and at sp+12 the word a program is about.  r5 is its argument.
START = "push {r4, r5, lr}\nsub sp, #16\nadds r5, r0, #0\nmovs r0, #0\nstr r0, [sp]\n"
CALL = "mov r0, sp\nbl child\n"                 # a stack address is passed: the stack-argument walk
POINTER = START + "mov r1, sp\nstr r1, [sp, #12]\nmovs r1, #0\n" + CALL
# Through the word: 24 above the array is the saved return address.
THROUGH = "ldr r0, [sp, #12]\nmovs r2, #1\ncmp r0, #0\nbeq 2f\nstr r2, [r0, #24]\n2:\n"
END = "movs r0, #0\nmovs r1, #0\nmovs r2, #0\nmovs r3, #0\nadd sp, #16\npop {r4, r5}\npop {r1}\nbx r1\n.ltorg"
RETURN = START + "str r0, [sp, #12]\nmov r4, lr\n" + CALL
# Returns to r1, which must be the return address.
BY_R1 = "movs r0, #0\nmovs r2, #0\nmovs r3, #0\nadd sp, #16\npop {r4, r5}\npop {r2}\nmovs r2, #0\nbx r1\n.ltorg"
WORK_RAM = 0x02000100


def place(offset, sure):
    """r3 = sp + offset, or, unless ``sure``, an address in work RAM when the argument is 0."""
    return f"add r3, sp, #{offset}\n" if sure else \
        f"ldr r3, =0x{WORK_RAM:08X}\ncmp r5, #0\nbeq 1f\nadd r3, sp, #{offset}\n1:\n"


def shown(evidence):
    """The notes among the ``constants`` rows anywhere in a report's ``evidence``: there must be none."""
    found, pending = [], [evidence]
    while pending:
        item = pending.pop()
        if isinstance(item, dict):
            found += [row for row in item.get("constants") or () if certain_address.is_note(row[0])]
            pending += item.values()
        elif isinstance(item, (list, tuple)):
            pending += item
    return found


CLEAR = "movs r2, #0\n"
DONE = "movs r3, #0\n"
# name -> (program by ``sure``, the refusal when only one path has the address).  On that path's other side each of
# them loses its return address when it runs.
LOST = "overlaps a saved register or return-address word"
NOT_RETURN = "non-leaf indirect control flow"
PLACES = {
    "a pointer word is overwritten": (lambda s: POINTER + place(12, s) + CLEAR + "str r2, [r3]\n" + DONE + THROUGH + END, LOST),
    "the same with an offset": (lambda s: POINTER + place(4, s) + CLEAR + "str r2, [r3, #8]\n" + DONE + THROUGH + END, LOST),
    "the same with an index": (
        lambda s: POINTER + place(4, s) + CLEAR + "movs r1, #8\nstr r2, [r3, r1]\n" + DONE + THROUGH + END, LOST),
    "a pointer word is overwritten by STMIA": (
        lambda s: POINTER + place(8, s) + CLEAR + "movs r1, #0\nstmia r3!, {r1, r2}\n" + DONE + THROUGH + END, LOST),
    "the same through the written-back base": (
        lambda s: POINTER + place(8, s) + CLEAR + "stmia r3!, {r2}\nstmia r3!, {r2}\n" + DONE + THROUGH + END, LOST),
    "the same through a copied and moved address": (
        lambda s: POINTER + place(4, s) + "mov r8, r3\nmov r3, r8\nadds r3, #12\nsubs r3, r3, #4\n" + CLEAR + "str r2, [r3]\n" +
        DONE + "mov r8, r3\n" + THROUGH + END, LOST),
    "the return address is stored": (lambda s: RETURN + place(12, s) + "str r4, [r3]\n" + DONE + "ldr r1, [sp, #12]\n" + BY_R1,
                                     NOT_RETURN),
    "the return address is stored by STMIA": (
        lambda s: RETURN + place(12, s) + "stmia r3!, {r4}\n" + DONE + "ldr r1, [sp, #12]\n" + BY_R1, NOT_RETURN),
    "the return address is loaded": (lambda s: RETURN + "str r4, [sp, #12]\n" + place(12, s) + "ldr r1, [r3]\n" + BY_R1,
                                     NOT_RETURN),
    "the return address is loaded by LDMIA": (
        lambda s: RETURN + "str r4, [sp, #12]\n" + place(12, s) + "ldmia r3!, {r1}\n" + BY_R1, NOT_RETURN),
}
CHILD = "movs r1, #0\nstr r1, [r0, #4]\nmovs r0, #0\nbx lr"
BOTH_ARMS = "cmp r5, #0\nbeq 1f\nadd r3, sp, #12\nb 3f\n1:\nmov r3, sp\nadds r3, #12\n3:\n"
KEPT_OVER_A_CALL = "add r4, sp, #12\n" + CALL + "adds r3, r4, #0\nmovs r4, #0\n"
HANDED_BACK = "add r0, sp, #12\nbl same\nadds r3, r0, #0\n"


@unittest.skipUnless(BINUTILS, "ARM binutils required")
class WalkTests(unittest.TestCase):
    def linked(self, body):
        """(ROM, mapping, the owner's bytes) of an owner with this body."""
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="certain_", dir=scratch) as name:
            directory = Path(name)
            names = ("owner", "child", "same")
            (directory / "f.s").write_text(".syntax unified\n.arch armv4t\n.thumb\n.text\n" + "".join(
                f".global {name}, {name}_end\n.align 2\n{name}:\n{text}\n{name}_end:\n"
                for name, text in zip(names, (body, CHILD, "bx lr"))))
            for command in (["as", "-mthumb-interwork", "f.s", "-o", "f.o"],
                            ["ld", f"-Ttext=0x{BASE:08X}", "-e", "owner", "f.o", "-o", "f.elf"],
                            ["objcopy", "-O", "binary", "--only-section=.text", "f.elf", "f.bin"]):
                subprocess.run(["arm-none-eabi-" + command[0], *command[1:]], cwd=directory, check=True, capture_output=True)
            at = {s["name"]: s["value"] for s in match.elf_image((directory / "f.elf").read_bytes())["symbols"]}
            rom = (directory / "f.bin").read_bytes()
        mapping = json.dumps([{"rom": f"0x{at[name]:08X}", "end": f"0x{at[name + '_end']:08X}", "mode": "thumb"}
                              for name in names]).encode()
        return rom, mapping, rom[:at["owner_end"] - BASE]

    def walk(self, body, stack_arguments=True):
        rom, mapping, data = self.linked(body)
        proof = match.BufferCallProof(rom, mapping, stack_arguments=stack_arguments, loop_replay=True, dead_registers=True)
        return match.verify_leaf_instructions(data, BASE, True, buffer_proof=proof, call_resolver=proof.target,
                                              incoming_narrow_reads=True)

    def after(self, body):
        """The (addresses, constants) after each step of a walk that tracks the owner's exact frame words."""
        rom, mapping, data = self.linked(body)
        proof = match.BufferCallProof(rom, mapping, stack_arguments=True, call_via_targets=True)
        closure_slots.activate(proof, BASE, data, closure_slots.TRIGGER)
        seen, real = [], certain_address.step

        def step(constants, aliases, *rest):
            real(constants, aliases, *rest)
            seen.append((dict(aliases), dict(constants)))
        with patch.object(certain_address, "step", step):
            match.verify_leaf_instructions(data, BASE, True, buffer_proof=proof)
        return seen

    def test_an_exact_word_gives_its_value_only_through_an_address_every_path_has(self):
        # The word at sp+12 (28 below the entry SP, the word 16 below it) holds the array's address, or 5.
        kept, five = "mov r1, sp\nstr r1, [sp, #12]\nmovs r1, #0\n", "movs r1, #5\nstr r1, [sp, #12]\nmovs r1, #0\n"
        done = "movs r2, #0\n" + DONE + END
        for load in ("ldr r2, [r3]\n", "ldmia r3!, {r2}\n"):
            for sure in (True, False):
                with self.subTest(load, sure=sure):
                    seen = self.after(START + kept + place(12, sure) + load + done)
                    self.assertTrue(any(aliases.get(R2) == -28 for aliases, _ in seen))
                    self.assertEqual(any(constants.get(KEY + R2) == -28 for _, constants in seen), sure)
                    seen = self.after(START + five + place(12, sure) + load + done)
                    self.assertEqual(any(constants.get(R2) == 5 for _, constants in seen), sure)

    def test_an_address_every_path_has_ends_and_sets_facts(self):
        for name, (program, _) in PLACES.items():
            with self.subTest(name):
                self.walk(program(True))

    def test_an_address_one_path_has_does_not(self):
        for name, (program, reason) in PLACES.items():
            with self.subTest(name), self.assertRaisesRegex(ValueError, reason):
                self.walk(program(False))

    def test_a_pop_may_not_read_an_address_from_a_word(self):
        # The owner's word at sp holds an address that only the exact words record; pop {r3} would make it a number.
        rom, mapping, data = self.linked("push {r4, lr}\nsub sp, #8\nmovs r0, #0\nstr r0, [sp]\nstr r0, [sp, #4]\npop {r3}\n"
                                         "movs r3, #0\nadd sp, #4\npop {r4}\npop {r1}\nbx r1")
        for held in (None, ("constant", 0), ("pointer", -12)):
            proof = match.BufferCallProof(rom, mapping, stack_arguments=True, call_via_targets=True)
            closure_slots.activate(proof, BASE, data, closure_slots.TRIGGER)
            real = proof.word_memory

            def stored(instruction, aliases, constants, stack, words, *rest, **options):
                result = real(instruction, aliases, constants, stack, words, *rest, **options)
                if instruction.mnemonic == "str" and held is not None:
                    words[-16] = held
                return result
            with self.subTest(held=held), patch.object(proof, "word_memory", stored):
                walk = lambda: match.verify_leaf_instructions(data, BASE, True, buffer_proof=proof)
                if held == ("pointer", -12):
                    self.assertRaisesRegex(ValueError, certain_address.FORGOTTEN, walk)
                else:
                    walk()

    def test_where_an_address_stays_certain(self):
        for name, address in {"both arms form it": BOTH_ARMS, "kept in r4 over a call": KEPT_OVER_A_CALL}.items():
            with self.subTest(name):
                self.walk(POINTER + address + CLEAR + "str r2, [r3]\n" + DONE + THROUGH + END)

    def test_an_address_a_call_hands_back_is_only_possible(self):
        # The callee's returns are joined like paths, so the walk does not know that each of them hands it back.
        with self.assertRaisesRegex(ValueError, LOST):
            self.walk(POINTER + HANDED_BACK + CLEAR + "str r2, [r3]\n" + DONE + "movs r0, #0\n" + THROUGH + END)

    def test_accesses_that_conclude_nothing_stay_admitted(self):
        # A store of a number into the array, and a load from it, through an address that one path has.
        for access in ("str r2, [r3]\n", "strb r2, [r3, #1]\n", "ldr r2, [r3]\n", "ldrh r2, [r3, #2]\n"):
            with self.subTest(access):
                self.walk(START + CALL + place(4, False) + CLEAR + access + DONE + END)


# The copy helper writes 8 bytes at sp, or, when the argument is odd, in work RAM; then table[argument & 7] is read.
ODD = (0x2101, 0x4021, 0x2900, 0xd100)                      # movs r1, #1; ands r1, r4; cmp r1, #0; bne over the next


def copied(sure, count=8, after=()):
    to = (0x4668,) if sure else (0x2002, 0x0600, *ODD, 0x4668)                  # mov r0, sp; before it: movs r0, #2; lsls r0, #24
    return [*stack_index.PROLOGUE, *stack_index.SAVE_ARGUMENT, *to, 0x2108, 0x0609, 0x2200 | count, copies.HELPER, 0x2300, *after,
            *stack_index.MASK7, *stack_index.INDEX, *stack_index.LOAD, *stack_index.EPILOGUE]


class CopyTests(unittest.TestCase):
    def test_a_copy_initialises_the_array_only_where_every_path_makes_it(self):
        _, proof, _ = stack_index.walk(copied(True))
        self.assertEqual(len(proof.stack_index_retry["copies"]), 1)
        with self.assertRaisesRegex(ValueError, "reads uninitialised local bytes"):
            stack_index.walk(copied(False))

    def test_the_address_the_routine_hands_back_is_no_more_certain_than_the_one_it_got(self):
        # The routine copies 4 bytes, or all 8 on a second call; the array is written whole through the r0 it hands back.
        for name, count, after in (
                ("two words through r0", 4, (0x2100, 0x6001, 0x6041)),                 # movs r1, #0; str r1, [r0]; str r1, [r0, #4]
                ("through a copy of r0", 4, (0x1c03, 0x2100, 0x6019, 0x6059, 0x2300)),  # adds r3, r0, #0; the same by r3; movs r3, #0
                ("by a second call", 4, (0x2108, 0x0609, 0x2208, copies.HELPER, 0x2300))):
            with self.subTest(name):
                stack_index.walk(copied(True, count, after))
                with self.assertRaisesRegex(ValueError, "reads uninitialised local bytes"):
                    stack_index.walk(copied(False, count, after))


    def test_the_cores_returned_address_still_protects_a_word_after_a_scalar_copy_result(self):
        # The helper returns sp on one path and work RAM on the other. R3 keeps that result.
        # The variable load makes the core defer the later SP spill to the frame-words analysis.
        # At sp+4 that spill holds sp. Reading it through R3 can recover sp, and a store at
        # offset 12 then overwrites the owner's saved LR. The byte load from sp+0 is harmless.
        def program(unsafe):
            access = (0x6859, 0x2201, 0x60ca) if unsafe else (0x7819, 0x2100)
            return [*stack_index.PROLOGUE, *stack_index.ZERO_FRAME, *stack_index.SAVE_ARGUMENT,
                    0x2002, 0x0600, *ODD, 0x4668, 0x2108, 0x0609, 0x2204, copies.HELPER,
                    0x1c03, 0x2203, 0x4022, *stack_index.INDEX, *stack_index.LOAD,
                    0x9101, 0x2100, *access, 0x2300, *stack_index.EPILOGUE]

        original = stack_values.Analysis.copy_site

        def scalar_result(analysis, state, site):
            result = original(analysis, state, site)
            return stack_values.TOP if result[0] == "O" else result

        # The original single-line mutant changed a possible copy result into TOP. The frame-words
        # step restores every alias the core retained at that call, so both versions must check it.
        for name, copy_site in (("possible result", original), ("scalar result", scalar_result)):
            with self.subTest(result=name), patch.object(stack_values.Analysis, "copy_site", copy_site):
                _, proof, _ = stack_index.walk(program(False))
                self.assertEqual(len(proof.stack_index_retry["copies"]), 1)
                self.assertEqual(proof.stack_index_retry["evidence"]["frame_words"]["pointer_words"], [-12])
                with self.assertRaisesRegex(ValueError,
                        "load through a possible stack address may reach the pointer-bearing local word at entry-SP-12"):
                    stack_index.walk(program(True))


# push {r4, lr}; sub sp, #8, all written; the return address, or 0, goes to sp+4; then sp[argument & 3] is read.
def index_beside(value, sure, stmia=False):
    keep = (0x4670 | 3,) if value == "return" else (0x2300,)                     # mov r3, lr; movs r3, #0
    to = (0xa801,) if sure else (0x2002, 0x0600, *ODD, 0xa801)                   # add r0, sp, #4
    return [*stack_index.PROLOGUE, *stack_index.ZERO_FRAME, *stack_index.SAVE_ARGUMENT, *keep, *to, 0xc008 if stmia else 0x6003,
            0x2000, 0x2300, 0x2203, 0x4022, *stack_index.INDEX, *stack_index.LOAD, *stack_index.EPILOGUE]


class ReturnWordTests(unittest.TestCase):
    def test_a_variable_index_excludes_a_word_that_may_hold_the_return_address(self):
        for sure in (True, False):
            for stmia in (False, True):
                with self.subTest(sure=sure, stmia=stmia):
                    with self.assertRaisesRegex(ValueError, "exclude pointer-bearing or return-carrying local words"):
                        stack_index.walk(index_beside("return", sure, stmia))
                    stack_index.walk(index_beside("number", sure, stmia))


def closure(body, sure):
    return closures.HEAD + "u32 func_08000200(void *list, struct Closure *other, u32 flag)\n{\n    u32 found;\n" \
        "    struct Closure closure;\n    struct Closure *place;\n" + body.replace("CHOOSE", "" if sure else "if (flag)\n        ") + \
        "    func_08000400(list, func_08000500, &closure);\n    return found;\n}\n"


# func_08000800 writes far above the frame, func_08000700 does not.
REPLACED = """
    found = 0;
    closure.argument = &found;
    closure.callback = func_08000800;
    place = other;
    CHOOSEplace = &closure;
    place->callback = func_08000700;
"""
READ_BACK = """    struct Closure first;
    u32 (*callback)(void *, u32 *);

    found = 0;
    first.argument = &found;
    first.callback = func_08000700;
    place = other;
    CHOOSEplace = &first;
    callback = place->callback;
    closure.argument = &found;
    closure.callback = callback;
"""


@unittest.skipUnless(data_calls.tools_present(), "fixed compiler and ARM tools required")
class NativeTests(unittest.TestCase):
    """match.py as a program, on compiled C."""
    # held is overwritten through *place; without that, held[5] is the saved return address.
    OWNER = """typedef unsigned int u32;
extern u32 *data_02000000[];
extern void func_08000400(u32 *buffer);
u32 func_08000200(u32 flag)
{
    u32 buffer[3];
    u32 *held;
    u32 **place;

    held = buffer;
    func_08000400(buffer);
    place = data_02000000;
    CHOOSEplace = &held;
    *place = 0;
    if (held)
        held[5] = 1;
    return 0;
}
"""

    def setUp(self):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        temporary = tempfile.TemporaryDirectory(prefix="certain_native_", dir=scratch)
        self.addCleanup(temporary.cleanup)
        self.base = Path(temporary.name)

    def outcome(self, name, source, callees, **options):
        root = data_calls.build(self.base / name, source, callees, **options)
        return data_calls.run(index_thunks(root) if options else root)

    def test_a_local_pointer_overwritten_on_one_path(self):
        for sure in (True, False):
            with self.subTest(sure=sure):
                code, output, report = self.outcome(
                    f"held_{sure}", self.OWNER.replace("CHOOSE", "" if sure else "if (flag)\n        "),
                    [("func_08000400", "movs r1, #0\nstr r1, [r0, #4]\nbx lr")])
                self.assertEqual(code, 0 if sure else 1, output)
                self.assertRegex(output, "verdict MATCH" if sure else LOST)

    def test_a_closure_word_through_an_address_one_path_has(self):
        for name, body in {"replaced": REPLACED, "read back": READ_BACK}.items():
            for sure in (True, False):
                with self.subTest(name, sure=sure):
                    code, output, _ = self.outcome(f"{name}_{sure}".replace(" ", "_"), closure(body, sure), closures.callees(),
                                                   large=True, function_literal_thunks=True)
                    self.assertEqual(code, 0 if sure else 1, output)
                    if not sure:        # the word has no value, so the call through it has no target
                        self.assertIn(f"closure-slot retry: buffer callee 0x08000400: buffer callee 0x08000500: buffer callee "
                                      f"0x{closures.R2T:08X}: {NOT_RETURN}", output)


@unittest.skipUnless(data_calls.tools_present(), "fixed compiler and ARM tools required")
class CalledFunctionTests(unittest.TestCase):
    """A called function puts the address of its caller's array into a word of its caller (protected-descriptor-word-v1).  Each
    program is correct as written; with a larger index each of the refused ones overwrites its saved registers on one path."""
    OWNER = """typedef unsigned int u32;
struct Descriptor { unsigned char *bytes; void (*callback)(unsigned char *); };
extern void func_08013000(u32 **slot, u32 *bytes, u32 flag);
extern void func_08011000(struct Descriptor *, u32, u32, u32);
extern void func_08012000(unsigned char *);
u32 func_08010000(u32 flag)
{
    unsigned char byte[4];
    struct Descriptor descriptor;
    u32 *slot;
    u32 **other;
    u32 bytes[2];

    bytes[0] = 0;
    bytes[1] = 0;
    slot = 0;
    other = (u32 **)0x02000000;
OWN    byte[0] = 0;
    descriptor.bytes = byte;
    descriptor.callback = func_08012000;
    func_08011000(&descriptor, 0, 0, 0);
    return 0;
}
"""
    WORKER = """struct Descriptor { unsigned char *bytes; void (*callback)(unsigned char *); };
void func_08011000(struct Descriptor *descriptor)
{
    descriptor->callback(descriptor->bytes);
}
"""
    CALLED = "typedef unsigned int u32;\nvoid func_08013000(u32 **slot, u32 *bytes, u32 flag)\n{\n    u32 **other;\n%s}\n"
    CALL, USE = "    func_08013000(&slot, bytes, flag);\n", "    if (slot)\n        slot[1] = 1;\n"
    STORES = "    *slot = bytes;\n"
    # name -> (the owner's statements, the called function's)
    ADMITTED = {
        "stored on every path, used by the owner": (CALL + USE, STORES),
        "stored on every path, used by the called function": (CALL, STORES + "    (*slot)[1] = 1;\n"),
        "overwritten for certain": (CALL + "    slot = 0;\n" + USE, STORES),
    }
    REFUSED = {
        "stored on one path, used by the owner": (CALL + USE, "    if (flag)\n        *slot = bytes;\n"),
        "stored on one path, used by the called function": (
            CALL, "    *slot = (u32 *)0x02000100;\n    if (flag)\n        *slot = bytes;\n    (*slot)[1] = 1;\n"),
        "cleared in the called function through an address one path has": (
            CALL + USE, STORES + "    other = (u32 **)0x02000200;\n    if (flag)\n        other = slot;\n    *other = 0;\n"),
        "called on one path": ("    if (flag)\n    " + CALL + USE, STORES),
        "cleared by the owner through an address one path has": (
            CALL + "    if (flag)\n        other = &slot;\n    *other = 0;\n" + USE, STORES),
    }

    def build(self, own, called):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="certain_called_", dir=scratch) as name:
            root = Path(name)
            with patch.object(callbacks, "BAD", self.CALLED % called):
                callbacks.fixture(root, source=self.OWNER.replace("OWN", own, 1), worker=self.WORKER)
            with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
                owner_admission.build(root, callbacks.A, selector=descriptor.SELECTOR)

    def test_a_word_every_path_gives_the_address(self):
        for name, program in self.ADMITTED.items():
            with self.subTest(name):
                self.build(*program)

    def test_a_word_that_may_hold_the_address_is_never_a_number(self):
        for name, program in self.REFUSED.items():
            with self.subTest(name), self.assertRaisesRegex(ValueError, certain_address.FORGOTTEN):
                self.build(*program)


class WordTests(unittest.TestCase):
    """The exact-word step of the closure and descriptor walks."""

    def memory(self, raw, *, sure, words, constants=None, aliases=None, protected=frozenset()):
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        proof = descriptor.ProtectedDescriptorWordProof.__new__(descriptor.ProtectedDescriptorWordProof)
        proof.stack_arguments, proof.word_reads = True, {}
        aliases = {R2: -8, **(aliases or {})}
        constants = {**(constants or {}), **({KEY + R2: -8} if sure else {})}
        result = proof.word_memory(next(decoder.disasm(raw.to_bytes(2, "little"), BASE)), aliases, constants,
                                   [(False, False, True)] * 2, words, -8, protected)
        return result, words, proof

    def test_a_store(self):
        for sure, left in ((True, {-8: ("constant", 9)}), (False, {})):
            with self.subTest(sure=sure):                                                       # str r0, [r2]
                _, words, _ = self.memory(0x6010, sure=sure, words={-8: ("constant", 3)}, constants={R0: 9})
                self.assertEqual(words, left)

    def test_a_store_that_may_miss_an_address(self):
        # str r0, [r2] of a number over a word a called function gave an address: gone, or refused.
        self.assertEqual(self.memory(0x6010, sure=True, words={-8: ("pointer", -4)}, constants={R0: 9})[1], {-8: ("constant", 9)})
        with self.assertRaisesRegex(ValueError, certain_address.FORGOTTEN):
            self.memory(0x6010, sure=False, words={-8: ("pointer", -4)}, constants={R0: 9})
        # A word the walk also has among its pointer-bearing ones stays refused for every later load.
        self.assertEqual(self.memory(0x6010, sure=False, words={-8: ("pointer", -4)}, protected=frozenset({-8}))[1], {})

    def test_a_word_outlives_the_local_it_points_to(self):
        proof = descriptor.ProtectedDescriptorWordProof.__new__(descriptor.ProtectedDescriptorWordProof)
        words = {-8: ("pointer", -4), -12: ("pointer", -4), -4: ("constant", 1)}
        proof.prune_words(words, [(False, False, True)] * 2)                                    # -12 lies below the frame
        self.assertEqual(words, {-8: ("pointer", -4), -4: ("constant", 1)})
        with self.assertRaisesRegex(ValueError, certain_address.FORGOTTEN):
            proof.prune_words({-4: ("pointer", -12)}, [(False, False, True)] * 2)

    def test_check_words(self):
        address, number = (-8, ("pointer", -4)), (-12, ("constant", 3))
        certain_address.check_words((), {-8}, (address, number), (address,))
        certain_address.check_words({-8}, (), (address, number))
        certain_address.check_words((), (), (number,))
        for states in (((address,), ()), ((), (address,)), ((number, address),)):
            with self.subTest(states), self.assertRaisesRegex(ValueError, certain_address.FORGOTTEN):
                certain_address.check_words({-12}, {-4}, *states)

    def test_the_owners_join(self):
        address, number = (-8, ("pointer", -4)), (-8, ("constant", 3))
        frame = ((False, False, True),) * 2

        def join(first, second, slots=((), ())):
            old, new = ((frozenset(), frame, (), (), held, words) for held, words in zip(slots, (first, second)))
            return match.join_walk_state(old, new, frame, {}, dict(second), ())[5]
        self.assertEqual(join((address,), (address,)), (address,))
        self.assertEqual(join((number,), ()), ())
        for first, second in (((address,), ()), ((), (address,)), ((address,), (number,)), ((number,), (address,))):
            with self.subTest(first=first, second=second):
                with self.assertRaisesRegex(ValueError, certain_address.FORGOTTEN):
                    join(first, second)
                # The owner's own store is among the pointer-bearing words, on either path: a load of it refuses.
                for slots in ((((-8, -4),), ()), ((), ((-8, -4),))):
                    self.assertEqual(join(first, second, slots), ())

    def test_a_store_of_an_address(self):
        _, words, _ = self.memory(0x6010, sure=True, words={}, aliases={R0: -4}, constants={KEY + R0: -4})
        self.assertEqual(words, {-8: ("pointer", -4)})
        for sure, noted in ((False, True), (True, False)):              # the base, or the stored address, on some paths only
            with self.subTest(sure=sure), self.assertRaisesRegex(ValueError, certain_address.STORED):
                self.memory(0x6010, sure=sure, words={}, aliases={R0: -4}, constants={KEY + R0: -4} if noted else {})

    def test_a_load(self):
        found = {}
        for sure in (True, False):                                                              # ldr r0, [r2]
            found[sure], _, proof = self.memory(0x6810, sure=sure, words={-8: ("constant", 3)})
            self.assertEqual(len(proof.word_reads), 1 if sure else 0)
        self.assertEqual(found, {True: (None, 3, True, False), False: (None, None, False, False)})
        # A frame address read this way is checked as one wherever it is used, so it needs no certainty.
        self.assertEqual(self.memory(0x6810, sure=False, words={-8: ("pointer", -4)})[0], ((R0, -4), None, True, False))

    def test_the_record_of_a_load_has_no_note(self):
        _, _, proof = self.memory(0x6810, sure=True, words={-8: ("constant", 3)})
        self.assertNotIn(KEY + R2, [number for key in proof.word_reads for number, _ in key[7]])


class StoreTests(unittest.TestCase):
    def test_a_payload_address_through_an_address_one_path_has(self):
        # The one proof whose core walk may store a frame address through a register.
        proof = conditional.ConditionalLocalBufferProof.__new__(conditional.ConditionalLocalBufferProof)
        proof.policy = next(iter(conditional.PAYLOAD_FIELDS))
        with self.assertRaisesRegex(ValueError, certain_address.STORED):
            match.stack_alias_store([(False, False, True)] * 2, {}, {R0: -4, R2: -8}, set(), -8, 4, R0, pointer_proof=proof,
                                    certain=False)


class NoteTests(unittest.TestCase):
    def test_only_a_walk_of_exact_words_passes_notes_on(self):
        proof = match.BufferCallProof(b"", None, stack_arguments=True)
        self.assertEqual(proof.argument_constants({R0: 3, KEY + R0: -4}), {})
        proof.word_provenance = True
        self.assertEqual(proof.argument_constants({R0: 3, KEY + R0: -4}), {KEY + R0: -4})

    def step(self, aliases, before, notes=(), written=(), formed=(), reloaded=()):
        old = {KEY + register: before[register] for register in notes}
        constants = {**old, R0: 5}
        certain_address.step(constants, aliases, (tuple(before.items()), tuple(old.items())), written, formed, reloaded)
        self.assertEqual(constants.pop(R0), 5)
        return {key - KEY: value for key, value in constants.items()}

    def test_what_one_instruction_does(self):
        held = {R2: -8, R4: -4}
        self.assertEqual(self.step(held, held, notes=(R2,)), {R2: -8})                          # kept
        self.assertEqual(self.step(held, held, notes=(R2, R4), written=(R4,)), {R2: -8})         # written: r4 loaded again
        self.assertEqual(self.step({**held, R0: -4}, held, notes=(R2,), written=(R0,), formed=((R0, R2),)),
                         {R2: -8, R0: -4})                                                     # adds r0, r2, #4
        self.assertEqual(self.step({**held, R0: -4}, held, notes=(R2,), written=(R0,), formed=((R0, R4),)), {R2: -8})
        self.assertEqual(self.step({R0: -8}, {}, written=(R0,), formed=((R0, match.ARM_REG_SP),)), {R0: -8})
        self.assertEqual(self.step({R2: -4}, held, notes=(R2, R4), written=(R2,), formed=((R2, R2),)), {R2: -4})
        self.assertEqual(self.step({}, held, notes=(R2, R4), written=(R2, R4)), {})
        self.assertEqual(self.step({R0: -4}, {}, written=(R0,)), {})                             # loaded from a pointer word
        self.assertEqual(self.step({R0: -4}, {}, written=(R0,), reloaded=(R0,)), {R0: -4})       # from an exact word

    def test_a_call_ends_the_notes_it_may_change(self):
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        call = next(decoder.disasm(bytes.fromhex("00f000f8"), BASE))
        add = next(decoder.disasm(bytes.fromhex("0131"), BASE))
        self.assertGreaterEqual(certain_address.changed(call, call.regs_access()[1]), match_clobbered())
        self.assertNotIn(R4, certain_address.changed(call, call.regs_access()[1]))
        self.assertEqual(certain_address.changed(add, (R0 + 1,)), {R0 + 1})

    def test_certain(self):
        proof = match.BufferCallProof(b"", None, stack_arguments=True)
        self.assertTrue(certain_address.certain(proof, {KEY + R2: -8}, {R2: -8}, R2))
        for constants, aliases in (({}, {R2: -8}), ({KEY + R2: -8}, {R2: -4}), ({KEY + R2: -8}, {}), ({KEY + R4: -8}, {R2: -8})):
            self.assertFalse(certain_address.certain(proof, constants, aliases, R2))
        self.assertTrue(certain_address.certain(proof, {}, {}, match.ARM_REG_SP))
        # Walks that join no two states with different addresses need no notes.
        self.assertTrue(certain_address.certain(None, {}, {R2: -8}, R2))
        self.assertTrue(certain_address.certain(match.BufferCallProof(b"", None), {}, {R2: -8}, R2))
        with patch.object(type(proof), "exact_alias_state_budget", 256):
            self.assertTrue(certain_address.certain(proof, {}, {R2: -8}, R2))

    def test_what_a_callee_starts_with_and_what_a_record_shows(self):
        constants = {R0: 3, KEY + R2: -8, KEY + R4: -4, KEY + LR: -12, -(1 << 30): 7}
        self.assertEqual(certain_address.arguments(constants), {KEY + R2: -8, KEY + LR: -12})
        self.assertEqual(certain_address.plain(constants), {R0: 3, -(1 << 30): 7})


def match_clobbered():
    return set(match.CALLER_CLOBBERED)


if __name__ == "__main__":
    unittest.main()
