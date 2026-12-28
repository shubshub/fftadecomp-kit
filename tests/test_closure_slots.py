"""Closure slots on the default path (closure_slot_profile): the retry, its kill set and its evidence."""
import ast
import json
import os
import re
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "tests"))
import match
import match_evidence as evidence
import call_via_target_profile as call_via
import certain_address
import closure_slot_profile as closure
import standing_premise
from test_data_buffer_calls import A, STORES, build, run, tools_present
from test_call_via_targets import index_thunks

R2T, R6T = match.RUNTIME_HELPERS["_call_via_r2"], match.RUNTIME_HELPERS["_call_via_r6"]

# The owner: func_0809A204's shape.  Its closure holds &found and a callback; the list walker calls
# the adapter once per node through R6, and the adapter calls the callback through R2 with the
# closure's two words.
HEAD = """typedef unsigned int u32;
struct Closure { u32 *argument; u32 (*callback)(void *, u32 *); };
extern void func_08000400(void *list, u32 (*adapter)(void *, struct Closure *), struct Closure *closure);
extern u32 func_08000500(void *node, struct Closure *closure);
extern u32 func_08000700(void *value, u32 *result);
extern u32 func_08000800(void *value, u32 *result);
extern void func_08000900(struct Closure *closure);
"""
OWNER = HEAD + """u32 func_08000200(void *list)
{
    u32 found;
    struct Closure closure;
    u32 (*callback)(void *, u32 *);

    found = 0;
    callback = func_08000700;
    closure.argument = &found;
    closure.callback = callback;
    func_08000400(list, func_08000500, &closure);
    return found;
}
"""
# K2: after the list walk, a callee given the closure whose walk refuses (an SWI) and which the
# dead-register rule would admit without words (R0 is written first).  Words and pointer slots keep
# that rule out (DeadStackRegisters.call), so the refusal stands: no call drops the words unwalked.
OWNER_AFTER = OWNER.replace("    return found;", "    func_08000900(&closure);\n    return found;")
# K2 with constant words (rv-T-2, C18): the owner kills both closure words with constant stores (the pointer
# slot is gone, the constant words stay live), then hands &found to a callee that writes every register it is
# given a frame address in (R0 = &found, R2 = &closure left over from the list walk) before any use, then
# refuses (an SWI).  Live words alone keep the dead-register rule out.
OWNER_DEAD_WORDS = (HEAD + "extern void func_08000A00(u32 *p);\n" + OWNER[len(HEAD):]).replace(
    # Constants of their own: the zero of `found` sits in a register that the call before may have changed.
    "    return found;", "    closure.argument = (u32 *)4;\n    closure.callback = (void *)8;\n"
    "    func_08000A00(&found);\n    return found;")
DEAD_WORDS = "movs r0, #0\nmovs r2, #0\nswi 0x05\nbx lr"
# K3: the callback word is stored on a loop of the owner.
OWNER_LOOP = HEAD + """u32 func_08000200(void *list, u32 count)
{
    u32 found, i;
    struct Closure closure;

    found = 0;
    closure.argument = &found;
    for (i = 0; i < count; i++) {
        closure.callback = func_08000700;
        func_08000400(list, func_08000500, &closure);
    }
    return found;
}
"""
# K4: two paths store different callbacks.
OWNER_JOIN = HEAD + """u32 func_08000200(void *list, u32 flag)
{
    u32 found;
    struct Closure closure;

    found = 0;
    closure.argument = &found;
    if (flag)
        closure.callback = func_08000700;
    else
        closure.callback = func_08000800;
    func_08000400(list, func_08000500, &closure);
    return found;
}
"""
LIST = (f"push {{r4, r5, r6, lr}}\nadds r5, r2, #0\nadds r6, r1, #0\nldr r4, [r0]\n1: cmp r4, #0\nbeq 2f\n"
        f"adds r0, r4, #0\nadds r1, r5, #0\nbl 0x{R6T:08X}\nldr r4, [r4]\nb 1b\n2: pop {{r4, r5, r6}}\n"
        f"pop {{r0}}\nbx r0")


def adapter(before_reload="", after_reload="", before_call=""):
    # ``before_call``: text that allocates stack goes there, since SP may not move down after a call.
    return (f"push {{r4, lr}}\nadds r4, r1, #0\n{before_call}bl 0x08000600\n{before_reload}ldr r1, [r4]\n{after_reload}"
            f"ldr r2, [r4, #4]\nbl 0x{R2T:08X}\npop {{r4}}\npop {{r1}}\nbx r1\n.align 2\n"
            f"1: .word 0x08000801\n3: .word 0x02000000")


ADAPTER = adapter()
GETTER = "ldr r0, [r0, #4]\nbx lr"
CALLBACK = "movs r2, #1\nstr r2, [r1]\nmovs r0, #1\nbx lr"
BAD = "movs r2, #1\nstr r2, [r1, #64]\nmovs r0, #1\nbx lr"       # far above the owner's frame
DEAD = "movs r0, #0\nswi 0x05\nbx lr"                               # refused walk, R0 dead on entry
CALLS_UNPLACED = "push {lr}\nldr r0, [r0, #8]\nbl 0x08000900\nmovs r0, #1\npop {r1}\nbx r1"
UNPLACED = "movs r1, #0\nstrb r1, [r0, #2]\nbx lr"                  # a store the walk cannot place
# K6 (kdes-k6): the callback stores through a pointer read from memory (CALLS_UNPLACED) and then escapes
# &found to a global; with a frame address as the index of a store the walk cannot place; with a block
# store through such a pointer.
UNPLACED_THEN_ESCAPE = ("push {r4, lr}\nadds r4, r1, #0\nldr r0, [r0, #8]\nbl 0x08000900\nldr r3, 1f\n"
                        "str r4, [r3]\nmovs r0, #1\npop {r4}\npop {r1}\nbx r1\n.align 2\n1: .word 0x02000000")
ALIAS_INDEX = "push {lr}\nldr r0, [r0, #8]\nmovs r2, #0\nstrb r2, [r0, r1]\nmovs r0, #1\npop {r1}\nbx r1"
UNPLACED_BLOCK = "push {lr}\nldr r0, [r0, #8]\nmovs r2, #0\nstmia r0!, {r2}\nmovs r0, #1\npop {r1}\nbx r1"
# A frame address the callback inherits in R4-R11 (rv-k6 F1).  The list walker (LIST) keeps &closure in R5
# across its call to the adapter, and the adapter calls the callback through the closure word.  The callback
# is walked with R0-R3 only, so R5 is not one of its aliases: the callee-saved check of the list walker's call
# must walk the callback at its closure-word target, where it sees R5 used as an address.  A1 stores through
# R5 into closure.argument; A2 loads closure.argument (&found) through R5 and stores found = 1; A3 retargets
# closure.callback to BAD (which writes above &found).  A4, through the adapter's own R4 = &closure, is the
# adapter's own check's; A5, the callback's SP copy used above its own frame, is its frame proof's.
INHERITED_STORE = "movs r2, #0\nstrb r2, [r5]\nmovs r0, #1\nbx lr"
INHERITED_LOAD_STORE = "ldr r3, [r5]\nmovs r2, #1\nstr r2, [r3]\nmovs r0, #1\nbx lr"
INHERITED_RETARGET = "ldr r3, 1f\nstr r3, [r5, #4]\nmovs r0, #1\nbx lr\n.align 2\n1: .word 0x08000801"
ADAPTER_R4_STORE = "movs r2, #0\nstrb r2, [r4]\nmovs r0, #1\nbx lr"
SP_COPY_ABOVE = "push {lr}\nmov r3, sp\nmovs r2, #0\nstr r2, [r3, #8]\nmovs r0, #1\npop {r1}\nbx r1"


# CF-1 (rv-T-2): a walked callee stores a frame address into an owner word.  cf1c: the callback stores
# &found into found, and the owner returns found.  cf1h: then the owner kills its pointer word and
# writes 64 bytes past what it reloads from found.  cf1g: a direct callee given &found stores it there.
SPILL_SELF = "str r1, [r1]\nmovs r0, #1\nbx lr"
OWNER_WRITE = OWNER.replace("    return found;", """    closure.argument = 0;
    ((u32 *)found)[16] = 0;
    return 0;""")
OWNER_DIRECT = (HEAD + "extern void func_08000A00(u32 *p);\n" + OWNER[len(HEAD):]).replace(
    "    return found;", "    closure.argument = 0;\n    func_08000A00(&found);\n    return found;")
DIRECT = "str r0, [r0]\nbx lr"


def callees(adapter_body=ADAPTER, callback=CALLBACK, ninth="bx lr"):
    return [("func_08000400", LIST), ("func_08000500", adapter_body), ("func_08000600", GETTER),
            ("func_08000700", callback), ("func_08000800", BAD), ("func_08000900", ninth)]


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class ClosureNativeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="closure_slots_", dir=scratch)
        cls.base = Path(cls.temporary.name)
        cls.root = index_thunks(build(cls.base / "owner", OWNER, callees(), large=True,
                                      function_literal_thunks=True))
        cls.code, cls.output, cls.report = run(cls.root)

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def case(self, name, source=OWNER, **changes):
        root = index_thunks(build(self.base / name, source, callees(**changes), large=True,
                                  function_literal_thunks=True))
        return run(root)

    def refused(self, name, reason, source=OWNER, **changes):
        code, output, report = self.case(name, source, **changes)
        self.assertNotEqual(code, 0, report)
        self.assertIn(f"{closure.TRIGGER}; closure-slot retry: ", output)
        self.assertRegex(output.split("closure-slot retry: ", 1)[1], reason)
        return output

    def closure_lines(self, report):
        return [line for line in report.splitlines() if line.startswith(closure.LINE)]

    def test_owner_closure_is_admitted_with_its_words(self):
        self.assertEqual(self.code, 0, self.output[-3000:])
        lines = self.closure_lines(self.report)
        self.assertEqual(len(lines), 4, lines)
        # K6 kept nothing: today's summary, and no kept-store line (the record has no "unplaced" key).
        self.assertEqual(lines[0], f"{closure.LINE}`{closure.NAME}` after `{closure.TRIGGER}`: {closure.SUMMARY}")
        self.assertRegex(lines[1], r"0x08000200 sp-\d+ = pointer sp-\d+; stored at 0x080002[0-9A-F]{2}; "
                                   r"reloaded at 0x0800050[0-9A-F]$")
        self.assertRegex(lines[2], r"0x08000200 sp-\d+ = constant 0x08000701; stored at 0x080002[0-9A-F]{2}; "
                                   r"reloaded at 0x0800050[0-9A-F]$")
        # The list walker keeps &closure in R5 across its call to the adapter: that call's callee-saved check
        # walks the adapter's call through the closure word at its target, instead of premising it.
        self.assertRegex(lines[3], r"the callee-saved check walked the call at 0x0800050[0-9A-F] in 0x08000500 at "
                                   r"its closure-word target 0x08000700$")
        self.assertNotRegex(self.report, r"\* callee-saved premise: call at 0x0800050[0-9A-F] in 0x08000500")
        # T2 resolves the adapter's call through the slot and names it.
        self.assertRegex(self.report, r"_call_via_r2 = 0x08000701 -> 0x08000700 \(fact; origins pool "
                                      r"0x080002[0-9A-F]{2}, slot 0x080002[0-9A-F]{2}; crossed none\)")

    def test_the_root_walk_check_walks_the_closure_word_call_one_call_down(self):
        # OWNER_AFTER keeps &closure in R4 across the list walk (for its call to func_08000900 after it), so the
        # root walk checks the owner's call to the walker with R4 watched; the walker saves R4 in its frame and
        # calls the adapter.  That check is given its own capture (the adapter's closure-word call, below the
        # walker's call to the adapter), walks the adapter instead of using its summary, and walks the
        # closure-word call at its target: no callee-saved premise.
        import contextlib
        import io
        import callee_saved_watch as watch
        root = index_thunks(build(self.base / "held", OWNER_AFTER, callees(), large=True, function_literal_thunks=True))
        checks = []
        real = watch.Checker.call

        def spy(checker, target, watched, constants=None, **kwargs):
            checks.append((kwargs.get("caller"), target, frozenset(watched), kwargs.get("slot_targets")))
            return real(checker, target, watched, constants, **kwargs)
        with patch.object(watch.Checker, "call", spy), patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")), \
                patch.object(sys, "argv", ["match.py", "--root", str(root), "0x08000200"]), \
                contextlib.redirect_stdout(io.StringIO()) as printed:
            self.assertEqual(match.main(), 0, printed.getvalue()[-3000:])
        report = (root / "docs/match/08000200.md").read_text()
        owner = [(watched, targets) for caller, target, watched, targets in checks
                 if (caller, target) == (A, 0x08000400)]
        self.assertTrue(owner, checks)
        for watched, targets in owner:
            self.assertEqual(watched, {4})
            ((chain, site), target), = targets.items()
            self.assertEqual(len(chain), 1)
            self.assertTrue(0x08000400 <= chain[0] < 0x08000500, hex(chain[0]))
            self.assertTrue(0x08000500 <= site < 0x08000600, hex(site))
            self.assertEqual(target, 0x08000700)
        self.assertNotIn("* callee-saved premise: ", report)
        self.assertRegex(report, r"the callee-saved check walked the call at 0x0800050[0-9A-F] in 0x08000500 at "
                                 r"its closure-word target 0x08000700\n")

    def test_report_replays_and_binds_every_closure_line(self):
        with patch.dict(os.environ, FFTA_ROM=str(self.root / "baserom.bin")):
            self.assertTrue(evidence.report_matches(self.report, self.root, A))
            for line in self.closure_lines(self.report):
                self.assertFalse(evidence.report_matches(self.report.replace(line + "\n", ""), self.root, A))
            # Without the rule the replay refuses the walk the report states.
            with patch.object(closure.POLICY, "enabled", False):
                self.assertFalse(evidence.report_matches(self.report, self.root, A))

    def test_k1_callee_rewrite_is_the_value_walked(self):
        # The adapter replaces the callback word with BAD|1 before the reload: the walk takes BAD.
        self.refused("k1_rewrite", r"0x08000800: buffer access is unaligned or outside allocated local words",
                     adapter_body=adapter(before_reload="ldr r2, 1f\nstr r2, [r4, #4]\n"))

    def test_k1_callee_scalar_store_removes_the_value(self):
        self.refused("k1_scalar", r"_call_via_r2|indirect|not an exact|unresolved",
                     adapter_body=adapter(before_reload="str r0, [r4, #4]\n"))

    def test_k1_partial_store_over_a_pointer_word_refuses(self):
        self.refused("k1_partial", r"partial or unsupported store overlaps a live pointer word",
                     adapter_body=adapter(before_reload="strb r0, [r4]\n"))

    def test_k2_dead_register_rule_does_not_replace_a_call_made_with_words(self):
        self.refused("k2_dead", r"0x08000900: non-leaf calls and interrupts require linked CFG verification",
                     source=OWNER_AFTER, ninth=DEAD)

    def test_k2_dead_register_rule_does_not_replace_a_call_made_with_constant_words(self):
        root = index_thunks(build(self.base / "k2_dead_words", OWNER_DEAD_WORDS,
                                  callees() + [("func_08000A00", DEAD_WORDS)], large=True,
                                  function_literal_thunks=True))
        code, output, report = run(root)
        self.assertNotEqual(code, 0, report)
        self.assertIn("closure-slot retry: buffer callee 0x08000A00: non-leaf calls and interrupts require "
                      "linked CFG verification", output)

    def test_k2_memory_writing_swi_in_a_walked_callee_refuses(self):
        self.refused("k2_swi", r"0x08000900: non-leaf calls and interrupts require linked CFG verification",
                     source=OWNER_AFTER, ninth="movs r2, #1\nswi 0x0B\nbx lr")

    def test_k2_escape_to_a_global_refuses(self):
        self.refused("k2_escape", r"unknown store can invalidate a live pointer word",
                     adapter_body=adapter(after_reload="ldr r3, 3f\nstr r4, [r3]\n"))

    def test_k3_owner_store_on_a_loop_refuses(self):
        self.refused("k3_loop", r"closure slot reloaded from an owner store on a loop", source=OWNER_LOOP)

    def test_k4_differing_values_at_a_join_refuse(self):
        self.refused("k4_join", r"_call_via_r2|indirect|not an exact|unresolved", source=OWNER_JOIN)

    def test_k5_callee_frame_reuse_refuses(self):
        self.refused("k5_lifetime", r"descriptor word lifetime excludes allocation after deallocation",
                     adapter_body=adapter(before_call="sub sp, #8\nadd sp, #8\nsub sp, #8\nadd sp, #8\n"))
        # After the adapter's call the core walk refuses the first allocation already.
        code, output, _ = self.case("k5_after_call", adapter_body=adapter(
            before_reload="sub sp, #8\nadd sp, #8\nsub sp, #8\nadd sp, #8\n"))
        self.assertNotEqual(code, 0)
        self.assertIn("SP moves down after a call", output)

    def test_k5_lifetime_sees_a_release_built_with_a_shift(self):
        # MOVS, LSLS, ADD SP releases the frame like ADD SP,#imm does: nothing may be allocated after it.
        release = "sub sp, #8\nmovs r3, #2\nlsls r3, r3, #2\nadd sp, r3\n"
        self.refused("k5_shifted", r"descriptor word lifetime excludes allocation after deallocation",
                     adapter_body=adapter(before_call=release + "sub sp, #8\nadd sp, #8\n"))
        code, output, report = self.case("k5_shifted_once", adapter_body=adapter(before_call=release))
        self.assertEqual(code, 0, output[-2000:])
        self.assertIn("verdict MATCH", output)

    def test_cf1_callee_stores_of_a_frame_address_refuse(self):
        for name, source, extra in (("cf1c", OWNER, {"callback": SPILL_SELF}),
                                    ("cf1h", OWNER_WRITE, {"callback": SPILL_SELF})):
            with self.subTest(name):
                self.refused(name, r"buffer pointers cannot be stored or spilled", source, **extra)
        # cfpp: the adapter stores &closure over closure.argument (&found), a pointer over a pointer.
        self.refused("cfpp", r"buffer pointers cannot be stored or spilled",
                     adapter_body=adapter(before_reload="str r4, [r4]\n"))
        root = index_thunks(build(self.base / "cf1g", OWNER_DIRECT, callees() + [("func_08000A00", DIRECT)],
                                  large=True, function_literal_thunks=True))
        code, output, report = run(root)
        self.assertNotEqual(code, 0, report)
        self.assertIn(f"{closure.TRIGGER}; closure-slot retry: ", output)
        self.assertRegex(output.split("closure-slot retry: ", 1)[1], r"buffer pointers cannot be stored or spilled")

    def test_k6_unplaced_store_keeps_the_words_under_the_frame_premise(self):
        # The callback loads a pointer from the node and calls a function that stores through it while
        # &found is live in the closure word: the words survive, so the list walker's next adapter call
        # reloads both, under the frame premise line the report states.
        root = index_thunks(build(self.base / "k6_kept", OWNER, callees(callback=CALLS_UNPLACED, ninth=UNPLACED),
                                  large=True, function_literal_thunks=True))
        code, output, report = run(root)
        self.assertEqual(code, 0, output[-3000:])
        lines = report.splitlines()
        verification = [index for index, line in enumerate(lines) if line.startswith("* verification: ")]
        self.assertEqual(len(verification), 1, report)
        self.assertEqual(lines[verification[0] + 1], standing_premise.LINE)
        self.assertEqual(lines.count(standing_premise.LINE), 1)
        slots = self.closure_lines(report)
        self.assertEqual(len(slots), 6, slots)
        self.assertEqual(slots[0], f"{closure.LINE}`{closure.NAME}` after `{closure.TRIGGER}`: {closure.SUMMARY_KEPT}")
        # found = 0 survives the kept store (this callback never writes it), so the owner's own reload of it
        # for the return is a reload of a known constant; the callee that writes it (CALLBACK) leaves none.
        self.assertRegex(slots[1], r"0x08000200 sp-\d+ = constant 0x00000000; stored at 0x080002[0-9A-F]{2}; "
                                   r"reloaded at 0x080002[0-9A-F]{2}$")
        self.assertRegex(slots[2], r"0x08000200 sp-\d+ = pointer sp-\d+; stored at 0x080002[0-9A-F]{2}; "
                                   r"reloaded at 0x0800050[0-9A-F]$")
        self.assertRegex(slots[3], r"0x08000200 sp-\d+ = constant 0x08000701; stored at 0x080002[0-9A-F]{2}; "
                                   r"reloaded at 0x0800050[0-9A-F]$")
        self.assertRegex(slots[4], r"the callee-saved check walked the call at 0x0800050[0-9A-F] in 0x08000500 at "
                                   r"its closure-word target 0x08000700$")
        self.assertEqual(slots[5], f"{closure.LINE}0x08000200 keeps every word across the stores the walk cannot "
                                   f"place at 0x08000902, under `{standing_premise.POLICY}` (the frame premise line)")
        self.assertNotIn("* callee-saved premise: ", report)
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            self.assertTrue(evidence.report_matches(report, root, A))
            # Every K6 line is bound: without the kept line, or with today's summary, the replay refuses.
            self.assertFalse(evidence.report_matches(report.replace(slots[5] + "\n", ""), root, A))
            self.assertFalse(evidence.report_matches(report.replace(
                slots[0], f"{closure.LINE}`{closure.NAME}` after `{closure.TRIGGER}`: {closure.SUMMARY}"), root, A))
            # The one policy object: off, the replay refuses the walk the report states.
            with patch.object(closure.UNPLACED, "enabled", False):
                self.assertFalse(evidence.report_matches(report, root, A))

    def test_k6_frame_address_stored_after_a_kept_store_refuses_at_that_store(self):
        # The store the walk cannot place (in 0x08000900) keeps the words; the callback then stores &found, a
        # tracked frame address, through a global's address.  That store is not kept (its value is a frame
        # address), so the selector's step refuses it at 0x08000700, while a pointer word is live; finish's
        # escape check is not what refuses here.
        self.refused("k6_escape", r"0x08000700: unknown store can invalidate a live pointer word",
                     callback=UNPLACED_THEN_ESCAPE, ninth=UNPLACED)

    def test_k6_escape_before_a_store_the_walk_cannot_place_refuses(self):
        self.refused("k6_escape_first", r"0x08000500: unknown store can invalidate a live pointer word",
                     adapter_body=adapter(after_reload="ldr r3, 3f\nstr r4, [r3]\n"), callback=CALLS_UNPLACED,
                     ninth=UNPLACED)

    def test_k6_frame_address_index_refuses(self):
        self.refused("k6_index", r"0x08000700: unknown store can invalidate a live pointer word", callback=ALIAS_INDEX)

    def test_k6_inherited_frame_addresses_refuse(self):
        # Each refuses.  At kit main 6c34fba76 A1-A4 refused at K6 (A5 at its frame proof); with K6's keep but
        # without the callee-saved check walking the closure-word target, A1-A3 were admitted under that
        # check's premise for the adapter's call (rv-k6 F1).
        watched = r"callee 0x08000700: a memory access base at 0x0800070[0-9A-F] uses a watched callee-saved register's value"
        for name, callback, reason in (
                ("a1_inherited_store", INHERITED_STORE, r"^buffer callee 0x08000400: " + watched),
                ("a2_inherited_load_store", INHERITED_LOAD_STORE, r"^buffer callee 0x08000400: " + watched),
                ("a3_inherited_retarget", INHERITED_RETARGET, r"^buffer callee 0x08000400: " + watched),
                ("a4_adapter_r4_store", ADAPTER_R4_STORE, r"^buffer callee 0x08000400: buffer callee 0x08000500: " + watched),
                ("a5_sp_copy_above", SP_COPY_ABOVE, r"^buffer callee 0x08000400: buffer callee 0x08000500: buffer callee "
                 r"0x08000700: stack-alias access is unaligned or outside the tracked frame")):
            with self.subTest(name):
                self.refused(name, reason, callback=callback)

    def test_k6_block_store_refuses(self):
        self.refused("k6_block", r"0x08000700: descriptor effects require a proved bounded base for block writes",
                     callback=UNPLACED_BLOCK)


class ClosureUnitTests(unittest.TestCase):
    OWNER_SPAN = 0x08000200

    def proof(self):
        rom = bytes(0x1000)
        mapping = b'[{"rom": "0x08000200", "end": "0x08000240", "mode": "thumb"}]'
        proof = match.BufferCallProof(rom, mapping, stack_arguments=True, call_via_targets=True)
        closure.activate(proof, self.OWNER_SPAN, bytes(0x40), closure.TRIGGER)
        return proof

    @staticmethod
    def certain(aliases, constants):
        """The (aliases, constants) of a walk in which every path has these addresses."""
        return aliases, {**constants, **{certain_address.KEY + register: offset for register, offset in aliases.items()}}

    def instruction(self, code, address):
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        return next(decoder.disasm(code, address))

    def test_trigger_is_the_innermost_reason_only(self):
        policy = closure.RetryPolicy(True)
        self.assertTrue(policy.triggered(ValueError(closure.TRIGGER)))
        self.assertTrue(policy.triggered(ValueError(
            f"buffer callee 0x080C7CC0: buffer callee 0x0809ABE8: {closure.TRIGGER}")))
        for text in (f"{closure.TRIGGER}; more", f"x: {closure.TRIGGER}", "unsupported stack-alias use or escape"):
            self.assertFalse(policy.triggered(ValueError(text)), text)
        self.assertFalse(closure.RetryPolicy(False).triggered(ValueError(closure.TRIGGER)))

    def test_retry_leaves_other_refusals_and_other_proofs_alone(self):
        plain = ValueError(closure.TRIGGER)
        off = lambda: match.BufferCallProof(bytes(0x1000), b"[]", stack_arguments=True)
        with self.assertRaises(ValueError) as caught:
            closure.retry(plain, lambda proof: [], off, b"", 0x08000200)
        self.assertIs(caught.exception, plain)
        other = ValueError("unrelated refusal")
        with self.assertRaises(ValueError) as caught:
            closure.retry(other, lambda proof: [], off, b"", 0x08000200)
        self.assertIs(caught.exception, other)

    def test_callee_store_never_makes_a_word_and_kind_change_removes_it(self):
        proof, stack = self.proof(), [(False, False, True)] * 4
        store = self.instruction(b"\x08\x60", 0x08000400)        # str r0, [r1]: a walked callee
        words = {}
        closure.word_memory(proof, store, *self.certain({match.ARM_REG_R1: -8}, {match.ARM_REG_R0: 5}), stack, words,
                            -16, frozenset())
        self.assertEqual(words, {})
        words = {-8: ("pointer", -16)}
        closure.word_memory(proof, store, *self.certain({match.ARM_REG_R1: -8}, {match.ARM_REG_R0: 5}), stack, words,
                            -16, frozenset({-8}))
        self.assertEqual(words, {})                   # a constant over a pointer word: removed (a slot reload refuses)
        words = {-8: ("constant", 5)}
        with self.assertRaisesRegex(ValueError, "^buffer pointers cannot be stored or spilled$"):
            closure.word_memory(proof, store, *self.certain({match.ARM_REG_R1: -8, match.ARM_REG_R0: -16}, {}), stack, words,
                                -16, frozenset())       # an alias stored by a callee: the plain refusal (CF-1)
        words = {}
        with self.assertRaisesRegex(ValueError, "^buffer pointers cannot be stored or spilled$"):
            closure.word_memory(proof, store, *self.certain({match.ARM_REG_R1: -8, match.ARM_REG_R0: -16}, {}), stack, words,
                                -16, frozenset())       # into a plain local word too
        words = {-8: ("constant", 5)}
        closure.word_memory(proof, store, *self.certain({match.ARM_REG_R1: -8}, {match.ARM_REG_R0: 7}), stack, words,
                            -16, frozenset())
        self.assertEqual(words, {-8: ("constant", 7)})  # same kind: the new value

    def test_callee_pointer_over_pointer_refuses_and_the_owner_replaces(self):
        # Only the owner stores a frame address (CF-1): a walked callee replacing one pointer word with
        # another refuses; the same store at an owner site gives the word the new pointer.
        proof, stack = self.proof(), [(False, False, True)] * 4
        aliases = {match.ARM_REG_R1: -8, match.ARM_REG_R0: -12}
        words = {-8: ("pointer", -16)}
        with self.assertRaisesRegex(ValueError, "^buffer pointers cannot be stored or spilled$"):
            closure.word_memory(proof, self.instruction(b"\x08\x60", 0x08000400), *self.certain(aliases, {}), stack, words,
                                -16, frozenset({-8}))
        words = {-8: ("pointer", -16)}
        closure.word_memory(proof, self.instruction(b"\x08\x60", 0x08000210), *self.certain(aliases, {}), stack, words,
                            -16, frozenset({-8}))
        self.assertEqual(words, {-8: ("pointer", -12)})

    def test_imported_stale_words_keep_a_word_result_and_its_words(self):
        # A walked callee's released (stale) words are moved into the caller's terms; the result keeps
        # its type and the words it carries (its constructor takes two arguments).
        import protected_descriptor_word_profile as descriptor
        proof = match.BufferCallProof(bytes(0x1000), b"[]", stack_arguments=True)
        stale = match.FORWARD_STALE_BASE - 8
        for kind in (closure.WordResult, descriptor.WordResult):
            with self.subTest(kind.__module__):
                result = kind({match.ARM_REG_R0: -16, stale: -24}, {-8: ("pointer", -16), -4: ("constant", 5)})
                aliases = {}
                kept = proof.import_stale_words(result, aliases, 2)
                self.assertIs(type(kept), kind)
                self.assertEqual(dict(kept), {match.ARM_REG_R0: -16})
                self.assertEqual(kept.words, result.words)
                self.assertEqual(dict(result), {match.ARM_REG_R0: -16, stale: -24})   # the input is unchanged
                self.assertEqual(aliases, {match.FORWARD_STALE_BASE - 16: -24})
        plain = proof.import_stale_words({match.ARM_REG_R1: -4, stale: -24}, {}, 0)
        self.assertEqual((type(plain), plain), (dict, {match.ARM_REG_R1: -4}))

    def test_owner_store_over_a_fact_with_its_plain_value_is_a_store(self):
        proof, stack = self.proof(), [(False, False, True)] * 4
        store = self.instruction(b"\x01\x90", 0x08000212)        # str r0, [sp, #4]: the owner
        words = {-12: ("constant", call_via.CallTarget(0x08000701, {("pool", 0x08000230)}))}
        closure.word_memory(proof, store, {}, {match.ARM_REG_R0: 0x08000701}, stack, words, -16, frozenset())
        self.assertIs(type(words[-12][1]), int)
        self.assertEqual(proof.closure_slots.stores, {-12: {0x08000212}})

    def test_owner_store_makes_a_word_and_records_its_site(self):
        proof, stack = self.proof(), [(False, False, True)] * 4
        store = self.instruction(b"\x01\x90", 0x08000210)        # str r0, [sp, #4]: the owner
        words = {}
        closure.word_memory(proof, store, {}, {match.ARM_REG_R0: 9}, stack, words, -16, frozenset())
        self.assertEqual(words, {-12: ("constant", 9)})
        self.assertEqual(proof.closure_slots.stores, {-12: {0x08000210}})

    def test_k6_unplaced_store_kills_constants_and_keeps_words_with_a_live_pointer(self):
        proof, stack = self.proof(), [(False, False, True)] * 4
        store = self.instruction(b"\x08\x60", 0x08000400)        # str r0, [r1], r1 unplaced
        words = {-8: ("constant", 5), -12: ("constant", 6)}
        closure.word_memory(proof, store, {}, {}, stack, words, -16, frozenset())
        self.assertEqual(words, {})                    # no frame address live: every value removed, as before
        self.assertEqual(proof.closure_slots.kept, set())
        fact = call_via.CallTarget(0x08000701, {("pool", 0x08000230)}, {(0x08000300, 0x08000700, 4)})
        words = {-8: ("pointer", -16), -12: ("constant", fact), -4: ("constant", 6)}
        kept = dict(words)
        result = closure.word_memory(proof, store, {}, {match.ARM_REG_R0: 3}, stack, words, -16, frozenset({-8}))
        self.assertEqual(result, (None, None, False, False))
        self.assertEqual(words, kept)                  # every word, value, kind and fact unchanged
        self.assertIs(words[-12][1], fact)
        self.assertEqual(proof.closure_slots.kept, {0x08000400})
        for name, code in (("strh r0, [r1, #2]", b"\x48\x80"), ("strb r0, [r1, #3]", b"\xc8\x70")):
            with self.subTest(name):
                words = dict(kept)
                closure.word_memory(proof, self.instruction(code, 0x08000410), {}, {}, stack, words, -16,
                                    frozenset({-8}))
                self.assertEqual(words, kept)
        self.assertEqual(proof.closure_slots.kept, {0x08000400, 0x08000410})
        with patch.object(closure.UNPLACED, "enabled", False), \
                self.assertRaisesRegex(ValueError, "^unknown store can invalidate a live pointer word$"):
            closure.word_memory(proof, store, {}, {}, stack, dict(kept), -16, frozenset({-8}))

    def test_k6_keeps_nothing_on_a_load_and_leaves_placed_stores_to_k1(self):
        proof, stack = self.proof(), [(False, False, True)] * 4
        live = {-8: ("pointer", -16), -12: ("constant", 6)}
        words = dict(live)
        load = self.instruction(b"\x08\x68", 0x08000400)         # ldr r0, [r1], r1 unplaced
        self.assertEqual(closure.word_memory(proof, load, {}, {}, stack, words, -16, frozenset({-8})),
                         (None, None, False, False))
        self.assertEqual((words, proof.closure_slots.kept), (live, set()))
        # str r0, [sp, #4] at a callee site while a pointer word is live: placed, so K1 replaces the value
        # (a walked callee replaces a constant with a constant), and nothing is kept.
        words = dict(live)
        closure.word_memory(proof, self.instruction(b"\x01\x90", 0x08000400), {}, {match.ARM_REG_R0: 9}, stack,
                            words, -16, frozenset({-8}))
        self.assertEqual((words, proof.closure_slots.kept), ({-8: ("pointer", -16), -12: ("constant", 9)}, set()))
        # str r0, [r1] with r1 = sp-12: placed through an alias, same.
        words = dict(live)
        closure.word_memory(proof, self.instruction(b"\x08\x60", 0x08000400),
                            *self.certain({match.ARM_REG_R1: -12}, {match.ARM_REG_R0: 9}), stack, words, -16, frozenset({-8}))
        self.assertEqual((words, proof.closure_slots.kept), ({-8: ("pointer", -16), -12: ("constant", 9)}, set()))

    def test_k6_refuses_frame_addresses_in_a_store_the_walk_cannot_place(self):
        proof, stack = self.proof(), [(False, False, True)] * 4
        live = {-8: ("pointer", -16), -12: ("constant", 6)}
        cases = (("value: str r0, [r1], r0 = sp-16", b"\x08\x60", {match.ARM_REG_R0: -16}, {}),
                 ("index: strb r2, [r0, r1], r1 = sp-16", b"\x42\x54", {match.ARM_REG_R1: -16}, {}),
                 ("placed base, unknown index: strb r2, [r1, r0], r1 = sp-16", b"\x0a\x54",
                  {match.ARM_REG_R1: -16}, {}))
        for name, code, aliases, constants in cases:
            with self.subTest(name), \
                    self.assertRaisesRegex(ValueError, "^unknown store can invalidate a live pointer word$"):
                closure.word_memory(proof, self.instruction(code, 0x08000400), aliases, constants, stack,
                                    dict(live), -16, frozenset({-8}))
        self.assertEqual(proof.closure_slots.kept, set())

    def test_k7_call_target_reload_keeps_crossings_and_names_the_slot(self):
        proof, stack = self.proof(), [(False, False, True)] * 4
        proof.closure_slots.stores[-12] = {0x08000210}
        stored = call_via.CallTarget(0x08000701, {("pool", 0x08000230)}, {(0x08000300, 0x08000700, 4)})
        load = self.instruction(b"\x0a\x68", 0x08000500)         # ldr r2, [r1]
        loaded, constant, word_load, _ = closure.word_memory(
            proof, load, *self.certain({match.ARM_REG_R1: -12}, {}), stack, {-12: ("constant", stored)}, -16, frozenset())
        self.assertTrue(word_load)
        self.assertIsNone(loaded)
        self.assertIsInstance(constant, call_via.CallTarget)
        self.assertEqual(int(constant), 0x08000701)
        self.assertEqual(constant.origins, {("pool", 0x08000230), ("slot", 0x08000210)})
        self.assertEqual(constant.crossed, stored.crossed)
        self.assertEqual(proof.closure_slots.reloads, {-12: {(0x08000500, "constant", 0x08000701)}})

    def test_k7_table_address_reload_keeps_crossings_and_names_the_slot(self):
        # The image table fact (call_via_target_profile.TableAddress) reloads as the call-target fact does.
        proof, stack = self.proof(), [(False, False, True)] * 4
        proof.closure_slots.stores[-12] = {0x08000210}
        stored = call_via.TableAddress(0x0836D4B8, {("pool", 0x08000230)}, {(0x08000300, 0x08000700, 4)})
        load = self.instruction(b"\x0a\x68", 0x08000500)         # ldr r2, [r1]
        _, constant, word_load, _ = closure.word_memory(
            proof, load, *self.certain({match.ARM_REG_R1: -12}, {}), stack, {-12: ("constant", stored)}, -16, frozenset())
        self.assertTrue(word_load)
        self.assertIs(type(constant), call_via.TableAddress)
        self.assertEqual((int(constant), constant.origins, constant.crossed),
                         (0x0836D4B8, {("pool", 0x08000230), ("slot", 0x08000210)}, stored.crossed))

    def test_k6_keeps_a_table_address_word_across_a_store_the_walk_cannot_place(self):
        # K6 with the image table fact: while a frame address is live in a word, a store the walk cannot place
        # keeps every word, the table address fact with its origins and crossings unchanged (the store is no
        # call, and the table's words are cartridge ROM).  A reload then names the slot as K7 does.  With no
        # frame address live the store removes the fact as it removes every value; with K6 off it refuses.
        proof, stack = self.proof(), [(False, False, True)] * 4
        proof.closure_slots.stores[-12] = {0x08000210}
        fact = call_via.TableAddress(0x0836D4B8, {("pool", 0x08000230)}, {(0x08000300, 0x08000700, 4)})
        store = self.instruction(b"\x08\x60", 0x08000400)        # str r0, [r1], r1 unplaced
        live = {-8: ("pointer", -16), -12: ("constant", fact)}
        words = dict(live)
        self.assertEqual(closure.word_memory(proof, store, {}, {match.ARM_REG_R0: 3}, stack, words, -16,
                                             frozenset({-8})), (None, None, False, False))
        self.assertEqual(words, live)
        self.assertIs(words[-12][1], fact)
        self.assertEqual(proof.closure_slots.kept, {0x08000400})
        load = self.instruction(b"\x0a\x68", 0x08000500)         # ldr r2, [r1], r1 = sp-12
        _, constant, word_load, _ = closure.word_memory(
            proof, load, *self.certain({match.ARM_REG_R1: -12}, {}), stack, words, -16, frozenset({-8}))
        self.assertTrue(word_load)
        self.assertIs(type(constant), call_via.TableAddress)
        self.assertEqual((int(constant), constant.origins, constant.crossed),
                         (0x0836D4B8, {("pool", 0x08000230), ("slot", 0x08000210)}, fact.crossed))
        self.assertEqual(proof.closure_slots.reloads, {-12: {(0x08000500, "constant", 0x0836D4B8)}})
        words = {-12: ("constant", fact)}
        closure.word_memory(proof, store, {}, {}, stack, words, -16, frozenset())
        self.assertEqual(words, {})
        self.assertEqual(proof.closure_slots.kept, {0x08000400})
        with patch.object(closure.UNPLACED, "enabled", False), \
                self.assertRaisesRegex(ValueError, "^unknown store can invalidate a live pointer word$"):
            closure.word_memory(proof, store, {}, {}, stack, dict(live), -16, frozenset({-8}))

    def finished(self, code=bytes.fromhex("00b5" "00bd"), premises=(), reloads=True, kept=(), root=None,
                 checks=(), records=(), walked=()):
        """``checks``: raw callee-saved premise records in the proof's checker; ``records``: (site, target,
        origins) call-via records of the walk; ``walked``: (function, site, target) slot calls the check walked."""
        import callee_saved_watch as watch
        proof = self.proof()
        watch.checker_for(proof).premises.update(checks)
        watch.checker_for(proof).slot_walked.update(walked)
        for site, target, origins in records:
            proof.call_via_records[(site, target)] = {"site": site, "target": target,
                                                      "origins": [list(origin) for origin in origins]}
        if reloads:
            proof.closure_slots.reloads[-12] = {(0x08000500, "pointer", -16)}
            proof.closure_slots.stores[-12] = {0x08000200}
        proof.closure_slots.data = code
        proof.closure_slots.kept = set(kept)
        proof.closure_slots.root = root
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        items = list(decoder.disasm(code, self.OWNER_SPAN))
        with patch("callee_saved_watch.premise_lines", lambda candidate: list(premises)):
            closure.finish(proof, items)
        return proof

    def test_finish_records_and_refuses(self):
        proof = self.finished()
        self.assertEqual(proof.closure_retry["slots"], [[-12, [0x08000200], [[0x08000500, "pointer", -16]]]])
        import callee_saved_watch as watch
        for premises in ([f"* callee-saved premise: x; {watch.ESCAPE_PREMISE}"],
                         [f"* callee-saved premise: y; {watch.STALE_PREMISE}"],
                         [f"{watch.FACT_PREFIX} G may still hold the frame address"]):
            with self.subTest(premises=premises), \
                    self.assertRaisesRegex(ValueError, "escaped, dangling and stale-reach"):
                self.finished(premises=premises)
        with self.assertRaisesRegex(ValueError, "reloaded no closure word"):
            self.finished(reloads=False)
        # push {lr}; add sp, #8; sub sp, #8; pop {pc}: the owner allocates after releasing.
        with self.assertRaisesRegex(ValueError, "allocation after deallocation"):
            self.finished(code=bytes.fromhex("00b5" "02b0" "82b0" "00bd"))

    def premise_root(self, code, indexed=None, mode="thumb"):
        """A decomp root whose ROM holds `code` at the owner, mapped and indexed as one function of
        `indexed` bytes (default: all of it)."""
        directory = tempfile.TemporaryDirectory(prefix="closure_k6_")
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        rom = bytearray(0x1000)
        rom[self.OWNER_SPAN - 0x08000000:self.OWNER_SPAN - 0x08000000 + len(code)] = code
        (root / "baserom.bin").write_bytes(bytes(rom))
        end = self.OWNER_SPAN + (len(code) if indexed is None else indexed)
        (root / "config").mkdir()
        (root / "symbols").mkdir()
        (root / "config/functions.json").write_text(json.dumps(
            [{"rom": f"0x{self.OWNER_SPAN:08X}", "end": f"0x{end:08X}", "mode": mode}]))
        (root / "symbols/functions.txt").write_text(
            f"{self.OWNER_SPAN:08X} {end:08X} {end - self.OWNER_SPAN} 0 return\n")
        return root

    def test_k6_finish_requires_the_frame_premise_and_records_the_sites(self):
        framed = bytes.fromhex("00b5" "00bd")                      # push {lr}; pop {pc}
        root = self.premise_root(framed)
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            proof = self.finished(code=framed, kept={0x08000410, 0x08000402}, root=root)
            self.assertEqual(proof.closure_retry["unplaced"],
                             {"premise": standing_premise.POLICY, "sites": [0x08000402, 0x08000410]})
            self.assertNotIn("unplaced", self.finished(code=framed, root=root).closure_retry)
            self.assertNotIn("unplaced", self.finished(code=framed).closure_retry)   # nothing kept: no root needed
            with self.assertRaisesRegex(ValueError, f"^{closure.NO_ROOT}$"):
                self.finished(code=framed, kept={0x08000402})
            # require(): the owner's whole indexed span, as the ROM holds it, and a frame.
            frameless = bytes.fromhex("7047")                       # bx lr
            for name, code, candidate in (
                    ("frameless", frameless, self.premise_root(frameless)),
                    ("not the indexed span", framed, self.premise_root(framed, indexed=8)),
                    ("not the ROM's bytes", framed, self.premise_root(bytes.fromhex("00b5" "01bd")))):
                with self.subTest(name), patch.dict(os.environ, FFTA_ROM=str(candidate / "baserom.bin")), \
                        self.assertRaisesRegex(ValueError, "untracked-pointer-frame-v1|frame premise"):
                    self.finished(code=code, kept={0x08000402}, root=candidate)

    def test_k6_keeps_nothing_where_the_check_premised_a_closure_word_call(self):
        # A call the walk resolved through a closure word that the callee-saved check premised instead of
        # walking it (it walks it where this walk's own subtree resolved it): no keep (rv-k6 F1).
        framed = bytes.fromhex("00b5" "00bd")
        root = self.premise_root(framed)
        call = ("call", 0x08000500, 0x08000506, (2,), None, (5,), (), False)
        with patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")):
            with self.assertRaisesRegex(ValueError, f"^{re.escape(closure.PREMISED)}$"):
                self.finished(code=framed, kept={0x08000402}, root=root, checks=[call],
                              records=[(0x08000506, 0x08000700, [("pool", 0x08000230), ("slot", 0x08000210)])])
            # The same premise with nothing kept: the record, as before this rule.
            proof = self.finished(code=framed, root=root, checks=[call],
                                  records=[(0x08000506, 0x08000700, [("slot", 0x08000210)])])
            self.assertNotIn("unplaced", proof.closure_retry)
            # A premised call the walk resolved only through a pool literal, and a premised call at another
            # site: not a closure-word call, so the keep stands.
            for name, records in (("pool only", [(0x08000506, 0x08000700, [("pool", 0x08000230)])]),
                                  ("other site", [(0x08000508, 0x08000700, [("slot", 0x08000210)])])):
                with self.subTest(name):
                    proof = self.finished(code=framed, kept={0x08000402}, root=root, checks=[call], records=records)
                    self.assertEqual(proof.closure_retry["unplaced"]["sites"], [0x08000402])

    def test_finish_records_the_calls_the_check_walked_at_closure_word_targets(self):
        walked = [(0x08000500, 0x08000506, 0x08000700)]
        proof = self.finished(walked=walked)
        self.assertEqual(proof.closure_retry["checked"], [[0x08000500, 0x08000506, 0x08000700]])
        self.assertIn(f"{closure.LINE}the callee-saved check walked the call at 0x08000506 in 0x08000500 at its "
                      f"closure-word target 0x08000700", closure.lines(proof))
        self.assertNotIn("checked", self.finished().closure_retry)

    def test_k6_escape_refuses_whatever_was_kept(self):
        # The #350 watch's premises are read over the whole walk at finish, after every kept store.
        import callee_saved_watch as watch
        framed = bytes.fromhex("00b5" "00bd")
        root = self.premise_root(framed)
        for premises in ([f"* callee-saved premise: x; {watch.ESCAPE_PREMISE}"],
                         [f"* callee-saved premise: y; {watch.STALE_PREMISE}"],
                         [f"{watch.FACT_PREFIX} G may still hold the frame address"]):
            with self.subTest(premises=premises), patch.dict(os.environ, FFTA_ROM=str(root / "baserom.bin")), \
                    self.assertRaisesRegex(ValueError, "escaped, dangling and stale-reach"):
                self.finished(code=framed, premises=premises, kept={0x08000402}, root=root)

    def test_k6_lines_state_the_kept_sites_only_when_there_are_any(self):
        proof = self.proof()
        record = {"policy": closure.NAME, "address": 0x08000200, "trigger": closure.TRIGGER,
                  "slots": [[-12, [0x08000210], [[0x08000500, "pointer", -16]]]]}
        proof.closure_retry = dict(record)
        plain = closure.lines(proof)
        self.assertEqual(plain, [f"{closure.LINE}`{closure.NAME}` after `{closure.TRIGGER}`: {closure.SUMMARY}",
                                 f"{closure.LINE}0x08000200 sp-12 = pointer sp-16; stored at 0x08000210; "
                                 f"reloaded at 0x08000500"])
        proof.closure_retry = dict(record, unplaced={"premise": standing_premise.POLICY,
                                                     "sites": [0x08000402, 0x08000410]})
        self.assertEqual(closure.lines(proof), [
            f"{closure.LINE}`{closure.NAME}` after `{closure.TRIGGER}`: {closure.SUMMARY_KEPT}", plain[1],
            f"{closure.LINE}0x08000200 keeps every word across the stores the walk cannot place at 0x08000402, "
            f"0x08000410, under `untracked-pointer-frame-v1` (the frame premise line)"])
        self.assertNotEqual(closure.SUMMARY_KEPT, closure.SUMMARY)

    def test_fingerprint_binds_the_record(self):
        proof = self.proof()
        plain = proof.fingerprint()
        proof.closure_retry = {"policy": closure.NAME, "address": 1, "trigger": closure.TRIGGER, "slots": []}
        first = proof.fingerprint()
        proof.closure_retry = dict(proof.closure_retry, slots=[[-12, [2], [[3, "pointer", -16]]]])
        second = proof.fingerprint()
        self.assertEqual(len({plain, first, second}), 3)
        # K6's kept sites and premise are bound too.
        kept = dict(proof.closure_retry, unplaced={"premise": standing_premise.POLICY, "sites": [4]})
        proof.closure_retry = kept
        third = proof.fingerprint()
        proof.closure_retry = dict(kept, unplaced={"premise": standing_premise.POLICY, "sites": [4, 6]})
        self.assertEqual(len({second, third, proof.fingerprint()}), 3)

    def test_summary_result_passes_every_word_through_unchanged(self):
        proof = self.proof()
        fact = call_via.CallTarget(0x08000701, {("pool", 0x08000230), ("slot", 0x08000210)},
                                   {(0x08000300, 0x08000700, 4)})
        words = {-12: ("pointer", -16), -8: ("constant", fact), -4: ("constant", 0)}
        result = closure.summary_result(proof, words)
        self.assertIsInstance(result, closure.WordResult)
        self.assertEqual(dict(result), {})
        self.assertEqual(dict(result.words), words)
        kept = dict(result.words)[-8][1]
        self.assertIs(type(kept), call_via.CallTarget)
        self.assertEqual((kept.origins, kept.crossed), (fact.origins, fact.crossed))
        words[-4] = ("constant", 1)                   # the result is a copy, not the walk's dict
        self.assertEqual(dict(result.words)[-4], ("constant", 0))
        plain = match.BufferCallProof(bytes(0x1000), b"[]", stack_arguments=True, call_via_targets=True)
        with self.assertRaisesRegex(ValueError, "only in a closure-slot walk"):
            closure.summary_result(plain, {-12: ("pointer", -16)})

    def test_word_join_unions_call_target_facts_of_one_value_only(self):
        first = ("constant", call_via.CallTarget(0x08000701, {("pool", 1)}))
        second = ("constant", call_via.CallTarget(0x08000701, {("pool", 1)}, {(2, 3, 8)}))
        joined = match.join_word(first, second)
        self.assertEqual((int(joined[1]), joined[1].origins, joined[1].crossed),
                         (0x08000701, {("pool", 1)}, {(2, 3, 8)}))
        for left, right in ((first, ("constant", call_via.CallTarget(0x08000801))), (first, ("constant", 0x08000701)),
                            (("constant", 5), ("constant", 6)), (("pointer", -8), ("pointer", -12)),
                            (("pointer", -8), ("constant", -8)), (first, None)):
            self.assertIsNone(match.join_word(left, right), (left, right))
        self.assertEqual(match.join_word(("pointer", -8), ("pointer", -8)), ("pointer", -8))
        self.assertEqual(match.join_word(("constant", 5), ("constant", 5)), ("constant", 5))

    def test_cycles_follow_branches_and_calls(self):
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        # 0: movs r0,#0  2: bl  6: adds r0,#1  8: cmp r0,#3  a: bne 6  c: bx lr
        code = bytes.fromhex("0020" "00f0fef8" "0130" "0328" "fcd1" "7047")
        items = list(decoder.disasm(code, 0x08000200))
        self.assertEqual(closure._cyclic_sites(items), {0x08000206, 0x08000208, 0x0800020A})

    def test_cycles_follow_a_conditional_fall_through(self):
        decoder = match.Cs(match.CS_ARCH_ARM, match.CS_MODE_THUMB)
        decoder.detail = True
        # 0: movs r0,#0  2: cmp r0,#3  4: beq a  6: adds r0,#1  8: b 2  a: bx lr  (a top-tested loop, rv-T-2 C16)
        code = bytes.fromhex("0020" "0328" "01d0" "0130" "fbe7" "7047")
        items = list(decoder.disasm(code, 0x08000200))
        self.assertEqual(closure._cyclic_sites(items), {0x08000202, 0x08000204, 0x08000206, 0x08000208})


class CaptureTests(unittest.TestCase):
    """Which closure-word targets a call's own callee-saved check may walk (closure_slot_profile.capture_*,
    callee_saved_watch.Checker.slot_target): per captured call, per chain of call sites, one target on
    every visit, through a closure word."""

    def proof(self):
        proof = match.BufferCallProof(bytes(0x1000), b'[{"rom": "0x08000200", "end": "0x08000240", "mode": "thumb"}]',
                                      stack_arguments=True, call_via_targets=True)
        closure.activate(proof, 0x08000200, bytes(0x40), closure.TRIGGER)
        return proof

    def test_capture_keeps_one_closure_word_target_per_chain_and_site(self):
        proof = self.proof()
        thunk = R2T
        slot = {match.ARM_REG_R2: call_via.CallTarget(0x08000701, {("pool", 1), ("slot", 0x08000210)})}
        pool = {match.ARM_REG_R2: call_via.CallTarget(0x08000701, {("pool", 1)})}
        outer = closure.capture_open(proof, 0x08000300)
        closure.capture_call(proof, 0x08000506, thunk, 0x08000700, slot)       # resolved through the word
        closure.capture_call(proof, 0x08000506, thunk, 0x08000700, slot)       # the same on a second visit
        closure.capture_call(proof, 0x08000508, thunk, 0x08000700, slot)
        closure.capture_call(proof, 0x08000508, thunk, thunk, {})              # ... then unresolved there
        closure.capture_call(proof, 0x0800050A, thunk, 0x08000700, slot)
        closure.capture_call(proof, 0x0800050A, thunk, 0x08000800, slot)       # two targets
        closure.capture_call(proof, 0x0800050C, thunk, 0x08000700, pool)       # a pool literal only
        closure.capture_call(proof, 0x0800050E, 0x08000400, 0x08000400, slot)  # a direct call
        inner = closure.capture_open(proof, 0x08000510)
        closure.capture_call(proof, 0x08000602, thunk, 0x08000800, slot)
        with self.assertRaisesRegex(ValueError, "unbalanced call capture"):
            closure.capture_close(proof, outer)
        self.assertEqual(closure.capture_close(proof, inner), {((), 0x08000602): 0x08000800})
        self.assertEqual(closure.capture_close(proof, outer), {((), 0x08000506): 0x08000700,
                                                               ((0x08000510,), 0x08000602): 0x08000800})
        self.assertEqual((proof.closure_slots.chain, proof.closure_slots.captures), ([], []))

    def test_an_inspection_replaced_by_another_proof_voids_every_open_capture(self):
        proof = self.proof()
        slot = {match.ARM_REG_R2: call_via.CallTarget(0x08000701, {("slot", 0x08000210)})}
        outer = closure.capture_open(proof, 0x08000300)
        inner = closure.capture_open(proof, 0x08000510)
        closure.capture_call(proof, 0x08000602, R2T, 0x08000700, slot)
        closure.capture_abort(proof)
        self.assertEqual(closure.capture_close(proof, inner), {})
        after = closure.capture_open(proof, 0x08000520)                       # opened after: unaffected
        closure.capture_call(proof, 0x08000604, R2T, 0x08000700, slot)
        self.assertEqual(closure.capture_close(proof, after), {((), 0x08000604): 0x08000700})
        self.assertEqual(closure.capture_close(proof, outer), {})

    def test_a_restore_drops_later_visits_and_never_revives_a_voided_capture(self):
        slot = {match.ARM_REG_R2: call_via.CallTarget(0x08000701, {("slot", 0x08000210)})}
        proof = self.proof()
        outer = closure.capture_open(proof, 0x08000300)
        closure.capture_call(proof, 0x08000502, R2T, 0x08000700, slot)
        saved = closure.capture_snapshot(proof)
        closure.capture_call(proof, 0x08000502, R2T, 0x08000800, slot)       # a second target there
        closure.capture_call(proof, 0x08000504, R2T, 0x08000700, slot)
        closure.capture_restore(proof, saved)
        self.assertEqual(closure.capture_close(proof, outer), {((), 0x08000502): 0x08000700})
        # Voided after the snapshot: the restore keeps it void.
        proof = self.proof()
        outer = closure.capture_open(proof, 0x08000300)
        closure.capture_call(proof, 0x08000502, R2T, 0x08000700, slot)
        saved = closure.capture_snapshot(proof)
        closure.capture_abort(proof)
        closure.capture_restore(proof, saved)
        self.assertEqual(closure.capture_close(proof, outer), {})
        # Only the captures open at the snapshot can be restored.
        proof = self.proof()
        outer = closure.capture_open(proof, 0x08000300)
        saved = closure.capture_snapshot(proof)
        inner = closure.capture_open(proof, 0x08000310)
        with self.assertRaisesRegex(ValueError, "restored out of order"):
            closure.capture_restore(proof, saved)
        closure.capture_close(proof, inner)
        closure.capture_close(proof, outer)
        with self.assertRaisesRegex(ValueError, "restored out of order"):
            closure.capture_restore(proof, saved)

    def test_a_loop_replay_keeps_only_the_replayed_pass_s_visits(self):
        # The joined pass is aborted (_LoopReplayRequired) and the callee walked again: its ledgers are restored,
        # and with them the open captures, so its visit at 0x08000506 goes; the replay's own stands.
        slot = {match.ARM_REG_R2: call_via.CallTarget(0x08000701, {("slot", 0x08000210)})}
        proof = self.proof()
        outer = closure.capture_open(proof, 0x08000300)
        closure.capture_call(proof, 0x08000502, R2T, 0x08000700, slot)
        passes = []


        def walk(address, arguments, stack, incoming, protected, *, replay, **context):
            passes.append(replay)
            if not replay:
                closure.capture_call(proof, 0x08000506, R2T, 0x08000700, slot)
                raise match._LoopReplayRequired()
            closure.capture_call(proof, 0x08000508, R2T, 0x08000800, slot)
            return closure.WordResult({}, {})
        with patch.object(proof, "_check_arguments", side_effect=walk):
            proof._replayed_arguments(0x08000400, {}, [], {}, frozenset())
        self.assertEqual(passes, [False, True])
        self.assertEqual(closure.capture_close(proof, outer), {((), 0x08000502): 0x08000700,
                                                               ((), 0x08000508): 0x08000800})

    def test_a_ledger_restore_leaves_the_check_s_rows_with_its_cached_result(self):
        # rv-k6 R-CL1: a check's rows (slot_walked) move with its cached result, in the checker's own
        # transaction.  A ledger restore between two identical checks leaves both: the second is a cache
        # hit that runs nothing, and the row of the walk its result rests on is still stated.
        import callee_saved_watch as watch
        proof = self.nested_rom()
        closure.activate(proof, 0x08000300, bytes(8), closure.TRIGGER)
        checker = watch.checker_for(proof)
        here = {((0x08000302,), 0x08000342): 0x08000400}
        saved = proof._snapshot_ledgers()
        self.assertIsNotNone(saved.closure_captures)
        checker.call(0x08000300, frozenset({5}), slot_targets=here)
        proof._restore_ledgers(saved)
        checker.call(0x08000300, frozenset({5}), slot_targets=here)
        self.assertEqual(checker.slot_walked, {(0x08000340, 0x08000342, 0x08000400)})
        self.assertEqual(checker.premises, set())

    def test_outside_this_rule_nothing_is_captured(self):
        plain = match.BufferCallProof(bytes(0x1000), b"[]", stack_arguments=True, call_via_targets=True)
        self.assertIsNone(closure.capture_snapshot(plain))
        closure.capture_restore(plain, None)
        self.assertIsNone(closure.capture_open(plain, 0x08000300))
        self.assertIsNone(closure.capture_close(plain, None))
        closure.capture_call(plain, 0x08000506, R2T, 0x08000700, {})
        closure.capture_abort(plain)
        self.assertIsNone(getattr(plain, "closure_slots", None))

    def test_the_check_walks_a_slot_target_only_at_its_own_chain_and_site(self):
        import callee_saved_watch as watch
        proof = self.proof()
        checker = watch.checker_for(proof)
        checker.slot_targets = {((0x08000304,), 0x08000506): 0x08000700, ((), 0x08000508): 0x08000701,
                                ((), 0x0800050A): 0x09000000}
        ctx = ((0x08000400, 0x08000308, -8),)                  # inside the callee entered from 0x08000304
        self.assertEqual(checker.slot_target(ctx, 0x08000500, 0x08000506), 0x08000700)
        self.assertEqual(checker.slot_walked, {(0x08000500, 0x08000506, 0x08000700)})
        self.assertIsNone(checker.slot_target((), 0x08000500, 0x08000506))           # another chain
        self.assertIsNone(checker.slot_target(ctx, 0x08000500, 0x08000508))          # another site
        self.assertIsNone(checker.slot_target((), 0x08000500, 0x08000508))           # odd: not an entry
        self.assertIsNone(checker.slot_target((), 0x08000500, 0x0800050A))           # outside the ROM
        checker.slot_targets = None
        self.assertIsNone(checker.slot_target(ctx, 0x08000500, 0x08000506))
        self.assertEqual(len(checker.slot_walked), 1)

    def watch_rom(self):
        """F (0x08000300): push {lr}; bl _call_via_r2; pop {pc}.  T (0x08000400): bx lr.  U (0x08000500):
        strb r2, [r5]; bx lr.  The _call_via_r2 thunk at its ROM address.  Mapped and indexed."""
        import struct
        rom = bytearray(0x142300)

        def put(address, *halfwords):
            for index, halfword in enumerate(halfwords):
                struct.pack_into("<H", rom, address - match.ROM_BASE + 2 * index, halfword)
        offset = R2T - (0x08000302 + 4)
        put(0x08000300, 0xB500, 0xF000 | ((offset >> 12) & 0x7FF), 0xF800 | ((offset >> 1) & 0x7FF), 0xBD00)
        put(0x08000400, 0x4770)
        put(0x08000500, 0x702A, 0x4770)
        put(R2T, 0x4710, 0x46C0)
        spans = ((0x08000300, 8), (0x08000400, 2), (0x08000500, 4), (R2T, 2))
        mapping = json.dumps([{"rom": f"0x{start:08X}", "end": f"0x{start + size:08X}", "mode": "thumb"}
                              for start, size in spans]).encode()
        return match.BufferCallProof(bytes(rom), mapping, stack_arguments=True, call_via_targets=True)

    def test_the_check_walks_the_closure_word_target_it_is_given_and_only_that_one(self):
        # A call through _call_via_r2 the check cannot resolve: premised without a target; walked at T (clean)
        # or U (stores through the watched R5) when this check's own capture gives one; each check's result
        # is its own (the same call with another capture is checked again).
        import callee_saved_watch as watch
        site = 0x08000302
        checker = watch.checker_for(self.watch_rom())
        self.assertEqual(checker.call(0x08000300, frozenset({5})), {})
        self.assertIn(("call", 0x08000300, site), {record[:3] for record in checker.premises})
        self.assertEqual(checker.slot_walked, set())
        checker = watch.checker_for(self.watch_rom())
        self.assertEqual(checker.call(0x08000300, frozenset({5}), slot_targets={((), site): 0x08000400}), {})
        self.assertEqual(checker.premises, set())
        self.assertEqual(checker.slot_walked, {(0x08000300, site, 0x08000400)})
        with self.assertRaisesRegex(ValueError, "uses a watched callee-saved register's value"):
            checker.call(0x08000300, frozenset({5}), slot_targets={((), site): 0x08000500})
        self.assertIsNone(checker.slot_targets)                  # only for the check in progress
        # Another chain or site: premised, as without a capture.
        checker = watch.checker_for(self.watch_rom())
        checker.call(0x08000300, frozenset({5}), slot_targets={((0x08000200,), site): 0x08000500})
        self.assertIn(("call", 0x08000300, site), {record[:3] for record in checker.premises})
        # A summary is the callee's in every context: it never takes a check's capture (only the checked
        # call's own walk does), so the call stays premised in it.
        checker = watch.checker_for(self.watch_rom())
        checker.slot_targets = {((), site): 0x08000400}
        summary = checker.isolation(0x08000300)
        self.assertIsNotNone(summary)
        self.assertIn(("call", 0x08000300, site), {template[:3] for template in summary[3]})
        self.assertEqual(checker.slot_walked, set())

    def nested_rom(self):
        """F (0x08000300): push {r5, lr}; bl G; pop {r5, pc}.  G (0x08000340): push {lr}; bl _call_via_r2;
        pop {pc}.  T (0x08000400): bx lr.  The thunk at its ROM address.  F saves the watched R5 in its frame
        across its call to G, which is skipped with G's summary unless G is walked."""
        import struct
        rom = bytearray(0x142300)

        def put(address, *halfwords):
            for index, halfword in enumerate(halfwords):
                struct.pack_into("<H", rom, address - match.ROM_BASE + 2 * index, halfword)

        def bl(at, target):
            offset = target - (at + 4)
            put(at, 0xF000 | ((offset >> 12) & 0x7FF), 0xF800 | ((offset >> 1) & 0x7FF))
        put(0x08000300, 0xB520)
        bl(0x08000302, 0x08000340)
        put(0x08000306, 0xBD20)
        put(0x08000340, 0xB500)
        bl(0x08000342, R2T)
        put(0x08000346, 0xBD00)
        put(0x08000400, 0x4770)
        put(R2T, 0x4710, 0x46C0)
        spans = ((0x08000300, 8), (0x08000340, 8), (0x08000400, 2), (R2T, 2))
        mapping = json.dumps([{"rom": f"0x{start:08X}", "end": f"0x{start + size:08X}", "mode": "thumb"}
                              for start, size in spans]).encode()
        return match.BufferCallProof(bytes(rom), mapping, stack_arguments=True, call_via_targets=True)

    def test_a_call_on_the_way_to_a_closure_word_target_is_walked_not_summarised(self):
        import callee_saved_watch as watch
        here = ((0x08000302,), 0x08000342)
        # Without a target, G is skipped with its summary and its call stays premised (the saved R5 in F's frame).
        checker = watch.checker_for(self.nested_rom())
        self.assertEqual(checker.call(0x08000300, frozenset({5})), {})
        self.assertIn(("call", 0x08000340, 0x08000342), {record[:3] for record in checker.premises})
        # With this check's target for G's call one call down, G is walked and the call walked at T.
        checker = watch.checker_for(self.nested_rom())
        self.assertEqual(checker.call(0x08000300, frozenset({5}), slot_targets={here: 0x08000400}), {})
        self.assertEqual(checker.premises, set())
        self.assertEqual(checker.slot_walked, {(0x08000340, 0x08000342, 0x08000400)})
        # A target under another chain: G keeps its summary.
        checker = watch.checker_for(self.nested_rom())
        checker.call(0x08000300, frozenset({5}), slot_targets={((0x08000304,), 0x08000342): 0x08000400})
        self.assertIn(("call", 0x08000340, 0x08000342), {record[:3] for record in checker.premises})
        self.assertEqual(checker.slot_walked, set())

    def test_slot_subtree_matches_a_chain_prefix_only(self):
        import callee_saved_watch as watch
        checker = watch.checker_for(self.proof())
        checker.slot_targets = {((0x08000302, 0x08000350), 0x08000362): 0x08000400}
        frame = ((0x08000340, 0x08000306, -8),)                   # in G, entered from 0x08000302
        self.assertTrue(checker.slot_subtree((), 0x08000302))
        self.assertTrue(checker.slot_subtree(frame, 0x08000350))
        self.assertFalse(checker.slot_subtree(frame, 0x08000352))
        self.assertFalse(checker.slot_subtree((), 0x08000350))
        self.assertFalse(checker.slot_subtree(frame + ((0x08000360, 0x08000354, -16),), 0x08000362))
        checker.slot_targets = None
        self.assertFalse(checker.slot_subtree((), 0x08000302))

    def test_a_replaced_inspection_voids_the_open_captures(self):
        slot = {match.ARM_REG_R2: call_via.CallTarget(0x08000701, {("slot", 0x08000210)})}
        for path in ("refused, then replaced by the dead-register rule", "admitted, then preferred"):
            with self.subTest(path):
                proof = match.BufferCallProof(bytes(0x1000), b"[]", stack_arguments=True, call_via_targets=True,
                                              dead_registers=True)
                closure.activate(proof, 0x08000200, bytes(0x40), closure.TRIGGER)
                capture = closure.capture_open(proof, 0x08000300)
                closure.capture_call(proof, 0x08000506, R2T, 0x08000700, slot)
                refused = path.startswith("refused")
                with patch.object(proof.dead_registers, "begin", return_value=None), \
                        patch.object(proof.dead_registers, "call", return_value=object()), \
                        patch.object(proof.dead_registers, "prefer", return_value=True), \
                        patch.object(proof, "_replayed_arguments",
                                     side_effect=ValueError("refused") if refused else None,
                                     return_value=closure.WordResult({}, {})):
                    proof.check_arguments(0x08000400, {}, [], {}, frozenset())
                self.assertEqual(closure.capture_close(proof, capture), {})

    def test_every_core_check_is_given_its_own_call_s_capture(self):
        tree = ast.parse((ROOT / "tools" / "match.py").read_text())
        checks = [node for node in ast.walk(tree) if isinstance(node, ast.Call) and
                  isinstance(node.func, ast.Attribute) and node.func.attr == "core_check"]
        self.assertEqual(len(checks), 2)
        for node in checks:
            values = [keyword.value for keyword in node.keywords if keyword.arg == "slot_targets"]
            self.assertEqual(len(values), 1)
            self.assertIsInstance(values[0], ast.Name)
            self.assertEqual(values[0].id, "slot_targets")


@unittest.skipUnless(tools_present(), "fixed compiler and ARM tools required")
class RootPlumbingNativeTests(unittest.TestCase):
    """The report's root reaches the closure-slot retry on three entries rv-k6 named (F2), each run end to
    end: the plain stack-buffer replay (match_evidence.buffer_report_matches), the function-thunk replay
    (function_thunk_profile.verify_source) and the owner-switch data-buffer issue in match.py.  A call
    there passing any other root is refused by K6's keep (NO_ROOT), so each test records the root each
    call actually passes and calls through."""

    PLAIN_STACK = """typedef unsigned short u16;
extern void func_08000400(u16 value, u16 *out);
u16 func_08000200(u16 value)
{
    u16 buffer[4];

    func_08000400(value, buffer);
    return buffer[0] + buffer[3];
}
"""

    @classmethod
    def setUpClass(cls):
        import test_owner_switch_buffers as switch_tests
        import test_owner_switch_frame as frame_tests
        scratch = Path(os.environ.get("FFTA_TEST_SCRATCH", ROOT / "build"))
        scratch.mkdir(parents=True, exist_ok=True)
        cls.temporary = tempfile.TemporaryDirectory(prefix="closure_roots_", dir=scratch)
        cls.base = Path(cls.temporary.name)
        cls.plain = build(cls.base / "plain", cls.PLAIN_STACK, [("func_08000400", STORES)], objects={})
        cls.switch = frame_tests.build_owner(cls.base / "switch", switch_tests.DATA_SWITCH,
                                             [("func_08000400", STORES)])

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def spy(self, module, name, calls):
        """``module.name``, recording each call's root keyword (and whether it passed a switch link)."""
        real = getattr(module, name)

        def wrapper(*args, **kwargs):
            calls.append((kwargs.get("root", "absent"), "switch_relocations" in kwargs))
            return real(*args, **kwargs)
        return patch.object(module, name, wrapper)

    def assertRoots(self, calls, root):
        self.assertTrue(calls)
        for passed, _ in calls:
            self.assertIsNot(passed, None)
            self.assertNotEqual(passed, "absent")
            self.assertEqual(Path(passed).resolve(), Path(root).resolve())

    def test_the_plain_stack_buffer_replay_passes_its_root(self):
        import store_bound_premise_profile as store_bound
        code, output, report = run(self.plain)
        self.assertEqual(code, 0, output)
        self.assertIn(f"* buffer calls: {evidence.STACK_BUFFER_SUMMARY}", report)
        calls = []
        with self.spy(store_bound, "walk", calls), patch.dict(os.environ, FFTA_ROM=str(self.plain / "baserom.bin")):
            self.assertTrue(evidence.report_matches(report, self.plain, A))
        self.assertRoots(calls, self.plain)

    def test_the_function_thunk_replay_passes_its_root(self):
        import function_thunk_profile as function_thunk
        import store_bound_premise_profile as store_bound
        (entry,) = [entry for entry in json.loads((self.plain / "config/functions.json").read_text())
                    if int(entry["rom"], 16) == A]
        rom = (self.plain / "baserom.bin").read_bytes()
        data = rom[A - match.ROM_BASE:int(entry["end"], 16) - match.ROM_BASE]
        calls = []
        with self.spy(store_bound, "walk", calls), patch.dict(os.environ, FFTA_ROM=str(self.plain / "baserom.bin")):
            self.assertTrue(function_thunk.legacy_absence(self.plain, A, data, rom, evidence.mapping_snapshot(self.plain),
                                                          buffer_stack_arguments=True))
        self.assertRoots(calls, self.plain)

    def test_the_owner_switch_data_buffer_issue_passes_its_root(self):
        import contextlib
        import io
        calls = []
        with self.spy(match.data_buffer, "prove", calls), \
                patch.dict(os.environ, FFTA_ROM=str(self.switch / "baserom.bin")), \
                patch.object(sys, "argv", ["match.py", "--root", str(self.switch), "--no-write", "0x08000200"]), \
                contextlib.redirect_stdout(io.StringIO()) as printed:
            self.assertEqual(match.main(), 0, printed.getvalue())
        self.assertIn(True, [switch for _, switch in calls])       # the owner's own table, linked
        self.assertRoots(calls, self.switch)


class RootPlumbingTests(unittest.TestCase):
    """K6 requires the report's root (standing_premise.require): every call into the closure-slot retry
    passes it, so no path keeps words without the frame premise check."""

    ENTRIES = {"match.py": {"closure.walk", "data_buffer.prove", "store_bound.walk", "verify_function_buffers"},
               "match_evidence.py": {"store_bound.walk", "verify_function_buffers"},
               "store_bound_premise_profile.py": {"closure.walk"},
               "data_buffer_profile.py": {"closure.retry", "prove"},
               "function_thunk_profile.py": {"store_bound.walk"},
               "closure_slot_profile.py": {"retry", "activate"}}
    EXPECTED = {"match.py": ["closure.walk", "data_buffer.prove", "data_buffer.prove", "data_buffer.prove",
                             "data_buffer.prove", "store_bound.walk", "verify_function_buffers"],
                "match_evidence.py": ["store_bound.walk", "verify_function_buffers"],
                "store_bound_premise_profile.py": ["closure.walk"],
                "data_buffer_profile.py": ["closure.retry", "closure.retry", "prove"],
                "function_thunk_profile.py": ["store_bound.walk"],
                "closure_slot_profile.py": ["activate", "retry"]}

    @staticmethod
    def name(node):
        if isinstance(node, ast.Name):
            return node.id
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            return f"{node.value.id}.{node.attr}"
        return None

    def test_every_entry_call_passes_the_root(self):
        found = {}
        for path, names in self.ENTRIES.items():
            for node in ast.walk(ast.parse((ROOT / "tools" / path).read_text())):
                if isinstance(node, ast.Call) and self.name(node.func) in names:
                    found.setdefault(path, []).append(self.name(node.func))
                    with self.subTest(path=path, line=node.lineno):
                        # The report's own root, never a literal (root=None fails closed, but is not the root).
                        values = [keyword.value for keyword in node.keywords if keyword.arg == "root"]
                        self.assertEqual(len(values), 1)
                        self.assertIsInstance(values[0], ast.Name)
                        self.assertIn(values[0].id, ("root", "ROOT"))
        self.assertEqual({path: sorted(calls) for path, calls in found.items()}, self.EXPECTED)


class OptInSiteTests(unittest.TestCase):
    """The retry is wired where the default route's exact-target proofs are built, and only there."""

    def calls_in(self, path, function):
        tree = ast.parse((ROOT / "tools" / path).read_text())
        (node,) = [node for node in ast.walk(tree) if isinstance(node, ast.FunctionDef) and node.name == function]
        return [f"{call.func.value.id}.{call.func.attr}" for call in ast.walk(node)
                if isinstance(call, ast.Call) and isinstance(call.func, ast.Attribute) and
                isinstance(call.func.value, ast.Name) and call.func.value.id in ("closure", "default_index", "store_bound")]

    def test_sites(self):
        # The plain-path walks of match.py, its replay and the function thunk reach closure.walk through
        # store_bound_premise_profile.walk, whose own retry follows the default ones.
        expected = {("match.py", "verify_function_buffers"): ["closure.walk"],
                    # store_bound.retry twice: the plain path's walk, and the plain proof's owner switch walk.
                    # default_index.retry once: the owner switch walk, on either proof, has the stack-index retry
                    # but not the closure-slot one.  The other two walks reach both through closure.retry.
                    ("data_buffer_profile.py", "prove"): ["closure.retry", "closure.retry", "default_index.retry",
                                                          "store_bound.retry", "store_bound.retry"],
                    ("match_evidence.py", "buffer_report_matches"): ["store_bound.walk"],
                    ("function_thunk_profile.py", "verify_source"): ["store_bound.walk"],
                    ("store_bound_premise_profile.py", "walk"): ["closure.walk"]}
        for (path, function), calls in expected.items():
            with self.subTest(function=function):
                self.assertEqual(sorted(call for call in self.calls_in(path, function)
                                        if call.endswith((".walk", ".retry"))), calls)
        main = self.calls_in("match.py", "main")
        self.assertEqual(main.count("store_bound.walk"), 1)
        self.assertNotIn("closure.walk", main)
        self.assertNotIn("default_index.walk", main)


if __name__ == "__main__":
    unittest.main()
