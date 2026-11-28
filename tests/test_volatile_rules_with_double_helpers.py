"""A branch-proven constant store and a software-double helper call in one function's record.

The allowlisted volatile record carries the branch-proven constant stores
(test_volatile_branch_constants) and the software-double helper calls (test_volatile_double_helpers)
as tagged parts of one result.  record() takes the helper part out by attribute and the
branch-proven part by type, before it reads the positional parts, and prints the branch-proven
clause before the helper clause.  One function that needs both pins that order and that parsing.
"""
import hashlib
import json
import os
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import software_double_profile as double
import software_float_profile as software_float
import volatile_semantics as semantics
import test_volatile_semantics as base

try:
    import capstone  # noqa: F401
except ImportError:
    capstone = None

SYMBOL = base.SYMBOL
PRELUDE = "void func_08028C34(void);\n"
BRANCH = "branch-proven constant stores: "
HELPERS = "software-double helper calls by their pinned word interfaces"


def tested_store_after_a_helper_call():
    """`__floatsidf` called first, then `if (sym.unknown_3D != 0) sym.unknown_3D = 1; else sym.unknown_3D = 0;`
    as agbcc spells it, the zero stored from the tested register"""
    return base.assembly("push\t{lr}", "bl\t__floatsidf", "ldr\tr4, .L3", "add\tr4, r4, #61", "ldrb\tr0, [r4]",
                         "add\tr2, r0, #0", "cmp\tr2, #0", "beq\t.L10", "ldrb\tr1, [r4]", "mov\tr1, #1",
                         "strb\tr1, [r4]", "b\t.L11", ".L10:", "ldrb\tr1, [r4]", "strb\tr2, [r4]", ".L11:",
                         "pop\t{r1}", "bx\tr1")


def stripped(real):
    """the stripped compile: the same code without the read-modify-write loads"""
    return real.replace("\tldrb\tr1, [r4]\n", "")


def snapshots():
    """mapping and index rows for every pinned helper body and the private bodies they call"""
    rows = {}
    for start, end, count, _ in double.IDENTITIES + double.WIDE_IDENTITIES + double.DIVISION_IDENTITIES:
        rows.setdefault(start, (end, count))
    entries = [{"rom": f"0x{start:08X}", "end": f"0x{end:08X}", "mode": "thumb", "instrs": count}
               for start, (end, count) in sorted(rows.items())]
    index = "".join(f"{start:08X} {end:08X} {end - start} {count} return\n"
                    for start, (end, count) in sorted(rows.items()))
    return json.dumps(entries).encode(), index.encode()


@unittest.skipUnless(capstone, "capstone required")
class CombinedRecordTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        selected = os.environ.get("FFTA_ROM")
        if not selected or not Path(selected).is_file():
            raise unittest.SkipTest("FFTA_ROM must reference the approved ROM")
        cls.rom = Path(selected).read_bytes()
        if hashlib.sha256(cls.rom).hexdigest() != software_float.ROM_SHA256:
            raise unittest.SkipTest("FFTA_ROM is not the approved image")
        cls.mapping, cls.index = snapshots()

    def results(self):
        real = tested_store_after_a_helper_call()
        token = semantics.DOUBLE_HELPERS.set(semantics.DoubleHelpers(self.rom, self.mapping, self.index))
        try:
            # compare() (not _compare_compiles) appends the helper part; in the layout-perturbed compile the
            # pinned unknown_3C and unknown_3D trade places, so the store addresses +0x3C
            return semantics.compare(real, stripped(real), PRELUDE, SYMBOL, base.DECLARATION,
                                     real.replace("add\tr4, r4, #61", "add\tr4, r4, #60"))
        finally:
            semantics.DOUBLE_HELPERS.reset(token)

    def test_both_parts_print_in_order_once_each(self):
        record = semantics.record(SYMBOL, self.results(), perturbed=True)
        self.assertEqual((record.count(BRANCH), record.count(HELPERS)), (1, 1))
        self.assertLess(record.index(BRANCH), record.index(HELPERS))
        self.assertIn("`strb r2, [r4]`", record[record.index(BRANCH):record.index(HELPERS)])
        self.assertIn("proved by `cmp r2, #0`", record[record.index(BRANCH):record.index(HELPERS)])
        self.assertIn("__floatsidf 1 in, 2 out", record[record.index(HELPERS):])

    def test_the_helper_part_adds_only_its_own_clause(self):
        # record() reads the positional parts and the branch-proven part the same way with the helper part or
        # without it: dropping the part from the result drops exactly its clause from the record.
        (result,) = self.results()
        parts = [part for part in result if getattr(part, "software_double_calls", False)]
        self.assertEqual(len(parts), 1)
        whole = semantics.record(SYMBOL, [result], perturbed=True)
        less = semantics.record(SYMBOL, [tuple(part for part in result if part is not parts[0])], perturbed=True)
        start = whole.index(", " + HELPERS)
        end = whole.index(f"({semantics.DOUBLE_NAME})", start) + len(f"({semantics.DOUBLE_NAME})")
        self.assertEqual(whole[:start] + whole[end:], less)
        self.assertIn(BRANCH, less)


if __name__ == "__main__":
    unittest.main()
