"""Reserved forwarded words beside the boot-image clear and copy summary (iwram_image_summary_profile).

A forwarder stores the owner's pointer in its own frame (a forwarded slot, reserved because the forwarder also forms
its own frame addresses) and hands the slot word's own address to the image clear (as destination) or copy (as
source).  The forwarder's core walk re-run with the reserved word must refuse that summary, as it refuses every
other summary given an own address (refuse_reserved_summary).  Built on test_iwram_image_summary's assembled boot
path; no game ROM.
"""
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_iwram_image_summary as S      # the module, not its classes (they would run here again)
import iwram_image_summary_profile as image

REFUSAL = r"an image routine summary takes the forwarder's own frame address while words are reserved$"
REACHABLE = "forwarded buffer pointer word is reachable through the callee's own frame addresses: "

# READER(.., s16 *out): ldr r1,[sp]; movs r0,#0; strh r0,[r1]; movs r1,#0; movs r2,#0; bx lr
READER = """rdr:
    ldr r1, [sp]
    movs r0, #0
    strh r0, [r1]
    movs r1, #0
    movs r2, #0
    bx lr
rdr_end:
"""


def forwarder(body, *, slot=True):
    """FWD(r0, r1): push {lr}; sub sp,#8; [str r1,[sp]: the slot, entry_SP-0xC]; <body>; add sp,#8; pop {r0}; bx r0"""
    store = "    str r1, [sp]\n" if slot else ""
    return (f"fwd:\n    push {{lr}}\n    sub sp, #8\n{store}{body}\n    add sp, #8\n    pop {{r0}}\n    bx r0\n"
            "    .ltorg\nfwd_end:\n" + READER)


# clear(mov r0, sp = the slot word, 4 bytes), then READER reads its fifth argument, the slot.
CLEAR_SLOT = S.clear(destination="mov r0, sp", count="movs r1, #4") + "\nbl rdr"
# copy(add r0, sp, #4 <- mov r1, sp = the slot word, 4 bytes): the owner's pointer lands in [sp,#4], which the
# forwarder reloads as a scalar and writes through.
COPY_SLOT = (S.copy("add r0, sp, #4", "mov r1, sp", count="movs r2, #4") +
             "\nldr r2, [sp, #4]\nmovs r0, #0\nstrh r0, [r2]\nmovs r1, #0\nmovs r2, #0\nmovs r3, #0")
OWNER_BODY = S.owner("add r1, sp, #4\nbl fwd")


@unittest.skipUnless(S.TOOLS, "ARM binutils required")
class ImageSummaryReservedTests(S.WalkTests):
    """Only the tests below run: the inherited ones are switched off by name."""

    def rebuild(self):
        super().rebuild()
        for name in ("fwd", "rdr"):
            if name in self.symbols:
                self.entries.append({"rom": f"0x{self.symbols[name]:08X}",
                                     "end": f"0x{self.symbols[name + '_end']:08X}", "mode": "thumb"})

    def test_the_forwarder_s_clear_is_summarised_without_a_slot(self):
        proof = self.walk(OWNER_BODY, after_owner=forwarder(CLEAR_SLOT, slot=False))
        self.assertEqual([record["routine"] for record in self.records(proof)], ["clear"])
        self.assertEqual(proof.forward_reserved_records, set())

    def test_the_forwarder_s_copy_is_summarised_without_a_slot(self):
        proof = self.walk(OWNER_BODY, after_owner=forwarder(COPY_SLOT, slot=False))
        self.assertEqual([record["routine"] for record in self.records(proof)], ["copy"])

    def test_a_clear_over_the_reserved_slot_refuses(self):
        self.refused(REACHABLE + REFUSAL, OWNER_BODY, after_owner=forwarder(CLEAR_SLOT))

    def test_a_copy_from_the_reserved_slot_refuses(self):
        self.refused(REACHABLE + REFUSAL, OWNER_BODY, after_owner=forwarder(COPY_SLOT))


# Switch off every inherited test of S.WalkTests in this subclass (only the four above run).
for _name in dir(S.WalkTests):
    if _name.startswith("test_") and _name not in ImageSummaryReservedTests.__dict__:
        setattr(ImageSummaryReservedTests, _name, None)


if __name__ == "__main__":
    unittest.main()
