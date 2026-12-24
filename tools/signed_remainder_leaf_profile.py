"""Compiler `__modsi3` as a proved leaf call in the default buffer walk.

The default path's generic call binding refuses a compiler signed remainder
next to a jump table, a runtime call thunk, function literals or another
runtime with "signed remainder excludes mixed aliases, addressed calls with
data, and other profiles".  The isolated remainder profile proves only a
frameless caller with register operands, so a framed caller that passes
buffers, reads typed objects or dispatches through its own table stops there,
although the bounded-buffer walk proves every other part of it.

On that refusal only, and only after the compiler-thunk route (kit #134) has
refused too where it applies, a run with no selector, the fixed toolchain, no
library unit and no label, whose original object names `__modsi3` and not its
addressed spelling, is verified once more with this policy active.  Nothing
admitted today reaches the retry, so no existing report changes.  In the retry:

* every `__modsi3` relocation binds to the pinned entry 0x08142950 with the
  existing identity check; the addressed spelling, other runtimes and function
  literals refuse, and so does `__modsi3` or `func_08142950` named in the
  preprocessed C;
* the plain stack-argument buffer proof (the one that carries the copy-helper
  and jump-table callee summaries; never a selector's proof) applies the
  existing runtime_summary_profile leaf contract to a BL to that exact entry:
  native proof of every path of the pinned body and the `__div0` hook, no
  memory operand, R4-R11 and SP restored, R0 an unknown scalar, R1-R3, R12, LR
  and the flags clobbered, no tracked local pointer in R0, R1 or LR, and a dead
  pointer in R3 discarded only because every return overwrites it;
* every summarised call site, in the owner or in an inspected callee, carries a
  numeric operand record from owner_runtime_profile.prove_remainders over that
  walk's CFG: a CFG-constant divisor in 1..0x7FFFFFFF, or a signed16 dividend
  and a nonzero divisor (modsi3_profile.prove_operands).  A site without one
  refuses, so no admitted remainder divides by zero or computes INT_MIN % -1;
* the owner's own jump table may sit beside the summary only through the owner
  switch the data-buffer proof binds (owner_switch_buffer_profile).

The records are stated in `* buffer signed remainder` lines and bound into the
buffer proof fingerprint only when a site was summarised, so every other
fingerprint is unchanged.  Not proved, as for the selector's summary: the
remainder's value, any range for it, or termination.  ``POLICY.enabled =
False`` restores the plain refusal, and a report carrying these lines then
fails replay.

The same retry covers the other three pinned word runtimes, compiler
`__divsi3` (0x081426B8), `__udivsi3` (0x08142AB0) and `__umodsi3`
(0x08142B28) (``DIVISION``).  It also runs on the three link exclusions that
refuse them beside a table, a thunk, a literal or another runtime, when the
original object names at least one compiler runtime and none of the four
addressed spellings.  In that retry each compiler name binds to its pinned
entry with that runtime's own identity check, and the same leaf contract
summarises it.  Every site carries a numeric operand record from its
function's own walk:
* signed quotient and remainder: a CFG-constant divisor in 1..0x7FFFFFFF, or a
  signed16 dividend and a nonzero divisor;
* unsigned quotient and remainder: a CFG-constant divisor in 1..0xFFFFFFFF.
No admitted site divides by zero or computes INT_MIN / -1.  An owner that
summarises only `__modsi3` keeps exactly the lines, schema and fingerprint
text above.  Any other owner states its sites in `* buffer division runtime`
lines under schema `thumb-compiler-division-numeric-leaf-summary-v1`, each
site naming its runtime.  ``DIVISION.enabled = False`` restores the plain
refusals for the three new exclusions and leaves `__modsi3` alone in the
retry.

Compiler `__divsi3` beside the owner's own jump table and nothing else is
not refused at link time (kit #383), so the owner takes main's signed-quotient
branch, which proves only a frameless caller and the fixed table layout.  On a
plain run (no `--signed-quotient-profile`), when the link bound a table, that
branch re-raises its walk's refusal as ``QUOTIENT_SWITCH_EXCLUSION``, a colon
and the walk's own reason.  That prefix is the only text the retry matches by
prefix; the object must name compiler `__divsi3` and no addressed spelling.
Nothing in the retry changes for it, and ``DIVISION.enabled = False`` (or
``POLICY.enabled = False``) restores the branch's plain refusal.

A compiler runtime that no link exclusion refuses takes one of main's four
plain runtime branches (`__umodsi3`, `__divsi3`, `__modsi3`, `__udivsi3`),
whose walks have no buffer proof.  A framed owner that holds a stack alias
across a call in a caller-clobbered register is refused there with
``RUNTIME_WALK_TEXT``, which is the plain walk saying it cannot follow that
alias; the buffer walk of the retry is the proof that follows it, through
callee-saved registers and inspected callees.  main marks that refusal,
raised inside one of the four branches and with exactly that text, as a
``RuntimeWalkRefusal`` naming the branch's runtime; the printed text is
unchanged.  A marked refusal starts the retry when the run conditions above
hold, the retry binds the branch's runtime (``names()``), and the object
names it and no addressed spelling.  The trigger is not evidence: the retry
admits only on its own checks, which are the ones every other trigger gets.
The same text from any other walk, another text from these branches, and
any selector run keep the plain refusal.  ``RUNTIME_WALK.enabled = False``
restores it everywhere.

The same goes for the branches' refusals of a variable index into a local array
(``INDEX_WALK_TEXTS``): on every other path they start the default stack-index
retry, which needs the buffer proof these branches lack.  The division retry
has one, and its walk runs the stack-index retry as usual.
``INDEX_WALK.enabled = False`` restores them.

An owner with function literals is verified on main's function-literal path:
the frameless function-address proof, then the function-literal buffer
proofs (``FunctionBufferCallProof``, through verify_function_buffers or the
data-buffer proof).  Inside the retry those two buffer proofs host the same
summaries (``LITERALS``): they bind a call named by a compiler runtime the
retry summarises to its pinned entry, after the link's identity check, and
every summarised site carries its numeric record as above.  The frameless
proof binds no runtime, so it refuses such an owner and main goes on to the
buffer proofs.  A literal word or an object addend that names a runtime, and
the addressed spellings, still refuse.  A summary applies only at a BL whose
immediate target is the runtime's exact entry, never at a call reached
through a thunk.  Those reports replay under the two function-literal buffer
schemas.  The function-thunk link profile stays excluded.
``LITERALS.enabled = False`` restores the exclusion of function literals.

A division inside a walked callee (``CALLEE_SITES``) needs no operand record.  The leaf contract
covers every operand pair, divisor zero included, the summary exports nothing about the result, and
the report claims nothing about a callee's source.  When the retry above refuses because a callee
site has no record, or when an owner refuses and only a walked callee divides (match.py notes the
site as the plain walk refuses it), main runs once more in the open mode: a callee site without a
record is stated as ``operands-not-constrained``.  An owner site still needs its record, and a
structural refusal of the operand passes still refuses.  The open mode runs only after today's
runs refused, so no admitted report changes.  A report with such a site states schema
``thumb-compiler-division-leaf-summary-v2`` and replays only in the open mode.  A reviewed stack-index
row may not name a division's result.  Beside a site without a record it may name no call's result (the
callee may hand the division's result on), and no reviewed store bound may stand: such a bound would have to hold for divisor 0 too, and the ROM's remainders are not always
below the divisor (__umodsi3(0xC0000000, 1) is 0x40000000).  An owner that has no
division of its own gets the summaries and nothing else of the retry: call thunks beside its own
table stay refused.  ``CALLEE_SITES.enabled = False`` restores every refusal.

An owner site without any record gets a last run with a reviewed reason for its divisor
(``division_premise_profile``): the open mode with the owner's entry.  A divisor that the code keeps from
0 on every path, and from -1 for a signed runtime, is a record of that module and needs no reason.  An
unsigned divisor may also be the result of a callee whose own code never returns 0 (``nonzero_return_profile``).
"""
from contextlib import contextmanager
from contextvars import ContextVar
import json
import re
import struct

import division_premise_profile as premise
import nonzero_return_profile as nonzero_return

EXCLUSION = "signed remainder excludes mixed aliases, addressed calls with data, and other profiles"
ADDRESS = 0x08142950
NAME = "__modsi3"
ADDRESSED_NAME = "func_08142950"
# The other pinned word runtimes (DIVISION) and the link exclusions that refuse them in combinations.
ENTRIES = {"__divsi3": 0x081426B8, NAME: ADDRESS, "__udivsi3": 0x08142AB0, "__umodsi3": 0x08142B28}
ADDRESSED_NAMES = frozenset(f"func_{entry:08X}" for entry in ENTRIES.values())
DIVISION_EXCLUSIONS = ("signed quotient excludes other runtime, literal, switch and thunk profiles",
                       "division evidence excludes literal, switch and thunk combinations",
                       "unsigned remainder excludes other runtime, switch, function and thunk profiles")
# main's signed-quotient branch re-raises its walk's refusal of a table owner with this prefix (plain runs only).
QUOTIENT_SWITCH_EXCLUSION = "signed quotient beside a jump table requires a frameless caller and its fixed table layout"
# The plain walk's refusal of a stack alias held across a call in R0-R3/R12 (verify_leaf_instructions), which
# main marks when one of its four plain runtime branches raises it (RuntimeWalkRefusal).
RUNTIME_WALK_TEXT = "stack aliases cannot cross calls in caller-clobbered registers"
# Its refusals of a variable index into a local array: the default stack-index retry's triggers, which that walk, having
# no buffer proof, cannot retry itself (default_stack_index_profile.TRIGGERS; a test holds the two equal).
INDEX_WALK_TEXTS = ("unsupported stack-alias use or escape", "unsupported stack-address materialization",
                    "stack-alias index is not a known constant")
SIGNED = frozenset(("__divsi3", NAME))
DIVISION_SUMMARY_SCHEMA = "thumb-compiler-division-numeric-leaf-summary-v1"
DIVISION_FIELD = "* buffer division runtime"
DIVISION_LINE = DIVISION_FIELD + ": "
DIVISION_RETRY = "; division leaf summary: "
NONZERO_DIVISOR = "nonzero-u32-constant-divisor"
SIGN_GUARDED_DIVISOR = "nonzero-not-minus-one-divisor"
REMAINDER_KINDS = ("positive-signed32-constant-divisor", "signed16-dividend-nonzero-divisor")
DIVISION_CONTRACT = (
    "compiler __divsi3/__modsi3/__udivsi3/__umodsi3 at their SHA-pinned entries 0x081426B8/0x08142950/"
    "0x08142AB0/0x08142B28 with the shared __div0 hook; native proof of every reachable path: returns to the "
    "entry LR with R4-R11 and SP restored, no memory operand or block transfer; caller summary: R0 unknown "
    "scalar, R1-R3/R12/LR/flags clobbered, caller frame untouched; no tracked local pointer in R0/R1/LR, a "
    "pointer in R2/R3/R12 discarded only where every return overwrites it; every site has a numeric operand "
    "record (signed: positive signed32 constant divisor, signed16 dividend and nonzero divisor, or a divisor "
    "proved nonzero and not -1 from zero-compare branches and negation; unsigned: nonzero u32 constant "
    "divisor); no quotient or remainder value, range or termination theorem")
SUMMARY_SCHEMA = "thumb-compiler-modsi3-numeric-leaf-summary-v1"
FIELD = "* buffer signed remainder"
LINE = FIELD + ": "
ROUTED = "; compiler signed runtime thunks: "
RETRY = "; signed remainder leaf summary: "
CONTRACT = ("compiler __modsi3 at the SHA-pinned entry 0x08142950 with the shared __div0 hook; native proof "
            "of every reachable path: returns to the entry LR with R4-R11 and SP restored, no memory operand "
            "or block transfer; caller summary: R0 unknown scalar, R1-R3/R12/LR/flags clobbered, caller frame "
            "untouched; no tracked local pointer in R0/R1/LR, a pointer in R3 discarded only because every "
            "return overwrites it; every site has a numeric operand record (positive signed32 constant "
            "divisor, or signed16 dividend and nonzero divisor); no remainder value, range or termination theorem")

UNCONSTRAINED = "operands-not-constrained"
CALLEE_TEXT = "in an inspected callee: operands not constrained"
OPEN_SUMMARY_SCHEMA = "thumb-compiler-division-leaf-summary-v2"
OPEN_RETRY = "; division in a walked callee: "
OPEN_CONTRACT = DIVISION_CONTRACT.replace(
    "every site has a numeric operand record (", "every site of the owner has a numeric operand record; a site in "
    "an inspected callee has one or is marked operands-not-constrained, which claims nothing about its operands or "
    "about that callee's source (record kinds: ")
PREMISE_CONTRACT = DIVISION_CONTRACT.replace(
    "every site has a numeric operand record (", "every site of the owner has a numeric operand record, a divisor "
    "the code keeps from 0 on every path (and from -1 for a signed runtime), or is marked reviewed-divisor: the "
    "claims it lists rest on the owner's reviewed entry and are not proved here; a site in an inspected callee has "
    "a numeric record or is marked operands-not-constrained, which claims nothing about its operands or about that "
    "callee's source (record kinds: ")

_ACTIVE = ContextVar("signed_remainder_leaf_active", default=False)
_OPEN = ContextVar("signed_remainder_leaf_open", default=False)
_CLASS = []
# What the current run noted for the open mode; cleared when a run starts.  Notes start a run, they prove nothing:
# ("refused", callee, site): the plain walk refused a callee's direct BL to a runtime entry;
# ("missing", callee, None): a callee site had no operand record inside the retry;
# ("owner", function, None): a site of the walk's own function had none (division_premise_profile).
NOTES = set()


class CalleeSitePolicy:
    """Divisions in walked callees without an operand record (the open mode); ``enabled = False``
    keeps the demand at every site."""

    enabled = True


CALLEE_SITES = CalleeSitePolicy()


def open_mode():
    return active() and CALLEE_SITES.enabled and _OPEN.get()


def note_refused(callee, site):
    if CALLEE_SITES.enabled and not _ACTIVE.get():
        NOTES.add(("refused", callee, site))


def noted(kind):
    return CALLEE_SITES.enabled and any(note[0] == kind for note in NOTES)


class DivisionPolicy:
    """The retry's other three runtimes and their exclusions; ``enabled = False`` keeps __modsi3 alone."""

    enabled = True


DIVISION = DivisionPolicy()


class SignPolicy:
    """Signed divisors proved nonzero and not -1 by zero-compare branches and negation
    (``sign_guarded_sites``); ``enabled = False`` drops that record kind."""

    enabled = True


SIGN = SignPolicy()


class RuntimeWalkPolicy:
    """A plain runtime branch's stack-alias refusal as a retry trigger (``RuntimeWalkRefusal``);
    ``enabled = False`` keeps the plain refusal."""

    enabled = True


RUNTIME_WALK = RuntimeWalkPolicy()


class IndexWalkPolicy:
    """The same for a plain runtime branch's refusal of a variable index into a local array (``INDEX_WALK_TEXTS``);
    ``enabled = False`` keeps the plain refusal."""

    enabled = True


INDEX_WALK = IndexWalkPolicy()


def runtime_walk_texts():
    """The refusals of a plain runtime branch that start the retry."""
    return ((RUNTIME_WALK_TEXT,) if RUNTIME_WALK.enabled else ()) + (INDEX_WALK_TEXTS if INDEX_WALK.enabled else ())


class LiteralPolicy:
    """Function-literal owners on the function-literal buffer proofs (``hosts_literals``);
    ``enabled = False`` restores the exclusion of function literals."""

    enabled = True


LITERALS = LiteralPolicy()


def hosts_literals():
    """Whether the function-literal buffer proofs host the summaries now (inside the retry)."""
    return active() and LITERALS.enabled


def direct_call(rom, site, target):
    """Whether the ROM holds a Thumb BL at ``site`` whose immediate target is ``target``."""
    if type(site) is not int or not 0 <= site - 0x08000000 <= len(rom) - 4:
        return False
    offset = site - 0x08000000
    high, low = struct.unpack_from("<HH", rom, offset)
    if high & 0xF800 != 0xF000 or low & 0xF800 != 0xF800:
        return False
    displacement = (high & 0x7FF) << 12 | (low & 0x7FF) << 1
    if displacement & 0x400000:
        displacement -= 0x800000
    return site + 4 + displacement == target


class RuntimeWalkRefusal(ValueError):
    """One of ``runtime_walk_texts`` raised inside main's plain branch for ``runtime``; its text is unchanged."""

    def __init__(self, text, runtime):
        super().__init__(text)
        self.runtime = runtime


def runtime_walk(error, runtime):
    """main's refusal ``error`` from its plain branch for compiler ``runtime``, marked when it is one of
    ``runtime_walk_texts``; any other refusal is returned unchanged."""
    if type(error) is not ValueError or str(error) not in runtime_walk_texts() or \
            runtime not in ENTRIES:
        return error
    return RuntimeWalkRefusal(str(error), runtime)


class EvidencePolicy:
    """A summarised runtime site as the buffer proof's inspected call (``summarised_evidence``)."""

    enabled = True


EVIDENCE = EvidencePolicy()


def summarised_evidence(proof):
    """Whether, inside the retry, the proof summarised a runtime site.

    The buffer proofs' "inspected buffer call" requirement says which schema a report gets and
    turns on the gates keyed on buffer evidence (the complete mapped span, the data-buffer
    composition, DMA fill records, the return-scratch refusal).  It is not what proves the walk:
    the stack-argument proof walks the whole owner either way.  An owner whose only proved callee
    is a summarised runtime therefore has buffer evidence here, and every such gate applies.
    """
    summary = getattr(proof, "runtime_summaries", None)
    return EVIDENCE.enabled and active() and is_summaries(summary) and bool(summary.sites)


def summary_only_evidence(proof):
    """The proof's buffer evidence is a summarised runtime site and nothing else."""
    return summarised_evidence(proof) and not proof.dependencies and proof.stack_index_retry is None


def names():
    """The compiler runtime names the retry binds."""
    return frozenset(ENTRIES) if DIVISION.enabled else frozenset((NAME,))


def entries():
    """{pinned entry: compiler name} of the runtimes the retry binds."""
    return {ENTRIES[name]: name for name in names()}


def verify_identity(name, rom, mapping):
    """The bound runtime's existing identity check (pinned bytes, exact unique Thumb spans, hook)."""
    import match
    import divsi3_profile as divsi3
    import modsi3_profile as modsi3
    import umodsi3_profile as umodsi3
    {"__divsi3": divsi3.verify_identity, NAME: modsi3.verify_identity,
     "__udivsi3": match.verify_udivsi3_identity, "__umodsi3": umodsi3.verify_identity}[name](rom, mapping)


class Policy:
    """The default-path retry; ``enabled = False`` keeps the plain refusal."""

    enabled = True

    def applies_open(self, args, gate, original):
        """The open mode for an owner whose plain run refused at a walked callee's division."""
        import library_units
        if not self.enabled or not noted("refused") or _ACTIVE.get() or gate is not None or \
                not isinstance(original, dict) or type(original.get("symbols")) is not list or \
                args.mode != "thumb" or args.control_flow_profile != "ordinary" or args.label or \
                library_units._selectors(args):
            return False
        undefined = {item.get("name") for item in original["symbols"] if not item.get("section")}
        return not undefined & ADDRESSED_NAMES

    def retry_open(self, main, refusal, owner=None, root=None):
        """Run main once more in the open mode; a refusal keeps the earlier ones first.  When that run
        refused a site of ``owner`` itself for its record, the entry run follows."""
        with activated(True):
            try:
                return main()
            except SystemExit as stop:
                if stop.code in (None, 0):
                    raise
                refused = f"{refusal}{OPEN_RETRY}" + str(stop.code).removeprefix("compile failed:\n")
        return self.retry_entry(main, refused, owner, root)

    def retry_entry(self, main, refusal, owner, root):
        """Run main once more in the open mode with ``owner``'s reviewed divisors, if the last run refused one
        of its own sites for want of a record."""
        if owner is None or not premise.POLICY.enabled or ("owner", owner, None) not in NOTES:
            raise SystemExit(refusal)
        with activated(True):
            return premise.retry(main, refusal, owner, root)

    def applies(self, args, gate, original, error):
        import library_units
        # The refusal may come before compile_object returned a parsed ELF image.
        quotient_switch = DIVISION.enabled and type(error) is ValueError and \
            str(error).startswith(f"{QUOTIENT_SWITCH_EXCLUSION}: ")
        # A plain runtime branch's marked stack-alias refusal, for a runtime the retry binds.
        branch_walk = type(error) is RuntimeWalkRefusal and str(error) in runtime_walk_texts() and \
            error.runtime in names()
        if not self.enabled or _ACTIVE.get() or gate is not None or \
                type(error) is not ValueError and not branch_walk or \
                str(error) not in (EXCLUSION,) + (DIVISION_EXCLUSIONS if DIVISION.enabled else ()) and \
                not quotient_switch and not branch_walk or \
                not isinstance(original, dict) or \
                type(original.get("symbols")) is not list or args.mode != "thumb" or \
                args.control_flow_profile != "ordinary" or args.label or library_units._selectors(args):
            return False
        undefined = {item.get("name") for item in original["symbols"] if not item.get("section")}
        if branch_walk:
            # The branch's own compiler runtime, and no addressed spelling of any of the four.
            return error.runtime in undefined and not undefined & ADDRESSED_NAMES
        if str(error) == EXCLUSION:
            return NAME in undefined and ADDRESSED_NAME not in undefined
        if quotient_switch:
            # The signed-quotient branch's own refusal: compiler __divsi3, and no addressed spelling of any of the four.
            return "__divsi3" in undefined and not undefined & ADDRESSED_NAMES
        # A division exclusion: some compiler runtime, and no addressed spelling of any of the four.
        return bool(undefined & set(ENTRIES)) and not undefined & ADDRESSED_NAMES

    @staticmethod
    def routed_refusal(stop, error):
        """Whether a SystemExit is the compiler-thunk route refusing this same exclusion."""
        return isinstance(stop.code, str) and \
            stop.code.startswith(f"compile failed:\n{error}{ROUTED}")

    def retry(self, main, refusal, owner=None, root=None):
        """Run main once more with the policy active; a refusal keeps the plain one first.  When that
        run refused a callee site for its operand record, the open mode follows; when it refused one of
        ``owner``'s own, the entry run (``retry_entry``)."""
        # The remainder exclusion keeps its own suffix; the three division exclusions name theirs.
        suffix = RETRY if str(refusal).startswith(f"compile failed:\n{EXCLUSION}") else DIVISION_RETRY
        token = _ACTIVE.set(True)
        try:
            return main()
        except SystemExit as stop:
            if stop.code in (None, 0):
                raise
            reason = str(stop.code).removeprefix("compile failed:\n")
            refused = f"{refusal}{suffix}{reason}"
        finally:
            _ACTIVE.reset(token)
        if noted("missing"):
            return self.retry_open(main, refused, owner, root)
        return self.retry_entry(main, refused, owner, root)


POLICY = Policy()


def active():
    return POLICY.enabled and _ACTIVE.get()


@contextmanager
def activated(open_sites=False, run=None):
    """The retry for a report's replay, in the mode that issued it (``open_report``).  The two modes can walk
    differently: a callee site without a record refuses in the strict run, and the dead-register rule may
    then admit the call uninspected, where the open run inspects the callee and marks the site.  ``run`` is
    the entry run of a report that states one (``division_premise_profile.replay``)."""
    token, opened, entered = _ACTIVE.set(True), _OPEN.set(open_sites is True), premise.activate(run)
    try:
        yield
    finally:
        premise.deactivate(entered)
        _OPEN.reset(opened)
        _ACTIVE.reset(token)


def open_report(report):
    """Whether the report has a callee site without a record, which only the open mode issues, or a reviewed
    entry, whose run is in that mode.  An open run whose sites all have records walked as the strict run does."""
    return premise.stated(report) or any(
        line.startswith(f"{DIVISION_LINE}`{OPEN_SUMMARY_SCHEMA}` ") or
        line.startswith(f"{DIVISION_LINE}call ") and CALLEE_TEXT in line for line in report.splitlines())


def selected(report):
    return any(line.lstrip().startswith((FIELD, DIVISION_FIELD, premise.FIELD)) for line in report.splitlines())


def replayable(report):
    """A report carrying the lines replays only under the plain buffer schemas, policy enabled, or the
    function-literal buffer schemas with ``LITERALS`` enabled too."""
    from data_buffer_profile import SCHEMA as DATA_BUFFER_SCHEMA, FUNCTION_SCHEMA as FUNCTION_DATA_SCHEMA
    from match_evidence import STACK_BUFFER_SCHEMA, FUNCTION_BUFFER_SCHEMA
    verdicts = [line for line in report.splitlines() if line.startswith("* verification:")]
    schemas = [DATA_BUFFER_SCHEMA, STACK_BUFFER_SCHEMA] + \
        ([FUNCTION_DATA_SCHEMA, FUNCTION_BUFFER_SCHEMA] if LITERALS.enabled else [])
    return POLICY.enabled and verdicts in [[f"* verification: `{schema}`"] for schema in schemas]


def namespace(preprocessed):
    from plausible import strip_comments_and_strings
    reserved = set(names()) | {f"func_{ENTRIES[name]:08X}" for name in names()}
    found = reserved & set(re.findall(r"[A-Za-z_][A-Za-z_0-9]*", strip_comments_and_strings(preprocessed)))
    if found & {NAME, ADDRESSED_NAME}:
        raise ValueError("signed remainder leaf summary requires compiler-emitted __modsi3; "
                         "runtime identifiers cannot occur in preprocessed C")
    if found:
        raise ValueError("division leaf summary requires compiler-emitted runtimes; "
                         "runtime identifiers cannot occur in preprocessed C")


def summaries_class():
    """RuntimeSummaries restricted to the bound runtimes, with per-site operand records (built lazily:
    runtime_summary_profile imports modules that import match)."""
    if not _CLASS:
        from runtime_summary_profile import RuntimeSummaries

        class RemainderLeafSummaries(RuntimeSummaries):
            LEDGERS = RuntimeSummaries.LEDGERS + ("records",)

            def __init__(self, rom, mapping, index):
                super().__init__(rom, mapping, index)
                self.records = {}
                self.bound = entries()
                if premise.current() is not None:
                    premise.current().bind(rom, mapping)

            def covers(self, address):
                return type(address) is int and address in self.bound

            def record(self, instructions, edges, address, branches, calls, data, *, callee=False):
                """The numeric operand record of every summarised site this walk reached; in the open mode a
                site of a walked callee (``callee``) without one is marked instead, and in the entry run a site
                of the owner takes its reviewed claims."""
                from modsi3_profile import MissingOperandRecord
                reached = {site: target for site, target in calls.items()
                           if target in self.bound and site in instructions}
                walk = instructions, edges, address, branches, calls
                try:
                    rows = self.numeric(*walk, reached, data)
                except MissingOperandRecord as error:
                    if callee and not open_mode():
                        if CALLEE_SITES.enabled:
                            NOTES.add(("missing", address, None))
                        raise
                    if not callee and not premise.POLICY.enabled:
                        raise
                    rows = self.marked(walk, reached, data) if callee else self.owned(walk, reached, data, error)
                for offset, kind, *value in rows:
                    entry = [address, offset, kind, *value]
                    if self.records.setdefault(address + offset, entry) != entry:
                        raise ValueError("signed remainder leaf operand records differ between walks of one site")

            def marked(self, walk, reached, data):
                """A walked callee's rows in the open mode: numeric ones, or the mark of a site without one."""
                from modsi3_profile import MissingOperandRecord
                instructions, edges, address, _, _ = walk
                # A structural refusal of the operand passes is no missing record.
                constant_states(*walk, data)
                sign_guarded_sites(instructions, edges, address, set(reached))
                rows = []
                for site, target in sorted(reached.items()):
                    try:
                        rows += self.numeric(*walk, {site: target}, data)
                    except MissingOperandRecord:
                        rows.append([site - address, UNCONSTRAINED])
                return rows

            def owned(self, walk, reached, data, error):
                """The owner's rows once ``error`` says that one of its sites has no numeric record: a divisor
                proved on every path, or in the entry run the reviewed claims.  Else ``error`` again."""
                from modsi3_profile import MissingOperandRecord
                from capstone.arm import ARM_REG_R1
                instructions, edges, address, _, _ = walk
                run, rows, needed = premise.current(), [], {}
                try:
                    constants = constant_states(*walk, data)
                    facts = divisor_facts(instructions, edges, address, set(reached), loads=True) if SIGN.enabled else \
                        dict.fromkeys(reached, frozenset())
                except ValueError:
                    raise error from None
                for site, target in sorted(reached.items()):
                    try:
                        rows += self.numeric(*walk, {site: target}, data)
                        continue
                    except MissingOperandRecord:
                        claims = premise.open_claims(ENTRY_NAMES[target] in SIGNED, facts[site])
                    if not claims:
                        rows.append([site - address, premise.PROVED_DIVISOR])
                        continue
                    if claims == [premise.NOT_ZERO]:
                        callees = nonzero_return.divisor(self.rom, self.mapping, *walk, site)
                        if callees is not None:
                            rows.append([site - address, premise.PROVED_DIVISOR, callees])
                            continue
                    needed[site] = claims
                if needed and (run is None or run.owner != address):
                    NOTES.add(("owner", address, None))
                    raise error
                for site in needed:
                    if constants[site].get(ARM_REG_R1) == 0 or ("const", 0) in facts[site]:
                        raise ValueError(f"the divisor at 0x{site:08X} is the constant 0")
                return rows + [[site - address, premise.REVIEWED, *run.claims(site, claims)]
                               for site, claims in needed.items()]

            def numeric(self, instructions, edges, address, branches, calls, reached, data):
                """The numeric rows of ``reached``; MissingOperandRecord when a site has none."""
                import owner_runtime_profile as owner
                rows = []
                remainders = {site for site, target in reached.items() if target == ADDRESS}
                if remainders:
                    # The __modsi3-only retry's records and refusals first; a site neither of its
                    # records covers may still have a sign-guarded divisor.
                    try:
                        rows += owner.prove_remainders(instructions, edges, address, branches, calls,
                                                       remainders, data)
                    except ValueError as error:
                        rows += signed_fallback(instructions, edges, address, branches, calls,
                                                remainders, data, error)
                others = {site: target for site, target in reached.items() if target != ADDRESS}
                if others:
                    rows += division_records(instructions, edges, address, branches, calls, others, data)
                return rows

            def call(self, proof, address, arguments, stack, incoming, protected, *, site=None, **context):
                """Only at a BL to the exact entry: never at a call reached through a thunk."""
                if type(site) is int and not direct_call(self.rom, site, address):
                    raise ValueError("runtime summary requires a direct BL to the exact runtime entry")
                return super().call(proof, address, arguments, stack, incoming, protected, site=site, **context)

            def check_rows(self, proof):
                """No reviewed row of ``proof`` rests on a division: a stack-index row that names the result
                of a summarised call (``ret(site)``); and beside a site without a record, a store bound, or a row
                that names any call's result, since the callee may hand the division's result on.  Nor a row that
                names a value the analysis does not derive: it may be a division's result, spilled and reloaded."""
                import stack_index_named_values_profile as named_values
                named_values.refuse_beside_division(proof)
                rows = json.dumps(proof.stack_index_retry) + "".join(sorted(proof.callee_index_retries))
                results = {int(site, 16) for site in re.findall(r"ret\(0x([0-9A-F]{8})\)", rows)}
                named = sorted(results & set(self.sites))
                if named:
                    raise ValueError("a reviewed stack-index row rests on the result of the division at " +
                                     ", ".join(f"0x{site:08X}" for site in named))
                # A divisor that is only known not to be 0 does not bound the ROM's remainder either.
                if not self.kinds() & {UNCONSTRAINED, premise.REVIEWED, premise.PROVED_DIVISOR}:
                    return
                if results:
                    raise ValueError("a reviewed stack-index row names the result of the call at " +
                                     ", ".join(f"0x{site:08X}" for site in sorted(results)) +
                                     " beside a division without a numeric operand record")
                if proof.store_bounds is not None:
                    raise ValueError("a reviewed store bound does not stand beside a division without a numeric "
                                     "operand record")

            def kinds(self):
                return {record[2] for record in self.records.values()}

            def remainder_only(self):
                return set(self.sites.values()) <= {ADDRESS} and \
                    all(record[2] in REMAINDER_KINDS for record in self.records.values())

            def complete(self):
                missing = sorted(set(self.sites) - set(self.records))
                if missing:
                    raise ValueError("signed remainder leaf site has no numeric operand record: " +
                                     ", ".join(f"0x{site:08X}" for site in missing))
                if premise.current() is not None:
                    premise.current().settle({site: record[3:] for site, record in self.records.items()
                                              if record[2] == premise.REVIEWED})

            def evidence(self):
                self.complete()
                if not self.sites:
                    raise ValueError("signed remainder leaf evidence requires a summarised call")
                opened, reviewed = UNCONSTRAINED in self.kinds(), premise.REVIEWED in self.kinds()
                if opened and not open_mode():
                    raise ValueError("a division without an operand record requires the open mode")
                if reviewed and premise.current() is None:
                    raise ValueError("a reviewed divisor requires the entry run")
                reached = set(self.sites.values()) | {ZERO_HOOK}
                common = dict(components=[self.components[key] for key in sorted(self.components) if key in reached],
                              observations=[self.observations[key] for key in sorted(self.observations)],
                              caller_clobbers=["r0", "r1", "r2", "r3", "r12", "lr", "flags"],
                              numeric_equivalence_claim=False, termination_claim=False)
                if self.remainder_only():
                    return dict(schema=SUMMARY_SCHEMA, contract=CONTRACT,
                                sites=[self.records[site] for site in sorted(self.sites)], **common)
                sites = []
                for site in sorted(self.sites):
                    function, offset, kind, *value = self.records[site]
                    sites.append([function, offset, ENTRY_NAMES[self.sites[site]], kind, *value])
                if reviewed or premise.PROVED_DIVISOR in self.kinds():
                    if reviewed:
                        common["premise"] = premise.current().evidence()
                    # Only a record with a callee's result carries that sentence and that value.
                    returned = any(row[3] == premise.PROVED_DIVISOR and row[4:] for row in sites)
                    return dict(schema=premise.SCHEMA, contract=PREMISE_CONTRACT + (
                        nonzero_return.CONTRACT if returned else ""), sites=sites, **common)
                return dict(schema=OPEN_SUMMARY_SCHEMA if opened else DIVISION_SUMMARY_SCHEMA,
                            contract=OPEN_CONTRACT if opened else DIVISION_CONTRACT, sites=sites, **common)

            def digest_text(self):
                return json.dumps(self.evidence(), sort_keys=True, separators=(",", ":"))

            def lines(self):
                if not self.sites:
                    return []
                import owner_runtime_profile as owner
                evidence = self.evidence()
                discards = {}
                for row in evidence["observations"]:
                    for register, offset in row["discarded_scratch_aliases"]:
                        discards.setdefault(row["site"], set()).add(f"r{register}=sp{offset:+d}")
                if self.remainder_only():
                    entry = next(row for row in evidence["components"] if row["address"] == ADDRESS)
                    lines = [f"{LINE}`{SUMMARY_SCHEMA}` __modsi3 0x{ADDRESS:08X} ({entry['instructions']} "
                             f"instructions, {entry['body_sha256'][:16]}) and __div0 as a native-proved leaf: "
                             "R0 unknown scalar, R1-R3/R12/LR/flags clobbered, R4-R11/SP restored, no memory "
                             "operand; no local pointer in R0/R1/LR; no remainder value or range"]
                    for function, offset, kind, *value in evidence["sites"]:
                        site = function + offset
                        operands = operand_text(kind, value)
                        lines.append(f"{LINE}call 0x{site:08X} (0x{function:08X}+0x{offset:X}): {operands} "
                                     f"({kind}); dead scratch discarded: "
                                     f"{' '.join(sorted(discards.get(site, ()))) or 'none'}")
                    return lines
                runtimes = sorted({row[2] for row in evidence["sites"]}, key=lambda name: ENTRIES[name])
                parts = []
                for name in runtimes:
                    entry = next(row for row in evidence["components"] if row["address"] == ENTRIES[name])
                    parts.append(f"{name} 0x{ENTRIES[name]:08X} ({entry['instructions']} instructions, "
                                 f"{entry['body_sha256'][:16]})")
                lines = [f"{DIVISION_LINE}`{evidence['schema']}` {', '.join(parts)} and __div0 as "
                         "native-proved leaves: R0 unknown scalar, R1-R3/R12/LR/flags clobbered, R4-R11/SP "
                         "restored, no memory operand; no local pointer in R0/R1/LR; no quotient or "
                         "remainder value or range"]
                for function, offset, name, kind, *value in evidence["sites"]:
                    site = function + offset
                    if kind == UNCONSTRAINED:
                        lines.append(f"{DIVISION_LINE}call 0x{site:08X} (0x{function:08X}+0x{offset:X}) {name} "
                                     f"{CALLEE_TEXT}; the summary covers every operand "
                                     "pair, divisor 0 included; no claim about that callee's source; dead scratch "
                                     f"discarded: {' '.join(sorted(discards.get(site, ()))) or 'none'}")
                        continue
                    if kind == premise.REVIEWED:
                        operands = "operands by the reviewed entry"
                    elif kind == premise.PROVED_DIVISOR:
                        operands = f"divisor {'neither 0 nor -1' if name in SIGNED else 'not 0'} on every path ({kind})" + \
                            nonzero_return.text(*value)
                    else:
                        operands = f"{operand_text(kind, value)} ({kind})"
                    lines.append(f"{DIVISION_LINE}call 0x{site:08X} (0x{function:08X}+0x{offset:X}) {name}: "
                                 f"{operands}; dead scratch discarded: "
                                 f"{' '.join(sorted(discards.get(site, ()))) or 'none'}")
                if "premise" in evidence:
                    lines += premise.current().lines()
                return lines

        _CLASS.append(RemainderLeafSummaries)
    return _CLASS[0]


ENTRY_NAMES = {entry: name for name, entry in ENTRIES.items()}
ZERO_HOOK = 0x0814274C


def operand_text(kind, value):
    import owner_runtime_profile as owner
    if kind in (owner.POSITIVE_DIVISOR, NONZERO_DIVISOR):
        return f"divisor {value[0]}"
    if kind == owner.SIGNED16_OPERANDS:
        return "signed16 dividend, nonzero divisor"
    if kind == SIGN_GUARDED_DIVISOR:
        return "divisor nonzero and not -1"
    raise ValueError("division leaf operand record has an unknown kind")


def constant_states(instructions, edges, address, branches, calls, data):
    """owner_runtime_profile.prove_remainders' constant pass: converged register constants per instruction.

    MOV, ADD/SUB immediate, LSL immediate and PC literals outside the typed domain
    (owner_runtime_profile.constant_result); a fact survives a join only when every
    incoming path agrees; an external call erases r0-r3, r12 and LR, a local BL LR only.
    """
    import owner_runtime_profile as owner
    from capstone.arm import (ARM_REG_R0, ARM_REG_R1, ARM_REG_R2, ARM_REG_R3, ARM_REG_R12, ARM_REG_LR)
    clobbered = (ARM_REG_R0, ARM_REG_R1, ARM_REG_R2, ARM_REG_R3, ARM_REG_R12, ARM_REG_LR)
    states, pending = {address: {}}, [address]
    while pending:
        site = pending.pop()
        instruction = instructions[site]
        incoming = states[site]
        outgoing = dict(incoming)
        if site in branches:
            outgoing.pop(ARM_REG_LR, None)
        elif site in calls:
            for register in clobbered:
                outgoing.pop(register, None)
        else:
            _, written = instruction.regs_access()
            for register in written:
                outgoing.pop(register, None)
            value = owner.constant_result(instruction, incoming, address, data)
            if value is not None:
                outgoing[instruction.operands[0].reg] = value
        for successor in edges[site]:
            if successor not in instructions:
                raise ValueError("division CFG leaves exact instruction boundaries")
            previous = states.get(successor)
            merged = dict(outgoing) if previous is None else {
                register: value for register, value in previous.items() if outgoing.get(register) == value}
            if previous != merged:
                states[successor] = merged
                pending.append(successor)
    if set(states) != set(instructions):
        raise ValueError("division proof does not cover every reached instruction")
    return states


def division_records(instructions, edges, address, branches, calls, sites, data):
    """One operand record per summarised __divsi3, __udivsi3 or __umodsi3 site of this walk.

    __divsi3: a CFG constant in r1 in [1, 0x7FFFFFFF] (no zero divisor, no INT_MIN / -1 for any
    dividend), else modsi3_profile.prove_operands' signed16 r0 and nonzero r1.  __udivsi3 and
    __umodsi3: a CFG constant in r1 in [1, 0xFFFFFFFF].  Anything else refuses.
    """
    import modsi3_profile as modsi3
    import owner_runtime_profile as owner
    from capstone.arm import ARM_REG_R1
    if address not in instructions or set(edges) != set(instructions) or not sites or \
            set(sites) - set(calls) or any(calls[site] != target or ENTRY_NAMES.get(target) not in names()
                                           for site, target in sites.items()):
        raise ValueError("division leaf requires exact reached canonical sites")
    states = constant_states(instructions, edges, address, branches, calls, data)
    records, fallback = {}, set()
    for site, target in sorted(sites.items()):
        value = states[site].get(ARM_REG_R1)
        if ENTRY_NAMES[target] in SIGNED:
            if type(value) is int and 1 <= value <= 0x7FFFFFFF:
                records[site] = [site - address, owner.POSITIVE_DIVISOR, value]
            else:
                fallback.add(site)
        elif type(value) is int and 1 <= value <= 0xFFFFFFFF:
            records[site] = [site - address, NONZERO_DIVISOR, value]
        else:
            raise modsi3.MissingOperandRecord(
                f"unsigned division leaf requires a CFG-proven nonzero constant in r1 at {site:08X}")
    if fallback:
        try:
            modsi3.prove_operands(instructions, edges, address, fallback)
        except ValueError as error:
            records.update({row[0] + address: row for row in signed_fallback(
                instructions, edges, address, branches, calls, fallback, data, error)})
        else:
            records.update({site: [site - address, owner.SIGNED16_OPERANDS] for site in fallback})
    return [records[site] for site in sorted(records)]


def signed_fallback(instructions, edges, address, branches, calls, sites, data, error):
    """Per-site records for signed sites the all-site proofs refused, or that refusal again.

    A positive constant divisor or a signed16 dividend with a nonzero divisor keeps its record;
    any other site needs a divisor that sign_guarded_sites proves nonzero and not -1.  A site
    with none of the three re-raises the original refusal unchanged.
    """
    import modsi3_profile as modsi3
    import owner_runtime_profile as owner
    from capstone.arm import ARM_REG_R1
    if not (SIGN.enabled and DIVISION.enabled):
        raise error
    try:
        states = constant_states(instructions, edges, address, branches, calls, data)
        guarded = sign_guarded_sites(instructions, edges, address, sites)
    except ValueError:
        raise error from None
    rows = []
    for site in sorted(sites):
        value = states[site].get(ARM_REG_R1)
        if type(value) is int and 1 <= value <= 0x7FFFFFFF:
            rows.append([site - address, owner.POSITIVE_DIVISOR, value])
            continue
        try:
            modsi3.prove_operands(instructions, edges, address, {site})
        except ValueError:
            if site not in guarded:
                raise error from None
            rows.append([site - address, SIGN_GUARDED_DIVISOR])
        else:
            rows.append([site - address, owner.SIGNED16_OPERANDS])
    return rows


def sign_guarded_sites(instructions, edges, address, sites):
    """The sites whose r1 is proved nonzero and not -1 on every path, from the code alone (``divisor_facts``)."""
    return {site for site, facts in divisor_facts(instructions, edges, address, sites).items() if {"nz", "nm1"} <= facts}


def divisor_facts(instructions, edges, address, sites, *, loads=False, register=None, nonzero=frozenset(),
                  calls_keep=True):
    """{site: what the code alone proves about r1 (or ``register``) there on every path}.

    A forward must-analysis over the closed CFG with four register facts: nonzero, >= 0, < 0
    and not -1.  Facts come from immediate moves, from an adjacent `cmp rN, #0` (or a register
    known to be 0) whose conditional branch has it as sole predecessor (EQ/NE give nonzero on
    the unequal edge; GE/LT/GT/LE give the signed facts on each edge; coincident destinations
    give nothing), and from `rsbs rD, rN, #0`: nonzero stays nonzero, and the negation of a
    negative value is not -1 (it is positive, or INT_MIN when rN is INT_MIN).  >= 0 implies not
    -1 and < 0 implies nonzero.  Copies (MOV, ADD #0) keep facts; any other write and every
    call's caller-clobbered registers drop them; joins keep only facts every path has.  No
    range is derived: an rsbs of a value >= 0 may be -1 and gets no such fact.  With ``loads``, a value that
    LDRB or LDRH just loaded is >= 0.  After a call at a site of ``nonzero``, r0 is not 0, and without ``calls_keep``
    a call ends the facts of r4-r11 too (nonzero_return_profile).
    """
    from capstone import CS_GRP_CALL, CS_GRP_INT
    from capstone.arm import (ARM_CC_AL, ARM_CC_INVALID, ARM_CC_EQ, ARM_CC_NE, ARM_CC_LT, ARM_CC_GE,
                              ARM_CC_GT, ARM_CC_LE, ARM_INS_B, ARM_INS_CMP, ARM_OP_IMM, ARM_OP_REG,
                              ARM_REG_R0, ARM_REG_R1, ARM_REG_R2, ARM_REG_R3, ARM_REG_R12, ARM_REG_LR)
    clobbered = frozenset((ARM_REG_R0, ARM_REG_R1, ARM_REG_R2, ARM_REG_R3, ARM_REG_R12, ARM_REG_LR))
    if address not in instructions or set(edges) != set(instructions) or set(sites) - set(instructions):
        raise ValueError("sign-guarded divisors require exact reached sites")

    def closed(facts):
        facts = set(facts)
        if "lt0" in facts:
            facts.add("nz")
        if "ge0" in facts:
            facts.add("nm1")
        return frozenset(facts)

    def constant(value):
        value &= 0xFFFFFFFF
        return closed({("const", value)} | ({"nz"} if value else set()) |
                      ({"ge0"} if value < 0x80000000 else {"lt0"}) | ({"nm1"} if value != 0xFFFFFFFF else set()))

    predecessors = {current: set() for current in instructions}
    for current, successors in edges.items():
        for successor in successors:
            predecessors[successor].add(current)
    states, pending = {address: {}}, [address]
    while pending:
        current = pending.pop()
        instruction = instructions[current]
        incoming = states[current]
        outgoing = dict(incoming)
        operands = instruction.operands
        unconditional = instruction.cc in (ARM_CC_AL, ARM_CC_INVALID)
        if CS_GRP_CALL in instruction.groups or CS_GRP_INT in instruction.groups:
            outgoing = {held: facts for held, facts in outgoing.items() if calls_keep and held not in clobbered}
            if current in nonzero:
                outgoing[ARM_REG_R0] = closed({"nz"})
        else:
            _, written = instruction.regs_access()
            outgoing = {register: facts for register, facts in outgoing.items() if register not in written}
            if unconditional and instruction.size == 2 and operands and operands[0].type == ARM_OP_REG:
                destination, mnemonic = operands[0].reg, instruction.mnemonic
                source = None
                if mnemonic in ("mov", "movs") and len(operands) == 2:
                    if operands[1].type == ARM_OP_REG:
                        source = operands[1].reg
                    elif operands[1].type == ARM_OP_IMM:
                        outgoing[destination] = constant(operands[1].imm)
                elif mnemonic in ("add", "adds") and len(operands) == 3 and operands[1].type == ARM_OP_REG and \
                        operands[2].type == ARM_OP_IMM and operands[2].imm == 0:
                    source = operands[1].reg
                elif mnemonic in ("rsbs", "negs") and operands[1].type == ARM_OP_REG and (
                        len(operands) == 2 or len(operands) == 3 and operands[2].type == ARM_OP_IMM and
                        operands[2].imm == 0):
                    before = incoming.get(operands[1].reg, frozenset())
                    known = [fact[1] for fact in before if isinstance(fact, tuple)]
                    if known:
                        outgoing[destination] = constant(-known[0])
                    else:
                        facts = ({"nz"} if "nz" in before else set()) | ({"nm1"} if "lt0" in before else set())
                        if facts:
                            outgoing[destination] = closed(facts)
                elif loads and mnemonic in ("ldrb", "ldrh"):
                    outgoing[destination] = closed({"ge0"})
                if source is not None and source in incoming:
                    outgoing[destination] = incoming[source]
        guarded, taken_facts, fallthrough_facts = None, set(), set()
        if instruction.id == ARM_INS_B and instruction.size == 2 and \
                instruction.cc in (ARM_CC_EQ, ARM_CC_NE, ARM_CC_LT, ARM_CC_GE, ARM_CC_GT, ARM_CC_LE) and \
                predecessors[current] == {current - 2} and current - 2 in instructions:
            comparison = instructions[current - 2]
            compared = comparison.operands
            if comparison.id == ARM_INS_CMP and comparison.size == 2 and \
                    comparison.cc in (ARM_CC_AL, ARM_CC_INVALID) and len(compared) == 2 and \
                    compared[0].type == ARM_OP_REG and (
                        compared[1].type == ARM_OP_IMM and compared[1].imm == 0 or
                        compared[1].type == ARM_OP_REG and
                        ("const", 0) in states[current - 2].get(compared[1].reg, frozenset())):
                guarded = compared[0].reg
                taken_facts, fallthrough_facts = {
                    ARM_CC_EQ: (set(), {"nz"}), ARM_CC_NE: ({"nz"}, set()),
                    ARM_CC_GE: ({"ge0"}, {"lt0"}), ARM_CC_LT: ({"lt0"}, {"ge0"}),
                    ARM_CC_GT: ({"ge0", "nz"}, set()), ARM_CC_LE: (set(), {"ge0", "nz"})}[instruction.cc]
        target = operands[0].imm if guarded is not None else None
        fallthrough = current + instruction.size
        for successor in edges[current]:
            facts = dict(outgoing)
            if guarded is not None and target != fallthrough:
                extra = taken_facts if successor == target else fallthrough_facts
                if extra:
                    facts[guarded] = closed(facts.get(guarded, frozenset()) | extra)
            previous = states.get(successor)
            merged = facts if previous is None else {
                register: previous[register] & facts[register] for register in previous
                if register in facts and previous[register] & facts[register]}
            if merged != previous:
                states[successor] = merged
                pending.append(successor)
    asked = ARM_REG_R1 if register is None else register
    return {site: states.get(site, {}).get(asked, frozenset()) for site in sites}


def is_summaries(value):
    return bool(_CLASS) and type(value) is _CLASS[0]


def summaries(rom, mapping, index):
    if not active() or any(type(value) is not bytes for value in (rom, mapping, index)):
        raise ValueError("signed remainder leaf summaries require the active policy and exact snapshots")
    return summaries_class()(rom, mapping, index)


def require_summarised(proof, calls):
    """The retry's admitted proof summarised every linked runtime site of the owner."""
    owned = {site for site, target in calls.items() if target in entries()}
    summary = getattr(proof, "runtime_summaries", None)
    if not is_summaries(summary) or not owned <= set(summary.sites) or \
            not owned and not (open_mode() and summary.sites):
        raise ValueError("signed remainder leaf summary requires the plain or function-literal stack-argument "
                         "buffer proof at every compiler runtime call")
    summary.complete()
    summary.check_rows(proof)
