"""Reviewed reasons for a function's own division, read after every other division run has refused.

The division leaf retry (`signed_remainder_leaf_profile`) admits a function's own `/` or `%` only with a record: the kit
proves that the divisor is not 0 and, for a signed runtime, that the division is not INT_MIN / -1.  Some divisors come
from the game's data.  Then the fact is about the game, not about the code of one function.

When the strict run or the open mode has refused a site of the matched function for want of a record, main runs once
more: the open mode with that function's entry from `config/division_premises.json` (`PREMISES_PATH`).  Nothing that is
admitted before reaches this run, so no such report changes.  The entry has the shape of `reviewed_rows`, with the row
key `claim`:

* A row covers one call of a pinned runtime.  `expression` is `R1@SITE`, the divisor: the value R1 holds when the
  instruction at SITE executes, before it acts.  SITE is the division itself, so the name is never stale.
* `claim` lists claims, each about every execution of the call: "not 0": r1 is not 0.  "not INT_MIN / -1": r0 is not
  0x80000000 or r1 is not 0xFFFFFFFF.  It must list exactly the claims the kit leaves open at the site (`open_claims`).
* `rests_on` is required here, and a `data` range may not overlap a function of the index: a reason that rests on code
  names the whole function.

The kit does not prove the claims.  The report prints them, the ranges and the review, and binds the entry by the
SHA-256 of its canonical JSON.  Only the function's own entry is bound.  An entry covers its function only while that
function is the one matched, never as a callee of another walk.

What the claims are for: that the C division is defined.  The stack proof uses neither them nor the result: the leaf
contract covers every operand pair, divisor 0 included.  A divisor that really can be 0 has no true claim, so such a
function stays refused.

Without an entry, main runs with every open claim assumed.  If the function would then be admitted, with identical
bytes, the refusal prints the entry to review.  Otherwise the earlier refusal stands word for word, so nobody writes a
reason for a function that fails elsewhere.  That run prints no verdict and writes no report (`finish`).

A site whose divisor the code itself keeps from 0 on every path, and from -1 for a signed runtime, needs no reason:
`PROVED_DIVISOR` is a record, not a premise.  It counts a value from LDRB or LDRH as not -1, which the older records do
not.  Such a record, like a reviewed site, puts the report on `SCHEMA`.

`POLICY.enabled = False` restores every earlier refusal.
"""
from contextvars import ContextVar
import hashlib
import json
from pathlib import Path

import reviewed_rows

PREMISES_PATH = 'config/division_premises.json'
SCHEMA = 'thumb-compiler-division-leaf-summary-v3'
FIELD = '* buffer division premise'
LINE = FIELD + ': '
RETRY = '; division premise: '
REVIEWED = 'reviewed-divisor'
PROVED_DIVISOR = 'divisor-proved-on-every-path'
NOT_ZERO = 'not 0'
NOT_OVERFLOW = 'not INT_MIN / -1'
CLAIMS = (NOT_ZERO, NOT_OVERFLOW)
CLAIM_TEXT = {NOT_ZERO: 'the divisor is not 0', NOT_OVERFLOW: 'the division is not INT_MIN / -1'}
TO_REVIEW = '<prove each claim from the ROM, name each assumption, and show the entry before it ships>'


class Policy:
    """The entry run and the new record; ``enabled = False`` restores every earlier refusal."""

    enabled = True


POLICY = Policy()


class TrialEnded(Exception):
    """The run with every open claim assumed was not refused; ``identical`` says whether the bytes are the ROM's."""

    def __init__(self, identical):
        super().__init__('the run with assumed division claims ended')
        self.identical = identical


_RUN = ContextVar('division_premise_run', default=None)


def current():
    return _RUN.get() if POLICY.enabled else None


def snapshot(root):
    """The decomp's reviewed division file, or None."""
    try:
        return (Path(root) / PREMISES_PATH).read_bytes()
    except FileNotFoundError:
        return None


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'))


def entry_digest(entry):
    return hashlib.sha256(canonical(entry).encode()).hexdigest()


def check_entry(entry, owner):
    """{site: claims in CLAIMS order} of the owner's entry, whose shape `reviewed_rows.parse` has checked."""
    where = f'{PREMISES_PATH} entry 0x{owner:08X}'
    ranges = reviewed_rows.rests_on(entry, where)
    if not ranges:
        raise ValueError(f'{where} rests on no ROM range')
    # The report prints these texts: a line break would let an entry add lines that look like the kit's own.
    if not all(text.isprintable() for text in (entry['review'], *(what for _, _, _, what in ranges))):
        raise ValueError(f'{where} has a text that is not one printable line')
    rows = {}
    for row in entry['rows']:
        site, claim = int(row['site'], 16), row['claim']
        if row['expression'] != reviewed_rows.value(1, site):
            raise ValueError(f'the row at 0x{site:08X} is not about the divisor {reviewed_rows.value(1, site)}')
        if type(claim) is not list or not claim or any(type(item) is not str or item not in CLAIMS for item in claim) or \
                len(set(claim)) != len(claim):
            raise ValueError(f'the row at 0x{site:08X} does not list claims from {", ".join(CLAIMS)}, each once')
        rows[site] = [item for item in CLAIMS if item in claim]
    return rows


def check_ranges(entry, owner, rom, mapping):
    """The entry's ROM items hold the bytes its reviewer read, and no `data` range is a part of a function."""
    where = f'{PREMISES_PATH} entry 0x{owner:08X}'
    functions = reviewed_rows.index_functions(json.loads(mapping))
    reviewed_rows.check_rests_on(entry, rom, functions, where)
    for start, end, _, _ in reviewed_rows.rests_on(entry, where):
        if end is not None and any(low < end and start < high for low, high in functions.items()):
            raise ValueError(f'{where} rests on the data 0x{start:08X}..0x{end:08X}, which overlaps a function of the index')


class Run:
    """One entry run for ``owner``: with its reviewed entry or, without one, with every open claim assumed."""

    def __init__(self, owner, premises):
        self.owner = owner
        self.entry = reviewed_rows.parse(premises, PREMISES_PATH, ('claim',)).get(owner)
        self.assumed = {}
        if self.entry is not None:
            self.rows = check_entry(self.entry, owner)

    @property
    def trial(self):
        return self.entry is None

    def bind(self, rom, mapping):
        """Check the entry against the snapshots the proof reads."""
        if not self.trial:
            check_ranges(self.entry, self.owner, rom, mapping)

    def claims(self, site, needed):
        """The claims the run takes for ``site``, whose open claims are ``needed``."""
        if not self.trial:
            stated = self.rows.get(site)
            if stated is None:
                raise ValueError(f'the division at 0x{site:08X} has no row; open: {", ".join(needed)}')
            if stated != needed:
                raise ValueError(f'the row at 0x{site:08X} claims {", ".join(stated)}; open: {", ".join(needed)}')
        return needed

    def settle(self, reviewed):
        """At the end of the function's walk, ``reviewed`` ({site: claims}) are the sites that took a claim."""
        if self.trial:
            self.assumed = dict(reviewed)
            return
        unused = sorted(set(self.rows) - set(reviewed))
        if unused:
            raise ValueError(f'the row at 0x{unused[0]:08X} names no division of this walk that needs a reason')

    def evidence(self):
        if self.trial:
            raise ValueError('an assumed division claim is no evidence')
        return dict(path=PREMISES_PATH, owner=self.owner, entry=self.entry, entry_sha256=entry_digest(self.entry))

    def lines(self):
        """The report lines of an admitted entry run."""
        if self.trial:
            return []
        lines = [f'{LINE}at 0x{site:08X} {" and ".join(CLAIM_TEXT[claim] for claim in claims)}: a reviewed reason, '
                 f'not proved by the kit' for site, claims in sorted(self.rows.items())]
        ranges = ', '.join(f'0x{start:08X}{"" if end is None else f"..0x{end:08X}"} ({what})'
                           for start, end, _, what in reviewed_rows.rests_on(self.entry, PREMISES_PATH))
        lines.append(f'{LINE}entry 0x{self.owner:08X} of {PREMISES_PATH} (canonical JSON SHA-256 '
                     f'`{entry_digest(self.entry)}`), resting on {ranges}: {self.entry["review"]}')
        return lines

    def suggestion(self):
        """The entry to review for the assumed claims.  It is refused until its texts and ranges are filled in."""
        rows = [dict(site=f'0x{site:08X}', expression=reviewed_rows.value(1, site), claim=list(claims))
                for site, claims in sorted(self.assumed.items())]
        return {f'0x{self.owner:08X}': dict(review=TO_REVIEW, rows=rows, rests_on=[])}


def open_claims(signed, facts):
    """The claims the kit leaves open for a divisor with these `sign_guarded_sites` facts."""
    return ([] if 'nz' in facts else [NOT_ZERO]) + ([NOT_OVERFLOW] if signed and 'nm1' not in facts else [])


def finish(identical):
    """main calls this once a run was not refused: a run with assumed claims ends here, before any verdict."""
    run = current()
    if run is not None and run.trial:
        raise TrialEnded(identical)


def retry(main, refusal, owner, root):
    """The entry run after ``refusal``, inside the open mode that the caller has set."""
    try:
        run = Run(owner, snapshot(root))
    except ValueError as error:
        raise SystemExit(f'{refusal}{RETRY}{error}') from None
    token = _RUN.set(run)
    try:
        return main()
    except TrialEnded as ended:
        if not ended.identical or not run.assumed:
            raise SystemExit(refusal) from None
        sites = ', '.join(f'0x{site:08X}' for site in sorted(run.assumed))
        raise SystemExit(f'{refusal}{RETRY}0x{owner:08X} is admitted, with identical bytes, if a reviewed entry in '
                         f'{PREMISES_PATH} gives the reason for the division at {sites}; to review:\n'
                         f'{json.dumps(run.suggestion(), indent=2)}') from None
    except SystemExit as stop:
        if stop.code in (None, 0):
            raise
        if run.trial:
            raise SystemExit(refusal) from None
        raise SystemExit(f'{refusal}{RETRY}' + str(stop.code).removeprefix('compile failed:\n')) from None
    finally:
        _RUN.reset(token)


def stated(report):
    """Whether the report has a line of this rule."""
    return any(line.lstrip().startswith(FIELD) for line in report.splitlines())


def replay(report, root, owner):
    """The run a report's replay needs: the function's own entry when the report states one, else None."""
    if not stated(report):
        return None
    run = Run(owner, snapshot(root))
    if run.trial:
        raise ValueError(f'the report states an entry, and {PREMISES_PATH} has none for 0x{owner:08X}')
    return run


def activate(run):
    return _RUN.set(run)


def deactivate(token):
    _RUN.reset(token)


def status_problems(root):
    """One line per entry whose digest its function's report does not state: a reason nobody reads any more."""
    try:
        entries = reviewed_rows.parse(snapshot(root), PREMISES_PATH, ('claim',))
    except ValueError as error:
        return [f'division premise: {error}']
    problems = []
    for owner, entry in sorted(entries.items()):
        try:
            report = (Path(root) / 'docs' / 'match' / f'{owner:08X}.md').read_text(encoding='utf-8')
        except FileNotFoundError:
            report = ''
        head = f'{LINE}entry 0x{owner:08X} of {PREMISES_PATH} (canonical JSON SHA-256 `{entry_digest(entry)}`), '
        if not any(line.startswith(head) for line in report.splitlines()):
            problems.append(f'0x{owner:08X}: the entry in {PREMISES_PATH} is not the one its match report states')
    return problems
