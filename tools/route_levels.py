"""Levels of the default route: rules tried, one at a time, only after the whole route has refused.

Level 0 is the route as it is, the division leaf's rerun included.  A level switches one more rule on for one more
run of the whole route.  Every trigger sees the text of level 0's refusal only.  The levels run in order, never two
at once; the first that admits wins, and if none does, level 0's refusal stands word for word.  So a function that
level 0 admits keeps its report, whatever a level would say.

- Only a refusal of the route ("compile failed") counts as one.  A stop without a verdict, a bug, and any other exit
  pass through, with the level switched off on the way.
- What a refusal says about reviewed premise rows (``ROWS``) is never hidden: level 0's ends the run, and so does a
  level's own.

The switch lives here and not in match.py, which runs as ``__main__`` when it issues a report and is imported as
``match`` when one is replayed: both copies, and the modules they load, see this one.  It is a context variable,
because status.py replays reports in several threads."""
import contextlib
import re
from contextvars import ContextVar
from typing import Callable, NamedTuple

REFUSED = "compile failed:\n"
# What a refusal says about reviewed rows: none repeat what is needed, the entry does not hold, or nothing needs it.
ROWS = re.compile(r"reviewed entry in config/|config/\w+\.json (?:entry (?:of )?|lists premises )0x|"
                  r"; division premise: the (?:row|division) at 0x|"
                  r"config/stack_index_premises\.json: |"
                  r"config/callee_watch_bounds\.json(?:: | is not an object keyed by function address|"
                  r" repeats the key | key )")
FIELD = "* buffer route level: "

_active = ContextVar("route_level", default=0)


class Level(NamedTuple):
    number: int
    name: str
    trigger: Callable[[str], bool]


READ_ONLY_INDEX = Level(1, "read-only-stack-index-v1", lambda refusal: "default stack-index retry: " in refusal)
# stored_address_profile's own refusal text, written out here: importing it would close an import cycle.
STORED_ADDRESS = Level(2, "stored-local-address-v1",
                       lambda refusal: "stack aliases cannot be stored or spilled" in refusal)
LEVELS = (READ_ONLY_INDEX, STORED_ADDRESS)


def active():
    return _active.get()


@contextlib.contextmanager
def switched(number):
    """the level is on inside the block only, also when the block raises"""
    token = _active.set(number)
    try:
        yield
    finally:
        _active.reset(token)


def refused(code):
    return isinstance(code, str) and code.startswith(REFUSED)


def run(route):
    """``route()``, and after its refusal once more per level whose trigger the refusal pulls."""
    try:
        return route()
    except SystemExit as stop:
        if not refused(stop.code) or ROWS.search(stop.code):
            raise
        first = stop
    for level in LEVELS:
        if not level.trigger(first.code):
            continue
        with switched(level.number):
            try:
                return route()
            except SystemExit as again:
                if not refused(again.code) or ROWS.search(again.code):
                    raise
    raise first


def line(number):
    """the report line of a proof that a level admitted"""
    level, = (level for level in LEVELS if level.number == number)
    return f"{FIELD}{level.number} `{level.name}`, tried after the whole default route refused"


def selected(report):
    """the level a report names, 0 for none; two lines or an unknown one raise"""
    named = [text for text in report.splitlines() if text.startswith(FIELD.rstrip())]
    if not named:
        return 0
    for level in LEVELS:
        if named == [line(level.number)]:
            return level.number
    raise ValueError("a report names one known route level")


def require_named(report):
    """Refuse the report of a match that names another level than the one it was made at: its replay would run
    without the rule that admitted the function, and no reader would learn of it."""
    if selected(report) != active():
        raise ValueError(f"the match was made at route level {active()}, but its report names level {selected(report)}")
