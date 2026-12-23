"""Reviewed rows: claims about a value at one instruction that a person proved and the kit does not.

One entry shape for the rules that admit a function on such a claim.  Each rule keeps its own file under the
decomp root's ``config/``, keyed by the function that holds the instruction:

    {"0x0809CAF4": {
        "review": "why the claim holds ...",
        "rows": [{"site": "0x0809CBE8", "expression": "R1@0x0809CBE8", <the rule's own keys>}],
        "rests_on": [{"function": "0x0809D7E4", "sha256": "...", "what": "the only writer"},
                     {"data": ["0x08149AD4", "0x08149B14"], "sha256": "...", "what": "the register tables"}]}}

* A row holds whenever the instruction at ``site`` executes, for every caller of the function.
* ``R1@0x0809CBE8`` (``value``) is the value R1 holds when the instruction at that address executes, before it
  acts; the last time, if it ran more than once.
* ``rests_on`` lists the ROM the review relies on: writers, callers, tables.  A ``function`` is one whole
  function of the index; anything else is ``data``, half-open.  The report prints each.

What the hash shows is that the entry points at the bytes the reviewer read: a wrong address, a wrong extent
or another ROM refuses (``check_rests_on``).  The ROM does not change, so it does not show that the review is
right; a review that draws a false conclusion from the right bytes passes.

A rule that uses rows still has to refuse an entry it does not need, a row that differs from the one its walk
would ask for, and a row whose site its walk never reaches.

``python tools/reviewed_rows.py ROOT function ADDRESS WHAT`` and ``... ROOT data START END WHAT`` print one
``rests_on`` item for the decomp at ROOT.
"""
import hashlib
import json
from pathlib import Path
import re
import sys

ROM_BASE = 0x08000000
PLACEHOLDERS = ("SCRATCH", "TODO")


def address(text, what):
    if type(text) is not str or not re.fullmatch(r"0x[0-9A-F]{8}", text):
        raise ValueError(f"{what} is not a canonical 0xXXXXXXXX address")
    return int(text, 16)


def written(text):
    """Whether ``text`` is a written reason, not a placeholder."""
    return type(text) is str and bool(text.strip()) and not text.strip().startswith("<") and \
        not any(word in text.upper() for word in PLACEHOLDERS)


def unique(path):
    def pairs(found):
        result = {}
        for key, value in found:
            if key in result:
                raise ValueError(f"{path} repeats the key {json.dumps(key)}")
            result[key] = value
        return result
    return pairs


def value(register, site):
    """The text that names the value R``register`` holds when the instruction at ``site`` executes."""
    return f"R{register}@0x{site:08X}"


def rests_on(entry, where):
    """The entry's ROM items as [(start, end or None for a function, sha256, what)], checked for shape; [] without
    any."""
    if "rests_on" not in entry:
        return []
    rows, found = entry["rests_on"], []
    if type(rows) is not list or not rows:
        raise ValueError(f"{where} rests_on is not a list of functions and data ranges")
    for row in rows:
        kind = "function" if type(row) is dict and "function" in row else "data"
        if type(row) is not dict or set(row) != {kind, "sha256", "what"} or not written(row["what"]) or \
                type(row["sha256"]) is not str or not re.fullmatch(r"[0-9a-f]{64}", row["sha256"]):
            raise ValueError(f"{where} rests_on items are exactly function or data, sha256 and a written what")
        if kind == "function":
            start, end = address(row["function"], f"{where} rests_on function"), None
        else:
            if type(row["data"]) is not list or len(row["data"]) != 2:
                raise ValueError(f"{where} rests_on data is not a start and an end")
            start, end = (address(text, f"{where} rests_on data {name}")
                          for text, name in zip(row["data"], ("start", "end")))
        if start < ROM_BASE or end is not None and end <= start or found and start <= found[-1][0]:
            raise ValueError(f"{where} rests_on items are not nonempty ROM ranges sorted by address")
        found.append((start, end, row["sha256"], row["what"]))
    return found


def parse(snapshot, path, keys):
    """{function address: entry} of a reviewed file (bytes, or None for no file).  ``keys`` are the row keys the
    rule adds to site and expression; the rule checks their values."""
    if snapshot is None:
        return {}
    document = json.loads(snapshot, object_pairs_hook=unique(path))
    if type(document) is not dict:
        raise ValueError(f"{path} is not an object keyed by function address")
    entries = {}
    for key, entry in document.items():
        function, where = address(key, f"{path} key {json.dumps(key)}"), f"{path} entry {key}"
        if type(entry) is not dict or set(entry) - {"rests_on"} != {"review", "rows"} or \
                not written(entry["review"]) or type(entry["rows"]) is not list or not entry["rows"]:
            raise ValueError(f"{where} needs a written review and its rows")
        seen = set()
        for row in entry["rows"]:
            if type(row) is not dict or set(row) != {"site", "expression", *keys} or \
                    type(row["expression"]) is not str or not row["expression"]:
                raise ValueError(f"{where} rows are exactly {', '.join(('site', 'expression', *keys))}")
            place = address(row["site"], f"{where} row site"), row["expression"]
            if place in seen:
                raise ValueError(f"{where} repeats the row {row['expression']} at {row['site']}")
            seen.add(place)
        rests_on(entry, where)
        entries[function] = entry
    return entries


def check_rests_on(entry, rom, functions, where):
    """Refuse an entry whose ROM items are not the bytes its reviewer read.  ``functions`` is the index,
    {start: end}: it alone gives a function's extent."""
    for start, end, digest, _ in rests_on(entry, where):
        if end is None and start not in functions:
            raise ValueError(f"{where} rests on 0x{start:08X}, which is no function of the index")
        end = functions[start] if end is None else end
        if end - ROM_BASE > len(rom) or \
                hashlib.sha256(bytes(rom[start - ROM_BASE:end - ROM_BASE])).hexdigest() != digest:
            raise ValueError(f"{where} rests on ROM bytes 0x{start:08X}..0x{end:08X} that differ")


def index_functions(entries):
    """{start: end} of the index's entries, as ``check_rests_on`` takes it."""
    return {int(entry["rom"], 16): int(entry["end"], 16) for entry in entries}


def find(entries, function, site, expression):
    """The row of ``function`` that states ``expression`` at ``site``, or None."""
    rows = entries[function]["rows"] if function in entries else ()
    return next((row for row in rows if int(row["site"], 16) == site and row["expression"] == expression), None)


def rests_on_lines(entry):
    """One text per ROM item, for the report."""
    return [(f"func_{start:08X}" if end is None else f"0x{start:08X}..0x{end:08X}") + f" sha256 {digest}, {what}"
            for start, end, digest, what in rests_on(entry, "")]


def main(arguments):
    root, kind, *place, what = arguments
    rom = (Path(root) / "baserom.bin").read_bytes()
    functions = index_functions(json.loads((Path(root) / "config/functions.json").read_text()))
    start = address(place[0], "the address")
    if kind == "function" and start not in functions:
        raise SystemExit(f"0x{start:08X} is no function of the index")
    end = functions[start] if kind == "function" else address(place[1], "the end")
    row = {kind: place[0] if kind == "function" else place, "what": what,
           "sha256": hashlib.sha256(rom[start - ROM_BASE:end - ROM_BASE]).hexdigest()}
    check_rests_on({"rests_on": [row]}, rom, functions, "this item")
    print(json.dumps(row))


if __name__ == "__main__":
    main(sys.argv[1:])
