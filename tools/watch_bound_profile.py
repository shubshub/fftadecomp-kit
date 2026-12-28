"""Reviewed bounds of a register inside a callee, for the callee-saved check (kit #350).

``callee_saved_watch`` walks a callee while its caller keeps a stack address in R4-R11.  Where the callee stores
into an array of its own through an index the walk cannot bound, the store may reach a saved register or the
caller's frame, and the check refuses.  0x0812FE38 does so with the element of an action or an item: a byte of a
ROM table, 0..8 in every row, read in a function two calls away from the store.

Such a bound can be stated in the decomp's ``config/callee_watch_bounds.json`` (``reviewed_rows``' shape):

    {"0x0812FE38": {"review": "why it holds, and what it assumes",
                    "rows": [{"site": "0x0812FFC2", "expression": "R7@0x0812FFC2", "bound": 9}],
                    "rests_on": [...]}}

A row says: whenever the instruction at ``site`` executes, for every caller of the function, the register is an
unsigned number below ``bound`` before the instruction acts.  The kit does not prove it.  It checks that

* the site is an instruction of the keyed function's indexed span that reads the register (R0-R12), and the bound
  an integer from 1 to 0x80000000;
* the entry names the ROM bytes its review rests on, and they are the bytes the reviewer read.

Rows are used only when a check has refused without them.  It is then made once more: at each row's site the walk
cuts the range it has for the register to the bound.  A register that may hold an address or a value depending on
a watched register refuses there, and so does a range with nothing below the bound.  If the repeated check refuses
too, the first refusal stands; if it admits, it must have reached every row of each entry it used.  Every row used
is one ``* callee-saved premise:`` line with the review and the ROM ranges; a check admitted without rows is
unchanged.  A callee's summary and the values known at a call never use a row.
"""
import json
import re

import reviewed_rows

PATH = 'config/callee_watch_bounds.json'
MAX_BOUND = 0x80000000


def snapshot(root):
    """The decomp's reviewed file, as bytes, or None when it has none."""
    from pathlib import Path
    try:
        return (Path(root) / PATH).read_bytes()
    except FileNotFoundError:
        return None


class Bounds:
    """The entries of one snapshot over one ROM and index; each is checked when its function is first walked."""

    def __init__(self, raw, rom, entries):
        try:
            self.entries = reviewed_rows.parse(raw, PATH, ('bound',))
        except (json.JSONDecodeError, UnicodeDecodeError) as error:
            # json.loads does not name its input file; keep its reason with the actual snapshot path.
            raise ValueError(f'{PATH}: {error}') from error
        self.rom, self.index, self.checked = rom, entries, {}

    def rows(self, function):
        """{site: {register number: bound}} of ``function``'s entry, or {} without one; ValueError for a bad entry."""
        if function not in self.entries:
            return {}
        if function not in self.checked:
            self.checked[function] = self._check(function)
        return self.checked[function]

    def _check(self, function):
        import dead_register
        entry, where = self.entries[function], f'{PATH} entry 0x{function:08X}'
        functions = reviewed_rows.index_functions(self.index)
        if function not in functions:
            raise ValueError(f'{where} is no function of the index')
        if 'rests_on' not in entry:
            raise ValueError(f'{where} names no ROM bytes its review rests on')
        reviewed_rows.check_rests_on(entry, self.rom, functions, where)
        data, found = self.rom[function - reviewed_rows.ROM_BASE:functions[function] - reviewed_rows.ROM_BASE], {}
        decoder = dead_register.decoder()
        for row in entry['rows']:
            site, bound = int(row['site'], 16), row['bound']
            named = re.fullmatch(r'R(\d{1,2})@0x[0-9A-F]{8}', row['expression'])
            if named is None or not 0 <= int(named[1]) <= 12 or \
                    row['expression'] != reviewed_rows.value(int(named[1]), site):
                raise ValueError(f'{where}: {row["expression"]} is no register R0-R12 at its site')
            if type(bound) is not int or not 1 <= bound <= MAX_BOUND:
                raise ValueError(f'{where}: the bound of {row["expression"]} is no integer from 1 to 0x{MAX_BOUND:X}')
            if site % 2 or not function <= site < functions[function]:
                raise ValueError(f'{where}: 0x{site:08X} is outside the function')
            item = dead_register.decode(data, function, site, decoder)
            if f'r{named[1]}' not in {item.reg_name(register).replace('sb', 'r9').replace('sl', 'r10').replace(
                    'fp', 'r11').replace('ip', 'r12') for register in item.regs_access()[0]}:
                raise ValueError(f'{where}: the instruction at 0x{site:08X} does not read R{named[1]}')
            found.setdefault(site, {})[int(named[1])] = bound
        return found

    def unmet(self, used):
        """A row of an entry in ``used`` {(function, site, register)} that no walk reached, or None."""
        for function in sorted({record[0] for record in used}):
            for site, registers in sorted(self.rows(function).items()):
                for register in sorted(registers):
                    if (function, site, register) not in used:
                        return function, site, register
        return None

    def line(self, function, site, register):
        """The statement of one used row, after the report line's prefix."""
        entry = self.entries[function]
        return (f'R{register} at 0x{site:08X} in 0x{function:08X} is below {self.rows(function)[site][register]}; '
                f'reviewed premise, not proved: {entry["review"].strip()} It rests on: '
                f'{"; ".join(reviewed_rows.rests_on_lines(entry))}')
