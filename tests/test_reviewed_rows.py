"""The shape and the ROM ranges of a reviewed entry (reviewed_rows)."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import reviewed_rows as rows
import stack_index_precondition_profile as stack_index

ROM = bytes(range(256)) * 2
PATH = 'config/some_rows.json'
FUNCTION = 0x08000040
WHERE = f'{PATH} entry 0x{FUNCTION:08X}'


FUNCTIONS = {0x08000040: 0x08000060, 0x08000060: 0x08000064}


def digest(start, end):
    return hashlib.sha256(ROM[start - rows.ROM_BASE:end - rows.ROM_BASE]).hexdigest()


def extent(start, end, **changes):
    return {'data': [f'0x{start:08X}', f'0x{end:08X}'], 'what': 'the only table', 'sha256': digest(start, end), **changes}


def function(start, end, **changes):
    return {'function': f'0x{start:08X}', 'what': 'the only writer', 'sha256': digest(start, end), **changes}


def row(site=0x08000050, register=1, **changes):
    return {'site': f'0x{site:08X}', 'expression': rows.value(register, site), 'claim': 'not 0', **changes}


def entry(**changes):
    found = {'review': 'both callers pass 4', 'rows': [row()], 'rests_on': [extent(0x08000010, 0x08000020)], **changes}
    return {key: value for key, value in found.items() if value is not None}


def snapshot(found, function=f'0x{FUNCTION:08X}'):
    return json.dumps({function: found}).encode()


def parse(found, **options):
    return rows.parse(snapshot(found, **options), PATH, ('claim',))


class ShapeTests(unittest.TestCase):
    def test_a_whole_entry(self):
        self.assertEqual(rows.parse(None, PATH, ('claim',)), {})
        self.assertEqual(parse(entry()), {FUNCTION: entry()})
        self.assertEqual(parse(entry(rests_on=None)), {FUNCTION: entry(rests_on=None)})

    def refused(self, text, found, **options):
        with self.assertRaisesRegex(ValueError, text):
            parse(found, **options)

    def test_an_entry_needs_a_written_review_and_rows(self):
        for name, changes in (('no review', dict(review=None)), ('no rows', dict(rows=None)), ('empty rows', dict(rows=[])),
                              ('blank', dict(review=' ')), ('placeholder', dict(review='<why>')),
                              ('todo', dict(review='todo: trace the callers')), ('number', dict(review=3)),
                              ('unknown key', dict(note='x')), ('rows as an object', dict(rows={'a': 1}))):
            with self.subTest(name=name):
                self.refused(f'^{WHERE} needs a written review and its rows$', entry(**changes))
        self.refused(f'^{WHERE} needs a written review', [])

    def test_a_row_has_exactly_the_rule_s_keys(self):
        for name, bad in (('missing', {key: value for key, value in row().items() if key != 'claim'}),
                          ('extra', row(bound=3)), ('empty expression', row(expression='')),
                          ('expression type', row(expression=4)), ('a list', ['site'])):
            with self.subTest(name=name):
                self.refused('rows are exactly site, expression, claim$', entry(rows=[bad]))
        for text in ('0x8000050', '0x0800005a', '08000050', 0x08000050, '0x08000050 '):
            with self.subTest(site=text):
                self.refused('row site is not a canonical', entry(rows=[{**row(), 'site': text}]))

    def test_one_row_per_claim_and_one_entry_per_function(self):
        self.refused('repeats the row R1@0x08000050 at 0x08000050', entry(rows=[row(), row(claim='not -1')]))
        self.assertEqual(len(parse(entry(rows=[row(), row(register=2)]))[FUNCTION]['rows']), 2)
        twice = snapshot(entry())[:-1] + b', ' + snapshot(entry())[1:]
        with self.assertRaisesRegex(ValueError, f'^{PATH} repeats the key "0x08000040"$'):
            rows.parse(twice, PATH, ('claim',))
        nested = snapshot(entry()).replace(b'"review":', b'"review": "the callers pass 0", "review":')
        with self.assertRaisesRegex(ValueError, 'repeats the key "review"'):
            rows.parse(nested, PATH, ('claim',))

    def test_a_function_key_is_canonical(self):
        for key in ('0x8000040', '0x0800004A ', '08000040', '0x0800004a'):
            with self.subTest(key=key):
                self.refused('is not a canonical', entry(), function=key)
        with self.assertRaisesRegex(ValueError, 'is not an object'):
            rows.parse(b'[]', PATH, ('claim',))

    def test_a_row_is_found_by_function_site_and_value(self):
        found = parse(entry(rows=[row(), row(register=2), row(site=0x08000052)]))
        self.assertEqual(rows.find(found, FUNCTION, 0x08000050, rows.value(2, 0x08000050)), row(register=2))
        self.assertEqual(rows.find(found, FUNCTION, 0x08000052, rows.value(1, 0x08000052)), row(site=0x08000052))
        # One expression may be stated at two instructions.
        same = [row(expression='u8[entry_R0]@0x08000048', claim=claim, site=at)
                for claim, at in (('first', 0x08000050), ('second', 0x08000052))]
        found = parse(entry(rows=same))
        self.assertEqual(rows.find(found, FUNCTION, 0x08000052, 'u8[entry_R0]@0x08000048')['claim'], 'second')
        for function, site, register in ((FUNCTION, 0x08000052, 2), (FUNCTION + 2, 0x08000050, 1), (FUNCTION, 0x08000054, 1)):
            self.assertIsNone(rows.find(found, function, site, rows.value(register, site)))


class RangeTests(unittest.TestCase):
    WHOLE = [extent(0x08000010, 0x08000020), function(0x08000040, 0x08000060), extent(0x080001F0, 0x08000200)]

    def refused(self, text, items):
        with self.assertRaisesRegex(ValueError, text):
            parse(entry(rests_on=items))

    def check(self, items, rom=ROM, functions=FUNCTIONS):
        rows.check_rests_on(entry(rests_on=items), rom, functions, WHERE)

    def test_items_are_nonempty_and_sorted(self):
        first, second = extent(0x08000010, 0x08000020), extent(0x08000020, 0x08000024)
        self.assertEqual(len(rows.rests_on(entry(rests_on=[first, second]), WHERE)), 2)
        for name, bad in (('empty', [extent(0x08000010, 0x08000010)]), ('backwards', [extent(0x08000020, 0x08000010)]),
                          ('unsorted', [second, first]), ('twice', [first, first]),
                          ('a function before', [extent(0x08000050, 0x08000054), function(0x08000040, 0x08000060)]),
                          ('below the ROM', [extent(0x07FFFFF0, 0x08000010)])):
            with self.subTest(name=name):
                self.refused('not nonempty ROM ranges sorted by address', bad)

    def test_an_item_is_whole_and_says_what_it_is(self):
        good = extent(0x08000010, 0x08000020)
        for name, bad in (('no what', {key: value for key, value in good.items() if key != 'what'}), ('extra', {**good, 'n': 1}),
                          ('both kinds', {**good, 'function': '0x08000040'}), ('placeholder', {**good, 'what': '<writer>'}),
                          ('short digest', {**good, 'sha256': 'ab'}), ('upper case', {**good, 'sha256': good['sha256'].upper()}),
                          ('neither kind', {'start': '0x08000010', 'sha256': good['sha256'], 'what': 'x'}), ('no object', 'x')):
            with self.subTest(name=name):
                self.refused('exactly function or data, sha256 and a written what', [bad])
        for bad in ([], {}, 'all of it'):
            with self.subTest(bad=bad):
                self.refused('is not a list of functions and data ranges', bad)
        for bad in ('0x08000010', ['0x08000010'], ['0x08000010', '0x08000012', '0x08000014']):
            with self.subTest(bad=bad):
                self.refused('rests_on data is not a start and an end', [{**good, 'data': bad}])
        self.refused('rests_on data end is not a canonical', [{**good, 'data': ['0x08000010', '0x800']}])
        self.refused('rests_on function is not a canonical', [function(0x08000040, 0x08000060, function='0x40')])

    def test_the_bytes_are_checked(self):
        self.check(self.WHOLE)
        rows.check_rests_on(entry(rests_on=None), ROM, FUNCTIONS, WHERE)
        for at, inside in ((0x0F, False), (0x10, True), (0x1F, True), (0x20, False), (0x3F, False), (0x40, True), (0x5F, True),
                           (0x60, False), (0x1EF, False), (0x1F0, True), (0x1FF, True)):
            changed = bytearray(ROM)
            changed[at] ^= 1
            with self.subTest(at=hex(at)):
                if not inside:
                    self.check(self.WHOLE, changed)
                    continue
                with self.assertRaisesRegex(ValueError, f'^{WHERE} rests on ROM bytes .* that differ$'):
                    self.check(self.WHOLE, changed)

    def test_a_function_is_a_whole_one_of_the_index(self):
        with self.assertRaisesRegex(ValueError, 'rests on 0x08000042, which is no function of the index$'):
            self.check([function(0x08000042, 0x08000060)])
        # Its digest covers half of it: the index says where it ends.
        with self.assertRaisesRegex(ValueError, '0x08000040..0x08000060 that differ'):
            self.check([function(0x08000040, 0x08000050)])
        with self.assertRaisesRegex(ValueError, 'that differ'):
            self.check([function(0x08000040, 0x08000060)], functions={0x08000040: 0x08000062})
        self.assertEqual(rows.index_functions([{'rom': '0x08000040', 'end': '0x08000060', 'mode': 'thumb'}]),
                         {0x08000040: 0x08000060})

    def test_a_range_past_the_rom_is_no_match_for_a_shorter_one(self):
        past = extent(0x080001F0, 0x08000210)           # its digest is that of the bytes there are
        with self.assertRaisesRegex(ValueError, 'that differ'):
            self.check([past])

    def test_the_report_text_and_the_command(self):
        self.assertEqual(rows.rests_on_lines(entry(rests_on=self.WHOLE[:2])), [
            f"0x08000010..0x08000020 sha256 {digest(0x08000010, 0x08000020)}, the only table",
            f"func_08000040 sha256 {digest(0x08000040, 0x08000060)}, the only writer"])
        self.assertEqual(rows.rests_on_lines({}), [])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'config').mkdir()
            (root / 'baserom.bin').write_bytes(ROM)
            (root / 'config/functions.json').write_text(json.dumps([
                {'rom': f'0x{start:08X}', 'end': f'0x{end:08X}'} for start, end in FUNCTIONS.items()]))

            def run(*arguments):
                return subprocess.run([sys.executable, str(ROOT / 'tools/reviewed_rows.py'), str(root), *arguments],
                                      capture_output=True, text=True)
            self.assertEqual(json.loads(run('data', '0x08000010', '0x08000020', 'the only table').stdout), self.WHOLE[0])
            self.assertEqual(json.loads(run('function', '0x08000040', 'the only writer').stdout), self.WHOLE[1])
            for bad in (('data', '0x080001F0', '0x08000210', 'x'), ('function', '0x08000042', 'x'),
                        ('function', '0x08000040', '<what>'), ('data', '0x08000010', '0x08000010', 'x')):
                self.assertNotEqual(run(*bad).returncode, 0, bad)
            self.assertEqual(run('function', '0x08000042', 'x').stderr, '0x08000042 is no function of the index\n')


class StackIndexFileTests(unittest.TestCase):
    def test_the_stack_index_file_checks_the_same_ranges(self):
        good = {'review': 'both callers pass 4', 'rows': [{'site': '0x08000050', 'expression': '(u32)entry_R0', 'bound': 4}]}
        ranged = {**good, 'rests_on': [extent(0x08000010, 0x08000020)]}
        for found in (good, ranged):
            self.assertEqual(stack_index.parse_premises(snapshot(found)), {FUNCTION: found})
        with self.assertRaisesRegex(ValueError, 'stack index premise entry 0x08000040 rests_on is not a list'):
            stack_index.parse_premises(snapshot({**good, 'rests_on': []}))
        with self.assertRaisesRegex(ValueError, 'needs a written review'):
            stack_index.parse_premises(snapshot({**good, 'rest_on': []}))


if __name__ == '__main__':
    unittest.main()
