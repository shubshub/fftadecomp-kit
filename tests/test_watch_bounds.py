"""watch_bound_profile: reviewed bounds of a register inside a callee, for the callee-saved check (kit #350)."""
import ast
import hashlib
import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import callee_saved_watch as watch
import match
import watch_bound_profile as watch_bound
from test_callee_saved_watch import BX_LR, CALLEE, OTHER, rom_with

# push {r5,lr}; sub sp,#8; mov r1,sp; ldrb r3,[r0]; strb r2,[r1,r3]; add sp,#8; pop {r5,pc}: a byte the walk knows
# only as 0..255 indexes the 8-byte array at sp; the saved R5 and LR are at sp+8 and sp+12, the caller's frame above.
STORE = (0xB520, 0xB082, 0x4669, 0x7803, 0x54CA, 0xB002, 0xBD20)
SITE = CALLEE + 8


def digest(rom, start, size):
    return hashlib.sha256(rom[start - match.ROM_BASE:start - match.ROM_BASE + size]).hexdigest()


class WatchBoundTests(unittest.TestCase):
    def checker(self, code=STORE, rows=((SITE, 3, 8),), function=CALLEE, others=None, change=None, bounds=True):
        """A checker over the callee (and ``others``) with one entry: ``rows`` are (site, register, bound)."""
        rom, entries = rom_with({CALLEE: code, **(others or {})})
        entry = {'review': 'the byte is an element, 0..7.  Assumed: the id is a row of the table.',
                 'rows': [{'site': f'0x{site:08X}', 'expression': f'R{register}@0x{site:08X}', 'bound': bound}
                          for site, register, bound in rows],
                 'rests_on': [{'function': f'0x{CALLEE:08X}', 'sha256': digest(rom, CALLEE, 2 * len(code)),
                               'what': 'the reader'}]}
        if change is not None:
            change(entry)
        raw = json.dumps({f'0x{function:08X}': entry}).encode() if bounds else None
        self.proof = watch.Context(rom, entries, raw)
        return watch.checker_for(self.proof)

    def refused(self, code, rows, **shape):
        """The check refuses with the rows exactly as it does without the file, and leaves nothing behind."""
        with self.assertRaises(watch.WatchRefusal) as plain:
            self.checker(code, bounds=False, **shape).call(CALLEE, frozenset({5}))
        checker = self.checker(code, rows, **shape)
        empty = checker._snapshot()
        with self.assertRaises(watch.WatchRefusal) as raised:
            checker.call(CALLEE, frozenset({5}))
        self.assertEqual(str(raised.exception), str(plain.exception))
        self.assertEqual(checker._snapshot(), empty)
        self.assertFalse(checker.use_bounds)

    def test_a_reviewed_bound_admits_the_store_it_keeps_in_the_array(self):
        with self.assertRaises(watch.WatchRefusal):
            self.checker(bounds=False).call(CALLEE, frozenset({5}))
        checker = self.checker()
        self.assertEqual(checker.call(CALLEE, frozenset({5})), {1: watch.DEAD})
        self.assertEqual(checker.premises, {('bound', CALLEE, SITE, 3)})
        self.assertFalse(checker.use_bounds)
        line, = watch.premise_lines(self.proof)
        self.assertTrue(line.startswith('* callee-saved premise: R3 at 0x08014008 in 0x08014000 is below 8; reviewed premise, '
                                        'not proved: the byte is an element, 0..7.  Assumed: the id is a row of the table. '
                                        'It rests on: '), line)
        self.assertIn('the reader', line)

    def test_a_bound_that_does_not_keep_the_store_in_the_array_refuses(self):
        # 9 reaches the saved R5's first byte, 17 the caller's frame: the first refusal stands, nothing is left behind
        for bound in (9, 13, 17, 256, 1000):
            with self.subTest(bound=bound):
                self.refused(STORE, ((SITE, 3, bound),))

    def test_a_check_admitted_without_a_bound_does_not_use_one(self):
        # movs r3,#4 in place of the load: every word the store reaches is in the array
        code = STORE[:3] + (0x2304,) + STORE[4:]
        checker = self.checker(code)
        self.assertEqual(checker.call(CALLEE, frozenset({5})), {1: watch.DEAD})
        self.assertEqual(checker.premises, set())
        self.assertEqual(watch.premise_lines(self.proof), [])

    def test_a_register_the_walk_knows_to_break_the_bound_refuses(self):
        # movs r3,#8: the store is on the saved R5 on every run, whatever the row says
        code = STORE[:3] + (0x2308,) + STORE[4:]
        self.refused(code, ((SITE, 3, 8),))

    def test_a_watched_value_or_an_address_takes_no_bound(self):
        # strb r2,[r1,r5]: the index is the watched register itself; mov r3,sp; lsls r3,r3,#1; strb r2,[r1,r3]: it
        # was computed from a frame address
        for name, code, site, register in (
                ('watched', STORE[:4] + (0x554A,) + STORE[5:], SITE, 5),
                ('an address', STORE[:3] + (0x466B, 0x005B, 0x54CA) + STORE[5:], SITE + 2, 3)):
            with self.subTest(value=name):
                self.refused(code, ((site, register, 8),))

    def test_every_row_of_a_used_entry_must_be_reached(self):
        # movs r4..: cmp r0,#0 with r0 known never takes the branch to the second store
        code = STORE[:5] + (0x2000, 0x2800, 0xD101, 0xB002, 0xBD20, 0x54CA, 0xE7FB)
        second = CALLEE + 20
        checker = self.checker(code)
        self.assertEqual(checker.call(CALLEE, frozenset({5})), {1: watch.DEAD})
        self.refused(code, ((SITE, 3, 8), (second, 3, 8)))

    def test_the_bound_holds_at_its_site_only(self):
        # a second byte is loaded into r3 after the site and stored through without a row: ldrb r3,[r0]; strb r2,[r1,r3]
        code = STORE[:5] + (0x7803, 0x54CA) + STORE[5:]
        self.refused(code, ((SITE, 3, 8),))
        self.assertEqual(self.checker(code, rows=((SITE, 3, 8), (SITE + 4, 3, 8))).call(CALLEE, frozenset({5})),
                         {1: watch.DEAD})

    def test_a_bound_in_a_nested_callee_is_used_in_context_and_never_in_a_summary(self):
        # push {r5,lr}; bl CALLEE; pop {r5,pc}: the row is the nested callee's, whoever calls it
        checker = self.checker(others={OTHER: (0xB520, CALLEE, 0xBD20)})
        checker.call(OTHER, frozenset({5}))
        self.assertEqual({record for record in checker.premises if record[0] == 'bound'}, {('bound', CALLEE, SITE, 3)})
        checker = self.checker()
        plain = self.checker(bounds=False).isolation(CALLEE)
        checker.use_bounds = True
        self.assertEqual(checker.isolation(CALLEE), plain)
        self.assertEqual(checker.premises, set())

    def test_an_entry_that_does_not_fit_its_function_is_an_error(self):
        def rows(**change):
            return lambda entry: entry['rows'][0].update(change)
        cases = {
            'names no ROM bytes': lambda entry: entry.pop('rests_on'),
            'that differ': lambda entry: entry['rests_on'][0].update(sha256='0' * 64),
            'no integer from 1': rows(bound=0),
            'is no integer from 1 to': rows(bound=True),
            'no integer from 1 to 0x80000000': rows(bound=0x80000001),
            'is no register R0-R12': rows(expression=f'R13@0x{SITE:08X}'),
            'no register R0-R12 at its site': rows(expression=f'R3@0x{SITE + 2:08X}'),
            'does not read R4': rows(expression=f'R4@0x{SITE:08X}'),
            # ldrb r3,[r0] writes r3: its value there is the one before the load
            'does not read R3': rows(site=f'0x{SITE - 2:08X}', expression=f'R3@0x{SITE - 2:08X}'),
            'is outside the function': rows(site=f'0x{CALLEE + 0x40:08X}', expression=f'R3@0x{CALLEE + 0x40:08X}')}
        for reason, change in cases.items():
            with self.subTest(reason=reason):
                checker = self.checker(change=change)
                empty = checker._snapshot()
                with self.assertRaisesRegex(ValueError, reason) as raised:
                    checker.call(CALLEE, frozenset({5}))
                self.assertNotIsInstance(raised.exception, watch.WatchRefusal)
                self.assertEqual(checker._snapshot(), empty)
                self.assertFalse(checker.use_bounds)
        rom, entries = rom_with({CALLEE: STORE})
        bounds = watch_bound.Bounds(None, rom, entries)
        self.assertEqual(bounds.rows(CALLEE), {})

    def test_every_proof_that_reads_the_decomps_call_premises_reads_the_bounds(self):
        # Every route issues and replays with both files or with neither.  A report issued without the bounds its
        # replay uses, or the reverse, could be refused by its own replay.
        sources = {path.name: ast.parse(path.read_text()) for path in sorted((Path(match.__file__).parent).glob('*.py'))}
        given = []
        for name, tree in sources.items():
            for node in ast.walk(tree):
                if not isinstance(node, ast.Call):
                    continue
                keywords = {item.arg: ast.unparse(item.value) for item in node.keywords}
                called = ast.unparse(node.func).rpartition('.')[2]
                if called == 'verify_function_buffers':            # its call-via premises are positional
                    keywords['call_via_premises'] = ast.unparse(node.args[7])
                if 'call_via_premises' in keywords:
                    with self.subTest(file=name, line=node.lineno):
                        self.assertEqual(keywords.get('watch_bounds'), keywords['call_via_premises'].replace(
                            'call_via_premise', 'watch_bound'))
                    given.append((name, called))
        self.assertEqual(sorted(given), [
            ('data_buffer_profile.py', 'BufferCallProof'), ('data_buffer_profile.py', 'FunctionBufferCallProof'),
            ('data_buffer_profile.py', 'prove'), ('function_thunk_profile.py', 'BufferCallProof'),
            ('match.py', 'BufferCallProof'), ('match.py', 'FunctionBufferCallProof'), ('match.py', 'prove'),
            ('match.py', 'prove'), ('match.py', 'prove'), ('match.py', 'prove'), ('match.py', 'verify_function_buffers'),
            ('match_evidence.py', 'BufferCallProof'), ('match_evidence.py', 'verify_function_buffers')])

    def test_rollback_discards_bound_results(self):
        checker = self.checker()
        saved = checker._snapshot()
        checker.call(CALLEE, frozenset({5}))
        self.assertTrue(checker.premises)
        checker._rollback(saved)
        self.assertEqual(checker._snapshot(), saved)
        checker.bounds = None
        with self.assertRaises(watch.WatchRefusal):
            checker.call(CALLEE, frozenset({5}))
        self.assertFalse(checker.use_bounds)

    def test_malformed_files_end_the_current_route_without_hiding_the_reason(self):
        import route_levels
        import iwram_image_profile as iwram
        rom, entries = rom_with({CALLEE: STORE})
        for raw in (b'{', b'\xff', b'[]', b'{"bad": {}}', b'{"a": 1, "a": 2}'):
            with self.subTest(raw=raw):
                with self.assertRaises(ValueError) as error:
                    watch_bound.Bounds(raw, rom, entries)
                reason = str(error.exception)
                self.assertIn(watch_bound.PATH, reason)
                for retry in (False, True):
                    calls = []
                    def route():
                        calls.append((route_levels.active(), iwram.second_active()))
                        iwram._WANTED.get().append(CALLEE)
                        raise SystemExit(route_levels.REFUSED +
                                         (reason if not retry or iwram.second_active() else
                                          'default stack-index retry: first'))
                    with self.assertRaises(SystemExit) as stop:
                        route_levels.run(lambda: iwram.with_second_retry(route))
                    self.assertEqual(stop.exception.code, route_levels.REFUSED + reason)
                    self.assertEqual(calls, [(0, False), (0, True)] if retry else [(0, False)])
                    self.assertEqual((route_levels.active(), iwram.second_active(), iwram._WANTED.get()),
                                     (0, False, None))

    def test_without_a_file_nothing_is_repeated(self):
        checker = self.checker(bounds=False)
        self.assertIsNone(checker.bounds)
        walks, one_walk = [], checker.one_walk
        checker.one_walk = lambda *arguments: walks.append(1) or one_walk(*arguments)
        with self.assertRaises(watch.WatchRefusal):
            checker.call(CALLEE, frozenset({5}))
        self.assertEqual(len(walks), 1)


if __name__ == '__main__':
    unittest.main()
