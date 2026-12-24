import os
from pathlib import Path
import struct
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import scanline_wave as wave


@unittest.skipUnless(os.getenv('FFTA_SCANLINE_WAVE_ROOT'), 'requires USA ROM and native agbcc with the reviewed game source')
class NativeWave(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from rompath import rom_path
        cls.root = Path(os.environ['FFTA_SCANLINE_WAVE_ROOT']).resolve()
        cls.rom = Path(rom_path(cls.root)).read_bytes()
        cls.qualified, cls.stripped = wave.compile_bodies(cls.root, cls.rom)
        cls.sine = struct.unpack_from('<256h', cls.rom, 0x149568)

    def cpu(self, body):
        from unicorn import Uc, UC_ARCH_ARM, UC_MODE_THUMB
        uc = Uc(UC_ARCH_ARM, UC_MODE_THUMB)
        uc.mem_map(wave.BASE, 0x400000)
        uc.mem_write(wave.BASE, self.rom[:0x400000])
        uc.mem_write(wave.OWNER, body)
        for start, size in ((0x02000000, 0x20000), (0x03000000, 0x8000), (0x04000000, 0x1000)):
            uc.mem_map(start, size)
        return uc

    def call(self, uc, address, *args, count=300000):
        from unicorn.arm_const import UC_ARM_REG_LR, UC_ARM_REG_PC, UC_ARM_REG_SP
        from unicorn.arm_const import UC_ARM_REG_R0, UC_ARM_REG_R1, UC_ARM_REG_R2, UC_ARM_REG_R3
        for reg, arg in zip((UC_ARM_REG_R0, UC_ARM_REG_R1, UC_ARM_REG_R2, UC_ARM_REG_R3), args):
            uc.reg_write(reg, arg)
        sp, stop = 0x03007F00, 0x03007000
        uc.reg_write(UC_ARM_REG_SP, sp)
        for i, arg in enumerate(args[4:]):
            uc.mem_write(sp+4*i, struct.pack('<I', arg))
        uc.reg_write(UC_ARM_REG_LR, stop | 1)
        uc.emu_start(address | 1, stop, count=count)
        return uc.reg_read(UC_ARM_REG_PC) == stop

    def model(self, base, first, last, phase, amp, frame_step, row_step):
        phase = (phase + frame_step) & 255
        values = []
        for row in range(max(160, first, last+1)):
            offset = self.sine[(phase + row*row_step) & 255] * amp >> 8 if first <= row <= last else 0
            values.append((base+offset) & 0xFFFF)
        return phase, values

    def test_model_and_same_byte_accesses(self):
        from unicorn import UC_HOOK_MEM_READ, UC_HOOK_MEM_WRITE, UC_MEM_READ
        state, bank = 0x02001000, 0x02004000
        for body in (self.qualified, self.stripped):
            for first,last,stride,lane,amp in ((0,159,2,0,250),(159,159,4,2,71),(160,159,8,6,200),
                    (0,160,4,0,127),(254,254,2,0,0),(0,254,8,6,255),(10,4,4,2,32)):
                with self.subTest(first=first,last=last,stride=stride,lane=lane,amp=amp,qual=body==self.qualified):
                    uc = self.cpu(body)
                    args = (-32750,first,last,253,amp,7,193)
                    uc.mem_write(state, struct.pack('<h6B', *args))
                    phase, samples = self.model(*args)
                    expected = bytearray([0xA5])*(len(samples)*stride+16)
                    uc.mem_write(bank, bytes(expected))
                    accesses = []
                    uc.hook_add(UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE,
                                lambda u,kind,a,w,v,d: accesses.append((a-bank, w, kind==UC_MEM_READ)),
                                begin=bank,end=bank+len(expected)-1)
                    self.assertTrue(self.call(uc, wave.OWNER,state,bank+lane,stride))
                    sequence = []
                    for i, value in enumerate(samples):
                        pos = lane+stride*i
                        struct.pack_into('<H', expected, pos, value)
                        for byte in (pos,pos+1):
                            if body == self.qualified:
                                sequence.append((byte,1,True))
                            sequence.append((byte,1,False))
                    self.assertEqual(bytes(uc.mem_read(bank,len(expected))), expected)
                    self.assertEqual(uc.mem_read(state+4,1)[0],phase)
                    self.assertEqual(accesses, sequence)

    def test_last_row_wrap_and_effect_alias_counterexamples(self):
        from unicorn import UC_HOOK_MEM_WRITE
        state, bank = 0x02001000, 0x02004000
        uc = self.cpu(self.qualified)
        uc.mem_write(state, struct.pack('<h6B',100,0,255,0,0,0,0))
        writes = []
        uc.hook_add(UC_HOOK_MEM_WRITE, lambda u,k,a,w,v,d: writes.append(a), begin=bank,end=bank+0x1FFF)
        self.assertFalse(self.call(uc,wave.OWNER,state,bank,2,count=11000))
        self.assertGreater(max(writes),bank+511)
        # The first sample aliases the descriptor's accumulated phase and amplitude.
        uc = self.cpu(self.qualified)
        values = (0x1234,0,3,6,0,0,0)
        uc.mem_write(state,struct.pack('<h6B',*values))
        self.assertTrue(self.call(uc,wave.OWNER,state,state+4,2))
        self.assertNotEqual(uc.mem_read(state+4,1)[0], self.model(*values)[0])

    def test_altered_store_width_and_lane_on_native_cpu(self):
        from unicorn import UC_HOOK_MEM_WRITE
        state, bank = 0x02001000, 0x02004000
        args = (0x1234,1,1,7,0,1,1)
        _, values = self.model(*args)
        original = struct.pack('<160H', *values)
        for instruction, first_store in ((0x8021,(0,2)), (0x7061,(1,1))):
            altered = bytearray(self.qualified)
            struct.pack_into('<H', altered, 0x40, instruction)
            uc = self.cpu(bytes(altered))
            uc.mem_write(state, struct.pack('<h6B', *args))
            uc.mem_write(bank, bytes([0xA5])*320)
            writes = []
            uc.hook_add(UC_HOOK_MEM_WRITE, lambda u,k,a,w,v,d: writes.append((a-bank,w)),
                        begin=bank, end=bank+319)
            self.assertTrue(self.call(uc,wave.OWNER,state,bank,2))
            self.assertEqual(writes[0],first_store)
            self.assertNotEqual(writes[:2],[(0,1),(1,1)])
            if first_store[0] == 1:
                self.assertNotEqual(bytes(uc.mem_read(bank,320)),original)

    def test_original_constructor_wrappers_bank_and_dma(self):
        from unicorn import UC_HOOK_CODE, UC_HOOK_INTR
        from unicorn.arm_const import UC_ARM_REG_LR, UC_ARM_REG_PC, UC_ARM_REG_R0, UC_ARM_REG_R1, UC_ARM_REG_R2
        obj, destination = 0x02010000, 0x04000010
        for kind,stride in enumerate((2,4,8)):
            with self.subTest(kind=kind):
                uc = self.cpu(self.qualified)
                uc.mem_write(0x03005E78, self.rom[0xA38A2C:0xA38ADC])
                uc.mem_write(0x02009158,b'\xff'*8)
                allocations=[]
                def allocate(u, address, size, data):
                    allocations.append(u.reg_read(UC_ARM_REG_R1))
                    u.mem_write(obj, b'\xa5'*allocations[-1])
                    u.reg_write(UC_ARM_REG_R0,obj)
                    u.reg_write(UC_ARM_REG_PC,u.reg_read(UC_ARM_REG_LR))
                def cpuset(u, irq, data):
                    self.assertEqual(u.mem_read(u.reg_read(UC_ARM_REG_PC)-2,2),b'\x0b\xdf')
                    src,dst,n = [u.reg_read(reg) for reg in (UC_ARM_REG_R0,UC_ARM_REG_R1,UC_ARM_REG_R2)]
                    self.assertEqual(n,stride//2)
                    u.mem_write(dst, bytes(u.mem_read(src,n*2)))
                uc.hook_add(UC_HOOK_CODE,allocate,begin=0x08007138,end=0x08007138)
                uc.hook_add(UC_HOOK_INTR,cpuset)
                self.assertTrue(self.call(uc,0x0800CC8C,kind,7,39,53,0x4567,243,destination))
                word = lambda at: int.from_bytes(uc.mem_read(at,4),'little')
                self.assertEqual(word(0x02009148),obj)
                self.assertEqual(word(obj), (0x0800DDB1,0x0800DDBD,0x0800DDDD)[kind])
                self.assertEqual(word(obj+4),destination)
                lanes=stride//2
                bank_size=(161*stride+3)&~3
                self.assertEqual(allocations,[32+28*lanes+2*bank_size])
                payload=word(obj+20)
                self.assertEqual(payload,obj+32)
                buffers=(word(obj+24),word(obj+28))
                self.assertEqual(buffers,(payload+28*lanes,payload+28*lanes+bank_size))
                for lane in range(lanes):
                    self.assertEqual(bytes(uc.mem_read(payload+lane*28,8)),struct.pack('<h6B',0x4567,0,159,243,53,7,39))
                    uc.mem_write(payload+lane*28+4,bytes([(243+lane)&255]))
                for frame,bank in enumerate(reversed(buffers)):
                    self.assertTrue(self.call(uc,0x0800C64C,obj))
                    self.assertTrue(self.call(uc,0x0800C4B4))
                    rows = bytearray(161*stride)
                    for lane in range(lanes):
                        phase,samples = self.model(0x4567,0,159,(243+lane+7*frame)&255,53,7,39)
                        self.assertEqual(uc.mem_read(payload+lane*28+4,1)[0],phase)
                        for i,v in enumerate(samples+[samples[0]]):
                            struct.pack_into('<H',rows,i*stride+lane*2,v)
                    self.assertEqual(uc.mem_read(bank,len(rows)),rows)
                    self.assertTrue(self.call(uc,0x080008E0))
                    self.assertEqual(struct.unpack('<III',uc.mem_read(0x040000B0,12)),
                                     (bank+stride,destination,0xA2600000|lanes))

    def test_original_elf_relocation_and_destination_encoding(self):
        import argparse
        from copy import deepcopy
        import match
        args = argparse.Namespace(cpp=match.DEFAULT_CPP, cc=match.DEFAULT_CC, flags=match.DEFAULT_FLAGS,
                                  assembler=match.DEFAULT_AS, objcopy=match.DEFAULT_OBJCOPY)
        runner = match.Runner(args.cc, root=str(self.root), timeout=match.SIGNED_REPLAY_TIMEOUT)
        with runner.workspace() as workspace:
            _, _, image = match.compile_object(runner, workspace, args, str(self.root), wave.OWNER, wave.SOURCE)
        wave.object_contract(image, wave.QUALIFIED)
        rel = image['relocations'][0]
        site, info = struct.unpack('<II', image['section_data'][rel])
        for key, value in (('name','func_08007A60'),('bind',2),('type',2),('section',1),('value',1),('size',4)):
            wrong=deepcopy(image)
            wrong['symbol_tables'][image['sections'][rel][6]][info>>8][key]=value
            with self.assertRaises(ValueError):
                wave.object_contract(wrong, wave.QUALIFIED)
        for new_site,new_info in ((site+2,info),(site,info^1)):
            wrong=deepcopy(image)
            wrong['section_data'][rel]=struct.pack('<II',new_site,new_info)
            with self.assertRaises(ValueError):
                wave.object_contract(wrong,wave.QUALIFIED)
        # An alternate byte base R5, or a halfword store, cannot represent the audited sample.
        for replacement in (0x7029,0x8021):
            wrong=bytearray(self.qualified)
            struct.pack_into('<H',wrong,0x40,replacement)
            with self.assertRaises(ValueError):
                wave.check_body(bytes(wrong),wave.QUALIFIED)

    def test_sources_objects_providers_and_replay(self):
        from match_evidence import report_matches
        src=(self.root/wave.SOURCE).read_text()
        header=(self.root/wave.HEADER).read_bytes()
        self.assertIsNotNone(wave.source_offset(src,header))
        for before,after in (('volatile s16 value;', 'volatile u8 value;'),('packed','aligned(2)'),
                             ('(ScanlineValue *)cursor','(ScanlineValue *)(cursor + 1)'),
                             ('row <= effect->last_row','row < effect->last_row'),
                             ('cursor + stride','cursor + 2'),('offset += base','offset -= base')):
            self.assertIn(before,src)
            self.assertIsNone(wave.source_offset(src.replace(before,after),header))
        self.assertIsNone(wave.source_offset(src,header.replace(b'#endif',b'#define cursor hidden\n#endif')))
        for i in (0xC794,0xCCA0,0xCD0C,0xDDB4,0xDDD2,0xDE0A,0x1497F0,0x149808,0xC4FE,
                  0xC580,0x8E0,0x1443FC,0xA38A2C,0x36D470,0x149568):
            rom=bytearray(self.rom);rom[i]^=1
            if i==0xC794:
                with self.assertRaises(ValueError):wave.check_body(bytes(rom[0xC720:0xC802]),wave.QUALIFIED)
            else:
                with self.assertRaises(ValueError):wave.provider(rom)
        wave.provider(self.rom)
        from rompath import rom_path
        self.assertEqual(Path(rom_path(self.root)).read_bytes()[0xC720:0xC802], self.qualified)
        report=(self.root/'docs/match/0800C720.md').read_text()
        self.assertTrue(report_matches(report,str(self.root),wave.OWNER))
        self.assertFalse(report_matches(report.replace('last < 255','last <= 255'),str(self.root),wave.OWNER))
        self.assertFalse(report_matches(report.replace(self.qualified.hex(),self.qualified.hex()+'0000').replace(
            '226 bytes','228 bytes').replace('226/226','228/228'),str(self.root),wave.OWNER))


FIXTURE = Path(__file__).resolve().parent / 'fixtures' / 'scanline_two_waves_0800C804.c'
FIELDS = '<h6B2I4B2I'  # base, first, last, then phase, amplitude, frame step, row step and two tables per wave


@unittest.skipUnless(os.getenv('FFTA_SCANLINE_WAVE_ROOT'), 'requires USA ROM and native agbcc with the reviewed game source')
class NativeTwoWaves(unittest.TestCase):
    """0800C804 from the reviewed source in fixtures/, in a tree of its own with the root's header and mappings"""
    call = NativeWave.call

    @classmethod
    def setUpClass(cls):
        import shutil
        import tempfile
        from rompath import rom_path
        root = Path(os.environ['FFTA_SCANLINE_WAVE_ROOT']).resolve()
        holder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(holder.cleanup)
        cls.root = Path(holder.name).resolve()
        for name in ('config', 'symbols', 'include'):
            shutil.copytree(root / name, cls.root / name)
        (cls.root / 'src').mkdir()
        (cls.root / 'baserom.bin').symlink_to(Path(rom_path(root)).resolve())
        cls.path = cls.root / 'src/0800C804.c'
        shutil.copyfile(FIXTURE, cls.path)
        cls.rom = Path(rom_path(root)).read_bytes()
        cls.writer = wave.WRITERS[wave.TWO_WAVES]
        cls.qualified, cls.stripped = wave.compile_bodies(cls.root, cls.rom, wave.TWO_WAVES)
        cls.sine = struct.unpack_from('<256h', cls.rom, 0x149568)

    def cpu(self, body):
        uc = NativeWave.cpu(self, self.rom[wave.OWNER-wave.BASE:wave.OWNER-wave.BASE+226])
        uc.mem_write(wave.TWO_WAVES, body)
        return uc

    def model(self, base, first, last, waves):
        """each wave is (phase, amplitude, frame step, row step, amplitudes or None, row steps or None)"""
        def sine(phase, amplitude):
            return self.sine[phase & 255] * amplitude >> 8 if amplitude else 0

        one, two = waves
        second = two[1] != 0
        phases = [(one[0] + one[2]) & 255, (two[0] + two[2]) & 255 if second else two[0]]
        at, other = phases[0], phases[1] if second else 0
        samples = []
        for row in range(max(160, first, last+1)):
            value = base
            if first <= row <= last:
                value += sine(at, one[4][row] if one[4] else one[1])
                if second:
                    value += sine(other, two[4][row] if two[4] else two[1])
            samples.append(value & 0xFFFF)
            at += one[5][row] if one[5] and first <= row <= last else one[3]
            other += two[5][row] if two[5] and first <= row <= last else two[3]
        return phases, samples

    def test_model_and_same_byte_accesses(self):
        from random import Random
        from unicorn import UC_HOOK_MEM_READ, UC_HOOK_MEM_WRITE, UC_MEM_READ
        state, bank, tables = 0x02001000, 0x02004000, 0x02002000
        random = Random(0xC804)
        table = [bytes(random.choice((0, random.randrange(1, 256))) for _ in range(256)) for _ in range(4)]
        # Which of the four tables are set, and whether there is a second wave: every combination.
        cases = [(present, second) for present in range(16) for second in (0, 201)]
        rows = ((0, 159), (31, 140), (159, 159), (160, 159), (0, 160), (254, 254), (0, 254), (10, 4))
        for body in (self.qualified, self.stripped):
            for number, (present, second) in enumerate(cases):
                first, last = rows[number % 7 if number < 28 else 7]
                stride, lane = ((2, 0), (4, 2), (8, 6), (8, 0))[number % 4]
                with self.subTest(present=present, second=second, first=first, last=last, qual=body == self.qualified):
                    uc = self.cpu(body)
                    for i, data in enumerate(table):
                        uc.mem_write(tables + 256*i, data)
                    at = [tables + 256*i if present >> i & 1 else 0 for i in range(4)]
                    seen = [table[i] if present >> i & 1 else None for i in range(4)]
                    base = random.randrange(-0x8000, 0x8000)
                    one = (253, (0, 250)[number % 3 > 0], 7, 193)
                    two = (random.randrange(256), second, 11, 77)
                    uc.mem_write(state, struct.pack(FIELDS, base, first, last, *one, *at[:2], *two, *at[2:]))
                    phases, samples = self.model(base, first, last, ((*one, *seen[:2]), (*two, *seen[2:])))
                    expected = bytearray([0xA5])*(len(samples)*stride+16)
                    uc.mem_write(bank, bytes(expected))
                    accesses, others = [], []
                    uc.hook_add(UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE,
                                lambda u, kind, a, w, v, d: accesses.append((a-bank, w, kind == UC_MEM_READ)),
                                begin=bank, end=bank+len(expected)-1)
                    uc.hook_add(UC_HOOK_MEM_WRITE, lambda u, kind, a, w, v, d: others.append((a-state, w)),
                                begin=0x02000000, end=bank-1)
                    self.assertTrue(self.call(uc, wave.TWO_WAVES, state, bank+lane, stride))
                    sequence = []
                    for i, value in enumerate(samples):
                        pos = lane+stride*i
                        struct.pack_into('<H', expected, pos, value)
                        for byte in (pos, pos+1):
                            if body == self.qualified:
                                sequence.append((byte, 1, True))
                            sequence.append((byte, 1, False))
                    self.assertEqual(bytes(uc.mem_read(bank, len(expected))), expected)
                    self.assertEqual([uc.mem_read(state+4, 1)[0], uc.mem_read(state+16, 1)[0]], phases)
                    self.assertEqual(accesses, sequence)
                    # Outside the bank only the two phases are written.
                    self.assertEqual(others, [(4, 1), (16, 1)] if second else [(4, 1)])

    def test_last_row_255_never_ends(self):
        uc = self.cpu(self.qualified)
        uc.mem_write(0x02001000, struct.pack(FIELDS, 100, 0, 255, *(0,)*12))
        self.assertFalse(self.call(uc, wave.TWO_WAVES, 0x02001000, 0x02004000, 2, count=20000))

    def test_original_constructor_wrappers_bank_and_dma(self):
        from unicorn import UC_HOOK_CODE, UC_HOOK_INTR
        from unicorn.arm_const import UC_ARM_REG_LR, UC_ARM_REG_PC, UC_ARM_REG_R0, UC_ARM_REG_R1, UC_ARM_REG_R2
        obj, destination = 0x02010000, 0x04000010
        for kind, stride in enumerate((2, 4, 8)):
            with self.subTest(kind=kind):
                uc = self.cpu(self.qualified)
                uc.mem_write(0x03005E78, self.rom[0xA38A2C:0xA38ADC])
                uc.mem_write(0x02009158, b'\xff'*8)
                allocations = []

                def allocate(u, address, size, data):
                    allocations.append(u.reg_read(UC_ARM_REG_R1))
                    u.mem_write(obj, b'\xa5'*allocations[-1])
                    u.reg_write(UC_ARM_REG_R0, obj)
                    u.reg_write(UC_ARM_REG_PC, u.reg_read(UC_ARM_REG_LR))

                def cpuset(u, irq, data):
                    self.assertEqual(u.mem_read(u.reg_read(UC_ARM_REG_PC)-2, 2), b'\x0b\xdf')
                    src, dst, n = [u.reg_read(reg) for reg in (UC_ARM_REG_R0, UC_ARM_REG_R1, UC_ARM_REG_R2)]
                    self.assertEqual(n, stride//2)
                    u.mem_write(dst, bytes(u.mem_read(src, n*2)))
                uc.hook_add(UC_HOOK_CODE, allocate, begin=0x08007138, end=0x08007138)
                uc.hook_add(UC_HOOK_INTR, cpuset)
                self.assertTrue(self.call(uc, 0x0800CC8C, 0x80 | kind, 7, 39, 53, 0x4567, 243, destination))
                def word(at): return int.from_bytes(uc.mem_read(at, 4), 'little')
                self.assertEqual(word(obj), (0x0800DE15, 0x0800DE21, 0x0800DE41)[kind])
                lanes = stride//2
                bank_size = (161*stride+3) & ~3
                self.assertEqual(allocations, [32+28*lanes+2*bank_size])
                payload = word(obj+20)
                buffers = (word(obj+24), word(obj+28))
                self.assertEqual((payload, *buffers), (obj+32, obj+32+28*lanes, obj+32+28*lanes+bank_size))
                for lane in range(lanes):
                    # The cleared rest of the descriptor: no second wave and no tables.
                    self.assertEqual(bytes(uc.mem_read(payload+lane*28, 28)),
                                     struct.pack(FIELDS, 0x4567, 0, 159, 243, 53, 7, 39, *(0,)*8))
                    uc.mem_write(payload+lane*28+4, bytes([(243+lane) & 255]))
                    # The setter 0800D884: row step, frame step, amplitude and phase of the second wave.
                    self.assertTrue(self.call(uc, 0x0800D884, obj, kind, lane, 5, 9, 90+lane, 17))
                    self.assertEqual(bytes(uc.mem_read(payload+lane*28+16, 4)), bytes([17, 90+lane, 5, 9]))
                for frame, bank in enumerate(reversed(buffers)):
                    self.assertTrue(self.call(uc, 0x0800C64C, obj))
                    self.assertTrue(self.call(uc, 0x0800C4B4))
                    rows = bytearray(161*stride)
                    for lane in range(lanes):
                        phases, samples = self.model(0x4567, 0, 159, (
                            ((243+lane+7*frame) & 255, 53, 7, 39, None, None),
                            ((17+5*frame) & 255, 90+lane, 5, 9, None, None)))
                        self.assertEqual([uc.mem_read(payload+lane*28+i, 1)[0] for i in (4, 16)], phases)
                        for i, v in enumerate(samples+[samples[0]]):
                            struct.pack_into('<H', rows, i*stride+lane*2, v)
                    self.assertEqual(uc.mem_read(bank, len(rows)), rows)
                    self.assertTrue(self.call(uc, 0x080008E0))
                    self.assertEqual(struct.unpack('<III', uc.mem_read(0x040000B0, 12)),
                                     (bank+stride, destination, 0xA2600000 | lanes))

    def test_objects_and_bodies(self):
        import argparse
        from copy import deepcopy
        import match
        args = argparse.Namespace(cpp=match.DEFAULT_CPP, cc=match.DEFAULT_CC, flags=match.DEFAULT_FLAGS,
                                  assembler=match.DEFAULT_AS, objcopy=match.DEFAULT_OBJCOPY)
        runner = match.Runner(args.cc, root=str(self.root), timeout=match.SIGNED_REPLAY_TIMEOUT)
        shape = self.writer.qualified
        with runner.workspace() as workspace:
            _, _, image = match.compile_object(runner, workspace, args, str(self.root), wave.TWO_WAVES,
                                               'src/0800C804.c')
        wave.object_contract(image, shape)
        with self.assertRaisesRegex(ValueError, 'expected one complete function'):
            wave.object_contract(image, self.writer.stripped)
        rel = image['relocations'][0]
        table = image['symbol_tables'][image['sections'][rel][6]]
        entries = list(struct.iter_unpack('<II', image['section_data'][rel]))
        self.assertEqual(len(entries), 4)
        # Every one of the four entries is checked, not only the first.
        spare = next(i for i, symbol in enumerate(table) if symbol['name'] != 'func_08007A4C')
        for number, (site, info) in enumerate(entries):
            for entry in ((site+2, info), (site, info ^ 1), (site, spare << 8 | info & 255)):
                wrong = deepcopy(image)
                wrong['section_data'][rel] = b''.join(
                    struct.pack('<II', *(entry if i == number else old)) for i, old in enumerate(entries))
                with self.subTest(number=number, entry=entry), self.assertRaises(ValueError):
                    wave.object_contract(wrong, shape)
        for body, own in ((self.qualified, shape), (self.stripped, self.writer.stripped)):
            wave.check_body(body, own)
            # A store through another base, at another byte or of a halfword is not the audited sample.
            for site in own.sites:
                for flip in (0x0008, 0x0040, 0x1000):
                    wrong = bytearray(body)
                    struct.pack_into('<H', wrong, site, struct.unpack_from('<H', body, site)[0] ^ flip)
                    digest = wave.sha256(wrong).hexdigest()
                    with self.subTest(site=hex(site), flip=flip):
                        with self.assertRaisesRegex(ValueError, 'changed complete compiled writer'):
                            wave.check_body(bytes(wrong), own)
                        with self.assertRaisesRegex(ValueError, 'changed sample width or row alias'):
                            wave.check_body(bytes(wrong), own._replace(digest=digest))
        # The same accesses one instruction later are other sites.
        first = shape.sites[0]
        moved = self.qualified[:first] + bytes.fromhex('c046') + self.qualified[first:-2]
        with self.assertRaisesRegex(ValueError, 'changed sample width or row alias'):
            wave.check_body(moved, shape._replace(digest=wave.sha256(moved).hexdigest()))
        # The two writers' evidence is not interchangeable.
        with self.assertRaises(ValueError):
            wave.check_body(self.qualified, wave.QUALIFIED)

    def test_each_part_of_the_object_contract(self):
        import argparse
        from copy import deepcopy
        import match
        args = argparse.Namespace(cpp=match.DEFAULT_CPP, cc=match.DEFAULT_CC, flags=match.DEFAULT_FLAGS,
                                  assembler=match.DEFAULT_AS, objcopy=match.DEFAULT_OBJCOPY)
        runner = match.Runner(args.cc, root=str(self.root), timeout=match.SIGNED_REPLAY_TIMEOUT)
        shape = self.writer.qualified
        with runner.workspace() as workspace:
            _, _, image = match.compile_object(runner, workspace, args, str(self.root), wave.TWO_WAVES,
                                               'src/0800C804.c')
        rel = image['relocations'][0]
        entries = image['section_data'][rel]

        def refuses(message, change):
            wrong = deepcopy(image)
            change(wrong)
            with self.assertRaisesRegex(ValueError, message):
                wave.object_contract(wrong, shape)

        def function(wrong):
            return next(symbol for table in wrong['symbol_tables'].values() for symbol in table
                        if symbol['name'] == 'func_0800C804')
        whole = 'expected one complete function and its alignment'
        refuses(whole, lambda wrong: function(wrong).update(size=shape.size-2))
        refuses(whole, lambda wrong: wrong.update(text=wrong['text'] + bytes.fromhex('c046')))
        # Four valid calls, but in another order or with one of them listed twice.
        sites = 'changed sine call sites'
        refuses(sites, lambda wrong: wrong['section_data'].__setitem__(rel, entries[8:16] + entries[:8] + entries[16:]))
        refuses(sites, lambda wrong: wrong['section_data'].__setitem__(rel, entries[:8]*2 + entries[16:]))

        def longer(wrong):
            section = list(wrong['sections'][rel])
            section[5] += 8
            wrong['sections'][rel] = tuple(section)
        refuses('expected only the original .rel.text entries', longer)

    def test_the_linked_body_is_the_rom_s_and_calls_only_the_sine_lookup(self):
        from unittest import mock
        import match
        rom = bytearray(self.rom)
        rom[wave.TWO_WAVES-wave.BASE+0x20] ^= 1
        with self.assertRaisesRegex(ValueError, 'linked writer differs from original'):
            wave.compile_bodies(self.root, bytes(rom), wave.TWO_WAVES)
        linked = match.link_calls
        for change in (lambda calls: {**calls, min(calls): 0x08007A60}, lambda calls: dict(list(calls.items())[1:])):
            def altered(*args, **kwargs):
                body, calls, data = linked(*args, **kwargs)
                return body, change(calls), data
            with mock.patch.object(match, 'link_calls', altered), \
                    self.assertRaisesRegex(ValueError, 'unexpected relocations or sine call'):
                wave.compile_bodies(self.root, self.rom, wave.TWO_WAVES)

    def test_the_rom_and_the_includes_behind_the_qualifier(self):
        import shutil
        from unittest import mock
        import plausible
        import rompath
        src = self.path.read_text()
        closure = plausible.include_closure(self.root, self.path)

        def offsets(closure=closure):
            return wave.qualifier_offsets(src, self.root, self.root, closure, wave.TWO_WAVES)
        self.assertEqual(len(offsets()), 1)
        self.assertEqual(offsets((closure[0] | {'include/other.h'}, [])), set())
        self.assertEqual(offsets((closure[0], ['include/missing.h'])), set())
        report = '\n'.join((f'* verification: `{self.writer.verification}`', '* ROM bytes: `{0}` (480 bytes)',
                            '* compiled : `{0}`', '**MATCH - byte identical** - 480/480 bytes'))
        self.assertTrue(wave.report_body(report.format(self.qualified.hex()), self.root, wave.TWO_WAVES))
        changed = self.root / 'changed.bin'
        self.addCleanup(changed.unlink)
        for at, message in ((0xDE28, 'changed original provider at 0800DE14'),
                            (0xCD0C, 'changed original provider at 0800CC8C'),
                            (0xC824, 'changed original scanline writer')):
            rom = bytearray(self.rom)
            rom[at] ^= 1
            changed.write_bytes(rom)
            with self.subTest(at=hex(at)), mock.patch.object(rompath, 'rom_path', lambda *_, **__: str(changed)):
                with self.assertRaisesRegex(ValueError, message):
                    offsets()
                if at == 0xC824:
                    # A report that agrees with a changed ROM is still not the pinned writer's.
                    body = bytes(rom[0xC804:0xC9E4]).hex()
                    self.assertFalse(wave.report_body(report.format(body), self.root, wave.TWO_WAVES))

    def test_source_providers_and_record(self):
        import plausible
        src = self.path.read_text()
        header = (self.root/wave.HEADER).read_bytes()
        offset = wave.source_offset(src, header, wave.TWO_WAVES)
        self.assertEqual(src[offset:offset+8], 'volatile')
        self.assertIsNone(wave.source_offset(src, header))
        for before, after in (('volatile s16 value;', 'volatile u8 value;'), ('packed', 'aligned(2)'),
                              ('row <= effect->last_row', 'row < effect->last_row'),
                              ('offset += offset2', 'offset -= offset2'),
                              ('second.amplitudes[row]) >> 8', 'first.amplitudes[row]) >> 8')):
            self.assertIn(before, src)
            self.assertIsNone(wave.source_offset(src.replace(before, after), header, wave.TWO_WAVES))
        self.assertIsNone(wave.source_offset(src, header.replace(b'#endif', b'#define cursor hidden\n#endif'),
                                             wave.TWO_WAVES))
        # The header may declare a type of its own, but none the source declares.
        for name, taken in (('Other', False), ('Wave', True), ('ScanlineEffect', True), ('ScanlineValue', True)):
            other = header.replace(b'#endif', b'typedef struct { u8 phase; } %s;\n#endif' % name.encode())
            self.assertEqual(wave.source_offset(src, other, wave.TWO_WAVES), None if taken else offset)
        closure = plausible.include_closure(self.root, self.path)
        self.assertEqual(wave.qualifier_offsets(src, self.root, self.root, closure, wave.TWO_WAVES), {offset})
        self.assertEqual(wave.qualifier_offsets(src, self.root, self.root, closure), set())
        wave.writer_provider(self.rom, wave.TWO_WAVES)
        # The constructor, a wrapper of each row width, and the callback table's second row.
        for i in (0xCD0C, 0xDE16, 0xDE28, 0xDE36, 0xDE4C, 0xDE60, 0x1497F4, 0x1497F8, 0x1497FC, 0xC4FE):
            rom = bytearray(self.rom)
            rom[i] ^= 1
            with self.subTest(at=hex(i)), self.assertRaises(ValueError):
                wave.writer_provider(rom, wave.TWO_WAVES)
        line = wave.record(self.root, wave.TWO_WAVES)
        self.assertIn(f'original/stripped `{self.writer.qualified.digest}/{self.writer.stripped.digest}`', line)
        self.assertIn('bank 1 and kind 0..2', line)
        self.assertIn("each wave's amplitude and step tables null, as the installed clear leaves them, or readable", line)

    def test_report_of_the_program(self):
        """match.py as a program writes a report that names the evidence, and report_matches replays it"""
        import subprocess
        from match_evidence import report_matches
        tools = Path(wave.__file__).resolve().parent
        done = subprocess.run([sys.executable, str(tools/'match.py'), '--root', str(self.root), '0x0800C804'],
                              capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stdout[-2000:] + done.stderr[-2000:])
        report = (self.root/'docs/match/0800C804.md').read_text()
        self.assertEqual(report.splitlines().count(wave.record(self.root, wave.TWO_WAVES)), 1)
        self.assertTrue(report_matches(report, str(self.root), wave.TWO_WAVES))
        self.assertFalse(report_matches(report.replace('bank 1 and', 'bank 0 and'), str(self.root), wave.TWO_WAVES))
        # The replay asks for this writer's body: with that check refusing, so does the report.
        from unittest import mock
        with mock.patch.object(wave, 'report_body', return_value=False) as asked:
            self.assertFalse(report_matches(report, str(self.root), wave.TWO_WAVES))
        self.assertEqual(asked.call_args.args[2], wave.TWO_WAVES)
        self.assertTrue(wave.report_body(report, self.root, wave.TWO_WAVES))
        self.assertFalse(wave.report_body(report, self.root))
        for before, after in (('480/480', '478/478'), ('frame-buffer-calls-v2', 'frame-calls-v1'),
                              ('* compiled : `', '* compiled : `00')):
            self.assertIn(before, report)
            self.assertFalse(wave.report_body(report.replace(before, after), self.root, wave.TWO_WAVES))


if __name__ == '__main__':
    unittest.main()
