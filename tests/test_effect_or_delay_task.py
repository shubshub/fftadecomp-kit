"""Both original task constructors at one call, including their zero-phase callbacks."""
import copy
from hashlib import sha256
import os
from pathlib import Path
import struct
import sys
from types import SimpleNamespace
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'tools'))
import effect_or_delay_task as choice
import match


PLAIN, OVERRIDES = 0x080DCFE4, 0x080DD09C
R1, R2, R3, R6 = (match.ARM_REG_R0+n for n in (1, 2, 3, 6))


class FrameTests(unittest.TestCase):
    # address: (scheduler BL, frame words, saved words, registers the effect arm leaves in the frame)
    FRAMES = {PLAIN: (0x080DD082, 20, 7, {}), OVERRIDES: (0x080DD18C, 23, 8, {R6: 0})}

    def test_every_owner_has_a_frame_case(self):
        self.assertEqual(set(choice.OWNERS), set(self.FRAMES))

    def test_each_call_keeps_its_own_descriptor_payload_and_size(self):
        for owner, (site, words, saved, kept) in self.FRAMES.items():
            base = -4*(words+saved)
            stack = [(False, False, True)] * words + [(False, True, False)] * saved
            proof = SimpleNamespace(observations={}, access=match.BufferCallProof.access, root=(owner, b''))
            for desc, payload, size in [(12, 0, 56), (40, 68, 12)]:
                held = {reg: base+at for reg, at in kept.items()} if size == 56 else {}
                args = [{R2: base+desc, **held}, stack, {base+desc+4: base+payload}, {R1: size}, site]
                choice.check_call(proof, *args)
                other = {} if held else {R6: base}
                changes = [(0, {R2: base+desc, **held, R3: base+payload}), (0, {R2: base+desc+4, **held}),
                           (0, {R2: base+desc, **other}), (0, {R2: base+desc, R6: base+4}),
                           (1, stack[:-1]), (1, stack[1:]), (1, stack[:words-1]+stack[words:words+1]+stack[words:]),
                           (2, {base+desc+4: base+12}), (2, {base+desc+4: base+80}), (2, {base+desc+8: base+payload}),
                           (3, {R1: 12 if size == 56 else 56}), (3, {}), (4, site+2)]
                for index, value in changes:
                    changed = list(args)
                    changed[index] = value
                    with self.subTest(owner=hex(owner), desc=desc, index=index, value=value), \
                            self.assertRaises(ValueError):
                        choice.check_call(proof, *changed)
            arms = proof.observations[site]
            self.assertEqual(set(arms), {choice.EFFECT, choice.DELAY})
            self.assertEqual(arms[choice.EFFECT].get('kept_frame_registers'), [['R6', 0]] if kept else None)
            self.assertNotIn('kept_frame_registers', arms[choice.DELAY])
            # The same arguments under the other owner's entry have the wrong site and frame.
            proof.root = (PLAIN if owner == OVERRIDES else OVERRIDES, b'')
            with self.subTest(owner=hex(owner), entry='other'), self.assertRaises(ValueError):
                choice.check_call(proof, *args)

    def test_manifest_needs_both_arms_of_its_own_owner(self):
        for owner, (site, *_) in self.FRAMES.items():
            arms = {choice.EFFECT: 'effect', choice.DELAY: 'delay'}
            proof = SimpleNamespace(root=(owner, b''), observations={site: arms}, runtime_dependencies=[],
                                    environment={}, effect_or_delay={})
            self.assertEqual(choice.manifest(proof)['observations'], [dict(site=site, arms=['effect', 'delay'])])
            for bad in ({}, {site: {choice.EFFECT: 'effect'}}, {site: {choice.DELAY: 'delay'}},
                        {site: arms, site+4: arms}, {site+4: arms}):
                proof.observations = bad
                with self.subTest(owner=hex(owner), observations=bad), self.assertRaises(ValueError):
                    choice.manifest(proof)


@unittest.skipUnless(os.environ.get('FFTA_EFFECT_OR_DELAY_ROOT'), 'requires reviewed source and original USA ROM')
class NativeTests(unittest.TestCase):
    SIZES = {PLAIN: 184, OVERRIDES: 270}

    @classmethod
    def setUpClass(cls):
        from inert_spin_profile import index_snapshot
        from rompath import rom_path
        cls.root = Path(os.environ['FFTA_EFFECT_OR_DELAY_ROOT']).resolve()
        cls.rom = Path(rom_path(str(cls.root))).read_bytes()
        cls.mapping,cls.index,cls.objects = match.mapping_snapshot(cls.root),index_snapshot(cls.root),match.data_snapshot(cls.root)

    def verify(self, address, rom=None, bindings=None, selector=None):
        import owner_admission_profile as owner
        import conditional_local_buffer_profile as local
        rom, off = self.rom if rom is None else rom, address-match.ROM_BASE
        return owner.verify(rom[off:off+self.SIZES[address]], address, rom, self.mapping, self.index,
                            self.objects, selector=selector or local.SCHEDULER_PAYLOAD,
                            bindings=choice.bindings(address) if bindings is None else bindings)

    def changed(self, edits):
        data = bytearray(self.rom)
        for site, value in edits.items():
            data[site-match.ROM_BASE:site-match.ROM_BASE+2] = struct.pack('<H', value)
        return bytes(data)

    def test_native_linked_report_and_mutations(self):
        import match_evidence
        for address in choice.OWNERS:
            report = (self.root/f'docs/match/{address:08X}.md').read_text()
            self.assertTrue(match_evidence.report_matches(report, str(self.root), address))
            edits = [('"initialized_parameter_bytes":10', '"initialized_parameter_bytes":12'),
                     ('"destination_payload_interval":[16,36]', '"destination_payload_interval":[16,37]'),
                     ('"private_pointer_retained":false', '"private_pointer_retained":true')]
            if address == OVERRIDES:
                last = f'[{0x080DD13A},{0x080DD13E},'
                edits += [(last+'7]', last+'8]'), ('[["R6",0]]', '[["R6",4]]')]
            for old, new in edits:
                changed = report.replace(old, new)
                with self.subTest(owner=hex(address), new=new):
                    self.assertNotEqual(changed, report)
                    self.assertFalse(match_evidence.report_matches(changed, str(self.root), address))

    def test_records_state_the_conditional_bytes_and_the_kept_register(self):
        for address in choice.OWNERS:
            proof = next(part for part in self.verify(address) if type(part) is dict and 'proof' in part)['proof']
            record = proof['buffers']['conditional_local_calls']
            arms = {arm['callback']: arm for arm in record['observations'][0]['arms']}
            rows = [[0x080DD11E, 0x080DD122, 5], [0x080DD12C, 0x080DD130, 6], [0x080DD13A, 0x080DD13E, 7]]
            with self.subTest(owner=hex(address)):
                self.assertEqual(record['effect_or_delay'].get('conditional_parameter_bytes'),
                                 rows if address == OVERRIDES else None)
                self.assertEqual(arms[choice.EFFECT].get('kept_frame_registers'),
                                 [['R6', 0]] if address == OVERRIDES else None)
                self.assertEqual({cb: arm['initialized_parameter_bytes'] for cb, arm in arms.items()},
                                 {choice.EFFECT: 12, choice.DELAY: 10})

    def test_changed_original_callbacks_copier_join_and_bindings(self):
        own = {PLAIN: (0x080DD024, 0x080DD048, 0x080DD050, 0x080DD078, 0x080DD07A, 0x080DD088),
               OVERRIDES: (0x080DD09C, 0x080DD0F8, 0x080DD11E, 0x080DD122, 0x080DD130, 0x080DD13E,
                           0x080DD150, 0x080DD15C, 0x080DD182, 0x080DD184, 0x080DD194, 0x080DD1A8)}
        for address, sites in own.items():
            self.verify(address)
            for site in (*sites, 0x080DC58C, 0x080DC5A8, 0x080DC5AC, 0x080DC5B4, 0x080DCB04, 0x080DCB10,
                         0x08005A02, 0x08142250, 0x0836D4BC, 0x08A38A9C):
                data = bytearray(self.rom)
                data[site-match.ROM_BASE] ^= 2
                with self.subTest(owner=hex(address), site=hex(site)), self.assertRaises(ValueError):
                    self.verify(address, bytes(data))
            exact = 'requires its exact callback and scheduler relocations'
            for key, index, pos, value, message in [
                    ('calls', 0, 0, 156, 'do not cover every exact reached external call'),
                    ('functions', 0, 1, 'func_080DCAD4', exact), ('functions', 1, 0, 160, exact)]:
                bindings = copy.deepcopy(choice.bindings(address))
                bindings[key][index][pos] = value
                with self.subTest(owner=hex(address), bindings=bindings), self.assertRaisesRegex(ValueError, message):
                    self.verify(address, bindings=bindings)
            other, own_bindings = PLAIN if address == OVERRIDES else OVERRIDES, choice.bindings(address)
            with self.subTest(owner=hex(address), entry='other'), \
                    mock.patch.dict(choice.OWNERS, {address: choice.OWNERS[other]}), \
                    self.assertRaisesRegex(ValueError, 'complete original effect or delay task starter'):
                self.verify(address, bindings=own_bindings)

    def refuse(self, address, message, edits=None, **entry):
        """Verify with the entry changed; new owner bytes are pinned first, so the digest is not what refuses."""
        rom, bindings = self.changed(edits or {}), choice.bindings(address)
        off = address-match.ROM_BASE
        entry.setdefault('sha256', sha256(rom[off:off+self.SIZES[address]]).hexdigest())
        with self.subTest(owner=hex(address), edits=edits, entry=entry), \
                mock.patch.dict(choice.OWNERS, {address: choice.OWNERS[address]._replace(**entry)}), \
                self.assertRaisesRegex(ValueError, message):
            self.verify(address, rom, bindings)

    def test_each_reviewed_fact_refuses_on_its_own(self):
        fragment, stores = 'instruction or operand differs at fragment', 'stores outside its reviewed sites'
        identity = 'expected complete original effect or delay task starter'
        for address, entry in choice.OWNERS.items():
            self.refuse(address, identity, sha256='0'*64)
            self.refuse(address, identity, instructions=entry.instructions+1)
            self.refuse(address, identity, bytes=entry.bytes+2)
            self.refuse(address, identity, create=entry.create+2)
            self.refuse(address, 'unexpected task start join or return', exit=entry.exit-2)
            self.refuse(address, 'unexpected task start join or return', joined=entry.joined[:1])
            self.refuse(address, 'changed typed callback literals', literals=tuple(
                (at, target) for (at, _), (_, target) in zip(entry.literals, entry.literals[::-1])))
            self.refuse(address, stores, stores=entry.stores[1:])
            self.refuse(address, 'unexpected local frame or saved words', locals=entry.locals-1, saved=entry.saved+1)
            self.refuse(address, 'unexpected local frame or saved words', saved=entry.saved+1)
            self.refuse(address, 'only R6 may hold', kept=((match.ARM_REG_R0+5, 0),))
        # STRB R1, [R0, #4] at 0x080DD102 aimed at parameter byte 8, then the byte an override writes.
        self.refuse(OVERRIDES, fragment, {0x080DD102: 0x7201})
        for site, value in ((0x080DD122, 0x7202), (0x080DD130, 0x7146), (0x080DD13E, 0x7182)):
            self.refuse(OVERRIDES, fragment, {site: value})
        # CMP R4, #0 becomes STRB R4, [R0]: a store no fragment covers.
        self.refuse(OVERRIDES, stores, {0x080DD0F0: 0x7004})
        # MOV R0, SP before the last override becomes STRB R2, [R0, #6]: a fourth conditional store.
        self.refuse(OVERRIDES, fragment, {0x080DD13C: 0x7182})
        # A frame one word larger, with its release changed to match.
        self.refuse(OVERRIDES, 'unexpected local frame or saved words', {0x080DD0A6: 0xB098, 0x080DD19A: 0xB018})
        # Rows that do not describe the code.
        rows = choice.OWNERS[OVERRIDES].overrides
        for row in ((0x080DD11E, 0x080DD122, 6), (0x080DD11E, 0x080DD120, 5), (0x080DD11E, 0x080DD130, 5),
                    (0x080DD0F2, 0x080DD122, 5)):
            self.refuse(OVERRIDES, 'changed conditional parameter byte', overrides=(row, *rows[1:]))
        # STRB R2, [R0, #5] becomes LDRB: a row must name a store even where no fragment or store list does.
        self.refuse(OVERRIDES, 'changed conditional parameter byte', {0x080DD122: 0x7942}, fragments=(),
                    stores=tuple(site for site in choice.OWNERS[OVERRIDES].stores if site != 0x080DD122))

    def test_other_scheduler_selectors_keep_refusing_both_starters(self):
        import conditional_local_buffer_profile as local
        for address in choice.OWNERS:
            for selector in (local.SCHEDULER, local.SCHEDULER_BRANCH, local.SCHEDULER_PAYLOAD8):
                with self.subTest(owner=hex(address), selector=selector), self.assertRaises(ValueError):
                    self.verify(address, selector=selector)

    def run_game(self, owner, flag, record, amount, parent, overrides=(0xFFFF,)*3, allocation=None):
        """Run a starter's ROM code; return R0, the call log, the task and who reads the R6 the wrapper pushed."""
        from unicorn import Uc,UC_ARCH_ARM,UC_MODE_THUMB,UC_HOOK_CODE,UC_HOOK_MEM_READ
        import unicorn.arm_const as r
        from scheduler_zero_descriptor import IMAGE,DESTINATION
        uc=Uc(UC_ARCH_ARM,UC_MODE_THUMB)
        uc.mem_map(0x08000000,len(self.rom));uc.mem_write(0x08000000,self.rom)
        uc.mem_map(0x02000000,0x40000);uc.mem_map(0x03000000,0x8000)
        uc.mem_write(DESTINATION,self.rom[IMAGE-match.ROM_BASE:IMAGE-match.ROM_BASE+176])
        entry_sp=0x03007300
        target=0x02006000 if allocation is None else allocation
        actor,manager,object_value=0x02004000,0x02005000,0x02014000
        done=0x080000D0
        put=lambda p,v:uc.mem_write(p,struct.pack('<I',v))
        word=lambda p:struct.unpack('<I',uc.mem_read(p,4))[0]
        put(actor,object_value);put(actor+12,flag<<7);put(0x02008FF0,manager)
        delay,flags=0x21,0x92
        arguments=([delay,flags] if owner==PLAIN else [*overrides,delay,flags])+[parent,amount&0xffffffff]
        for at,value in enumerate(arguments[1:]):
            put(entry_sp+4*at,value)
        if record:
            uc.mem_write(record,bytes(range(1,21)))
        for register,value in [(r.UC_ARM_REG_R0,actor),(r.UC_ARM_REG_R1,record),(r.UC_ARM_REG_R2,7),
                               (r.UC_ARM_REG_R3,arguments[0]),(r.UC_ARM_REG_SP,entry_sp),(r.UC_ARM_REG_LR,done|1)]:
            uc.reg_write(register,value)
        records,held,readers=[],[],set()
        def hook(u,pc,size,context):
            if pc==0x08007138:
                count=u.reg_read(r.UC_ARM_REG_R1)
                records.append(('allocate',count))
                u.reg_write(r.UC_ARM_REG_R0,target)
                u.reg_write(r.UC_ARM_REG_PC,u.reg_read(r.UC_ARM_REG_LR))
            elif pc in (choice.EFFECT,choice.DELAY):
                desc=u.reg_read(r.UC_ARM_REG_R1); payload=u.reg_read(r.UC_ARM_REG_R2)
                records.append(('phase',pc,word(desc)&0xffff,word(desc+4),payload))
            elif pc==0x03005EE8:
                records.append(('copy20',u.reg_read(r.UC_ARM_REG_R0),u.reg_read(r.UC_ARM_REG_R1),u.reg_read(r.UC_ARM_REG_R2)))
            elif pc==0x08005B6C:
                held.append((u.reg_read(r.UC_ARM_REG_R6),u.reg_read(r.UC_ARM_REG_SP)-8))
        def read(u,access,at,size,value,context):
            if held and at<=held[0][1]+3 and at+size>held[0][1]:
                readers.add(u.reg_read(r.UC_ARM_REG_PC))
        uc.hook_add(UC_HOOK_CODE,hook);uc.hook_add(UC_HOOK_MEM_READ,read)
        uc.emu_start(owner|1,done,count=2000)
        self.assertEqual(uc.reg_read(r.UC_ARM_REG_PC),done)
        self.assertEqual(uc.reg_read(r.UC_ARM_REG_SP),entry_sp)
        return uc.reg_read(r.UC_ARM_REG_R0),records,bytes(uc.mem_read(target,80)),(held,readers)

    def test_machine_runs_both_callbacks_and_both_early_returns(self):
        target, record, sp = 0x02006000, 0x0200C000, 0x03007300
        for owner,frame in ((PLAIN,108),(OVERRIDES,124)):
            for parent in (0,0x02007000):
                result,log,mem,(held,readers)=self.run_game(owner,1,record,40,parent)
                self.assertEqual(result,target)
                self.assertEqual(log,[('allocate',84),('phase',choice.EFFECT,0,sp-frame,target+24),
                                      ('copy20',target+40,record,20)])
                self.assertEqual(mem[40:60],bytes(range(1,21)))
                self.assertEqual(mem[26:34],b'\x21\x00\x92\x00\x07\x06\x04\x06')
                self.assertEqual(struct.unpack_from('<I',mem,36)[0],0x02004000)
                # Only 080DD09C calls with R6 at its parameter block; only the wrapper's own pop reads it back.
                self.assertEqual(held[0][0]==sp-frame,owner==OVERRIDES)
                self.assertEqual(readers,{0x08005B9E})
                result,log,mem,_=self.run_game(owner,0,0,31,parent)
                self.assertEqual(result,target)
                self.assertEqual(log,[('allocate',40),('phase',choice.DELAY,0,sp-frame+68,target+24)])
                self.assertEqual(mem[24:36],struct.pack('<IBBHHH',0x02014000,21,30,0,31,0x92))
                for flag,record_value,value in ((1,0,30),(0,0,-1)):
                    result,log,*_=self.run_game(owner,flag,record_value,value,parent)
                    self.assertEqual((result,log),(0,[]))
            # The real zero helper overwrites an aliased external record before
            # the copy. This is a genuine counterexample to dropping separation.
            _,_,mem,_=self.run_game(owner,1,target+40,40,0)
            self.assertEqual(mem[40:60],bytes(20))

    def test_machine_applies_each_override_to_its_own_byte(self):
        # The low halfword decides: -1 keeps the default, and any other value stores its low byte.
        for overrides,expected in (((0x11,0xFFFF,0xFFFF),(0x11,4,6)),((0xFFFF,0x22,0xFFFF),(6,0x22,6)),
                                   ((0xFFFF,0xFFFF,0x33),(6,4,0x33)),((0x1FF,0,0x7FFF),(0xFF,0,0xFF)),
                                   ((0x1234FFFF,0x12340044,0xFFFFFFFF),(6,0x44,6))):
            _,log,mem,_=self.run_game(OVERRIDES,1,0x0200C000,40,0,overrides)
            with self.subTest(overrides=overrides):
                self.assertEqual(tuple(mem[31:34]),expected)
                self.assertEqual((mem[30],mem[26:30]),(7,b'\x21\x00\x92\x00'))
                self.assertEqual([row[0] for row in log],['allocate','phase','copy20'])

if __name__=='__main__':
    unittest.main()
