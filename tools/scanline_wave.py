"""Validate the original scanline waves' packed DMA samples and bank provenance.

Two functions write the bank: 0800C720 adds one sine wave to the base value, and
0800C804 adds one or two, with optional amplitude and step tables.  The
constructor 0800CC8C picks between their wrappers by bit 7 of its mode.  Each is
bound to its own source, both of its compiles and its own wrappers (Writer); the
constructor, the manager and the DMA evidence are the same (provider).
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import struct
from typing import NamedTuple

from sdk_cpuset_halfword import TOKEN, base_header

BASE = 0x08000000
OWNER = 0x0800C720
SAMPLE = 0x08007A4C
TWO_WAVES = 0x0800C804
SOURCE = 'src/0800C720.c'
HEADER = 'include/ffta.h'


class Shape(NamedTuple):
    """one complete compile of a writer, as written or without the qualifier"""
    owner: int
    size: int
    digest: str
    padding: str       # what the assembler appends to the function's text
    cursor: str        # the register that holds the current row's address
    qualified: bool    # each byte store reads its own byte first
    sites: tuple       # every access through the cursor, by offset
    calls: tuple       # every call of the sine lookup, by offset


QUALIFIED = Shape(OWNER, 226, '0fe51799cea4acfdf1c371e39345d01aff0a407ae300e101ef5af42e69da8df3', 'c046', 'r4', True,
                  (0x3E, 0x40, 0x42, 0x46, 0x92, 0x94, 0x98, 0x9A, 0xBE, 0xC0, 0xC2, 0xC4), (0x74,))
STRIPPED = Shape(OWNER, 206, '7c19b665f4153e79ec23f90eb99ccb8bf5140dbf225ad2c0c68ac4ddd7aa805a', 'c046', 'r4', False,
                 (0x3E, 0x42, 0x86, 0x8A, 0xAE, 0xB0), (0x70,))
TWO_QUALIFIED = Shape(
    TWO_WAVES, 480, '4b7ceb147f4abc9eff443c5926649876170d9ec718fd376182b44d87984947ab', '', 'r6', True,
    (0x70, 0x72, 0x74, 0x78, 0x160, 0x162, 0x166, 0x168, 0x1BA, 0x1BC, 0x1BE, 0x1C0), (0xBE, 0xDC, 0x10A, 0x128))
TWO_STRIPPED = Shape(
    TWO_WAVES, 438, '15c4e4642bdb4ea0f185726933909359b29e942b735ada68b812ec95bc04629f', 'c046', 'r7', False,
    (0x70, 0x74, 0x140, 0x144, 0x194, 0x196), (0xB6, 0xCC, 0xF8, 0x110))
ELEMENT = re.compile(r'\btypedef\s+struct\s+__attribute__\s*\(\(\s*packed\s*\)\)\s*\{'
                     r'\s*(?P<qual>volatile)\s+s16\s+value\s*;\s*\}\s*ScanlineValue\s*;')

# The constructor copies the six callbacks and both three-entry u16 tables.
# Its mode selects a 28/56/112-byte payload and 2/4/8-byte rows. The first
# three wrappers place 1/2/4 interleaved halfwords in the manager's bank.
PROVIDERS = (
    (0x0800CC8C, 0x0800CE08, '3a4f66e26915a587a2addb9f65e53c4c4fe473060cad33ff4337bd18b2c64e05'),
    (0x0800DDB0, 0x0800DE14, 'c44dd3542c47edf44fa110e8deac0a270159ba46391418169560003ba8ece81d'),
    (0x081443FC, 0x0814445E, 'aa822d873bad381a62e3c3e07b06003a41beea59bc3edc791f7e316eb08b7ebb'),
    (0x0800C628, 0x0800C64C, 'd203051ca714409914caa0a6a4c5fe2ad714781a843b470b6438a31d54277d55'),
    (SAMPLE, 0x08007A60, 'a3061421a198238073e66a8241975b55ea2ebc4c83d64c14437abc16d96d79c4'),
    (0x08149568, 0x08149768, '9287394fa9384eeaaa175244a8cb0a9af4b0ff78d0bb0f58869173d342410d30'),
)


class Writer(NamedTuple):
    qualified: Shape
    stripped: Shape
    tokens: str        # SHA-256 of the reviewed source's tokens
    names: tuple       # what the shared header must leave alone
    providers: tuple   # ROM code only this writer's evidence needs
    bank: int          # the callback table's row: bit 7 of the constructor's mode
    verification: str  # the report schema: the two-wave writer keeps values in its frame, which the walk follows
    tables: str        # the record's condition on the tables the writer reads


WRITERS = {
    OWNER: Writer(
        QUALIFIED, STRIPPED, 'a42ff1321f42f581f08d1abe9332a94590bc9ee99aa7b2207762a3a69467cbb5',
        ('ScanlineValue', 'ScanlineEffect', 'func_0800C720', 'func_08007A4C'), (), 0,
        'elf-symbol-thumb-frame-calls-v1', ''),
    # The last three wrappers do for the two-wave writer what the first three do for 0800C720.
    TWO_WAVES: Writer(
        TWO_QUALIFIED, TWO_STRIPPED, '6b47b9b774fe751f4fd1a517ba1506340889875d1232ec53b3af742b7fd8f6ea',
        ('ScanlineValue', 'ScanlineEffect', 'Wave', 'func_0800C804', 'func_08007A4C'),
        ((0x0800DE14, 0x0800DE62, 'ac333b1b25ba3eb51ff474596804c8e89d0166ac9df479d3681223f8ef1e9461'),), 1,
        'elf-symbol-thumb-frame-buffer-calls-v2',
        "each wave's amplitude and step tables null, as the installed clear leaves them, or readable for every row "
        'up to last and disjoint from the inactive bank, '),
}


def require(condition, message):
    if not condition:
        raise ValueError('scanline wave: ' + message)


def provider(rom):
    import scheduler_zero_descriptor as install
    from window_scanline import PROVIDER
    shared = {a: (a, e, h) for a, e, h in PROVIDER}
    # Allocator, bank update, DMA submission/programming, teardown, getter,
    # and the R2/R3 interwork veneers used by the installer and dispatch.
    pipeline = [shared[a] for a in (0x0800C3CC, 0x0800C4B4, 0x080009AC, 0x080008E0,
                                    0x0800C668, 0x0800C614, 0x0814186C, 0x0814224C, 0x08142250)]
    for start, end, digest in (*PROVIDERS, *pipeline, *install.BOOT,
            (0x08002768, 0x080027B8, '6e9dc4c6a9f37a50fb532938d3c1d4e5bd2eb08e1e45744ec654f057d08dd718'),
            (install.IMAGE, install.IMAGE + 176, install.IMAGE_SHA256)):
        require(sha256(rom[start-BASE:end-BASE]).hexdigest() == digest,
                f'changed original provider at {start:08X}')
    tables = ((0x081497E8, '<6I6H', (0x0800DDB1, 0x0800DDBD, 0x0800DDDD,
                                      0x0800DE15, 0x0800DE21, 0x0800DE41, 28, 56, 112, 2, 4, 8)),
              (install.POINTER, '<I', (install.DESTINATION | 1,)),
              (0x0836D470, '<4I', (0x040000B0, 0x040000BC, 0x040000C8, 0x040000D4)))
    for start, fmt, values in tables:
        require(rom[start-BASE:start-BASE+struct.calcsize(fmt)] == struct.pack(fmt, *values),
                f'changed callback, width or hardware table at {start:08X}')


def writer_provider(rom, address):
    """the shared evidence, and what only this writer's callbacks add to it"""
    provider(rom)
    for start, end, digest in WRITERS[address].providers:
        require(sha256(rom[start-BASE:end-BASE]).hexdigest() == digest,
                f'changed original provider at {start:08X}')


def source_path(address):
    return f'src/{address:08X}.c'


def source_offset(text, header, address=OWNER):
    import plausible
    writer = WRITERS[address]
    if not base_header(header, writer.names):
        return None
    if any(marker in text for marker in ('\\', '??', '%:', '\0')):
        return None
    code = plausible.strip_comments_and_strings_keep_strings(text)
    if not re.match(r'\A\s*#\s*include[ \t]+"ffta\.h"[ \t]*\n', code):
        return None
    member = ELEMENT.search(code)
    if member and sha256(' '.join(TOKEN.findall(code)).encode()).hexdigest() == writer.tokens:
        return member.start('qual')
    return None


def qualifier_offsets(text, tree, project, closure, address=OWNER):
    from rompath import rom_path
    if closure != ({source_path(address), HEADER}, []):
        return set()
    offset = source_offset(text, (Path(tree)/HEADER).read_bytes(), address)
    if offset is None:
        return set()
    rom = Path(rom_path(project)).read_bytes()
    writer_provider(rom, address)
    shape = WRITERS[address].qualified
    require(sha256(rom[address-BASE:address-BASE+shape.size]).hexdigest() == shape.digest,
            'changed original scanline writer')
    return {offset}


def strip_member(text):
    matches = list(ELEMENT.finditer(text))
    require(len(matches) == 1, 'expected one packed signed halfword qualification')
    start, end = matches[0].span('qual')
    return text[:start] + text[end:]


def check_body(body, shape):
    from capstone import Cs, CS_ARCH_ARM, CS_MODE_THUMB
    require((len(body), sha256(body).hexdigest()) == (shape.size, shape.digest), 'changed complete compiled writer')
    # At every site the cursor is the current row pointer. The low and high byte
    # stores survive stripping. Each qualified store reads its own byte first.
    low, high = f'[{shape.cursor}]', f'[{shape.cursor}, #1]'
    accesses = [(i.address-shape.owner, i.mnemonic, i.op_str.partition(', ')[2])
                for i in Cs(CS_ARCH_ARM, CS_MODE_THUMB).disasm(body, shape.owner)
                if f'[{shape.cursor}' in i.op_str]
    ops = ([('ldrb', low), ('strb', low), ('ldrb', high), ('strb', high)]
           if shape.qualified else [('strb', low), ('strb', high)]) * 3
    require(accesses == [(site, *op) for site, op in zip(shape.sites, ops)], 'changed sample width or row alias')


def object_contract(image, shape):
    import match
    match.allocated_text_only(image)
    require(image['type'] == 1, 'expected original ET_REL object')
    symbol, offset = match.function_record(image, f'func_{shape.owner:08X}', shape.owner, True)
    require(offset == 0 and symbol['bind'] == 1 and symbol['size'] == shape.size
            and image['text'][shape.size:] == bytes.fromhex(shape.padding),
            'expected one complete function and its alignment')
    require(len(image['relocations']) == 1, 'expected one call relocation section')
    rel = image['relocations'][0]
    section = image['sections'][rel]
    require(section[1] == 9 and section[7] == image['text_index'] and section[5] == 8*len(shape.calls)
            and section[9] == 8, 'expected only the original .rel.text entries')
    entries = list(struct.iter_unpack('<II', image['section_data'][rel]))
    require(tuple(site for site, _ in entries) == shape.calls, 'changed sine call sites')
    for site, info in entries:
        target = image['symbol_tables'][section[6]][info >> 8]
        require(info & 255 == 10 and image['text'][site:site+4] == bytes.fromhex('fff7feff')
                and target['name'] == 'func_08007A4C' and target['bind'] == 1
                and target['type'] == target['section'] == target['value'] == target['size'] == 0,
                'expected the original undefined sine symbol and unapplied Thumb BL')


def compile_bodies(root, rom, address=OWNER):
    import match
    writer = WRITERS[address]
    args = argparse.Namespace(cc=match.DEFAULT_CC, cpp=match.DEFAULT_CPP, flags=match.DEFAULT_FLAGS,
                              assembler=match.DEFAULT_AS, objcopy=match.DEFAULT_OBJCOPY, linker=match.DEFAULT_LD)
    runner = match.Runner(args.cc, root=str(root), timeout=match.SIGNED_REPLAY_TIMEOUT)
    mapping = match.mapping_snapshot(root)
    bodies = []
    with runner.workspace() as workspace:
        for rewrite, shape in ((None, writer.qualified), (strip_member, writer.stripped)):
            obj, text, image = match.compile_object(runner, workspace, args, str(root), address,
                                                    source_path(address), rewrite=rewrite)
            object_contract(image, shape)
            body, calls, data = match.link_calls(runner, workspace, args, image, address, mapping, len(rom), rom)
            require(not data and calls == {address + site: SAMPLE for site in shape.calls},
                    'unexpected relocations or sine call')
            check_body(body, shape)
            bodies.append(body)
    require(bodies[0] == rom[address-BASE:address-BASE+len(bodies[0])], 'linked writer differs from original')
    return bodies


def record(root, address=OWNER):
    import plausible
    from rompath import rom_path
    root = Path(root)
    writer = WRITERS[address]
    path = root / source_path(address)
    require(list((root/'src').rglob(path.name)) == [path] and qualifier_offsets(
        path.read_text(), root, root, plausible.include_closure(root, path), address),
        'reviewed writer and header required')
    compile_bodies(root, Path(rom_path(root)).read_bytes(), address)
    return ('* allowlisted volatile scanline wave: packed signed 16-bit sample; original/stripped '
            f'`{writer.qualified.digest}/{writer.stripped.digest}`; '
            'six same-byte insertion reads in the three row loops. '
            f'Conditional on invocation of 0800CC8C (no known caller), bank {writer.bank} and kind 0..2, successful '
            'allocation and installed clear, live disjoint effect descriptors and inactive bank, '
            f'{writer.tables}preserved row bounds and no concurrent '
            'writes or teardown. Initialized first/last 0/159; general visible-row contract first <= 160, '
            'last < 160 (last < 255 for byte-loop termination). Strides 2/4/8 with aligned lane offsets 0..stride-2. '
            'When the manager updates the task, row 0 is duplicated to 160 and repeated HBlank DMA reads bank + stride; '
            'requires an available DMA channel and a valid caller-supplied hardware destination for the full transfer.')


def report_body(report, root, address=OWNER):
    from rompath import rom_path
    shape = WRITERS[address].qualified
    with open(rom_path(root), 'rb') as rom:
        rom.seek(address-BASE)
        body = rom.read(shape.size)
    lines = report.splitlines()
    return sha256(body).hexdigest() == shape.digest and all(lines.count(line) == 1 for line in (
        f'* verification: `{WRITERS[address].verification}`', f'* ROM bytes: `{body.hex()}` ({len(body)} bytes)',
        f'* compiled : `{body.hex()}`', f'**MATCH - byte identical** - {len(body)}/{len(body)} bytes'))
