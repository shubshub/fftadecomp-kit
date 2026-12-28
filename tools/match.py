#!/usr/bin/env python3
"""
match.py - compile src/<addr>.c and diff it against the ROM bytes.

    python tools/match.py 0x08017514
    python tools/match.py --flags "-mthumb-interwork -O1" 0x080112D4
    python tools/match.py --cc clang --flags "--target=arm-none-eabi -mthumb -O2" 0x...

Toolchain: agbcc (gcc 2.9-arm-000512 for Thumb/elf) is the compiler that
built the ROM.  It is a cc1, so it emits assembly and the file has to be
assembled and stripped before the bytes can be compared:

    agbcc <flags> src.c -o out.s
    arm-none-eabi-as -mthumb-interwork out.s -o out.o
    arm-none-eabi-objcopy -O binary --only-section=.text out.o out.bin

On Windows with WSL the whole chain runs inside the distro and the bytes are
read back over.  The verdict is byte-exact or it is not; the report shows which
instruction the compiler decided differently.
"""

import argparse
import collections
import contextlib
import hashlib
import io
import json
import os
import platform
import re
import shlex
import shutil
import struct
import subprocess
import sys
import tempfile
import armv4t
import typed_switch_outgoing_frame as typed_switch_frame
import switch_pool_outgoing_frame as pool_switch_frame
import switch_wide_scalars as wide_scalars
import switch_bios_control_words as control_words
import switch_data_thunks
import m4a_track_switch as music
import modsi3_profile as modsi3
import divsi3_profile as divsi3
import division_switch_profile as division_switches
import route_levels
import signed_remainder_leaf_profile as remainder_leaf
import division_premise_profile as division_premise
import signed_divmod_profile as signed_divmod
import interposed_pool_switch as pool_table_rule
import unsigned_divmod_profile as unsigned_divmod
import addressed_signed_runtime_profile as addressed_signed_runtime
import umodsi3_profile as umodsi3
import ashldi3_profile as ashldi3
import inert_spin_profile as inert_spin
import software_double_profile as software_double
import software_float_profile as software_float
import function_thunk_profile as function_thunk
import call_via_target_profile as call_via
import closure_slot_profile as closure
import function_literal_exit_scratch_profile as function_exit
import data_buffer_profile as data_buffer
import owner_switch_buffer_profile as owner_switch_buffer
import owner_switch_thunk_profile as owner_thunks
import owner_switch_literal_profile as owner_literals
import dma_fill_profile as dma_fill
import forwarded_slot_profile as forwarded_slots_profile
import dma_fill_premise
import far_jump_profile as far_jump
import return_scratch_profile as return_scratch_profile
import r12_exit_join_profile as r12_join
import empty_body_profile as empty_body
import library_units
import rom_mirror
import counted_stack_cursor_loop as counted_cursor
import split_join_profile as split_join
import stored_address_profile as stored_address
import conflicted_word_profile as conflicted
import callee_stack_index_profile as callee_index
import released_scratch_profile as released_scratch
import certain_address
from frame_access import FrameAccess
import iwram_image_profile as iwram_image
import fresh_block_profile as fresh_block
import call_via_premise_profile as call_via_premise
import watch_bound_profile as watch_bound
import readonly_initializer_profile as readonly
import standing_premise
import stack_pointer_compare_profile as sp_compare
import plausible as plausibility
# the unit check's record is shared with the profiles' own `import match` copy: match.py runs as __main__ (status.py,
# regenerations, CI), and a class defined here would be a different class in each copy, so it lives in translation_unit
from translation_unit import UnitDiagnostics
import volatile_semantics
import signal
from contextvars import ContextVar
from rompath import rom_path
from refusal import Refusal
import resource_abort
from contextlib import contextmanager
from pathlib import Path
from match_evidence import (BUFFER_SCHEMA, BUFFER_SUMMARY, CALL_SUMMARY, DATA_SCHEMA,
                            SELF_CALL_SUMMARY, self_call_sites_text,
                            FRAMED_DATA_SCHEMA,
                            FUNCTION_ADDRESS_SCHEMA, FRAMED_FUNCTION_ADDRESS_SCHEMA,
                            FUNCTION_ADDRESS_SUMMARY,
                            FUNCTION_BUFFER_SCHEMA, function_buffer_fingerprint,
                            FRAMED_LINKED_SCHEMA, FRAMED_SCHEMA, LINKED_SCHEMA,
                            SCHEMA, STACK_BUFFER_SCHEMA, STACK_BUFFER_SUMMARY,
                            SWITCH_SCHEMA, SWITCH_SUMMARY, switch_fingerprint, switch_manifest,
                            SWITCH_DATA_SCHEMA, SWITCH_DATA_SUMMARY, switch_data_fingerprint,
                            SWITCH_MULTIPLE_DATA_SCHEMA, SWITCH_MULTIPLE_DATA_SUMMARY,
                            SWITCH_MULTIPLE_DATA_POLICY, switch_multiple_data_fingerprint,
                            SWITCH_U16_SCALAR_SELECTOR, SWITCH_U16_SCALAR_SCHEMA,
                            SWITCH_U16_SCALAR_SUMMARY, SWITCH_U16_SCALAR_POLICY,
                            switch_u16_scalar_fingerprint,
                            SWITCH_POOL_U16_SCALAR_SELECTOR, SWITCH_POOL_U16_SCALAR_SCHEMA,
                            SWITCH_POOL_U16_SCALAR_SUMMARY, SWITCH_POOL_POLICY,
                            switch_pool_u16_scalar_fingerprint,
                            SWITCH_FUNCTION_POLICY, switch_function_u16_scalar_fingerprint,
                            SWITCH_FUNCTION_U16_SCALAR_SELECTOR, SWITCH_FUNCTION_U16_SCALAR_SCHEMA,
                            SWITCH_FUNCTION_U16_SCALAR_SUMMARY, SWITCH_FUNCTION_POOL_U16_SCALAR_SELECTOR,
                            SWITCH_FUNCTION_POOL_U16_SCALAR_SCHEMA, SWITCH_FUNCTION_POOL_U16_SCALAR_SUMMARY,
                            SWITCH_FUNCTION_FRAME_U16_SCALAR_SELECTOR, SWITCH_FUNCTION_FRAME_U16_SCALAR_SCHEMA,
                            SWITCH_FUNCTION_FRAME_U16_SCALAR_SUMMARY, SWITCH_FUNCTION_FRAME_POOL_U16_SCALAR_SELECTOR,
                            SWITCH_FUNCTION_FRAME_POOL_U16_SCALAR_SCHEMA,
                            SWITCH_FUNCTION_FRAME_POOL_U16_SCALAR_SUMMARY,
                            PRELOADED_SWITCH_SCHEMA, PRELOADED_SWITCH_SUMMARY,
                            PRELOADED_SWITCH_CONTROL_FLOW, preloaded_switch_fingerprint,
                            UDIVSI3_SCHEMA, UDIVSI3_SUMMARY, UDIVSI3_RUNTIME,
                            UDIVSI3_FRAMED_SELECTOR, UDIVSI3_FRAMED_SCHEMA, UDIVSI3_FRAMED_SUMMARY,
                            udivsi3_schema, udivsi3_fingerprint, udivsi3_manifest,
                            STACK_SUMMARY, data_snapshot, mapping_fingerprint,
                            function_address_fingerprint, function_address_manifest,
                            mapping_snapshot, source_fingerprint, source_paths, report_rom_path, report_source,
                            verify_dependencies, carry_volatile_records, carry_trace_records,
                            valid_match_verdict)

try:
    from capstone import (Cs, CS_ARCH_ARM, CS_MODE_ARM, CS_MODE_THUMB,
                          CS_GRP_CALL, CS_GRP_JUMP, CS_GRP_INT, CS_AC_WRITE)
    from capstone.arm_const import (ARM_CC_AL, ARM_CC_INVALID, ARM_INS_ADR, ARM_INS_B,
                                    ARM_INS_BL, ARM_INS_CMP, ARM_INS_IT, ARM_OP_IMM, ARM_OP_MEM,
                                    ARM_CC_EQ, ARM_CC_NE, ARM_CC_HS, ARM_CC_LO, ARM_CC_MI,
                                    ARM_CC_PL, ARM_CC_VS, ARM_CC_VC, ARM_CC_HI, ARM_CC_LS,
                                    ARM_CC_GE, ARM_CC_LT, ARM_CC_GT, ARM_CC_LE,
                                    ARM_OP_REG, ARM_REG_CPSR, ARM_REG_LR, ARM_REG_PC, ARM_REG_SP,
                                    ARM_REG_R0, ARM_REG_R1, ARM_REG_R2, ARM_REG_R3,
                                    ARM_REG_R12)
except ImportError:
    sys.exit("match.py needs capstone:  python -m pip install capstone")

def repo_root(arg=None):
    """The decomp repo this tool operates on.

    Defaults to the current directory (or $FFTA_ROOT), so the tools can live
    in their own repository - see fftadecomp-kit.
    """
    return os.path.abspath(arg or os.environ.get("FFTA_ROOT") or os.getcwd())


ROOT = repo_root()
ROM_BASE = 0x08000000

# agbcc's indirect-call helpers are a table of 'bx rN' thunks at 0x08142250,
# not addressed functions, so call_bindings cannot find them in the index.
# They are real code with a checkable shape, so recognise them by name and
# verify the thunk against the ROM rather than trusting the name.

RUNTIME_HELPERS = {f"_call_via_r{n}": 0x08142244 + n * 4
                   for n in range(0, 15)}
UDIVSI3_ADDRESS = 0x08142AB0
UDIVSI3_IDENTITIES = (
    (UDIVSI3_ADDRESS, 0x08142B28,
     "b01be100af59274950038e7cfbf7d5a68defe1a607369f88634aeb3c9453e408"),
    (0x0814274C, 0x0814274E,
     "abd49ec8111be1f55319f91a44d26daaf5abd7567c169a61abf6c0b031d4b31c"),
)


def is_udivsi3_address(address):
    return any(start <= rom_mirror.canonical(address) & ~1 < end for start, end, _ in UDIVSI3_IDENTITIES)


def verify_udivsi3_identity(rom, mapping):
    if not isinstance(rom, bytes) or not isinstance(mapping, bytes):
        raise ValueError("division identity requires ROM and mapping snapshots")
    entries = json.loads(mapping)
    if not isinstance(entries, list):
        raise ValueError("division identity requires a function mapping")
    for start, end, digest in UDIVSI3_IDENTITIES:
        candidates = [entry for entry in entries if int(entry["rom"], 16) & ~1 == start]
        if len(candidates) != 1 or int(candidates[0]["rom"], 16) != start or \
                int(candidates[0]["end"], 16) != end or candidates[0].get("mode") != "thumb" or \
                not ROM_BASE <= start < end <= ROM_BASE + len(rom):
            raise ValueError("division runtime requires exact unique mapped Thumb spans")
        if any(entry is not candidates[0] and int(entry["rom"], 16) < end and
               int(entry["end"], 16) > start for entry in entries):
            raise ValueError("division runtime mapping overlaps another function")
        if hashlib.sha256(rom[start - ROM_BASE:end - ROM_BASE]).hexdigest() != digest:
            raise ValueError("division runtime or zero-path dependency identity differs")
    decoder = Cs(CS_ARCH_ARM, CS_MODE_THUMB)
    decoder.detail = True
    dependency = next(decoder.disasm(
        rom[UDIVSI3_ADDRESS + 0x70 - ROM_BASE:UDIVSI3_ADDRESS + 0x74 - ROM_BASE],
        UDIVSI3_ADDRESS + 0x70, count=1), None)
    if dependency is None or dependency.id != ARM_INS_BL or dependency.size != 4 or \
            len(dependency.operands) != 1 or dependency.operands[0].type != ARM_OP_IMM or \
            dependency.operands[0].imm != 0x0814274C:
        raise ValueError("division runtime has an unexpected zero-path dependency")


def thunk_is_call_via(rom, address, register):
    """the thunk must really be 'bx r<register>' followed by 'mov r8,r8'"""
    off = address - ROM_BASE
    if off < 0 or off + 4 > len(rom):
        return False
    hw0, hw1 = struct.unpack_from("<HH", rom, off)
    return hw0 == 0x4700 + (register << 3) and hw1 == 0x46C0

DEFAULT_CC = "$HOME/agbcc/gcc/agbcc"
DEFAULT_CPP = "cpp"
DEFAULT_AS = "arm-none-eabi-as"
DEFAULT_OBJCOPY = "arm-none-eabi-objcopy"
DEFAULT_LD = "arm-none-eabi-ld"
DEFAULT_FLAGS = "-mthumb-interwork -O2"
DEFAULT_WSL_PATH = "$HOME/armtc/root/usr/bin"


SIGNED_REPLAY_TIMEOUT = 120


def _run_replay_process(command, root, timeout, shell=False):
    if os.name != "posix":
        raise ValueError("bounded signed replay requires POSIX process-group cleanup")
    with subprocess.Popen(command, cwd=root, shell=shell, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True, start_new_session=True) as process:
        try:
            stdout, stderr = process.communicate(timeout=timeout)
        except BaseException:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.communicate()
            raise
        return subprocess.CompletedProcess(command, process.returncode, stdout, stderr)


class Runner:
    """Runs shell commands, transparently through WSL on Windows."""

    def __init__(self, cc, wsl_distro="Ubuntu", wsl_path="", root=None, timeout=None):
        self.wsl = None
        self.timeout = timeout
        self.root = ROOT if root is None else repo_root(root)
        self.prefix = f"export PATH={wsl_path}:$PATH; " if wsl_path else ""
        if platform.system() == "Windows" and not shutil.which(cc.split("/")[-1]):
            wsl = shutil.which("wsl")
            if wsl:
                self.wsl = [wsl, "-d", wsl_distro, "-e", "bash", "-lc"]

    def sh(self, cmd):
        if self.wsl:
            here = "/mnt/c/" + "/".join(self.root[3:].split(os.sep))
            cmd = f"{self.prefix}cd {here} && {cmd}"
            r = (_run_replay_process(self.wsl + [cmd], self.root, self.timeout)
                 if self.timeout is not None else
                 subprocess.run(self.wsl + [cmd], capture_output=True, text=True))
        else:
            r = (_run_replay_process(cmd, self.root, self.timeout, shell=True)
                 if self.timeout is not None else
                 subprocess.run(cmd, shell=True, capture_output=True, text=True, cwd=self.root))
        if r.returncode != 0:
            raise RuntimeError((r.stderr or r.stdout or "command failed").strip())
        return r.stdout

    def read_binary(self, path):
        if self.wsl:
            out = self.sh(f"xxd -p {shlex.quote(path)}")
            return bytes.fromhex("".join(out.split()))
        with open(path, "rb") as f:
            return f.read()

    def write_text(self, path, text):
        self.sh(f"printf %s {shlex.quote(text)} > {shlex.quote(path)}")

    def write_binary(self, path, data):
        """write `data` to `path` with no command line carrying it, so its size is not bounded by the
        kernel's limit on one argument (write_text's printf passes the text as one, at most 128 KiB on
        Linux): directly, or under WSL through the shell's standard input"""
        if self.wsl:
            here = "/mnt/c/" + "/".join(self.root[3:].split(os.sep))
            r = subprocess.run(self.wsl + [f"{self.prefix}cd {here} && cat > {shlex.quote(path)}"], input=data,
                               capture_output=True, timeout=self.timeout)
            if r.returncode != 0:
                raise RuntimeError((r.stderr or r.stdout or b"command failed").decode(errors="replace").strip())
            return
        with open(os.path.join(self.root, path), "wb") as handle:
            handle.write(data)

    @contextmanager
    def workspace(self):
        path = self.sh('mkdir -p build && mktemp -d "$PWD/build/ffta_match_XXXXXXXX"').strip()
        if not path:
            raise RuntimeError("could not create compilation workspace")
        try:
            yield path
        finally:
            outputs = " ".join(shlex.quote(f"{path}/f.{suffix}")
                               for suffix in ("i", "s", "o", "bin", "known.s", "known.o",
                                              "ld", "elf", "linked.bin"))
            self.sh(f"rm -f -- {outputs} && rmdir -- {shlex.quote(path)}")


def preprocess_source(runner, workspace, cpp, source, includes=""):
    """compile_object's first step: cpp writes the translation unit of `source` to f.i; returns its text."""
    temporary = shlex.quote(workspace)
    runner.sh(f"export TMPDIR={temporary}; {cpp} {plausibility.CPP_OPTIONS} {includes}{shlex.quote(source)} "
              f"-o {temporary}/f.i")
    return runner.read_binary(f"{workspace}/f.i").decode("utf-8")


def addressed_translation_unit(root, address, source_digest):
    """The addressed source's translation unit, preprocessed as compile_object does, from a snapshot of
    the files source_fingerprint binds; ValueError when the snapshot's digest is not `source_digest`."""
    root = Path(root)
    candidates = list((root / "src").rglob(f"{address:08X}.c"))
    if len(candidates) != 1:
        raise ValueError("the translation unit needs exactly one addressed source")
    (root / "build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="ffta_replay_", dir=root / "build") as directory:
        captured = Path(directory)
        for path in source_paths(root, address):
            destination = captured / path.relative_to(root)
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(path.read_bytes())
        if source_fingerprint(captured, address) != source_digest:
            raise ValueError("the translation unit's source snapshot differs from the report")
        runner = Runner(DEFAULT_CC, "Ubuntu", DEFAULT_WSL_PATH, root=captured)
        with runner.workspace() as workspace:
            preprocessed = preprocess_source(runner, workspace, DEFAULT_CPP,
                                             candidates[0].relative_to(root).as_posix())
        verify_dependencies(preprocessed, captured, address)
    return preprocessed


def compile_object(runner, workspace, args, root, address, source, thumb=True, rewrite=None,
                   diagnostics=None, oam_prefix=()):
    """cpp -> cc1 -> as -> objcopy; rewrite, if given, maps the verified .i text first.
    diagnostics, if given, is a list that receives cc1's warning output.  When args carries an empty
    UnitDiagnostics for this address as `unit_diagnostics`, and there is no rewrite (the source as written),
    the record receives the unit's text, with the args and mode of this compile; it runs no command of its
    own, so a selector that records its runner's commands records exactly what a replay without the record
    runs (unit_compile_check compiles the unit with -pedantic later, on a runner of its own).  A later
    compile leaves a filled record as it is."""
    temporary = shlex.quote(workspace)
    environment = f"export TMPDIR={temporary}; "
    includes = ""
    if oam_prefix:
        import oam_list_context as oam
        includes = oam.prefix_options(address, source, oam_prefix)
    preprocessed = preprocess_source(runner, workspace, args.cpp, source, includes)
    if oam_prefix:
        oam.verify_dependencies(preprocessed, root, oam_prefix)
    else:
        verify_dependencies(preprocessed, root, address)
    if rewrite is not None:
        preprocessed = rewrite(preprocessed)
        runner.write_binary(f"{workspace}/f.i", preprocessed.encode("utf-8"))
    output = runner.sh(f"{environment}{args.cc} {args.flags} {temporary}/f.i -o {temporary}/f.s" +
                       (" 2>&1" if diagnostics is not None else ""))
    if diagnostics is not None:
        diagnostics.append(output)
    unit = getattr(args, "unit_diagnostics", None)
    if isinstance(unit, UnitDiagnostics) and not unit and unit.address == address and rewrite is None:
        unit.append(preprocessed)
        unit.args = argparse.Namespace(**{key: value for key, value in vars(args).items()
                                          if key != "unit_diagnostics"})
        unit.thumb = thumb
    assembler_flags = "-mthumb-interwork" if thumb else ""
    runner.sh(f"{environment}{args.assembler} {assembler_flags} {temporary}/f.s -o {temporary}/f.o")
    runner.sh(f"{args.objcopy} -O binary --only-section=.text {temporary}/f.o {temporary}/f.bin")
    object_data = runner.read_binary(f"{workspace}/f.o")
    image = elf_image(object_data)
    text_data = runner.read_binary(f"{workspace}/f.bin")
    if image["text"] != text_data:
        raise ValueError("objcopy output does not equal ELF .text")
    return object_data, text_data, image


def debug_compile(runner, workspace, args, root, address, source, declaration, label, image):
    """the -g twin of one semantic-check compile (escaped_local_extents): its assembly,
    after its .text is shown to equal the checked compile's"""
    rewrite = {"real": None,
               "stripped": lambda text: volatile_semantics.strip_pinned_volatile(text, declaration),
               "layout-perturbed": lambda text: volatile_semantics.perturb_pinned(text, declaration)}[label]
    debug = argparse.Namespace(**{**vars(args), "flags": f"{args.flags} -g"})
    _, _, debug_image = compile_object(runner, workspace, debug, root, address, source, rewrite=rewrite)
    if debug_image["text"] != image["text"]:
        raise volatile_semantics.SemanticError("the -g compile's code differs from the checked compile's")
    return runner.read_binary(f"{workspace}/f.s").decode("utf-8")


def allowlisted_volatile_semantics(root, address, args=None, runner=None, *, owner_runtime_profile=None):
    """report records of the kit#90 semantic check, one per allowlisted object used.

    The addressed source is compiled as written and again with `volatile`
    removed from exactly the pinned declaration in its preprocessed text;
    volatile_semantics.compare() then requires the two to differ only by the
    qualifier's documented effect.  Raises ValueError (with the reason),
    RuntimeError or OSError when the check cannot pass.
    """
    used = plausibility.allowlisted_volatile_used(root, address)
    if not used:
        return []
    if args is None:
        args = argparse.Namespace(cc=DEFAULT_CC, cpp=DEFAULT_CPP, assembler=DEFAULT_AS,
                                  objcopy=DEFAULT_OBJCOPY, linker=DEFAULT_LD, flags=DEFAULT_FLAGS,
                                  owner_runtime_profile=owner_runtime_profile)
    if runner is None:
        runner = Runner(DEFAULT_CC, "Ubuntu", DEFAULT_WSL_PATH, root=str(root),
                        timeout=SIGNED_REPLAY_TIMEOUT)
    sources = sorted(Path(root, "src").rglob(f"{address:08X}.c"))
    if len(sources) != 1:
        raise ValueError("the semantic check needs exactly one addressed source")
    source = sources[0].relative_to(root).as_posix()
    records = []
    # Callee argument registers come from the ROM and the function index;
    # without either every call keeps reading r0-r3 (the strict rule).
    interfaces = None
    mapping = mapping_snapshot(root)
    try:
        rom = Path(report_rom_path(root)).read_bytes()
    except (OSError, ValueError):
        rom = None
    if rom is not None and mapping is not None:
        try:
            interfaces = volatile_semantics.RomInterfaces(rom, json.loads(mapping))
        except ValueError:
            interfaces = None
    if interfaces is not None:
        # rom-table-call-v1 (volatile_table_calls): where the data symbols map a called function table;
        # an unreadable mapping maps none, which leaves every table call opaque
        try:
            interfaces.data_symbols = parse_data_symbols(data_snapshot(root))
        except (OSError, ValueError):
            interfaces.data_symbols = None
    if getattr(args, "owner_runtime_profile", None) in ("bounded-buffer-bios-fill-source-v1",
            "bounded-buffer-bios-fill-local-source-semantics-v1",
            "bounded-buffer-bios-fill-overwritten-control-stores-v1"):
        from bios_cpuset_fill_profile import ConditionalVolatileInterfaces
        from inert_spin_profile import index_snapshot
        if rom is None or mapping is None:
            raise ValueError("conditional CpuSet interface requires current ROM and paired indexes")
        size = function_span(address, Path(root, "symbols/functions.txt"))
        if size is None or size <= 0:
            raise ValueError("conditional CpuSet interface requires a complete indexed owner")
        data = rom[address-ROM_BASE:address-ROM_BASE+size]
        interfaces = ConditionalVolatileInterfaces(interfaces, data, address, rom,
            mapping, index_snapshot(root), data_snapshot(root), selector=args.owner_runtime_profile)
    conditional_interfaces = getattr(args, "owner_runtime_profile", None) in (
        "bounded-buffer-bios-fill-source-v1", "bounded-buffer-bios-fill-local-source-semantics-v1",
        "bounded-buffer-bios-fill-overwritten-control-stores-v1")
    # kit#375, rule T: under the copy80 route, the compiler's memcpy is the call its
    # prerequisite authenticates (one canonical copy-helper call, count 80)
    copy_binding = None
    import named_data_buffer_copy_binding_profile as copy80
    if getattr(args, "owner_runtime_profile", None) == copy80.SELECTOR:
        from inert_spin_profile import index_snapshot
        if rom is None or mapping is None:
            raise ValueError("the compiler copy binding requires the current ROM and paired indexes")
        size = function_span(address, Path(root, "symbols/functions.txt"))
        if size is None or size <= 0:
            raise ValueError("the compiler copy binding requires a complete indexed owner")
        proof = copy80.prerequisite(rom[address-ROM_BASE:address-ROM_BASE+size], address, rom, mapping,
                                    index_snapshot(root), data_snapshot(root))
        copy_binding = {"helper": proof["helper"]["helper"], "site": proof["call_site"],
                        "selector": copy80.SELECTOR}
    copies = volatile_semantics.COMPILER_COPY.set(copy_binding)
    try:
        return _allowlisted_volatile_compiles(root, address, args, runner, used, source, interfaces, rom,
                                              mapping, conditional_interfaces)
    finally:
        volatile_semantics.COMPILER_COPY.reset(copies)


def _allowlisted_volatile_compiles(root, address, args, runner, used, source, interfaces, rom, mapping,
                                   conditional_interfaces):
    """allowlisted_volatile_semantics()'s compiles and checks"""
    records = []
    # kit#616: on the general route a call to a pinned software-double helper compares its fixed
    # word interface, which DoubleHelpers checks against the helper's pinned ROM body on first use;
    # the bespoke and overwritten-store routes keep refusing helper calls
    helpers = None
    try:
        index = Path(root, "symbols/functions.txt").read_bytes()
    except OSError:
        index = None
    if rom is not None and mapping is not None and index is not None:
        try:
            helpers = volatile_semantics.DoubleHelpers(rom, mapping, index)
        except ValueError:
            helpers = None
    with runner.workspace() as workspace:
        diagnostics = []
        # the diagnostics are not the user's to silence: drop any -w and ask
        # for the two warnings that mean a call is typed by a declaration the
        # prototype reader does not see (output is byte-identical)
        checked = argparse.Namespace(**{**vars(args), "flags": " ".join(
            [flag for flag in args.flags.split() if flag != "-w"] +
            ["-Wimplicit-function-declaration", "-Wnested-externs"])})
        _, _, real_image = compile_object(runner, workspace, checked, str(root), address, source, diagnostics=diagnostics)
        preprocessed = runner.read_binary(f"{workspace}/f.i").decode("utf-8")
        real = runner.read_binary(f"{workspace}/f.s").decode("utf-8")
        # cc1 reads `T f(a, b)` with a not-yet-declared type name as an
        # old-style identifier list: f is then unprototyped, so no argument
        # count read from the text may be trusted (volatile_semantics only
        # counts typedefs that precede their use; this is defence in depth).
        if any("parameter names (without types)" in text for text in diagnostics):
            raise ValueError("cc1 reads a declaration as an unprototyped identifier list")
        for message in ("implicit declaration of function", "nested extern declaration"):
            if any(message in text for text in diagnostics):
                raise ValueError(f"cc1 reports a {message}")
        for entry in used:
            declaration = entry["declaration"]
            _, _, stripped_image = compile_object(runner, workspace, args, str(root), address, source,
                           rewrite=lambda text: volatile_semantics.strip_pinned_volatile(text, declaration))
            stripped = runner.read_binary(f"{workspace}/f.s").decode("utf-8")
            _, _, perturbed_image = compile_object(runner, workspace, args, str(root), address, source,
                           rewrite=lambda text: volatile_semantics.perturb_pinned(text, declaration))
            perturbed = runner.read_binary(f"{workspace}/f.s").decode("utf-8")
            from named_data_buffer_profile import BIOS_OVERWRITE_SELECTOR
            if getattr(args, "owner_runtime_profile", None) == "conditional-scheduler-palette-copy-v1":
                import scene_palette_copy
                from inert_spin_profile import index_snapshot
                records.extend(scene_palette_copy.records(address, rom, mapping, index_snapshot(root),
                    interfaces, real, stripped, perturbed, preprocessed, entry))
            elif address == 0x0800C4B4:
                import scanline_dispatch
                records.append(scanline_dispatch.record((real, stripped, perturbed),
                    (real_image, stripped_image, perturbed_image), preprocessed, entry, interfaces,
                    rom, parse_data_symbols(data_snapshot(root))))
            elif address == 0x080C62CC:
                import history_word_copy
                from inert_spin_profile import index_snapshot
                records.append(history_word_copy.record((real, stripped, perturbed),
                    (real_image, stripped_image, perturbed_image), preprocessed, entry, interfaces, rom,
                    parse_data_symbols(data_snapshot(root)), mapping, index_snapshot(root)))
            elif address == 0x080EF484:
                import scroll_prefix_scene
                objects = parse_data_symbols(data_snapshot(root))
                records.append(scroll_prefix_scene.record((real, stripped, perturbed),
                    (real_image, stripped_image, perturbed_image), preprocessed, entry, interfaces, rom, objects))
            elif address == 0x08006720:
                import blend_keyframe_loop
                location = parse_data_symbols(data_snapshot(root)).get(entry["symbol"])
                records.append(blend_keyframe_loop.record((real, stripped, perturbed),
                    (real_image, stripped_image, perturbed_image), preprocessed, entry, interfaces, rom, location))
            elif getattr(args, "owner_runtime_profile", None) == BIOS_OVERWRITE_SELECTOR:
                import overwritten_control_store_composition as composition
                pinned_size, _ = volatile_semantics.pinned_members(declaration)
                location = parse_data_symbols(data_snapshot(root)).get(entry["symbol"])
                if location is None or not (0x02000000 <= location <= 0x02040000-pinned_size or
                        0x03000000 <= location <= 0x03008000-pinned_size):
                    raise ValueError("ordinary overwritten control members require exact mapped ordinary RAM object")
                results = volatile_semantics._compare_compiles(real, stripped, preprocessed,
                    entry["symbol"], declaration, perturbed, interfaces, _ordinary_overwrite=True)
                records.append(composition.record(entry["symbol"], results))
            else:
                def check():
                    doubles = volatile_semantics.DOUBLE_HELPERS.set(helpers)
                    try:
                        return volatile_semantics.compare(real, stripped, preprocessed, entry["symbol"],
                                                          declaration, perturbed, interfaces)
                    finally:
                        volatile_semantics.DOUBLE_HELPERS.reset(doubles)

                def compile_variant(rewrite):
                    # kit#165, R2: the source with one `|= ALL_ONES` written `=`
                    compile_object(runner, workspace, args, str(root), address, source, rewrite=rewrite)
                    return runner.read_binary(f"{workspace}/f.s").decode("utf-8")
                variants = volatile_semantics.OPERAND_READ_COMPILE.set(compile_variant)
                assemblies = {"real": real, "stripped": stripped, "layout-perturbed": perturbed}

                def debug(label):
                    return debug_compile(runner, workspace, args, str(root), address, source, declaration, label,
                                         {"real": real_image, "stripped": stripped_image,
                                          "layout-perturbed": perturbed_image}[label])
                try:
                    try:
                        try:
                            results, extents = check(), None
                        except volatile_semantics.SemanticError as refusal:
                            if conditional_interfaces:
                                raise
                            import escaped_local_extents
                            results, extents = escaped_local_extents.retry(refusal, assemblies, debug, check,
                                objects=lambda: parse_data_symbols(data_snapshot(root)), rom=rom)
                    except volatile_semantics.SemanticError as last:
                        # identical-compile-v1, only where every rule above refused, and not under the
                        # CpuSet selectors, whose refusals stay final: the qualifier changed nothing in
                        # the unit (volatile_semantics module docstring)
                        if conditional_interfaces:
                            raise
                        try:
                            location = parse_data_symbols(data_snapshot(root)).get(entry["symbol"])
                        except ValueError:      # an unreadable mapping places nothing, which refuses
                            location = None
                        identical = volatile_semantics.identical_compiles(real, stripped, preprocessed,
                                                                          entry["symbol"], declaration, location)
                        if identical is not None:
                            results, extents = identical, None
                        else:
                            # kit#165 (kept-member-stores-v1), the last fallback: the escaped-local
                            # extents check once more with kept member stores and BIOS frame arguments
                            # by their escaped local; a refusal keeps the message above
                            import escaped_local_extents
                            results, extents = escaped_local_extents.kept_retry(last, assemblies, debug, check,
                                objects=lambda: parse_data_symbols(data_snapshot(root)), rom=rom)
                finally:
                    volatile_semantics.OPERAND_READ_COMPILE.reset(variants)
                records.append(volatile_semantics.record(entry["symbol"], results, perturbed=True))
                records += [extents] if extents else []
    return records


VOLATILE_CHECK_ERRORS = (OSError, ValueError, KeyError, TypeError, AttributeError, OverflowError,
                         RecursionError, RuntimeError, subprocess.SubprocessError)


def traced_line(record):
    """the console line for an inert test trace record"""
    return record.removeprefix("* ")


def inert_trace_records(root, address, args=None, runner=None):
    """report records of the collapse compile, one per inert-control-flow test a ROM-citing justification clears.

    The tests are those of plausible.cited_inert_lines in the files match.py
    lints for the address.  The addressed translation unit is compiled as
    written and once per test with that test collapsed to its arm
    (inert_collapse.collapse); inert_collapse.trace then requires the original
    to keep a load, a compare or test, or a frame that the collapsed form does
    not.  Raises inert_collapse.TraceError (a ValueError) with the reason when a
    test leaves no counted trace, and OSError or RuntimeError when it cannot be
    compiled.
    """
    import inert_collapse
    root = Path(root)
    targets = []
    for path in source_paths(root, address):
        with open(path, encoding="utf-8", errors="replace", newline="") as handle:
            text = handle.read().replace("\r\n", "\n").replace("\r", "\n")
        targets += [(path.relative_to(root).as_posix(), line) for line in plausibility.cited_inert_lines(text)]
    if not targets:
        return []
    if args is None:
        args = argparse.Namespace(cc=DEFAULT_CC, cpp=DEFAULT_CPP, assembler=DEFAULT_AS,
                                  objcopy=DEFAULT_OBJCOPY, linker=DEFAULT_LD, flags=DEFAULT_FLAGS)
    if runner is None:
        runner = Runner(args.cc, getattr(args, "wsl", "Ubuntu"), getattr(args, "wsl_path", DEFAULT_WSL_PATH),
                        root=str(root), timeout=SIGNED_REPLAY_TIMEOUT)
    sources = sorted(Path(root, "src").rglob(f"{address:08X}.c"))
    if len(sources) != 1:
        raise inert_collapse.TraceError("the collapse compile needs exactly one addressed source")
    source = sources[0].relative_to(root).as_posix()
    records = []
    with runner.workspace() as workspace:
        _, original, _ = compile_object(runner, workspace, args, str(root), address, source)
        preprocessed = runner.read_binary(f"{workspace}/f.i").decode("utf-8")
        listing = runner.read_binary(f"{workspace}/f.s").decode("utf-8")
        # a test in a header this unit does not include has nothing to collapse here
        present = {mark for mark in inert_collapse.source_lines(preprocessed) if mark is not None}
        for file, line in targets:
            if file != source and (file, line) not in present:
                continue
            _, collapsed, _ = compile_object(runner, workspace, args, str(root), address, source,
                                             rewrite=lambda text: inert_collapse.collapse(text, file, line))
            if collapsed == original:
                raise inert_collapse.TraceError(
                    f"the inert test at {file} line {line} leaves nothing in the ROM: "
                    "the source with its arms collapsed compiles to the same bytes")
            kinds, extra, missing = inert_collapse.trace(listing,
                                                         runner.read_binary(f"{workspace}/f.s").decode("utf-8"))
            if not kinds:
                raise inert_collapse.TraceError(
                    f"the inert test at {file} line {line} changes only register allocation: "
                    f"only in the original: {'; '.join(extra) or 'none'}; only collapsed: {'; '.join(missing) or 'none'}")
            records.append(inert_collapse.record(file, line, kinds, extra, missing, len(original), len(collapsed)))
    return records


def inert_trace_check(root, address, args):
    """(records, finding) of the collapse compile for a source, before any selector runs.

    `finding` is None, or the plausibility finding that makes the source
    IMPLAUSIBLE on every path: a justified inert test that leaves no counted
    trace, or a collapse compile that fails.
    """
    try:
        return inert_trace_records(root, address, args), None
    except VOLATILE_CHECK_ERRORS as error:
        return [], f"inert test trace: {error}"


def unit_compile_findings(runner, args, root, address, source, thumb, preprocessed, output):
    """plausibility findings judged on the addressed translation unit, from a compile that already ran.

    main()'s compile of the addressed source, or a selector build's
    (issue_with_volatile_records), runs compile_object with a UnitDiagnostics
    record in its args, which receives the unit's text; unit_compile_check then
    compiles that text with `-pedantic` (unit_pedantic_output) and hands over
    the output, so this check adds no compile on any path that does not compile
    the source anyway: a selector's dispatch, a refusal before the build or a
    report replay runs none of it.  The pedantic compile runs on the check's
    own runner, in a workspace of its own, so it is never among the commands a
    selector records.  It must exit 0, or 1 for a pedantic error
    (the unit is still parsed whole); any other status, a crash, is a failure.
    agbcc names every zero-size array and every empty struct or union;
    translation_unit.zero_size_candidates maps each to its declaration, follows
    typedefs and struct tags to the members declared with a zero-size type,
    and keeps those in a type used in the unit only for automatic objects.
    Each candidate is then deleted and the unit compiled again
    (compile_object, in a workspace of its own): only a unit that still
    compiles shows that nothing reads the member, and that is the finding.
    plausible.py's own scan, one file at a time and only for literal bounds, is
    the fast first check; this one is the compiler's.  translation_unit.goto_loops
    then looks for a loop built from a goto with the unit's macros expanded; one
    whose label line has no ROM-citing justification is a goto-loop suspect.
    Raises RuntimeError on a crash."""
    import translation_unit
    status = re.search(r"agbcc exit (\d+)\s*$", output or "")
    if status is None or status.group(1) not in ("0", "1"):
        raise RuntimeError(f"agbcc -pedantic failed: {(output or '').strip()[-300:]}")
    findings = []
    for file, line, name, start, stop in translation_unit.zero_size_candidates(preprocessed, output):
        deleted = preprocessed[:start] + re.sub(r"[^\n]", " ", preprocessed[start:stop]) + preprocessed[stop:]
        try:
            with runner.workspace() as workspace:
                compile_object(runner, workspace, args, str(root), address, source, thumb,
                               rewrite=lambda text: deleted)
        except RuntimeError:
            continue    # the unit does not compile without the member: something reads it
        findings.append(f"{file}:{line}: ERROR: zero-length-member: `{name}` is a zero-size member "
                        "(agbcc -pedantic) that nothing reads (the unit compiles without it), in a type "
                        "used only for stack objects")
    for file, line, name in translation_unit.goto_loops(preprocessed):
        with open(Path(root) / file, encoding="utf-8", errors="replace", newline="") as handle:
            text = handle.read().replace("\r\n", "\n").replace("\r", "\n")
        if not plausibility.inert_cited(text, line):
            findings.append(f"{file}:{line}: SUSPECT: goto-loop: `{name}:` and its goto build a loop a do/while "
                            "or for would express, in the preprocessed unit")
    return findings


def unit_pedantic_output(runner, args, preprocessed):
    """the recorded unit compiled with -pedantic, in a workspace of its own: agbcc's output followed by its exit
    status (not -fsyntax-only, which crashes agbcc on some units; a pedantic error exits 1 after the whole unit).
    The unit is written as the bytes cpp wrote, with no command line carrying it: a unit is mostly shared
    headers, and one argument is bounded (write_binary)."""
    with runner.workspace() as workspace:
        temporary = shlex.quote(workspace)
        runner.write_binary(f"{workspace}/f.i", preprocessed.encode("utf-8"))
        return runner.sh(f"export TMPDIR={temporary}; {args.cc} {args.flags} -pedantic {temporary}/f.i "
                         f"-o {temporary}/f.s 2>&1; echo \"agbcc exit $?\"")


def unit_compile_check(runner, args, root, address, source, thumb, unit):
    """the plausibility finding unit_compile_findings gives for what compile_object left in `unit`, or None;
    an empty `unit` (a compile_object that ran nothing) has nothing to judge.  `runner` may be a factory,
    called only when there is a unit to judge."""
    if not unit:
        return None
    try:
        if not hasattr(runner, "workspace"):
            runner = runner()
        (preprocessed,) = unit
        findings = unit_compile_findings(runner, args, root, address, source, thumb, preprocessed,
                                         unit_pedantic_output(runner, args, preprocessed))
    except (OSError, RuntimeError, ValueError) as error:
        return f"unit check: {error}"
    return "; ".join(findings) or None


def unit_findings(root, address, args=None, runner=None):
    """unit_compile_findings for the addressed source, compiled in a workspace of its own as main() compiles
    it, for callers outside main()"""
    root = Path(root)
    if args is None:
        args = argparse.Namespace(cc=DEFAULT_CC, cpp=DEFAULT_CPP, assembler=DEFAULT_AS,
                                  objcopy=DEFAULT_OBJCOPY, linker=DEFAULT_LD, flags=DEFAULT_FLAGS)
    if runner is None:
        runner = Runner(args.cc, getattr(args, "wsl", "Ubuntu"), getattr(args, "wsl_path", DEFAULT_WSL_PATH),
                        root=str(root), timeout=SIGNED_REPLAY_TIMEOUT)
    sources = sorted(Path(root, "src").rglob(f"{address:08X}.c"))
    if len(sources) != 1:
        raise RuntimeError("the unit check needs exactly one addressed source")
    source, unit = sources[0].relative_to(root).as_posix(), UnitDiagnostics(address)
    with runner.workspace() as workspace:
        compile_object(runner, workspace, argparse.Namespace(**{**vars(args), "unit_diagnostics": unit}),
                       str(root), address, source)
    (preprocessed,) = unit
    return unit_compile_findings(runner, args, root, address, source, True, preprocessed,
                                 unit_pedantic_output(runner, args, preprocessed))


def unit_check(root, address, args):
    """the plausibility finding unit_findings gives for a source, or None"""
    try:
        findings = unit_findings(root, address, args)
    except (OSError, RuntimeError, ValueError) as error:
        return f"unit check: {error}"
    return "; ".join(findings) or None


def allowlisted_volatile_check(root, address, args):
    """(records, finding, source SHA-256) for a source, before any selector runs.

    main() calls this once, ahead of every selector-specific path, so the uses
    record and the semantic check run for every profile.  `finding` is None when
    the source uses no allowlisted object or both checks pass; otherwise it is
    the plausibility finding that makes the source IMPLAUSIBLE on every path.
    The source SHA-256 is taken before the uses record, for users and
    non-users alike, so a later edit (one that adds a use, say) is refused.
    """
    try:
        source = source_fingerprint(root, address)
        records = plausibility.allowlisted_volatile_uses(root, address)
        if not records:
            return [], None, source
    except VOLATILE_CHECK_ERRORS as error:
        return [], f"allowlisted volatile record failed: {error}", None
    runner = Runner(args.cc, args.wsl, args.wsl_path, root=str(root), timeout=SIGNED_REPLAY_TIMEOUT)
    try:
        records += allowlisted_volatile_semantics(root, address, args, runner)
    except VOLATILE_CHECK_ERRORS as error:
        return [], f"allowlisted volatile semantic check: {error}", source
    return records, None, source


def carry_standing_premise(root, report, address, args, status, emitted):
    """Add the standing frame premise line (standing_premise) to the MATCH report a selector wrote.

    Every selector writes its own report, and none writes the line itself, so it is added here,
    for every selector at once.  If the report cannot carry it, the report and any emitted bytes
    are removed and no MATCH verdict stands.
    """
    if args.no_write or status != 0 or not report.exists():
        return                 # nothing written: no report to carry the line
    try:
        text = report.read_bytes().decode("utf-8")
        if not valid_match_verdict(text):
            raise ValueError("the selector wrote no canonical MATCH report")
        carried = standing_premise.carry(text, root, address)
        if carried != text:
            report.write_bytes(carried.encode("utf-8"))
    except (OSError, ValueError, UnicodeError) as error:
        report.unlink(missing_ok=True)
        if emitted is not None:
            emitted.unlink(missing_ok=True)
        sys.exit(f"standing frame premise not carried: {error}")


def issue_with_volatile_records(issue, root, address, args, records, source, traces=()):
    """run a selector's own report writer and carry the volatile and inert test trace records into its report.

    The selector's output is held back until its report carries `records`
    (match_evidence.carry_volatile_records; none for a non-user) and then
    `traces` (inert_trace_records, carry_trace_records) and the source is
    unchanged since the check; if any of that fails, the report and any
    emitted bytes it just wrote are removed and no MATCH verdict is printed.
    The standing frame premise line goes on last (carry_standing_premise), on
    every route, so report_matches checks and removes it first.

    main() passes an empty UnitDiagnostics as `args.unit_diagnostics`.  A
    selector whose build compiles the source as written through compile_object
    with the args it is given fills it, as main()'s own compile does, and the
    unit check (unit_compile_check) judges it once the selector has printed a
    MATCH verdict or returned 0 or None: a finding removes the report and the
    emitted bytes the same way, no MATCH verdict is printed and the source is
    IMPLAUSIBLE.  A selector that builds without compile_object, or with args
    of its own, leaves it empty and nothing is judged (the README lists those
    profiles).  The record's text may come from a selector's capture of the
    tree; the deletion compiles rewrite that text, so they judge the source as
    written because a capture is a verbatim copy and the source fingerprint is
    unchanged.
    """
    root = Path(root)
    report = root / "docs" / "match" / f"{address:08X}.md"
    emitted = (root / args.emit).resolve() if args.emit else None
    traces = list(traces)
    unit = getattr(args, "unit_diagnostics", None)
    unit = unit if isinstance(unit, UnitDiagnostics) else None

    def unit_finding(status, output):
        """the unit check's finding for a selector that filled `unit` and printed a MATCH verdict or did not
        refuse (it returned 0 or None), or None"""
        if not unit or status not in (0, None) and "verdict MATCH - byte identical" not in output:
            return None
        sources = sorted(root.joinpath("src").rglob(f"{address:08X}.c"))
        if len(sources) != 1:
            return "unit check: the unit check needs exactly one addressed source"
        compiled = unit.args
        return unit_compile_check(lambda: Runner(compiled.cc, getattr(compiled, "wsl", "Ubuntu"),
                                                 getattr(compiled, "wsl_path", DEFAULT_WSL_PATH),
                                                 root=str(root), timeout=SIGNED_REPLAY_TIMEOUT),
                                  compiled, root, address, sources[0].relative_to(root).as_posix(), unit.thumb,
                                  unit)

    def refuse_unit(finding, output):
        """remove what the selector wrote, print its output before its verdict, and refuse the source"""
        if not args.no_write:
            report.unlink(missing_ok=True)
        if emitted is not None:
            emitted.unlink(missing_ok=True)
        verdicts = [index for index, line in enumerate(output) if line.startswith("verdict ")]
        print("\n".join(output[:verdicts[0]] if verdicts else output))
        sys.exit(f"source    IMPLAUSIBLE\nverdict NOT VERIFIED - the source fails the unit check\n\n"
                 f"plausibility findings:\n  {finding}")

    if not records and not traces:
        # a non-user keeps the selector's own output and return value; only a
        # source edited after the check (one that may now use the object) is refused
        captured = io.StringIO()
        try:
            if unit is None:
                status = issue(root, address, args)
            else:
                # held back until the unit check has judged the source
                with contextlib.redirect_stdout(captured):
                    status = issue(root, address, args)
        except BaseException:
            sys.stdout.write(captured.getvalue())
            raise
        try:
            unchanged = source is not None and source_fingerprint(root, address) == source and \
                not plausibility.allowlisted_volatile_used(root, address)
        except (OSError, ValueError):
            unchanged = False
        if not unchanged:
            sys.stdout.write(captured.getvalue())
            if status == 0:
                if not args.no_write:
                    report.unlink(missing_ok=True)
                if emitted is not None:
                    emitted.unlink(missing_ok=True)
            sys.exit("allowlisted volatile check is stale: source or headers changed during "
                     "verification; re-run match.py")
        finding = unit_finding(status, captured.getvalue().splitlines())
        if finding:
            refuse_unit(finding, captured.getvalue().splitlines())
        sys.stdout.write(captured.getvalue())
        carry_standing_premise(root, report, address, args, status, emitted)
        return status
    if args.label:
        sys.exit("allowlisted volatile records need the unlabelled report" if records else
                 "inert test trace records need the unlabelled report")
    captured = io.StringIO()
    try:
        with contextlib.redirect_stdout(captured):
            status = issue(root, address, args)
    except BaseException:
        sys.stdout.write(captured.getvalue())
        raise
    output = captured.getvalue().splitlines()
    try:
        if status != 0:
            raise ValueError("the selector did not verify the source")
        verdicts = [index for index, line in enumerate(output) if line.startswith("verdict ")]
        if len(verdicts) != 1 or output[verdicts[0]] != "verdict MATCH - byte identical":
            raise ValueError("the selector printed no single MATCH verdict")
        if not args.no_write:
            text = report.read_bytes().decode("utf-8")
            carried = carry_trace_records(carry_volatile_records(text, records), traces)
            if carried != text:
                report.write_bytes(carried.encode("utf-8"))
        if source is None or source_fingerprint(root, address) != source:
            raise ValueError("source or headers changed during verification; re-run match.py")
    except (OSError, ValueError, UnicodeError) as error:
        if not args.no_write and status == 0:
            report.unlink(missing_ok=True)
        if emitted is not None and status == 0:
            emitted.unlink(missing_ok=True)
        if status != 0 and not records:
            # a refused selector printed no MATCH and wrote nothing to carry the records into: keep its diagnostics
            sys.stdout.write(captured.getvalue())
        sys.exit(f"allowlisted volatile records not carried: {error}" if records else
                 f"inert test trace records not carried: {error}")
    finding = unit_finding(status, output)
    if finding:
        refuse_unit(finding, output)
    carry_standing_premise(root, report, address, args, status, emitted)
    lines = [f"volatile{record.removeprefix('* allowlisted volatile').removeprefix(':')}"
             for record in records] + [traced_line(record) for record in traces]
    print("\n".join(output[:verdicts[0]] + lines + output[verdicts[0]:]))
    return status


def elf_image(object_data):
    """Read ARM ELF32 sections, symbols, and relocation-section metadata."""
    if object_data[:7] != b"\x7fELF\x01\x01\x01":
        raise ValueError("expected a little-endian ELF32 object")
    header = struct.unpack_from("<HHIIIIIHHHHHH", object_data, 16)
    object_type, machine = header[:2]
    section_offset, section_size, section_count, names_index = (
        header[5], header[10], header[11], header[12])
    if object_type not in (1, 2) or machine != 40 or section_size != 40:
        raise ValueError("expected an ARM relocatable or executable ELF32 object")
    sections = [struct.unpack_from("<IIIIIIIIII", object_data,
                                  section_offset + index * section_size)
                for index in range(section_count)]

    def section_data(section):
        if section[1] == 8:
            return b""
        start, size = section[4:6]
        result = object_data[start:start + size]
        if len(result) != size:
            raise ValueError("truncated ELF section")
        return result

    def string_at(strings, offset):
        if not 0 <= offset < len(strings):
            raise ValueError("invalid ELF string offset")
        return strings[offset:strings.index(b"\0", offset)].decode("ascii")

    section_names = section_data(sections[names_index])
    text_sections = [index for index, section in enumerate(sections)
                     if string_at(section_names, section[0]) == ".text"]
    if len(text_sections) != 1:
        raise ValueError("expected exactly one .text section")
    text_index = text_sections[0]
    symbol_tables = {}
    for table_index, section in enumerate(sections):
        if section[1] != 2:
            continue
        if section[9] != 16 or section[5] % 16:
            raise ValueError("invalid ELF symbol table")
        strings = section_data(sections[section[6]])
        symbol_data = section_data(section)
        symbols = []
        for offset in range(0, len(symbol_data), 16):
            symbol_name, value, size, info, visibility, section_index = (
                struct.unpack_from("<IIIBBH", symbol_data, offset))
            symbols.append({"name": string_at(strings, symbol_name), "value": value,
                            "size": size, "type": info & 15, "bind": info >> 4,
                            "section": section_index})
        symbol_tables[table_index] = symbols
    return {"type": object_type, "sections": sections,
            "section_data": [section_data(section) for section in sections],
            "text_index": text_index, "text": section_data(sections[text_index]),
            "section_names": [string_at(section_names, section[0]) for section in sections],
            "symbol_tables": symbol_tables,
            "symbols": [symbol for symbols in symbol_tables.values() for symbol in symbols],
            "relocations": [index for index, section in enumerate(sections)
                            if section[1] in (4, 9) and section[5]]}


def function_record(image, name, address, thumb):
    matches = [symbol for symbol in image["symbols"] if symbol["name"] == name]
    if len(matches) != 1:
        raise ValueError(f"expected exactly one ELF function named {name}")
    symbol = matches[0]
    if symbol["type"] != 2 or symbol["section"] != image["text_index"] or not symbol["size"]:
        raise ValueError(f"{name} is not a sized .text function")
    start = symbol["value"] & ~1
    if bool(symbol["value"] & 1) != thumb:
        raise ValueError(f"{name} ELF instruction mode does not match requested mode")
    if start % 4 != address % 4 or address % (2 if thumb else 4):
        raise ValueError(f"{name} ELF and ROM alignment differ")
    base = image["sections"][image["text_index"]][3] if image["type"] == 2 else 0
    offset = start - base
    if offset < 0 or offset + symbol["size"] > len(image["text"]):
        raise ValueError(f"{name} extends beyond .text")
    return symbol, offset


def function_bytes(object_data, text_data, name, address, thumb):
    """Read the complete named function, including its pool, from ARM ELF32."""
    image = elf_image(object_data)
    if image["type"] != 1:
        raise ValueError("expected an ARM relocatable ELF32 object")
    if image["text"] != text_data:
        raise ValueError("objcopy output does not equal ELF .text")
    if image["relocations"]:
        raise ValueError("unresolved relocations: link the object before comparing ROM bytes")
    symbol, offset = function_record(image, name, address, thumb)
    return text_data[offset:offset + symbol["size"]]


def allocated_text_only(image):
    for index, section in enumerate(image["sections"]):
        if section[2] & 2 and section[5] and index != image["text_index"]:
            raise ValueError("unexpected nonempty allocated section")
    text_section = image["sections"][image["text_index"]]
    if text_section[1] != 1 or text_section[2] & 7 != 6:
        raise ValueError("expected read-only executable .text")


def parse_data_symbols(snapshot):
    if snapshot is None:
        return {}

    def unique_members(pairs):
        result = {}
        for name, value in pairs:
            if name in result:
                raise ValueError("duplicate data symbol name")
            result[name] = value
        return result

    document = json.loads(snapshot, object_pairs_hook=unique_members)
    if not isinstance(document, dict):
        raise ValueError("data symbol mapping must be an object")
    symbols = {}
    for name, value in document.items():
        if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name) or \
                name.startswith(("func_", "_call_via_")) or \
                name in ("__udivsi3", "__modsi3", "__umodsi3", "__ashldi3", "__lshrdi3", "__divsi3", "__div0") or name in software_double.OPERATIONS or name in software_double.WIDE_OPERATIONS or name in software_float.OPERATIONS or \
                not isinstance(value, str) or not re.fullmatch(r"0x[0-9A-Fa-f]{8}", value):
            raise ValueError("invalid data symbol name or absolute address")
        if is_udivsi3_address(int(value, 16)) or modsi3.reserved(int(value, 16)) or \
                divsi3.reserved(int(value, 16)) or umodsi3.reserved(int(value, 16)) or ashldi3.reserved(int(value, 16)) or software_double.reserved(int(value, 16)) or software_float.reserved(int(value, 16)):
            raise ValueError("division runtime cannot be bound as data")
        if rom_mirror.mirror(int(value, 16)):
            raise ValueError("a data symbol names a ROM wait-state mirror, not its canonical ROM address")
        symbols[name] = int(value, 16)
    return symbols


def function_address_target(name, entries, address, size, rom_size):
    match = re.fullmatch(r"func_([0-9A-F]{8})", name)
    if match is None:
        raise ValueError("function address requires a canonical addressed function")
    target = int(match[1], 16)
    if is_udivsi3_address(target) or modsi3.reserved(target) or divsi3.reserved(target) or umodsi3.reserved(target) or ashldi3.reserved(target) or software_double.reserved(target) or software_float.reserved(target):
        raise ValueError("division runtime requires its canonical versioned proof")
    if target in RUNTIME_HELPERS.values():
        raise Refusal("function-address evidence does not support runtime call thunks")
    candidates = [entry for entry in entries
                  if int(entry["rom"], 16) & ~1 == target & ~1]
    if target % 2 or len(candidates) != 1 or candidates[0].get("mode") != "thumb" or \
            int(candidates[0]["rom"], 16) != target or \
            not ROM_BASE <= target <= ROM_BASE + rom_size - 2:
        raise ValueError("function address is unknown, ambiguous, misaligned, or not Thumb ROM code")
    if address <= target < address + size:
        raise ValueError("self or intra-function addresses are unsupported")
    return target


def call_bindings(image, name, address, mapping, rom_size,
                   rom_image=b'', data_mapping=None, function_relocations=None,
                   switch_relocations=None, allow_switch_data=False, udivsi3_bindings=None,
                   allow_preloaded_switch=False, modsi3_bindings=None, divsi3_bindings=None,
                   double_bindings=None, double_index=None, function_thunks=False, *,
                   allow_switch_constants=False, umodsi3_bindings=None,
                   ashldi3_bindings=None, ashldi3_index=None, float_bindings=None, float_index=None,
                   allow_double_data=False, signed_runtime_profile=None, unsigned_runtime_profile=None, thunk_pool_words=5, umod_r1_profile=None, multiple_switch_profile=None,
                   allow_self_call=False, switch_interposed_pool=False, unsigned_thunk_profile=None,
                   switch_function_literals=False, switch_thunks=None, function_literal_thunks=False,
                   readonly_initializer=None, owner_switch_thunks=False,
                   owner_switch_tables=False, owner_switch_literals=False):
    """Bind external Thumb calls and explicitly mapped absolute data words.

    owner_switch_thunks, main's retried default link only (owner_switch_thunk_profile.link_retries) and
    the owner switch frame thunks schema's replay, admits a canonical thunk beside the owner's own table
    outside the division leaf retry; every other link keeps that refusal.

    owner_switch_literals, main's retried default link only (owner_switch_literal_profile.link_retries)
    and the replay of a report that states that rule, admits function literals beside the owner's own
    table; every other link keeps the switch clause's literal refusal.

    function_literal_thunks (the default path only, call_via_target_profile T1) lets a caller
    with function literals and no switch keep its canonical `_call_via_rN` calls; the proofs
    that follow decide them.

    readonly_initializer (the default path only, readonly_initializer_profile) is an empty dict
    that collects the binding of the object's one plain `.rodata` initialiser to the ROM bytes its
    literal words address, and lets the compiler's `memcpy` bind to the pinned copy helper; None
    keeps the `.text`-only refusal.

    allow_self_call admits `bl <own entry>` relocations against the function's
    own complete defined symbol; the call binds to this same verified symbol,
    not to an unproved callee.  Every other caller keeps the refusal.
    """
    owner_literals.check_link(owner_switch_literals, switch_function_literals, switch_thunks, function_thunks,
                              owner_switch_thunks)
    if type(allow_self_call) is not bool:
        raise ValueError("self-call opt-in must be Boolean")
    check_switch_function_opt_in(switch_function_literals, allow_switch_data, function_thunks,
                                 function_relocations, switch_relocations)
    check_switch_thunk_opt_in(switch_thunks, allow_switch_data, function_thunks, switch_function_literals,
                              allow_switch_constants, multiple_switch_profile, double_bindings,
                              signed_runtime_profile, unsigned_runtime_profile, umod_r1_profile,
                              unsigned_thunk_profile)
    check_switch_pool_opt_in(switch_interposed_pool, allow_switch_data,
                             function_thunks, allow_switch_constants, multiple_switch_profile,
                             double_bindings, signed_runtime_profile, unsigned_runtime_profile,
                             umod_r1_profile, unsigned_thunk_profile)
    if multiple_switch_profile is not None:
        from multiple_switch_owner_prerequisite import check_context
        check_context(multiple_switch_profile, switch_relocations,
            (data_mapping, function_relocations, udivsi3_bindings, modsi3_bindings, divsi3_bindings,
             double_bindings, umodsi3_bindings, ashldi3_bindings, float_bindings,
             signed_runtime_profile, unsigned_runtime_profile, umod_r1_profile, double_index, ashldi3_index, float_index,
             unsigned_thunk_profile),
            (allow_switch_data, allow_preloaded_switch, allow_switch_constants,
             function_thunks, allow_double_data), thunk_pool_words)
    function_thunk.check_pool_opt_in(thunk_pool_words, function_thunks)
    if umod_r1_profile is not None:
        from umod_r1_thunk_profile import check_link_context
        check_link_context(umod_r1_profile, function_thunks, thunk_pool_words,
            function_relocations, switch_relocations, umodsi3_bindings,
            (allow_switch_data, allow_preloaded_switch, allow_switch_constants, allow_double_data),
            (udivsi3_bindings, modsi3_bindings, divsi3_bindings, double_bindings,
             ashldi3_bindings, float_bindings, signed_runtime_profile, unsigned_runtime_profile,
             unsigned_thunk_profile))
    if unsigned_thunk_profile is not None:
        from unsigned_thunk_profile import check_link_context as check_unsigned_thunk_context
        check_unsigned_thunk_context(unsigned_thunk_profile, function_thunks, thunk_pool_words,
            function_relocations, switch_relocations, udivsi3_bindings, umodsi3_bindings,
            (allow_switch_data, allow_preloaded_switch, allow_switch_constants, allow_double_data),
            (modsi3_bindings, divsi3_bindings, double_bindings, ashldi3_bindings, float_bindings,
             signed_runtime_profile, unsigned_runtime_profile, umod_r1_profile,
             double_index, ashldi3_index, float_index))
    from switch_constants_profile import check_opt_in
    check_opt_in(allow_switch_constants, switch_relocations, data_mapping,
                 function_relocations, allow_switch_data, udivsi3_bindings,
                 allow_preloaded_switch, modsi3_bindings, divsi3_bindings,
                 double_bindings, double_index, function_thunks, umodsi3_bindings,
                 ashldi3_bindings, ashldi3_index, float_bindings, float_index)
    unsigned_divmod.check_link_selector(unsigned_runtime_profile, udivsi3_bindings, umodsi3_bindings,
        (data_mapping, function_relocations, switch_relocations, modsi3_bindings, divsi3_bindings,
         double_bindings, double_index, ashldi3_bindings, ashldi3_index, float_bindings, float_index,
         signed_runtime_profile, umod_r1_profile, unsigned_thunk_profile),
        (allow_switch_data, allow_preloaded_switch, allow_switch_constants, function_thunks, allow_double_data))
    if signed_runtime_profile is not None and (
            signed_runtime_profile not in signed_divmod.SCHEMAS or
            type(divsi3_bindings) is not dict or type(modsi3_bindings) is not dict or
            data_mapping is not None or function_relocations is not None or switch_relocations is not None or
            allow_switch_data or allow_preloaded_switch or allow_switch_constants or function_thunks or
            any(value is not None for value in (udivsi3_bindings, double_bindings, double_index,
                umodsi3_bindings, ashldi3_bindings, ashldi3_index, float_bindings, float_index)) or allow_double_data):
        raise ValueError('signed divmod linking requires its isolated canonical selector')
    if image["type"] != 1 or mapping is None:
        raise ValueError("linked calls require a relocatable object and config/functions.json")
    if type(function_thunks) is not bool or function_thunks and (
            function_relocations is None or allow_switch_data or
            allow_preloaded_switch or udivsi3_bindings is not None and unsigned_thunk_profile is None or
            modsi3_bindings is not None or
            divsi3_bindings is not None or double_bindings is not None or double_index is not None):
        raise ValueError("function thunks require isolated typed function bindings")
    if type(allow_switch_data) is not bool:
        raise ValueError("switch-data binding opt-in must be Boolean")
    if type(allow_preloaded_switch) is not bool:
        raise ValueError("preloaded-switch binding opt-in must be Boolean")
    if function_relocations is not None and \
            (not isinstance(function_relocations, dict) or function_relocations):
        raise ValueError("function-address bindings require an empty collection")
    if switch_relocations is not None and \
            (not isinstance(switch_relocations, dict) or switch_relocations):
        raise ValueError("switch bindings require an empty collection")
    if udivsi3_bindings is not None and \
            (not isinstance(udivsi3_bindings, dict) or udivsi3_bindings):
        raise ValueError("division bindings require an empty collection")
    if modsi3_bindings is not None and \
            (not isinstance(modsi3_bindings, dict) or modsi3_bindings):
        raise ValueError("signed remainder bindings require an empty collection")
    if divsi3_bindings is not None and (not isinstance(divsi3_bindings, dict) or divsi3_bindings):
        raise ValueError("signed quotient bindings require an empty collection")
    if umodsi3_bindings is not None and (type(umodsi3_bindings) is not dict or umodsi3_bindings):
        raise ValueError("unsigned remainder bindings require an empty collection")
    if ashldi3_bindings is not None and (type(ashldi3_bindings) is not dict or ashldi3_bindings):
        raise ValueError("ashldi3 bindings require an empty collection")
    if ashldi3_index is not None and ashldi3_bindings is None:
        raise ValueError("ashldi3 index requires its binding context")
    if float_bindings is not None and (type(float_bindings) is not dict or float_bindings):
        raise ValueError("software-float bindings require an empty collection")
    if float_index is not None and float_bindings is None:
        raise ValueError("software-float index requires its binding context")
    if type(allow_double_data) is not bool or allow_double_data and \
            (double_bindings is None or data_mapping is None):
        raise ValueError("software-double data requires isolated explicit call and object mappings")
    if double_bindings is not None:
        if not isinstance(double_bindings, dict) or double_bindings or \
                data_mapping is not None and not allow_double_data or \
                function_relocations is not None or allow_switch_data or \
                allow_preloaded_switch or udivsi3_bindings is not None or divsi3_bindings is not None or \
                float_bindings is not None:
            raise ValueError("software double requires isolated empty call bindings")
        software_double.verify_identity(rom_image, mapping, double_index)
    elif double_index is not None:
        raise ValueError("software-double index requires its binding context")
    readonly_opted = readonly.opted_in(readonly_initializer)
    rodata = readonly.section(image, allocated_text_only) if readonly_opted else allocated_text_only(image)
    readonly_sites = {}
    symbol, offset = function_record(image, name, address, True)
    functions = [item for item in image["symbols"] if item["type"] == 2 and item["section"]]
    padding = image["text"][symbol["size"]:]
    thumb_padding = symbol["size"] % 4 == 2 and padding == b"\xc0\x46"
    if functions != [symbol] or offset or len(image["text"]) - symbol["size"] > 3 or \
            any(padding) and not thumb_padding:
        raise ValueError("linked calls require one complete function without helpers or extra text")
    entries = json.loads(mapping)
    if not isinstance(entries, list):
        raise ValueError("function mapping must be a list")
    decoder = Cs(CS_ARCH_ARM, CS_MODE_THUMB)
    decoder.detail = True
    calls = {}
    targets = {}
    data_relocations = {}
    data_symbols = parse_data_symbols(data_mapping)
    occupied = set()
    # Compiler __modsi3 sites bound for the default path's leaf summary retry only.
    leaf_remainders = {}
    for section_index in image["relocations"]:
        section = image["sections"][section_index]
        if section[1] != 9 or section[7] != image["text_index"] or \
                section[9] != 8 or section[5] % 8:
            raise ValueError("unsupported linked relocation section")
        symbols = image["symbol_tables"].get(section[6])
        if symbols is None:
            raise ValueError("relocation has no symbol table")
        for position in range(0, section[5], 8):
            relocation, info = struct.unpack_from("<II", image["section_data"][section_index], position)
            if info & 255 not in (2, 10) or info >> 8 >= len(symbols):
                raise ValueError("only R_ARM_THM_CALL and mapped R_ARM_ABS32 relocations are supported")
            target_symbol = symbols[info >> 8]
            if info & 255 == 2:
                target_name = target_symbol["name"]
                addend = readonly.site(rodata, target_symbol, image, relocation, symbol["size"], address, occupied)
                if addend is not None:
                    readonly_sites[relocation] = addend
                    continue
                if target_symbol["section"] and switch_relocations is not None:
                    section_symbols = [item for item in image["symbols"]
                                       if item["type"] == 3 and
                                       item["section"] == image["text_index"]]
                    if target_symbol["type"] != 3 or target_symbol["bind"] != 0 or \
                            target_symbol["section"] != image["text_index"] or \
                            target_symbol["value"] or target_name or \
                            section_symbols != [target_symbol]:
                        raise ValueError("switch relocation requires one zero-valued local .text section symbol")
                    if relocation < 0 or (address + relocation) % 4 or \
                            relocation + 4 > symbol["size"]:
                        raise ValueError("switch relocation must cover an aligned complete word")
                    addend = struct.unpack_from("<I", image["text"], relocation)[0]
                    if addend % 2 or addend + 2 > symbol["size"]:
                        raise ValueError("switch relocation target is outside its function or odd")
                    positions = set(range(relocation, relocation + 4))
                    if positions & occupied:
                        raise ValueError("overlapping switch or call relocations")
                    occupied.update(positions)
                    switch_relocations[relocation] = addend
                    continue
                if target_name.startswith("func_"):
                    if function_relocations is None:
                        raise ValueError("function addresses require their versioned proof profile")
                    if target_symbol["section"] or target_symbol["bind"] != 1 or \
                            target_symbol["type"] not in (0, 2) or target_symbol["value"] or \
                            sum(item["name"] == target_name for item in image["symbols"]) != 1:
                        raise ValueError("function address must name an undefined global function")
                    target = function_address_target(target_name, entries, address,
                                                     symbol["size"], rom_size)
                    if (address + relocation) % 4 or relocation + 4 > symbol["size"]:
                        raise ValueError("function relocation must cover an aligned complete literal word")
                    if struct.unpack_from("<I", image["text"], relocation)[0]:
                        raise ValueError("function address addends must be zero")
                    positions = set(range(relocation, relocation + 4))
                    if positions & occupied:
                        raise ValueError("overlapping function, data or call relocations")
                    occupied.update(positions)
                    function_relocations[relocation] = (target_name, target | 1)
                    targets[target_name] = target
                    continue
                if target_symbol["section"] or target_symbol["bind"] != 1 or \
                        target_symbol["type"] not in (0, 1) or target_name not in data_symbols:
                    raise ValueError("data target must be an undefined mapped object")
                if (address + relocation) % 4 or relocation + 4 > symbol["size"]:
                    raise ValueError("data relocation must cover an aligned complete literal word")
                target = data_symbols[target_name]
                addend = struct.unpack_from("<i", image["text"], relocation)[0]
                value = target + addend
                if not 0 <= value <= 0xFFFFFFFF or address <= rom_mirror.canonical(value) < address + symbol["size"]:
                    raise ValueError("data relocation overflows or references its own function")
                if is_udivsi3_address(value) or modsi3.reserved(value) or divsi3.reserved(value) or umodsi3.reserved(value) or ashldi3.reserved(value) or software_double.reserved(value) or software_float.reserved(value):
                    raise ValueError("division runtime cannot be bound through a data addend")
                positions = set(range(relocation, relocation + 4))
                if positions & occupied:
                    raise ValueError("overlapping data or call relocations")
                occupied.update(positions)
                data_relocations[relocation] = (target_name, value)
                targets[target_name] = target
                continue
            match = re.fullmatch(r"func_([0-9A-F]{8})", target_symbol["name"])
            helper = RUNTIME_HELPERS.get(target_symbol["name"])
            division = target_symbol["name"] == "__udivsi3"
            left_shift = target_symbol["name"] in ("__ashldi3", "__lshrdi3")
            unsigned_remainder = target_symbol["name"] == "__umodsi3"
            quotient = target_symbol["name"] == "__divsi3"
            remainder = target_symbol["name"] in ("__modsi3", modsi3.ADDRESSED_NAME)
            # The default-path leaf retry binds every compiler runtime it summarises here.
            leaf_runtime = remainder_leaf.active() and target_symbol["name"] in remainder_leaf.names()
            if leaf_runtime:
                division = remainder = quotient = unsigned_remainder = False
            compiler_memcpy = readonly_opted and target_symbol["name"] == "memcpy"
            own_entry = allow_self_call and target_symbol["name"] == name and \
                target_symbol["section"] == image["text_index"] and target_symbol["value"] == symbol["value"] and \
                target_symbol["bind"] == 1 and target_symbol["type"] == 2 and \
                sum(item["name"] == name for item in image["symbols"]) == 1
            double_target = software_double.call_target(target_symbol["name"], address, address + relocation)
            double_operation = target_symbol["name"] in software_double.OPERATIONS or (
                double_bindings is not None and double_target is not None)
            float_operation = target_symbol["name"] in software_float.OPERATIONS and not (
                double_operation and double_bindings is not None)
            if float_operation:
                if float_bindings is None:
                    raise ValueError("software float requires its canonical target-machine profile")
                if target_symbol["section"] or target_symbol["bind"] != 1 or \
                        target_symbol["type"] not in (0, 2) or target_symbol["value"] or \
                        sum(item["name"] == target_symbol["name"] for item in image["symbols"]) != 1:
                    raise ValueError("software float requires one undefined global function symbol")
                software_float.verify_identity(rom_image, mapping, float_index)
                target = software_float.OPERATIONS[target_symbol["name"]]
                candidates = []
            elif left_shift:
                if ashldi3_bindings is None:
                    raise ValueError("ashldi3 requires its canonical target-machine profile")
                if target_symbol["section"] or target_symbol["bind"] != 1 or \
                        target_symbol["type"] not in (0, 2) or target_symbol["value"] or \
                        sum(item["name"] == target_symbol["name"] for item in image["symbols"]) != 1:
                    raise ValueError("ashldi3 requires one undefined global function symbol")
                shift = ashldi3.for_bindings({address + relocation: target_symbol["name"]})
                shift.verify_identity(rom_image, mapping, ashldi3_index)
                target = shift.ADDRESS
                candidates = []
            elif double_operation:
                if double_bindings is None:
                    raise ValueError("software double requires its explicit canonical profile")
                if target_symbol["section"] or target_symbol["bind"] != 1 or \
                        target_symbol["type"] not in (0, 2) or target_symbol["value"] or \
                        sum(item["name"] == target_symbol["name"] for item in image["symbols"]) != 1:
                    raise ValueError("software double requires one undefined global function symbol")
                target = double_target
                candidates = []
            elif leaf_runtime:
                # The default-path retry: compiler runtimes only, summarised by the buffer walk.
                if double_bindings is not None or modsi3_bindings:
                    raise ValueError("signed remainder leaf summary binds only compiler __modsi3 calls")
                if target_symbol["section"] or target_symbol["bind"] != 1 or \
                        target_symbol["type"] not in (0, 2) or target_symbol["value"] or \
                        sum(item["name"] == target_symbol["name"] for item in image["symbols"]) != 1:
                    raise ValueError("signed remainder requires one undefined global function symbol"
                                     if target_symbol["name"] == remainder_leaf.NAME else
                                     "division leaf runtime requires one undefined global function symbol")
                remainder_leaf.verify_identity(target_symbol["name"], rom_image, mapping)
                target = remainder_leaf.ENTRIES[target_symbol["name"]]
                candidates = []
            elif unsigned_remainder:
                if umodsi3_bindings is None:
                    raise ValueError("unsigned remainder requires its canonical constant-divisor profile")
                if target_symbol["section"] or target_symbol["bind"] != 1 or \
                        target_symbol["type"] not in (0, 2) or target_symbol["value"] or \
                        sum(item["name"] == "__umodsi3" for item in image["symbols"]) != 1:
                    raise ValueError("unsigned remainder requires one undefined global function symbol")
                umodsi3.verify_identity(rom_image, mapping)
                target = umodsi3.ADDRESS
                candidates = []
            elif quotient:
                if divsi3_bindings is None:
                    raise ValueError("signed quotient requires its canonical positive-constant profile")
                if target_symbol["section"] or target_symbol["bind"] != 1 or \
                        target_symbol["type"] not in (0, 2) or target_symbol["value"] or \
                        sum(item["name"] == "__divsi3" for item in image["symbols"]) != 1:
                    raise ValueError("signed quotient requires one undefined global function symbol")
                divsi3.verify_identity(rom_image, mapping)
                target = divsi3.ADDRESS
                candidates = []
            elif remainder:
                if remainder_leaf.active():
                    # Only the addressed spelling reaches here in the retry, which binds compiler names.
                    raise ValueError("signed remainder leaf summary binds only compiler __modsi3 calls")
                elif modsi3_bindings is None:
                    raise ValueError("signed remainder requires its isolated binding profile")
                if double_bindings is not None and target_symbol["name"] != "__modsi3":
                    raise ValueError("software-double composition requires canonical __modsi3 provenance")
                if target_symbol["section"] or target_symbol["bind"] != 1 or \
                        target_symbol["type"] not in (0, 2) or target_symbol["value"] or \
                        sum(item["name"] == target_symbol["name"] for item in image["symbols"]) != 1:
                    raise ValueError("signed remainder requires one undefined global function symbol")
                modsi3.verify_identity(rom_image, mapping)
                target = modsi3.ADDRESS
                candidates = []
            elif division:
                if udivsi3_bindings is None:
                    raise ValueError("division runtime requires its versioned proof profile")
                if target_symbol["section"] or target_symbol["bind"] != 1 or \
                        target_symbol["type"] not in (0, 2) or target_symbol["value"] or \
                        sum(item["name"] == "__udivsi3" for item in image["symbols"]) != 1:
                    raise ValueError("division call requires one undefined global function symbol")
                verify_udivsi3_identity(rom_image, mapping)
                target = UDIVSI3_ADDRESS
                candidates = []
            elif compiler_memcpy:
                # readonly_initializer_profile: the compiler's memcpy is the pinned copy helper
                target = readonly.memcpy_target(image, target_symbol, rom_image)
                candidates = []
            elif helper is not None:
                # agbcc's _call_via_rN: a real call, through a thunk we verify
                if target_symbol["section"] or target_symbol["bind"] != 1:
                    raise ValueError("call helper must be an undefined symbol")
                target = helper
                if not thunk_is_call_via(rom_image, target,
                                         int(target_symbol["name"][len("_call_via_r"):])):
                    raise ValueError("call helper does not match its thunk in the ROM")
                candidates = []
                if not ROM_BASE <= target < ROM_BASE + len(rom_image):
                    raise ValueError("call target is outside the ROM")
            else:
                if not match or not own_entry and (target_symbol["section"] or
                        target_symbol["bind"] != 1 or target_symbol["type"] not in (0, 2)):
                    raise ValueError("call target must be an undefined addressed function")
                target = int(match[1], 16)
                if own_entry and target != address:
                    raise ValueError("self call must name the exact function entry")
                if is_udivsi3_address(target) or modsi3.reserved(target) or divsi3.reserved(target) or umodsi3.reserved(target) or ashldi3.reserved(target) or software_double.reserved(target) or software_float.reserved(target):
                    raise ValueError("division runtime requires its canonical compiler alias")
                candidates = []
            for entry in entries:
                try:
                    entry_address = int(entry["rom"], 16)
                except (KeyError, TypeError, ValueError):
                    continue
                if entry_address & ~1 == target & ~1:
                    candidates.append(entry)
            if helper is None and (target % 2 or len(candidates) != 1 or \
                    candidates[0].get("mode") != "thumb" or \
                    int(candidates[0]["rom"], 16) != target or \
                    not ROM_BASE <= target < ROM_BASE + rom_size):
                # No arbitrary region cap: config/functions.json already reaches
                # well past 0x08150000 (0x080D2E24 is indexed), so the old
                # min(rom_size, 0x150000) rejected legitimate call targets.
                # Uniqueness, exact address, Thumb mode and ROM bounds are the
                # real checks.
                raise ValueError("call target is unknown, ambiguous, misaligned, or not Thumb ROM code")
            if address <= target < address + symbol["size"] and not (own_entry and target == address):
                raise ValueError("recursive or intra-function calls are unsupported")
            instruction = next(decoder.disasm(image["text"][relocation:relocation + 4],
                                             address + relocation, count=1), None)
            if relocation % 2 or relocation + 4 > symbol["size"] or instruction is None or \
                    instruction.id != ARM_INS_BL or instruction.size != 4:
                raise ValueError("call relocation does not cover a Thumb BL instruction")
            if leaf_runtime:
                if len(instruction.operands) != 1 or instruction.operands[0].type != ARM_OP_IMM or \
                        instruction.operands[0].imm != address + relocation:
                    raise ValueError("division call relocation has a noncanonical addend")
                leaf_remainders[address + relocation] = target_symbol["name"]
            elif division or remainder or quotient or double_operation or unsigned_remainder or left_shift or float_operation:
                if len(instruction.operands) != 1 or instruction.operands[0].type != ARM_OP_IMM or \
                        instruction.operands[0].imm != address + relocation:
                    raise ValueError("division call relocation has a noncanonical addend")
                bindings = (float_bindings if float_operation else ashldi3_bindings if left_shift else umodsi3_bindings if unsigned_remainder else
                            double_bindings if double_operation else divsi3_bindings if quotient else
                            modsi3_bindings if remainder else udivsi3_bindings)
                bindings[address + relocation] = target_symbol["name"]
            positions = set(range(relocation, relocation + 4))
            if positions & occupied:
                raise ValueError("overlapping call relocations")
            occupied.update(positions)
            calls[address + relocation] = target
            if not own_entry:
                targets[target_symbol["name"]] = target
    if rodata is not None:
        readonly.bind(image, address, rom_image, readonly_sites, readonly_initializer)
    if leaf_remainders and (udivsi3_bindings or divsi3_bindings or umodsi3_bindings or ashldi3_bindings or
                            float_bindings or double_bindings is not None or
                            function_relocations and not remainder_leaf.LITERALS.enabled or
                            function_thunks or signed_runtime_profile is not None):
        # Function literals join the retry on the function-literal buffer proofs (remainder_leaf.LITERALS).
        raise ValueError("signed remainder leaf summary excludes other runtimes and function-thunk profiles"
                         if remainder_leaf.LITERALS.enabled else
                         "signed remainder leaf summary excludes other runtimes and function literals")
    if signed_runtime_profile is not None and (not divsi3_bindings or not modsi3_bindings or
            set(modsi3_bindings.values()) != {'__modsi3'}):
        raise ValueError('signed divmod requires both canonical original runtime relocations')
    if unsigned_runtime_profile is not None:
        unsigned_divmod.require_calls(calls, udivsi3_bindings | umodsi3_bindings)
    if float_bindings:
        if udivsi3_bindings or modsi3_bindings or divsi3_bindings or umodsi3_bindings or ashldi3_bindings or \
                double_bindings is not None or function_relocations or switch_relocations or function_thunks or \
                any(target in RUNTIME_HELPERS.values() for target in targets.values()):
            raise ValueError("software float excludes other runtime, switch, function and thunk profiles")
        for target_name in set(targets) - {value[0] for value in data_relocations.values()}:
            definitions = [item for item in image["symbols"] if item["name"] == target_name]
            if len(definitions) != 1 or definitions[0]["value"] or definitions[0]["section"] or \
                    definitions[0]["bind"] != 1 or definitions[0]["type"] not in (0, 2):
                raise ValueError("software-float calls require unique undefined global functions")
    if ashldi3_bindings:
        shift = ashldi3.for_bindings(ashldi3_bindings)
        if any(target != shift.ADDRESS for target in calls.values()) or udivsi3_bindings or modsi3_bindings or divsi3_bindings or umodsi3_bindings or \
                double_bindings is not None or function_relocations or switch_relocations or function_thunks or \
                any(target in RUNTIME_HELPERS.values() for target in targets.values()):
            raise ValueError("ashldi3 excludes other runtime, switch, function and thunk profiles")
        for target_name in set(targets) - {value[0] for value in data_relocations.values()}:
            definitions = [item for item in image["symbols"] if item["name"] == target_name]
            if len(definitions) != 1 or definitions[0]["value"] or definitions[0]["section"] or \
                    definitions[0]["bind"] != 1 or definitions[0]["type"] not in (0, 2):
                raise ValueError("ashldi3 calls require unique undefined global functions")
    if umodsi3_bindings:
        if udivsi3_bindings and unsigned_runtime_profile is None and unsigned_thunk_profile is None or \
                modsi3_bindings or divsi3_bindings or double_bindings is not None or \
                (function_relocations or switch_relocations or function_thunks or
                 any(target in RUNTIME_HELPERS.values() for target in targets.values())) and \
                umod_r1_profile is None and unsigned_thunk_profile is None:
            raise ValueError("unsigned remainder excludes other runtime, switch, function and thunk profiles")
        for target_name in set(targets) - {value[0] for value in data_relocations.values()}:
            definitions = [item for item in image["symbols"] if item["name"] == target_name]
            if len(definitions) != 1 or definitions[0]["value"] or definitions[0]["section"] or \
                    definitions[0]["bind"] != 1 or definitions[0]["type"] not in (0, 2):
                raise ValueError("unsigned remainder calls require unique undefined global functions")
    if double_bindings is not None:
        if not double_bindings or data_relocations and not allow_double_data or \
                modsi3_bindings is not None and not modsi3_bindings or \
                any(target in RUNTIME_HELPERS.values() for target in targets.values()):
            raise ValueError("software double requires canonical operations and isolated typed data without thunks")
        for target_name in set(targets) - {binding[0] for binding in data_relocations.values()}:
            definitions = [item for item in image["symbols"] if item["name"] == target_name]
            if len(definitions) != 1 or definitions[0]["value"] or definitions[0]["section"] or \
                    definitions[0]["bind"] != 1 or definitions[0]["type"] not in (0, 2):
                raise ValueError("software-double calls require unique undefined global functions")
    if divsi3_bindings:
        if udivsi3_bindings or modsi3_bindings and signed_runtime_profile is None or data_relocations or function_relocations or \
                switch_relocations and not division_switches.POLICY.enabled or \
                any(target in RUNTIME_HELPERS.values() for target in targets.values()):
            raise ValueError("signed quotient excludes other runtime, literal, switch and thunk profiles")
        for target_name in targets:
            definitions = [item for item in image["symbols"] if item["name"] == target_name]
            if len(definitions) != 1 or definitions[0]["value"] or definitions[0]["section"] or \
                    definitions[0]["bind"] != 1 or definitions[0]["type"] not in (0, 2):
                raise ValueError("signed quotient calls require unique undefined global functions")
    if modsi3_bindings:
        aliases = set(modsi3_bindings.values())
        if aliases not in ({"__modsi3"}, {modsi3.ADDRESSED_NAME}) or \
                double_bindings is not None and aliases != {"__modsi3"} or \
                udivsi3_bindings or function_relocations or switch_relocations and double_bindings is None or \
                any(target in RUNTIME_HELPERS.values() for target in targets.values()) or \
                aliases == {modsi3.ADDRESSED_NAME} and data_relocations:
            raise ValueError("signed remainder excludes mixed aliases, addressed calls with data, and other profiles")
        for target_name in set(targets) - {value[0] for value in data_relocations.values()}:
            definitions = [item for item in image["symbols"] if item["name"] == target_name]
            if len(definitions) != 1 or definitions[0]["value"] or definitions[0]["section"] or \
                    definitions[0]["bind"] != 1 or definitions[0]["type"] not in (0, 2):
                raise ValueError("signed remainder calls require unique undefined globals")
    if udivsi3_bindings:
        if (data_relocations or function_relocations or switch_relocations or
                any(target in RUNTIME_HELPERS.values() for target in targets.values())) and unsigned_thunk_profile is None:
            raise ValueError("division evidence excludes literal, switch and thunk combinations")
        for target_name in set(targets) - {value[0] for value in data_relocations.values()}:
            definitions = [item for item in image["symbols"] if item["name"] == target_name]
            if len(definitions) != 1 or definitions[0]["value"] or \
                    definitions[0]["section"] or definitions[0]["bind"] != 1 or \
                    definitions[0]["type"] not in (0, 2):
                raise ValueError("division profile calls require unique undefined global functions")
    if type(function_literal_thunks) is not bool:
        raise ValueError("function-literal thunk opt-in must be Boolean")
    if not function_thunks and function_relocations and any(target in RUNTIME_HELPERS for target in targets) and \
            not (function_literal_thunks and call_via.POLICY.enabled and not switch_relocations and
                 switch_thunks is None):
        raise Refusal("function-address evidence does not support runtime call thunks")
    composed_thunks = set()
    if switch_thunks is not None:
        if not switch_relocations or not data_relocations or allow_switch_data is not True or \
                any(binding for binding in (
                    udivsi3_bindings, modsi3_bindings, divsi3_bindings, umodsi3_bindings,
                    ashldi3_bindings, float_bindings)):
            raise ValueError("switch thunks require a complete local switch, objects and no other runtime")
        composed_thunks = switch_data_thunks.check_link(switch_thunks, function_relocations, targets)
    if switch_relocations:
        if not function_thunks and ((data_relocations and not (
                allow_switch_data or double_bindings is not None and allow_double_data)) or
                function_relocations and not switch_function_literals and
                not owner_literals.link_admits(owner_switch_literals, function_relocations) or
                any(target in RUNTIME_HELPERS.values() and name not in composed_thunks and
                    not owner_thunks.link_admits(name, target, function_relocations, switch_thunks, function_thunks,
                                                 owner_switch_thunks)
                    for name, target in targets.items())):
            raise ValueError("switch evidence excludes object, callback and runtime-thunk bindings")
        data_names = {binding[0] for binding in data_relocations.values()}
        for target_name in targets:
            if target_name not in data_names and target_name not in composed_thunks and not (
                    target_name in leaf_remainders.values()) and not (
                    target_name == "memcpy") and not (    # bound above to the pinned copy helper, or refused there
                    owner_thunks.link_admits(target_name, targets[target_name], function_relocations, switch_thunks,
                                             function_thunks, owner_switch_thunks)) and not (
                    function_thunks and target_name in function_thunk.ALIASES) and not (
                    target_name == "__divsi3" and divsi3_bindings and division_switches.POLICY.enabled) and not (double_bindings is not None and
                    (software_double.call_target(target_name) is not None or target_name == "__modsi3")):
                function_address_target(target_name, entries, address, symbol["size"], rom_size)
            definitions = [item for item in image["symbols"] if item["name"] == target_name]
            if len(definitions) != 1 or definitions[0]["value"]:
                raise ValueError("switch calls require unique zero-valued undefined symbols")
        relocated = bytearray(image["text"][:symbol["size"]])
        for position, addend in switch_relocations.items():
            struct.pack_into("<I", relocated, position, address + addend)
        for position, (_, value) in data_relocations.items():
            struct.pack_into("<I", relocated, position, value)
        if function_thunks:
            from thunk_pool_switch import layout as pool_layout
            for position, (_, value) in function_relocations.items():
                struct.pack_into("<I", relocated, position, value)
            layout = pool_layout(bytes(relocated), address, switch_relocations, interposed_words=thunk_pool_words)
        else:
            layout = (switch_layout(bytes(relocated), address, switch_relocations)
                      if double_bindings is not None else selected_switch_layout(
                          bytes(relocated), address, switch_relocations,
                          data_relocations if data_relocations else None, allow_preloaded_switch,
                          allow_switch_constants=allow_switch_constants,
                          multiple_switch_profile=multiple_switch_profile,
                          interposed_pool=switch_interposed_pool, owner_switch_tables=owner_switch_tables))
        if "preload" in layout and calls:
            raise ValueError("preloaded switches do not support calls")
    if not (calls or data_relocations or function_relocations or switch_relocations) or \
            any(item["name"] and not item["section"] and item["name"] not in targets
                for item in image["symbols"]):
        raise ValueError("unresolved symbols outside the permitted bindings")
    if function_thunk.is_versioned(thunk_pool_words):
        function_thunk.verify_pool_calls(calls, thunk_pool_words)
        if not switch_relocations:
            raise ValueError(f"{function_thunk.policy_name(thunk_pool_words)} linking requires its complete local switch")
    function_thunk.verify_data_bindings(calls, data_relocations, data_symbols, entries)
    if umod_r1_profile is not None:
        from umod_r1_thunk_profile import check_link_bindings
        check_link_bindings(calls, targets, data_relocations, function_relocations, switch_relocations, umodsi3_bindings)
    if unsigned_thunk_profile is not None:
        from unsigned_thunk_profile import check_link_bindings as check_unsigned_thunk_bindings
        check_unsigned_thunk_bindings(calls, targets, data_relocations, function_relocations, switch_relocations,
                                      udivsi3_bindings, umodsi3_bindings)
    return calls, targets, data_relocations


def linked_function_bytes(original, linked, name, address, calls, targets, data_relocations=None,
                          function_relocations=None, switch_relocations=None,
                          allow_switch_data=False, udivsi3_bindings=None,
                          allow_preloaded_switch=False, modsi3_bindings=None, divsi3_bindings=None,
                          double_bindings=None, function_thunks=False, *,
                          allow_switch_constants=False, umodsi3_bindings=None, ashldi3_bindings=None, float_bindings=None,
                          allow_double_data=False, signed_runtime_profile=None, unsigned_runtime_profile=None, thunk_pool_words=5, umod_r1_profile=None, multiple_switch_profile=None,
                          switch_interposed_pool=False, unsigned_thunk_profile=None,
                          switch_function_literals=False, function_literal_thunks=False,
                          readonly_initializer=None, rom_image=b"", owner_switch_tables=False,
                          owner_switch_literals=False):
    """Validate exact placement and the linker's complete modification surface.

    readonly_initializer, a binding from readonly_initializer_profile, admits exactly its `.rodata`
    at its base, with each literal word linked to it."""
    check_switch_function_opt_in(switch_function_literals, allow_switch_data, function_thunks,
                                 function_relocations, switch_relocations)
    check_switch_pool_opt_in(switch_interposed_pool, allow_switch_data,
                             function_thunks, allow_switch_constants, multiple_switch_profile,
                             double_bindings, signed_runtime_profile, unsigned_runtime_profile,
                             umod_r1_profile, unsigned_thunk_profile)
    if multiple_switch_profile is not None:
        from multiple_switch_owner_prerequisite import check_context
        check_context(multiple_switch_profile, switch_relocations,
            (data_relocations, function_relocations, udivsi3_bindings, modsi3_bindings, divsi3_bindings,
             double_bindings, umodsi3_bindings, ashldi3_bindings, float_bindings,
             signed_runtime_profile, unsigned_runtime_profile, umod_r1_profile, unsigned_thunk_profile),
            (allow_switch_data, allow_preloaded_switch, allow_switch_constants,
             function_thunks, allow_double_data), thunk_pool_words)
    function_thunk.check_pool_opt_in(thunk_pool_words, function_thunks)
    unsigned_divmod.check_link_selector(unsigned_runtime_profile, udivsi3_bindings, umodsi3_bindings,
        (data_relocations or None, function_relocations or None, switch_relocations or None,
         modsi3_bindings, divsi3_bindings, double_bindings, ashldi3_bindings, float_bindings,
         signed_runtime_profile, umod_r1_profile, unsigned_thunk_profile),
        (allow_switch_data, allow_preloaded_switch, allow_switch_constants, function_thunks, allow_double_data))
    if unsigned_runtime_profile is not None:
        unsigned_divmod.require_calls(calls, udivsi3_bindings | umodsi3_bindings)
    if umod_r1_profile is not None:
        from umod_r1_thunk_profile import check_link_context
        check_link_context(umod_r1_profile, function_thunks, thunk_pool_words,
            function_relocations, switch_relocations, umodsi3_bindings,
            (allow_switch_data, allow_preloaded_switch, allow_switch_constants, allow_double_data),
            (udivsi3_bindings, modsi3_bindings, divsi3_bindings, double_bindings,
             ashldi3_bindings, float_bindings, signed_runtime_profile, unsigned_runtime_profile,
             unsigned_thunk_profile))
    if unsigned_thunk_profile is not None:
        from unsigned_thunk_profile import check_link_context as check_unsigned_thunk_context
        check_unsigned_thunk_context(unsigned_thunk_profile, function_thunks, thunk_pool_words,
            function_relocations, switch_relocations, udivsi3_bindings, umodsi3_bindings,
            (allow_switch_data, allow_preloaded_switch, allow_switch_constants, allow_double_data),
            (modsi3_bindings, divsi3_bindings, double_bindings, ashldi3_bindings, float_bindings,
             signed_runtime_profile, unsigned_runtime_profile, umod_r1_profile))
    if signed_runtime_profile is not None and (
            signed_runtime_profile not in signed_divmod.SCHEMAS or
            not divsi3_bindings or not modsi3_bindings or
            set(divsi3_bindings.values()) != {'__divsi3'} or
            set(modsi3_bindings.values()) != {'__modsi3'} or
            data_relocations or function_relocations or switch_relocations or
            allow_switch_data or allow_preloaded_switch or allow_switch_constants or function_thunks or
            any(value is not None for value in (udivsi3_bindings, double_bindings,
                umodsi3_bindings, ashldi3_bindings, float_bindings)) or allow_double_data):
        raise ValueError('linked signed divmod requires its isolated canonical selector')
    from switch_constants_profile import check_opt_in
    check_opt_in(allow_switch_constants, switch_relocations, data_relocations or None,
                 function_relocations, allow_switch_data, udivsi3_bindings,
                 allow_preloaded_switch, modsi3_bindings, divsi3_bindings,
                 double_bindings, function_thunks, umodsi3_bindings, ashldi3_bindings, float_bindings)
    if linked["type"] != 2 or linked["relocations"]:
        raise ValueError("expected an executable ELF without remaining relocations")
    readonly_words = set()
    if readonly_initializer:
        readonly.check_linked(linked, readonly_initializer, rom_image, readonly_words)
    else:
        allocated_text_only(linked)
    before, _ = function_record(original, name, address, True)
    after, offset = function_record(linked, name, address, True)
    if after["value"] != address | 1 or offset or after["size"] != before["size"] or \
            linked["sections"][linked["text_index"]][3] != address:
        raise ValueError("linked function address, mode, or size changed")
    if len(linked["text"]) != len(original["text"]):
        raise ValueError("linker added text or veneers")
    data_relocations = data_relocations or {}
    if double_bindings is not None and float_bindings is not None:
        raise ValueError("linked software float and double require isolated contexts")
    if type(allow_double_data) is not bool or allow_double_data and double_bindings is None:
        raise ValueError("linked software-double data requires its explicit runtime context")
    function_relocations = function_relocations or {}
    if function_thunks:
        if type(function_thunks) is not bool or \
                not any(name in function_thunk.ALIASES for name in targets) or \
                allow_switch_data or allow_preloaded_switch or udivsi3_bindings is not None and unsigned_thunk_profile is None or \
                modsi3_bindings is not None or divsi3_bindings is not None or double_bindings is not None:
            raise ValueError("linked function-thunk bindings are incomplete or mixed")
    elif function_relocations and any(name in RUNTIME_HELPERS for name in targets) and \
            not (function_literal_thunks is True and call_via.POLICY.enabled and not switch_relocations):
        raise ValueError("linked function literals exclude call thunks without their profile")
    switch_relocations = switch_relocations or {}
    if function_thunk.is_versioned(thunk_pool_words):
        function_thunk.verify_pool_calls(calls, thunk_pool_words)
        if not switch_relocations:
            raise ValueError(f"{function_thunk.policy_name(thunk_pool_words)} linking requires its complete local switch")
    float_targets = {name: target for name, target in targets.items()
                     if software_float.reserved(target) and not (
                         double_bindings is not None and software_double.shared_float_call(name, target) or
                         double_bindings is not None and software_double.wide_call(name, target) or
                         ashldi3_bindings and target == ashldi3.for_bindings(ashldi3_bindings).ADDRESS)}
    if float_targets:
        if type(float_bindings) is not dict or not float_bindings or \
                any(alias not in software_float.OPERATIONS or calls.get(site) != software_float.OPERATIONS[alias]
                    for site, alias in float_bindings.items()) or \
                float_targets != {alias: software_float.OPERATIONS[alias] for alias in float_bindings.values()} or \
                set(float_bindings) != {site for site, target in calls.items() if software_float.reserved(target)} or \
                udivsi3_bindings or modsi3_bindings or divsi3_bindings or umodsi3_bindings or ashldi3_bindings or \
                double_bindings is not None or function_relocations or switch_relocations or function_thunks or \
                any(target in RUNTIME_HELPERS.values() for target in targets.values()):
            raise ValueError("linked software-float bindings are incomplete or mixed")
    elif float_bindings:
        raise ValueError("software-float bindings have no linked runtime")
    shift = ashldi3.for_bindings(ashldi3_bindings) if ashldi3_bindings else ashldi3
    shift_targets = {name: target for name, target in targets.items() if shift.reserved(target)}
    if shift_targets:
        if any(target != shift.ADDRESS for target in calls.values()) or \
                shift_targets != {"__" + shift.NAME: shift.ADDRESS} or \
                type(ashldi3_bindings) is not dict or not ashldi3_bindings or \
                any(calls.get(site) != shift.ADDRESS
                    for site, alias in ashldi3_bindings.items()) or \
                set(ashldi3_bindings) != {site for site, target in calls.items() if shift.reserved(target)} or \
                udivsi3_bindings or modsi3_bindings or divsi3_bindings or umodsi3_bindings or \
                double_bindings is not None or function_relocations or switch_relocations or function_thunks or \
                any(target in RUNTIME_HELPERS.values() for target in targets.values()):
            raise ValueError("linked ashldi3 bindings are incomplete or mixed")
    elif ashldi3_bindings:
        raise ValueError("ashldi3 bindings have no linked runtime")
    if umod_r1_profile is not None:
        from umod_r1_thunk_profile import check_link_bindings
        check_link_bindings(calls, targets, data_relocations, function_relocations, switch_relocations, umodsi3_bindings)
    if unsigned_thunk_profile is not None:
        from unsigned_thunk_profile import check_link_bindings as check_unsigned_thunk_bindings
        check_unsigned_thunk_bindings(calls, targets, data_relocations, function_relocations, switch_relocations,
                                      udivsi3_bindings, umodsi3_bindings)
    # The default-path leaf retry's compiler runtimes are checked here, each at its pinned entry, and
    # leave the per-runtime checks below; every call into a pinned runtime span is an exact entry.
    runtime_targets = targets
    if remainder_leaf.active():
        division_targets = {name: target for name, target in targets.items()
                            if is_udivsi3_address(target) or modsi3.reserved(target) or
                            divsi3.reserved(target) or umodsi3.reserved(target)}
        if division_targets and (
                any(name not in remainder_leaf.names() or target != remainder_leaf.ENTRIES[name]
                    for name, target in division_targets.items()) or modsi3_bindings or
                double_bindings is not None or function_relocations and not remainder_leaf.LITERALS.enabled or
                any(target not in remainder_leaf.entries() for target in calls.values()
                    if is_udivsi3_address(target) or modsi3.reserved(target) or divsi3.reserved(target) or
                    umodsi3.reserved(target))):
            raise ValueError("linked signed remainder leaf bindings are incomplete or mixed")
        runtime_targets = {name: target for name, target in targets.items() if name not in division_targets}
    unsigned_remainder_targets = {name: target for name, target in runtime_targets.items()
                                  if umodsi3.reserved(target)}
    if unsigned_remainder_targets:
        if unsigned_remainder_targets != {"__umodsi3": umodsi3.ADDRESS} or \
                type(umodsi3_bindings) is not dict or not umodsi3_bindings or \
                any(alias != "__umodsi3" or calls.get(site) != umodsi3.ADDRESS
                    for site, alias in umodsi3_bindings.items()) or \
                set(umodsi3_bindings) != {site for site, target in calls.items() if umodsi3.reserved(target)} or \
                udivsi3_bindings and unsigned_runtime_profile is None and unsigned_thunk_profile is None or \
                modsi3_bindings or divsi3_bindings or double_bindings is not None or \
                (function_relocations or switch_relocations or function_thunks or
                 any(target in RUNTIME_HELPERS.values() for target in targets.values())) and \
                umod_r1_profile is None and unsigned_thunk_profile is None:
            raise ValueError("linked unsigned remainder bindings are incomplete or mixed")
    elif umodsi3_bindings:
        raise ValueError("unsigned remainder bindings have no linked runtime")
    double_targets = {name: target for name, target in targets.items()
                      if (software_double.reserved(target) or
                          double_bindings is not None and software_double.shared_division_call(name, target) or
                          double_bindings is not None and software_double.wide_call(name, target)) and not (
                          float_bindings is not None and software_double.shared_float_call(name, target) or
                          ashldi3_bindings and target == ashldi3.for_bindings(ashldi3_bindings).ADDRESS)}
    if double_targets:
        if not isinstance(double_bindings, dict) or not double_bindings or \
                any(calls.get(site) is None or calls[site] != software_double.call_target(alias, address, site)
                    for site, alias in double_bindings.items()) or \
                double_targets != {alias: calls[site] for site, alias in double_bindings.items()} or \
                set(double_bindings) != {site for site, target in calls.items() if software_double.reserved(target) or
                                             target in software_double.DIVISION_OPERATION.values() or
                                             target in software_double.WIDE_OPERATIONS.values()} or \
                udivsi3_bindings or divsi3_bindings or \
                modsi3_bindings is not None and not modsi3_bindings or \
                data_relocations and not allow_double_data or \
                function_relocations or allow_switch_data or allow_preloaded_switch or \
                any(target in RUNTIME_HELPERS.values() for target in targets.values()):
            raise ValueError("linked software-double bindings are incomplete or mixed")
    elif double_bindings is not None:
        raise ValueError("software-double bindings have no linked runtime")
    quotient_targets = {name: target for name, target in runtime_targets.items()
                        if divsi3.reserved(target) and not (double_bindings is not None and
                            software_double.shared_division_call(name, target))}
    if quotient_targets:
        if quotient_targets != {"__divsi3": divsi3.ADDRESS} or \
                not isinstance(divsi3_bindings, dict) or not divsi3_bindings or \
                any(alias != "__divsi3" or calls.get(site) != divsi3.ADDRESS
                    for site, alias in divsi3_bindings.items()) or \
                set(divsi3_bindings) != {site for site, target in calls.items() if divsi3.reserved(target)} or \
                udivsi3_bindings or modsi3_bindings and signed_runtime_profile is None or data_relocations or function_relocations or \
                switch_relocations and not division_switches.POLICY.enabled or \
                any(target in RUNTIME_HELPERS.values() for target in targets.values()):
            raise ValueError("linked signed quotient bindings are incomplete or mixed")
    elif divsi3_bindings:
        raise ValueError("signed quotient bindings have no linked runtime")
    remainder_targets = {name: target for name, target in runtime_targets.items() if modsi3.reserved(target)}
    if remainder_targets:
        if not isinstance(modsi3_bindings, dict) or not modsi3_bindings or \
                set(modsi3_bindings.values()) not in ({"__modsi3"}, {modsi3.ADDRESSED_NAME}) or \
                double_bindings is not None and set(modsi3_bindings.values()) != {"__modsi3"} or \
                remainder_targets != {next(iter(modsi3_bindings.values())): modsi3.ADDRESS} or \
                any(calls.get(site) != modsi3.ADDRESS for site in modsi3_bindings) or \
                set(modsi3_bindings) != {site for site, target in calls.items()
                                         if modsi3.reserved(target)} or \
                udivsi3_bindings or function_relocations or switch_relocations and double_bindings is None or \
                any(target in RUNTIME_HELPERS.values() for target in targets.values()) or \
                modsi3.ADDRESSED_NAME in remainder_targets and data_relocations:
            raise ValueError("linked signed remainder bindings are incomplete or mixed")
    elif modsi3_bindings:
        raise ValueError("signed remainder bindings have no linked runtime")
    if "__udivsi3" in runtime_targets:
        if not isinstance(udivsi3_bindings, dict) or not udivsi3_bindings or \
                runtime_targets["__udivsi3"] != UDIVSI3_ADDRESS or \
                any(alias != "__udivsi3" or calls.get(site) != UDIVSI3_ADDRESS
                    for site, alias in udivsi3_bindings.items()) or \
                set(udivsi3_bindings) != {site for site, target in calls.items()
                                          if target == UDIVSI3_ADDRESS} or \
                data_relocations and unsigned_thunk_profile is None or function_relocations or switch_relocations:
            raise ValueError("linked division call bindings are incomplete or mixed")
    elif udivsi3_bindings:
        raise ValueError("division bindings have no linked runtime")
    if any(is_udivsi3_address(target) and
           (target_name != "__udivsi3" or target != UDIVSI3_ADDRESS or not udivsi3_bindings)
           for target_name, target in runtime_targets.items()) or \
            udivsi3_bindings and unsigned_thunk_profile is None and \
            any(target in RUNTIME_HELPERS.values() for target in targets.values()):
        raise ValueError("linked division aliases or thunk combinations are unsupported")
    if type(allow_switch_data) is not bool:
        raise ValueError("switch-data binding opt-in must be Boolean")
    if type(allow_preloaded_switch) is not bool:
        raise ValueError("preloaded-switch binding opt-in must be Boolean")
    if switch_relocations and not function_thunks and ((data_relocations and not (
            allow_switch_data or double_bindings is not None and allow_double_data)) or
            function_relocations and not switch_function_literals and
            not owner_literals.link_admits(owner_switch_literals, function_relocations)):
        raise ValueError("switch evidence cannot combine literal binding profiles")
    if switch_relocations:
        section_symbols = [item for item in linked["symbols"]
                           if item["type"] == 3 and item["section"] == linked["text_index"]]
        if len(section_symbols) != 1 or section_symbols[0]["value"] != address or \
                section_symbols[0]["bind"] != 0 or section_symbols[0]["name"]:
            raise ValueError("linked switch section lost its local .text identity")
    function_names = {binding[0] for binding in function_relocations.values()}
    data_names = {binding[0] for binding in data_relocations.values()}
    expected_functions = {name} | (set(targets) - data_names)
    actual_functions = [item["name"] for item in linked["symbols"] if item["type"] == 2]
    if len(actual_functions) != len(expected_functions) or set(actual_functions) != expected_functions:
        raise ValueError("unexpected linked function or veneer symbol")
    actual_objects = [item["name"] for item in linked["symbols"] if item["type"] == 1]
    if len(actual_objects) != len(data_names) or set(actual_objects) != data_names:
        raise ValueError("unexpected linked object symbol")
    for target_name, target in targets.items():
        definitions = [item for item in linked["symbols"] if item["name"] == target_name]
        expected_type = 1 if target_name in data_names else 2
        expected_value = target if target_name in data_names else target | 1
        if len(definitions) != 1 or definitions[0]["type"] != expected_type or \
                definitions[0]["section"] != 0xFFF1 or definitions[0]["value"] != expected_value or \
                (target_name in function_names or switch_relocations or udivsi3_bindings or
                 modsi3_bindings or divsi3_bindings or double_bindings or umodsi3_bindings or ashldi3_bindings or float_bindings) and \
                definitions[0]["bind"] != 1:
            raise ValueError("linked target lost its absolute symbol type or address")
    if any(item["name"] and not item["section"] for item in linked["symbols"]):
        raise ValueError("linked ELF retains undefined symbols")
    if any(re.fullmatch(r"\$a(?:\..*)?", item["name"]) for item in linked["symbols"]):
        raise ValueError("linked text contains an ARM mode mapping")
    patched = {position for call in calls for position in range(call - address, call - address + 4)}
    patched.update(readonly_words)
    for relocation, (_, value) in data_relocations.items():
        if struct.unpack_from("<I", linked["text"], relocation)[0] != value:
            raise ValueError("linked data word does not equal its mapped address and addend")
        patched.update(range(relocation, relocation + 4))
    for relocation, (target_name, value) in function_relocations.items():
        if value != targets[target_name] | 1 or \
                struct.unpack_from("<I", linked["text"], relocation)[0] != value:
            raise ValueError("linked function word does not equal its mapped Thumb address")
        patched.update(range(relocation, relocation + 4))
    for relocation, addend in switch_relocations.items():
        if struct.unpack_from("<I", original["text"], relocation)[0] != addend or \
                struct.unpack_from("<I", linked["text"], relocation)[0] != address + addend:
            raise ValueError("linked switch word does not equal its local section address")
        patched.update(range(relocation, relocation + 4))
    if switch_relocations:
        if function_thunks:
            from thunk_pool_switch import layout as pool_layout
            layout = pool_layout(linked["text"][:after["size"]], address, switch_relocations,
                                 interposed_words=thunk_pool_words)
            # The original local section words grant only this finite table.
            # Prove all case/guard edges, literal roles and frame/return joins
            # against the fully linked complete symbol, not linear decoding.
            verify_leaf_instructions(linked["text"][:after["size"]], address, True, calls,
                                     function_thunk_context={"pool_switch": switch_relocations,
                                         **({"interposed_words": thunk_pool_words}
                                            if function_thunk.is_versioned(thunk_pool_words) else {})})
        else:
            layout = (switch_layout(linked["text"][:after["size"]], address, switch_relocations)
                      if double_bindings is not None else selected_switch_layout(
                          linked["text"][:after["size"]], address, switch_relocations,
                          data_relocations if data_relocations else None, allow_preloaded_switch,
                          allow_switch_constants=allow_switch_constants,
                          multiple_switch_profile=multiple_switch_profile,
                          interposed_pool=switch_interposed_pool,
                          owner_switch_tables=owner_switch_tables))
        if "preload" in layout and calls:
            raise ValueError("preloaded switches do not support calls")
    if any(before_byte != after_byte and position not in patched
           for position, (before_byte, after_byte)
           in enumerate(zip(original["text"], linked["text"]))):
        raise ValueError("linker changed bytes outside permitted relocations")
    return linked["text"][:after["size"]]


def link_typed_targets(runner, workspace, args, name, address, targets, data_names, *, libgcc_divdi3_table=False,
                       readonly_initializer=None):
    """Link an authenticated symbol plan and compare objcopy output with the executable ELF.

    readonly_initializer, a binding from readonly_initializer_profile, places `.rodata` at its base."""
    readonly_script = ""
    if libgcc_divdi3_table:
        import libgcc_divdi3 as division
        if (address, name, targets, data_names) != (division.ADDRESS, "func_08142280", division.TARGETS, set()) or \
                readonly_initializer:
            raise ValueError("private libgcc division table requires its original owner and helpers")
        readonly_script = f".rodata 0x{division.TABLE:08X} : {{ *(.rodata) }} "
    elif readonly_initializer:
        readonly_script = readonly.linker_line(readonly_initializer)
    definitions = [".syntax unified", ".thumb"]
    for target_name, target in sorted(targets.items()):
        if target_name in data_names:
            definitions.extend((f".global {target_name}", f".type {target_name}, %object",
                                f".set {target_name}, 0x{target:08X}"))
        else:
            definitions.extend((f".global {target_name}", f".type {target_name}, %function",
                                f".thumb_set {target_name}, 0x{target | 1:08X}"))
    runner.write_text(f"{workspace}/f.known.s", "\n".join(definitions) + "\n")
    script = (f"SECTIONS {{ .text 0x{address:08X} : {{ *(.text) *(.glue_7) *(.glue_7t) }} "
              f"{readonly_script}"
              ".data 0 : { *(.data) } .bss 0 : { *(.bss) } "
              ".ARM.attributes 0 : { *(.ARM.attributes) } "
              ".unexpected 0 : { *(.vfp11_veneer) *(.v4_bx) *(.iplt) *(.igot.plt) } "
              ".rel.iplt 0 : { *(.rel.iplt) } "
              "ASSERT(SIZEOF(.unexpected) == 0, \"unexpected linker stubs\") "
              "ASSERT(SIZEOF(.rel.iplt) == 0, \"unexpected dynamic relocations\") "
              "/DISCARD/ : { *(.comment) *(.note.GNU-stack) } }")
    runner.write_text(f"{workspace}/f.ld", script)
    quoted = shlex.quote(workspace)
    runner.sh(f"export TMPDIR={quoted}; {args.assembler} -mthumb-interwork "
              f"{quoted}/f.known.s -o {quoted}/f.known.o")
    runner.sh(f"export TMPDIR={quoted}; {args.linker} --fatal-warnings --no-undefined "
              f"--no-relax --orphan-handling=error -T {quoted}/f.ld -e {name} "
              f"{quoted}/f.o {quoted}/f.known.o -o {quoted}/f.elf")
    runner.sh(f"{args.objcopy} -O binary --only-section=.text {quoted}/f.elf {quoted}/f.linked.bin")
    linked = elf_image(runner.read_binary(f"{workspace}/f.elf"))
    if runner.read_binary(f"{workspace}/f.linked.bin") != linked["text"]:
        raise ValueError("objcopy output does not equal linked ELF .text")
    return linked


def link_calls(runner, workspace, args, original, address, mapping, rom_size,
               rom_image=b'', data_mapping=None, function_relocations=None, switch_relocations=None,
               allow_switch_data=False, udivsi3_bindings=None, allow_preloaded_switch=False,
               modsi3_bindings=None, divsi3_bindings=None, double_bindings=None, double_index=None,
               function_thunks=False, *, allow_switch_constants=False, umodsi3_bindings=None,
               ashldi3_bindings=None, ashldi3_index=None, float_bindings=None, float_index=None,
               allow_double_data=False, signed_runtime_profile=None, unsigned_runtime_profile=None, thunk_pool_words=5, umod_r1_profile=None,
               allow_self_call=False, switch_interposed_pool=False, unsigned_thunk_profile=None,
               switch_function_literals=False, switch_thunks=None, function_literal_thunks=False,
               readonly_initializer=None, owner_switch_thunks=False,
               owner_switch_tables=False, owner_switch_literals=False):
    function_thunk.check_pool_opt_in(thunk_pool_words, function_thunks)
    if umod_r1_profile is not None:
        from umod_r1_thunk_profile import check_link_context
        check_link_context(umod_r1_profile, function_thunks, thunk_pool_words,
            function_relocations, switch_relocations, umodsi3_bindings,
            (allow_switch_data, allow_preloaded_switch, allow_switch_constants, allow_double_data),
            (udivsi3_bindings, modsi3_bindings, divsi3_bindings, double_bindings,
             ashldi3_bindings, float_bindings, signed_runtime_profile, unsigned_runtime_profile,
             unsigned_thunk_profile))
    if unsigned_thunk_profile is not None:
        from unsigned_thunk_profile import check_link_context as check_unsigned_thunk_context
        check_unsigned_thunk_context(unsigned_thunk_profile, function_thunks, thunk_pool_words,
            function_relocations, switch_relocations, udivsi3_bindings, umodsi3_bindings,
            (allow_switch_data, allow_preloaded_switch, allow_switch_constants, allow_double_data),
            (modsi3_bindings, divsi3_bindings, double_bindings, ashldi3_bindings, float_bindings,
             signed_runtime_profile, unsigned_runtime_profile, umod_r1_profile,
             double_index, ashldi3_index, float_index))
    name = f"func_{address:08X}"
    calls, targets, data_relocations = call_bindings(original, name, address, mapping,
                                                    rom_size, rom_image, data_mapping,
                                                    function_relocations, switch_relocations,
                                                    allow_switch_data, udivsi3_bindings,
                                                    allow_preloaded_switch, modsi3_bindings, divsi3_bindings,
                                                    double_bindings, double_index, function_thunks,
                                                    allow_switch_constants=allow_switch_constants,
                                                    umodsi3_bindings=umodsi3_bindings,
                                                    ashldi3_bindings=ashldi3_bindings, ashldi3_index=ashldi3_index,
                                                    float_bindings=float_bindings, float_index=float_index,
                                                    allow_double_data=allow_double_data,
                                                    signed_runtime_profile=signed_runtime_profile,
                                  unsigned_runtime_profile=unsigned_runtime_profile,
                                                    thunk_pool_words=thunk_pool_words, umod_r1_profile=umod_r1_profile,
                                                    allow_self_call=allow_self_call,
                                                    switch_interposed_pool=switch_interposed_pool,
                                                    unsigned_thunk_profile=unsigned_thunk_profile,
                                                    switch_function_literals=switch_function_literals,
                                                    switch_thunks=switch_thunks,
                                                    function_literal_thunks=function_literal_thunks,
                                                    readonly_initializer=readonly_initializer,
                                                    owner_switch_thunks=owner_switch_thunks,
                                                    owner_switch_tables=owner_switch_tables,
                                                    owner_switch_literals=owner_switch_literals)
    data_names = {binding[0] for binding in data_relocations.values()}
    linked = link_typed_targets(runner, workspace, args, name, address, targets, data_names,
                                readonly_initializer=readonly_initializer)
    return (linked_function_bytes(original, linked, name, address, calls, targets,
                                  data_relocations, function_relocations, switch_relocations,
                                  allow_switch_data, udivsi3_bindings, allow_preloaded_switch,
                                  modsi3_bindings, divsi3_bindings, double_bindings, function_thunks,
                                  allow_switch_constants=allow_switch_constants,
                                  umodsi3_bindings=umodsi3_bindings,
                                  ashldi3_bindings=ashldi3_bindings, float_bindings=float_bindings,
                                  allow_double_data=allow_double_data,
                                  signed_runtime_profile=signed_runtime_profile,
                                  unsigned_runtime_profile=unsigned_runtime_profile,
                                  thunk_pool_words=thunk_pool_words, umod_r1_profile=umod_r1_profile,
                                  switch_interposed_pool=switch_interposed_pool,
                                  unsigned_thunk_profile=unsigned_thunk_profile,
                                  switch_function_literals=switch_function_literals,
                                  function_literal_thunks=function_literal_thunks,
                                  readonly_initializer=readonly_initializer, rom_image=rom_image,
                                  owner_switch_tables=owner_switch_tables,
                                  owner_switch_literals=owner_switch_literals),
            calls, data_relocations)


def verify_data_literals(instructions, address, data_relocations):
    literals = {((instruction.address + 4) & ~3) + operand.mem.disp
                for instruction in instructions for operand in instruction.operands
                if instruction.mnemonic == "ldr" and operand.type == ARM_OP_MEM and
                operand.mem.base == ARM_REG_PC and not operand.mem.index}
    if any(address + relocation not in literals for relocation in data_relocations):
        raise ValueError("data relocation is not a reachable PC-relative literal-pool load")


_addressed_replay_active = ContextVar("addressed_remainder_replay_active", default=False)


def verify_addressed_modsi3_source(root, address, data, rom, mapping, source_digest, framed):
    if _addressed_replay_active.get():
        raise ValueError("recursive addressed-runtime replay is unsupported")
    token = _addressed_replay_active.set(True)
    try:
        root = Path(root)
        candidates = list((root / "src").rglob(f"{address:08X}.c"))
        if len(candidates) != 1 or source_fingerprint(root, address) != source_digest or \
                mapping_snapshot(root) != mapping:
            raise ValueError("addressed-runtime replay inputs differ")
        selected_rom = report_rom_path(root)
        if Path(selected_rom).read_bytes() != rom:
            raise ValueError("addressed-runtime replay ROM differs")
        args = argparse.Namespace(cc=DEFAULT_CC, cpp=DEFAULT_CPP, assembler=DEFAULT_AS,
                                  objcopy=DEFAULT_OBJCOPY, linker=DEFAULT_LD, flags=DEFAULT_FLAGS)
        (root / "build").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="ffta_replay_", dir=root / "build") as directory:
            captured = Path(directory)
            for path in source_paths(root, address):
                destination = captured / path.relative_to(root)
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(path.read_bytes())
            if source_fingerprint(captured, address) != source_digest:
                raise ValueError("addressed-runtime source snapshot differs")
            runner = Runner(DEFAULT_CC, "Ubuntu", DEFAULT_WSL_PATH, root=captured)
            with runner.workspace() as workspace:
                _, _, original = compile_object(
                    runner, workspace, args, captured, address,
                    candidates[0].relative_to(root).as_posix())
                bindings = {}
                got, calls, literals = link_calls(
                    runner, workspace, args, original, address, mapping, len(rom), rom,
                    modsi3_bindings=bindings)
                if not bindings or set(bindings.values()) != {modsi3.ADDRESSED_NAME} or \
                        literals or got != data:
                    raise ValueError("legacy remainder lacks fresh canonical addressed-call provenance")
                instructions = verify_leaf_instructions(
                    got, address, True, calls, modsi3_context=(rom, mapping, bindings))
                if uses_stack_frame(instructions) != framed:
                    raise ValueError("addressed-runtime replay frame profile differs")
            checker = Path(__file__).resolve().with_name("plausible.py")
            result = subprocess.run([sys.executable, str(checker), "--quiet", "--addr",
                                     f"0x{address:08X}", "--json"] +
                                    [str(path) for path in source_paths(captured, address)],
                                    capture_output=True, text=True)
            # the report this replays says `hand-asm allow list: not listed`, so the
            # fresh checker must find no allow entry as well as no findings
            findings, allowed = plausibility_result(result, address)
            if findings or allowed is not None or source_fingerprint(captured, address) != source_digest:
                raise ValueError("addressed-runtime snapshot changed or source is implausible or allow-listed")
        if source_fingerprint(root, address) != source_digest or \
                mapping_snapshot(root) != mapping or report_rom_path(root) != selected_rom or \
                Path(selected_rom).read_bytes() != rom:
            raise ValueError("addressed-runtime replay inputs changed")
        return instructions
    finally:
        _addressed_replay_active.reset(token)


def verify_divsi3(data, address, rom, mapping, manifest, *, selector=None):
    divsi3.schema(selector)
    framed = selector == divsi3.FRAMED_SELECTOR
    relocations = division_switches.relocations(manifest, data, address)
    fields = {"runtime", "calls", "divisors"} | ({"frame"} if framed else set()) | \
        ({"switch"} if relocations is not None else set())
    if not isinstance(manifest, dict) or set(manifest) != fields or \
            framed and manifest.get("frame") is not True or \
            manifest["runtime"] != divsi3.RUNTIME or \
            not isinstance(manifest["calls"], list) or not isinstance(manifest["divisors"], list):
        raise ValueError("invalid signed quotient manifest")
    divsi3.verify_identity(rom, mapping)
    entries = json.loads(mapping)
    calls, bindings = {}, {}
    previous = -4
    for record in manifest["calls"]:
        if not isinstance(record, list) or len(record) != 2:
            raise ValueError("invalid signed quotient call binding")
        offset, name = record
        if type(offset) is not int or not isinstance(name, str) or offset % 2 or \
                offset < previous + 4 or offset < 0 or offset + 4 > len(data):
            raise ValueError("signed quotient calls must be ordered nonoverlapping instructions")
        previous = offset
        if name == "__divsi3":
            calls[address + offset] = divsi3.ADDRESS
            bindings[address + offset] = name
        else:
            calls[address + offset] = function_address_target(name, entries, address, len(data), len(rom))
    expected = {}
    previous = -1
    for record in manifest["divisors"]:
        if not isinstance(record, list) or len(record) != 2:
            raise ValueError("invalid signed quotient divisor binding")
        offset, divisor = record
        if type(offset) is not int or offset <= previous or address + offset not in bindings or \
                type(divisor) is not int or not 1 <= divisor <= 0x7FFFFFFF:
            raise ValueError("signed quotient divisors must be ordered positive signed32 constants")
        previous = offset
        expected[address + offset] = divisor
    if not bindings or set(expected) != set(bindings):
        raise ValueError("signed quotient divisors must cover every runtime call exactly once")
    observed = {}
    instructions = verify_leaf_instructions(
        data, address, True, calls, divsi3_context=(rom, mapping, bindings, observed),
        signed_quotient_profile=selector, switch_relocations=relocations)
    if observed != expected:
        raise ValueError("signed quotient divisors disagree with final incoming CFG facts")
    return instructions


_signed_replay_active = ContextVar("signed_quotient_replay_active", default=False)


def verify_divsi3_source(root, address, data, rom, mapping, source_digest, manifest, *, selector=None):
    divsi3.schema(selector)
    if _signed_replay_active.get():
        raise ValueError("recursive signed quotient replay is unsupported")
    token = _signed_replay_active.set(True)
    try:
        root = Path(root)
        candidates = list((root / "src").rglob(f"{address:08X}.c"))
        if len(candidates) != 1 or source_fingerprint(root, address) != source_digest or \
                mapping_snapshot(root) != mapping:
            raise ValueError("signed quotient replay inputs differ")
        selected_rom = report_rom_path(root)
        if Path(selected_rom).read_bytes() != rom:
            raise ValueError("signed quotient replay ROM differs")
        args = argparse.Namespace(cc=DEFAULT_CC, cpp=DEFAULT_CPP, assembler=DEFAULT_AS,
                                  objcopy=DEFAULT_OBJCOPY, linker=DEFAULT_LD, flags=DEFAULT_FLAGS)
        (root / "build").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="ffta_signed_replay_", dir=root / "build") as directory:
            captured = Path(directory)
            for path in source_paths(root, address):
                destination = captured / path.relative_to(root)
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(path.read_bytes())
            if source_fingerprint(captured, address) != source_digest:
                raise ValueError("signed quotient source capture differs")
            runner = Runner(DEFAULT_CC, "Ubuntu", DEFAULT_WSL_PATH, root=captured,
                            timeout=SIGNED_REPLAY_TIMEOUT)
            with runner.workspace() as workspace:
                _, _, original = compile_object(runner, workspace, args, captured, address,
                                                 candidates[0].relative_to(root).as_posix())
                bindings, switches = {}, {}
                got, calls, literals = link_calls(runner, workspace, args, original, address,
                                                  mapping, len(rom), rom, divsi3_bindings=bindings,
                                                  switch_relocations=switches)
                fresh_calls = [[site - address, bindings.get(site, f"func_{target:08X}")]
                               for site, target in sorted(calls.items())]
                # The fresh ELF's switch relocations are the manifest's, exactly.
                saved_switch = manifest.get("switch", {"relocations": []})
                if not bindings or set(bindings.values()) != {"__divsi3"} or literals or \
                        got != data or fresh_calls != manifest.get("calls") or \
                        not isinstance(saved_switch, dict) or \
                        sorted([offset, addend] for offset, addend in switches.items()) != \
                        saved_switch.get("relocations"):
                    raise ValueError("signed quotient lacks fresh canonical ELF provenance")
                instructions = verify_divsi3(got, address, rom, mapping, manifest, selector=selector)
            checker = Path(__file__).resolve().with_name("plausible.py")
            result = _run_replay_process(
                [sys.executable, str(checker), "--quiet", "--addr", f"0x{address:08X}", "--json"] +
                [str(path) for path in source_paths(captured, address)], captured, SIGNED_REPLAY_TIMEOUT)
            # the report this replays says `hand-asm allow list: not listed`, so the
            # fresh checker must find no allow entry as well as no findings
            findings, allowed = plausibility_result(result, address)
            if findings or allowed is not None or source_fingerprint(captured, address) != source_digest:
                raise ValueError("signed quotient captured source changed, is implausible or is allow-listed")
        if source_fingerprint(root, address) != source_digest or mapping_snapshot(root) != mapping or \
                report_rom_path(root) != selected_rom or Path(selected_rom).read_bytes() != rom:
            raise ValueError("signed quotient replay inputs changed")
        return instructions
    finally:
        _signed_replay_active.reset(token)


_unsigned_quotient_replay_active = ContextVar("unsigned_quotient_replay_active", default=False)


def verify_udivsi3_source(root, address, data, rom, mapping, source_digest, manifest, *, selector=None):
    udivsi3_schema(selector)
    if _unsigned_quotient_replay_active.get():
        raise ValueError("recursive unsigned quotient replay is unsupported")
    token = _unsigned_quotient_replay_active.set(True)
    try:
        root = Path(root)
        candidates = list((root / "src").rglob(f"{address:08X}.c"))
        if len(candidates) != 1 or source_fingerprint(root, address) != source_digest or \
                mapping_snapshot(root) != mapping:
            raise ValueError("unsigned quotient replay inputs differ")
        selected_rom = report_rom_path(root)
        if Path(selected_rom).read_bytes() != rom:
            raise ValueError("unsigned quotient replay ROM differs")
        args = argparse.Namespace(cc=DEFAULT_CC, cpp=DEFAULT_CPP, assembler=DEFAULT_AS,
                                  objcopy=DEFAULT_OBJCOPY, linker=DEFAULT_LD, flags=DEFAULT_FLAGS)
        (root / "build").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="ffta_unsigned_quotient_replay_", dir=root / "build") as directory:
            captured = Path(directory)
            for path in source_paths(root, address):
                destination = captured / path.relative_to(root)
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(path.read_bytes())
            if source_fingerprint(captured, address) != source_digest:
                raise ValueError("unsigned quotient source capture differs")
            runner = Runner(DEFAULT_CC, "Ubuntu", DEFAULT_WSL_PATH, root=captured,
                            timeout=SIGNED_REPLAY_TIMEOUT)
            with runner.workspace() as workspace:
                _, _, original = compile_object(runner, workspace, args, captured, address,
                                                 candidates[0].relative_to(root).as_posix())
                bindings = {}
                got, calls, literals = link_calls(runner, workspace, args, original, address,
                                                  mapping, len(rom), rom, udivsi3_bindings=bindings)
                fresh_calls = [[site - address, bindings.get(site, f"func_{target:08X}")]
                               for site, target in sorted(calls.items())]
                if not bindings or set(bindings.values()) != {"__udivsi3"} or literals or \
                        got != data or fresh_calls != manifest.get("calls"):
                    raise ValueError("unsigned quotient lacks fresh canonical ELF provenance")
                instructions = verify_udivsi3(got, address, rom, mapping, manifest, selector=selector)
            checker = Path(__file__).resolve().with_name("plausible.py")
            result = _run_replay_process(
                [sys.executable, str(checker), "--quiet", "--addr", f"0x{address:08X}", "--json"] +
                [str(path) for path in source_paths(captured, address)], captured, SIGNED_REPLAY_TIMEOUT)
            # the report this replays says `hand-asm allow list: not listed`, so the
            # fresh checker must find no allow entry as well as no findings
            findings, allowed = plausibility_result(result, address)
            if findings or allowed is not None or source_fingerprint(captured, address) != source_digest:
                raise ValueError("unsigned quotient captured source changed, is implausible or is allow-listed")
        if source_fingerprint(root, address) != source_digest or mapping_snapshot(root) != mapping or \
                report_rom_path(root) != selected_rom or Path(selected_rom).read_bytes() != rom:
            raise ValueError("unsigned quotient replay inputs changed")
        return instructions
    finally:
        _unsigned_quotient_replay_active.reset(token)


_unsigned_remainder_replay_active = ContextVar("unsigned_remainder_replay_active", default=False)


def verify_umodsi3_source(root, address, data, rom, mapping, data_mapping, source_digest, manifest):
    if _unsigned_remainder_replay_active.get():
        raise ValueError("recursive unsigned remainder replay is unsupported")
    token = _unsigned_remainder_replay_active.set(True)
    try:
        root = Path(root)
        candidates = list((root / "src").rglob(f"{address:08X}.c"))
        if len(candidates) != 1 or source_fingerprint(root, address) != source_digest or \
                mapping_snapshot(root) != mapping or data_snapshot(root) != data_mapping:
            raise ValueError("unsigned remainder replay inputs differ")
        selected_rom = report_rom_path(root)
        if Path(selected_rom).read_bytes() != rom:
            raise ValueError("unsigned remainder replay ROM differs")
        args = argparse.Namespace(cc=DEFAULT_CC, cpp=DEFAULT_CPP, assembler=DEFAULT_AS,
                                  objcopy=DEFAULT_OBJCOPY, linker=DEFAULT_LD, flags=DEFAULT_FLAGS)
        (root / "build").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="ffta_unsigned_remainder_replay_", dir=root / "build") as directory:
            captured = Path(directory)
            for path in source_paths(root, address):
                destination = captured / path.relative_to(root)
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(path.read_bytes())
            if source_fingerprint(captured, address) != source_digest:
                raise ValueError("unsigned remainder source capture differs")
            runner = Runner(DEFAULT_CC, "Ubuntu", DEFAULT_WSL_PATH, root=captured,
                            timeout=SIGNED_REPLAY_TIMEOUT)
            with runner.workspace() as workspace:
                _, _, original = compile_object(runner, workspace, args, captured, address,
                                                 candidates[0].relative_to(root).as_posix())
                bindings = {}
                got, calls, literals = link_calls(runner, workspace, args, original, address,
                                                  mapping, len(rom), rom, data_mapping=data_mapping,
                                                  umodsi3_bindings=bindings)
                objects = parse_data_symbols(data_mapping) if literals else {}
                fresh_data = [[offset, name, value - objects[name]]
                              for offset, (name, value) in sorted(literals.items())]
                fresh_calls = [[site - address, bindings.get(site, f"func_{target:08X}")]
                               for site, target in sorted(calls.items())]
                if not bindings or set(bindings.values()) != {"__umodsi3"} or \
                        got != data or fresh_calls != manifest.get("calls") or fresh_data != manifest.get("data"):
                    raise ValueError("unsigned remainder lacks fresh canonical ELF provenance")
                instructions = umodsi3.verify(got, address, rom, mapping, data_mapping, manifest)
            checker = Path(__file__).resolve().with_name("plausible.py")
            result = _run_replay_process(
                [sys.executable, str(checker), "--quiet", "--addr", f"0x{address:08X}", "--json"] +
                [str(path) for path in source_paths(captured, address)], captured, SIGNED_REPLAY_TIMEOUT)
            # the report this replays says `hand-asm allow list: not listed`, so the
            # fresh checker must find no allow entry as well as no findings
            findings, allowed = plausibility_result(result, address)
            if findings or allowed is not None or source_fingerprint(captured, address) != source_digest:
                raise ValueError("unsigned remainder captured source changed, is implausible or is allow-listed")
        if source_fingerprint(root, address) != source_digest or mapping_snapshot(root) != mapping or \
                data_snapshot(root) != data_mapping or \
                report_rom_path(root) != selected_rom or Path(selected_rom).read_bytes() != rom:
            raise ValueError("unsigned remainder replay inputs changed")
        return instructions
    finally:
        _unsigned_remainder_replay_active.reset(token)


def verify_udivsi3(data, address, rom, mapping, manifest, *, selector=None):
    udivsi3_schema(selector)
    framed = selector == UDIVSI3_FRAMED_SELECTOR
    fields = {"calls", "runtime", "divisors"} | ({"frame"} if framed else set())
    if not isinstance(manifest, dict) or set(manifest) != fields or \
            framed and manifest.get("frame") is not True or \
            manifest["runtime"] != UDIVSI3_RUNTIME or \
            not isinstance(manifest["calls"], list) or not isinstance(manifest["divisors"], list):
        raise ValueError("invalid division manifest")
    verify_udivsi3_identity(rom, mapping)
    entries = json.loads(mapping)
    callers = [entry for entry in entries if int(entry["rom"], 16) & ~1 == address & ~1]
    if address % 2 or is_udivsi3_address(address) or len(callers) != 1 or \
            int(callers[0]["rom"], 16) != address or callers[0].get("mode") != "thumb" or \
            int(callers[0]["end"], 16) != address + len(data) or \
            not ROM_BASE <= address < address + len(data) <= ROM_BASE + len(rom) or \
            any(entry is not callers[0] and int(entry["rom"], 16) < address + len(data) and
                int(entry["end"], 16) > address for entry in entries):
        raise ValueError("division caller requires an exact nonoverlapping mapped Thumb span")
    if data != rom[address - ROM_BASE:address - ROM_BASE + len(data)]:
        raise ValueError("division caller differs from the ROM")
    calls = {}
    runtime_sites = set()
    previous = -4
    for record in manifest["calls"]:
        if not isinstance(record, list) or len(record) != 2:
            raise ValueError("invalid division call binding")
        offset, name = record
        if type(offset) is not int or not isinstance(name, str) or offset % 2 or \
                offset < previous + 4 or offset < 0 or offset + 4 > len(data):
            raise ValueError("division calls must be ordered nonoverlapping complete instructions")
        previous = offset
        if name == "__udivsi3":
            calls[address + offset] = UDIVSI3_ADDRESS
            runtime_sites.add(offset)
        else:
            calls[address + offset] = function_address_target(
                name, entries, address, len(data), len(rom))
    expected = {}
    previous = -1
    for record in manifest["divisors"]:
        if not isinstance(record, list) or len(record) != 2:
            raise ValueError("invalid division constant binding")
        offset, divisor = record
        if type(offset) is not int or offset <= previous or offset not in runtime_sites or \
                type(divisor) is not int or not 1 <= divisor <= 0xFFFFFFFF:
            raise ValueError("division constants require ordered runtime sites and nonzero u32 values")
        previous = offset
        expected[address + offset] = divisor
    if not runtime_sites or {site - address for site in expected} != runtime_sites:
        raise ValueError("division constants must cover every runtime call exactly once")
    observed = {}
    instructions = verify_leaf_instructions(
        data, address, True, calls, udivsi3_context=(rom, mapping, observed),
        unsigned_quotient_profile=selector)
    if observed != expected:
        raise ValueError("division constants disagree with verified incoming CFG state")
    return instructions


def verify_modsi3(data, address, rom, mapping, data_mapping, manifest):
    if not isinstance(manifest, dict) or set(manifest) != {"runtime", "calls", "operands", "data"} or \
            manifest["runtime"] != modsi3.RUNTIME or \
            any(not isinstance(manifest[key], list) for key in ("calls", "operands", "data")):
        raise ValueError("invalid signed remainder manifest")
    entries = json.loads(mapping)
    if not isinstance(entries, list):
        raise ValueError("signed remainder requires a function mapping")
    objects = parse_data_symbols(data_mapping) if manifest["data"] else {}
    calls = {}
    bindings = {}
    literals = {}
    occupied = set()
    for kind in ("calls", "data"):
        previous = -1
        for record in manifest[kind]:
            if not isinstance(record, list) or len(record) != (2 if kind == "calls" else 3):
                raise ValueError("invalid signed remainder binding")
            offset, name = record[:2]
            if type(offset) is not int or not isinstance(name, str) or offset <= previous or \
                    offset < 0 or offset + 4 > len(data):
                raise ValueError("signed remainder bindings must be ordered complete words")
            previous = offset
            positions = set(range(offset, offset + 4))
            if occupied & positions:
                raise ValueError("signed remainder bindings overlap")
            occupied.update(positions)
            if kind == "calls":
                if offset % 2:
                    raise ValueError("signed remainder call is misaligned")
                if name == "__modsi3":
                    calls[address + offset] = modsi3.ADDRESS
                    bindings[address + offset] = name
                else:
                    calls[address + offset] = function_address_target(
                        name, entries, address, len(data), len(rom))
            else:
                addend = record[2]
                if (address + offset) % 4 or name not in objects or type(addend) is not int or \
                        not -0x80000000 <= addend <= 0x7FFFFFFF:
                    raise ValueError("invalid signed remainder object binding")
                value = objects[name] + addend
                if not 0 <= value <= 0xFFFFFFFF or address <= value < address + len(data) or \
                        not modsi3.supported_data(objects[name], len(rom)) or \
                        not modsi3.supported_data(value, len(rom)) or \
                        is_udivsi3_address(value) or modsi3.reserved(value) or divsi3.reserved(value) or umodsi3.reserved(value) or ashldi3.reserved(value) or software_double.reserved(value) or software_float.reserved(value) or \
                        struct.unpack_from("<I", data, offset)[0] != value:
                    raise ValueError("signed remainder literal differs or uses a forbidden address")
                literals[offset] = (name, value)
    expected = [[site - address, "signed16", "nonzero"] for site in sorted(bindings)]
    if not expected or manifest["operands"] != expected or any(
            not isinstance(record, list) or len(record) != 3 or type(record[0]) is not int
            for record in manifest["operands"]):
        raise ValueError("signed remainder operands must cover every runtime call exactly once")
    instructions = verify_leaf_instructions(
        data, address, True, calls, modsi3_context=(rom, mapping, bindings))
    verify_data_literals(instructions, address, literals)
    address_literals = set()
    for instruction in instructions:
        for operand in instruction.operands:
            if instruction.mnemonic == "ldr" and operand.type == ARM_OP_MEM and \
                    operand.mem.base == ARM_REG_PC and not operand.mem.index:
                offset = ((instruction.address + 4) & ~3) + operand.mem.disp - address
                value = struct.unpack_from("<I", data, offset)[0]
                if modsi3.address_literal(value):
                    address_literals.add(offset)
    if address_literals != set(literals):
        raise ValueError("signed remainder address-domain literals require exact mapped-data coverage")
    return instructions


def function_address_bindings(data, address, rom, mapping, data_mapping, manifest, *,
                              allow_empty_functions=False, allow_call_thunks=False, leaf_runtimes=False):
    """allow_call_thunks (the function-literal buffer proofs, call_via_target_profile T1) binds a call
    named by a canonical `_call_via_rN` to that thunk, after checking its `bx rN` bytes.  leaf_runtimes
    (the same two proofs, inside the division leaf retry) binds a call named by a compiler runtime the
    retry summarises to its pinned entry; the link has already checked that runtime's identity, and its
    addressed spelling, a literal word or an object addend still refuse."""
    if type(allow_call_thunks) is not bool:
        raise ValueError("call-thunk binding opt-in must be Boolean")
    if type(leaf_runtimes) is not bool or leaf_runtimes and not remainder_leaf.hosts_literals():
        raise ValueError("leaf runtime bindings require the division leaf retry's function-literal host")
    if type(allow_empty_functions) is not bool or mapping is None or not isinstance(manifest, dict) or \
            set(manifest) != {"calls", "data", "functions"} or \
            any(not isinstance(records, list) for records in manifest.values()) or \
            not manifest["functions"] and not allow_empty_functions:
        raise ValueError("invalid function-address manifest")
    entries = json.loads(mapping)
    if not isinstance(entries, list):
        raise ValueError("function mapping must be a list")
    caller = [entry for entry in entries if int(entry["rom"], 16) & ~1 == address & ~1]
    if address % 2 or len(caller) != 1 or caller[0].get("mode") != "thumb" or \
            int(caller[0]["rom"], 16) != address or \
            int(caller[0]["end"], 16) != address + len(data) or \
            not ROM_BASE <= address < address + len(data) <= ROM_BASE + len(rom):
        raise ValueError("function-address caller requires an exact mapped Thumb span")
    if rom[address - ROM_BASE:address - ROM_BASE + len(data)] != data:
        raise ValueError("function-address caller differs from the ROM")
    objects = parse_data_symbols(data_mapping) if manifest["data"] else {}
    calls = {}
    literals = {}
    occupied = set()
    for kind, records in manifest.items():
        previous = -1
        for record in records:
            if not isinstance(record, list) or len(record) != (3 if kind == "data" else 2):
                raise ValueError("invalid function-address binding")
            offset, name = record[:2]
            if type(offset) is not int or not isinstance(name, str) or offset <= previous or \
                    offset < 0 or offset + 4 > len(data):
                raise ValueError("function-address bindings must be ordered complete words")
            previous = offset
            positions = set(range(offset, offset + 4))
            if positions & occupied:
                raise ValueError("overlapping function-address manifest bindings")
            occupied.update(positions)
            if kind == "calls":
                if offset % 2:
                    raise ValueError("function-address call is misaligned")
                if allow_call_thunks and call_via.POLICY.enabled and name in function_thunk.ALIASES:
                    thunk = function_thunk.ALIASES[name]
                    if not thunk_is_call_via(rom, thunk, (thunk - function_thunk.START) // 4):
                        raise ValueError("call helper does not match its thunk in the ROM")
                    calls[address + offset] = thunk
                    continue
                if leaf_runtimes and name in remainder_leaf.names():
                    # A summarised compiler runtime (signed_remainder_leaf_profile.LITERALS).
                    calls[address + offset] = remainder_leaf.ENTRIES[name]
                    continue
                calls[address + offset] = function_address_target(
                    name, entries, address, len(data), len(rom))
                continue
            if (address + offset) % 4:
                raise ValueError("function-address literal is misaligned")
            if kind == "functions":
                value = function_address_target(name, entries, address, len(data), len(rom)) | 1
            else:
                addend = record[2]
                if name not in objects or type(addend) is not int or \
                        not -0x80000000 <= addend <= 0x7FFFFFFF:
                    raise ValueError("invalid function-address object binding")
                value = objects[name] + addend
                if not 0 <= value <= 0xFFFFFFFF or address <= rom_mirror.canonical(value) < address + len(data):
                    raise ValueError("function-address object binding overflows or references itself")
                if is_udivsi3_address(value) or modsi3.reserved(value) or divsi3.reserved(value) or umodsi3.reserved(value) or ashldi3.reserved(value) or software_double.reserved(value) or software_float.reserved(value):
                    raise ValueError("division runtime cannot be bound through an object addend")
            if struct.unpack_from("<I", data, offset)[0] != value:
                raise ValueError("function-address literal does not equal its binding")
            literals[offset] = (name, value)
    return calls, literals


def verify_function_addresses(data, address, rom, mapping, data_mapping, manifest):
    calls, literals = function_address_bindings(data, address, rom, mapping, data_mapping, manifest)
    if address == 0x080D9C58:
        import window_task
        instructions = window_task.frame(data, rom, mapping, calls, manifest)
    else:
        instructions = verify_leaf_instructions(data, address, True, calls)
    verify_data_literals(instructions, address, literals)
    return instructions, CALL_SUMMARY if calls else "closed leaf CFG"


def verify_function_buffers(data, address, rom, mapping, manifest, premises=None, fresh_blocks=None,
                            call_via_premises=None, leaf_index=None, *, watch_bounds=None, root=None):
    """``premises``: the decomp's reviewed stack-index premise file, for the default retry;
    ``fresh_blocks``: its reviewed fresh-block premise file (fresh_block_profile);
    ``call_via_premises``: its reviewed call-via premise file (call_via_premise_profile);
    ``watch_bounds``: its reviewed callee-saved bounds (watch_bound_profile); ``leaf_index``: the
    function index snapshot, inside the division leaf retry only, for its runtime summaries; ``root``: the decomp
    root the report is for, which the closure-slot retry's K6 requires (closure_slot_profile)."""
    import default_stack_index_profile as default_index
    hosted = remainder_leaf.hosts_literals()
    calls, literals = function_address_bindings(data, address, rom, mapping, None, manifest,
                                                allow_call_thunks=True, leaf_runtimes=hosted)
    if manifest["data"] or not calls:
        raise ValueError("function-buffer evidence requires direct calls and excludes data bindings")

    make_proof = lambda: FunctionBufferCallProof(
        rom, mapping, stack_arguments=True, loop_replay=True, dead_registers=True, call_via_targets=True,
        forward_slots=True, fresh_blocks=fresh_blocks, stack_index_premises=premises,
        call_via_premises=call_via_premises, watch_bounds=watch_bounds, leaf_index=leaf_index if hosted else None)
    if make_proof().span(address) != data:
        raise ValueError("function-buffer caller requires an exact complete mapped span")
    # The default retries: a variable stack index (default_stack_index_profile) or closure words
    # (closure_slot_profile), each only after its own trigger.
    instructions, proof = closure.walk(
        make_proof, lambda proof: function_exit.walk(
            proof, data, address, mapping,
            lambda: verify_leaf_instructions(data, address, True, calls, buffer_proof=proof)),
        data, address, premises, root=root)
    if not proof.buffer_evidence():
        raise ValueError("function-buffer evidence requires an inspected buffer call")
    verify_data_literals(instructions, address, literals)
    if any(function_thunk.reserved(target) for target in calls.values()):
        # A thunk caller's code-valued pool words carry their canonical function relocations, and
        # none names the caller's own bytes, as on the plain and data-buffer paths.
        function_thunk.verify_literal_bindings(data, address, instructions, calls, mapping, literals)
        function_thunk.verify_own_span_literals(data, address, instructions)
    return instructions, proof


def preloaded_switch_encoding(data, address, literal):
    if type(literal) is not int or literal < 20 or literal + 4 > len(data):
        return None
    dispatch = literal - 14
    if (address + dispatch) % 4 != 2:
        return None
    words = struct.unpack_from("<7H", data, dispatch - 6)
    accumulator = words[3] & 7
    selector = (words[3] >> 3) & 7
    base = (words[0] >> 8) & 7
    bound = words[1] & 255
    expected = (0x4804 | base << 8, 0x2800 | selector << 8 | bound,
                0xD8FD, 0x0080 | selector << 3 | accumulator,
                0x1800 | base << 6 | accumulator << 3 | accumulator,
                0x6800 | accumulator << 3 | accumulator,
                0x4687 | accumulator << 3)
    if len({accumulator, selector, base}) != 3 or words != expected:
        return None
    return dispatch, accumulator, selector, base, bound


def check_switch_pool_opt_in(enabled, allow_switch_data, *incompatible):
    """The interposed-pool layout is reachable only from its explicit switch-data selector."""
    if type(enabled) is not bool:
        raise ValueError("interposed switch pool opt-in must be Boolean")
    if enabled and (allow_switch_data is not True or
                    any(value is not None and value is not False for value in incompatible)):
        raise ValueError("interposed switch pool requires isolated switch-data bindings")


def default_call_route(args, unit_context=None):
    """True when no selector, control-flow profile or library unit chooses the proof route: the
    default path, where call_via_target_profile's T1 lets function literals keep call-via thunks."""
    return unit_context is None and getattr(args, "control_flow_profile", "ordinary") == "ordinary" and not any(
        getattr(args, name, None) for name in (
            "signed_quotient_profile", "signed_runtime_profile", "unsigned_runtime_profile",
            "addressed_signed_runtime_profile", "software_double_profile",
            "software_double_remainder_profile", "function_address_profile", "switch_profile",
            "switch_data_profile", "owner_runtime_profile", "unsigned_quotient_profile"))


def check_switch_function_opt_in(enabled, allow_switch_data, function_thunks,
                                 function_relocations, switch_relocations):
    """Plain function literals join a switch only through their explicit switch-data selector."""
    if type(enabled) is not bool:
        raise ValueError("switch function-literal opt-in must be Boolean")
    if enabled and (allow_switch_data is not True or function_thunks is not False or
                    function_relocations is None or switch_relocations is None):
        raise ValueError("switch function literals require isolated switch-data and function bindings")


def check_switch_thunk_opt_in(selector, allow_switch_data, function_thunks, *incompatible):
    """Canonical call thunks join a switch only through their explicit switch-data selector."""
    if selector is not None:
        switch_data_thunks.framed(selector)
        if allow_switch_data is not True or function_thunks is not False or \
                any(value is not None and value is not False for value in incompatible):
            raise ValueError("switch thunks require isolated switch-data bindings")


def selected_switch_layout(data, address, relocations, data_relocations=None,
                           allow_preloaded_switch=False, *, allow_switch_constants=False,
                           multiple_switch_profile=None, interposed_pool=False, owner_switch_tables=False):
    check_switch_pool_opt_in(interposed_pool, True,
                             allow_switch_constants, multiple_switch_profile)
    if interposed_pool:
        # Never a preloaded or fixed-gap layout: only the dispatch-identified pool.
        return switch_layout(data, address, relocations, data_relocations, interposed_pool=True)
    if multiple_switch_profile is not None:
        from multiple_switch_owner_prerequisite import check_context, layout
        check_context(multiple_switch_profile, relocations, (data_relocations,),
            (allow_preloaded_switch, allow_switch_constants), 5)
        return layout(data, address, relocations, multiple_switch_profile=multiple_switch_profile)
    from switch_constants_profile import check_opt_in, layout
    check_opt_in(allow_switch_constants, relocations, data_relocations, allow_preloaded_switch)
    if allow_switch_constants:
        return layout(data, address, relocations)
    if type(allow_preloaded_switch) is not bool:
        raise ValueError("preloaded-switch layout opt-in must be Boolean")
    if allow_preloaded_switch and isinstance(relocations, dict) and relocations and \
            all(type(offset) is int for offset in relocations) and \
            preloaded_switch_encoding(data, address, min(relocations)) is not None:
        return preloaded_switch_layout(data, address, relocations, data_relocations)
    if type(owner_switch_tables) is not bool:
        raise ValueError("owner switch tables opt-in must be Boolean")
    try:
        return switch_layout(data, address, relocations, data_relocations, allow_backward_cases=True)
    except ValueError as error:
        if pool_table_rule.POLICY.enabled:
            # Only where the fixed layouts refuse: the table behind its dispatch's literal pool
            # (interposed_pool_switch). No walk takes this descriptor as it is: the buffer-free
            # switch walk re-derives its fixed layout and refuses, and the owner-switch
            # data-buffer proof re-derives the table from the ROM bytes.
            try:
                return switch_layout(data, address, relocations, data_relocations, interposed_pool=True)
            except ValueError:
                pass
        if not owner_switch_tables:
            raise error from None
        # Only where one table refuses, and only where a caller opts in with owner_switch_tables=True
        # (main's own link and switch evidence, whatever selector the run names, and the data-buffer
        # replay's link): several tables, each checked exactly as this function checks a lone table
        # (owner_switch_buffer_profile.TABLES, which refuses here when disabled). Only the owner-switch
        # data-buffer proof takes them, re-derived from the ROM bytes.
        try:
            return owner_switch_buffer.link_layout(relocations, lambda words: selected_switch_layout(
                data, address, words, data_relocations))
        except ValueError:
            raise error from None


def preloaded_switch_layout(data, address, relocations, data_relocations):
    if type(address) is not int or address % 2 or not isinstance(relocations, dict) or \
            not 2 <= len(relocations) <= 257:
        raise ValueError("preloaded switch requires one bounded local word table")
    for offset, addend in relocations.items():
        if type(offset) is not int or type(addend) is not int or offset < 0 or \
                (address + offset) % 4 or offset + 4 > len(data) or addend < 0 or \
                addend % 2 or addend + 2 > len(data) or \
                struct.unpack_from("<I", data, offset)[0] != address + addend:
            raise ValueError("invalid preloaded local word or section-relative target")
    literal = min(relocations)
    table = literal + 4
    table_end = table + 4 * (len(relocations) - 1)
    if sorted(relocations) != list(range(literal, table_end, 4)) or \
            relocations[literal] != table or \
            any(relocations[offset] < table_end for offset in range(table, table_end, 4)):
        raise ValueError("preloaded switch requires adjacent words and forward cases")
    encoding = preloaded_switch_encoding(data, address, literal)
    if encoding is None:
        raise ValueError("preloaded switch requires its exact backward guard and four-op dispatch")
    dispatch, accumulator, selector, base, bound = encoding
    if bound != len(relocations) - 2 or data[dispatch + 8:dispatch + 10] != b"\x00\x00":
        raise ValueError("preloaded switch bound or alignment does not match its table")
    if not isinstance(data_relocations, dict) or len(data_relocations) != 1:
        raise ValueError("preloaded switch requires exactly one mapped object word")
    offset, binding = next(iter(data_relocations.items()))
    if type(offset) is not int or offset != literal - 4 or \
            not isinstance(binding, (tuple, list)) or len(binding) != 2 or \
            not isinstance(binding[0], str) or not binding[0] or \
            type(binding[1]) is not int or not 0 <= binding[1] <= 0xFFFFFFFF or \
            address <= binding[1] < address + len(data) or \
            struct.unpack_from("<I", data, offset)[0] != binding[1]:
        raise ValueError("invalid preloaded switch object word")
    decoder = Cs(CS_ARCH_ARM, CS_MODE_THUMB)
    decoder.detail = True
    sequence = list(decoder.disasm(data[dispatch - 6:dispatch + 8], address + dispatch - 6))
    if len(sequence) != 7 or any(item.size != 2 for item in sequence) or \
            tuple(item.mnemonic for item in sequence) != \
            ("ldr", "cmp", "bhi", "lsls", "adds", "ldr", "mov") or \
            any(item.cc not in (ARM_CC_AL, ARM_CC_INVALID)
                for position, item in enumerate(sequence) if position != 2):
        raise ValueError("preloaded dispatch decoding disagrees with its encodings")

    def register(operand, name):
        return operand.type == ARM_OP_REG and decoder.reg_name(operand.reg) == name

    def immediate(operand, value):
        return operand.type == ARM_OP_IMM and operand.imm == value

    def memory(operand, name, displacement):
        return operand.type == ARM_OP_MEM and decoder.reg_name(operand.mem.base) == name and \
            not operand.mem.index and operand.mem.disp == displacement

    operands = [item.operands for item in sequence]
    accumulator_name, selector_name, base_name = (f"r{value}" for value in (accumulator, selector, base))
    if tuple(map(len, operands)) != (2, 2, 1, 3, 3, 2, 2) or \
            not register(operands[0][0], base_name) or not memory(operands[0][1], "pc", 16) or \
            not register(operands[1][0], selector_name) or not immediate(operands[1][1], bound) or \
            not immediate(operands[2][0], address + dispatch - 4) or \
            not register(operands[3][0], accumulator_name) or \
            not register(operands[3][1], selector_name) or not immediate(operands[3][2], 2) or \
            not all(register(operand, name) for operand, name in
                    zip(operands[4], (accumulator_name, accumulator_name, base_name))) or \
            not register(operands[5][0], accumulator_name) or \
            not memory(operands[5][1], accumulator_name, 0) or \
            not register(operands[6][0], "pc") or not register(operands[6][1], accumulator_name):
        raise ValueError("preloaded dispatch operands disagree with its encodings")
    return {"preload": dispatch - 6, "comparison": dispatch - 4, "guard": dispatch - 2,
            "dispatch": dispatch, "transfer": dispatch + 6, "default": dispatch - 4,
            "literal": literal, "table": table, "bound": bound,
            "relocations": [[offset, addend] for offset, addend in sorted(relocations.items())]}


def verify_preloaded_switch_cfg(data, address, instructions, edges, predecessors, switch):
    preload = address + switch["preload"]
    comparison = address + switch["comparison"]
    guard = address + switch["guard"]
    dispatch = address + switch["dispatch"]
    transfer = address + switch["transfer"]
    expected = {preload: {preload - 2}, guard: {comparison}, dispatch: {guard}}
    expected.update({current: {current - 2} for current in range(dispatch + 2, transfer + 2, 2)})
    if comparison not in instructions or any(
            current == address or predecessors.get(current) != incoming
            for current, incoming in expected.items()):
        raise ValueError("preloaded switch has an unverified predecessor edge")
    preceding = instructions[preload - 2]
    if preceding.group(CS_GRP_JUMP) or preceding.group(CS_GRP_CALL) or \
            ARM_REG_PC in preceding.regs_access()[1] or edges[preload - 2] != (preload,):
        raise ValueError("preloaded switch requires fallthrough into its table load")
    incoming = predecessors[comparison]
    if not {preload, guard} <= incoming:
        raise ValueError("preloaded switch comparison is missing its initial or loop edge")
    for predecessor in incoming - {preload, guard}:
        instruction = instructions[predecessor]
        if instruction.id != ARM_INS_B or instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID) or \
                edges[predecessor] != (comparison,):
            raise ValueError("preloaded switch comparison requires direct unconditional backedges")
    pending = [address]
    without_preload = set()
    while pending:
        current = pending.pop()
        if current == preload or current in without_preload:
            continue
        without_preload.add(current)
        pending.extend(edges[current])
    if comparison in without_preload:
        raise ValueError("preloaded table load does not dominate its comparison")
    reaching_guard = {comparison}
    pending = [comparison]
    while pending:
        for predecessor in predecessors[pending.pop()]:
            if predecessor not in reaching_guard:
                reaching_guard.add(predecessor)
                pending.append(predecessor)
    base = instructions[preload].operands[0].reg
    literal_loads = []
    owned = set()
    for current, instruction in instructions.items():
        if instruction.size != 2 or instruction.writeback and instruction.mnemonic not in ("push", "pop") or \
                instruction.mnemonic.startswith(("str", "stm")) or \
                any(operand.type == ARM_OP_MEM and operand.access & CS_AC_WRITE
                    for operand in instruction.operands):
            raise ValueError("preloaded switch requires read-only narrow Thumb instructions")
        if current != preload and current in reaching_guard and base in instruction.regs_access()[1]:
            raise ValueError("preloaded table base is clobbered on a path to its guard")
        owned.update(range(current, current + instruction.size))
        for operand in instruction.operands:
            if operand.type == ARM_OP_MEM and operand.mem.base == ARM_REG_PC:
                literal_loads.append(((current + 4) & ~3) + operand.mem.disp)
    literal = address + switch["literal"]
    if sorted(literal_loads) != [literal - 4, literal]:
        raise ValueError("preloaded switch requires exactly its two reachable literal loads")
    word_bytes = {address + offset + position for offset, _ in switch["relocations"]
                  for position in range(4)} | set(range(literal - 4, literal))
    alignment = set(range(dispatch + 8, dispatch + 10))
    if owned & (word_bytes | alignment) or \
            owned | word_bytes | alignment != set(range(address, address + len(data))):
        raise ValueError("preloaded switch does not classify every function byte")


def verify_preloaded_switches(data, address, rom, mapping, data_mapping, manifest):
    if mapping is None or not isinstance(manifest, dict) or set(manifest) != {"calls", "data", "switch"} or \
            manifest["calls"] != [] or not isinstance(manifest["data"], list) or \
            len(manifest["data"]) != 1 or not isinstance(manifest["data"][0], list) or \
            len(manifest["data"][0]) != 3:
        raise ValueError("invalid preloaded switch manifest or excluded calls")
    offset, name, addend = manifest["data"][0]
    objects = parse_data_symbols(data_mapping)
    if type(offset) is not int or not isinstance(name, str) or name not in objects or \
            type(addend) is not int or not -0x80000000 <= addend <= 0x7FFFFFFF:
        raise ValueError("invalid preloaded object binding")
    data_relocations = {offset: (name, objects[name] + addend)}
    descriptor = manifest["switch"]
    fields = {"preload", "comparison", "guard", "dispatch", "transfer", "default",
              "literal", "table", "bound", "relocations"}
    if not isinstance(descriptor, dict) or set(descriptor) != fields or \
            any(type(descriptor[field]) is not int for field in fields - {"relocations"}) or \
            not isinstance(descriptor["relocations"], list):
        raise ValueError("invalid preloaded switch descriptor")
    relocations = {}
    previous = -1
    for record in descriptor["relocations"]:
        if not isinstance(record, list) or len(record) != 2 or \
                any(type(value) is not int for value in record) or record[0] <= previous:
            raise ValueError("preloaded relocations require unique ordered integer pairs")
        previous = record[0]
        relocations[record[0]] = record[1]
    if preloaded_switch_layout(data, address, relocations, data_relocations) != descriptor:
        raise ValueError("preloaded switch descriptor does not match its bytes")
    entries = json.loads(mapping)
    if not isinstance(entries, list):
        raise ValueError("preloaded switch requires a function mapping list")
    callers = [entry for entry in entries if int(entry["rom"], 16) & ~1 == address & ~1]
    if len(callers) != 1 or callers[0].get("mode") != "thumb" or \
            int(callers[0]["rom"], 16) != address or \
            int(callers[0]["end"], 16) != address + len(data) or \
            not ROM_BASE <= address < address + len(data) <= ROM_BASE + len(rom) or \
            rom[address - ROM_BASE:address - ROM_BASE + len(data)] != data:
        raise ValueError("preloaded switch requires its exact mapped full ROM span")
    instructions = verify_leaf_instructions(data, address, True,
                                            switch_relocations=relocations,
                                            switch_data_relocations=data_relocations,
                                            preloaded_switch=True)
    return instructions, PRELOADED_SWITCH_CONTROL_FLOW


def switch_layout(data, address, relocations, data_relocations=None, *, interposed_words=0,
                  allow_backward_cases=False, interposed_pool=False):
    """Derive a guarded dispatch; the five-word pool needs separate reached-load proof.

    Case targets must follow the table unless allow_backward_cases. Only the
    default switches-v1 paths (selected_switch_layout, verify_switches and the
    verify_leaf_instructions calls made with backward_switch_cases=True) opt in;
    every other caller keeps the forward rule by default. A backward target must
    still lie outside the guard, dispatch, pool and table bytes; the reached
    block is then checked like any other by the CFG proof.

    The explicit interposed-pool opt-in locates the dispatch by its use of the
    table pointer instead of by a fixed pool position: any number of words may
    sit between the dispatch and the pointer. It proves nothing about those
    words; every caller must still bind each one as an ordinary reached
    literal under its own numeric and typed-data rules.
    """
    if type(interposed_words) is not int or interposed_words not in (0, 5) or \
            interposed_words and data_relocations is not None:
        raise ValueError("unsupported interposed switch pool")
    if type(interposed_pool) is not bool or interposed_pool and interposed_words:
        raise ValueError("interposed switch pool opt-in must be an isolated Boolean")
    if not isinstance(relocations, dict) or not 2 <= len(relocations) <= 257:
        raise ValueError("switch evidence requires one pointer and one bounded word table")
    for offset, addend in relocations.items():
        if type(offset) is not int or type(addend) is not int or \
                offset < 0 or (address + offset) % 4 or offset + 4 > len(data) or \
                addend < 0 or addend % 2 or addend + 2 > len(data) or \
                struct.unpack_from("<I", data, offset)[0] != address + addend:
            raise ValueError("invalid local switch word or section-relative target")
    literal = min(relocations)
    table = literal + 4
    count = len(relocations) - 1
    table_end = table + 4 * count
    if sorted(relocations) != list(range(literal, table_end, 4)) or \
            relocations[literal] != table or not allow_backward_cases and \
            any(relocations[offset] < table_end for offset in range(table, table_end, 4)):
        raise ValueError("switch words must describe an adjacent table and forward local cases")
    object_words_before_table = 0
    if data_relocations is not None:
        if not isinstance(data_relocations, dict) or not 1 <= len(data_relocations) <= len(data) // 4:
            raise ValueError("switch-data requires a finite nonempty object-word manifest")
        for offset, binding in data_relocations.items():
            if type(offset) is not int or offset < 0 or offset + 4 > len(data) or \
                    literal <= offset < table_end or \
                    (address + offset) % 4 or not isinstance(binding, (tuple, list)) or \
                    len(binding) != 2 or not isinstance(binding[0], str) or \
                    type(binding[1]) is not int or not 0 <= binding[1] <= 0xFFFFFFFF or \
                    address <= binding[1] < address + len(data) or \
                    struct.unpack_from("<I", data, offset)[0] != binding[1]:
                raise ValueError("invalid interposed switch-data object word")
        # Only the contiguous suffix belongs to the dispatch's adjacent pool.
        # Earlier pools have their own reached PC loads and CFG ownership checks.
        while literal - 4 * (object_words_before_table + 1) in data_relocations:
            object_words_before_table += 1
    decoder = Cs(CS_ARCH_ARM, CS_MODE_THUMB)
    decoder.detail = True

    def instruction(offset, size=2):
        if offset < 0 or offset % 2 or offset + 2 > len(data):
            return None
        decoded = next(decoder.disasm(data[offset:offset + 4], address + offset, count=1), None)
        return decoded if decoded is not None and decoded.size == size else None

    def branch_target(decoded, mnemonic):
        if decoded is None or decoded.mnemonic != mnemonic or len(decoded.operands) != 1 or \
                decoded.operands[0].type != ARM_OP_IMM:
            return None
        return decoded.operands[0].imm - address

    candidates = []
    if interposed_pool:
        # A Thumb PC-relative load reaches at most 1020 bytes, which bounds
        # the pool between the dispatch and its table pointer (254 words with
        # a 10-byte gap, 253 with 12); the ldr displacement check enforces it.
        placements = [(literal - 4 * words, gap)
                      for words in range(256) for gap in (10, 12)]
    else:
        pool_words = interposed_words + object_words_before_table
        placements = [(literal - pool_words * 4, gap) for gap in (10, 12)]
    for pool_start, gap in placements:
        dispatch = pool_start - gap
        if dispatch < 0 or (address + dispatch + 13) & ~3 != address + pool_start or \
                any(data[dispatch + 10:pool_start]):
            continue
        sequence = [instruction(dispatch + distance) for distance in range(0, 10, 2)]
        if any(item is None or item.cc not in (ARM_CC_AL, ARM_CC_INVALID) for item in sequence) or \
                tuple(item.mnemonic for item in sequence) != ("lsls", "ldr", "adds", "ldr", "mov"):
            continue
        shift, load_base, addition, load_target, transfer = (item.operands for item in sequence)
        if len(shift) != 3 or shift[0].type != ARM_OP_REG or shift[1].type != ARM_OP_REG or \
                shift[2].type != ARM_OP_IMM or shift[2].imm != 2:
            continue
        accumulator = shift[0].reg
        selector = shift[1].reg
        if len(load_base) != 2 or load_base[0].type != ARM_OP_REG or \
                load_base[0].reg == accumulator or load_base[1].type != ARM_OP_MEM or \
                load_base[1].mem.base != ARM_REG_PC or load_base[1].mem.index or \
                ((address + dispatch + 6) & ~3) + load_base[1].mem.disp != address + literal:
            continue
        if len(addition) != 3 or any(operand.type != ARM_OP_REG for operand in addition) or \
                tuple(operand.reg for operand in addition) != \
                (accumulator, accumulator, load_base[0].reg):
            continue
        if len(load_target) != 2 or load_target[0].type != ARM_OP_REG or \
                load_target[0].reg != accumulator or load_target[1].type != ARM_OP_MEM or \
                load_target[1].mem.base != accumulator or load_target[1].mem.index or \
                load_target[1].mem.disp:
            continue
        if len(transfer) != 2 or any(operand.type != ARM_OP_REG for operand in transfer) or \
                tuple(operand.reg for operand in transfer) != (ARM_REG_PC, accumulator):
            continue
        for guard_size in (4, 6, 8):
            comparison = dispatch - guard_size
            guard = comparison + 2
            compare_instruction = instruction(comparison)
            if compare_instruction is None or compare_instruction.mnemonic != "cmp" or \
                    len(compare_instruction.operands) != 2 or \
                    compare_instruction.operands[0].type != ARM_OP_REG or \
                    compare_instruction.operands[0].reg != selector or \
                    compare_instruction.operands[1].type != ARM_OP_IMM or \
                    compare_instruction.operands[1].imm != count - 1:
                continue
            if guard_size == 4:
                default = branch_target(instruction(guard), "bhi")
            else:
                if branch_target(instruction(guard), "bls") != dispatch:
                    continue
                if guard_size == 6:
                    default = branch_target(instruction(guard + 2), "b")
                else:
                    # agbcc uses a local BL when the shared default block
                    # is beyond a narrow branch. Shape recognition grants
                    # no call permission: its enclosing CFG must separately
                    # prove sole ownership, LR overwrite and frame restoration.
                    jump = instruction(guard + 2, size=4)
                    if jump is None:
                        continue
                    from local_long_branch_profile import target as local_target
                    try:
                        default = local_target(jump, address, address + len(data)) - address
                    except ValueError:
                        continue
            if default is None or default % 2 or not table_end <= default <= len(data) - 2:
                continue
            if any(comparison <= relocations[offset] < table_end
                   for offset in range(table, table_end, 4)):
                continue
            candidates.append({"comparison": comparison, "guard": guard, "dispatch": dispatch,
                               "default": default, "literal": literal, "table": table,
                               "bound": count - 1,
                               "relocations": [[offset, addend]
                                               for offset, addend in sorted(relocations.items())]})
    if len(candidates) != 1:
        raise ValueError("switch requires one exact adjacent unsigned guard and five-op dispatch")
    return candidates[0]


def switch_u16_scalar_records(data, address, instructions, descriptor, data_relocations, functions=(),
                              allow_empty=False):
    """Exact reached words left after the local table pointer, typed objects and,
    under the function-literal policy, the bound function words.

    This policy admits only literal u16 numbers, not extra address bindings or
    facts about the values produced by the instructions that consume them.
    """
    records, wide = switch_scalar_words(data, address, instructions, descriptor, data_relocations,
                                        functions, allow_empty=allow_empty)
    if wide:
        raise ValueError("switch scalar policy admits only u16 literal values")
    return records


def switch_scalar_words(data, address, instructions, descriptor, data_relocations, functions=(),
                        allow_empty=False):
    """(u16 records, wide records): the u16 scalar words, and the words outside
    the GBA bus that switch_wide_scalars binds. Any other value refuses."""
    records, wide, _ = switch_scalar_word_classes(data, address, instructions, descriptor, data_relocations,
                                                  functions, allow_empty=allow_empty)
    return records, wide


def switch_scalar_word_classes(data, address, instructions, descriptor, data_relocations, functions=(),
                               allow_empty=False, bios=None):
    """(u16 records, wide records, control records): switch_scalar_words' two
    lists and, given `bios` = (rom, mapping, calls, declared), the BIOS copy
    control words that switch_bios_control_words binds (declared() gives the
    argument words of a callee's prototype in the source). Any other value
    refuses."""
    known = {address + descriptor["literal"]} | {
        address + offset for offset in (*data_relocations, *functions)}
    reached = {((item.address + 4) & ~3) + operand.mem.disp
               for item in instructions for operand in item.operands
               if operand.type == ARM_OP_MEM and operand.mem.base == ARM_REG_PC}
    records, wide, controls = [], [], []
    table_end = descriptor["table"] + 4 * (descriptor["bound"] + 1)
    for literal in sorted(reached - known):
        offset = literal - address
        if literal % 4 or offset < 0 or descriptor["literal"] <= offset < table_end or \
                offset + 4 > len(data):
            raise ValueError("u16 scalar word must be aligned, complete and outside the switch table")
        value = struct.unpack_from("<I", data, offset)[0]
        if wide_scalars.admits(value):
            wide.append([offset, value])
        elif value > 0xFFFF:
            if bios is None:
                raise ValueError("switch scalar policy admits only u16 literal values")
            rom, mapping, calls, declared = bios
            try:
                controls.append([offset, value, *control_words.uses(
                    data, address, instructions, calls, BufferCallProof(rom, mapping).span, offset, value,
                    declared)])
            except ValueError as error:
                raise ValueError(f"switch scalar policy admits only u16 literal values: 0x{value:08X} at "
                                 f"0x{literal:08X} is no BIOS copy control word ({error})") from error
        else:
            records.append([offset, value])
    if not records and not wide and not controls and not allow_empty:
        raise ValueError("u16 switch-data policy requires a reached scalar word")
    return records, wide, controls


def verify_switches(data, address, rom, mapping, manifest, *, data_mapping=None, declared=None):
    """(instructions, control-flow summary) of a verified switch caller, or ValueError.

    `declared`, given, is switch_bios_control_words.declarations() of the
    caller's preprocessed source; without it no callee has known arguments."""
    data_profile = data_mapping is not None
    complete_data = data_profile and isinstance(manifest, dict) and \
        manifest.get("data_policy") == SWITCH_MULTIPLE_DATA_POLICY
    scalar_data = complete_data and manifest.get("scalar_policy") == SWITCH_U16_SCALAR_POLICY
    thunk_selector = switch_data_thunks.selector_for_manifest(manifest) if complete_data else None
    pool_data = (scalar_data or thunk_selector is not None) and "pool_policy" in manifest
    if pool_data and manifest["pool_policy"] != SWITCH_POOL_POLICY:
        raise ValueError("interposed switch pool requires its canonical policy marker")
    function_data = scalar_data and "function_policy" in manifest
    if function_data and manifest["function_policy"] != SWITCH_FUNCTION_POLICY:
        raise ValueError("switch function literals require their canonical policy marker")
    if isinstance(manifest, dict) and "thunk_policy" in manifest and (
            thunk_selector is None or function_data or "function_policy" in manifest or
            "frame_policy" in manifest or "scalar_policy" in manifest and not scalar_data):
        raise ValueError("switch thunks require their isolated complete switch-data marker")
    pool_frame = isinstance(manifest, dict) and "stack_policy" in manifest
    if pool_frame and (not (scalar_data or thunk_selector) or
                       manifest["stack_policy"] != pool_switch_frame.STACK_POLICY):
        raise ValueError("outgoing-argument switch frame requires its canonical stack policy marker")
    # u16-scalars-fixed-frame-v1: the frame on the fixed pool, without function literals or thunks.
    fixed_frame = pool_frame and scalar_data and not (pool_data or function_data)
    wide_data = scalar_data and "wide_scalar_policy" in manifest
    if wide_data:
        wide_scalars.check_context(manifest["wide_scalar_policy"])
    control_data = scalar_data and "control_word_policy" in manifest
    if control_data:
        control_words.check_context(manifest["control_word_policy"])
    outgoing_frame = isinstance(manifest, dict) and "frame_policy" in manifest
    if outgoing_frame and (not complete_data or scalar_data or
            manifest["frame_policy"] != typed_switch_frame.SELECTOR):
        raise ValueError("typed outgoing switch requires its isolated canonical frame marker")
    fields = {"calls", "data", "switch"} if data_profile else {"calls", "switch"}
    if complete_data:
        fields.add("data_policy")
    if scalar_data:
        fields.update(("scalar_policy", "scalars"))
    if pool_data:
        fields.add("pool_policy")
    # Same-owner long BL edges exist only beside the outgoing-argument frame,
    # and the key appears only when there is at least one.
    long_branches = pool_frame and "local_long_branches" in manifest
    if pool_frame:
        fields.add("stack_policy")
    if long_branches:
        fields.add("local_long_branches")
    if wide_data:
        fields.update(wide_scalars.FIELDS)
    if control_data:
        fields.update(control_words.FIELDS)
    if function_data:
        fields.update(("function_policy", "functions"))
    if thunk_selector:
        fields.update(switch_data_thunks.FIELDS)
        if "store_premises" in manifest:
            fields.add("store_premises")
        if thunk_selector == music.SELECTOR:
            fields.add("engine_tracks")
            if not switch_data_thunks.exact(manifest["engine_tracks"], music.entry_contract(rom, address, data)) or \
                    not switch_data_thunks.exact(manifest["data"], [[0x148, "data_02008E60", 4]]):
                raise ValueError("m4a entry contract or callback object binding differs")
    if outgoing_frame:
        fields.add("frame_policy")
    if mapping is None or not isinstance(manifest, dict) or set(manifest) != fields or \
            not isinstance(manifest["calls"], list) or not isinstance(manifest["switch"], dict):
        raise ValueError("invalid switch manifest")
    data_relocations = None
    if data_profile:
        records = manifest["data"]
        if not isinstance(records, list) or not 1 <= len(records) <= len(data) // 4 or \
                not complete_data and len(records) != 1:
            raise ValueError("switch-data requires one canonical object binding")
        objects = parse_data_symbols(data_mapping)
        data_relocations = {}
        previous = -1
        for record in records:
            if not isinstance(record, list) or len(record) != 3:
                raise ValueError("invalid switch-data object binding")
            offset, name, addend = record
            if type(offset) is not int or offset <= previous:
                raise ValueError("switch-data bindings require unique ordered integer offsets")
            previous = offset
            if offset < 0 or offset + 4 > len(data) or \
                    (address + offset) % 4 or not isinstance(name, str) or name not in objects or \
                    type(addend) is not int or not -0x80000000 <= addend <= 0x7FFFFFFF:
                raise ValueError("invalid switch-data object binding")
            value = objects[name] + addend
            data_relocations[offset] = (name, value)
    descriptor = manifest["switch"]
    fields = {"comparison", "guard", "dispatch", "default", "literal", "table", "bound", "relocations"}
    if set(descriptor) != fields or \
            any(type(descriptor[field]) is not int for field in fields - {"relocations"}) or \
            not isinstance(descriptor["relocations"], list):
        raise ValueError("invalid switch descriptor")
    relocations = {}
    previous = -1
    for record in descriptor["relocations"]:
        if not isinstance(record, list) or len(record) != 2 or \
                any(type(value) is not int for value in record) or record[0] <= previous:
            raise ValueError("switch relocations must be unique ordered integer pairs")
        previous = record[0]
        relocations[record[0]] = record[1]
    if switch_layout(data, address, relocations, data_relocations,
                     allow_backward_cases=not pool_data, interposed_pool=pool_data) != descriptor:
        raise ValueError("switch descriptor does not match the guarded bytes")
    scalars, wide = {}, {}
    if wide_data:
        records = manifest["wide_scalars"]
        if not isinstance(records, list) or not 1 <= len(records) <= len(data) // 4:
            raise ValueError("wide switch scalars require a finite nonempty manifest")
        previous = -1
        for record in records:
            if not isinstance(record, list) or len(record) != 2:
                raise ValueError("invalid wide switch scalar record")
            offset, value = record
            if type(offset) is not int or offset <= previous or offset < 0 or \
                    (address + offset) % 4 or offset + 4 > len(data) or \
                    not wide_scalars.admits(value) or \
                    struct.unpack_from("<I", data, offset)[0] != value:
                raise ValueError("wide switch scalars require unique ordered exact words outside the GBA bus")
            previous = offset
            wide[offset] = value
    controls = {}
    if control_data:
        for offset, value, *_ in control_words.records(manifest):
            if offset < 0 or (address + offset) % 4 or offset + 4 > len(data) or \
                    struct.unpack_from("<I", data, offset)[0] != value:
                raise ValueError("switch control words require exact aligned complete words")
            controls[offset] = value
    if scalar_data:
        records = manifest["scalars"]
        if not isinstance(records, list) or not (0 if wide or controls else 1) <= len(records) <= len(data) // 4:
            raise ValueError("u16 switch-data requires a finite nonempty scalar manifest")
        previous = -1
        table_end = descriptor["table"] + 4 * (descriptor["bound"] + 1)
        for record in records:
            if not isinstance(record, list) or len(record) != 2:
                raise ValueError("invalid u16 scalar word record")
            offset, value = record
            if type(offset) is not int or offset <= previous or offset < 0 or \
                    descriptor["literal"] <= offset < table_end or \
                    (address + offset) % 4 or offset + 4 > len(data) or \
                    type(value) is not int or not 0 <= value <= 0xFFFF or \
                    offset in relocations or offset in data_relocations or \
                    struct.unpack_from("<I", data, offset)[0] != value:
                raise ValueError("u16 scalar words require unique ordered exact nonoverlapping values")
            previous = offset
            scalars[offset] = value
    entries = json.loads(mapping)
    if not isinstance(entries, list):
        raise ValueError("function mapping must be a list")
    caller = [entry for entry in entries if int(entry["rom"], 16) & ~1 == address & ~1]
    if address % 2 or len(caller) != 1 or caller[0].get("mode") != "thumb" or \
            int(caller[0]["rom"], 16) != address or \
            int(caller[0]["end"], 16) != address + len(data) or \
            not ROM_BASE <= address < address + len(data) <= ROM_BASE + len(rom):
        raise ValueError("switch caller requires an exact mapped Thumb span")
    if rom[address - ROM_BASE:address - ROM_BASE + len(data)] != data:
        raise ValueError("switch caller differs from the ROM")
    functions = {}
    if function_data:
        # Bound exactly as canonical-thunks-v1 binds a function literal: an
        # aligned complete word equal to the indexed Thumb entry of its
        # canonical func_<address> name, never inside the caller.
        records = manifest["functions"]
        if not isinstance(records, list) or not 1 <= len(records) <= len(data) // 4:
            raise ValueError("switch function literals require a finite nonempty manifest")
        previous = -1
        table_end = descriptor["table"] + 4 * (descriptor["bound"] + 1)
        for record in records:
            if not isinstance(record, list) or len(record) != 2:
                raise ValueError("invalid switch function-literal record")
            offset, name = record
            if type(offset) is not int or not isinstance(name, str) or offset <= previous or \
                    offset < 0 or descriptor["literal"] <= offset < table_end or \
                    (address + offset) % 4 or offset + 4 > len(data) or \
                    offset in relocations or offset in data_relocations or offset in scalars:
                raise ValueError("switch function literals require unique ordered nonoverlapping words")
            previous = offset
            value = function_address_target(name, entries, address, len(data), len(rom)) | 1
            if struct.unpack_from("<I", data, offset)[0] != value:
                raise ValueError("switch function literal does not equal its binding")
            functions[offset] = (name, value)
        # Neither an object's symbol address nor its bound value may name an
        # indexed code entry, a reserved call thunk, or any byte inside an
        # indexed function span (the caller's own span included).
        spans = [(int(entry["rom"], 16) & ~1, int(entry["end"], 16)) for entry in entries]
        spans.append((address, address + len(data)))
        for name, value in data_relocations.values():
            for target in (objects[name], value):
                if function_thunk.reserved(target) or any(start <= rom_mirror.canonical(target) & ~1 < end for start, end in spans):
                    raise ValueError("switch function-literal callers cannot bind code entries "
                                     "or indexed function spans as data")
    calls = {}
    previous = -1
    occupied = {position for offset in (*relocations, *(data_relocations or {}), *scalars, *wide, *controls,
                                        *functions)
                for position in range(offset, offset + 4)}
    if thunk_selector:
        # Each thunk BL is bound here and only here; manifest["calls"] never names one.
        records = manifest["thunks"]
        if not isinstance(records, list) or not records:
            raise ValueError("switch thunks require canonical thunk calls")
        thunk_names = []
        for record in records:
            if not isinstance(record, list) or len(record) != 2:
                raise ValueError("invalid switch thunk-call record")
            offset, name = record
            if type(offset) is not int or not isinstance(name, str) or \
                    name not in function_thunk.ALIASES or offset <= previous or offset % 2 or \
                    offset < 0 or offset + 4 > len(data):
                raise ValueError("switch thunk calls must be unique ordered canonical instructions")
            previous = offset
            positions = set(range(offset, offset + 4))
            if positions & occupied:
                raise ValueError("overlapping switch manifest bindings")
            occupied.update(positions)
            calls[address + offset] = function_thunk.ALIASES[name]
            thunk_names.append(name)
        if not switch_data_thunks.exact(manifest["dependencies"],
                                        function_thunk.dependencies(thunk_names, rom)):
            raise ValueError("switch thunk dependencies differ from the ROM")
        previous = -1
    for record in manifest["calls"]:
        if not isinstance(record, list) or len(record) != 2:
            raise ValueError("invalid switch call binding")
        offset, name = record
        if type(offset) is not int or not isinstance(name, str) or \
                offset <= previous or offset % 2 or offset < 0 or offset + 4 > len(data):
            raise ValueError("switch call bindings must be unique ordered complete instructions")
        previous = offset
        positions = set(range(offset, offset + 4))
        if positions & occupied:
            raise ValueError("overlapping switch manifest bindings")
        occupied.update(positions)
        calls[address + offset] = function_address_target(name, entries, address, len(data), len(rom))
    instructions = verify_leaf_instructions(data, address, True, calls,
                                            switch_relocations=relocations,
                                            switch_data_relocations=data_relocations,
                                            backward_switch_cases=True,
                                            typed_switch_outgoing_frame=typed_switch_frame.SELECTOR
                                            if outgoing_frame else None,
                                            switch_interposed_pool=pool_data,
                                            switch_outgoing_stack=pool_switch_frame.STACK_POLICY
                                            if pool_frame else None,
                                            switch_outgoing_stack_fixed_pool=pool_frame and not pool_data,
                                            switch_thunks=thunk_selector,
                                            engine_track_rom=rom if thunk_selector == music.SELECTOR else None,
                                            switch_thunk_premises=switch_data_thunks.StorePremises(
                                                switch_data_thunks.premise_records(manifest))
                                            if thunk_selector else None)
    if pool_frame:
        import local_long_branch_profile as local_long_branch
        recorded = manifest["local_long_branches"] if long_branches else None
        if recorded is not None:
            local_long_branch.validate_record(recorded)
        if local_long_branch.record(instructions, address) != recorded:
            raise ValueError("switch local long branches must be recorded exactly")
    if thunk_selector:
        # The thunk binding's own literal rules: no object or literal may name a
        # code entry or a reserved thunk, so no data word can become a call target.
        function_thunk.verify_data_bindings(calls, data_relocations, objects, entries)
        # Nor may an object's address or bound value lie inside any indexed function
        # span, the caller's own span included.
        spans = [(int(entry["rom"], 16) & ~1, int(entry["end"], 16)) for entry in entries]
        spans.append((address, address + len(data)))
        for name, value in data_relocations.values():
            for target in (objects[name], value):
                if function_thunk.reserved(target) or any(start <= rom_mirror.canonical(target) & ~1 < end for start, end in spans):
                    raise ValueError("switch thunk callers cannot bind code entries "
                                     "or indexed function spans as data")
        function_thunk.verify_literal_bindings(data, address, instructions, calls, mapping, {})
    if complete_data:
        # The default policy still admits only the table pointer and typed
        # objects. The separate explicit policy binds every extra u16 word.
        reached_literals = {
            ((item.address + 4) & ~3) + operand.mem.disp
            for item in instructions for operand in item.operands
            if operand.type == ARM_OP_MEM and operand.mem.base == ARM_REG_PC}
        expected_literals = {address + descriptor["literal"]} | {
            address + offset for offset in (*data_relocations, *functions)}
        if scalar_data:
            if [manifest["scalars"], manifest.get("wide_scalars", []), manifest.get("control_words", [])] != \
                    list(switch_scalar_word_classes(
                        data, address, instructions, descriptor, data_relocations, functions,
                        bios=(rom, mapping, calls, control_words.undeclared if declared is None else declared))):
                raise ValueError("complete reachable u16 scalar literal-word coverage is required")
            expected_literals.update(address + offset for offset in (*scalars, *wide, *controls))
        if reached_literals != expected_literals:
            raise ValueError("complete switch-data literal-word coverage is required")
    if function_data or thunk_selector or fixed_frame:
        # #139's rules: no reached literal names the caller's own bytes except
        # the table pointer, and the dispatch load is that pointer's only reader.
        function_thunk.verify_own_span_literals(data, address, instructions, descriptor["literal"])
        pointer_loads = {
            item.address for item in instructions for operand in item.operands
            if operand.type == ARM_OP_MEM and operand.mem.base == ARM_REG_PC and
            ((item.address + 4) & ~3) + operand.mem.disp == address + descriptor["literal"]}
        if pointer_loads != {address + descriptor["dispatch"] + 2}:
            raise ValueError("switch table pointer must be read only by its dispatch load")
    if pool_data:
        # The table pointer is identified by its use: the dispatch load is its
        # only reader. Each interposed word is an ordinary reached literal,
        # already bound above as a typed object or an exact u16 scalar.
        pool_start = ((address + descriptor["dispatch"] + 13) & ~3) - address
        pool = set(range(pool_start, descriptor["literal"], 4))
        if not pool:
            raise ValueError("interposed switch pool requires at least one interposed word")
        if not pool <= set(data_relocations) | set(scalars):
            raise ValueError("interposed switch pool words must be typed objects or u16 scalars")
        pointer_loads = {
            item.address for item in instructions for operand in item.operands
            if operand.type == ARM_OP_MEM and operand.mem.base == ARM_REG_PC and
            ((item.address + 4) & ~3) + operand.mem.disp == address + descriptor["literal"]}
        if pointer_loads != {address + descriptor["dispatch"] + 2}:
            raise ValueError("switch table pointer must be read only by its dispatch load")
    if thunk_selector == music.SELECTOR:
        return instructions, music.CONTROL_FLOW
    return instructions, CALL_SUMMARY if calls else "closed leaf CFG"


def thumb_stack_adjustment(instruction):
    if instruction.size != 2 or instruction.bytes[1] != 0xB0:
        return None
    words = instruction.bytes[0] & 0x7F
    return -words if instruction.bytes[0] & 0x80 else words


def thumb_literal_stack_adjustment(instruction, data, address):
    """Recognize only an adjacent literal LDR / ADD SP, low-register pair.

    The caller must also prove that the LDR is the ADD's sole CFG predecessor.
    Literal ownership is checked with every other reachable PC-relative load.
    No scalar constant or pointer/index fact is introduced by this rule.
    """
    offset = instruction.address - address
    if instruction.size != 2 or offset < 2 or \
            instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID):
        return None
    addition = int.from_bytes(instruction.bytes, "little")
    if (addition & 0xFFC7) != 0x4485:
        return None
    load = struct.unpack_from("<H", data, offset - 2)[0]
    if (load & 0xF800) != 0x4800 or ((load >> 8) & 7) != ((addition >> 3) & 7):
        return None
    literal = ((instruction.address + 2) & ~3) + 4 * (load & 0xFF)
    if not address <= literal or literal + 4 > address + len(data):
        raise ValueError("stack adjustment literal is outside the function")
    displacement = struct.unpack_from("<i", data, literal - address)[0]
    if not displacement or displacement % 4 or abs(displacement) > 4096:
        raise ValueError("stack adjustment literal is not a bounded aligned displacement")
    return displacement // 4


def thumb_shifted_stack_release(instruction, data, address):
    """Recognize MOVS Rd,#N; LSLS Rd,Rd,#S; ADD SP,Rd only: agbcc's release of a frame too large for ADD SP,#imm.

    The caller must also prove that each of the first two instructions is the next one's sole CFG
    predecessor.  The displacement is exact and positive; like every other release it is checked
    against the tracked frame.  No scalar constant or pointer/index fact is introduced by this rule.
    """
    offset = instruction.address - address
    if instruction.size != 2 or offset < 4 or instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID):
        return None
    addition = int.from_bytes(instruction.bytes, "little")
    if (addition & 0xFFC7) != 0x4485:
        return None
    register = (addition >> 3) & 7
    moved, shifted = struct.unpack_from("<HH", data, offset - 4)
    if (moved & 0xFF00) != (0x2000 | (register << 8)) or (shifted & 0xF800) or \
            (shifted & 7) != register or ((shifted >> 3) & 7) != register:
        return None
    value = (moved & 255) << ((shifted >> 6) & 31)
    if not value or value % 4 or value > 4096:
        raise ValueError("shifted stack release is not a bounded aligned displacement")
    return value // 4


def thumb_shifted_stack_constant(instruction, data, address):
    """Recognize MOVS Rd,#N; LSLS Rd,Rd,#S; ADD Rd,SP,Rd only.

    Both intermediate edges must be proved unique by the CFG verifier. This
    value is solely an input to bounded stack-alias formation, not an index fact.
    """
    offset = instruction.address - address
    if instruction.size != 2 or offset < 4 or \
            instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID) or \
            instruction.bytes[1] != 0x44 or not 0x68 <= instruction.bytes[0] <= 0x6F:
        return None
    register = instruction.bytes[0] - 0x68
    moved, shifted = struct.unpack_from("<HH", data, offset - 4)
    if (moved & 0xFF00) != (0x2000 | (register << 8)) or (shifted & 0xF800) or \
            (shifted & 7) != register or ((shifted >> 3) & 7) != register:
        return None
    shift = (shifted >> 6) & 31
    if not shift:
        return None
    value = (moved & 255) << shift
    if value > 0xFFFFFFFF:
        raise ValueError("shifted stack offset overflows a 32-bit scalar")
    return ARM_REG_R0 + register, value


def thumb_literal_stack_constant(instruction, data, address):
    """Recognize adjacent literal LDR Rd / ADD Rd,SP,Rd only.

    The load must be the addition's sole CFG predecessor, and the literal must
    remain outside reachable code. This value forms only a bounded stack alias.
    """
    offset = instruction.address - address
    if instruction.size != 2 or offset < 2 or \
            instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID) or \
            instruction.bytes[1] != 0x44 or not 0x68 <= instruction.bytes[0] <= 0x6F:
        return None
    register = instruction.bytes[0] - 0x68
    load = struct.unpack_from("<H", data, offset - 2)[0]
    if (load & 0xF800) != 0x4800 or ((load >> 8) & 7) != register:
        return None
    literal = ((instruction.address + 2) & ~3) + 4 * (load & 255)
    if not address <= literal or literal + 4 > address + len(data):
        raise ValueError("stack alias literal is outside the function")
    value = struct.unpack_from("<I", data, literal - address)[0]
    if value % 4 or value > 4096:
        raise ValueError("stack alias literal is not a bounded aligned offset")
    return ARM_REG_R0 + register, value


def uses_stack_frame(instructions):
    return any(thumb_stack_adjustment(instruction) is not None or
               any((operand.type == ARM_OP_MEM and operand.mem.base == ARM_REG_SP) or
                   (operand.type == ARM_OP_REG and operand.reg == ARM_REG_SP)
                   for operand in instruction.operands)
               for instruction in instructions)


def register_alias_assignment(instruction, aliases):
    operands = instruction.operands
    if instruction.size != 2 or instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID) or \
            not operands or operands[0].type != ARM_OP_REG:
        return None
    source = None
    displacement = 0
    if instruction.mnemonic in ("mov", "movs") and len(operands) == 2 and \
            operands[1].type == ARM_OP_REG:
        source = operands[1].reg
    elif instruction.mnemonic in ("add", "adds", "sub", "subs") and \
            len(operands) in (2, 3) and operands[-1].type == ARM_OP_IMM:
        if len(operands) == 2:
            source = operands[0].reg
        elif operands[1].type == ARM_OP_REG:
            source = operands[1].reg
        displacement = operands[-1].imm
        if instruction.mnemonic.startswith("sub"):
            displacement = -displacement
    if source not in aliases:
        return None
    return operands[0].reg, aliases[source] + displacement, source


def stack_alias_assignment(instruction, aliases, depth, constants):
    assignment = register_alias_assignment(instruction, {**aliases, ARM_REG_SP: -4 * depth})
    operands = instruction.operands
    if assignment is None and instruction.size == 2 and instruction.mnemonic == "add" and \
            instruction.cc in (ARM_CC_AL, ARM_CC_INVALID) and len(operands) == 3 and \
            all(operand.type == ARM_OP_REG and not operand.shift.type and
                not operand.shift.value and not operand.subtracted for operand in operands):
        destination = operands[0].reg
        if ARM_REG_R0 <= destination <= ARM_REG_R0 + 7 and \
                instruction.bytes == bytes((0x68 + destination - ARM_REG_R0, 0x44)) and \
                operands[1].reg == ARM_REG_SP and operands[2].reg == destination and \
                destination in constants:
            assignment = (destination, constants[destination] - 4 * depth, ARM_REG_SP)
    if assignment is None:
        return None
    offset = assignment[1]
    if not -4 * depth <= offset <= 0:
        raise FrameAccess("stack alias arithmetic leaves the tracked frame")
    return assignment


def thumb_incoming_narrow_read(instruction, data, address, depth):
    """(register, entry-SP offset, width) of an exact incoming narrow read pair, else None.

    The pair is a 16-bit `add Rd, sp, #imm` addressing entry SP or above, or `mov Rd, sp`,
    immediately followed by `ldrb` or `ldrh Rd, [Rd, #imm]` on the same low register that
    reads at or above entry SP. Neither load has an SP-relative encoding, so the compiler
    forms the address first; agbcc copies SP when the load's own offset reaches the word.
    The load overwrites Rd, so no stack address outlives the pair, and the bytes it reads lie
    in one aligned incoming word that a direct `ldr Rt, [sp, #imm]` at this depth reaches.
    A `mov Rd, sp` whose load reads below entry SP is no such pair: it stays a stack alias.
    """
    raw = bytes(instruction.bytes)
    operands = instruction.operands
    if instruction.size != 2 or len(raw) != 2 or instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID) or \
            len(operands) not in (2, 3) or any(operand.type != ARM_OP_REG for operand in operands[:2]) or \
            operands[1].reg != ARM_REG_SP:
        return None
    encoded = int.from_bytes(raw, "little")
    if instruction.mnemonic == "add" and encoded & 0xF800 == 0xA800 and len(operands) == 3 and \
            operands[2].type == ARM_OP_IMM and operands[2].imm == 4 * (encoded & 0xFF):
        register, offset = (encoded >> 8) & 7, 4 * (encoded & 0xFF) - 4 * depth
        if offset < 0:
            return None
    elif instruction.mnemonic == "mov" and encoded & 0xFFF8 == 0x4668 and len(operands) == 2:
        register, offset = encoded & 7, -4 * depth
    else:
        return None
    following = instruction.address + 2 - address
    if operands[0].reg != ARM_REG_R0 + register or not 0 <= following <= len(data) - 2:
        return None
    load = struct.unpack_from("<H", data, following)[0]
    width = {0x7800: 1, 0x8800: 2}.get(load & 0xF800)
    if width is None or load & 7 != register or (load >> 3) & 7 != register:
        return None
    offset += width * ((load >> 6) & 0x1F)
    if offset < 0 or 4 * depth + offset - offset % 4 > 1020:
        return None
    return ARM_REG_R0 + register, offset, width


# A word that may hold the return address counts here, also one stored through an address that only some paths have.
RETURN_WORD_INDEX = "variable stack indices exclude pointer-bearing or return-carrying local words"


def stack_alias_store(stack, pointer_slots, aliases, return_registers,
                      offset, width, register, *, pointer_proof=None, certain=True):
    """Apply an existing scalar store's bounded stack/provenance effects.

    ``certain``: the address holds on every path here (certain_address).  Otherwise the store may miss the word: a
    pointer-bearing word stays one, and the word does not come to hold the return address."""
    if width not in (1, 2, 4) or offset % width or \
            not -4 * len(stack) <= offset or offset + width > 0:
        raise FrameAccess("stack-alias access is unaligned or outside the tracked frame")
    pointer_word = offset - offset % 4
    if pointer_word in pointer_slots and width != 4:
        raise ValueError("partial access to a pointer-bearing local word")
    slot = (offset + 4 * len(stack)) // 4
    if register in aliases:
        from conditional_local_buffer_profile import ConditionalLocalBufferProof, PAYLOAD_FIELDS
        if type(pointer_proof) is not ConditionalLocalBufferProof or \
                pointer_proof.policy not in PAYLOAD_FIELDS or width != 4:
            raise ValueError("stack aliases cannot be stored or spilled")
        if not certain:
            raise ValueError(certain_address.STORED)
        value = aliases[register]
        if value % 4 or register in return_registers:
            raise ValueError("payload pointer store requires aligned local-pointer provenance")
        pointer_proof.access(offset, 4, stack)
        pointer_proof.validate_pointer_value(value, stack)
        stack[slot] = (False, stack[slot][1], stack[slot][2])
        pointer_slots[offset] = value
        return True
    if not stack[slot][2]:
        raise FrameAccess("stack-alias store overlaps a saved register or return-address word")
    stack[slot] = (certain and width == 4 and register in return_registers,
                   stack[slot][1], stack[slot][2])
    if certain:
        pointer_slots.pop(pointer_word, None)


def thumb_stack_alias_stm(instruction, aliases, depth):
    """Recognize exact Thumb-1 STMIA writeback through a known stack alias.

    Base-in-list forms are deliberately excluded. All source registers must be
    low scalar registers; callers apply the ordinary store effects to each word
    and retain the exact one-past writeback alias for later uses and CFG joins.
    """
    operands = instruction.operands
    if not instruction.mnemonic.startswith("stm") or not operands or \
            operands[0].type != ARM_OP_REG or operands[0].reg not in aliases:
        return None
    encoded = int.from_bytes(instruction.bytes, "little")
    base = ARM_REG_R0 + ((encoded >> 8) & 7)
    registers = tuple(ARM_REG_R0 + bit for bit in range(8) if encoded & (1 << bit))
    read, written = instruction.regs_access()
    if instruction.size != 2 or len(instruction.bytes) != 2 or \
            encoded & 0xF800 != 0xC000 or \
            instruction.mnemonic != "stm" or not instruction.writeback or \
            instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID) or \
            not registers or base in registers or \
            tuple(operand.reg for operand in operands) != (base, *registers) or \
            any(operand.type != ARM_OP_REG or operand.shift.type or
                operand.shift.value or operand.subtracted for operand in operands) or \
            set(read) != {base, *registers} or set(written) != {base}:
        raise ValueError("unsupported stack-alias STM encoding or register list")
    offset = aliases[base]
    if offset % 4 or not -4 * depth <= offset or offset + 4 * len(registers) > 0:
        raise FrameAccess("stack-alias STM is unaligned or outside the tracked frame")
    if any(register in aliases for register in registers):
        raise ValueError("stack aliases cannot be stored or spilled")
    return base, offset, registers


def thumb_stack_alias_ldm(instruction, aliases, depth):
    """Recognize one exact Thumb-1 LDMIA word with a distinct low base."""
    operands = instruction.operands
    if not instruction.mnemonic.startswith("ldm") or not operands or \
            operands[0].type != ARM_OP_REG or operands[0].reg not in aliases:
        return None
    encoded = int.from_bytes(instruction.bytes, "little")
    base = ARM_REG_R0 + ((encoded >> 8) & 7)
    registers = tuple(ARM_REG_R0 + bit for bit in range(8) if encoded & (1 << bit))
    read, written = instruction.regs_access()
    if instruction.size != 2 or len(instruction.bytes) != 2 or \
            encoded & 0xF800 != 0xC800 or \
            instruction.mnemonic != "ldm" or not instruction.writeback or \
            instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID) or \
            len(registers) != 1 or base in registers or \
            tuple(operand.reg for operand in operands) != (base, *registers) or \
            any(operand.type != ARM_OP_REG or operand.shift.type or
                operand.shift.value or operand.subtracted for operand in operands) or \
            set(read) != {base} or set(written) != {base, *registers}:
        raise ValueError("unsupported stack-alias LDM encoding or register list")
    offset = aliases[base]
    if offset % 4 or not -4 * depth <= offset or offset + 4 > 0:
        raise FrameAccess("stack-alias LDM is unaligned or outside the tracked frame")
    return base, offset, registers[0]


def thumb_buffer_alias_ldm(instruction, aliases):
    """Recognize exact multi-word Thumb-1 reads through a known buffer alias.

    The buffer replay checks every source word before applying writeback.
    This does not change the separate single-word stack/return transfer rule.
    """
    operands = instruction.operands
    if not instruction.mnemonic.startswith("ldm") or not operands or \
            operands[0].type != ARM_OP_REG or operands[0].reg not in aliases:
        return None
    encoded = int.from_bytes(instruction.bytes, "little")
    base = ARM_REG_R0 + ((encoded >> 8) & 7)
    registers = tuple(ARM_REG_R0 + bit for bit in range(8) if encoded & (1 << bit))
    read, written = instruction.regs_access()
    if instruction.size != 2 or len(instruction.bytes) != 2 or \
            encoded & 0xF800 != 0xC800 or \
            instruction.mnemonic != "ldm" or not instruction.writeback or \
            instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID) or \
            len(registers) < 2 or base in registers or \
            tuple(operand.reg for operand in operands) != (base, *registers) or \
            any(operand.type != ARM_OP_REG or operand.shift.type or
                operand.shift.value or operand.subtracted for operand in operands) or \
            set(read) != {base} or set(written) != {base, *registers}:
        raise ValueError("unsupported buffer-alias LDM encoding or register list")
    return base, aliases[base], registers


CALLER_CLOBBERED = (ARM_REG_R0, ARM_REG_R1, ARM_REG_R2,
                    ARM_REG_R3, ARM_REG_R12, ARM_REG_LR)


def root_scratch_join_dead(buffer_proof, data, address, successor, register, previous, incoming, decoder):
    from named_data_buffer_profile import root_scratch_join_dead as dead
    return dead(buffer_proof, data, address, successor, register, previous, incoming, decoder)


def merge_possible_aliases(previous, incoming):
    merged = dict(previous)
    for register, offset in incoming:
        if register in merged and merged[register] != offset:
            raise ValueError("inconsistent possible pointer offsets at control-flow join")
        merged[register] = offset
    return tuple(sorted(merged.items()))


def join_word(previous, incoming):
    """Two states' values of one frame word, or None.  Equal values keep the value, as every word join
    always has; a call-target fact joins as register facts do (call_via.join: two facts of one value
    give the union of their origins and crossings, a fact and a plain value give nothing).  Only a
    closure-slot walk holds such facts in words."""
    if previous is None or incoming is None or previous[0] != incoming[0]:
        return None
    if isinstance(previous[1], call_via.FACTS) or isinstance(incoming[1], call_via.FACTS):
        # Never equality here: a fact equals a plain int of its value, and the plain path's value
        # has no crossing record (call_via.join refuses the mix, as for registers).
        joined = call_via.join(previous[1], incoming[1])
        return None if joined is None else (previous[0], joined)
    return previous if previous == incoming else None


def join_walk_state(previous, outgoing, stack, constants, words, merged_aliases, slots_merge=None):
    """The core walk's join of two states around their already merged register aliases.

    A state is (return registers, saved-stack flags, register aliases, constants,
    pointer-bearing slots, words); ``stack``, ``constants`` and ``words`` are the
    outgoing state's own.  The split-join rule merges at its keys through this same
    function, so the two joins cannot drift apart.  ``slots_merge`` merges the
    pointer-bearing slots: the exact merge (a disagreeing word refuses) unless the walk
    keeps conflicted words (conflicted_word_profile).
    """
    joined_words = tuple((slot, joined) for slot, value in previous[5]
                         if (joined := join_word(value, words.get(slot))) is not None)
    certain_address.check_words({slot for slot, _ in previous[4] + outgoing[4]}, dict(joined_words), previous[5], outgoing[5])
    return (previous[0] & outgoing[0],
            tuple((saved[0] and incoming[0], saved[1] and incoming[1], saved[2] and incoming[2])
                  for saved, incoming in zip(previous[1], stack)),
            merged_aliases,
            tuple((register, joined) for register, value in previous[3]
                  if (joined := call_via.join(value, constants.get(register))) is not None),
            (slots_merge or merge_possible_aliases)(previous[4], outgoing[4]), joined_words)


def stack_alias_overwritten_before_use(data, address, successor, register, decoder, *, exit_sites=frozenset(),
                                       call_kill=None):
    """Prove a differing Thumb join alias is dead at ``successor``: no path from there observes it before
    an unconditional write.

    An observation is a read of the register, a call or software interrupt, an IT instruction, an
    encoding the ARM7TDMI does not execute, a return or any other PC write, or an edge that leaves the
    body.  ``exit_sites`` are exact normal-return instructions a caller-selected policy
    has already proved discard this register; by default no exit kills it.
    ``call_kill(site, target, register)`` is a caller-selected policy for an
    unconditional direct BL: true when it has proved the callee writes the
    register before reading it, which makes the call the killing write.  By
    default every call refuses.

    This is liveness, the least fixpoint of: an instruction is live when it observes the register, or
    does not write it and has a live successor.  The register is dead at ``successor`` when that
    instruction is not live.  A path that cycles forever through instructions that neither read nor
    write it never observes it, so such a cycle is dead, and so is a loop that leaves through a write.
    """
    if not ARM_REG_R0 <= register <= ARM_REG_R12:
        return False
    end = address + len(data)
    pending, visited = [successor], set()
    while pending:
        current = pending.pop()
        if current in visited:
            continue
        visited.add(current)
        if current % 2 or not address <= current < end:
            return False
        instruction = next(decoder.disasm(data[current - address:current - address + 4],
                                         current, count=1), None)
        if call_kill is not None and instruction is not None and instruction.id == ARM_INS_BL and \
                instruction.size == 4 and current + 4 <= end and armv4t.instruction(instruction) and \
                instruction.cc in (ARM_CC_AL, ARM_CC_INVALID) and len(instruction.operands) == 1 and \
                instruction.operands[0].type == ARM_OP_IMM and \
                call_kill(current, instruction.operands[0].imm, register):
            continue
        # The ARMv4T encoding check refuses "it" first; the ARM_INS_IT test is defence in depth.
        if instruction is None or current + instruction.size > end or \
                not armv4t.instruction(instruction) or \
                instruction.id == ARM_INS_IT or any(group in instruction.groups
                    for group in (CS_GRP_CALL, CS_GRP_INT)):
            return False
        read, written = instruction.regs_access()
        if register in read:
            return False
        unconditional = instruction.cc in (ARM_CC_AL, ARM_CC_INVALID)
        if register in written and unconditional or current in exit_sites and unconditional:
            continue
        if instruction.id == ARM_INS_B:
            if len(instruction.operands) != 1 or instruction.operands[0].type != ARM_OP_IMM:
                return False
            targets = (instruction.operands[0].imm,)
            if not unconditional:
                targets += (current + instruction.size,)
        elif CS_GRP_JUMP in instruction.groups or ARM_REG_PC in written:
            # This includes returns: no result/scratch alias is discarded at exit.
            return False
        else:
            targets = (current + instruction.size,)
        pending.extend(targets)
    # Every instruction reachable from `successor` without passing a write has been visited, and none
    # observes the register (each observation returned above), so the least fixpoint holds nowhere:
    # nothing is live.  A cycle among them observes nothing on any pass, and every way out of it is a
    # visited edge.  (The fixpoint used here before, "every successor is safe" grown from the writes,
    # refused such a cycle although no path could observe the value.)
    return True


class _LoopReplayRequired(Exception):
    """A plain buffer-callee join disagreed; replay that callee path by path.

    Deliberately not a ValueError, so it is never reported as a refusal.
    """


LOOP_REPLAY_STATE_BUDGET = 4096
# The per-proof counter only ever increases: states are never refunded, not even
# for a replay that later refuses or is discarded.  Normal (joined) passes,
# including nested ones, are not counted.
LOOP_REPLAY_TOTAL_BUDGET = 65536
_WORD = 0xFFFFFFFF


def loop_replay_transfer(instruction, known, flags):
    """Exact effect of one Thumb instruction on known register values and CMP flags.

    Only unconditional 16-bit MOV/ADD/SUB of exactly known R0-R12 values are
    tracked; any other write forgets the register.  A call forgets R0-R3, R12
    and LR (the returning-ABI premise the buffer proof already uses for aliases
    in R4-R11).  ``flags`` is the exact operand pair of the last CMP whose two
    operands were known; every other flag-setting instruction or call forgets it.
    """
    read, written = instruction.regs_access()
    operands = instruction.operands
    call = CS_GRP_CALL in instruction.groups or CS_GRP_INT in instruction.groups
    unconditional = instruction.cc in (ARM_CC_AL, ARM_CC_INVALID)
    value = None
    if instruction.size == 2 and unconditional and operands and \
            operands[0].type == ARM_OP_REG and ARM_REG_R0 <= operands[0].reg <= ARM_REG_R12 and \
            all(not operand.shift.type and not operand.shift.value and not operand.subtracted
                for operand in operands if operand.type == ARM_OP_REG):
        mnemonic = instruction.mnemonic
        def known_operand(operand):
            if operand.type == ARM_OP_IMM:
                return operand.imm
            if operand.type == ARM_OP_REG:
                return known.get(operand.reg)
            return None
        if mnemonic in ("mov", "movs") and len(operands) == 2:
            value = known_operand(operands[1])
        elif mnemonic in ("add", "adds", "sub", "subs") and len(operands) in (2, 3):
            values = [known_operand(operand) for operand in operands]
            if len(operands) == 2:
                values = [values[0], values[1]]
            else:
                values = values[1:]
            if None not in values:
                value = values[0] + values[1] if mnemonic.startswith("add") else values[0] - values[1]
    updated = {register: number for register, number in known.items()
               if register not in written and not (call and register in CALLER_CLOBBERED)}
    if value is not None:
        updated[operands[0].reg] = value & _WORD
    if instruction.id == ARM_INS_CMP and unconditional and instruction.size == 2 and \
            len(operands) == 2 and operands[0].type == ARM_OP_REG:
        left = known.get(operands[0].reg)
        right = operands[1].imm if operands[1].type == ARM_OP_IMM else \
            known.get(operands[1].reg) if operands[1].type == ARM_OP_REG else None
        flags = (left, right & _WORD) if left is not None and right is not None else None
    elif call or instruction.update_flags or ARM_REG_CPSR in written or \
            instruction.mnemonic in ("cmp", "cmn", "tst"):
        flags = None
    return tuple(sorted(updated.items())), flags


def loop_replay_condition(cc, flags):
    """Evaluate a Thumb condition from the exact operands of a CMP."""
    left, right = flags
    result = (left - right) & _WORD
    negative, zero = result >> 31, result == 0
    carry = left >= right
    overflow = ((left ^ right) & (left ^ result)) >> 31
    conditions = {
        ARM_CC_EQ: zero, ARM_CC_NE: not zero, ARM_CC_HS: carry, ARM_CC_LO: not carry,
        ARM_CC_MI: negative == 1, ARM_CC_PL: negative == 0,
        ARM_CC_VS: overflow == 1, ARM_CC_VC: overflow == 0,
        ARM_CC_HI: carry and not zero, ARM_CC_LS: not carry or zero,
        ARM_CC_GE: negative == overflow, ARM_CC_LT: negative != overflow,
        ARM_CC_GT: not zero and negative == overflow, ARM_CC_LE: zero or negative != overflow,
    }
    if cc not in conditions:
        raise ValueError("unsupported condition in bounded loop replay")
    return conditions[cc]


# Forwarded buffer stack arguments ride in the alias map under non-register keys:
# a live slot is keyed by its (negative) entry-SP-relative word offset, and a
# released word that still holds the pointer by FORWARD_STALE_BASE + its offset.
FORWARD_STALE_BASE = -(1 << 24)


def forwarded_slots(aliases):
    """Entry-SP-relative words of this frame holding live forwarded buffer pointers."""
    return [key for key in aliases if FORWARD_STALE_BASE // 2 < key < 0]


def stale_words(aliases):
    """{entry-SP-relative offset: key} of released words that may still hold a buffer pointer."""
    return {key - FORWARD_STALE_BASE: key for key in aliases if key < FORWARD_STALE_BASE // 2}


def without_keys(result, keys):
    """A callee result without ``keys``, of the same type and with the same attributes: a word walk's
    WordResult keeps its words (its constructor takes them too, so it cannot be rebuilt from items)."""
    import copy
    kept = copy.copy(result)
    for key in keys:
        kept.pop(key, None)
    return kept


def sp_immediate_access(instruction):
    """(width, transfer register) of a Thumb `ldr/str{,h,b}, ldrs{h,b} Rd,[sp,#imm]`, else None."""
    widths = {"ldr": 4, "str": 4, "ldrh": 2, "strh": 2, "ldrb": 1, "strb": 1, "ldrsh": 2, "ldrsb": 1}
    operands = instruction.operands
    if instruction.size != 2 or instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID) or \
            instruction.mnemonic not in widths or len(operands) != 2 or \
            operands[0].type != ARM_OP_REG or operands[1].type != ARM_OP_MEM or \
            operands[1].mem.base != ARM_REG_SP or operands[1].mem.index or instruction.writeback:
        return None
    return widths[instruction.mnemonic], operands[0].reg


def plain_stack_use(instruction):
    """True when SP is untouched or used only by PUSH/POP, ADD/SUB SP,#imm or [sp,#imm]."""
    read, written = instruction.regs_access()
    if ARM_REG_SP not in read and ARM_REG_SP not in written:
        return True
    return instruction.mnemonic in ("push", "pop") or thumb_stack_adjustment(instruction) is not None or \
        sp_immediate_access(instruction) is not None


def reserved_overlap(reserved, offset, width):
    """True when the bytes [offset, offset + width) touch one of the ``reserved`` words (entry-SP
    offsets of aligned words): forwarded_slot_profile's reserved forwarded words."""
    return any(word < offset + width and offset < word + 4 for word in reserved)


def reserved_reach(offset, width, what):
    """The refusal of an access through a frame address that touches a reserved forwarded word."""
    start = f"entry_SP-0x{-offset:X}" if offset < 0 else f"entry_SP+0x{offset:X}"
    return FrameAccess(f"{what} reaches a reserved forwarded pointer word ({width} bytes at {start})")


# Every ledger an inspection writes (BufferCallProof._snapshot_ledgers), by name.  The forwarded-slot ledgers are
# None on a proof without the default forwarding, the store-bound and motion ledgers on one without those rules.
Ledgers = collections.namedtuple("Ledgers", (
    "loop_replays", "dependencies", "callee_clobbers", "callee_trusted", "far_jumps", "bios", "copies", "switches",
    "dead", "split_joins", "call_via_records", "call_via_effective", "forward_slot_records", "forward_trusted_calls",
    "forward_releases", "forward_callee_releases", "store_bounds", "motion", "spline", "released_rows", "released_kills",
    "released_unmarked", "released_calls", "iwram_image_calls", "fresh_block_uses", "image_summaries",
    "closure_captures", "forward_reserved_records", "conflicted_joins", "released_joins", "callee_index_retries",
    "call_via_premise_uses", "runtimes"))

# What an inspection's records in each ledger are, for the dead-register proof kept over an inspection that needed a
# premise (dead_register.DeadStackRegisters.prefer):
# * "premise": records whose report lines state a premise.  The inspection is premise-bearing when one is new:
#   a loop replay that trusts a register across an unwalked call, a BIOS summary, a call-via target resting on
#   crossed calls, a forwarded-slot release or trusted call, a store bound (STORE premise; its measure pass ends
#   paths unverified), a motion wrapper summary, a boot-image call or summary, a fresh-block row or a call-via
#   premise row;
# * "evidence": premise-free records, dropped with a replaced inspection as the refused-inspection fallback drops
#   them (the call is then one the walk does not inspect);
# * "kept": the released-scratch rule's ledgers, which a later call of an inner callee reads; a replaced
#   inspection leaves them as they are (they only ever mark and refuse).
# The closure-slot call captures (closure_slot_profile.capture_snapshot) are walk state, not records: "evidence",
# so an aborted or replaced pass's call-via visits go with it.
# A ledger with no entry here, or with a kind that is none of the three, is unclassified: an inspection that
# changed one is kept as it is (``_unclassified_since``), since a later step may refuse by the record.
LEDGER_KINDS = dict(
    loop_replays="premise", dependencies="evidence", callee_clobbers="evidence", callee_trusted="evidence",
    far_jumps="evidence", bios="premise", copies="evidence", switches="evidence", dead="evidence",
    split_joins="evidence", call_via_records="premise", call_via_effective="evidence", forward_slot_records="evidence",
    forward_trusted_calls="premise", forward_releases="premise", forward_callee_releases="premise",
    store_bounds="premise", motion="premise", spline="premise", released_rows="kept", released_kills="kept",
    released_unmarked="kept", released_calls="kept", iwram_image_calls="premise", fresh_block_uses="premise",
    image_summaries="premise", closure_captures="evidence", forward_reserved_records="evidence",
    conflicted_joins="evidence", released_joins="evidence", callee_index_retries="premise",
    call_via_premise_uses="premise", runtimes="evidence")


def _ledger_premised(name, before, after):
    """Whether ledger ``name`` went from ``before`` to ``after`` with a new record that states a premise."""
    if before == after:
        return False
    if name == "loop_replays":         # a replay that trusts nothing states none (its pruned edges are proved)
        return any(record[3] for callee, records in after.items() for record in records - before.get(callee, set()))
    if name == "callee_index_retries":  # a callee retry states one only with premise rows
        return any(callee_index.premised(json.loads(key)) for key in after - before)
    if name == "call_via_records":     # a target the walk resolved from a fact states none
        return any(len(record["premises"]) > len(before.get(key, {}).get("premises", ()))
                   for key, record in after.items())
    return True


class BufferCallProof:
    word_provenance = False
    callee_frames = False
    single_word_stores = False
    exact_alias_state_budget = None
    # Opt-in per class: buffer pointers an inspected callee stores into its own frame as
    # outgoing stack arguments (see forwarded_slot_step); off keeps every such store refused.
    forwarded_stack_arguments = False
    default_forwarding = False      # forwarded_slot_profile: set only by forward_slots=True
    forward_slot_records = forward_trusted_calls = forward_callee_releases = frozenset()
    # Reserved forwarded words (forwarded_slot_profile.RESERVED_RECHECK), on the default forwarding proofs
    # only: {callee: its reserved words} while the callee's alias-path walk runs, and the words of the
    # callee whose core walk re-run is in progress, while that re-run walks the callees given its own
    # frame addresses (None everywhere else).
    forward_reserved = None
    forward_reserved_scope = None
    forward_reserved_records = frozenset()    # (callee, its reserved words) of every re-run that passed
    # Opt-in per class (read from the class's own __dict__, never inherited): a
    # subclass's hooks and ledgers have not been reviewed against per-state exploration.
    _loop_replay_opt_in = True
    loop_replay = False
    index_policy = None
    # The default stack-index retry's record (default_stack_index_profile); None on every other walk.
    stack_index_retry = None
    # The call-free R12 exit join retry's record and the root joins its walk saw (r12_exit_join_profile);
    # None on every other walk.
    r12_join_retry = None
    r12_join_watch = None
    # That retry's relaxation of the plain walk (r12_exit_join_profile.Modulo), set only on the plain proof
    # of its re-run of the plain walk; None on every other walk.
    r12_modulo = None
    # The closure-slot retry's words and record (closure_slot_profile); None on every other walk.
    closure_slots = None
    closure_retry = None
    # Reviewed callee store bounds (store_bound_premise_profile): the pass's StoreBounds, attached only
    # by that rule's retry, and the admitted retry's record; None on every other walk.
    store_bounds = None
    store_bound_retry = None
    # Opt-in RuntimeSummaries (runtime_summary_profile): exact canonical division
    # entries become proved leaf calls; None keeps every runtime refused.
    runtime_summaries = None
    # Plain-path BIOS SWI wrapper summaries (bios_wrapper_summary_profile), set only by
    # BufferCallProof(..., bios_wrappers=True); None keeps every wrapper walked and refused.
    bios_summaries = None
    # Default-path CopySummaries (copy_helper_summary_profile), set per plain instance only.
    copy_summaries = None
    # Default-path MotionSummaries (motion_wrapper_summary_profile), set with the copy summaries only.
    motion_summaries = None
    # Default-path SplineSummaries (spline_summary_profile), set with the copy summaries only.
    spline_summaries = None
    # Default-path ImageSummaries (iwram_image_summary_profile), set with the copy summaries only.
    image_summaries = None
    # Default-path SwitchCallees (switch_callee_profile), set per plain instance only.
    switch_callees = None
    # Default-path OwnerSwitch (owner_switch_buffer_profile), bound per plain instance only.
    owner_switch = None
    # Default-path DeadStackRegisters (dead_register), set only by
    # BufferCallProof(..., dead_registers=True) on the exact plain and function-literal
    # stack-argument proofs; None keeps every refused callee inspection a refusal.
    dead_registers = None

    """Check bounded buffer arguments and their aliases against the current ROM."""

    def __init__(self, rom, mapping, stack_arguments=False, *, discarded_exit_scratch=None, bios_fill_proof=None,
                 loop_replay=False, bios_wrappers=False, copy_helper_index=None,
                 switch_callee_index=None, dead_registers=False, call_via_targets=False, forward_slots=False,
                 fresh_blocks=None, stack_index_premises=None, call_via_premises=None, leaf_index=None,
                 watch_bounds=None):
        # Exact call-via targets (call_via_target_profile) on the default route only: its
        # constructors and their replays opt in; every other route keeps the thunk refusal.
        self.call_via_targets = call_via_targets is True
        if bios_wrappers is not False:
            if bios_wrappers is not True or type(self) not in (BufferCallProof, FunctionBufferCallProof) or \
                    discarded_exit_scratch is not None or bios_fill_proof is not None:
                raise ValueError("BIOS wrapper summaries require the plain or function-literal buffer proof")
            from bios_wrapper_summary_profile import BiosWrapperSummaries
            self.bios_summaries = BiosWrapperSummaries()
        # Replay is stated in the report (loop_replay_lines) and bound in the fingerprint, so
        # only producers whose reports carry and check those lines may ask for it.
        self.loop_replay = loop_replay is True
        if discarded_exit_scratch is not None:
            from local_long_branch_profile import validate_discarded_exit_scratch
            validate_discarded_exit_scratch(discarded_exit_scratch)
            if stack_arguments:
                raise ValueError("discarded scratch is separate from stack-passed buffer aliases")
            discarded_exit_scratch = json.loads(json.dumps(discarded_exit_scratch))
        if bios_fill_proof is not None:
            from bios_cpuset_fill_profile import BiosFillProof
            if type(bios_fill_proof) is not BiosFillProof or stack_arguments or \
                    discarded_exit_scratch is not None or bios_fill_proof.rom != rom or \
                    bios_fill_proof.mapping != mapping:
                raise ValueError("BIOS fill requires its separate fresh exact local proof")
        self.bios_fill_proof = bios_fill_proof
        self.discarded_exit_scratch = discarded_exit_scratch
        if copy_helper_index is not None:
            from copy_helper_summary_profile import CopySummaries
            # Scratch and BIOS-fill policies already refuse stack arguments above.
            if type(self) not in (BufferCallProof, FunctionBufferCallProof) or stack_arguments is not True:
                raise ValueError("copy summaries require the plain or function-literal stack-argument buffer proof")
            self.copy_summaries = CopySummaries(rom, mapping, copy_helper_index)
            from motion_wrapper_summary_profile import MotionSummaries
            self.motion_summaries = MotionSummaries(rom, mapping)
            from spline_summary_profile import SplineSummaries
            self.spline_summaries = SplineSummaries(rom, mapping, copy_helper_index)
            from iwram_image_summary_profile import ImageSummaries
            self.image_summaries = ImageSummaries(rom)
        if switch_callee_index is not None:
            from switch_callee_profile import SwitchCallees
            # Scratch and BIOS-fill policies already refuse stack arguments above.
            if type(self) not in (BufferCallProof, FunctionBufferCallProof) or stack_arguments is not True:
                raise ValueError("switch callees require the plain or function-literal stack-argument buffer proof")
            self.switch_callees = SwitchCallees(rom, mapping, switch_callee_index)
        if remainder_leaf.active() and type(self) is BufferCallProof and stack_arguments is True and \
                copy_helper_index is not None:
            # The default path's signed remainder retry: this plain stack-argument instance
            # summarises compiler __modsi3 (signed_remainder_leaf_profile); no other proof does.
            self.runtime_summaries = remainder_leaf.summaries(rom, mapping, copy_helper_index)
        elif type(self) is FunctionBufferCallProof and remainder_leaf.hosts_literals() and stack_arguments is True:
            # ... and the function-literal stack-argument instance, with the index of its producer
            # (data_buffer_profile's copy_helper_index, or verify_function_buffers' leaf_index).
            index = copy_helper_index if copy_helper_index is not None else leaf_index
            if index is not None:
                self.runtime_summaries = remainder_leaf.summaries(rom, mapping, index)
        if leaf_index is not None and (type(self) is not FunctionBufferCallProof or copy_helper_index is not None or
                                       not remainder_leaf.hosts_literals()):
            raise ValueError("a leaf runtime index is the function-literal buffer proof's, inside the leaf retry")
        if dead_registers is not False:
            if dead_registers is not True or stack_arguments is not True or \
                    type(self) not in (BufferCallProof, FunctionBufferCallProof):
                raise ValueError("dead stack registers require the plain or function-literal stack-argument proof")
            from dead_register import DeadStackRegisters
            self.dead_registers = DeadStackRegisters(self)
        if forward_slots is not False:
            # The default path's forwarded buffer pointer slots (forwarded_slot_profile): inspected callees
            # may store the owner's frame pointers in their own frames, released words are tracked to the
            # owner (verify_leaf_instructions) and stated in the report.
            if forward_slots is not True or stack_arguments is not True or \
                    type(self) not in (BufferCallProof, FunctionBufferCallProof) or \
                    discarded_exit_scratch is not None or bios_fill_proof is not None:
                raise ValueError("forwarded buffer slots require the plain or function-literal stack-argument proof")
            self.forwarded_stack_arguments = self.default_forwarding = True
            self.forward_slot_records, self.forward_trusted_calls = set(), set()
            self.forward_releases = {}          # owner call site -> owner entry-SP offsets released there
            self.forward_callee_releases = set()  # (inspected callee, its ADD SP) that released a live slot
            self.forward_reserved = {}
            self.forward_reserved_records = set()
        if fresh_blocks is not None:
            # fresh_block_profile: the decomp's reviewed config/fresh_block_premises.json bytes, on
            # exactly the default route's proofs that take call-via targets (it forwards their facts).
            if stack_arguments is not True or type(self) not in (BufferCallProof, FunctionBufferCallProof) or \
                    self.call_via_targets is not True:
                raise ValueError("fresh block premises require the plain or function-literal stack-argument proof "
                                 "with call-via targets")
        self.fresh_blocks = fresh_blocks
        self.fresh_block_entries = fresh_block.parse(fresh_blocks)
        self.fresh_block_checked = {}
        self.fresh_block_uses = set()
        if call_via_premises is not None:
            # call_via_premise_profile: the decomp's reviewed config/call_via_premises.json bytes, on exactly
            # the proofs that take fresh-block entries (it names one exact call-via target per row).
            if stack_arguments is not True or type(self) not in (BufferCallProof, FunctionBufferCallProof) or \
                    self.call_via_targets is not True:
                raise ValueError("call-via premises require the plain or function-literal stack-argument proof "
                                 "with call-via targets")
        self.call_via_premises = call_via_premises
        # watch_bound_profile: the decomp's reviewed config/callee_watch_bounds.json bytes, for this proof's
        # callee-saved check (callee_saved_watch.checker_for).
        self.watch_bounds = watch_bounds
        self.call_via_premise_entries = call_via_premise.parse(call_via_premises)
        self.call_via_premise_checked = {}
        self.call_via_premise_uses = set()
        # (callee, the call that entered its walk) for every active callee walk, innermost last: a call-via
        # premise row applies only in the walk its entering call began (call_via_premise_profile).
        self.call_via_entered = []
        self.discarded_exit_scratch_sites = set()
        self.rom = rom
        self.entries = json.loads(mapping) if mapping is not None else []
        if not isinstance(self.entries, list):
            raise ValueError("buffer calls require a function mapping")
        self.dependencies = {}
        self.far_jumps = {}           # an inspected callee's far jumps (far_jump_profile.observe)
        self.active = set()
        # (callee, span end) of each callee whose own frame `inspect` is walking, innermost last: a BIOS
        # memory wrapper called there with the callee's own locals is that callee's own call
        # (bios_wrapper_summary_profile.NESTED_OWN_POLICY).
        self.inspected_frames = []
        self.stack_arguments = stack_arguments
        # (return site, entry-SP offset) of the root's frame address left in R12, under the stated
        # premise (r12_exit_scratch_profile): kept by the default path's two stack-argument proofs
        # (exact types, whose reports print and bind it) and by the routes that enable it; None
        # (refused) in every other proof.
        self.r12_exit_scratch = set() if type(self) in (BufferCallProof, FunctionBufferCallProof) and \
            stack_arguments is True else None
        self.loop_replays = {}
        self.loop_replay_states = 0
        # (function, loop head) -> counted stack-cursor loop record of the owner walk (counted_stack_cursor_loop);
        # never written inside a callee check, so a callee check's snapshot need not hold it
        self.cursor_loops = {}
        # Disagreeing forward joins a stack-argument walk kept apart (SplitJoins), as
        # (walk, join, register, kept offset, split offset) keys; empty in every other proof.
        self.split_joins = {}
        # Pointer-bearing local words and released words a stack-argument walk kept without a value at
        # a join (conflicted_word_profile), as (walk, join, word, offset) records; empty in every other proof.
        self.conflicted_joins, self.released_joins = set(), set()
        # The decomp's reviewed stack-index premise file, for the callee retry (callee_stack_index_profile),
        # and the callees that retry admitted, as canonical record texts; empty in every other proof.
        self.stack_index_premises = stack_index_premises
        self.callee_index_retries = set()
        # released_scratch_profile: (callee, return site, register, offset or None) released
        # frame addresses handed back in R2/R3, and (function, site, register) clearing writes.
        self.released_scratch, self.released_kills = set(), set()
        # (callee, register) pairs a call went without a marker for (released_scratch_profile rule 6).
        self.released_unmarked = set()
        # How often the walks met that rule (records and applied markers); never rolled back.
        self.released_events = 0
        # (function, site, callee, registers) -> the dead-register proof of a call that received a
        # released address in R0-R3 its callee overwrites unread (that rule's rule 7).
        self.released_calls = {}
        # R4-R11 an inspected callee (or an inspected callee of it) may write.
        self.callee_clobbers = {}
        # (site, callee) of the calls at which an inspection gave way to the dead-register proof.  Never taken
        # back, nor rolled back with a pass: an entry only asks for more proof (lost_numbers).
        self.replaced_inspections = set()
        # Exact call-via resolutions ((site, target) -> record) and the target each resolved call
        # site was last checked as, consumed when the walk finishes that call (call_via_target_profile).
        self.call_via_records = {}
        self.call_via_effective = {}
        # The calling functions' strict exact values, by (start, end) span (call_via_target_profile.strict_known),
        # and each crossed call's premise records (call_via_target_profile.crossing_premises).
        self.call_via_strict = {}
        self.call_via_crossings = {}
        # iwram_image_profile: (site, image address) of call-via calls resolved into the boot
        # IWRAM image, the resolver T2 asks, and nothing for any other proof type.
        self.iwram_image_calls = set()
        # The ones the callee-saved walks resolved (iwram_image_profile.watch_target); like those
        # walks' premises, never rolled back.
        self.iwram_image_watch_calls = set()
        self.call_via_resolvers = (iwram_image.resolver,) if iwram_image.applies(self) else ()
        # Targets of un-inspected calls an inspected callee (transitively) relies on
        # to preserve R4-R11.
        self.callee_trusted = {}

    def target(self, address):
        if (image := iwram_image.target(self, address)) is not None:
            return image      # a call-via call resolved into the boot IWRAM image
        if is_udivsi3_address(address) or modsi3.reserved(address) or divsi3.reserved(address) or umodsi3.reserved(address) or ashldi3.reserved(address) or software_double.reserved(address) or software_float.reserved(address):
            raise ValueError("division runtime is outside buffer-call proof profiles")
        candidates = [entry for entry in self.entries
                      if isinstance(entry, dict) and isinstance(entry.get("rom"), str)
                      and int(entry["rom"], 16) & ~1 == address & ~1]
        if address % 2 or len(candidates) != 1 or candidates[0].get("mode") != "thumb" or \
                int(candidates[0]["rom"], 16) != address or \
                not ROM_BASE <= address < ROM_BASE + len(self.rom):
            raise ValueError("buffer call target is not unique aligned Thumb ROM code")
        return candidates[0]

    def span(self, address):
        if (image := iwram_image.span(self, address)) is not None:
            return image
        entry = self.target(address)
        end = int(entry["end"], 16)
        if end % 2 or not address < end <= ROM_BASE + len(self.rom):
            raise ValueError("buffer callee has no complete mapped span")
        for other in self.entries:
            if other is entry:
                continue
            if int(other["rom"], 16) < end and int(other["end"], 16) > address:
                raise ValueError("buffer callee mapping overlaps another span")
        return self.rom[address - ROM_BASE:end - ROM_BASE]

    @staticmethod
    def access(offset, width, stack):
        start = offset + 4 * len(stack)
        if offset % width or start < 0 or offset + width > 0 or \
                any(not stack[slot][2]
                    for slot in range(start // 4, (start + width - 1) // 4 + 1)):
            raise FrameAccess("buffer access is unaligned or outside allocated local words")

    def validate_pointer_value(self, offset, stack):
        self.access(offset, 1, stack)

    def argument_constants(self, constants):
        # The default path's exact call-via targets (call_via_target_profile): only the plain and
        # function-literal proofs carry their callers' call-target facts into a walked callee.
        facts = call_via.argument_constants(constants) if call_via.active(self) else {}
        # Only a walk of exact frame words asks in a callee which addresses are certain.
        return {**facts, **certain_address.arguments(constants)} if self.word_provenance else facts

    def extra_constant(self, instruction, data, address, constants):
        # getattr: a proof a profile builds without this constructor has no entries (fresh_block_profile).
        if address in getattr(self, "fresh_block_entries", ()) and fresh_block.applies(self) and call_via.active(self):
            # A reviewed entry's stored call target, forwarded to its reload (fresh_block_profile).
            forwarded = fresh_block.extra_constant(self, instruction, address, constants)
            if forwarded is not None:
                return forwarded
        return call_via.extra_constant(self, instruction, data, address, constants) \
            if call_via.active(self) else None

    def clear_extra_call_constants(self, constants):
        pass

    def lost_numbers(self, site, target):
        """The numbers in 4-11 of the registers whose value the caller no longer knows after the call at ``site``
        of ``target`` (the callee, not a call-via thunk that led to it).

        Where callee_restores can follow the callee, its proof decides: a register it may hand back changed is
        lost, whether or not a walk inspected the call.  Where it cannot, the registers are lost that the walk
        saw the callee (or a callee of it) write, or all of them if the walk gave its inspection up for the
        dead-register proof, which says nothing of R4-R11.  Any other call keeps the ABI premise."""
        import callee_restores
        answer = callee_restores.survival(self, target)
        if answer.reason is None or (site, target) in self.replaced_inspections:
            return answer.changed
        return frozenset(register - ARM_REG_R0 for register in self.callee_clobbers.get(target, ())
                         if 4 <= register - ARM_REG_R0 <= 11)

    def finish_call_constants(self, constants, result, *, site=None, target=None):
        self.clear_extra_call_constants(constants)
        if call_via.active(self):
            target = call_via.effective(self, site, target)
        for number in self.lost_numbers(site, target):
            # A call-target fact has its own crossing proof (cross).
            if not isinstance(constants.get(ARM_REG_R0 + number), call_via.FACTS):
                constants.pop(ARM_REG_R0 + number, None)
        if call_via.active(self):
            call_via.cross(constants, site, target)

    def word_context(self, words, frame_base, root_frame, watched=()):
        if closure.active(self):
            return closure.word_context(words, frame_base, root_frame)
        return {}

    def word_result(self, aliases, words):
        if closure.active(self):
            return closure.WordResult(aliases, words)
        return dict(aliases)

    # The closure-slot retry's exact-word steps (closure_slot_profile); no other plain walk has words.
    def prune_words(self, words, stack):
        if not closure.active(self):
            raise ValueError("frame words require a word-provenance buffer proof")
        return closure.prune_words(self, words, stack)

    def word_memory(self, instruction, aliases, constants, stack, words, sp_offset, protected, *, root_frame=None):
        if not closure.active(self):
            raise ValueError("frame words require a word-provenance buffer proof")
        return closure.word_memory(self, instruction, aliases, constants, stack, words, sp_offset, protected,
                                   root_frame=root_frame)

    def check_call(self, address, aliases, stack, slots=None, *, constants=None, site=None, words=None,
                   released=None, forwarded_reserved=None):
        if forwarded_reserved:
            # A call from a forwarder's core walk re-run (check_reserved_words): the walks it starts
            # see the forwarder's frame, so its reserved words are in scope until it returns.
            scope, self.forward_reserved_scope = self.forward_reserved_scope, frozenset(forwarded_reserved)
            try:
                return self.check_call(address, aliases, stack, slots, constants=constants, site=site,
                                       words=words, released=released)
            finally:
                self.forward_reserved_scope = scope
        resolved = call_via.resolve(self, address, constants, site)
        if resolved is not None:
            address = resolved
        arguments = {register: offset for register, offset in aliases.items()
                     if register in CALLER_CLOBBERED}
        if released:
            # The owner's released forwarded words (forwarded_slot_profile), at callee entry-SP offsets.
            arguments.update(released)
        slots = slots or {}
        if self.bios_fill_proof is not None and address == self.bios_fill_proof.calls.get(site) == 0x0814186C:
            self.refuse_reserved_summary("a BIOS fill")
            if slots or words:
                raise ValueError("BIOS fill excludes local pointer slots")
            result = self.bios_fill_proof.check_call(site, arguments, stack)
            self.dependencies[address] = self.bios_fill_proof.wrapper
            return result
        if slots and not self.stack_arguments:
            raise ValueError("stack-passed buffer pointers require versioned evidence")
        for offset in slots:
            self.access(offset, 4, stack)
        incoming = {offset + 4 * len(stack): target for offset, target in slots.items()}
        if self.copy_summaries is not None and self.copy_summaries.covers(address, arguments):
            self.refuse_reserved_summary("a copy helper")
            return self.copy_summaries.call(self, arguments, stack, incoming, frozenset(slots),
                                            constants=constants or {}, site=site, words=words)
        if self.motion_summaries is not None and self.motion_summaries.covers(address, arguments):
            self.refuse_reserved_summary("a motion wrapper")
            return self.motion_summaries.call(self, address, arguments, stack, incoming, frozenset(slots),
                                              aliases, site=site, words=words)
        if self.spline_summaries is not None and resolved is None and \
                self.spline_summaries.covers(address, arguments, incoming):
            self.refuse_reserved_summary("a spline solver")
            return self.spline_summaries.call(self, arguments, stack, incoming, frozenset(slots), aliases,
                                              constants or {}, site)
        if self.image_summaries is not None and self.image_summaries.covers(self, address, arguments):
            # A call the image rule resolved into the boot image's clear or copy (iwram_image_summary_profile).
            self.refuse_reserved_summary("an image routine")
            return self.image_summaries.call(self, address, arguments, stack, incoming, frozenset(slots),
                                             constants=constants or {}, site=site, words=words)
        return self.check_arguments(address, arguments, stack, incoming, frozenset(slots),
                                    constants=self.argument_constants(constants or {}), site=site,
                                    **self.word_context(words or {}, -4*len(stack), site,
                                        tuple(register for register in aliases if register not in CALLER_CLOBBERED)))

    def resolve_call(self, address):
        if self.runtime_summaries is not None and self.runtime_summaries.covers(address):
            return None  # summarised by verify_leaf_instructions, never inspected as a callee
        return self.target(address)

    def inspect(self, address, data, entry_constants=None, reserved=None, caller_pointers=frozenset()):
        # A core walk is in the callee's own frame: no reserved words of another frame apply in it
        # (``reserved`` are its own, from check_reserved_words).
        scope, self.forward_reserved_scope = self.forward_reserved_scope, None
        try:
            if self.switch_callees is not None and \
                    (delegated := self.switch_callees.inspect(self, address, data)) is not None:
                if reserved:
                    raise ValueError("a jump-table callee is not walked against reserved forwarded words")
                return delegated
            # The caller's exact call-target facts in R0-R3 (call_via_target_profile), only when there are any.
            entry = {"entry_constants": entry_constants} if entry_constants else {}
            if reserved:
                entry["forwarded_reserved"] = reserved
            walk = lambda: verify_leaf_instructions(data, address, True,
                                                    buffer_proof=self if self.stack_arguments else None,
                                                    call_resolver=self.resolve_call,
                                                    runtime_summaries=self.runtime_summaries, **entry)
            saved = self._snapshot_ledgers() if callee_index.applies(self) else None
            frames = getattr(self, "inspected_frames", None)
            if frames is None:              # a proof built without BufferCallProof.__init__
                frames = self.inspected_frames = []
            frames.append((address, address + len(data)))
            try:
                try:
                    instructions = walk()
                except ValueError as error:
                    if not callee_index.triggered(self, error):    # never without ``applies``, so ``saved`` is set
                        raise
                    # The callee's own frame needs a variable stack index (callee_stack_index_profile).  The refused
                    # walk's records go: under the policy a join can take another rule (no split join, no counted
                    # loop), so the retried walk need not repeat them.  In a forwarder's re-run with reserved words
                    # the policy's variable index refuses (check_reserved_words).
                    self._restore_ledgers(saved)
                    try:
                        instructions, record = callee_index.retry(self, address, data, walk, error, caller_pointers)
                    except ValueError as reason:
                        raise ValueError(f"{error}; callee stack-index retry: {reason}") from reason
                    self.callee_index_retries.add(callee_index.record_key(record))
            finally:
                frames.pop()
            far_jump.observe(self, address, instructions)
            if closure.active(self):
                # K5: no walked callee allocates frame after releasing it (the selector's lifetime check).
                closure.check_lifetime(self, data, address, instructions)
            return instructions, {}
        finally:
            self.forward_reserved_scope = scope

    def loop_replay_eligible(self):
        return self.loop_replay and type(self).__dict__.get("_loop_replay_opt_in", False) is True and \
            not (self.callee_frames or self.word_provenance or self.single_word_stores or
                 self.exact_alias_state_budget is not None or
                 self.discarded_exit_scratch is not None or self.bios_fill_proof is not None)

    def check_arguments(self, address, arguments, stack, incoming, protected, **context):
        if self.dead_registers is None:
            return self._replayed_arguments(address, arguments, stack, incoming, protected, **context)
        saved = self._snapshot_ledgers()
        released_before = released_scratch.events(self)
        begun = self.dead_registers.begin(address, arguments, incoming, protected, context)
        try:
            result = self._replayed_arguments(address, arguments, stack, incoming, protected, **context)
        except ValueError as refused:
            # A callee inspected only for stack addresses it overwrites unread is an
            # alias-free call; the records of the refused inspection are discarded.  An
            # inspection refused because the callee returns its own frame address keeps
            # its refusal (kit #538): the call would hand that address to this owner.  So
            # does one refused by, or that met, the released-scratch rule (its rule 5):
            # discarding the pass would drop a released callee frame address it has seen.
            if return_scratch_profile.ESCAPE in str(refused) or \
                    released_scratch.keeps_refusal(self, released_before, refused) or \
                    self.dead_registers.call(address, arguments, incoming, protected, context, saved) is None:
                raise
            closure.capture_abort(self)       # the inspection's records are discarded: so are its captures
            self.replaced_inspections.add((context.get("site"), address))
            return self.word_result({}, {})
        # An admitted inspection that needed a premise gives way to the same proof, which needs none.
        if self.dead_registers.prefer(address, arguments, incoming, protected, context, saved, begun, result):
            closure.capture_abort(self)
            self.replaced_inspections.add((context.get("site"), address))
            return self.word_result({}, {})
        return result

    def _snapshot_ledgers(self):
        """Every ledger an inspection writes (``Ledgers``), so an aborted or replaced pass leaves no record."""
        forward = (set(self.forward_slot_records), set(self.forward_trusted_calls),
                   {site: set(words) for site, words in self.forward_releases.items()},
                   set(self.forward_callee_releases), set(self.forward_reserved_records)) \
            if self.default_forwarding else (None,) * 5
        # Only the default forwarding proofs: the opt-in forwarding policies keep their ledgers as before.
        return Ledgers(
            loop_replays={callee: set(records) for callee, records in self.loop_replays.items()},
            dependencies=dict(self.dependencies), callee_clobbers=dict(self.callee_clobbers),
            callee_trusted=dict(self.callee_trusted), far_jumps=dict(self.far_jumps),
            bios=self.bios_summaries.copy() if self.bios_summaries is not None else None,
            copies=None if self.copy_summaries is None else
            (dict(self.copy_summaries.contracts), dict(self.copy_summaries.observations)),
            switches=dict(self.switch_callees.records) if self.switch_callees is not None else None,
            dead=self.dead_registers.snapshot() if self.dead_registers is not None else None,
            split_joins=dict(self.split_joins),
            call_via_records={key: dict(record) for key, record in self.call_via_records.items()},
            call_via_effective=dict(self.call_via_effective),
            forward_slot_records=forward[0], forward_trusted_calls=forward[1], forward_releases=forward[2],
            forward_callee_releases=forward[3], forward_reserved_records=forward[4],
            store_bounds=self.store_bounds.snapshot() if self.store_bounds is not None else None,
            motion=self.motion_summaries.snapshot() if self.motion_summaries is not None else None,
            spline=self.spline_summaries.snapshot() if self.spline_summaries is not None else None,
            released_rows=set(self.released_scratch), released_kills=set(self.released_kills),
            released_unmarked=set(self.released_unmarked), released_calls=dict(self.released_calls),
            iwram_image_calls=set(self.iwram_image_calls), fresh_block_uses=set(self.fresh_block_uses),
            image_summaries=None if self.image_summaries is None else
            (dict(self.image_summaries.contracts), dict(self.image_summaries.observations)),
            closure_captures=closure.capture_snapshot(self),
            conflicted_joins=set(self.conflicted_joins), released_joins=set(self.released_joins),
            callee_index_retries=set(self.callee_index_retries),
            call_via_premise_uses=set(self.call_via_premise_uses),
            runtimes=self.runtime_summaries.snapshot() if self.runtime_summaries is not None else None)

    def _premised_since(self, saved, now=None):
        """The "premise" ledgers (``LEDGER_KINDS``) in which an inspection since ``saved`` (``_snapshot_ledgers``;
        ``now``, the ledgers as they stand) recorded something that states a premise; empty when it stated none."""
        now = now if now is not None else self._snapshot_ledgers()
        return [name for name in Ledgers._fields if LEDGER_KINDS.get(name) == "premise" and
                _ledger_premised(name, getattr(saved, name), getattr(now, name))]

    def _unclassified_since(self, saved, now=None):
        """The ledgers with no kind of the three (``LEDGER_KINDS``) that changed since ``saved``."""
        now = now if now is not None else self._snapshot_ledgers()
        return [name for name in Ledgers._fields if LEDGER_KINDS.get(name) not in ("premise", "evidence", "kept")
                and getattr(saved, name) != getattr(now, name)]

    def _released_calls_since(self, saved):
        """The calls an inspection since ``saved`` marked with a released callee frame address."""
        return set(self.released_calls) - set(saved.released_calls)

    @staticmethod
    def _keeping(saved, inspected):
        """``saved`` with the "kept" ledgers (``LEDGER_KINDS``) as ``inspected`` has them."""
        return saved._replace(**{name: getattr(inspected, name) for name, kind in LEDGER_KINDS.items()
                                 if kind == "kept"})

    def _restore_ledgers(self, saved):
        if saved.store_bounds is not None:
            self.store_bounds.restore(saved.store_bounds)
        if saved.motion is not None:
            self.motion_summaries.restore(saved.motion)
        if saved.spline is not None:
            self.spline_summaries.restore(saved.spline)
        self.iwram_image_calls = set(saved.iwram_image_calls)
        self.fresh_block_uses = set(saved.fresh_block_uses)
        self.call_via_premise_uses = set(saved.call_via_premise_uses)
        if self.default_forwarding:
            for ledger, values in ((self.forward_slot_records, saved.forward_slot_records),
                                   (self.forward_trusted_calls, saved.forward_trusted_calls),
                                   (self.forward_releases, saved.forward_releases),
                                   (self.forward_callee_releases, saved.forward_callee_releases),
                                   (self.forward_reserved_records, saved.forward_reserved_records)):
                ledger.clear()
                ledger.update(values)
        self.split_joins.clear()
        self.split_joins.update(saved.split_joins)
        self.conflicted_joins, self.released_joins = set(saved.conflicted_joins), set(saved.released_joins)
        self.callee_index_retries = set(saved.callee_index_retries)
        self.call_via_records.clear()
        self.call_via_records.update(saved.call_via_records)
        self.call_via_effective.clear()
        self.call_via_effective.update(saved.call_via_effective)
        self.released_scratch, self.released_kills, self.released_unmarked = \
            set(saved.released_rows), set(saved.released_kills), set(saved.released_unmarked)
        self.released_calls = dict(saved.released_calls)
        for ledger, values in ((self.loop_replays, saved.loop_replays), (self.dependencies, saved.dependencies),
                               (self.callee_clobbers, saved.callee_clobbers),
                               (self.callee_trusted, saved.callee_trusted), (self.far_jumps, saved.far_jumps)):
            ledger.clear()
            ledger.update(values)
        if saved.bios is not None:
            self.bios_summaries.restore(saved.bios)
        if saved.copies is not None:
            for ledger, values in zip((self.copy_summaries.contracts, self.copy_summaries.observations),
                                      saved.copies):
                ledger.clear()
                ledger.update(values)
        if saved.image_summaries is not None:
            for ledger, values in zip((self.image_summaries.contracts, self.image_summaries.observations),
                                      saved.image_summaries):
                ledger.clear()
                ledger.update(values)
        if saved.switches is not None:
            self.switch_callees.records.clear()
            self.switch_callees.records.update(saved.switches)
        if saved.dead is not None:
            self.dead_registers.restore(saved.dead)
        if saved.runtimes is not None:
            self.runtime_summaries.restore(saved.runtimes)
        closure.capture_restore(self, saved.closure_captures)

    def _replayed_arguments(self, address, arguments, stack, incoming, protected, **context):
        if self.runtime_summaries is not None and self.runtime_summaries.covers(address):
            if arguments or incoming:
                self.refuse_reserved_summary("a runtime")
            return self.runtime_summaries.call(self, address, arguments, stack, incoming,
                                               protected, **context)
        if self.bios_summaries is not None and self.bios_summaries.covers(address) and (arguments or incoming):
            # The calls the plain walk would otherwise inspect; the rest stay ordinary.
            self.refuse_reserved_summary("a BIOS wrapper")
            return self.bios_summaries.call(self, address, arguments, stack, incoming,
                                            protected, **context)
        saved = self._snapshot_ledgers()
        try:
            return self._check_arguments(address, arguments, stack, incoming, protected,
                                         replay=False, **context)
        except _LoopReplayRequired:
            # Records of the aborted joined pass never enter the evidence.
            self._restore_ledgers(saved)
            return self._check_arguments(address, arguments, stack, incoming, protected,
                                         replay=True, **context)

    def _check_arguments(self, address, arguments, stack, incoming, protected, *, replay, constants=None, site=None,
                         words=None, frame_base=None, root_frame=None, watched=()):
        if replay and not self.loop_replay_eligible():
            raise ValueError("bounded loop replay is outside this buffer profile")
        if not arguments and not incoming and not words and not watched and not self.resident_effect_replay(address):
            return self.word_result({}, {})
        if ARM_REG_LR in arguments:
            raise ValueError("buffer pointer cannot be passed through the link register")
        for offset in (*arguments.values(), *incoming.values()):
            self.validate_pointer_value(offset, stack)
        if address in self.active or len(self.active) >= 16:
            raise ValueError("recursive or excessively nested buffer calls are unsupported")
        self.active.add(address)
        if self.forward_reserved is not None:
            self.forward_reserved[address] = set()
        self.call_via_entered.append((address, site))
        # No entry survives from an earlier pass: an early return below records none.
        self.callee_clobbers.pop(address, None)
        self.callee_trusted.pop(address, None)
        # The walk's call chain, for an owner-frame address this walk hands to a BIOS memory wrapper
        # (bios_wrapper_summary_profile.NESTED_OWNER_POLICY).
        bios = self.bios_summaries
        if bios is not None:
            bios.enter(self, address, site)
        try:
            if self.callee_frames and frame_base != -4 * len(stack):
                raise ValueError("callee frame origin differs from the exact incoming live stack")
            data = self.span(address)
            entry = call_via.entry_facts(self, constants)
            instructions, finite_transfers = self.inspect(address, data, **entry,
                                                          **callee_index.inspect_context(self, arguments))
            if bios is not None:
                bios.inspected(address, data, instructions)
            self.dependencies[address] = data
            by_address = {instruction.address: instruction for instruction in instructions}
            trusted_targets = set()
            callee_saved = range(ARM_REG_R0 + 4, ARM_REG_R0 + 12)
            clobbered = {register for instruction in instructions
                         for register in instruction.regs_access()[1] if register in callee_saved}
            states = {address: (tuple(sorted(arguments.items())), 0,
                                tuple(sorted((constants or {}).items())),
                                tuple(sorted((words or {}).items())))}
            if self.callee_frames:
                states[address] += (tuple(stack),)
            exact_budget = self.exact_alias_state_budget
            if exact_budget is not None and (type(exact_budget) is not int or
                    not 1 <= exact_budget <= 4096 or not self.callee_frames):
                raise ValueError("exact buffer alternatives require bounded callee frame states")
            path_states = {address: {states[address]}} if exact_budget is not None else None
            replay_states = replay_writes = None
            # Reviewed store-bound rows of this callee ({site: bound}, store_bound_premise_profile):
            # only in a replay, and only on that rule's retried proofs; each path then carries its
            # row-site execution counts as one more state element.
            bounded = self.store_bounds.sites(address) if replay and self.store_bounds is not None else {}
            # ... and the replayed state graph of this walk, which must verify the call, not only the premise.
            bound_call = self.store_bounds.call(address, site) if bounded else None
            if replay:
                # Exact path-by-path replay: no joins, known counters and CMP flags
                # prune infeasible branches, so a loop is unrolled to its proven
                # trip count or the state budget refuses it.
                states[address] += ((), None) + (((),) if bounded else ())
                replay_states = {address: {states[address]}}
                replay_writes = set()
                # Facts the replay relied on without checking them in bytes: R4-R11
                # values assumed to survive un-inspected calls, and branch edges
                # pruned as infeasible (whose refusals are never evaluated).
                replay_trusted = set()
                replay_pruned = set()
                replay_count = 1
            pending = [(address, states[address])] if path_states is not None or replay else [address]
            current = None
            if bounded and self.forward_reserved_scope:
                raise ValueError("a store-bound premise walk is not checked against reserved forwarded words")
            path_state_count = 1
            path_context = None
            if path_states is not None:
                path_context = self.alias_path_context(address, arguments, stack, incoming,
                    protected, constants or {}, words or {}, frame_base, root_frame, watched, site)
                self.observe_alias_state(path_context, address, states[address])
            returned = ()
            returned_stale = {}
            exact_returns = {}
            returned_words = None
            while pending:
                if path_states is None and not replay:
                    current = pending.pop()
                else:
                    current, incoming_state = pending.pop()
                    states[current] = incoming_state
                instruction = by_address[current]
                if replay:
                    known, flags = dict(states[current][4]), states[current][5]
                    next_known, next_flags = loop_replay_transfer(instruction, known, flags)
                aliases = dict(states[current][0])
                depth = states[current][1]
                constants = dict(states[current][2])
                words = dict(states[current][3])
                formed = reloaded = ()      # (register, source) of an address made from another one; registers
                                            # loaded with a certain one (certain_address)
                if bounded:
                    next_counts = states[current][6]
                    if current in bounded:
                        counts = dict(next_counts)
                        if not bound_call.step(self, instruction, aliases, stack, counts, bounded[current],
                                               (current, incoming_state)):
                            continue        # this path ends before the store (store_bound_premise_profile)
                        next_counts = tuple(sorted(counts.items()))
                if self.callee_frames:
                    stack = list(states[current][4])
                call_alternatives = None
                operands = instruction.operands
                registers = tuple(operand.reg for operand in operands if operand.type == ARM_OP_REG)
                read, written = instruction.regs_access()
                released_scratch.step(self, address, current, instruction, aliases,
                                      CS_GRP_CALL in instruction.groups)
                if set(written) & set(watched):
                    raise ValueError("descriptor call does not prove preservation of a live alias register")
                returning = current not in finite_transfers and (instruction.mnemonic == "bx" or
                             instruction.mnemonic == "pop" and ARM_REG_PC in registers or
                             instruction.mnemonic == "mov" and registers and registers[0] == ARM_REG_PC)
                if self.forwarded_stack_arguments and \
                        self.forwarded_slot_step(address, instruction, aliases, constants, depth, by_address,
                                                 replay):
                    pass
                elif instruction.mnemonic == "push":
                    if set(registers) & aliases.keys():
                        raise ValueError("buffer pointers cannot be pushed or spilled")
                    if self.forwarded_stack_arguments:
                        self.forwarded_frame_change(aliases, depth, depth + len(registers), by_address,
                                                    writes=True)
                    depth += len(registers)
                    if self.callee_frames:
                        stack[:0] = [(False, True, False)] * len(registers)
                elif instruction.mnemonic == "pop":
                    if words and frame_base is not None:
                        certain_address.check_words((), (), [
                            (slot, fact) for slot, fact in words.items()
                            if 0 <= slot - (frame_base - 4 * depth) < 4 * len(registers)])
                    # A POP reads the words it covers: a released word among them would hand the owner's
                    # frame address to a register untracked (a re-covered word is otherwise read only by
                    # an immediate SP load, which forwarded_slot_step refuses).
                    if any(-4 * depth <= position < -4 * (depth - len(registers))
                           for position in stale_words(aliases)):
                        raise ValueError("released forwarded pointer word is popped into a register")
                    for register in registers:
                        aliases.pop(register, None)
                        constants.pop(register, None)
                    depth -= len(registers)
                    if any(slot < -4 * depth for slot in forwarded_slots(aliases)):
                        raise ValueError("forwarded buffer pointer slot is restored into a register")
                    if self.callee_frames:
                        del stack[:len(registers)]
                elif (adjustment := thumb_stack_adjustment(instruction)) is not None or \
                        (adjustment := thumb_literal_stack_adjustment(instruction, data, address)) is not None or \
                        (adjustment := thumb_shifted_stack_release(instruction, data, address)) is not None:
                    if self.forwarded_stack_arguments:
                        self.forwarded_frame_change(aliases, depth, depth - adjustment, by_address,
                                                    writes=False, site=(address, instruction.address))
                    depth -= adjustment
                    if self.callee_frames:
                        if adjustment < 0:
                            stack[:0] = [(False, False, True)] * -adjustment
                        else:
                            del stack[:adjustment]
                elif getattr(instruction, "far_jump_target", None) is not None:
                    # The far-jump rule (far_jump_profile): a far jump the callee's core walk took writes PC and LR
                    # only; no callee, no clobber.
                    aliases.pop(ARM_REG_LR, None)
                    constants.pop(ARM_REG_LR, None)
                elif CS_GRP_CALL in instruction.groups:
                    passed = {register: offset for register, offset in aliases.items()
                              if register in CALLER_CLOBBERED}
                    nested = {offset + depth * 4: target for offset, target in incoming.items()}
                    # A forwarded slot is the next callee's incoming stack argument word.
                    nested.update({slot + depth * 4: aliases[slot] for slot in forwarded_slots(aliases)})
                    stale = stale_words(aliases)
                    if stale and (passed or nested or max(stale) >= -4 * depth):
                        # A callee that is walked anyway inherits the released words (re-based
                        # to its entry SP). A word at or above SP is in the callee's incoming
                        # area, so then the callee is walked even without a stack pointer.
                        passed.update({FORWARD_STALE_BASE + position + depth * 4: aliases[key]
                                       for position, key in stale.items()})
                    elif stale:
                        # Every released word is below the callee's entry SP and the callee gets
                        # no stack pointer: it is trusted, not inspected (the recorded premise).
                        self.forward_trusted_calls.add((address, current, operands[0].imm))
                    callee = operands[0].imm
                    if passed or nested:
                        # A walked call-via call with an exact target is that target's call.
                        callee = call_via.resolve(self, callee, constants, current) or callee
                    # How this visit resolved a call-via call, for every enclosing call's check (closure_slot_profile).
                    closure.capture_call(self, current, operands[0].imm, callee, constants)
                    released_callee = released_scratch.call_key(self, callee, constants, current)
                    capture = closure.capture_open(self, current)
                    try:
                        if self.spline_summaries is not None and \
                                self.spline_summaries.covers(operands[0].imm, passed, nested):
                            self.refuse_reserved_summary("a spline solver")
                            result = self.spline_summaries.call(self, passed, stack, nested, protected, aliases,
                                                                constants, current)
                        else:
                            result = self.check_arguments(callee, passed, stack, nested, protected,
                                constants=self.argument_constants(constants), site=current,
                                **self.word_context(words, frame_base-4*depth if frame_base is not None else None, root_frame,
                                    tuple(sorted(set(watched) | {register for register in aliases if register not in CALLER_CLOBBERED}))))
                    finally:
                        slot_targets = closure.capture_close(self, capture)
                    # R4-R11 aliases are not passed to the walk; the callee must not use them (#350).
                    import callee_saved_watch
                    callee_saved_watch.core_check(self, address, current, callee, aliases, constants,
                                                  slot_targets=slot_targets)
                    call_alternatives = getattr(result, 'alternatives', None)
                    if self.word_provenance:
                        words = dict(result.words)
                    for register in CALLER_CLOBBERED:
                        aliases.pop(register, None)
                        constants.pop(register, None)
                    if self.forwarded_stack_arguments:
                        result = self.import_stale_words(result, aliases, depth)
                    self.finish_call_constants(constants, result, site=current, target=callee)
                    aliases.update(result)
                    released_scratch.after_call(self, released_callee, aliases)
                    # An inspected callee's own writes to R4-R11 are not trusted
                    # to be restored; uninspected calls keep the ABI premise.
                    nested_clobbers = self.callee_clobbers.get(callee, ())
                    clobbered.update(nested_clobbers)
                    relied_on = self.callee_trusted.get(callee, frozenset()) \
                        if callee in self.callee_clobbers else frozenset({callee})
                    trusted_targets.update(relied_on)
                    if replay:
                        next_known = tuple((register, value) for register, value in next_known
                                           if register not in nested_clobbers)
                        replay_trusted.update((target, register) for target in relied_on
                                              for register, _ in next_known
                                              if ARM_REG_R0 + 4 <= register <= ARM_REG_R0 + 11)
                elif self.single_word_stores and self.apply_single_store(
                        instruction, aliases, constants, stack, words, root_frame=root_frame,
                        context={'address':address, 'call_site':site, 'frame_base':frame_base,
                            'arguments':sorted(arguments.items()), 'incoming':sorted(incoming.items()),
                            'protected':sorted(protected), 'watched':sorted(watched)}):
                    formed = tuple((register, register) for register in written)      # the written-back base
                else:
                    assignment = register_alias_assignment(instruction, aliases)
                    if self.callee_frames:
                        assignment = stack_alias_assignment(instruction, aliases, len(stack), constants)
                        if assignment is not None and assignment[2] == ARM_REG_SP:
                            self.access(assignment[1], 1, stack)
                            self.observe_frame_alias(address, instruction.address, assignment, stack, words,
                                frame_base, root_frame, watched, arguments, incoming, protected, constants)
                    ldm = thumb_buffer_alias_ldm(instruction, aliases)
                    if ldm is not None:
                        # Exact-word policies must not silently turn pointer or
                        # uninitialized/protected words into unknown scalars.
                        if self.word_provenance:
                            raise ValueError("multi-register buffer LDM excludes word-provenance contexts")
                        base, offset, destinations = ldm
                        for index in range(len(destinations)):
                            source = offset + 4 * index
                            self.access(source, 4, stack)
                            self.reach_reserved(source, 4)
                            if any(source < slot + 4 and source + 4 > slot for slot in protected):
                                raise FrameAccess("buffer access overlaps a pointer-bearing argument slot")
                        assignment = (base, offset + 4 * len(destinations), base)
                    allowed = {assignment[2]} if assignment is not None else set()
                    loaded = None
                    word_constant = None
                    word_load = pointer_store = False
                    if self.word_provenance:
                        loaded, word_constant, word_load, pointer_store = self.word_memory(
                            instruction, aliases, constants, stack, words,
                            frame_base-4*depth, protected, root_frame=root_frame)
                        if loaded is not None and certain_address.through(self, constants, aliases, instruction):
                            reloaded = (loaded[0],)
                    if self.callee_frames and pointer_store:
                        allowed.add(operands[0].reg)
                    for operand in operands:
                        if operand.type != ARM_OP_MEM:
                            continue
                        if not self.word_provenance and operand.mem.base == ARM_REG_SP and instruction.mnemonic == "ldr":
                            position = operand.mem.disp - 4 * depth
                            if position in incoming:
                                loaded = (registers[0], incoming[position])
                        if operand.mem.base not in aliases:
                            continue
                        widths = {"ldr": 4, "str": 4, "ldrh": 2, "strh": 2,
                                  "ldrb": 1, "strb": 1, "ldrsh": 2, "ldrsb": 1}
                        width = widths.get(instruction.mnemonic)
                        if instruction.size != 2 or instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID) or \
                                width is None or len(operands) != 2 or len(registers) != 1 or \
                                operands[0].type != ARM_OP_REG or \
                                operand.mem.index and not self.stack_arguments:
                            raise ValueError("unsupported buffer memory access")
                        offset = aliases[operand.mem.base] + operand.mem.disp
                        if operand.mem.index:
                            if instruction.writeback or operand.shift.type or operand.shift.value or \
                                    operand.subtracted or operand.mem.scale != 1 or operand.mem.disp:
                                raise ValueError("unsupported indexed buffer memory access")
                            if operand.mem.index not in constants or operand.mem.index in aliases:
                                raise ValueError("buffer index is not a known scalar constant")
                            offset += constants[operand.mem.index]
                        if replay:
                            try:
                                self.access(offset, width, stack)
                            except ValueError as error:
                                raise ValueError(f"{width}-byte {instruction.mnemonic} at caller "
                                                 f"sp+{offset + 4 * len(stack)}: {error}") from error
                            if instruction.mnemonic.startswith("str"):
                                replay_writes.add((offset + 4 * len(stack), width))
                        else:
                            self.access(offset, width, stack)
                        self.reach_reserved(offset, width)
                        if any(offset < slot + 4 and offset + width > slot for slot in protected) and not word_load:
                            raise FrameAccess("buffer access overlaps a pointer-bearing argument slot")
                        if instruction.mnemonic.startswith("str") and registers[0] in aliases and not pointer_store:
                            raise ValueError("buffer pointers cannot be stored or spilled")
                        if pointer_store:
                            allowed.add(registers[0])
                        allowed.add(operand.mem.base)
                    if self.stack_arguments and instruction.size == 2 and \
                            instruction.cc in (ARM_CC_AL, ARM_CC_INVALID) and \
                            instruction.mnemonic == "cmp" and len(operands) == 2 and \
                            operands[0].type == ARM_OP_REG and operands[0].reg in aliases and \
                            operands[1].type == ARM_OP_IMM and operands[1].imm == 0:
                        # A null test observes the pointer without moving or escaping it.
                        # Both successors still retain the alias and all access bounds.
                        allowed.add(operands[0].reg)
                    if (set(read) & aliases.keys()) - allowed:
                        raise ValueError("unsupported buffer pointer use or escape")
                    constant = None
                    if self.stack_arguments and instruction.size == 2 and \
                            instruction.cc in (ARM_CC_AL, ARM_CC_INVALID) and \
                            instruction.mnemonic in ("mov", "movs") and len(operands) == 2 and \
                            operands[0].type == ARM_OP_REG:
                        if operands[1].type == ARM_OP_IMM:
                            constant = operands[1].imm
                        elif operands[1].type == ARM_OP_REG:
                            constant = constants.get(operands[1].reg)
                    extra = self.extra_constant(instruction, data, address, constants)
                    if extra is not None:
                        constant = extra
                    if word_constant is not None:
                        constant = word_constant
                    for register in written:
                        aliases.pop(register, None)
                        constants.pop(register, None)
                    if constant is not None:
                        constants[operands[0].reg] = constant
                    if assignment is not None:
                        if assignment[0] in (ARM_REG_SP, ARM_REG_PC, ARM_REG_LR):
                            raise ValueError("buffer pointer cannot overwrite a control register")
                        aliases[assignment[0]] = assignment[1]
                        formed = ((assignment[0], assignment[2]),)
                    if loaded is not None:
                        aliases[loaded[0]] = loaded[1]
                if current in finite_transfers:
                    successors = finite_transfers[current]
                elif returning:
                    aliases = released_scratch.callee_return(self, address, current, aliases, own_frame=False)
                    aliases = self.normal_return_aliases(address, current, aliases)
                    for position, key in stale_words(aliases).items():
                        # Released words leave with the frame; the caller keeps tracking them.
                        if returned_stale.setdefault(key, aliases[key]) != aliases[key]:
                            raise ValueError("inconsistent released forwarded pointer words at return")
                        del aliases[key]
                    if self.callee_frames:
                        for offset in aliases.values():
                            self.validate_pointer_value(offset, stack)
                    if aliases and not self.stack_arguments:
                        raise ValueError("buffer pointer escapes through a return register")
                    if any(register not in CALLER_CLOBBERED or register == ARM_REG_LR
                           for register in aliases):
                        raise ValueError("buffer pointer escapes through an unrestored register")
                    if path_states is not None:
                        result_state = (tuple(sorted(aliases.items())), tuple(sorted(words.items())))
                        exact_returns[result_state] = self.word_result(aliases, words)
                        self.observe_alias_return(path_context, current, incoming_state, result_state)
                    else:
                        returned = merge_possible_aliases(returned, aliases.items())
                        first, returned_words = returned_words, words if returned_words is None else {
                            slot: joined for slot, value in returned_words.items()
                            if (joined := join_word(value, words.get(slot))) is not None}
                        if first is not None:
                            certain_address.check_words(protected, returned_words, first.items(), words.items())
                    if bound_call is not None:
                        bound_call.returned((current, incoming_state))
                    successors = ()
                elif instruction.id == ARM_INS_B:
                    successors = (operands[0].imm,)
                    if instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID):
                        if replay and flags is not None:
                            taken = loop_replay_condition(instruction.cc, flags)
                            if not taken:
                                successors = (current + instruction.size,)
                            replay_pruned.add((current, instruction.cc, flags[0], flags[1], taken))
                        else:
                            successors += (current + instruction.size,)
                else:
                    # A far jump the callee's walk took goes to its target (far_jump_profile).
                    successors = far_jump.successors(instruction)
                if self.word_provenance and certain_address.joined(self):
                    certain_address.step(constants, aliases, (states[current][0], states[current][2]),
                                         certain_address.changed(instruction, written), formed, reloaded)
                if self.callee_frames:
                    if len(stack) * 4 > 4096 or frame_base - 4 * depth != -4 * len(stack):
                        raise ValueError("callee live stack exceeds its exact bounded frame")
                    self.prune_words(words, stack)
                outgoing = (tuple(sorted(aliases.items())), depth, tuple(sorted(constants.items())), tuple(sorted(words.items())))
                if self.callee_frames:
                    outgoing += (tuple(stack),)
                if replay:
                    outgoing += (next_known, next_flags) + ((next_counts,) if bounded else ())
                if call_alternatives is not None:
                    if path_states is None:
                        raise ValueError("disjunctive call results require exact caller alternatives")
                    outgoings = []
                    for result in call_alternatives:
                        result_aliases = dict(aliases)
                        result_aliases.update(result)
                        result_words = dict(result.words)
                        self.prune_words(result_words, stack)
                        outgoings.append((tuple(sorted(result_aliases.items())), depth,
                            tuple(sorted(constants.items())), tuple(sorted(result_words.items())), tuple(stack)))
                else:
                    outgoings = [outgoing]
                for successor, outgoing in ((target, state) for target in successors for state in outgoings):
                    if replay:
                        if bound_call is not None:
                            bound_call.edge((current, incoming_state), (successor, outgoing))
                        seen = replay_states.setdefault(successor, set())
                        if any(state[1] != depth for state in seen):
                            raise ValueError("inconsistent stack depth at control-flow join")
                        if outgoing not in seen:
                            replay_count += 1
                            self.loop_replay_states += 1
                            if replay_count > LOOP_REPLAY_STATE_BUDGET or \
                                    self.loop_replay_states > LOOP_REPLAY_TOTAL_BUDGET:
                                raise ValueError("state budget exhausted: no proven bound on the "
                                                 "paths that move a buffer pointer")
                            seen.add(outgoing)
                            pending.append((successor, outgoing))
                        continue
                    if path_states is not None:
                        previous_paths = path_states.get(successor, set())
                        if previous_paths and any(state[1] != depth or state[4] != outgoing[4]
                                                  for state in previous_paths):
                            raise ValueError("inconsistent live callee frame at exact alternative join")
                        self.observe_alias_state(path_context, successor, outgoing,
                                                 current, incoming_state)
                        if outgoing not in previous_paths:
                            if path_state_count >= exact_budget:
                                raise ValueError("exact buffer alternative state budget exhausted")
                            path_states.setdefault(successor, set()).add(outgoing)
                            path_state_count += 1
                            pending.append((successor, outgoing))
                        continue
                    if successor not in states:
                        states[successor] = outgoing
                        pending.append(successor)
                    elif states[successor] != outgoing:
                        previous = states[successor]
                        if not self.stack_arguments or previous[1] != depth:
                            if previous[1] == depth and self.loop_replay_eligible():
                                raise _LoopReplayRequired()
                            raise ValueError("inconsistent buffer aliases at control-flow join")
                        if self.callee_frames and previous[4] != outgoing[4]:
                            raise ValueError("inconsistent live callee frame at control-flow join")
                        try:
                            merged_aliases = merge_possible_aliases(previous[0], outgoing[0])
                        except ValueError:
                            if self.loop_replay_eligible():
                                raise _LoopReplayRequired() from None
                            raise
                        merged = (merged_aliases, depth,
                                  tuple((register, joined) for register, value in previous[2]
                                        if (joined := call_via.join(value, constants.get(register))) is not None),
                                  tuple((slot, joined) for slot, value in previous[3]
                                        if (joined := join_word(value, words.get(slot))) is not None))
                        certain_address.check_words(protected, dict(merged[3]), previous[3], outgoing[3])
                        if self.callee_frames:
                            merged += (previous[4],)
                        if merged != previous:
                            states[successor] = merged
                            pending.append(successor)
            if bound_call is not None:
                current = None      # a refusal here is about the whole walk, not one instruction
                bound_call.finish()
            if self.forward_reserved is not None and self.forward_reserved.get(address):
                current = None      # about the whole walk, too
                self.check_reserved_words(address, data, entry, self.forward_reserved[address])
            if self.callee_frames:
                self.complete_frame(address, data, instructions)
            self.callee_clobbers[address] = frozenset(clobbered)
            self.callee_trusted[address] = frozenset(trusted_targets)
            if path_states is not None:
                return self.alternative_result([exact_returns[key] for key in sorted(exact_returns)])
            if replay:
                self.loop_replays.setdefault(address, set()).add(
                    (site, tuple(sorted(arguments.items())), tuple(sorted(incoming.items())),
                     tuple(sorted(replay_trusted)), tuple(sorted(replay_pruned)),
                     tuple(sorted(replay_writes))))
            result = self.word_result(returned, returned_words or {})
            if returned_stale:
                result.update(returned_stale)
            return result
        except ValueError as error:
            if replay:
                where = f" at 0x{current:08X}" if current is not None else ""
                raise ValueError(f"buffer callee 0x{address:08X}: bounded loop replay{where}: {error}") from error
            raise ValueError(f"buffer callee 0x{address:08X}: {error}") from error
        finally:
            self.active.remove(address)
            if self.forward_reserved is not None:
                self.forward_reserved.pop(address, None)
            self.call_via_entered.pop()
            if bios is not None:
                bios.leave(address)

    def forwarded_frame_change(self, aliases, before, after, by_address, *, writes, site=None):
        """Apply an SP move from ``before`` to ``after`` words to forwarded slots and released words.

        Releasing a live slot (ADD SP) leaves the pointer in memory below SP, so the word
        becomes a released word that is tracked until it is written. Re-covering a released
        word without writing it (SUB SP) is admitted in a function whose every SP use is
        immediate, or in any other with the word reserved (``reserve_forwarded_word``), so that
        its core walk re-run refuses any access through its own frame addresses that touches
        it. This function can then reach the word only by an immediate SP load or
        store, which ``forwarded_slot_step`` checks. A callee can reach it only through its
        incoming area, and a callee called while a released word is at or above SP is always
        walked and inherits the word, so its reads are checked the same way. A callee called
        while every released word is below SP is walked only if it receives a stack pointer;
        otherwise it is trusted under the recorded premise. A PUSH writes every word it covers.
        """
        for slot in forwarded_slots(aliases):
            if slot < -4 * after:
                aliases[FORWARD_STALE_BASE + slot] = aliases.pop(slot)
                if self.default_forwarding:
                    # Recorded even when a later PUSH ends the word inside the callee: until then a
                    # trusted call or an interrupt handler could read it (forwarded_slot_profile.PREMISE).
                    self.forward_callee_releases.add(site)
        covered = range(-4 * after, -4 * before)
        for position, key in stale_words(aliases).items():
            if position in covered:
                if writes:
                    del aliases[key]
                elif any(not plain_stack_use(item) for item in by_address.values()) and \
                        not self.reserve_forwarded_word(site[0] if site is not None else None, position):
                    raise ValueError("released forwarded pointer word is re-covered by a callee "
                                     "with non-immediate SP uses")

    def import_stale_words(self, result, aliases, depth):
        """Move the callee's released words (callee entry-SP offsets) into this frame's terms."""
        stale = stale_words(result)
        if not stale:
            return result
        kept = without_keys(result, stale.values())
        for position, key in stale.items():
            local = FORWARD_STALE_BASE + position - 4 * depth
            if aliases.setdefault(local, result[key]) != result[key]:
                raise ValueError("inconsistent released forwarded pointer words after a call")
        return kept

    def reserve_forwarded_word(self, function, position):
        """Reserve a forwarded word of ``function``'s frame for its core walk re-run (forwarded_slot_profile).

        Called where a word would refuse only because ``function`` also uses SP other than by
        PUSH/POP, ADD/SUB SP,#imm or [sp,#imm]: a live slot it stores, or a released word its SUB SP
        re-covers.  The word stays tracked exactly as before (immediate SP accesses to it are
        ``forwarded_slot_step``'s); ``check_reserved_words`` then proves that no access through
        the function's own frame addresses touches it.  False when the rule does not apply, and the
        caller refuses as before.
        """
        # forward_reserved is a dict on the default forwarding proofs only (forward_slots=True).
        if not forwarded_slots_profile.RESERVED_RECHECK or self.forward_reserved is None or \
                function not in self.forward_reserved:
            return False
        self.forward_reserved[function].add(position)
        return True

    def check_reserved_words(self, address, data, entry, words):
        """Re-run ``address``'s core walk with its reserved forwarded words, then restore the ledgers.

        Its own frame addresses are exact in that walk, every access through one is checked there,
        and every callee given one is walked with the words in scope (``reach_reserved``), so an
        access that overlaps a reserved word refuses wherever it is made.  The re-run proves only
        that: its records are dropped, the first walk's records stand, and one record states the
        check (``forward_reserved_records``: the callee and its reserved words).
        """
        saved = self._snapshot_ledgers()
        states = self.loop_replay_states
        try:
            self.inspect(address, data, reserved=frozenset(words), **entry)
        except ValueError as error:
            # A neutral prefix: the re-run refuses for its own reasons too (nesting, budgets, summaries).
            raise ValueError(f"core walk re-run with reserved forwarded words refused: {error}") from error
        finally:
            self._restore_ledgers(saved)
            self.loop_replay_states = states
        self.forward_reserved_records.add((address, tuple(sorted(words))))

    def reach_reserved(self, offset, width):
        """Refuse an access through a walked pointer into the re-run function's frame that touches
        one of its reserved forwarded words."""
        if self.forward_reserved_scope and reserved_overlap(self.forward_reserved_scope, offset, width):
            raise reserved_reach(offset, width, "an access through the forwarder's own frame address")

    def refuse_reserved_summary(self, kind):
        """A summary proves no extent against reserved words: refused while a re-run's scope is open."""
        if self.forward_reserved_scope:
            raise ValueError(f"{kind} summary takes the forwarder's own frame address while words are reserved")

    def forwarded_slot_step(self, address, instruction, aliases, constants, depth, by_address, replay):
        """Track buffer pointers an inspected callee stores in its own frame for its own callees.

        A slot is one aligned word the callee allocated below its entry SP, keyed in ``aliases``
        by its negative entry-SP-relative offset (register keys are never negative), so the
        ordinary join, call and return rules carry it: joins require equal offsets, calls keep
        it, and a slot still live at a return refuses as an unrestored alias. The store is
        admitted in a callee whose every SP use is PUSH, POP, ADD/SUB SP,#imm or an
        immediate-offset SP load/store, so nothing reads the slot without being seen here, and
        in any other callee only with the word reserved (``reserve_forwarded_word``): its core
        walk then runs again and refuses any access through its own frame addresses that
        touches the word (``check_reserved_words``). A
        word reload yields the alias again, a word store kills the slot, any other overlapping
        access refuses, and popping it into a register refuses. Releasing its word with ADD SP
        turns it into a released word (see ``forwarded_frame_change``): the pointer is still in
        memory, so the word is tracked until it is written, any read of it refuses, walked
        callees inherit it, and the caller receives it at return. At a call each live slot is
        passed as the callee's incoming stack argument; the callee's own core proof refuses
        reading that word through a materialised SP ("stack-alias access is unaligned or outside
        the tracked frame") or writing it ("stack-frame write is outside the tracked frame"), so
        it reaches the word only by `ldr [sp,#imm]`, which yields the alias.
        Returns True when the instruction's effect is applied here.
        """
        if replay or self.callee_frames or self.word_provenance or self.single_word_stores:
            if getattr(self, "default_forwarding", False) and not forwarded_slots(aliases) and \
                    not stale_words(aliases):
                # The default proofs keep these walks as they were: nothing is forwarded in them, so a
                # pointer store still refuses on the ordinary path.
                return False
            raise ValueError("forwarded buffer stack arguments exclude replay and frame-content profiles")
        slots = set(forwarded_slots(aliases))
        operands = instruction.operands
        sp_access = sp_immediate_access(instruction)
        if sp_access is not None:
            width, register = sp_access
            position = operands[1].mem.disp - 4 * depth
            if width == 4 and instruction.mnemonic == "str" and register in aliases:
                if position % 4 or not -4 * depth <= position < 0:
                    raise ValueError("forwarded buffer pointer slot lies outside the callee's own frame")
                if any(not plain_stack_use(item) for item in by_address.values()) and \
                        not self.reserve_forwarded_word(address, position):
                    raise ValueError("forwarded buffer pointer slot needs a callee with only immediate SP uses")
                aliases[position] = aliases[register]
                aliases.pop(FORWARD_STALE_BASE + position, None)
                self.forward_slot_records.add((address, instruction.address, position,
                                               aliases[register]))
                return True
            stale = stale_words(aliases)
            if any(word < position + width and position < word + 4 for word in stale):
                if not (width == 4 and instruction.mnemonic == "str" and position in stale):
                    raise ValueError("access to a released forwarded pointer word before it is written")
                del aliases[stale[position]]    # overwritten: no pointer remains
                return True
            if width == 4 and position in slots:
                if instruction.mnemonic == "ldr":
                    constants.pop(register, None)
                    aliases[register] = aliases[position]
                else:
                    del aliases[position]       # a scalar overwrites the forwarded pointer
                return True
            if any(slot < position + width and position < slot + 4 for slot in slots):
                raise ValueError("partial access to a forwarded buffer pointer slot")
        return False

    def resident_effect_replay(self, address):
        return False

    def normal_return_aliases(self, address, site, aliases):
        if self.discarded_exit_scratch is None:
            return aliases
        from local_long_branch_profile import validate_discarded_exit_scratch
        validate_discarded_exit_scratch(self.discarded_exit_scratch)
        scratch = {ARM_REG_R0 + 2, ARM_REG_R0 + 3}
        self.discarded_exit_scratch_sites.update(
            (address, site, register - ARM_REG_R0, offset)
            for register, offset in aliases.items() if register in scratch)
        return {register: offset for register, offset in aliases.items()
                if register not in scratch}

    def loop_replay_lines(self):
        """Report lines stating every replayed callee and the premises it relied on, then every
        summarised copy-helper call (copy_helper_summary_profile) and every inspected jump-table
        callee (switch_callee_profile)."""
        from callee_preservation_profile import preserves_r7_r8
        lines = []
        for callee, records in sorted(self.loop_replays.items()):
            trusted, pruned, writes = {}, set(), set()
            for record in records:
                for target, register in record[3]:
                    trusted.setdefault(target, set()).add(register - ARM_REG_R0)
                pruned.update(record[4])
                writes.update(record[5])
            proved, assumed = [], []
            for target, registers in sorted(trusted.items()):
                held = preserves_r7_r8(self.rom, target)
                for group, selected in ((proved, [r for r in sorted(registers) if held and r in (7, 8)]),
                                        (assumed, [r for r in sorted(registers) if not (held and r in (7, 8))])):
                    if selected:
                        group.append(f"0x{target:08X}:" + ",".join(f"r{r}" for r in selected))
            sites = ",".join("none" if site is None else f"0x{site:08X}"
                             for site in sorted({record[0] for record in records}, key=lambda s: -1 if s is None else s))
            lines.append(f"* buffer loop replay: `bounded-loop-replay-v2` callee 0x{callee:08X} sites {sites} "
                         f"writes {' '.join(f'sp{offset:+d}:{width}' for offset, width in sorted(writes))}; "
                         f"proved {' '.join(proved) or 'none'}; trusted {' '.join(assumed) or 'none'}; "
                         f"pruned edges {len(pruned)}")
        lines.extend(counted_cursor.report_line(record) for _, record in sorted(self.cursor_loops.items()))
        if self.copy_summaries is not None:
            lines.extend(self.copy_summaries.lines())
        if self.motion_summaries is not None:
            lines.extend(self.motion_summaries.lines())
        if self.spline_summaries is not None:
            lines.extend(self.spline_summaries.lines())
        if self.image_summaries is not None:
            lines.extend(self.image_summaries.lines())
        if self.switch_callees is not None:
            lines.extend(self.switch_callees.lines())
        if self.owner_switch is not None:
            lines.extend(self.owner_switch.lines())
        if self.dead_registers is not None:
            lines.extend(self.dead_registers.lines())
        if self.stack_index_retry is not None:
            import default_stack_index_profile as default_index
            lines.extend(default_index.lines(self.stack_index_retry))
        if self.r12_join_retry is not None:
            lines.extend(r12_join.lines(self.r12_join_retry))
        if self.store_bound_retry is not None:
            import store_bound_premise_profile as store_bound
            lines.extend(store_bound.lines(self.store_bound_retry))
        if remainder_leaf.is_summaries(self.runtime_summaries):
            self.runtime_summaries.check_rows(self)
            lines.extend(self.runtime_summaries.lines())
        lines.extend(split_join.lines(self.split_joins))
        lines.extend(conflicted.lines(self))
        lines.extend(callee_index.lines(self))
        lines.extend(stored_address.lines(self))
        lines.extend(call_via.lines(self))
        lines.extend(closure.lines(self))
        lines.extend(function_exit.lines(self))
        lines.extend(forwarded_slots_profile.lines(self))
        lines.extend(iwram_image.lines(self))
        lines.extend(fresh_block.lines(self))
        lines.extend(call_via_premise.lines(self))
        lines.extend(released_scratch.lines(self))
        lines.extend(far_jump.lines(self))
        return lines

    def record_cursor_loops(self, records):
        """Keep the counted stack-cursor loops the owner walk under this proof replayed (one per head)."""
        for record in records:
            key = (record["function"], record["head"])
            if self.cursor_loops.setdefault(key, record) != record:
                raise ValueError("inconsistent counted stack-cursor loop records for one loop")

    def bios_summary_lines(self):
        """The BIOS wrapper summary lines; empty unless a summary was applied."""
        return self.bios_summaries.lines() if self.bios_summaries is not None else []

    def fingerprint(self):
        digest = hashlib.sha256()
        if self.bios_fill_proof is not None:
            digest.update(self.bios_fill_proof.fingerprint().encode())
        if self.discarded_exit_scratch is not None:
            from local_long_branch_profile import validate_discarded_exit_scratch
            validate_discarded_exit_scratch(self.discarded_exit_scratch)
            digest.update(json.dumps(dict(policy=self.discarded_exit_scratch,
                sites=sorted(self.discarded_exit_scratch_sites)),
                sort_keys=True, separators=(",", ":")).encode())
        for address, data in sorted(self.dependencies.items()):
            digest.update(struct.pack("<II", address, len(data)))
            digest.update(data)
        via = call_via.fingerprint_payload(self)
        if via is not None:
            # Bound only when a call-via call was resolved: other reports keep their fingerprint.
            digest.update(len(via).to_bytes(8, "little"))
            digest.update(via)
        slots = closure.fingerprint_payload(self)
        if slots is not None:
            # Bound only when the closure-slot retry admitted the walk: other reports keep theirs.
            digest.update(len(slots).to_bytes(8, "little"))
            digest.update(slots)
        forwarded = forwarded_slots_profile.fingerprint_payload(self)
        if forwarded is not None:
            # Bound only when a default proof forwarded a slot: other reports keep their fingerprint.
            digest.update(len(forwarded).to_bytes(8, "little"))
            digest.update(forwarded)
        jumps = far_jump.fingerprint_payload(self)
        if jumps is not None:
            # Bound only when an inspected callee took a far jump: other reports keep their fingerprint.
            digest.update(len(jumps).to_bytes(8, "little"))
            digest.update(jumps)
        scratch = function_exit.fingerprint_payload(self)
        if scratch is not None:
            # Bound only when a function-literal owner dropped exit scratch: other reports keep theirs.
            digest.update(len(scratch).to_bytes(8, "little"))
            digest.update(scratch)
        fresh = fresh_block.fingerprint_payload(self)
        if fresh is not None:
            # Only a walk that forwarded a reviewed fresh-block word adds the entry it relied on.
            digest.update(len(fresh).to_bytes(8, "little"))
            digest.update(fresh)
        premised = call_via_premise.fingerprint_payload(self)
        if premised is not None:
            # Only a walk that resolved a call through a reviewed call-via premise row adds the entry it relied on.
            digest.update(len(premised).to_bytes(8, "little"))
            digest.update(premised)
        image = iwram_image.fingerprint_payload(self)
        if image is not None:
            # Only a walk that called into the boot IWRAM image adds its evidence and premise.
            digest.update(len(image).to_bytes(8, "little"))
            digest.update(image)
        if self.loop_replays:
            # Bind every replayed callee's exact caller-frame writes, the (call target,
            # register) pairs trusted across un-inspected calls and the pruned branch
            # edges (site, condition, flag operands, whether the branch was taken);
            # reports without a replay keep their earlier fingerprint.
            digest.update(json.dumps(["bounded-loop-replay-v2", sorted(
                [address, sorted([[site, [list(pair) for pair in arguments], [list(pair) for pair in incoming],
                                   [list(pair) for pair in trusted], [list(edge) for edge in pruned],
                                   [list(write) for write in writes]]
                                  for site, arguments, incoming, trusted, pruned, writes in records],
                                 key=lambda item: json.dumps(item))]
                for address, records in self.loop_replays.items())],
                separators=(",", ":")).encode())
        if self.cursor_loops:
            # Only a replayed counted stack-cursor loop adds this; every other fingerprint is unchanged.
            digest.update(json.dumps([counted_cursor.SCHEMA, [record for _, record in sorted(self.cursor_loops.items())]],
                                     sort_keys=True, separators=(",", ":")).encode())
        if self.bios_summaries is not None and self.bios_summaries.observed():
            # Reports without an applied summary keep their earlier fingerprint.
            digest.update(self.bios_summaries.digest().encode())
        if self.copy_summaries is not None and self.copy_summaries.observations:
            # Only a summarised copy adds this; every other fingerprint is unchanged.
            digest.update(json.dumps(self.copy_summaries.evidence(), sort_keys=True,
                                     separators=(",", ":")).encode())
        if self.motion_summaries is not None and self.motion_summaries.observations:
            # Only a summarised motion-wrapper call adds this; every other fingerprint is unchanged.
            digest.update(json.dumps(self.motion_summaries.evidence(), sort_keys=True,
                                     separators=(",", ":")).encode())
        if self.spline_summaries is not None and self.spline_summaries.observations:
            # Only a summarised spline solver call adds this; every other fingerprint is unchanged.
            digest.update(json.dumps(self.spline_summaries.evidence(), sort_keys=True,
                                     separators=(",", ":")).encode())
        if self.image_summaries is not None and self.image_summaries.observations:
            # Only a summarised image routine call adds this; every other fingerprint is unchanged.
            digest.update(json.dumps(self.image_summaries.evidence(), sort_keys=True,
                                     separators=(",", ":")).encode())
        if self.switch_callees is not None and self.switch_callees.records:
            # Only an inspected jump-table callee adds this; every other fingerprint is unchanged.
            digest.update(json.dumps(self.switch_callees.evidence(), sort_keys=True,
                                     separators=(",", ":")).encode())
        if self.owner_switch is not None:
            # Only an owner walked over its own jump table adds this.
            digest.update(json.dumps(self.owner_switch.evidence(), sort_keys=True,
                                     separators=(",", ":")).encode())
        if self.dead_registers is not None and self.dead_registers.observed():
            # Only a proof that accepted a dead stack-address register adds this.
            digest.update(json.dumps(self.dead_registers.evidence(), sort_keys=True,
                                     separators=(",", ":")).encode())
        if self.stack_index_retry is not None:
            # Only a walk the default stack-index retry admitted adds this.
            digest.update(json.dumps(self.stack_index_retry, sort_keys=True,
                                     separators=(",", ":")).encode())
        if self.r12_join_retry is not None:
            # Only a walk the call-free R12 exit join retry admitted adds this.
            digest.update(r12_join.payload(self.r12_join_retry))
        if self.store_bound_retry is not None:
            # Only a walk the reviewed store-bound retry admitted adds this.
            import store_bound_premise_profile as store_bound
            digest.update(store_bound.fingerprint_payload(self.store_bound_retry).encode())
        if remainder_leaf.is_summaries(self.runtime_summaries) and self.runtime_summaries.sites:
            # Only a summarised compiler __modsi3 call adds this.
            digest.update(self.runtime_summaries.digest_text().encode())
        if (released := released_scratch.digest(self)) is not None:
            # Only a walk that handed a callee's released frame address back adds this.
            digest.update(released.encode())
        if self.split_joins:
            # Only a walk that kept a disagreeing join apart adds this; every other fingerprint is unchanged.
            digest.update(json.dumps([split_join.SCHEMA, split_join.records(self.split_joins)],
                                     separators=(",", ":")).encode())
        if (conflicted_payload := conflicted.fingerprint_payload(self)) is not None:
            # Only a walk that kept a word without a value adds this; every other fingerprint is unchanged.
            digest.update(conflicted_payload)
        if (callee_index_payload := callee_index.fingerprint_payload(self)) is not None:
            # Only a walk that retried a callee's own stack index adds this; every other fingerprint is unchanged.
            digest.update(callee_index_payload)
        import r12_exit_scratch_profile as r12_exit
        if (r12_payload := r12_exit.payload(self)) is not None:
            # Only a root that left its frame address in R12 at a return adds this.
            digest.update(r12_payload)
        return digest.hexdigest()

    def buffer_evidence(self):
        """An inspected buffer call, the default stack-index retry's record, the call-free R12 exit join
        retry's record, or a runtime site the default path's division leaf retry summarised
        (signed_remainder_leaf_profile.summarised_evidence)."""
        return bool(self.dependencies) or self.stack_index_retry is not None or \
            self.r12_join_retry is not None or remainder_leaf.summarised_evidence(self)

    def index_copies(self):
        """Initialised local bytes for the default stack-index retry (default_stack_index_profile)."""
        import default_stack_index_profile as default_index
        return default_index.copies(self)


class FunctionBufferCallProof(BufferCallProof):
    _loop_replay_opt_in = True

    def target(self, address):
        # T1 (call_via_target_profile): with its policy on, a thunk is walked as the plain proof walks it.
        if address in RUNTIME_HELPERS.values() and not call_via.POLICY.enabled:
            raise ValueError("function-buffer evidence excludes runtime call thunks in inspected dependencies")
        return super().target(address)


def _ordinary_call_replay(proof, address=None):
    if proof is None:
        return False
    from conditional_local_buffer_profile import (ConditionalLocalBufferProof, CALL_SITE_POLICIES, SCENE_SCRIPT,
        SCHEDULER_GUARDED, SCHEDULER_BRANCH, SCHEDULER_HALFWORD_PAYLOAD, SCHEDULER_TWO_PAYLOAD, SCHEDULER_FOLLOWING, SCHEDULER_WIDE, SCHEDULER_24, LIVE_ALIAS, SCHEDULER_24_FOLLOWING, SCHEDULER_SEQUENTIAL, SCHEDULER_LEAF_OUTPUT, SCHEDULER_KILLED_ALIAS, SCHEDULER_LOOP, SCHEDULER_LOOP_LIVE_ALIAS, SCHEDULER_WIDE_LIVE_ALIAS, SCHEDULER_PROJECTED)
    if type(proof) is ConditionalLocalBufferProof and proof.policy in (SCHEDULER_GUARDED, SCHEDULER_BRANCH, SCHEDULER_HALFWORD_PAYLOAD, SCHEDULER_TWO_PAYLOAD, SCHEDULER_FOLLOWING, SCHEDULER_WIDE, SCHEDULER_24, *LIVE_ALIAS, SCHEDULER_24_FOLLOWING, SCHEDULER_SEQUENTIAL, SCHEDULER_LEAF_OUTPUT, SCHEDULER_KILLED_ALIAS, SCHEDULER_LOOP, SCHEDULER_LOOP_LIVE_ALIAS, SCHEDULER_WIDE_LIVE_ALIAS, SCHEDULER_PROJECTED):
        return True
    if type(proof) is ConditionalLocalBufferProof and proof.policy == SCENE_SCRIPT:
        return True
    if type(proof) is ConditionalLocalBufferProof and proof.policy in CALL_SITE_POLICIES:
        # Every pinned-entry site is observed, aliases or not; other calls keep the default trigger.
        from scheduler_call_site_profile import ENTRIES
        if address in ENTRIES:
            return True
        from scene_scheduler_cpufill import SELECTOR, bios
        if proof.policy == SELECTOR and address == bios.ADDRESS:
            return True
    from static_callback_r6_frame_profile import requires_replay
    from named_data_buffer_profile import conditional_thunk_replay
    return requires_replay(proof) or (conditional_thunk_replay(proof) and
                                      function_thunk.reserved(address or 0))


# the only verify_leaf_instructions parameters a self-calling function may set
SELF_CALL_PARAMETERS = ("data", "address", "thumb", "validated_calls", "call_resolver", "self_calls",
                        "callee_watch", "return_scratch")
# the only verify_leaf_instructions parameters a forwarder's core walk re-run sets (BufferCallProof.inspect)
FORWARDED_RESERVED_PARAMETERS = ("data", "address", "thumb", "buffer_proof", "call_resolver", "runtime_summaries",
                                 "entry_constants", "forwarded_reserved")
INCOMING_NARROW_READ_PARAMETERS = ("data", "address", "thumb", "validated_calls", "call_resolver",
                                   "buffer_proof", "incoming_narrow_reads", "dma_fills", "callee_watch",
                                   "return_scratch")


def verify_leaf_instructions(data, address, thumb, validated_calls=None,
                             buffer_proof=None, call_resolver=None, switch_relocations=None,
                             switch_data_relocations=None, udivsi3_context=None,
                             preloaded_switch=False, modsi3_context=None, divsi3_context=None,
                             inert_spin_context=None, double_context=None, function_thunk_context=None, *,
                             allow_switch_constants=False, allow_switch_scalar_frame=False,
                             switch_constants_policy=None,
                             umodsi3_context=None, ashldi3_context=None, float_context=None,
                             acyclic_state_budget=None, ignored_leaf_alias_proof=None,
                             signed_quotient_profile=None, stack_pointer_compare_profile=None,
                             signed_runtime_context=None, remainder_inventory_context=None,
                             remainder_ordinary_inventory_context=None,
                             remainder_shift_inventory_context=None,
                             remainder_framed_shift_inventory_context=None,
                             remainder_byte_range_inventory_context=None,
                             bounded_stack_output_inventory_context=None,
                             bounded_stack_output_zero_index_inventory_context=None,
                             zero_aware_mixed_inventory_context=None,
                             zero_aware_unsigned_quotient_inventory_context=None,
                             addressed_signed_runtime_context=None, entry_recursive_calls=None,
                             typed_switch_outgoing_frame=None, unsigned_quotient_profile=None,
                             finite_small_copy_context=None, self_calls=None,
                             backward_switch_cases=False, runtime_summaries=None,
                             switch_interposed_pool=False, switch_outgoing_stack=None,
                             switch_outgoing_stack_fixed_pool=False, switch_thunks=None,
                             incoming_narrow_reads=False, engine_track_rom=None, masked_argument_proof=None, resource_arguments=None,
                             switch_thunk_premises=None, dma_fills=None, menu_list_frame=None,
                             callee_watch=None, return_scratch=None, entry_constants=None,
                             forwarded_reserved=None):
    """Verify a local CFG, optionally applying validated direct-call ABI summaries.

    entry_constants holds exact call-target facts (call_via_target_profile.CallTarget) in
    R0-R3 at entry, which BufferCallProof.inspect passes from a walked callee's caller; it is
    accepted only with an exact-target buffer proof.

    forwarded_reserved holds a forwarder's reserved forwarded words (entry-SP offsets), from
    BufferCallProof.check_reserved_words: an access through an own frame address that touches
    one refuses, and so does one in a walk of a callee given such an address.  It is accepted only
    on the walk BufferCallProof.inspect starts on a default forwarding proof.

    self_calls is a frozenset of call-site addresses that may `bl` the exact
    entry of this very function.  Such a call is an ordinary ARM ABI call to
    the symbol being verified (partial correctness only: no termination or
    depth theorem).  It is accepted only on the plain direct-call path.

    incoming_narrow_reads admits thumb_incoming_narrow_read pairs. It is accepted
    only on the plain direct-call path, optionally with a plain BufferCallProof.

    dma_fills (a dma_fill_profile.Fills) admits the stack-alias store to a DMA source
    register of an immediate fixed-source fill; it requires incoming_narrow_reads.

    A walk without a stack-argument proof refuses a frame address in R0-R3 at a
    return (kit #538).  return_scratch (a return_scratch_profile.ReturnScratch)
    admits R2/R3 there under the discarded-exit-scratch premise; only the root
    walks of the plain framed schemas pass one.
    """
    if forwarded_reserved is not None and (
            type(forwarded_reserved) is not frozenset or not forwarded_reserved or thumb is not True or
            buffer_proof is None or not buffer_proof.default_forwarding or any(
                value is not None and value is not False for name, value in locals().items()
                if name not in FORWARDED_RESERVED_PARAMETERS)):
        raise ValueError("reserved forwarded words are checked only on the default forwarding core walk")
    if dma_fills is not None and (type(dma_fills) is not dma_fill.Fills or incoming_narrow_reads is not True):
        raise ValueError("DMA fills require the plain Thumb direct-call path")
    if return_scratch is not None and (type(return_scratch) is not return_scratch_profile.ReturnScratch or
                                       buffer_proof is not None and buffer_proof.stack_arguments):
        raise ValueError("return scratch requires a root walk without a stack-argument proof")
    if incoming_narrow_reads is not False and (
            incoming_narrow_reads is not True or thumb is not True or
            buffer_proof is not None and type(buffer_proof) is not BufferCallProof or any(
                value is not None and value is not False for name, value in locals().items()
                if name not in INCOMING_NARROW_READ_PARAMETERS)):
        raise ValueError("incoming narrow reads require the plain Thumb direct-call path")
    if resource_arguments is not None:
        from resource_state_arguments import ResourceArguments, ROOT
        from named_data_buffer_profile import ConditionalThunkBufferProof
        if type(resource_arguments) is not ResourceArguments or type(buffer_proof) is not ConditionalThunkBufferProof or \
                thumb is not True or address != ROOT or resource_arguments.data != data or \
                resource_arguments.buffers is not buffer_proof or any(value is not None and value is not False
                    for name, value in locals().items() if name not in
                    ('data', 'address', 'thumb', 'validated_calls', 'buffer_proof', 'resource_arguments',
                     'ResourceArguments', 'ROOT', 'ConditionalThunkBufferProof')):
            raise ValueError("resource arguments require their authenticated Thumb owner and conditional thunks")
    if masked_argument_proof is not None:
        if thumb is not True or any(value is not None and value is not False
                for name, value in locals().items()
                if name not in ("data", "address", "thumb", "masked_argument_proof")):
            raise ValueError("masked argument proof requires its isolated Thumb leaf")
        from transfer_mask_argument import MaskedArgumentProof, ROOT
        if type(masked_argument_proof) is not MaskedArgumentProof or address != ROOT or masked_argument_proof.data != data:
            raise ValueError("masked argument proof requires its original transfer leaf")
    if runtime_summaries is None and buffer_proof is not None and \
            remainder_leaf.is_summaries(getattr(buffer_proof, "runtime_summaries", None)):
        # The owner walk of the default path's signed remainder retry adopts its proof's summary.
        runtime_summaries = buffer_proof.runtime_summaries
    if runtime_summaries is not None:
        from runtime_summary_profile import RuntimeSummaries
        leaf_summaries = remainder_leaf.is_summaries(runtime_summaries)
        # The only table beside the leaf summary is the owner switch its data-buffer proof bound.
        owner_table = leaf_summaries and switch_relocations is not None and \
            owner_switch_buffer.context(buffer_proof, data, address, validated_calls, switch_relocations,
                                        switch_data_relocations)
        if type(runtime_summaries) is not RuntimeSummaries and not leaf_summaries or not thumb or any(
                value is not None for value in (udivsi3_context, modsi3_context, divsi3_context,
                    double_context, function_thunk_context, umodsi3_context, ashldi3_context, float_context,
                    signed_quotient_profile, signed_runtime_context, remainder_inventory_context,
                    remainder_ordinary_inventory_context, remainder_shift_inventory_context,
                    remainder_framed_shift_inventory_context, remainder_byte_range_inventory_context,
                    bounded_stack_output_inventory_context, bounded_stack_output_zero_index_inventory_context,
                    zero_aware_mixed_inventory_context, zero_aware_unsigned_quotient_inventory_context,
                    addressed_signed_runtime_context, entry_recursive_calls, unsigned_quotient_profile,
                    self_calls, ignored_leaf_alias_proof, finite_small_copy_context,
                    typed_switch_outgoing_frame, None if owner_table else switch_relocations,
                    switch_data_relocations, switch_constants_policy, inert_spin_context, acyclic_state_budget,
                    stack_pointer_compare_profile)) or preloaded_switch or allow_switch_constants or \
                allow_switch_scalar_frame or backward_switch_cases or buffer_proof is None or \
                buffer_proof.runtime_summaries is not runtime_summaries:
            # Only the owning buffer proof may apply the summary at a call site; every
            # other call or alias context would route the call to a different check.
            raise ValueError("runtime summaries exclude every other runtime, thunk, switch and alias context")
    if self_calls is not None:
        # parameters are the only locals here; no other context may combine
        if type(self_calls) is not frozenset or not self_calls or not thumb or any(
                value is not None and value is not False
                for name, value in locals().items() if name not in SELF_CALL_PARAMETERS):
            raise ValueError("self calls require the plain direct-call path and a nonempty site set")
    # The far-jump rule (far_jump_profile): agbcc far jumps, on the default path's walks only.
    far_jump_walk = far_jump.default_walk(locals(), VERIFY_LEAF_PARAMETERS)
    if type(switch_interposed_pool) is not bool or switch_interposed_pool and (
            switch_relocations is None or switch_data_relocations is None or
            preloaded_switch or allow_switch_constants or allow_switch_scalar_frame or
            buffer_proof is not None or function_thunk_context is not None or
            double_context is not None or typed_switch_outgoing_frame is not None):
        raise ValueError("interposed switch pool requires its isolated switch-data context")
    if type(switch_outgoing_stack_fixed_pool) is not bool or switch_outgoing_stack_fixed_pool and (
            switch_outgoing_stack is None or switch_interposed_pool or
            switch_relocations is None or switch_data_relocations is None or
            preloaded_switch or allow_switch_constants or allow_switch_scalar_frame or
            buffer_proof is not None or function_thunk_context is not None or
            double_context is not None or typed_switch_outgoing_frame is not None):
        raise ValueError("fixed-pool outgoing-argument frame requires its isolated switch-data context")
    if switch_outgoing_stack is not None:
        pool_switch_frame.check_context(switch_outgoing_stack)
        if not switch_interposed_pool and not switch_outgoing_stack_fixed_pool:
            raise ValueError("outgoing-argument switch frame requires the interposed switch pool")
    if (engine_track_rom is not None) != (switch_thunks == music.SELECTOR):
        raise ValueError("engine track ROM requires its exclusive switch selector")
    if switch_thunk_premises is not None and (
            switch_thunks is None or type(switch_thunk_premises) is not switch_data_thunks.StorePremises):
        raise ValueError("thunk store premises require their switch thunk selector")
    if switch_thunks is not None:
        framed = switch_data_thunks.framed(switch_thunks)
        if not thumb or not backward_switch_cases or not validated_calls or \
                switch_interposed_pool or (switch_outgoing_stack is not None) is not framed or \
                switch_outgoing_stack_fixed_pool is not framed or \
                switch_relocations is None or switch_data_relocations is None or \
                preloaded_switch or allow_switch_constants or allow_switch_scalar_frame or \
                any(value is not None and value is not False for value in (
                    buffer_proof, call_resolver, udivsi3_context, modsi3_context, divsi3_context,
                    inert_spin_context, double_context, function_thunk_context, umodsi3_context,
                    ashldi3_context, float_context, acyclic_state_budget, ignored_leaf_alias_proof,
                    signed_quotient_profile, stack_pointer_compare_profile, signed_runtime_context,
                    remainder_inventory_context, remainder_ordinary_inventory_context,
                    remainder_shift_inventory_context, remainder_framed_shift_inventory_context,
                    remainder_byte_range_inventory_context, bounded_stack_output_inventory_context,
                    bounded_stack_output_zero_index_inventory_context, zero_aware_mixed_inventory_context,
                    zero_aware_unsigned_quotient_inventory_context, addressed_signed_runtime_context,
                    entry_recursive_calls, typed_switch_outgoing_frame, unsigned_quotient_profile,
                    finite_small_copy_context, self_calls, runtime_summaries, switch_constants_policy)):
            raise ValueError("switch thunks require their isolated u16 scalar switch-data context")
        switch_data_thunks.thunk_sites(switch_thunks, validated_calls)
    if finite_small_copy_context is not None:
        from finite_small_local_copy_profile import validate_context
        validate_context(finite_small_copy_context, buffer_proof, data, address,
            validated_calls, thumb, (call_resolver, switch_relocations, switch_data_relocations,
                udivsi3_context, preloaded_switch, modsi3_context, divsi3_context,
                inert_spin_context, double_context, function_thunk_context,
                allow_switch_constants, allow_switch_scalar_frame, umodsi3_context,
                ashldi3_context, float_context, acyclic_state_budget, ignored_leaf_alias_proof,
                signed_quotient_profile, stack_pointer_compare_profile, signed_runtime_context,
                remainder_inventory_context, remainder_ordinary_inventory_context,
                remainder_shift_inventory_context, remainder_framed_shift_inventory_context,
                remainder_byte_range_inventory_context, bounded_stack_output_inventory_context,
                bounded_stack_output_zero_index_inventory_context, zero_aware_mixed_inventory_context,
                zero_aware_unsigned_quotient_inventory_context, addressed_signed_runtime_context,
                entry_recursive_calls, typed_switch_outgoing_frame, unsigned_quotient_profile))
    udivsi3_schema(unsigned_quotient_profile)
    if unsigned_quotient_profile is not None and (
            not thumb or udivsi3_context is None or preloaded_switch or
            allow_switch_constants or allow_switch_scalar_frame or any(
                context is not None for context in (buffer_proof, call_resolver, switch_relocations,
                    switch_data_relocations, modsi3_context, divsi3_context, inert_spin_context,
                    double_context, function_thunk_context, umodsi3_context, ashldi3_context,
                    float_context, acyclic_state_budget, ignored_leaf_alias_proof,
                    signed_quotient_profile, stack_pointer_compare_profile, signed_runtime_context,
                    remainder_inventory_context, remainder_ordinary_inventory_context,
                    remainder_shift_inventory_context, remainder_framed_shift_inventory_context,
                    remainder_byte_range_inventory_context, bounded_stack_output_inventory_context,
                    bounded_stack_output_zero_index_inventory_context, zero_aware_mixed_inventory_context,
                    zero_aware_unsigned_quotient_inventory_context, addressed_signed_runtime_context,
                    entry_recursive_calls, typed_switch_outgoing_frame))):
        raise ValueError("framed unsigned quotient requires its isolated canonical Thumb context")
    bounded_output_proof = None
    addressed_dependencies = None
    if typed_switch_outgoing_frame is not None:
        typed_switch_frame.check_context(typed_switch_outgoing_frame, thumb, validated_calls,
            switch_relocations, switch_data_relocations, (buffer_proof, call_resolver,
                udivsi3_context, preloaded_switch, modsi3_context, divsi3_context,
                inert_spin_context, double_context, function_thunk_context, allow_switch_constants,
                allow_switch_scalar_frame, umodsi3_context, ashldi3_context, float_context,
                acyclic_state_budget, ignored_leaf_alias_proof, signed_quotient_profile,
                stack_pointer_compare_profile, signed_runtime_context, remainder_inventory_context,
                remainder_ordinary_inventory_context, remainder_shift_inventory_context,
                remainder_framed_shift_inventory_context, remainder_byte_range_inventory_context,
                bounded_stack_output_inventory_context, bounded_stack_output_zero_index_inventory_context,
                zero_aware_mixed_inventory_context, zero_aware_unsigned_quotient_inventory_context,
                addressed_signed_runtime_context, entry_recursive_calls))
    scalar_switch_frame = allow_switch_scalar_frame or typed_switch_outgoing_frame is not None
    if entry_recursive_calls is not None:
        from entry_recursive_ordinary_call_profile import EntryCalls
        if type(entry_recursive_calls) is not EntryCalls or not thumb or \
                preloaded_switch or allow_switch_constants or allow_switch_scalar_frame or any(
                    value is not None for value in (buffer_proof, call_resolver, switch_relocations,
                        switch_data_relocations, udivsi3_context, modsi3_context, divsi3_context,
                        inert_spin_context, double_context, function_thunk_context, umodsi3_context,
                        ashldi3_context, float_context, acyclic_state_budget, ignored_leaf_alias_proof,
                        signed_quotient_profile, stack_pointer_compare_profile, signed_runtime_context,
                        remainder_inventory_context, remainder_ordinary_inventory_context,
                        remainder_shift_inventory_context, remainder_framed_shift_inventory_context,
                        remainder_byte_range_inventory_context, bounded_stack_output_inventory_context,
                        bounded_stack_output_zero_index_inventory_context, zero_aware_mixed_inventory_context,
                        zero_aware_unsigned_quotient_inventory_context, addressed_signed_runtime_context)):
            raise ValueError('entry calls require their exclusive explicit Thumb ordinary context')
        entry_recursive_calls.validate_bytes(data, address, validated_calls)
    if addressed_signed_runtime_context is not None:
        if not thumb or preloaded_switch or allow_switch_constants or allow_switch_scalar_frame or any(
                value is not None for value in (buffer_proof, call_resolver, switch_relocations,
                switch_data_relocations, udivsi3_context, modsi3_context, divsi3_context,
                inert_spin_context, double_context, function_thunk_context, umodsi3_context,
                ashldi3_context, float_context, acyclic_state_budget, ignored_leaf_alias_proof,
                signed_quotient_profile, stack_pointer_compare_profile, signed_runtime_context,
                remainder_inventory_context, remainder_ordinary_inventory_context,
                remainder_shift_inventory_context, remainder_framed_shift_inventory_context,
                remainder_byte_range_inventory_context, bounded_stack_output_inventory_context,
                bounded_stack_output_zero_index_inventory_context, zero_aware_mixed_inventory_context,
                zero_aware_unsigned_quotient_inventory_context)):
            raise ValueError('addressed signed runtimes require their isolated explicit Thumb context')
        addressed_dependencies = addressed_signed_runtime.prepare(
            data, address, validated_calls or {}, addressed_signed_runtime_context)
        if addressed_signed_runtime.context_selector(addressed_signed_runtime_context) in \
                addressed_signed_runtime.BUFFER_SELECTORS:
            buffer_proof = BufferCallProof(addressed_signed_runtime_context[0],
                addressed_signed_runtime_context[1],
                discarded_exit_scratch=addressed_signed_runtime.buffer_scratch_policy(
                    addressed_signed_runtime.context_selector(addressed_signed_runtime_context)),
                bios_fill_proof=addressed_signed_runtime.bios_fill_proof(
                    data, address, validated_calls or {}, addressed_signed_runtime_context))
    if zero_aware_unsigned_quotient_inventory_context is not None:
        if any(value is not None for value in (remainder_inventory_context,
                remainder_ordinary_inventory_context, remainder_shift_inventory_context,
                remainder_framed_shift_inventory_context, remainder_byte_range_inventory_context,
                bounded_stack_output_inventory_context, bounded_stack_output_zero_index_inventory_context,
                zero_aware_mixed_inventory_context)):
            raise ValueError('unsigned quotient inventory contexts cannot be combined')
        import zero_aware_unsigned_quotient_inventory as remainder_inventory
        remainder_inventory_context = zero_aware_unsigned_quotient_inventory_context
    elif zero_aware_mixed_inventory_context is not None:
        if any(value is not None for value in (remainder_inventory_context,
                remainder_ordinary_inventory_context,remainder_shift_inventory_context,
                remainder_framed_shift_inventory_context,remainder_byte_range_inventory_context,
                bounded_stack_output_inventory_context,bounded_stack_output_zero_index_inventory_context)):
            raise ValueError('zero-aware mixed inventory contexts cannot be combined')
        import zero_aware_mixed_runtime_inventory as remainder_inventory
        remainder_inventory_context = zero_aware_mixed_inventory_context
    elif bounded_stack_output_zero_index_inventory_context is not None:
        if any(value is not None for value in (remainder_inventory_context,
                remainder_ordinary_inventory_context, remainder_shift_inventory_context,
                remainder_framed_shift_inventory_context, remainder_byte_range_inventory_context,
                bounded_stack_output_inventory_context)):
            raise ValueError('zero-aware remainder inventory contexts cannot be combined')
        import bounded_output_zero_index_inventory as remainder_inventory
        bounded_stack_output_inventory_context = bounded_stack_output_zero_index_inventory_context
        remainder_inventory_context = bounded_stack_output_inventory_context
    elif bounded_stack_output_inventory_context is not None:
        if any(value is not None for value in (remainder_inventory_context,
                remainder_ordinary_inventory_context, remainder_shift_inventory_context,
                remainder_framed_shift_inventory_context, remainder_byte_range_inventory_context)):
            raise ValueError('zero-aware remainder inventory contexts cannot be combined')
        import bounded_stack_output_inventory as remainder_inventory
        remainder_inventory_context = bounded_stack_output_inventory_context
    elif remainder_byte_range_inventory_context is not None:
        if any(value is not None for value in (remainder_inventory_context,
                remainder_ordinary_inventory_context, remainder_shift_inventory_context,
                remainder_framed_shift_inventory_context)):
            raise ValueError('zero-aware remainder inventory contexts cannot be combined')
        import zero_aware_remainder_byte_range_inventory as remainder_inventory
        remainder_inventory_context = remainder_byte_range_inventory_context
    elif remainder_framed_shift_inventory_context is not None:
        if any(value is not None for value in (remainder_inventory_context,
                remainder_ordinary_inventory_context, remainder_shift_inventory_context)):
            raise ValueError('zero-aware remainder inventory contexts cannot be combined')
        import zero_aware_remainder_framed_inventory as remainder_inventory
        remainder_inventory_context = remainder_framed_shift_inventory_context
    elif remainder_shift_inventory_context is not None:
        if remainder_inventory_context is not None or remainder_ordinary_inventory_context is not None:
            raise ValueError('zero-aware remainder inventory contexts cannot be combined')
        import zero_aware_remainder_shift_inventory as remainder_inventory
        remainder_inventory_context = remainder_shift_inventory_context
    elif remainder_ordinary_inventory_context is not None:
        if remainder_inventory_context is not None:
            raise ValueError('zero-aware remainder inventory contexts cannot be combined')
        import zero_aware_remainder_ordinary_inventory as remainder_inventory
        remainder_inventory_context = remainder_ordinary_inventory_context
    elif remainder_inventory_context is not None:
        import zero_aware_remainder_inventory as remainder_inventory
    if remainder_inventory_context is not None:
        if not thumb or buffer_proof is not None or call_resolver is not None or preloaded_switch or \
                allow_switch_constants or allow_switch_scalar_frame or any(value is not None for value in (
                    switch_relocations, switch_data_relocations, udivsi3_context, modsi3_context,
                    divsi3_context, inert_spin_context, double_context, function_thunk_context,
                    umodsi3_context, ashldi3_context, float_context, acyclic_state_budget,
                    ignored_leaf_alias_proof, signed_quotient_profile, stack_pointer_compare_profile,
                    signed_runtime_context)):
            raise ValueError('zero-aware remainder requires its isolated inventory context')
        runtime_bindings = remainder_inventory.prepare(
            data, address, validated_calls or {}, remainder_inventory_context)
        modsi3_context = (remainder_inventory_context[0], remainder_inventory_context[1],
                         runtime_bindings if remainder_ordinary_inventory_context is not None or
                         remainder_shift_inventory_context is not None or
                         remainder_framed_shift_inventory_context is not None or
                         remainder_byte_range_inventory_context is not None or
                         bounded_stack_output_inventory_context is not None or
                         zero_aware_mixed_inventory_context is not None or
                         zero_aware_unsigned_quotient_inventory_context is not None else
                         remainder_inventory_context[3])
    if signed_runtime_context is not None:
        if not thumb or buffer_proof is not None or call_resolver is not None or preloaded_switch or \
                allow_switch_constants or allow_switch_scalar_frame or any(value is not None for value in (
                    switch_relocations, switch_data_relocations, udivsi3_context, modsi3_context,
                    divsi3_context, inert_spin_context, double_context, function_thunk_context,
                    umodsi3_context, ashldi3_context, float_context, acyclic_state_budget,
                    ignored_leaf_alias_proof, signed_quotient_profile, stack_pointer_compare_profile)):
            raise ValueError('signed divmod requires its isolated canonical Thumb context')
        div_bindings, mod_bindings = signed_divmod.prepare(
            data, address, validated_calls or {}, signed_runtime_context)
        divsi3_context = (signed_runtime_context[0], signed_runtime_context[1], div_bindings, {})
        modsi3_context = (signed_runtime_context[0], signed_runtime_context[1], mod_bindings)
    if stack_pointer_compare_profile is not None:
        if type(stack_pointer_compare_profile) is not str or \
                stack_pointer_compare_profile != sp_compare.SELECTOR or not thumb or \
                buffer_proof is not None or call_resolver is not None or preloaded_switch or \
                allow_switch_constants or allow_switch_scalar_frame or any(context is not None for context in (
                    switch_relocations, switch_data_relocations, udivsi3_context, modsi3_context,
                    divsi3_context, inert_spin_context, double_context, function_thunk_context,
                    umodsi3_context, ashldi3_context, float_context, acyclic_state_budget,
                    ignored_leaf_alias_proof, signed_quotient_profile)):
            raise ValueError('SP comparison requires its isolated inventory-only Thumb selector')
        if any(target in RUNTIME_HELPERS.values() or function_thunk.reserved(target) or
               is_udivsi3_address(target) or modsi3.reserved(target) or divsi3.reserved(target) or
               umodsi3.reserved(target) or ashldi3.reserved(target) or software_double.reserved(target) or
               software_float.reserved(target) for target in (validated_calls or {}).values()):
            raise ValueError('SP comparison inventory excludes runtime and thunk calls')
    divsi3.schema(signed_quotient_profile)
    if signed_quotient_profile is not None and (
            not thumb or divsi3_context is None or buffer_proof is not None or
            call_resolver is not None or preloaded_switch or allow_switch_constants or
            allow_switch_scalar_frame or acyclic_state_budget is not None or
            ignored_leaf_alias_proof is not None or any(context is not None for context in (
                None if division_switches.POLICY.enabled else switch_relocations,
                switch_data_relocations, udivsi3_context, modsi3_context,
                inert_spin_context, double_context, function_thunk_context, umodsi3_context,
                ashldi3_context, float_context))):
        raise ValueError("framed signed quotient requires its isolated canonical Thumb context")
    if ignored_leaf_alias_proof is not None:
        from ignored_leaf_alias_profile import IgnoredLeafAliasProof
        if type(ignored_leaf_alias_proof) is not IgnoredLeafAliasProof or \
                acyclic_state_budget is None or ignored_leaf_alias_proof.caller != address or \
                ignored_leaf_alias_proof.size != len(data) or \
                ignored_leaf_alias_proof.calls != dict(validated_calls or {}):
            raise ValueError("ignored leaf aliases require their isolated exact acyclic caller context")
    if acyclic_state_budget is not None:
        if type(acyclic_state_budget) is not int or not 1 <= acyclic_state_budget <= 4096:
            raise ValueError("acyclic path-state budget must be an integer in 1..4096")
        if not thumb or buffer_proof is not None or call_resolver is not None or any(
                context is not None for context in (switch_relocations, switch_data_relocations,
                    udivsi3_context, modsi3_context, divsi3_context, inert_spin_context,
                    double_context, function_thunk_context, umodsi3_context,
                    ashldi3_context, float_context)) or preloaded_switch or \
                allow_switch_constants or allow_switch_scalar_frame:
            raise ValueError("acyclic path states require an ordinary isolated Thumb CFG")
    from switch_constants_profile import check_opt_in, layout as constants_layout, ONE_FRAME_POLICY
    if switch_constants_policy is not None and (switch_constants_policy is not ONE_FRAME_POLICY or
            not allow_switch_constants or not allow_switch_scalar_frame):
        raise ValueError("one-constant switch requires its explicit isolated scalar-frame policy")
    check_opt_in(allow_switch_constants, switch_relocations, buffer_proof, call_resolver,
                 switch_data_relocations, udivsi3_context, preloaded_switch, modsi3_context,
                 divsi3_context, inert_spin_context, double_context, function_thunk_context,
                 umodsi3_context, ashldi3_context, float_context)
    if allow_switch_constants and not thumb:
        raise ValueError("switch constants require Thumb mode")
    if type(allow_switch_scalar_frame) is not bool or \
            allow_switch_scalar_frame and not (allow_switch_constants and thumb):
        raise ValueError("scalar switch frames require explicit Boolean two-constant Thumb policy")
    exact_alias_budget = (buffer_proof.exact_alias_state_budget
                          if buffer_proof is not None else None)
    if exact_alias_budget is not None:
        if type(exact_alias_budget) is not int or not 1 <= exact_alias_budget <= 4096 or \
                not thumb or acyclic_state_budget is not None or not buffer_proof.callee_frames or \
                any(context is not None for context in (switch_relocations, switch_data_relocations,
                    udivsi3_context, modsi3_context, divsi3_context, inert_spin_context,
                    double_context, function_thunk_context, umodsi3_context, ashldi3_context,
                    float_context)) or preloaded_switch or allow_switch_constants or allow_switch_scalar_frame:
            raise ValueError("exact alias frame states require their isolated bounded Thumb buffer context")
    decoder = Cs(CS_ARCH_ARM, CS_MODE_THUMB if thumb else CS_MODE_ARM)
    decoder.detail = True
    switch = None
    reserved = set()
    division_constants = None
    signed_numeric = False
    if float_context is not None:
        if not thumb or buffer_proof is not None or call_resolver is not None or \
                switch_relocations is not None or switch_data_relocations is not None or \
                udivsi3_context is not None or modsi3_context is not None or divsi3_context is not None or \
                umodsi3_context is not None or ashldi3_context is not None or inert_spin_context is not None or \
                double_context is not None or function_thunk_context is not None or preloaded_switch:
            raise ValueError("software float requires an isolated ordinary direct-call context")
        software_float.verify_context(data, address, validated_calls or {}, float_context)
        if any(target in RUNTIME_HELPERS.values() or is_udivsi3_address(target) or
               modsi3.reserved(target) or divsi3.reserved(target) or umodsi3.reserved(target) or
               ashldi3.reserved(target) or software_double.reserved(target) and not
               software_double.shared_float_call(float_context[3].get(site), target)
               for site, target in (validated_calls or {}).items()):
            raise ValueError("software float excludes other runtimes and thunks")
    if ashldi3_context is not None:
        if not thumb or buffer_proof is not None or call_resolver is not None or \
                switch_relocations is not None or switch_data_relocations is not None or \
                udivsi3_context is not None or modsi3_context is not None or divsi3_context is not None or \
                umodsi3_context is not None or inert_spin_context is not None or double_context is not None or \
                function_thunk_context is not None or preloaded_switch:
            raise ValueError("ashldi3 requires an isolated ordinary direct-call context")
        if type(ashldi3_context) is not tuple or len(ashldi3_context) != 4:
            raise ValueError("shift requires an isolated canonical runtime context")
        shift = ashldi3.for_bindings(ashldi3_context[3])
        shift.verify_context(data, address, validated_calls or {}, ashldi3_context)
        if any(target in RUNTIME_HELPERS.values() or is_udivsi3_address(target) or
               modsi3.reserved(target) or divsi3.reserved(target) or umodsi3.reserved(target) or
               (software_double.reserved(target) or software_float.reserved(target)) and
               target != shift.ADDRESS
               for target in (validated_calls or {}).values()):
            raise ValueError("ashldi3 excludes other runtimes and thunks")
    if umodsi3_context is not None:
        if not thumb or buffer_proof is not None or call_resolver is not None or \
                switch_relocations is not None or switch_data_relocations is not None or \
                udivsi3_context is not None or modsi3_context is not None or divsi3_context is not None or \
                inert_spin_context is not None or double_context is not None or \
                function_thunk_context is not None or preloaded_switch:
            raise ValueError("unsigned remainder requires an isolated ordinary direct-call context")
        umodsi3.verify_context(data, address, validated_calls or {}, umodsi3_context)
        if any(target in RUNTIME_HELPERS.values() or is_udivsi3_address(target) or
               modsi3.reserved(target) or divsi3.reserved(target) or ashldi3.reserved(target) or software_double.reserved(target) or software_float.reserved(target)
               for target in (validated_calls or {}).values()):
            raise ValueError("unsigned remainder excludes other runtimes and thunks")
    if function_thunk_context is not None:
        if type(function_thunk_context) is not dict or set(function_thunk_context) not in (set(), {'pool_switch'},
                {'interposed_words'}, {'pool_switch', 'interposed_words'}) or not thumb or \
                buffer_proof is not None or call_resolver is not None or switch_relocations is not None or \
                switch_data_relocations is not None or udivsi3_context is not None or modsi3_context is not None or \
                divsi3_context is not None or inert_spin_context is not None or double_context is not None or preloaded_switch:
            raise ValueError("function thunks require an isolated ordinary caller context")
        function_thunk.verify_pool_calls(validated_calls or {}, function_thunk.context_words(function_thunk_context))
        if not any(target in function_thunk.ALIASES.values() for target in (validated_calls or {}).values()) or \
                any(is_udivsi3_address(target) or modsi3.reserved(target) or divsi3.reserved(target) or
                    ashldi3.reserved(target) or software_double.reserved(target) or software_float.reserved(target) or function_thunk.reserved(target) and
                    target not in function_thunk.ALIASES.values() for target in (validated_calls or {}).values()):
            raise ValueError("function thunks require supported canonical calls without other runtimes")
    if double_context is not None:
        if not thumb or buffer_proof is not None or call_resolver is not None or \
                switch_data_relocations is not None or udivsi3_context is not None or modsi3_context is not None or \
                divsi3_context is not None or preloaded_switch:
            raise ValueError("software double requires an isolated direct-call context")
        remainder_bindings = software_double.verify_context(data, address, validated_calls or {}, double_context)
        if any(target in RUNTIME_HELPERS.values() or is_udivsi3_address(target) or
               (modsi3.reserved(target) and target != modsi3.ADDRESS) or
               (divsi3.reserved(target) and target != software_double.DIVISION_OPERATION["__divsi3"])
               for target in (validated_calls or {}).values()):
            raise ValueError("software double excludes other runtimes and call thunks")
        if remainder_bindings and not software_double.target_remainder_context(double_context):
            modsi3_context = (double_context[0], double_context[1], remainder_bindings)
    if inert_spin_context is not None:
        # {"tails": []} additionally admits straight-line terminal tails before a self-branch;
        # {"tails": [], "loop": None} also admits a function without a return that ends in one call loop.
        if type(inert_spin_context) is not dict or \
                inert_spin_context not in ({}, {"tails": []}, {"tails": [], "loop": None}) or not thumb or \
                buffer_proof is not None or call_resolver is not None or switch_relocations is not None or \
                switch_data_relocations is not None or udivsi3_context is not None or \
                modsi3_context is not None or divsi3_context is not None or preloaded_switch:
            raise ValueError("inert spins require a fresh isolated Thumb direct-call context")
        # A wide runtime composes with spins only as the software-double context's own canonical
        # __muldi3/__divdi3 binding at that site (software_double.spin_wide_call); 08142280 is not
        # reserved, so name both wide entries.
        if any(target in RUNTIME_HELPERS.values() or is_udivsi3_address(target) or
               modsi3.reserved(target) or divsi3.reserved(target) or ashldi3.reserved(target) or
               double_context is not None and target in software_double.WIDE_OPERATIONS.values() and
               not software_double.spin_wide_call(double_context, site, target) or
               (software_double.reserved(target) or software_float.reserved(target)) and not
               (double_context is not None and (target in software_double.OPERATIONS.values() or
                                                software_double.spin_wide_call(double_context, site, target)))
               for site, target in (validated_calls or {}).items()):
            raise ValueError("inert spins exclude unproved arithmetic runtimes and call thunks")
    if divsi3_context is not None:
        if not thumb or buffer_proof is not None or call_resolver is not None or \
                switch_relocations is not None and not (division_switches.POLICY.enabled and signed_runtime_context is None) or \
                switch_data_relocations is not None or \
                udivsi3_context is not None or modsi3_context is not None and signed_runtime_context is None or preloaded_switch:
            raise ValueError("signed quotient requires an isolated direct-call profile")
        divsi3.verify_context(data, address, validated_calls or {}, divsi3_context)
        if any(target in RUNTIME_HELPERS.values() or is_udivsi3_address(target) or
               modsi3.reserved(target) and not (signed_runtime_context is not None and target == modsi3.ADDRESS)
               for target in (validated_calls or {}).values()):
            raise ValueError("signed quotient excludes other runtimes and thunks")
    if modsi3_context is not None:
        if not thumb or buffer_proof is not None or call_resolver is not None or \
                switch_relocations is not None and double_context is None or switch_data_relocations is not None or \
                udivsi3_context is not None or preloaded_switch:
            raise ValueError("signed remainder requires an isolated direct-call profile")
        signed_numeric = modsi3.verify_context(data, address, validated_calls or {}, modsi3_context)
        if any(target in RUNTIME_HELPERS.values() or is_udivsi3_address(target) and not (
                zero_aware_unsigned_quotient_inventory_context is not None and
                target == UDIVSI3_ADDRESS)
               for target in (validated_calls or {}).values()):
            raise ValueError("signed remainder excludes other runtimes and thunks")
    if bounded_stack_output_inventory_context is not None:
        from bounded_stack_output_profile import BoundedOutputProof
        bounded_output_proof = BoundedOutputProof(*bounded_stack_output_inventory_context[:3],
            bounded_stack_output_inventory_context[6])
    if type(preloaded_switch) is not bool:
        raise ValueError("preloaded-switch CFG opt-in must be Boolean")
    if preloaded_switch and (not thumb or validated_calls or buffer_proof is not None or
                             call_resolver is not None or udivsi3_context is not None or
                             switch_relocations is None or switch_data_relocations is None):
        raise ValueError("preloaded switches require isolated leaf and object evidence")
    if udivsi3_context is not None:
        if not isinstance(udivsi3_context, tuple) or len(udivsi3_context) != 3 or \
                not isinstance(udivsi3_context[2], dict) or udivsi3_context[2] or \
                not thumb or buffer_proof is not None or call_resolver is not None or \
                switch_relocations is not None or switch_data_relocations is not None:
            raise ValueError("division verification requires an isolated fresh ROM context")
        verify_udivsi3_identity(udivsi3_context[0], udivsi3_context[1])
        division_constants = udivsi3_context[2]
    if switch_data_relocations is not None and switch_relocations is None:
        raise ValueError("switch-data requires a verified local switch")
    root_buffer_switch = False
    owner_switch = False
    cursor = None
    # The owner switch's own far default arm (owner_switch_buffer_profile.far_default).
    owner_switch_branches = {}
    # The owner switch's far jumps (owner_switch_buffer_profile.far_jumps), authenticated from its graph.
    owner_switch_far_jumps = {}
    # A several-table owner switch: every table's layout and {transfer: successors}.
    switch_layouts, owner_switch_transfers = None, {}
    if switch_relocations is not None:
        from named_data_buffer_profile import root_switch_context
        from owner_switch_buffer_profile import context as owner_switch_context
        owner_switch = owner_switch_context(buffer_proof, data, address, validated_calls,
                                            switch_relocations, switch_data_relocations)
        if owner_switch:
            cursor = buffer_proof.owner_switch.cursor
            owner_switch_branches = dict(buffer_proof.owner_switch.branches)
            owner_switch_far_jumps = dict(buffer_proof.owner_switch.far_jumps)
        root_buffer_switch = owner_switch or root_switch_context(buffer_proof, data, address,
            validated_calls, switch_relocations, switch_data_relocations)
        if not thumb or buffer_proof is not None and not root_buffer_switch or call_resolver is not None:
            raise ValueError("switch evidence cannot combine frame or buffer proof profiles")
        if allow_switch_constants:
            switch = (constants_layout(data, address, switch_relocations, switch_constants_policy)
                      if switch_constants_policy is not None else
                      constants_layout(data, address, switch_relocations))
            reserved.update(range(address + switch["dispatch"] + 10,
                                  address + switch["literal"]))
        elif owner_switch and "tables" in buffer_proof.owner_switch.record:
            # Several tables (owner_switch_buffer_profile.TABLES): each re-derived from its own words;
            # its pool bytes stay data and every transfer takes only its own table's targets.
            switch_layouts, owner_switch_transfers, pools = owner_switch_buffer.walk_tables(
                buffer_proof.owner_switch, data, address, switch_relocations)
            switch = switch_layouts[0]
            reserved.update(pools)
        elif owner_switch and pool_table_rule.marked(buffer_proof.owner_switch.record["switch"]):
            # The owner switch's table behind its own literal pool (interposed_pool_switch):
            # the alignment and pool words stay data; the typed-data proof binds each read word.
            switch = switch_layout(data, address, switch_relocations, None, interposed_pool=True)
            if any(buffer_proof.owner_switch.record["switch"].get(key) != value for key, value in switch.items()):
                raise ValueError("owner switch pool layout differs from its authenticated owner")
            reserved.update(range(address + switch["dispatch"] + 10,
                                  address + switch["literal"]))
        elif switch_interposed_pool:
            switch = switch_layout(data, address, switch_relocations, switch_data_relocations,
                                   interposed_pool=True)
            # Alignment and every interposed word stay data; each word must
            # still be bound by the caller as a reached literal.
            reserved.update(range(address + switch["dispatch"] + 10,
                                  address + switch["literal"]))
        else:
            layout = preloaded_switch_layout if preloaded_switch else switch_layout
            switch = (layout(data, address, switch_relocations, switch_data_relocations)
                      if preloaded_switch else
                      layout(data, address, switch_relocations, switch_data_relocations,
                             allow_backward_cases=backward_switch_cases))
        reserved.update({address + position
                    for offset in (*switch_relocations, *(switch_data_relocations or {}))
                    for position in range(offset, offset + 4)})
    if function_thunk_context is not None and set(function_thunk_context) <= {'interposed_words'}:
        # This is already an explicit canonical-thunk profile. Discover only the
        # selected finite pool shape (five, zero or dispatch-identified words);
        # failure grants no indirect-jump edge.
        from thunk_pool_switch import discover as pool_discover
        try:
            pool_relocations = pool_discover(data, address, list(decoder.disasm(data, address)),
                interposed_words=function_thunk.context_words(function_thunk_context))
        except ValueError:
            if function_thunk.is_versioned(function_thunk.context_words(function_thunk_context)):
                raise
        else:
            words = function_thunk.context_words(function_thunk_context)
            function_thunk_context = {'pool_switch': pool_relocations,
                **({'interposed_words': words} if function_thunk.is_versioned(words) else {})}
    if function_thunk_context is not None and 'pool_switch' in function_thunk_context:
        from thunk_pool_switch import layout as pool_layout
        switch_relocations = function_thunk_context['pool_switch']
        switch = pool_layout(data, address, switch_relocations,
            interposed_words=function_thunk.context_words(function_thunk_context))
        reserved.update(range(address + switch['dispatch'] + 10,
                              address + switch['literal']))
        reserved.update(address + offset + byte for offset in switch_relocations for byte in range(4))
    end = address + len(data)
    alignment = 2 if thumb else 4
    states = {address: (frozenset({ARM_REG_LR}), (), (), call_via.check_entry(buffer_proof, entry_constants), (), ())}
    stack_arguments = buffer_proof is not None and buffer_proof.stack_arguments
    # The call-free R12 exit join retry's re-run of the plain walk, modulo R12 (r12_exit_join_profile):
    # R12's exits at the record's joins and its #588 return check, nothing else.
    r12_modulo = getattr(buffer_proof, "r12_modulo", None)
    if r12_modulo is not None and (type(r12_modulo) is not r12_join.Modulo or type(buffer_proof) is not BufferCallProof
                                   or stack_arguments or thumb is not True):
        raise ValueError("the plain walk modulo r12 is only the default path's plain Thumb walk")
    # Variable stack indices are deferred only in the owner a selector's policy names.
    bounded_index = buffer_proof.index_policy if buffer_proof is not None and thumb and \
        buffer_proof.index_policy is not None and buffer_proof.index_policy.applies(address, data) else None
    if forwarded_reserved and bounded_index is not None:
        # A deferred variable index has no extent here to check against the reserved words.
        raise ValueError("a variable stack index in the forwarder excludes reserved forwarded words")
    reserved_context = {"forwarded_reserved": forwarded_reserved} if forwarded_reserved else {}
    from named_data_buffer_profile import (GuardedAliasBufferProof,
        ConditionalThunkSelectiveScratchBufferProof)
    from nested_formal_output_buffer_profile import NestedSelectiveOutputBufferProof
    from known_list_query_continuation_profile import KnownListQueryContinuationProof
    from nested_known_query_profile import NestedKnownQueryProof
    guarded_live_aliases = type(buffer_proof) in (GuardedAliasBufferProof,
        ConditionalThunkSelectiveScratchBufferProof, KnownListQueryContinuationProof, NestedKnownQueryProof,
        NestedSelectiveOutputBufferProof)
    caller_clobbered = CALLER_CLOBBERED
    pending = [address]
    path_states = None
    state_budget = acyclic_state_budget if acyclic_state_budget is not None else exact_alias_budget
    if finite_small_copy_context is not None:
        from finite_small_local_copy_profile import MAX_STATES
        state_budget = MAX_STATES
    if state_budget is not None:
        path_states = {address: {states[address]}}
        pending = [(address, states[address])]
        path_state_count = 1
    instructions = {}
    owners = {}
    edges = {}
    returns = set()
    literals = set()
    calls = dict(validated_calls or {})
    seen_calls = set()
    local_branches = {}
    far_jumps = set()
    literal_adjustments = set()
    frame_allocations = set()
    shifted_releases = set()
    shifted_stack_constants = set()
    literal_stack_constants = set()
    if cursor is not None and path_states is not None:
        raise ValueError("owner cursor requires the ordinary joined frame walk")
    # Refused cursor loop heads are replayed pass by pass, keyed (instruction, pass).
    cursor_loops = None
    if path_states is None and counted_cursor.applies(thumb, buffer_proof, bounded_index):
        cursor_loops = counted_cursor.CursorLoops(loop_replay_transfer, loop_replay_condition,
                                                  buffer_proof.callee_clobbers, address, instructions, edges)
    # Disagreeing forward joins of a stack-argument walk are kept apart once they would refuse.  A walk
    # with a variable stack-index policy keeps the join: the policy records deferred accesses per
    # instruction and analyses the CFG itself, and was never shown sound over split states.
    split_joins = split_join.SplitJoins(buffer_proof, address) if (
        split_join.POLICY.enabled and thumb and stack_arguments and path_states is None and cursor is None and
        bounded_index is None and type(buffer_proof) in (BufferCallProof, FunctionBufferCallProof)) else None
    # A pointer-bearing local word that disagrees at a join is kept as conflicted, and every
    # observation of it refuses (conflicted_word_profile); None keeps the join refusal.
    conflicted_joins = conflicted.Joins(buffer_proof, address) if conflicted.applies(
        buffer_proof, thumb, stack_arguments, path_states, cursor, bounded_index,
        buffer_proof is not None and buffer_proof.word_provenance) else None
    # A released word that disagrees at a join that nothing else takes is kept with no value
    # (conflicted_word_profile); None keeps the join refusal.
    released_joins = conflicted.Joins(buffer_proof, address) if conflicted.released_applies(
        buffer_proof, thumb, stack_arguments, path_states, cursor,
        buffer_proof is not None and buffer_proof.word_provenance) else None
    while pending:
        iteration = 0
        if path_states is None:
            state_key = pending.pop()
            current, iteration = state_key if isinstance(state_key, tuple) else (state_key, 0)
            incoming_state = states[state_key]
        else:
            current, incoming_state = pending.pop()
        revisit = current in edges
        if current % alignment or not address <= current < end:
            raise ValueError("function has no verified return: non-leaf control flow leaves the symbol")
        if current not in instructions:
            instruction = next(decoder.disasm(data[current - address:current - address + 4],
                                             current, count=1), None)
            if instruction is None or current + instruction.size > end:
                raise ValueError("invalid or truncated reachable instruction")
            for position in range(current, current + instruction.size):
                if position in reserved:
                    raise ValueError("reachable code overlaps the switch pointer or table")
                if position in owners:
                    raise ValueError("control flow enters the middle of an instruction")
                owners[position] = current
            instructions[current] = instruction
        instruction = instructions[current]
        # svc and blx are skipped here only to keep their established messages. Both are
        # still refused below without exception: CS_GRP_INT by the unconditional "non-leaf
        # calls and interrupts" raise, and blx (always CS_GRP_CALL) by that same raise, by
        # the BL validation ("call is not a validated external direct Thumb BL", which
        # requires ARM_INS_BL) or by local_long_branch_profile.target for a local target.
        if thumb and CS_GRP_INT not in instruction.groups and instruction.mnemonic != "blx" and \
                not armv4t.instruction(instruction):
            raise ValueError("reachable Thumb instruction is not an ARMv4T encoding or a BL pair")
        return_registers = set(incoming_state[0])
        stack = list(incoming_state[1])
        aliases = dict(incoming_state[2])
        constants = dict(incoming_state[3])
        pointer_slots = dict(incoming_state[4])
        words = dict(incoming_state[5])
        if buffer_proof is not None:
            # released_scratch_profile rule 3: a released callee frame address is never used.
            released_scratch.step(buffer_proof, address, current, instruction, aliases,
                                  CS_GRP_CALL in instruction.groups)
        if cursor is not None and current == cursor.store:
            cursor.check_store(iteration, aliases, stack, constants, pointer_slots, return_registers)
        word_mode = buffer_proof is not None and buffer_proof.word_provenance
        formed = reloaded = ()              # (register, source) of an address made from SP or from another one;
                                            # registers loaded with a certain one (certain_address)
        certain = lambda register: certain_address.certain(buffer_proof, dict(incoming_state[3]),
                                                           dict(incoming_state[2]), register)
        if bounded_index is not None and (pointer_slots and not bounded_index.hold(pointer_slots) or words or any(
                saved_return and not saved_slot for saved_return, saved_slot, _ in stack)):
            raise ValueError(RETURN_WORD_INDEX)
        call_alternatives = None
        operands = instruction.operands
        registers = tuple(operand.reg for operand in operands if operand.type == ARM_OP_REG)
        unconditional = instruction.cc in (ARM_CC_AL, ARM_CC_INVALID)
        stack_operation = instruction.mnemonic in ("push", "pop")
        adjustment = thumb_stack_adjustment(instruction) if thumb else None
        if thumb and adjustment is None:
            adjustment = thumb_literal_stack_adjustment(instruction, data, address)
            if adjustment is not None:
                literal_adjustments.add(current)
            else:
                adjustment = thumb_shifted_stack_release(instruction, data, address)
                if adjustment is not None:
                    shifted_releases.add(current)
        if scalar_switch_frame:
            if instruction.mnemonic.startswith(("ldm", "stm")):
                if switch_constants_policy is ONE_FRAME_POLICY:
                    from switch_constants_profile import verify_external_single_stm
                    verify_external_single_stm(instruction, aliases, return_registers)
                else:
                    raise ValueError("scalar switch frames exclude block transfers")
            if not stack_operation and adjustment is None and ARM_REG_SP in registers:
                raise ValueError("scalar switch frames exclude stack-address materialization")
        calling = CS_GRP_CALL in instruction.groups
        # The outgoing-argument switch frame proof carries its pending words
        # across these edges and refuses an LR read after one; the restoring
        # frame proof below re-proves every edge.
        local_branch = (calling and (menu_list_frame is not None and current in menu_list_frame.BRANCHES or
                                     current in owner_switch_branches or
                                     double_context is not None or switch_outgoing_stack is not None or
                                     addressed_signed_runtime.local_branches(addressed_signed_runtime_context)) and
                        len(operands) == 1 and operands[0].type == ARM_OP_IMM and
                        address <= operands[0].imm < end)
        if not local_branch and calling and (far_jump_walk or current in owner_switch_far_jumps) and \
                far_jump.target(instruction, address, end, calls) is not None:
            if owner_switch_far_jumps and \
                    far_jump.target(instruction, address, end, calls) != owner_switch_far_jumps.get(current):
                raise ValueError("owner switch far jump differs from its authenticated owner graph")
            far_jumps.add(current)
            far_jump.mark(instruction)
            local_branch = True
        if local_branch:
            from local_long_branch_profile import target as local_target
            local_branches[current] = local_target(instruction, address, end)
            if current in owner_switch_branches and local_branches[current] != owner_switch_branches[current]:
                raise ValueError("owner switch far default differs from its authenticated owner graph")
            calling = False
        if conflicted_joins is not None and calling and conflicted.held(pointer_slots):
            raise ValueError(conflicted.CALL)
        if CS_GRP_INT in instruction.groups or calling and not (calls or call_resolver):
            raise ValueError("non-leaf calls and interrupts require linked CFG verification")
        if calling:
            if not thumb or not unconditional or instruction.id != ARM_INS_BL or \
                    instruction.size != 4 or len(operands) != 1 or operands[0].type != ARM_OP_IMM or \
                    address <= operands[0].imm < end and not (
                        entry_recursive_calls is not None and operands[0].imm == address and
                        dict(entry_recursive_calls.calls).get(current) == address) and not (
                        self_calls is not None and operands[0].imm == address and
                        current in self_calls and (call_resolver is not None or
                                                   calls.get(current) == address)):
                raise ValueError("call is not a validated external direct Thumb BL")
            target = operands[0].imm
            summarized = runtime_summaries is not None and runtime_summaries.covers(target)
            if not summarized and target in remainder_leaf.ENTRY_NAMES and buffer_proof is not None and \
                    buffer_proof.active:
                # A walked callee divides: the plain walk refuses below, and main may go on in the leaf
                # retry's open mode (signed_remainder_leaf_profile.CALLEE_SITES).
                remainder_leaf.note_refused(address, current)
            if summarized:
                if bounded_output_proof is not None or division_constants is not None or \
                        ignored_leaf_alias_proof is not None or buffer_proof.runtime_summaries is not runtime_summaries:
                    raise ValueError("runtime summary call reached a foreign alias or division context")
                runtime_summaries.observe(current, target)
            if not summarized and software_float.reserved(target) and not (
                    double_context is not None and
                    software_double.shared_float_call(double_context[3].get(current), target) or
                    double_context is not None and
                    software_double.wide_call(double_context[3].get(current), target) or
                    ashldi3_context is not None and
                    target == ashldi3.for_bindings(ashldi3_context[3]).ADDRESS):
                if float_context is None or current not in float_context[3] or \
                        software_float.OPERATIONS.get(float_context[3][current]) != target:
                    raise ValueError("software float requires its canonical runtime proof")
            if not summarized and ashldi3.reserved(target):
                if ashldi3_context is None or target != ashldi3.ADDRESS or current not in ashldi3_context[3]:
                    raise ValueError("ashldi3 requires its canonical target-machine proof")
            if not summarized and umodsi3.reserved(target) and not addressed_signed_runtime.binds_unsigned(
                    addressed_signed_runtime_context, current, target):
                if umodsi3_context is None or target != umodsi3.ADDRESS or \
                        current not in umodsi3_context[2]:
                    raise ValueError("unsigned remainder requires its canonical constant-divisor proof")
            if not summarized and software_double.reserved(target) and not (
                    float_context is not None and
                    software_double.shared_float_call(float_context[3].get(current), target) or
                    ashldi3_context is not None and
                    target == ashldi3.for_bindings(ashldi3_context[3]).ADDRESS):
                if double_context is None or current not in double_context[3] or \
                        software_double.call_target(double_context[3][current], address, current) != target:
                    raise ValueError("software double requires its canonical runtime proof")
            if not summarized and divsi3.reserved(target) and target != 0x0814274C and not (
                    addressed_signed_runtime_context is not None and
                    addressed_signed_runtime_context[3].get(current) == 'func_081426B8' and
                    target == divsi3.ADDRESS or
                    double_context is not None and
                    software_double.shared_division_call(double_context[3].get(current), target) or
                    zero_aware_mixed_inventory_context is not None and target == divsi3.ADDRESS and
                    zero_aware_mixed_inventory_context[3].get(current) == '__divsi3'):
                if divsi3_context is None or target != divsi3.ADDRESS or current not in divsi3_context[2]:
                    raise ValueError("signed quotient requires its canonical positive-constant proof")
            if not summarized and modsi3.reserved(target) and target != 0x0814274C and not (
                    addressed_signed_runtime_context is not None and
                    addressed_signed_runtime_context[3].get(current) == modsi3.ADDRESSED_NAME and
                    target == modsi3.ADDRESS or
                    double_context is not None and software_double.target_remainder_context(double_context) and
                    target == modsi3.ADDRESS and double_context[3].get(current) == "__modsi3"):
                if modsi3_context is None:
                    if target == modsi3.ADDRESS:
                        raise modsi3.AddressedRemainderRequired(
                            "signed remainder requires numeric proof or fresh addressed-call provenance")
                    raise ValueError("signed remainder interior targets are unsupported")
                if target != modsi3.ADDRESS or current not in modsi3_context[2]:
                    raise ValueError("signed remainder call lacks a canonical binding")
            if not summarized and is_udivsi3_address(target):
                if addressed_signed_runtime.binds_unsigned(
                        addressed_signed_runtime_context, current, target):
                    pass  # prepare authenticated the exact conditional returning ABI entry.
                elif zero_aware_unsigned_quotient_inventory_context is not None and \
                        target == UDIVSI3_ADDRESS and \
                        zero_aware_unsigned_quotient_inventory_context[3].get(current) == '__udivsi3':
                    pass  # prepare proved the complete exact zero/nonzero native closure.
                else:
                    if division_constants is None or target != UDIVSI3_ADDRESS:
                        raise ValueError("division runtime requires its versioned nonzero-divisor proof")
                    divisor = constants.get(ARM_REG_R1)
                    if type(divisor) is not int or not 1 <= divisor <= 0xFFFFFFFF:
                        raise ValueError("division requires a CFG-proven nonzero constant in r1")
                    division_constants[current] = divisor
            elif division_constants is not None and target in RUNTIME_HELPERS.values():
                raise ValueError("division evidence excludes runtime call thunks")
            if call_resolver is not None:
                call_resolver(operands[0].imm)
                calls[current] = operands[0].imm
            elif calls.get(current) != operands[0].imm:
                raise ValueError("call is not a validated external direct Thumb BL")
            seen_calls.add(current)
        if instruction.id == ARM_INS_IT:  # defence in depth: the ARMv4T encoding check above refuses "it" first
            raise ValueError("unsupported conditional instruction block")
        if instruction.id == ARM_INS_ADR:
            raise ValueError("unsupported program-counter materialization")
        if stack_operation:
            if not unconditional or ARM_REG_SP in registers:
                raise ValueError("unsupported conditional or irregular stack operation")
            if instruction.mnemonic == "push":
                if ARM_REG_PC in registers:
                    raise ValueError("unsupported program-counter materialization")
                if any(register in aliases for register in registers):
                    raise ValueError("stack aliases cannot be pushed or spilled")
                stack[:0] = [(register in return_registers, True, False) for register in registers]
                for slot in range(len(registers)):
                    pointer_slots.pop(-4 * len(stack) + 4 * slot, None)
                if buffer_proof is not None and buffer_proof.default_forwarding:
                    forwarded_slots_profile.push(aliases, len(stack), len(stack) - len(registers))
            else:
                if len(registers) > len(stack):
                    raise FrameAccess("pop reads outside the saved stack frame")
                if any(-4 * len(stack) + 4 * slot in pointer_slots
                       for slot in range(len(registers))):
                    raise ValueError("pointer-bearing local words cannot be popped")
                certain_address.check_words((), (), [(slot, fact) for slot, fact in words.items()
                                                     if 0 <= slot + 4 * len(stack) < 4 * len(registers)])
                for register, saved_slot in zip(registers, stack):
                    aliases.pop(register, None)
                    constants.pop(register, None)
                    return_registers.discard(register)
                    if saved_slot[0]:
                        return_registers.add(register)
                del stack[:len(registers)]
        elif adjustment is not None:
            if not unconditional:
                raise ValueError("unsupported conditional stack-pointer adjustment")
            if adjustment < 0:
                if current in literal_adjustments and 4 * (len(stack) - adjustment) > 4096:
                    raise ValueError("literal stack allocation exceeds the bounded tracked frame")
                if buffer_proof is not None and buffer_proof.default_forwarding:
                    forwarded_slots_profile.sp_down(aliases)
                frame_allocations.add(current)
                stack[:0] = [(False, False, True)] * -adjustment
            elif adjustment > len(stack):
                raise FrameAccess("stack-pointer adjustment leaves the tracked frame")
            else:
                del stack[:adjustment]
        if word_mode and (stack_operation or adjustment is not None):
            buffer_proof.prune_words(words, stack)
        returning = unconditional and (
            (instruction.mnemonic == "bx" and len(registers) == 1 and
             registers[0] in return_registers) or
            (instruction.mnemonic == "pop" and ARM_REG_PC in return_registers) or
            (instruction.mnemonic == "mov" and registers == (ARM_REG_PC, ARM_REG_LR)
             and ARM_REG_LR in return_registers))
        if returning:
            if stack:
                raise ValueError("return does not balance the saved stack frame")
            if buffer_proof is not None and buffer_proof.default_forwarding:
                aliases = forwarded_slots_profile.at_return(aliases)
            # IP is ABI scratch, not a result register: its alias is tracked through calls and
            # later uses, and at a return r12_exit_scratch_profile decides it (below, after the
            # R0-R3 checks): refused at a walked callee's return, stated at the root's.
            if not stack_arguments:
                # Kit #538: these walks never looked; R0/R1 refuse, R2/R3 only under the premise.
                return_scratch_profile.check_return(aliases, ARM_REG_R0, current, return_scratch)
            if stack_arguments and aliases.keys() - {ARM_REG_R12}:
                from static_callback_r6_frame_profile import structural_return_aliases
                aliases = structural_return_aliases(buffer_proof, data, address, current, aliases)
                from descriptor_disjunctive_alias_profile import root_return_aliases
                aliases = root_return_aliases(buffer_proof, data, address, current, aliases)
                from direct_halfword_output_buffer_profile import root_return_aliases as direct_output_return_aliases
                aliases = direct_output_return_aliases(buffer_proof, data, address, current, aliases)
                from known_list_query_continuation_profile import root_return_aliases as query_return_aliases
                aliases = query_return_aliases(buffer_proof, data, address, current, aliases)
                from nested_known_query_profile import root_return_aliases as nested_query_return_aliases
                aliases = nested_query_return_aliases(buffer_proof, data, address, current, aliases)
                from named_data_buffer_profile import root_return_scratch_aliases
                aliases = root_return_scratch_aliases(buffer_proof, data, address, current, aliases)
                # The plain owner switch's R2/R3 exit scratch (owner_switch_buffer_profile).
                aliases = owner_switch_buffer.exit_scratch_aliases(buffer_proof, data, address, current, aliases)
                # A function-literal owner's R2/R3 exit scratch (function_literal_exit_scratch_profile).
                # Only the split-join walk keys states (a path-state walk binds no state_key and
                # keeps no join apart, so its returns are merged states).
                aliases = function_exit.aliases(buffer_proof, data, address, current, aliases,
                                                split_state=split_joins is not None and
                                                isinstance(state_key, split_join.Key))
                # An inspected callee's own released frame address in R2/R3 goes back to its
                # walked caller as a marker (released_scratch_profile); the root is unchanged.
                aliases = released_scratch.callee_return(buffer_proof, address, current, aliases)
                if aliases.keys() - {ARM_REG_R12}:
                    raise ValueError("local stack pointer escapes through a return register")
            import r12_exit_scratch_profile as r12_exit
            if r12_modulo is None or not r12_modulo.states(address, current, aliases):
                r12_exit.check(aliases, current, buffer_proof, stack_arguments)
            returns.add(current)
            successors = ()
        elif local_branch:
            # A compiler long jump updates LR but has no call ABI clobbers
            # or continuation edge. The complete restoring-frame proof below
            # must recover the entry return independently of this new LR.
            return_registers.discard(ARM_REG_LR)
            constants.pop(ARM_REG_LR, None)
            aliases.pop(ARM_REG_LR, None)
            successors = (local_branches[current],)
        elif calling:
            from named_data_buffer_profile import conditional_thunk_replay
            if conditional_thunk_replay(buffer_proof):
                buffer_proof.check_indirect_target(operands[0].imm, aliases,
                                                  return_registers, site=current)
            if function_thunk_context is not None and operands[0].imm in function_thunk.ALIASES.values():
                target_number = (operands[0].imm - function_thunk.START) // 4
                target_register = ARM_REG_R0 + target_number
                if target_register in aliases or target_register in return_registers:
                    raise ValueError("indirect target carries tracked stack or return provenance")
            returned_aliases = {}
            forward_inspected = False
            slot_targets = None      # this call's own closure-word targets (closure_slot_profile.capture_close)
            if bounded_output_proof is not None and (current in bounded_output_proof.output_calls or
                    pointer_slots or any(register in aliases for register in caller_clobbered)):
                returned_aliases = bounded_output_proof.check_call(operands[0].imm,aliases,stack,
                    pointer_slots,site=current,words=words)
            elif pointer_slots or words or word_mode and aliases or any(register in aliases for register in caller_clobbered) or _ordinary_call_replay(buffer_proof, operands[0].imm):
                if ignored_leaf_alias_proof is not None:
                    returned_aliases = ignored_leaf_alias_proof.check_call(
                        current, operands[0].imm, aliases, pointer_slots)
                elif buffer_proof is None:
                    raise ValueError("stack aliases cannot cross calls in caller-clobbered registers")
                else:
                    forwarding = buffer_proof.default_forwarding
                    # The owner switch's call-via provenance proof refuses code-derived arguments here.
                    owner_thunks.inspected(buffer_proof, current)
                    # Only the default forwarding proofs (plain BufferCallProof.check_call) take released words.
                    inherited = dict(released=forwarded_slots_profile.inherited(aliases, len(stack))) \
                        if forwarding else {}
                    if conflicted.unknown_released(inherited.get("released", {})):
                        # A released word of unknown value is never handed to a call (conflicted_word_profile).
                        raise ValueError(conflicted.RELEASED_CALL)
                    capture = closure.capture_open(buffer_proof, current)
                    try:
                        returned_aliases = buffer_proof.check_call(operands[0].imm, aliases, stack,
                                                                  pointer_slots, constants=constants,
                                                                  site=current, words=words, **inherited,
                                                                  **reserved_context)
                    finally:
                        slot_targets = closure.capture_close(buffer_proof, capture)
                    if forwarding:
                        returned_aliases = forwarded_slots_profile.import_released(
                            buffer_proof, aliases, returned_aliases, len(stack), current, inspected=True)
                        forward_inspected = True
                    call_alternatives = getattr(returned_aliases, 'alternatives', None)
                    if word_mode:
                        words = dict(returned_aliases.words)
            if buffer_proof is not None and buffer_proof.default_forwarding and not forward_inspected and \
                    forwarded_slots_profile.released(aliases):
                if pointer_slots or words or any(register in aliases for register in caller_clobbered):
                    # Inspected by another proof, which is not told the released words: no premise covers it.
                    raise ValueError("a call that passes stack pointers is not told the released forwarded words")
                # A call the walk does not inspect while released words exist: trusted (the premise).
                forwarded_slots_profile.trust(buffer_proof, address, current, operands[0].imm)
            if buffer_proof is not None or callee_watch is not None:
                # R4-R11 aliases are not passed to the callee walk; the callee must not use them (#350).
                # Without a buffer proof, ``callee_watch`` (a callee_saved_watch.Context) supplies the
                # ROM and mapping, so a report replay repeats the check its issuance made.
                import callee_saved_watch
                # A call-via call the buffer proof checked as its exact target is that target's call.
                checked_target = getattr(buffer_proof, "call_via_effective", {}).get(current, operands[0].imm)
                callee_saved_watch.core_check(buffer_proof if buffer_proof is not None else callee_watch,
                                              address, current, checked_target, aliases, constants,
                                              slot_targets=slot_targets)
            # The callee a release is keyed by (released_scratch_profile.call_key), named before the
            # call's clobbers drop the thunk register's value.  A resolved call is keyed by the target
            # it was walked as: call_key would name the same one from the same value, but the marker
            # must not depend on that.
            released_target = released_scratch.call_key(
                buffer_proof, getattr(buffer_proof, "call_via_effective", {}).get(current, operands[0].imm),
                constants, current) if buffer_proof is not None else operands[0].imm
            return_registers.difference_update(caller_clobbered)
            for register in caller_clobbered:
                constants.pop(register, None)
                aliases.pop(register, None)
            if buffer_proof is not None:
                buffer_proof.finish_call_constants(constants, returned_aliases,
                                                   site=current, target=operands[0].imm)
            aliases.update(returned_aliases)
            if buffer_proof is not None:
                # The callee whose walk recorded the release: a resolved call-via call's target.
                released_scratch.after_call(buffer_proof, released_target, aliases, core=True)
            if bounded_index is not None:
                # Frame words cannot see these aliases in their own values: they are told.
                bounded_index.note_returned(current, returned_aliases, call_alternatives)
            stack = [(saved_return and saved_slot, saved_slot, local_word)
                     for saved_return, saved_slot, local_word in stack]
            successors = (current + instruction.size,)
        elif instruction.id == ARM_INS_B:
            if len(operands) != 1 or operands[0].type != ARM_OP_IMM:
                raise ValueError("unsupported non-leaf branch operand")
            successors = (operands[0].imm,)
            if not unconditional:
                successors += (current + instruction.size,)
            if finite_small_copy_context is not None and current == finite_small_copy_context.latch:
                successors = finite_small_copy_context.successors(current, constants, aliases)
        elif current in owner_switch_transfers:
            successors = owner_switch_transfers[current]
        elif switch is not None and current == address + (
                switch["transfer"] if preloaded_switch else switch["dispatch"] + 8):
            successors = tuple(sorted({address + addend for offset, addend
                                       in switch_relocations.items() if offset != switch["literal"]}))
        elif buffer_proof is not None and buffer_proof.single_word_stores and \
                buffer_proof.apply_single_store(instruction, aliases, constants, stack, words,
                pointer_slots=pointer_slots, root_frame=address,
                context={'address':address, 'frame_base':-4*len(stack),
                    'protected':sorted(pointer_slots), 'return_registers':sorted(return_registers)}):
            return_registers.difference_update(instruction.regs_access()[1])
            formed = tuple((register, register) for register in instruction.regs_access()[1])   # the written-back base
            successors = (current + instruction.size,)
        else:
            if CS_GRP_JUMP in instruction.groups:
                raise ValueError("non-leaf indirect control flow requires linked CFG verification")
            if not stack_operation and adjustment is None:
                read, written = instruction.regs_access()
                assigned_return = None
                loaded_alias = None
                word_constant = None
                if word_mode:
                    loaded_alias, word_constant, _, _ = buffer_proof.word_memory(
                        instruction, aliases, constants, stack, words, -4*len(stack), frozenset(pointer_slots), root_frame=address)
                    if loaded_alias is not None and certain_address.through(buffer_proof, constants, aliases, instruction):
                        reloaded = (loaded_alias[0],)
                if ARM_REG_PC in written:
                    raise ValueError("unresolved program-counter write")
                if ARM_REG_SP in written:
                    raise ValueError("unsupported stack-pointer adjustment")
                alias_constants = constants
                if thumb:
                    shifted = thumb_shifted_stack_constant(instruction, data, address)
                    if shifted is not None:
                        shifted_stack_constants.add(current)
                        alias_constants = {**constants, shifted[0]: shifted[1]}
                    literal = thumb_literal_stack_constant(instruction, data, address)
                    if literal is not None:
                        literal_stack_constants.add(current)
                        alias_constants = {**constants, literal[0]: literal[1]}
                # The pair's load overwrites the register, so the address never becomes an alias.
                incoming_read = thumb_incoming_narrow_read(instruction, data, address, len(stack)) \
                    if incoming_narrow_reads and thumb else None
                if masked_argument_proof is not None:
                    incoming_read = masked_argument_proof.kind_read(instruction, len(stack))
                if resource_arguments is not None:
                    incoming_read = resource_arguments.read(instruction, len(stack))
                assignment = stack_alias_assignment(instruction, aliases, len(stack), alias_constants) \
                    if thumb and incoming_read is None else None
                deferred_derivation = False
                if ARM_REG_SP in registers and assignment is None and incoming_read is None:
                    if bounded_index is not None and bounded_index.defer_derivation(instruction, aliases):
                        deferred_derivation = True
                    elif stack_pointer_compare_profile is None:
                        raise ValueError("unsupported stack-address materialization")
                    else:
                        sp_compare.verify_instruction(instruction)
                if ARM_REG_PC in registers:
                    raise ValueError("unsupported program-counter materialization")
                allowed_aliases = {assignment[2]} if assignment is not None else set()
                stm = thumb_stack_alias_stm(instruction, aliases, len(stack)) if thumb else None
                if stm is not None:
                    base, offset, stored_registers = stm
                    if forwarded_reserved and reserved_overlap(forwarded_reserved, offset, 4 * len(stored_registers)):
                        raise reserved_reach(offset, 4 * len(stored_registers), "an own frame address STM")
                    if any(conflicted.is_conflicted(pointer_slots, offset + 4 * index)
                           for index in range(len(stored_registers))):
                        raise ValueError(conflicted.ALIAS_ACCESS)
                    for index, register in enumerate(stored_registers):
                        if guarded_live_aliases:
                            buffer_proof.access(offset + 4 * index, 4, stack)
                        if bounded_index is not None and register in return_registers and not certain(base):
                            raise ValueError(RETURN_WORD_INDEX)     # the word may carry it
                        stack_alias_store(stack, pointer_slots, aliases, return_registers,
                                          offset + 4 * index, 4, register, certain=certain(base))
                    allowed_aliases.add(base)
                    assignment = (base, offset + 4 * len(stored_registers), base)
                ldm = thumb_stack_alias_ldm(instruction, aliases, len(stack)) if thumb else None
                loaded_constant = None
                if ldm is not None:
                    base, offset, destination = ldm
                    if forwarded_reserved and reserved_overlap(forwarded_reserved, offset, 4):
                        raise reserved_reach(offset, 4, "an own frame address LDM")
                    if conflicted.is_conflicted(pointer_slots, offset):
                        raise ValueError(conflicted.ALIAS_ACCESS)
                    if guarded_live_aliases:
                        buffer_proof.access(offset, 4, stack)
                    slot = (offset + 4 * len(stack)) // 4
                    if word_mode and (offset in words or offset in pointer_slots):
                        buffer_proof.access(offset, 4, stack)
                        fact = words.get(offset)
                        if fact is None or offset in pointer_slots and \
                                fact != ('pointer', pointer_slots[offset]):
                            raise ValueError("descriptor LDM reload lacks an exact surviving word value")
                        kind, value = fact
                        if kind == 'pointer':
                            buffer_proof.validate_pointer_value(value, stack)
                            loaded_alias = (destination, value)
                            reloaded = (destination,) if certain(base) else ()
                        elif kind == 'constant':
                            loaded_constant = value if certain(base) else None
                        else:
                            raise ValueError("descriptor LDM reload has unsupported word provenance")
                    elif offset in pointer_slots:
                        loaded_alias = (destination, pointer_slots[offset])
                    if stack[slot][0] and certain(base):
                        assigned_return = destination
                    allowed_aliases.add(base)
                    assignment = (base, offset + 4, base)
                if thumb and unconditional and instruction.id == ARM_INS_CMP and \
                        instruction.size == 2 and not instruction.writeback and \
                        len(operands) == 2 and operands[0].type == ARM_OP_REG and \
                        operands[1].type == ARM_OP_IMM and operands[1].imm == 0 and \
                        all(not operand.shift.type and not operand.shift.value and
                            not operand.subtracted for operand in operands):
                    compared = operands[0].reg
                    if ARM_REG_R0 <= compared <= ARM_REG_R0 + 7 and compared in aliases and \
                            instruction.bytes == bytes((0, 0x28 + compared - ARM_REG_R0)) and \
                            set(read) == {compared} and set(written) == {ARM_REG_CPSR}:
                        offset = aliases[compared]
                        if -4 * len(stack) <= offset < 0 and \
                                stack[(offset + 4 * len(stack)) // 4][2]:
                            allowed_aliases.add(compared)
                for operand in operands:
                    if operand.type != ARM_OP_MEM:
                        continue
                    if operand.mem.index == ARM_REG_SP:
                        raise ValueError("unsupported stack-address materialization")
                    if operand.mem.index == ARM_REG_PC:
                        raise ValueError("unsupported program-counter materialization")
                    if operand.mem.base in aliases:
                        widths = {"ldr": 4, "str": 4, "ldrh": 2, "strh": 2,
                                  "ldrb": 1, "strb": 1, "ldrsh": 2, "ldrsb": 1}
                        width = widths.get(instruction.mnemonic)
                        if not thumb or not unconditional or instruction.size != 2 or \
                                width is None or len(operands) != 2 or len(registers) != 1 or \
                                operands[0].type != ARM_OP_REG:
                            raise ValueError("unsupported stack-alias memory access")
                        offset = aliases[operand.mem.base] + operand.mem.disp
                        if operand.mem.index:
                            if operand.mem.index not in constants:
                                if bounded_index is None or not bounded_index.defer_access(instruction):
                                    raise ValueError("stack-alias index is not a known constant")
                                # Bounds, alignment, initialisation and the recorded runtime
                                # premise are proved by the stack-index analysis after the CFG.
                                # The access names no slot, so it skips the per-slot facts below:
                                # the loop head refuses pointer-bearing and return-carrying local
                                # words under this policy, a stored return value would need one,
                                # and no slot-content buffer proof is combined with the policy.
                                if guarded_live_aliases or instruction.mnemonic.startswith("str") and \
                                        registers[0] in return_registers:
                                    raise ValueError("variable stack index store would bypass frame-content facts")
                                allowed_aliases.add(operand.mem.base)
                                continue
                            offset += constants[operand.mem.index]
                        if offset % width or not -4 * len(stack) <= offset or offset + width > 0:
                            raise FrameAccess("stack-alias access is unaligned or outside the tracked frame")
                        if forwarded_reserved and reserved_overlap(forwarded_reserved, offset, width):
                            raise reserved_reach(offset, width, f"an own frame address {instruction.mnemonic}")
                        # A partial access to a conflicted word is refused below, as for every pointer-bearing
                        # word; an aligned word access is refused here (conflicted_word_profile).
                        if conflicted.is_conflicted(pointer_slots, offset):
                            raise ValueError(conflicted.ALIAS_ACCESS)
                        if guarded_live_aliases:
                            buffer_proof.access(offset, width, stack)
                        allowed_aliases.add(operand.mem.base)
                        slot = (offset + 4 * len(stack)) // 4
                        pointer_word = offset - offset % 4
                        if pointer_word in pointer_slots and not word_mode:
                            if width != 4:
                                raise ValueError("partial access to a pointer-bearing local word")
                            if instruction.mnemonic.startswith("ldr"):
                                loaded_alias = (registers[0], pointer_slots[pointer_word])
                        if instruction.mnemonic == "str" and registers[0] in aliases and \
                                bounded_index is not None and stored_address.defers(instruction) and \
                                bounded_index.defer_spill(instruction):
                            # An exact address stored through an exact alias: the stack-index analysis tracks the
                            # word (stored_address_profile), as it does one stored by `str Rd,[sp,#k]`.
                            if not stack[slot][2]:
                                raise FrameAccess("stack-alias store overlaps a saved register or return-address word")
                            stack[slot] = (False, stack[slot][1], stack[slot][2])
                            allowed_aliases.add(registers[0])
                        elif instruction.mnemonic.startswith("str"):
                            if bounded_index is not None and width == 4 and registers[0] in return_registers and \
                                    not certain(operand.mem.base):
                                raise ValueError(RETURN_WORD_INDEX)     # the word may carry it
                            stored_pointer = stack_alias_store(stack, pointer_slots, aliases, return_registers,
                                              offset, width, registers[0], pointer_proof=buffer_proof,
                                              certain=certain(operand.mem.base))
                            if stored_pointer:
                                allowed_aliases.add(registers[0])
                        elif width == 4 and stack[slot][0] and certain(operand.mem.base):
                            assigned_return = registers[0]
                    if operand.mem.base == ARM_REG_PC:
                        if instruction.mnemonic != "ldr" or operand.mem.index:
                            raise ValueError("unsupported PC-relative memory access")
                        program_counter = ((current + 4) & ~3 if thumb else current + 8)
                        literals.add(program_counter + operand.mem.disp)
                    if operand.mem.base == ARM_REG_SP:
                        if thumb:
                            if not unconditional or instruction.size != 2 or \
                                    instruction.mnemonic not in ("ldr", "str") or \
                                    len(operands) != 2 or len(registers) != 1 or \
                                    operands[0].type != ARM_OP_REG or operand.mem.index or \
                                    operand.mem.disp < 0 or operand.mem.disp % 4:
                                raise ValueError("unsupported direct stack-frame access")
                            slot = operand.mem.disp // 4
                            offset = operand.mem.disp - 4 * len(stack)
                            if instruction.mnemonic == "str":
                                if slot >= len(stack):
                                    if masked_argument_proof is not None:
                                        masked_argument_proof.store(address, current, offset, instruction,
                                                                    aliases, return_registers)
                                        continue
                                    from cone_stack_footprint import ConeStackProof
                                    if type(buffer_proof) is ConeStackProof:
                                        buffer_proof.cursor_store(address, current, offset, instruction,
                                                                  aliases, return_registers)
                                        continue
                                    raise FrameAccess("stack-frame write is outside the tracked frame")
                                # A spilled stack address under a variable-index policy is the
                                # stack-index analysis's to track word by word (frame words).
                                spilled = registers[0] in aliases and bounded_index is not None and \
                                    bounded_index.defer_spill(instruction)
                                if registers[0] in aliases and stack_arguments and not spilled:
                                    buffer_proof.access(offset, 4, stack)
                                    buffer_proof.validate_pointer_value(aliases[registers[0]], stack)
                                    pointer_slots[offset] = aliases[registers[0]]
                                    allowed_aliases.add(registers[0])
                                else:
                                    if not stack[slot][2]:
                                        raise FrameAccess(
                                            "stack-frame store overlaps a saved register or return-address word")
                                    pointer_slots.pop(offset, None)
                                    if spilled:
                                        allowed_aliases.add(registers[0])
                                stack[slot] = (registers[0] in return_registers,
                                               stack[slot][1], stack[slot][2])
                            else:
                                if conflicted.is_conflicted(pointer_slots, offset):
                                    raise ValueError(conflicted.READ)
                                if slot < len(stack) and stack[slot][0]:
                                    assigned_return = registers[0]
                                if offset in pointer_slots and not word_mode:
                                    loaded_alias = (registers[0], pointer_slots[offset])
                        elif not instruction.mnemonic.startswith("ldr"):
                            raise ValueError("unsupported stack-frame write")
                if (set(read) & aliases.keys()) - allowed_aliases and not deferred_derivation and not (
                        bounded_index is not None and bounded_index.defer_derivation(instruction, aliases)) and not (
                        dma_fills is not None and dma_fills.admit(data, address, instruction, current, aliases, stack,
                                                                  (set(read) & aliases.keys()) - allowed_aliases,
                                                                  pointers=pointer_slots.keys() | words.keys())):
                    raise ValueError("unsupported stack-alias use or escape")
                constant = None
                if thumb and unconditional and instruction.size == 2 and \
                        instruction.mnemonic in ("mov", "movs") and len(operands) == 2 and \
                        operands[0].type == ARM_OP_REG:
                    if operands[1].type == ARM_OP_IMM:
                        constant = operands[1].imm
                    elif operands[1].type == ARM_OP_REG:
                        constant = constants.get(operands[1].reg)
                        if operands[1].reg in return_registers:
                            assigned_return = operands[0].reg
                if buffer_proof is not None:
                    extra = buffer_proof.extra_constant(instruction, data, address, constants)
                    if extra is not None:
                        constant = extra
                if word_constant is not None:
                    constant = word_constant
                return_registers.difference_update(written)
                for register in written:
                    aliases.pop(register, None)
                    constants.pop(register, None)
                if constant is not None:
                    constants[operands[0].reg] = constant
                if loaded_constant is not None:
                    constants[ldm[2]] = loaded_constant
                if assignment is not None:
                    aliases[assignment[0]] = assignment[1]
                    formed = ((assignment[0], assignment[2]),)
                if loaded_alias is not None:
                    aliases[loaded_alias[0]] = loaded_alias[1]
                if assigned_return is not None:
                    return_registers.add(assigned_return)
            elif ARM_REG_PC in registers:
                raise ValueError("unproven program-counter stack return")
            successors = (current + instruction.size,)
        edges[current] = successors
        if certain_address.joined(buffer_proof):
            certain_address.step(constants, aliases, (incoming_state[2], incoming_state[3]),
                                 certain_address.changed(instruction, instruction.regs_access()[1]), formed, reloaded)
        outgoing = (frozenset(return_registers), tuple(stack), tuple(sorted(aliases.items())),
                    tuple(sorted(constants.items())), tuple(sorted(pointer_slots.items())), tuple(sorted(words.items())))
        if call_alternatives is not None:
            if exact_alias_budget is None:
                raise ValueError("disjunctive call results require exact native frame alternatives")
            outgoings = []
            for result in call_alternatives:
                result_aliases = dict(aliases)
                result_aliases.update(result)
                result_words = dict(result.words)
                buffer_proof.prune_words(result_words, stack)
                outgoings.append((frozenset(return_registers), tuple(stack), tuple(sorted(result_aliases.items())),
                    tuple(sorted(constants.items())), tuple(sorted(pointer_slots.items())), tuple(sorted(result_words.items()))))
        else:
            outgoings = [outgoing]
        if cursor_loops is not None:
            cursor_loops.step(state_key if type(state_key) is tuple else None, instruction)
        for successor, outgoing in ((target, state) for target in successors for state in outgoings):
            if path_states is not None:
                previous_paths = path_states.get(successor, set())
                if previous_paths and any(len(state[1]) != len(stack) for state in previous_paths):
                    raise ValueError("inconsistent saved stack depth at control-flow join")
                if outgoing not in previous_paths:
                    if path_state_count >= state_budget:
                        raise ValueError("acyclic path-state budget exhausted" if acyclic_state_budget is not None
                                         else "exact alias frame state budget exhausted")
                    path_states.setdefault(successor, set()).add(outgoing)
                    path_state_count += 1
                    pending.append((successor, outgoing))
                continue
            target_key = cursor.state_key(current, successor, iteration) if cursor is not None else successor
            if cursor_loops is not None:
                target_key = cursor_loops.route(current, state_key if type(state_key) is tuple else None,
                                                successor, instruction)
            if target_key is None:
                continue
            if split_joins is not None and isinstance(state_key, split_join.Key) and type(target_key) is int:
                target_key = split_joins.follow(state_key, successor, outgoing)
            previous = states.get(target_key)
            if stack_arguments and buffer_proof.r12_join_watch is not None:
                # Records the root's joins where only one side holds R12; changes nothing (r12_exit_join_profile).
                buffer_proof.r12_join_watch.observe(address, current, successor, previous, outgoing)
            if previous is None:
                merged = outgoing
            else:
                if len(previous[1]) != len(stack):
                    raise ValueError("inconsistent saved stack depth at control-flow join")
                incoming_aliases = outgoing[2]
                if previous[2] != incoming_aliases and not stack_arguments:
                    previous_aliases = dict(previous[2])
                    incoming = dict(incoming_aliases)
                    differing = {register for register in previous_aliases.keys() | incoming.keys()
                                 if previous_aliases.get(register) != incoming.get(register)}
                    if not thumb or not all(stack_alias_overwritten_before_use(
                            data, address, successor, register, decoder,
                            exit_sites=frozenset() if r12_modulo is None else
                            r12_modulo.exit_sites(address, successor, register, (previous_aliases, incoming)))
                            for register in differing):
                        # The same refusal, carrying the join for the call-free R12 retry (r12_exit_join_profile).
                        raise r12_join.join_refusal(successor, previous_aliases, incoming)
                    incoming_aliases = tuple((register, offset) for register, offset in incoming_aliases
                                             if register not in differing)
                previous_register_aliases = previous[2]
                if stack_arguments and thumb:
                    previous_offsets = dict(previous_register_aliases)
                    dead_conflicts = {register for register, offset in incoming_aliases
                                      if register in previous_offsets and
                                      previous_offsets[register] != offset and
                                      (stack_alias_overwritten_before_use(
                                          data, address, successor, register, decoder) or
                                       root_scratch_join_dead(buffer_proof, data, address, successor,
                                           register, previous_offsets[register], offset, decoder))}
                    # Only register facts die here. Pointer-bearing stack slots
                    # still require the unchanged exact offset merge below.
                    previous_register_aliases = tuple(
                        (register, offset) for register, offset in previous_register_aliases
                        if register not in dead_conflicts)
                    incoming_aliases = tuple((register, offset) for register, offset in incoming_aliases
                                             if register not in dead_conflicts)
                try:
                    merged_aliases = (merge_possible_aliases(previous_register_aliases, incoming_aliases)
                                      if stack_arguments else incoming_aliases)
                except ValueError:
                    if cursor_loops is None or type(state_key) is tuple or not cursor_loops.engage(
                            instruction, current, successor, previous, outgoing, previous_register_aliases,
                            incoming_aliases, revisit, states, pending):
                        if split_joins is None or not split_joins.applies(current, successor, target_key):
                            # Only released words disagree: kept with no value (conflicted_word_profile).
                            merged_aliases = None if released_joins is None else released_joins.merge_released(
                                previous_register_aliases, incoming_aliases, successor, FORWARD_STALE_BASE)
                            if merged_aliases is None:
                                raise
                        else:
                            before = dict(previous_register_aliases)
                            split_joins.divert(
                                states, pending, target_key, successor, previous, outgoing,
                                {register: offset for register, offset in incoming_aliases
                                 if register in before and before[register] != offset},
                                lambda joined: split_join.merge(
                                    joined, outgoing, stack, merge_possible_aliases,
                                    lambda register, first, second: stack_alias_overwritten_before_use(
                                        data, address, successor, register, decoder) or root_scratch_join_dead(
                                        buffer_proof, data, address, successor, register, first, second, decoder),
                                    lambda kept, aliases: join_walk_state(
                                        kept, outgoing, stack, constants, words, aliases,
                                        None if conflicted_joins is None else
                                        lambda first, second: conflicted_joins.merge(first, second, successor))))
                            continue
                    else:
                        break
                merged = join_walk_state(previous, outgoing, stack, constants, words, merged_aliases,
                                         None if conflicted_joins is None else
                                         lambda first, second: conflicted_joins.merge(first, second, successor))
            if (cursor_loops is not None and cursor_loops.settle(target_key, merged)) or previous != merged:
                states[target_key] = merged
                pending.append(target_key)
    cursor_records = cursor_loops.finish(address, instructions, edges, states, local_branches, calls) \
        if cursor_loops is not None else []
    if acyclic_state_budget is not None:
        # Exact states never merge. The complete reached graph must also be a
        # DAG, including cycles whose repeated states needed no new work item.
        incoming_edges = {site: 0 for site in instructions}
        for successors in edges.values():
            for successor in successors:
                incoming_edges[successor] += 1
        ready = [site for site, count in incoming_edges.items() if count == 0]
        removed = 0
        while ready:
            site = ready.pop()
            removed += 1
            for successor in edges[site]:
                incoming_edges[successor] -= 1
                if incoming_edges[successor] == 0:
                    ready.append(successor)
        if removed != len(instructions):
            raise ValueError("acyclic path states reject reachable CFG cycles")
    if seen_calls != calls.keys():
        raise ValueError("call relocations are not all reachable verified instructions")
    if division_constants is not None and \
            (not division_constants or unsigned_quotient_profile is None and
             uses_stack_frame(instructions.values())):
        raise ValueError("division evidence requires runtime calls and a frameless caller")
    if not returns and (inert_spin_context is None or "loop" not in inert_spin_context):
        raise ValueError("function has no verified return")
    predecessors = {current: set() for current in instructions}
    for current, successors in edges.items():
        for successor in successors:
            predecessors[successor].add(current)
    if any(current == address or predecessors[current] != {current - 2}
           for current in literal_adjustments):
        raise ValueError("stack adjustment literal load is bypassed by a control-flow edge")
    if any(predecessors.get(current) != {current - 2} or
           predecessors.get(current - 2) != {current - 4}
           for current in shifted_stack_constants):
        raise ValueError("shifted stack constant is bypassed by a control-flow edge")
    if any(predecessors.get(current) != {current - 2} or
           predecessors.get(current - 2) != {current - 4}
           for current in shifted_releases):
        raise ValueError("shifted stack release is bypassed by a control-flow edge")
    if frame_allocations:
        # A callee that saves R4-R11 leaves their values, frame addresses included, in words below the caller's SP.
        # The walk does not know those words, so SP may not move down over them: SUB SP does not write them.  (A PUSH
        # writes every word it covers.)
        after_call, pending_after = set(), [successor for current, instruction in instructions.items()
                                            if CS_GRP_CALL in instruction.groups and current not in local_branches
                                            for successor in edges[current]]
        while pending_after:
            current = pending_after.pop()
            if current not in after_call:
                after_call.add(current)
                pending_after.extend(edges[current])
        if frame_allocations & after_call:
            raise ValueError("SP moves down after a call, over words the callee may have left there")
    if any(predecessors.get(current) != {current - 2} for current in literal_stack_constants):
        raise ValueError("stack alias literal load is bypassed by a control-flow edge")
    if switch is not None:
        pool_switch = function_thunk_context is not None and 'pool_switch' in function_thunk_context
        if (not scalar_switch_frame and double_context is None and not pool_switch and not root_buffer_switch and
                switch_outgoing_stack is None and not (
                    divsi3_context is not None and signed_quotient_profile == divsi3.FRAMED_SELECTOR) and
                uses_stack_frame(instructions.values())) or any(
                target in RUNTIME_HELPERS.values() and not (
                    (pool_switch or switch_thunks is not None) and target in function_thunk.ALIASES.values()) and not (
                    # The division leaf retry's armed owner switch (owner_switch_thunk_profile).
                    owner_switch and owner_thunks.armed(buffer_proof, target))
                for target in calls.values()):
            raise ValueError("switch evidence excludes fixed frames and runtime call thunks")
        if scalar_switch_frame and not any(
                (thumb_stack_adjustment(instruction) or 0) < 0 for instruction in instructions.values()):
            raise ValueError("scalar switch frames require a reached nonzero fixed allocation")
        if preloaded_switch:
            verify_preloaded_switch_cfg(data, address, instructions, edges, predecessors, switch)
        else:
            for guarded in switch_layouts or (switch,):
                comparison = address + guarded["comparison"]
                guard = address + guarded["guard"]
                dispatch = address + guarded["dispatch"]
                expected = {guard: {comparison}, dispatch: {guard}}
                if dispatch - guard in (4, 6):
                    expected[guard + 2] = {guard}
                expected.update({dispatch + distance: {dispatch + distance - 2}
                                 for distance in range(2, 10, 2)})
                if comparison not in instructions or any(
                        current == address or predecessors.get(current) != incoming
                        for current, incoming in expected.items()):
                    raise ValueError("switch selector bound is bypassed by an unverified predecessor edge")
    if switch_constants_policy is ONE_FRAME_POLICY:
        from local_long_branch_profile import prove_frame
        prove_frame(instructions, edges, address, {}, calls)
    if typed_switch_outgoing_frame is not None:
        typed_switch_frame.verify_frame(instructions, edges, address, calls)
    if switch_outgoing_stack is not None:
        pool_switch_frame.verify_frame(instructions, edges, address, calls, local_branches)
    if switch_thunks is not None:
        if switch is None or calls != validated_calls:
            raise ValueError("switch thunks require their verified local switch and exact calls")
        switch_data_thunks.verify_thunk_targets(instructions, edges, address, calls,
                                                address + switch["literal"], data, engine_rom=engine_track_rom,
                                                objects=switch_data_relocations, premises=switch_thunk_premises,
                                                branches=local_branches)
    reaching_return = set(returns)
    pending = list(returns)
    while pending:
        for predecessor in predecessors[pending.pop()]:
            if predecessor not in reaching_return:
                reaching_return.add(predecessor)
                pending.append(predecessor)
    if inert_spin_context is not None:
        # Without a return, only the opted-in call loop is admitted, and it has no spin or tail.
        loop = inert_spin.call_loop(instructions, edges, address, calls) if not returns else None
        spins = sorted(instructions.keys() - reaching_return) if returns else []
        if not spins and loop is None:
            raise ValueError("inert-spin profile requires a reachable nonreturning self-branch")
        tails = inert_spin.terminal_tails(instructions, edges, spins) if "tails" in inert_spin_context else []
        spins = [current for current in spins if current not in tails]
        for current in spins:
            instruction = instructions[current]
            if instruction.id != ARM_INS_B or instruction.size != 2 or \
                    instruction.cc not in (ARM_CC_AL, ARM_CC_INVALID) or \
                    bytes(instruction.bytes) != b"\xfe\xe7" or len(instruction.operands) != 1 or \
                    instruction.operands[0].type != ARM_OP_IMM or \
                    instruction.operands[0].imm != current or set(edges[current]) != {current}:
                raise ValueError("every non-return-reaching node must itself be an inert narrow self-branch")
    elif reaching_return != instructions.keys():
        if not owner_switch:
            raise ValueError("reachable control-flow region has no path to a verified return")
        # The owner switch's one call loop without an exit (owner_switch_endless_loop), judged again on this graph.
        buffer_proof.owner_switch.no_return("walk")(instructions, edges, frozenset(returns), calls)
    code_end = max(instruction.address + instruction.size
                   for instruction in instructions.values())
    # A literal pool is usually trailing, but agbcc interleaves it when a
    # switch has enough arms: each 'ldr rX,=const' gets its own word between the
    # case bodies, and the ROM has it there too, so no source variation avoids
    # it.  'Literal must sit after the last instruction' is therefore the wrong
    # rule - it is the trailing-pool assumption, and an interior word always
    # fails it.
    #
    # The real test is whether a literal could be confused with code.  A pool
    # word is skipped by a branch or stepped over by a fallthrough, so it never
    # appears in the reachable instruction set; requiring alignment and
    # non-overlap with that set distinguishes it from a mis-decode.
    reachable = set()
    for instruction in instructions.values():
        reachable.update(range(instruction.address,
                               instruction.address + instruction.size))
    for literal in sorted(literals):
        if literal % 4 or literal < address or literal + 4 > end:
            raise ValueError("literal read is not an aligned word inside the "
                             "function")
        if any(a in reachable for a in range(literal, literal + 4)):
            raise ValueError("literal read overlaps reachable code")
        if divsi3.reserved(struct.unpack_from("<I", data, literal - address)[0]):
            raise ValueError("signed quotient runtime cannot be materialized as a literal")
        if ashldi3.reserved(struct.unpack_from("<I", data, literal - address)[0]):
            raise ValueError("ashldi3 runtime cannot be materialized as a literal")
        if umodsi3.reserved(struct.unpack_from("<I", data, literal - address)[0]):
            raise ValueError("unsigned remainder runtime cannot be materialized as a literal")
        if software_float.reserved(struct.unpack_from("<I", data, literal - address)[0]):
            raise ValueError("software-float runtime cannot be materialized as a literal")
        if software_double.reserved(struct.unpack_from("<I", data, literal - address)[0]):
            raise ValueError("software-double runtime cannot be materialized as a literal")
    if switch_data_relocations is not None:
        verify_data_literals(instructions.values(), address, switch_data_relocations)
    if bounded_index is not None:
        bounded_index.finish(data, address, instructions.values(), buffer_proof.index_copies())
    if unsigned_quotient_profile is not None:
        if not any((thumb_stack_adjustment(item) or
                    thumb_literal_stack_adjustment(item, data, address) or 0) < 0
                   for item in instructions.values()):
            raise ValueError("framed unsigned quotient requires an allocated caller stack frame")
        from local_long_branch_profile import prove_frame
        prove_frame(instructions, edges, address, {}, calls, stack_aliases=True)
    if divsi3_context is not None:
        if signed_quotient_profile == divsi3.FRAMED_SELECTOR:
            # Reached only after the complete CFG, stack/save/return, alias and
            # literal checks above. Positive divisor facts stay register-only;
            # stack loads and caller-clobbered registers introduce no constants.
            if not any((thumb_stack_adjustment(item) or
                        thumb_literal_stack_adjustment(item, data, address) or 0) < 0
                       for item in instructions.values()):
                raise ValueError("framed signed quotient requires an allocated caller stack frame")
            from local_long_branch_profile import prove_frame
            prove_frame(instructions, edges, address, {}, calls, stack_aliases=True)
        elif uses_stack_frame(instructions.values()):
            raise ValueError("signed quotient requires a frameless caller")
        divsi3_context[3].update(divsi3.prove_divisors(instructions, edges, address, divsi3_context[2]))
    if umodsi3_context is not None:
        umodsi3_context[3].update(umodsi3.prove_divisors(instructions, edges, address, umodsi3_context[2]))
    if ashldi3_context is not None:
        shift = ashldi3.for_bindings(ashldi3_context[3])
        if hasattr(shift, "prove_counts"):
            shift.prove_counts(instructions, edges, address, ashldi3_context[3], data)
    if remainder_leaf.is_summaries(runtime_summaries):
        # Every summarised compiler __modsi3 site this walk reached gets its numeric operand
        # record; the owner's walk ends after every inspected callee's, so it checks them all.
        runtime_summaries.record(instructions, edges, address, local_branches, calls, data,
                                 callee=bool(buffer_proof.active))
        if not buffer_proof.active:
            runtime_summaries.complete()
    if signed_numeric:
        # Canonical double and explicit framed inventory reuse the complete local
        # stack/save/restore proof. The operand proof remains register-only:
        # frame adjustments kill SP facts and unknown local loads yield no facts.
        # Standalone remainder retains its existing frameless boundary.
        if uses_stack_frame(instructions.values()) and double_context is None and \
                remainder_framed_shift_inventory_context is None and bounded_stack_output_inventory_context is None:
            raise ValueError("signed remainder numeric proof requires a frameless caller")
        if remainder_inventory_context is not None:
            operand_sites = zero_aware_mixed_inventory_context[3] if \
                zero_aware_mixed_inventory_context is not None else modsi3_context[2]
            remainder_inventory.prove_operands(data, address, instructions, edges,
                operand_sites, remainder_inventory_context[4])
        else:
            transfers = modsi3.prove_operands(instructions, edges, address, modsi3_context[2],
                logical_shift_signed16=signed_runtime_context is not None and
                    signed_divmod.context_selector(signed_runtime_context) == signed_divmod.SHIFT_SELECTOR)
    if inert_spin_context is not None:
        inert_spin_context["spins"] = [current - address for current in spins]
        if "tails" in inert_spin_context:
            inert_spin_context["tails"] = [current - address for current in tails]
        if "loop" in inert_spin_context:
            inert_spin_context["loop"] = loop
    if menu_list_frame is not None:
        from menu_list_frame import MenuListFrame
        if type(menu_list_frame) is not MenuListFrame or type(buffer_proof) is not FunctionBufferCallProof:
            raise ValueError("menu list long branches require the typed function-buffer walk")
        menu_list_frame.finish(data, address, instructions, edges, local_branches, calls, buffer_proof)
    elif local_branches and owner_switch_branches:
        # The owner switch's far default arm, and any far BL to its target: the walk above took
        # each as a jump that loses LR (LR left the return registers, constants and aliases), so
        # each return it reached was proved from the saved entry LR with a balanced frame, as after
        # any external BL.
        if local_branches != owner_switch_branches:
            raise ValueError("owner switch walk took a local BL other than its far default arm")
    elif far_jumps:
        # Far jumps: the walk proved every return from the entry LR with a balanced frame, as after any
        # external BL; what is left is that no path reads the continuation a far jump left in LR.
        if set(local_branches) != far_jumps:
            raise ValueError("far jumps combine with no other local-branch context")
        if owner_switch_far_jumps and local_branches != owner_switch_far_jumps:
            raise ValueError("owner switch walk took far jumps other than its authenticated ones")
        far_jump.check_dead(instructions, edges, local_branches)
    elif local_branches:
        from local_long_branch_profile import prove_frame
        prove_frame(instructions, edges, address, local_branches, calls)
    if function_thunk_context is not None and 'pool_switch' in function_thunk_context:
        from thunk_pool_switch import record as pool_record
        pool_record(data, address, switch_relocations, instructions.values(),
            interposed_words=function_thunk.context_words(function_thunk_context))
    if signed_runtime_context is not None:
        signed_divmod.finish(data, address, calls, signed_runtime_context,
                             instructions.values(), divsi3_context[3], transfers)
    if addressed_signed_runtime_context is not None:
        addressed_signed_runtime.finish(data, address, calls, addressed_signed_runtime_context,
                                        instructions.values(), addressed_dependencies,
                                        buffer_proof=buffer_proof)
    if bounded_stack_output_inventory_context is not None:
        remainder_inventory.finish(data,address,calls,remainder_inventory_context,
                                   instructions.values(),bounded_output_proof)
    elif remainder_inventory_context is not None:
        remainder_inventory.finish(data, address, calls, remainder_inventory_context,
                                   instructions.values())
    if getattr(buffer_proof, "bios_summaries", None) is not None and not buffer_proof.active:
        buffer_proof.bios_summaries.finish(data, address, instructions, edges)
    elif getattr(buffer_proof, "bios_summaries", None) is not None:
        # A walked callee's own memory-wrapper calls, over its own complete CFG (NESTED_OWN_POLICY); the CFG
        # and its proved returns stay for an owner-frame address the callee hands down (NESTED_OWNER_POLICY).
        buffer_proof.bios_summaries.finish_nested(data, address, instructions, edges, returns=returns)
    if dma_fills is not None:
        dma_fills.finish(data, address, instructions, edges, predecessors)
    if cursor_records:
        buffer_proof.record_cursor_loops(cursor_records)
    return [instructions[current] for current in sorted(instructions)]


VERIFY_LEAF_PARAMETERS = frozenset(verify_leaf_instructions.__code__.co_varnames[
    :verify_leaf_instructions.__code__.co_argcount + verify_leaf_instructions.__code__.co_kwonlyargcount])


def verify_leaf(data, address, thumb):
    """Return the code extent of a verified local leaf CFG."""
    instructions = verify_leaf_instructions(data, address, thumb)
    return max(instruction.address + instruction.size for instruction in instructions) - address


def lcs_align(a, b):
    """align two sequences, reporting which elements are shared"""
    if a == b:
        # what the table below yields for equal sequences, without its n*m cost
        return [("same", x, x) for x in a]
    n, m = len(a), len(b)
    dp = [[0] * (m + 1) for _ in range(n + 1)]
    for i in range(n - 1, -1, -1):
        for j in range(m - 1, -1, -1):
            dp[i][j] = dp[i + 1][j + 1] + 1 if a[i] == b[j] \
                else max(dp[i + 1][j], dp[i][j + 1])
    i = j = 0
    rows = []
    while i < n and j < m:
        if a[i] == b[j]:
            rows.append(("same", a[i], b[j]))
            i += 1
            j += 1
        elif dp[i + 1][j] >= dp[i][j + 1]:
            rows.append(("got", a[i], None))
            i += 1
        else:
            rows.append(("want", None, b[j]))
            j += 1
    rows += [("got", x, None) for x in a[i:]]
    rows += [("want", None, x) for x in b[j:]]
    return rows


def disasm(data, base, thumb):
    cs = Cs(CS_ARCH_ARM, CS_MODE_THUMB if thumb else CS_MODE_ARM)
    return [(i.address, i.size, f"{i.mnemonic} {i.op_str}".strip())
            for i in cs.disasm(data, base)]


def function_span(addr, symbols_file):
    """length of the ROM function at addr, from symbols/functions.txt"""
    with open(symbols_file, encoding="utf-8") as f:
        for line in f:
            if line.startswith("#") or not line.strip():
                continue
            p = line.split()                    # addr end size instrs endby
            a = int(p[0], 16)
            if a == addr:
                return int(p[1], 16) - a
    return None


def plausibility_result(result, address):
    document = json.loads(result.stdout)
    required = {"findings", "total", "addr", "hand_asm_allowed", "allow_entry"}
    if not isinstance(document, dict) or not required <= document.keys():
        raise ValueError("missing plausibility JSON fields")
    records = document["findings"]
    if not isinstance(records, list) or type(document["total"]) is not int or \
            document["total"] != len(records) or document["addr"] != f"0x{address:08X}" or \
            type(document["hand_asm_allowed"]) is not bool:
        raise ValueError("invalid plausibility JSON fields")
    findings = []
    for record in records:
        if not isinstance(record, dict) or \
                any(not isinstance(record.get(field), str) or not record[field]
                    for field in ("file", "rule", "severity", "message")) or \
                type(record.get("line")) is not int or record["line"] < 0 or \
                record["severity"] not in ("error", "suspect"):
            raise ValueError("invalid plausibility finding")
        findings.append(f"{os.path.basename(record['file'])}:{record['line']}: "
                        f"{record['severity'].upper()}: {record['rule']}")
    allowed = document["allow_entry"]
    if allowed is not None and (not isinstance(allowed, dict) or
            not isinstance(allowed.get("address"), str) or
            allowed["address"].upper() != f"0x{address:08X}".upper() or
            not isinstance(allowed.get("reason", "no reason recorded"), str)):
        raise ValueError("invalid hand-asm allow entry")
    if document["hand_asm_allowed"] != (allowed is not None) or \
            allowed is not None and not findings:
        raise ValueError("inconsistent hand-asm allow entry")
    expected_exit = 1 if findings else 0
    if result.returncode != expected_exit:
        findings.append(f"plausibility checker failed with exit {result.returncode}; "
                        f"expected {expected_exit}")
        allowed = None
    return findings, allowed


def switch_u16_scalar_configuration(args):
    if args.switch_data_profile is None:
        return
    if args.switch_data_profile not in (SWITCH_U16_SCALAR_SELECTOR, SWITCH_POOL_U16_SCALAR_SELECTOR,
                                        pool_switch_frame.SELECTOR, pool_switch_frame.FIXED_SELECTOR,
                                        SWITCH_FUNCTION_U16_SCALAR_SELECTOR,
                                        SWITCH_FUNCTION_POOL_U16_SCALAR_SELECTOR,
                                        SWITCH_FUNCTION_FRAME_U16_SCALAR_SELECTOR,
                                        SWITCH_FUNCTION_FRAME_POOL_U16_SCALAR_SELECTOR,
                                        typed_switch_frame.SELECTOR, *switch_data_thunks.SELECTORS) or \
            args.mode != "thumb" or args.control_flow_profile != "ordinary" or \
            any((args.signed_quotient_profile, args.signed_runtime_profile,
                 args.addressed_signed_runtime_profile, args.unsigned_runtime_profile, args.software_double_profile,
                 args.software_double_remainder_profile, args.function_address_profile,
                 args.switch_profile, args.owner_runtime_profile)) or \
            (args.cc, args.cpp, args.assembler, args.objcopy, args.linker, args.flags) != \
            (DEFAULT_CC, DEFAULT_CPP, DEFAULT_AS, DEFAULT_OBJCOPY, DEFAULT_LD, DEFAULT_FLAGS):
        raise ValueError("u16 switch-data requires its isolated explicit selector and fixed Thumb toolchain")


REPORT_LISTING_WIDTH = 40


def report_listing(instructions, want, addr, span, thumb):
    """The compiled-against-ROM rows of a report's listing.

    Returns (rows, identical instructions, ROM instructions).  match.py prints
    the rows and writes them, right-stripped, into the report; a replay
    re-renders them from its own verified instructions.
    """
    ga = [(instruction.address, instruction.size,
           f"{instruction.mnemonic} {instruction.op_str}".strip())
          for instruction in instructions]
    wa = [row for address, size, _ in ga
          for row in disasm(want[address - addr:address - addr + size], address, thumb)]
    gbytes = [t for _, _, t in ga]
    wbytes = [t for _, _, t in wa]
    past_end = {i for i, (a, _, _) in enumerate(ga) if a >= addr + span}
    rows = lcs_align(gbytes, wbytes)

    width = REPORT_LISTING_WIDTH
    lines, gi, wi = [], 0, 0
    for kind, _, _ in rows:
        g = gbytes[gi] if gi < len(gbytes) else ""
        w = wbytes[wi] if wi < len(wbytes) else ""
        if kind == "same":
            lines.append(f"{g:<{width}}{w}")
        elif kind == "got":
            over = "  (past the ROM function)" if gi in past_end else ""
            lines.append(f"{g:<{width}}{'':<{width}}  <- extra in compiled{over}")
        else:
            lines.append(f"{'':<{width}}{w:<{width}}  <- missing from compiled")
        gi += 1 if kind != "want" else 0
        wi += 1 if kind != "got" else 0
    return lines, sum(1 for k, _, _ in rows if k == "same"), len(wbytes)


def render_report(*, addr, src_rel, schema, fingerprint, compiler, want, span, got_body, verdict,
                  same_bytes, listing, label=None, plausible=True, volatile_records=(), trace_records=(),
                  hand_asm_allowed=None, findings=(), flash_evidence=None, empty_profile=False,
                  mapping=None, empty_index=None, control_flow=None, framed_profile=False,
                  buffer_proof=None, callee_watch=None, mapped=False, self_sites=frozenset(), data_profile=False,
                  data_mapping=None, data_buffer_evidence=None, address_manifest=None,
                  switches=False, switch_evidence=None, preloaded_profile=False,
                  thunk_switch_selector=None, float_evidence=None, rom=None, shift_evidence=None,
                  shift_profile=None, shift_options=None, unsigned_remainder_evidence=None,
                  udivsi3_bindings=False, division_evidence=None, unsigned_quotient_profile=None,
                  remainder_evidence=None, quotient_evidence=None, signed_quotient_profile=None,
                  spin_profile=False, spin_evidence=None, function_index=None, double_profile=False,
                  double_evidence=None, thunk_profile=False, function_address_profile=None,
                  thunk_evidence=None, unit_context=None, unit_orphan=None, dma_lines=(), scratch_lines=(),
                  far_jumps=()):
    """The complete text of a match report.

    match.py writes exactly this (or, with --check-report, compares it with
    the saved report), and the cached replays in match_evidence and the
    profiles re-render it from the evidence they re-verified and compare the
    whole text (match_evidence.closed_report says which two compile-derived
    choices a replay that does not compile takes from the report).  The
    keyword names are main()'s; `mapped` and `switches` are the conditions
    main() tests for the mapping and switch blocks.  dma_lines are the
    dma_fill_profile block, written right after the stack-frame line.
    """
    out = []
    out.append(f"# match report - 0x{addr:08X}"
               f"{' (' + label + ')' if label else ''}\n\n")
    out.append(f"* source: `{src_rel}`\n")
    out.append(f"* verification: `{schema}`\n")
    if flash_evidence is not None:
        flash_label = {0x081418C0:"ID reader", 0x08141EB8:"chip reader", 0x08141F2C:"sector reader",
                       0x08142160:"sector programmer", 0x08142000:"retry sector programmer"}[addr]
        out.append(f"* flash {flash_label}: `{library_units.canonical(flash_evidence)}`\n")
    out.append(f"* source SHA-256: `{fingerprint}`\n")
    if empty_profile:
        out.append(f"* mapping SHA-256: `{mapping_fingerprint(mapping)}`\n")
        out.append(f"* function index SHA-256: `{mapping_fingerprint(empty_index)}`\n")
        out.append(f"* control flow: {control_flow}\n")
        out.append(f"* empty body: {empty_body.SUMMARY}\n")
    if framed_profile:
        out.append(f"* stack frame: {STACK_SUMMARY}\n")
    elif dma_lines:
        raise ValueError("DMA fill lines require the stack-frame line")
    for line in dma_lines:
        out.append(line + "\n")
    if scratch_lines and not framed_profile:
        raise ValueError("exit scratch lines require the stack-frame line")
    for line in scratch_lines:
        out.append(line + "\n")
    if far_jumps:
        # The root walk's far jumps (far_jump_profile), from its verified instructions.
        out.append(far_jump.report_line(far_jumps) + "\n")
    owner_switch_frame = schema in data_buffer.FRAME_SCHEMAS
    if buffer_proof is not None and (buffer_proof.buffer_evidence() or owner_switch_frame):
        # The owner switch frame schema states that no call took a local buffer (data_buffer_profile).
        summary = (data_buffer.NO_BUFFER_CALLS if owner_switch_frame else
                   STACK_BUFFER_SUMMARY if buffer_proof.stack_arguments else BUFFER_SUMMARY)
        out.append(f"* buffer calls: {summary}\n")
        out.append(f"* buffer proof SHA-256: `{buffer_proof.fingerprint()}`\n")
        import r12_exit_scratch_profile as r12_exit
        for line in buffer_proof.loop_replay_lines() + buffer_proof.bios_summary_lines() + \
                r12_exit.lines(buffer_proof):
            out.append(line + "\n")
    if buffer_proof is not None or callee_watch is not None:
        # The #350 premises: issuance records them with its buffer proof, a plain replay with the
        # callee_saved_watch.Context it walks with.
        import callee_saved_watch
        for line in callee_saved_watch.premise_lines(buffer_proof if buffer_proof is not None else callee_watch):
            out.append(line + "\n")
    if mapped:
        out.append(f"* mapping SHA-256: `{mapping_fingerprint(mapping)}`\n")
        out.append(f"* control flow: {control_flow}\n")
        if self_sites:
            out.append(f"* self calls: {SELF_CALL_SUMMARY}\n")
            out.append(f"* self call sites: `{self_call_sites_text(self_sites, addr)}`\n")
    if data_profile:
        out.append(f"* data symbols SHA-256: `{mapping_fingerprint(data_mapping)}`\n")
    if data_buffer_evidence is not None:
        for line in data_buffer.report_lines(schema, addr, got_body, data_buffer_evidence, fingerprint,
                                             mapping, data_mapping, buffer_proof.fingerprint()):
            out.append(line + "\n")
    elif address_manifest is not None:
        encoded_manifest = function_address_manifest(address_manifest)
        out.append(f"* function addresses: {FUNCTION_ADDRESS_SUMMARY}\n")
        out.append(f"* function address manifest: `{encoded_manifest}`\n")
        proof_digest = function_address_fingerprint(
            addr, got_body, address_manifest,
            framed=schema == FRAMED_FUNCTION_ADDRESS_SCHEMA)
        out.append(f"* function address proof SHA-256: `{proof_digest}`\n")
        if schema == FUNCTION_BUFFER_SCHEMA:
            proof_digest = function_buffer_fingerprint(
                addr, got_body, address_manifest, fingerprint, mapping,
                buffer_proof.fingerprint())
            out.append(f"* function buffer proof SHA-256: `{proof_digest}`\n")
    if switches:
        summary = (PRELOADED_SWITCH_SUMMARY if preloaded_profile else
                   switch_data_thunks.SUMMARIES[thunk_switch_selector] if "thunk_policy" in switch_evidence else
                   typed_switch_frame.SUMMARY if "frame_policy" in switch_evidence else
                   (SWITCH_FUNCTION_FRAME_POOL_U16_SCALAR_SUMMARY if "pool_policy" in switch_evidence else
                    SWITCH_FUNCTION_FRAME_U16_SCALAR_SUMMARY)
                   if "stack_policy" in switch_evidence and "function_policy" in switch_evidence else
                   pool_switch_frame.summary(switch_evidence) if "stack_policy" in switch_evidence else
                   (SWITCH_FUNCTION_POOL_U16_SCALAR_SUMMARY if "pool_policy" in switch_evidence else
                    SWITCH_FUNCTION_U16_SCALAR_SUMMARY) if "function_policy" in switch_evidence else
                   SWITCH_POOL_U16_SCALAR_SUMMARY if "pool_policy" in switch_evidence else
                   SWITCH_U16_SCALAR_SUMMARY if "scalar_policy" in switch_evidence else
                   SWITCH_MULTIPLE_DATA_SUMMARY if "data_policy" in switch_evidence else
                   SWITCH_DATA_SUMMARY if data_profile else SWITCH_SUMMARY)
        out.append(f"* switches: {summary}\n")
        out.append(f"* switch manifest: `{switch_manifest(switch_evidence)}`\n")
        if "wide_scalar_policy" in switch_evidence:
            out.append(f"{wide_scalars.report_line()}\n")
        for line in control_words.report_lines(addr, switch_evidence):
            out.append(f"{line}\n")
        if "thunk_policy" in switch_evidence:
            # kit #393: each load-bearing thunk store premise, as the manifest derives it
            for line in switch_data_thunks.premise_lines(addr, switch_evidence):
                out.append(f"{line}\n")
        fingerprint_switch = (preloaded_switch_fingerprint if preloaded_profile else
                              switch_data_thunks.fingerprint if "thunk_policy" in switch_evidence else
                              typed_switch_frame.fingerprint if "frame_policy" in switch_evidence else
                              switch_function_u16_scalar_fingerprint if "function_policy" in switch_evidence else
                              pool_switch_frame.fingerprint if "stack_policy" in switch_evidence else
                              switch_pool_u16_scalar_fingerprint if "pool_policy" in switch_evidence else
                              switch_u16_scalar_fingerprint if "scalar_policy" in switch_evidence else
                              switch_multiple_data_fingerprint if "data_policy" in switch_evidence else
                              switch_data_fingerprint if data_profile else switch_fingerprint)
        proof_digest = fingerprint_switch(addr, got_body, switch_evidence)
        out.append(f"* switch proof SHA-256: `{proof_digest}`\n")
    if float_evidence is not None:
        out.append(f"* function index SHA-256: `{mapping_fingerprint(empty_index)}`\n")
        out.append(f"* ROM SHA-256: `{hashlib.sha256(rom).hexdigest()}`\n")
        out.append(f"* software float: {software_float.SUMMARY}\n")
        out.append(f"* software float manifest: `{software_float.manifest_text(float_evidence)}`\n")
        proof_digest = software_float.fingerprint(addr, got_body, float_evidence, fingerprint,
                                                  mapping, empty_index, data_mapping, rom)
        out.append(f"* software float proof SHA-256: `{proof_digest}`\n")
    if shift_evidence is not None:
        out.append(f"* function index SHA-256: `{mapping_fingerprint(empty_index)}`\n")
        out.append(f"* ROM SHA-256: `{hashlib.sha256(rom).hexdigest()}`\n")
        out.append(f"* {shift_profile.NAME}: {shift_profile.SUMMARY}\n")
        out.append(f"* {shift_profile.NAME} manifest: `{shift_profile.manifest_text(shift_evidence)}`\n")
        proof_digest = shift_profile.fingerprint(addr, got_body, shift_evidence, fingerprint,
                                                 mapping, empty_index, data_mapping, rom, **shift_options)
        out.append(f"* {shift_profile.NAME} proof SHA-256: `{proof_digest}`\n")
    if unsigned_remainder_evidence is not None:
        out.append(f"* unsigned remainder: {umodsi3.SUMMARY}\n")
        out.append(f"* unsigned remainder manifest: `{umodsi3.manifest_text(unsigned_remainder_evidence)}`\n")
        proof_digest = umodsi3.fingerprint(addr, got_body, unsigned_remainder_evidence)
        out.append(f"* unsigned remainder proof SHA-256: `{proof_digest}`\n")
    if udivsi3_bindings:
        summary = UDIVSI3_FRAMED_SUMMARY if unsigned_quotient_profile else UDIVSI3_SUMMARY
        out.append(f"* unsigned division: {summary}\n")
        out.append(f"* unsigned division manifest: `{udivsi3_manifest(division_evidence)}`\n")
        proof_digest = udivsi3_fingerprint(addr, got_body, division_evidence,
                                         selector=unsigned_quotient_profile)
        out.append(f"* unsigned division proof SHA-256: `{proof_digest}`\n")
    if remainder_evidence is not None:
        out.append(f"* signed remainder: {modsi3.SUMMARY}\n")
        out.append(f"* signed remainder manifest: `{modsi3.manifest_text(remainder_evidence)}`\n")
        proof_digest = modsi3.fingerprint(addr, got_body, remainder_evidence)
        out.append(f"* signed remainder proof SHA-256: `{proof_digest}`\n")
    if quotient_evidence is not None:
        summary = divsi3.summary(signed_quotient_profile, "switch" in quotient_evidence)
        out.append(f"* signed quotient: {summary}\n")
        out.append(f"* signed quotient manifest: `{divsi3.manifest_text(quotient_evidence)}`\n")
        proof_digest = divsi3.fingerprint(addr, got_body, quotient_evidence,
                                           selector=signed_quotient_profile)
        out.append(f"* signed quotient proof SHA-256: `{proof_digest}`\n")
    if spin_profile:
        out.append(f"* function index SHA-256: `{mapping_fingerprint(function_index)}`\n")
        out.append(f"* inert spins: {inert_spin.summary(spin_evidence)}\n")
        out.append(f"* inert spin manifest: `{inert_spin.manifest_text(spin_evidence)}`\n")
        proof_digest = inert_spin.fingerprint(addr, got_body, spin_evidence, fingerprint,
                                              mapping, function_index, data_mapping=data_mapping)
        out.append(f"* inert spin proof SHA-256: `{proof_digest}`\n")
    if double_profile:
        out.append(f"* function index SHA-256: `{mapping_fingerprint(function_index)}`\n")
        out.append(f"* ROM SHA-256: `{hashlib.sha256(rom).hexdigest()}`\n")
        out.append(f"* software double: {software_double.summary(double_evidence)}\n")
        out.append(f"* software double ABI: `{software_double.ABI}`\n")
        out.append(f"* software double runtime: `{software_double.RUNTIME}`\n")
        out.append(f"* software double semantics: `{software_double.SEMANTICS}`\n")
        out.append(f"* software double manifest: `{software_double.manifest_text(double_evidence)}`\n")
        proof_digest = software_double.fingerprint(addr, got_body, double_evidence, fingerprint,
                                                   mapping, function_index, rom, data_mapping=data_mapping)
        out.append(f"* software double proof SHA-256: `{proof_digest}`\n")
    if thunk_profile:
        out.append(f"* function index SHA-256: `{mapping_fingerprint(function_index)}`\n")
        out.append(f"* ROM SHA-256: `{hashlib.sha256(rom).hexdigest()}`\n")
        out.append(f"* function-address thunks: {function_address_profile}\n")
        out.append(f"* function-address-thunk manifest: `{function_thunk.manifest_text(thunk_evidence)}`\n")
        proof_digest = function_thunk.fingerprint(addr, got_body, thunk_evidence, fingerprint,
                                                  mapping, function_index, data_mapping, rom)
        out.append(f"* function-address-thunk sha256: `{proof_digest}`\n")
    if unit_context is not None:
        for line in library_units.report_lines(unit_context, unit_orphan):
            out.append(line + "\n")
    out.append(f"* compiler: `{compiler}`\n")
    out.append(f"* verified extent: complete ELF function symbol, including literal pools\n")
    out.append(f"* relocations: none\n")
    out.append(f"* ROM bytes: `{want.hex()}` ({span} bytes)\n")
    out.append(f"* compiled : `{got_body.hex()}`\n")
    out.append(f"* source plausibility: "
               f"{'plausible' if plausible else 'IMPLAUSIBLE'}\n")
    for record in volatile_records:
        out.append(f"{record}\n")
    for record in trace_records:
        out.append(f"{record}\n")
    out.append(f"* hand-asm allow list: "
               f"{'listed (' + str(hand_asm_allowed.get('reason', 'no reason recorded')) + ')' if hand_asm_allowed else 'not listed'}\n\n")
    out.append(f"**{verdict}** - {same_bytes}/{len(want)} bytes\n")
    if findings:
        out.append("\nplausibility findings:\n\n")
        for line in findings:
            out.append(f"- {line.strip()}\n")
    out.append("\n```\n")
    out.append(f"{'compiled':<{REPORT_LISTING_WIDTH}}rom\n")
    for line in listing:
        out.append(line.rstrip() + "\n")
    out.append("```\n")
    return "".join(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("addr")
    ap.add_argument("--cc", default=DEFAULT_CC)
    ap.add_argument("--cpp", default=DEFAULT_CPP)
    ap.add_argument("--assembler", dest="assembler", default=DEFAULT_AS)
    ap.add_argument("--objcopy", default=DEFAULT_OBJCOPY)
    ap.add_argument("--linker", default=DEFAULT_LD)
    ap.add_argument("--flags", default=DEFAULT_FLAGS)
    ap.add_argument("--mode", default="thumb", choices=("thumb", "arm"))
    ap.add_argument("--unit-toolchain", choices=tuple(library_units.TOOLCHAINS),
                    help="verify with the toolchain of the library unit holding the address")
    ap.add_argument("--control-flow-profile", default="ordinary", choices=("ordinary", inert_spin.SELECTOR))
    ap.add_argument("--signed-quotient-profile", choices=(divsi3.FRAMED_SELECTOR,))
    ap.add_argument("--unsigned-quotient-profile", choices=(UDIVSI3_FRAMED_SELECTOR,))
    ap.add_argument("--signed-runtime-profile", choices=tuple(signed_divmod.REPORT_SCHEMAS))
    ap.add_argument("--unsigned-runtime-profile", choices=(unsigned_divmod.SELECTOR,))
    ap.add_argument("--addressed-signed-runtime-profile", "--addressed-runtime-profile",
                    dest="addressed_signed_runtime_profile", choices=tuple(addressed_signed_runtime.SCHEMAS))
    ap.add_argument("--software-double-profile", choices=(software_double.SELECTOR,))
    ap.add_argument("--software-double-remainder-profile", choices=(software_double.REMAINDER_TARGET_SELECTOR,))
    ap.add_argument("--function-address-profile", choices=function_thunk.SELECTORS)
    ap.add_argument("--switch-profile", choices=("two-constants-v2", "two-constants-frame-v1", "one-constant-frame-v1"))
    ap.add_argument("--switch-data-profile", choices=(SWITCH_U16_SCALAR_SELECTOR, SWITCH_POOL_U16_SCALAR_SELECTOR,
                                                      pool_switch_frame.SELECTOR, pool_switch_frame.FIXED_SELECTOR,
                                                      SWITCH_FUNCTION_U16_SCALAR_SELECTOR,
                                                      SWITCH_FUNCTION_POOL_U16_SCALAR_SELECTOR,
                                                      SWITCH_FUNCTION_FRAME_U16_SCALAR_SELECTOR,
                                                      SWITCH_FUNCTION_FRAME_POOL_U16_SCALAR_SELECTOR,
                                                      typed_switch_frame.SELECTOR, *switch_data_thunks.SELECTORS))
    ap.add_argument("--wsl", default="Ubuntu")
    ap.add_argument("--wsl-path", default=os.environ.get("FFTA_WSL_PATH",
                                                         DEFAULT_WSL_PATH))
    ap.add_argument("--label", default="")
    ap.add_argument("--no-write", action="store_true")
    ap.add_argument("--check-report", action="store_true",
                    help="render the report and require it to equal the saved docs/match report "
                         "instead of writing it (implies --no-write)")
    ap.add_argument("--emit", help="write verified symbol bytes to a new file under the decomp build/")
    ap.add_argument("--root", default=os.environ.get("FFTA_ROOT"),
                    help="decomp repo (default: current directory)")
    ap.add_argument("--palette-closure-bundle", help="canonical independently authenticated palette artifact bundle for first compilation")
    ap.add_argument("--owner-runtime-profile", choices=("conditional-party-effect-scheduler-v1", "immediate-dma-stack-fill-v1", "compiler-orphan-address-constants-O0-v1", "conditional-cone-tile-stack-footprint-v1", "conditional-scheduler-projected-outputs-v1", "conditional-scheduler-descriptor-calls-v1", "conditional-scheduler-branch-descriptor-calls-v1", "conditional-scheduler-following-call-v1", "conditional-scheduler-eight-target-branches-v1", "conditional-scheduler-twenty-four-target-branches-v1", "conditional-scheduler-live-local-alias-calls-v1", "conditional-scheduler-live-local-alias-payload-calls-v1", "conditional-scheduler-event-definition-v1", "conditional-scheduler-twenty-four-target-following-calls-v1", "conditional-scheduler-three-per-path-calls-v1", "conditional-scheduler-sequential-leaf-output-calls-v1", "conditional-scheduler-sequential-killed-alias-calls-v1", "conditional-scheduler-u16-counted-loop-v1", "conditional-scheduler-sequential-live-alias-counted-loops-v1", "conditional-scheduler-three-per-path-live-alias-v1", "conditional-scheduler-guarded-descriptor-calls-v1", "conditional-scheduler-descriptor-payload-calls-v1", "conditional-scheduler-descriptor-payload8-calls-v1", "conditional-scheduler-halfword-output-payload-v1", "conditional-scheduler-two-payload-calls-v1", "conditional-scheduler-entry-descriptor-calls-v1", "conditional-scene-mode6-position-v1", "conditional-scheduler-zero-descriptor-v1", "conditional-scheduler-entry-branch-descriptor-calls-v1", "conditional-scheduler-indirect-manager-v1", "conditional-scheduler-manager-offset-v1", "conditional-scheduler-manager-paths-v1", "conditional-scheduler-call-site-summaries-v1", "conditional-panel-transfer-scheduler-callbacks-v1", "conditional-scheduler-palette-copy-v1", "conditional-scheduler-call-site-summaries-v2", "conditional-scheduler-sdk-halfword-fill-v1", "conditional-effect-initialized-scheduler-v1", "conditional-menu-palette-scheduler-v1", "conditional-effect-registry-scheduler-v1", "conditional-local-state-iterator-v1", "conditional-flagged-local-state-iterator-v1", "conditional-script-task-traversal-v1", "conditional-transfer-task-construction-v1", "conditional-transfer-tree-destruction-v1", "conditional-local-output-word-call-v1", "numeric-data-switch-source-v1", "canonical-integer-scalar-data-source-v1", "canonical-integer-two-words-source-v1", "canonical-integer-three-words-source-v1", "conditional-palette-source-compilation-v1", "canonical-integer-private-locals-data-source-v1", "canonical-integer-six-words-data-source-v1", "canonical-integer-two-words-aligned-data-source-v1", "canonical-integer-two-words-data-source-v1", "canonical-integer-scalar-source-v1", "ordinary-multiple-switch-source-v1", "restoring-owner-runtime-v1", "restoring-owner-switch-aligned-v1", "restoring-owner-switch-cycles-function-words-v1",
                                                      "restoring-owner-r3-thunk-switch-v1", "restoring-owner-scalar-switch-v1", "restoring-owner-switch-entry-word-v1", "restoring-owner-switch-entry-two-words-data-v1",
                                                      "restoring-owner-acyclic-v1",
                                                      "restoring-owner-ignored-leaf-alias-v1",
                                                      "bounded-buffer-runtime-summaries-v1",
                                                      "particle-projection-return-scratch-v1",
                                                      "bounded-buffer-bios-mixed-fast-fill-runtime-summaries-v1",
                                                      "conditional-packed-transfer-task-v1", "named-data-buffer-finite-small-copy-binding-v1", "named-data-buffer-compiler-copy80-binding-v1", "named-data-buffer-v1", "bounded-buffer-datafree-caller-v1", "conditional-unit-entry-output-array-v1", "conditional-inventory-item-list-v1", "conditional-movement-tile-stop-v1", "conditional-movement-overlay-v1", "conditional-movement-path-prefix-v1", "conditional-unit-roster-sort-v1", "conditional-menu-roster-filter-v1", "conditional-unit-equipment-attribute-v1", "conditional-ability-range-local-bytes-v1",
                                                      "conditional-incoming-resource-state-v1",
                                                      "bounded-buffer-conditional-thunks-v1",
                                                      "bounded-buffer-conditional-thunks-discarded-scratch-v1",
                                                      "bounded-buffer-conditional-thunks-selective-scratch-v1",
                                                      "bounded-buffer-conditional-thunks-root-return-scratch-v1",
                                                      "bounded-buffer-root-return-scratch-v1",
                                                      "conditional-two-word-callback-closure-v1",
                                                      "conditional-two-word-tree-callback-closure-v1",
                                                      "conditional-two-word-literal-callback-closure-v1",
                                                      "conditional-known-query-native-closure-v1",
                                                      "conditional-known-list-query-closure-v1",
                                                      "conditional-known-list-query-continuation-v1",
                                                      "conditional-nested-known-query-continuation-v1",
                                                      "conditional-finite-local-word-loops-v1",
                                                      "conditional-known-query-stack-buffer-v1",
                                                      "conditional-known-query-stack-buffer-unsigned-quotient-v1",
                                                      "named-data-buffer-known-query-callee-v1",
                                                      "named-data-buffer-dead-argument-aliases-v1",
                                                      "named-data-buffer-rom-table-copy-v1", "named-data-buffer-stack-index-v1",
                                                      "named-data-buffer-stack-index-v2",
                                                      "conditional-finite-spilled-scalar-loops-v1",
                                                      "bounded-buffer-discarded-return-scratch-v1",
                                                      "bounded-buffer-bios-sqrt-scratch-v1",
                                                      "bounded-buffer-bios-fill-source-v1",
                                                      "bounded-buffer-bios-fill-local-source-semantics-v1",
                                                      "bounded-buffer-bios-fill-overwritten-control-stores-v1",
                                                      "bounded-buffer-bios-fast-fill-source-v1",
                                                      "bounded-buffer-bios-bg-affine-set-v1",
                                                      "bounded-buffer-bios-bg-affine-set-transparent-leaf-scratch-v1",
                                                      "bounded-buffer-bios-bg-affine-set-discarded-scratch-v1",
                                                      "bounded-buffer-bios-mixed-fast-fill-source-v1",
                                                      "bounded-buffer-bios-mixed-cpuset-fast-fill-source-v1",
                                                      "bounded-buffer-guarded-switch-v1",
                                                      "bounded-buffer-guarded-callee-aliases-v1",
                                                      "bounded-buffer-guarded-bios-division-v1",
                                                      "bounded-buffer-nested-halfword-output-v1", "bounded-buffer-nested-halfword-output-selective-scratch-v1",
                                                      "bounded-buffer-direct-halfword-output-v1",
                                                      "bounded-buffer-three-halfword-output-v1",
                                                      "bounded-buffer-named-three-halfword-output-v1",
                                                      "bounded-buffer-three-output-dynamic-division-v1",
                                                      "bounded-buffer-root-guarded-switch-v1",
                                                      "bios-word-switch-local-buffers-v1",
                                                      "static-callback-buffer-v1",
                                                      "static-callback-unwritten-r7-v1",
                                                      "static-callback-restoring-r6-v1",
                                                      "static-callback-restoring-r6-target-v1",
                                                      "static-callback-restoring-r6-target-aligned-v1",
                                                      "static-callback-restoring-r6-target-leaf-alias-aligned-v1",
                                                      "static-callback-restoring-r6-target-leaf-alias-local-scratch-aligned-v1",
                                                      "static-callback-restoring-r6-target-leaf-alias-scratch-leaf-kill-aligned-v1",
                                                      "static-callback-restoring-r6-target-movs-frame-aligned-v1",
                                                      "static-callback-restoring-r6-target-optional-local-frame-aligned-v1",
                                                      "static-callback-restoring-r6-target-compact-closure-aligned-v1",
                                                      "static-callback-restoring-entry-aliases-aligned-v1",
                                                      "static-callback-restoring-scratch-prefix-aligned-v1",
                                                      "static-callback-local-output-word-return-r7-v1",
                                                      "standalone-local-output-word-return-v1",
                                                      "transfer-masked-stack-argument-v1",
                                                      "local-rom-halfword-table-v1",
                                                      "local-shadow-halfword-matrix-v1",
            "entry-recursive-ordinary-call-v1",
                                                      "mutable-four-local-index-three-call-native-v1",
                                                      "protected-descriptor-word-v1",
                                                      "watched-switch-preservation-v1",
                                                      "descriptor-output-alias-v1",
                                                      "ordinary-formal-output-spill-v1",
                                                      "ordinary-formal-output-spill-bios-remainder-v1",
                                                      "descriptor-single-store-v1",
                                                      "descriptor-disjunctive-alias-v1",
                                                      "descriptor-disjunctive-restoring-leaf-alias-v1",
                                                      "descriptor-disjunctive-restoring-callee-alias-v1",
                                                      "bounded-disjunctive-restoring-callee-scratch-v1",
                                                      "descriptor-callee-constant-v1",
                                                      "descriptor-restoring-callee-constant-v1",
                                                      "descriptor-cursor-value-v1",
                                                      "private-float-unpack-pack-v1", "private-float-extension-v1", "private-float-comparison-v1", "private-double-comparison-v1", "private-float-scalar-conversion-v1", "private-double-scalar-conversion-v1", "private-double-unpack-pack-v1", "private-double-truncation-v1", "private-double-scalar-pack-v1", "private-scalar-division-byte-locals-v1", "private-float-selected-record-v1", "private-double-inline-division-v1", "private-double-selected-record-v1", "private-float-inline-division-v1", "libgcc-divdi3-v1", "private-float-unsigned-conversion-v1"))
    args = ap.parse_args()
    if args.check_report:
        args.no_write = True
    isolated_signed = {signed_divmod.odd_remainder.SELECTOR: 'bounded odd remainder',
                       signed_divmod.shuffle.SELECTOR: 'installed action shuffle',
                       signed_divmod.active_selection.SELECTOR: 'active template selection',
                       signed_divmod.active_shuffle.SELECTOR: 'active entry shuffle',
                       signed_divmod.stat_drain.SELECTOR: 'stat-drain divisor switch'}
    if args.signed_runtime_profile in isolated_signed:
        try:
            signed_divmod.odd_remainder.check_configuration(args, operation=isolated_signed[args.signed_runtime_profile])
        except ValueError as error:
            sys.exit(str(error))
    if args.owner_runtime_profile == "conditional-palette-source-compilation-v1":
        from palette_source_admission_profile import configuration
        configuration(args)
    elif args.palette_closure_bundle is not None:
        sys.exit("--palette-closure-bundle requires the isolated palette source selector")
    global ROOT
    ROOT = repo_root(args.root)

    addr = int(args.addr, 16)
    try:
        switch_u16_scalar_configuration(args)
    except ValueError as error:
        sys.exit(str(error))
    if args.unsigned_quotient_profile is not None and (
            args.mode != "thumb" or args.control_flow_profile != "ordinary" or any((
                args.signed_quotient_profile, args.signed_runtime_profile, args.unsigned_runtime_profile,
                args.addressed_signed_runtime_profile, args.software_double_profile,
                args.software_double_remainder_profile, args.function_address_profile,
                args.switch_profile, args.switch_data_profile, args.owner_runtime_profile)) or
            (args.cc, args.cpp, args.assembler, args.objcopy, args.linker, args.flags) !=
            (DEFAULT_CC, DEFAULT_CPP, DEFAULT_AS, DEFAULT_OBJCOPY, DEFAULT_LD, DEFAULT_FLAGS)):
        sys.exit("framed unsigned quotient excludes other selectors and requires the fixed Thumb toolchain")
    # config/library_units.json decides the toolchain: a unit's own inside it,
    # the default elsewhere; anything else is exploration and never a match
    try:
        gate = library_units.gate(ROOT, addr, args)
    except (ValueError, RuntimeError) as error:
        sys.exit(f"refused: {error}")
    exploratory = gate == "exploratory"
    unit_context = gate if isinstance(gate, dict) and "tool" in gate else None
    # inside a unit the default toolchain was checked against this source only
    consistent_source = gate["source"] if isinstance(gate, dict) and "source" in gate else None
    unit_orphan = None
    flash_evidence = None
    # an allowlisted volatile object is checked once, here, ahead of every
    # selector: the selectors below write their own reports
    volatile_records, volatile_finding, volatile_source = allowlisted_volatile_check(ROOT, addr, args)
    # so is the collapse compile of a justified inert test: every report prints its trace, and the source
    # fingerprint taken above binds it (each path compares that fingerprint after its writer ran)
    trace_records, trace_finding = inert_trace_check(ROOT, addr, args)
    volatile_finding = volatile_finding or trace_finding

    def selector_issue(issue, unit=None):
        """issue_with_volatile_records for a selector; `unit` is the record of a compile main() already ran"""
        if volatile_finding:
            sys.exit(f"source    IMPLAUSIBLE\nverdict NOT VERIFIED - the selector was not run\n\n"
                     f"plausibility findings:\n  {volatile_finding}")
        # a selector whose build compiles the source through compile_object with these args fills the record
        unit = UnitDiagnostics(addr) if unit is None else unit
        result = issue_with_volatile_records(issue, ROOT, addr,
                                             argparse.Namespace(**{**vars(args), "unit_diagnostics": unit}),
                                             volatile_records, volatile_source, trace_records)
        if consistent_source is not None and source_fingerprint(ROOT, addr) != consistent_source:
            sys.exit("source or headers changed after the library unit consistency check; re-run match.py")
        return result

    if args.owner_runtime_profile == "conditional-scheduler-palette-copy-v1":
        import scene_palette_copy
        if not volatile_finding and not any(line.startswith(scene_palette_copy.RECORD) for line in volatile_records):
            sys.exit("verdict NOT VERIFIED - palette-copy selector requires its volatile proof")
        return selector_issue(scene_palette_copy.issue)

    if args.owner_runtime_profile == "libgcc-divdi3-v1":
        import libgcc_divdi3
        try:
            return selector_issue(libgcc_divdi3.issue)
        except (ValueError, OSError, KeyError, IndexError, TypeError, RuntimeError, subprocess.SubprocessError) as error:
            sys.exit(f"verdict NOT VERIFIED - {error}")

    if addr == 0x08001244:
        import oam_list_context
        try:
            return selector_issue(oam_list_context.issue)
        except (ValueError, OSError, KeyError, IndexError, TypeError, RuntimeError, subprocess.SubprocessError) as error:
            sys.exit(f"verdict NOT VERIFIED - {error}")

    if unit_context is not None:
        if addr == 0x08141B14:
            import flash_read_sector
            if flash_read_sector.unit_owner(unit_context["unit"], addr):
                return selector_issue(flash_read_sector.issue)
        if addr == 0x08141C78:
            import flash_sized_verify
            if flash_sized_verify.unit_owner(unit_context["unit"], addr):
                return selector_issue(flash_sized_verify.issue)
        if addr == 0x08141BE0:
            import flash_sector_verify
            if flash_sector_verify.unit_owner(unit_context["unit"], addr):
                return selector_issue(flash_sector_verify.issue)
        if addr == 0x08141AB0:
            import flash_reader_install
            if flash_reader_install.unit_owner(unit_context["unit"], addr):
                return selector_issue(flash_reader_install.issue)
        import unit_double_multiply as double_mul
        if double_mul.unit_owner(unit_context["unit"], addr):
            return selector_issue(double_mul.issue)
        import unit_double_add_parts as add_parts
        if add_parts.unit_owner(unit_context["unit"], addr):
            return selector_issue(add_parts.issue)
        import unit_double_constructor as constructor
        if constructor.unit_owner(unit_context["unit"], addr):
            return selector_issue(constructor.issue)
        import unit_float_multiply_profile as multiply
        if multiply.unit_owner(unit_context["unit"], addr):
            return selector_issue(multiply.issue)
    if args.unsigned_runtime_profile is not None:
        return selector_issue(unsigned_divmod.issue)
    if args.addressed_signed_runtime_profile is not None:
        return selector_issue(addressed_signed_runtime.issue)
    if args.signed_runtime_profile is not None:
        return selector_issue(signed_divmod.issue)
    if args.signed_quotient_profile is not None and (
            args.mode != "thumb" or args.control_flow_profile != "ordinary" or
            args.software_double_profile or args.software_double_remainder_profile or
            args.function_address_profile or args.switch_profile or args.owner_runtime_profile):
        sys.exit("framed signed quotient excludes other selectors and requires Thumb mode")
    if args.owner_runtime_profile == "conditional-palette-source-compilation-v1":
        from palette_source_admission_profile import issue
        return selector_issue(issue)
    if args.owner_runtime_profile == "compiler-orphan-address-constants-O0-v1":
        from compiler_orphan_constants_native_profile import issue
        return selector_issue(issue)
    if args.owner_runtime_profile:
        if args.owner_runtime_profile in ("private-float-unpack-pack-v1", "private-float-extension-v1", "private-float-comparison-v1", "private-double-comparison-v1", "private-float-scalar-conversion-v1", "private-double-scalar-conversion-v1", "private-double-unpack-pack-v1", "private-double-truncation-v1", "private-double-scalar-pack-v1", "private-scalar-division-byte-locals-v1", "private-float-selected-record-v1", "private-double-inline-division-v1", "private-double-selected-record-v1", "private-float-inline-division-v1", "private-float-unsigned-conversion-v1"):
            from private_float_pack_admission_profile import issue
            return selector_issue(issue)
        import owner_admission_profile
        return selector_issue(owner_admission_profile.issue)
    if args.switch_profile is not None:
        from switch_constants_profile import issue
        return selector_issue(issue)
    # one file per function, grouped into folders by module - the folder is
    # evidence, not decoration, so look for the source rather than assuming it
    # sits at the top of src/
    try:
        src_rel = report_source(ROOT, addr)
    except ValueError as error:
        sys.exit(str(error))
    fingerprint = source_fingerprint(ROOT, addr)
    mapping = mapping_snapshot(ROOT)
    data_mapping = data_snapshot(ROOT)
    linked_profile = False
    emit = None
    if args.emit:
        emit = os.path.realpath(os.path.join(ROOT, args.emit))
        build = os.path.realpath(os.path.join(ROOT, "build"))
        if os.path.commonpath((emit, build)) != build or emit == build:
            sys.exit("--emit must name a new file under the decomp build/ directory")
        if os.path.lexists(emit):
            sys.exit("--emit refuses to overwrite an existing file")

    rom_file = rom_path(ROOT)
    with open(rom_file, "rb") as original:
        rom = original.read()
    span = function_span(addr, os.path.join(ROOT, "symbols", "functions.txt"))
    if span is None or span <= 0:
        sys.exit(f"no valid indexed span for 0x{addr:08X}")
    if not ROM_BASE <= addr < ROM_BASE + len(rom):
        sys.exit("function address is outside the ROM")
    thumb = args.mode == "thumb"
    empty_index = empty_body.index_snapshot(ROOT)
    empty_profile = False
    spin_profile = args.control_flow_profile == inert_spin.SELECTOR
    double_profile = args.software_double_profile == software_double.SELECTOR
    remainder_target_profile = args.software_double_remainder_profile == software_double.REMAINDER_TARGET_SELECTOR
    if remainder_target_profile and not double_profile:
        sys.exit("target-state remainder requires its explicit software-double profile")
    thunk_profile = args.function_address_profile in function_thunk.SELECTORS
    function_index = inert_spin.index_snapshot(ROOT) if spin_profile or double_profile or thunk_profile else None
    if thunk_profile:
        try:
            function_thunk.fixed_configuration(args)
        except ValueError as error:
            sys.exit(str(error))
        if spin_profile or double_profile or not thumb or len(list(Path(ROOT, "src").rglob(f"{addr:08X}.c"))) != 1:
            sys.exit("function thunks require a unique Thumb source and isolated explicit selector")
    if double_profile:
        try:
            software_double.fixed_configuration(args)
        except ValueError as error:
            sys.exit(str(error))
        if spin_profile or not thumb or len(list(Path(ROOT, "src").rglob(f"{addr:08X}.c"))) != 1:
            sys.exit("software double requires one unique Thumb source and no other profile selector")
    if spin_profile:
        try:
            inert_spin.fixed_configuration(args)
        except ValueError as error:
            sys.exit(str(error))
        if not thumb or len(list(Path(ROOT, "src").rglob(f"{addr:08X}.c"))) != 1:
            sys.exit("inert spins require one uniquely addressed Thumb source")

    print(f"function  0x{addr:08X}   {span} bytes ({'Thumb' if thumb else 'ARM'})")
    print(f"source    {src_rel}")
    print(f"compiler  {args.cc} {args.flags}")
    if unit_context is not None:
        print(f"unit      {unit_context['unit'].name} ({unit_context['tool']['id']}; "
              f"compiler SHA-256 {unit_context['tool']['sha256']})")

    function_switch_profile = args.switch_data_profile in (SWITCH_FUNCTION_U16_SCALAR_SELECTOR,
                                                           SWITCH_FUNCTION_POOL_U16_SCALAR_SELECTOR,
                                                           SWITCH_FUNCTION_FRAME_U16_SCALAR_SELECTOR,
                                                           SWITCH_FUNCTION_FRAME_POOL_U16_SCALAR_SELECTOR)
    thunk_switch_selector = args.switch_data_profile if switch_data_thunks.selected(args.switch_data_profile) else None
    thunk_frame = bool(thunk_switch_selector) and switch_data_thunks.framed(thunk_switch_selector)
    pool_switch_profile = args.switch_data_profile in (
        SWITCH_POOL_U16_SCALAR_SELECTOR, pool_switch_frame.SELECTOR,
        SWITCH_FUNCTION_POOL_U16_SCALAR_SELECTOR, SWITCH_FUNCTION_FRAME_POOL_U16_SCALAR_SELECTOR)
    pool_frame_profile = thunk_frame or args.switch_data_profile in (
        pool_switch_frame.SELECTOR, pool_switch_frame.FIXED_SELECTOR, SWITCH_FUNCTION_FRAME_U16_SCALAR_SELECTOR,
        SWITCH_FUNCTION_FRAME_POOL_U16_SCALAR_SELECTOR)
    # the compile runs in a shell (possibly inside WSL), so give it a POSIX path
    runner = Runner(args.cc, args.wsl, args.wsl_path,
                    timeout=software_double.REPLAY_TIMEOUT if double_profile or thunk_profile else None)
    original = None
    unit, unit_finding = UnitDiagnostics(addr), None
    # The strict link's refusal when main relinked a thunk beside the owner's table (owner_switch_thunk_profile).
    frame_thunks_link = None
    # The strict link's refusal when main relinked function literals beside the owner's table
    # (owner_switch_literal_profile).
    switch_literals_link = None
    # The compiler runtime of the plain runtime branch main took, if any: that branch's stack-alias refusal is
    # marked for the division leaf retry (signed_remainder_leaf_profile.RuntimeWalkRefusal).
    runtime_branch = None
    remainder_leaf.NOTES.clear()
    try:
        with runner.workspace() as workspace:
            object_data, text_data, original = compile_object(
                runner, workspace, argparse.Namespace(**{**vars(args), "unit_diagnostics": unit}), ROOT, addr,
                src_rel, thumb)
            if unit_context is not None:
                object_data, text_data, original, unit_orphan = library_units.exclude_orphan_constants(
                    runner, workspace, args, object_data, addr, rom, mapping, data_mapping, empty_index)
            if remainder_leaf.active():
                remainder_leaf.namespace(runner.read_binary(f"{workspace}/f.i").decode("utf-8"))
            calls = {}
            data_relocations = {}
            function_relocations = {}
            switch_relocations = {}
            udivsi3_bindings = {}
            modsi3_bindings = {}
            divsi3_bindings = {}
            umodsi3_bindings = {}
            ashldi3_bindings = {}
            float_bindings = {}
            float_evidence = None
            shift_evidence = None
            shift_profile = ashldi3
            shift_options = {}
            quotient_evidence = None
            remainder_evidence = None
            division_evidence = None
            unsigned_remainder_evidence = None
            address_manifest = None
            data_buffer_schema = data_buffer_evidence = None
            switch_evidence = None
            preloaded_profile = False
            spin_evidence = None
            double_evidence = None
            double_switch_relocations = {}
            thunk_evidence = None
            dma_fills = None
            return_scratch = None
            self_sites = frozenset()
            # readonly_initializer_profile: the default route collects a `.rodata` binding here.
            readonly_binding = {} if default_call_route(args, unit_context) else None
            if thunk_profile:
                got, calls, function_relocations, data_relocations = function_thunk.object_bytes(
                    runner, workspace, args, original, addr, mapping, rom, data_mapping,
                    selector=args.function_address_profile)
                linked_profile = True
            elif double_profile:
                got, calls, double_bindings = software_double.object_bytes(
                    runner, workspace, args, original, addr, mapping, rom, function_index,
                    data_mapping=data_mapping, data_relocations=data_relocations,
                    switch_relocations=double_switch_relocations)
                linked_profile = True
            elif spin_profile:
                if not thumb:
                    raise ValueError("inert spins require Thumb mode")
                got, calls = inert_spin.object_bytes(runner, workspace, args, original, addr, mapping, rom,
                                                     data_mapping=data_mapping, data_relocations=data_relocations)
                linked_profile = bool(calls)
            elif original["relocations"]:
                if not thumb:
                    raise ValueError("linked profile supports only Thumb callers")
                if thunk_switch_selector:
                    function_thunk.namespace(runner.read_binary(f"{workspace}/f.i").decode("utf-8"))
                def link(owner_switch_thunks, owner_switch_literals=False):
                    # Each link fills the collections afresh: a refused strict link may have filled some, and
                    # its read-only initialiser binding (an empty dict on the default route) is its own.
                    for collection in (function_relocations, switch_relocations, udivsi3_bindings, modsi3_bindings,
                                       divsi3_bindings, umodsi3_bindings, ashldi3_bindings, float_bindings):
                        collection.clear()
                    binding = None if readonly_binding is None else {}
                    return (*link_calls(runner, workspace, args, original,
                                      addr, mapping, len(rom), rom, data_mapping,
                                      function_relocations, switch_relocations,
                                      allow_switch_data=True,
                                      udivsi3_bindings=udivsi3_bindings,
                                      allow_preloaded_switch=True,
                                      modsi3_bindings=modsi3_bindings,
                                      divsi3_bindings=divsi3_bindings,
                                      umodsi3_bindings=umodsi3_bindings,
                                      ashldi3_bindings=ashldi3_bindings,
                                      ashldi3_index=empty_index,
                                      float_bindings=float_bindings, float_index=empty_index,
                                      allow_self_call=True,
                                      switch_interposed_pool=pool_switch_profile,
                                      switch_function_literals=function_switch_profile,
                                      switch_thunks=thunk_switch_selector,
                                      function_literal_thunks=default_call_route(args, unit_context),
                                      readonly_initializer=binding,
                                      owner_switch_thunks=owner_switch_thunks,
                                      owner_switch_tables=True,
                                      owner_switch_literals=owner_switch_literals), binding)
                try:
                    got, calls, data_relocations, readonly_binding = link(False)
                except ValueError as link_error:
                    # A thunk beside the owner's own table: relinked only for the owner switch frame thunks
                    # schema, which this attempt must then reach (checked below); otherwise this refusal stands.
                    if owner_thunks.link_retries(link_error, default_call_route(args, unit_context),
                                                 switch_relocations, thunk_switch_selector,
                                                 function_relocations):
                        frame_thunks_link = link_error
                        got, calls, data_relocations, readonly_binding = link(True)
                    elif owner_literals.link_retries(link_error, default_call_route(args, unit_context),
                                                     switch_relocations, thunk_switch_selector,
                                                     function_relocations, original):
                        # Function literals beside the owner's own table: relinked only for the owner switch on
                        # the function-literal proof, which this attempt must then reach (checked below).
                        switch_literals_link = link_error
                        got, calls, data_relocations, readonly_binding = link(False, True)
                    else:
                        raise
                linked_profile = bool(calls)
                self_sites = frozenset(site for site, target in calls.items() if target == addr)
            else:
                got = function_bytes(object_data, text_data, f"func_{addr:08X}", addr, thumb)
            if args.switch_data_profile and (
                    not switch_relocations or not data_relocations or
                    bool(function_relocations) != function_switch_profile or
                    any((float_bindings, ashldi3_bindings, umodsi3_bindings, divsi3_bindings,
                         modsi3_bindings, udivsi3_bindings))):
                raise ValueError("u16 switch-data requires a mapped local switch without other runtimes; "
                                 "function literals require and are required by a function-literal selector")
            if self_sites and (float_bindings or ashldi3_bindings or umodsi3_bindings or divsi3_bindings or
                               modsi3_bindings or udivsi3_bindings or switch_relocations or function_relocations or
                               args.signed_quotient_profile or args.unsigned_quotient_profile or
                               args.switch_data_profile or
                               any(t in RUNTIME_HELPERS.values() for t in calls.values())):
                raise ValueError("self calls are admitted only on the plain direct-call path")
            buffer_proof = BufferCallProof(rom, mapping if calls else None, loop_replay=True,
                                           bios_wrappers=True)
            if thunk_profile:
                if args.function_address_profile == function_thunk.UMOD_R1_SELECTOR:
                    from umod_r1_thunk_profile import prove
                    _, verified_instructions = prove(got, addr, rom, mapping, function_index, calls)
                elif args.function_address_profile in function_thunk.UNSIGNED_SELECTORS:
                    from unsigned_thunk_profile import prove as prove_unsigned_thunks
                    unsigned_proof, verified_instructions = prove_unsigned_thunks(got, addr, rom, mapping,
                        function_index, calls, selector=args.function_address_profile)
                else:
                    verified_instructions = verify_leaf_instructions(got, addr, True, calls,
                        function_thunk_context={"interposed_words": function_thunk.pool_words(args.function_address_profile)}
                            if function_thunk.is_versioned(function_thunk.pool_words(args.function_address_profile))
                            else {})
                thunk_evidence = function_thunk.make_manifest(calls, function_relocations, data_relocations,
                                                             addr, rom, data_mapping, verified_instructions,
                                                             selector=args.function_address_profile,
                    frame_proof=unsigned_proof if args.function_address_profile in function_thunk.UNSIGNED_PROOF_SELECTORS else None)
                verified_instructions = function_thunk.verify(got, addr, rom, mapping, function_index,
                                                               data_mapping, thunk_evidence)
            elif double_profile:
                context = {"spins": []}
                try:
                    verified_instructions = verify_leaf_instructions(
                        got, addr, True, calls, double_context=(rom, mapping, function_index, double_bindings) +
                            ((True,) if remainder_target_profile else ()),
                        switch_relocations=double_switch_relocations or None)
                except ValueError as error:
                    if str(error) != "reachable control-flow region has no path to a verified return":
                        raise
                    context = {}
                    verified_instructions = verify_leaf_instructions(
                        got, addr, True, calls, double_context=(rom, mapping, function_index, double_bindings) +
                            ((True,) if remainder_target_profile else ()),
                        inert_spin_context=context, switch_relocations=double_switch_relocations or None)
                double_evidence = software_double.make_manifest(calls, addr, double_bindings, verified_instructions,
                                                                 literals=data_relocations, data_mapping=data_mapping,
                                                                 spins=context["spins"], remainder_target=remainder_target_profile,
                    switch=software_double.switch_record(got, addr, double_switch_relocations))
                verified_instructions = software_double.verify(
                    got, addr, rom, mapping, function_index, double_evidence, data_mapping=data_mapping)
            elif spin_profile:
                context = {"tails": [], "loop": None}
                verified_instructions = verify_leaf_instructions(got, addr, True, calls,
                                                                  inert_spin_context=context)
                spin_evidence = inert_spin.make_manifest(calls, addr, verified_instructions, context,
                                                         data_relocations, data_mapping)
                verified_instructions = inert_spin.verify(got, addr, rom, mapping, function_index, spin_evidence,
                                                          data_mapping=data_mapping)
            elif float_bindings:
                software_float.fixed_configuration(args)
                verified_instructions = verify_leaf_instructions(
                    got, addr, True, calls, float_context=(rom, mapping, empty_index, float_bindings))
                float_evidence = software_float.make_manifest(calls, addr, float_bindings,
                                                               data_relocations, data_mapping, verified_instructions)
                verified_instructions = software_float.verify(
                    got, addr, rom, mapping, empty_index, data_mapping, float_evidence)
            elif ashldi3_bindings:
                shift_profile = ashldi3.for_bindings(ashldi3_bindings)
                if unit_context is not None and shift_profile.NAME == "lshrdi3":
                    if not shift_profile.unit_owner(unit_context["unit"], addr, unit_orphan):
                        raise ValueError("unit lshrdi3 requires the approved dp-bit pack_d caller")
                    shift_options["unit_context"] = unit_context
                shift_profile.fixed_configuration(args, **shift_options)
                verified_instructions = verify_leaf_instructions(
                    got, addr, True, calls, ashldi3_context=(rom, mapping, empty_index, ashldi3_bindings))
                shift_evidence = shift_profile.make_manifest(calls, addr, ashldi3_bindings,
                                                       data_relocations, data_mapping, verified_instructions)
                verified_instructions = shift_profile.verify(
                    got, addr, rom, mapping, empty_index, data_mapping, shift_evidence)
            elif umodsi3_bindings:
                runtime_branch = "__umodsi3"
                umodsi3.fixed_configuration(args)
                divisors = {}
                verified_instructions = verify_leaf_instructions(
                    got, addr, True, calls,
                    umodsi3_context=(rom, mapping, umodsi3_bindings, divisors))
                objects = parse_data_symbols(data_mapping) if data_relocations else {}
                unsigned_remainder_evidence = {
                    "runtime": umodsi3.RUNTIME,
                    "calls": [[site - addr, umodsi3_bindings.get(site, f"func_{target:08X}")]
                              for site, target in sorted(calls.items())],
                    "divisors": [[site - addr, divisor] for site, divisor in sorted(divisors.items())],
                    "data": [[offset, name, value - objects[name]]
                             for offset, (name, value) in sorted(data_relocations.items())],
                    "frame": uses_stack_frame(verified_instructions)}
                verified_instructions = umodsi3.verify(
                    got, addr, rom, mapping, data_mapping, unsigned_remainder_evidence)
            elif divsi3_bindings:
                runtime_branch = "__divsi3"
                if (args.cc, args.cpp, args.assembler, args.objcopy, args.linker, args.flags) != \
                        (DEFAULT_CC, DEFAULT_CPP, DEFAULT_AS, DEFAULT_OBJCOPY, DEFAULT_LD, DEFAULT_FLAGS):
                    raise ValueError("signed quotient requires the fixed approved toolchain configuration")
                divisors = {}
                try:
                    verify_leaf_instructions(got, addr, True, calls,
                                             divsi3_context=(rom, mapping, divsi3_bindings, divisors),
                                             signed_quotient_profile=args.signed_quotient_profile,
                                             switch_relocations=switch_relocations or None)
                except ValueError as error:
                    # kit #383 admits __divsi3 beside the owner's own table at link time, and this branch proves
                    # only a frameless caller and the fixed table layout. On a plain run its refusal of a table
                    # owner is the division leaf retry's (signed_remainder_leaf_profile.QUOTIENT_SWITCH_EXCLUSION).
                    if not switch_relocations or args.signed_quotient_profile is not None or \
                            not (remainder_leaf.POLICY.enabled and remainder_leaf.DIVISION.enabled):
                        raise
                    raise ValueError(f"{remainder_leaf.QUOTIENT_SWITCH_EXCLUSION}: {error}") from None
                quotient_evidence = {
                    "runtime": divsi3.RUNTIME,
                    "calls": [[site - addr, divsi3_bindings.get(site, f"func_{target:08X}")]
                              for site, target in sorted(calls.items())],
                    "divisors": [[site - addr, divisor] for site, divisor in sorted(divisors.items())]}
                if args.signed_quotient_profile is not None:
                    quotient_evidence["frame"] = True
                if switch_relocations:
                    quotient_evidence["switch"] = switch_layout(got, addr, switch_relocations)
                verified_instructions = verify_divsi3(got, addr, rom, mapping, quotient_evidence,
                                                       selector=args.signed_quotient_profile)
            elif modsi3_bindings:
                runtime_branch = "__modsi3"
                verified_instructions = verify_leaf_instructions(
                    got, addr, True, calls, modsi3_context=(rom, mapping, modsi3_bindings))
                if set(modsi3_bindings.values()) == {"__modsi3"}:
                    objects = parse_data_symbols(data_mapping) if data_relocations else {}
                    remainder_evidence = {
                        "runtime": modsi3.RUNTIME,
                        "calls": [[site - addr, modsi3_bindings.get(site, f"func_{target:08X}")]
                                  for site, target in sorted(calls.items())],
                        "operands": [[site - addr, "signed16", "nonzero"]
                                     for site in sorted(modsi3_bindings)],
                        "data": [[offset, name, value - objects[name]]
                                 for offset, (name, value) in sorted(data_relocations.items())]}
                    verified_instructions = verify_modsi3(
                        got, addr, rom, mapping, data_mapping, remainder_evidence)
            elif udivsi3_bindings:
                runtime_branch = "__udivsi3"
                divisors = {}
                verify_leaf_instructions(got, addr, True, calls,
                                         udivsi3_context=(rom, mapping, divisors),
                                         unsigned_quotient_profile=args.unsigned_quotient_profile)
                division_evidence = {
                    "calls": [[site - addr, udivsi3_bindings.get(site, f"func_{target:08X}")]
                              for site, target in sorted(calls.items())],
                    "runtime": UDIVSI3_RUNTIME,
                    "divisors": [[site - addr, divisor] for site, divisor in sorted(divisors.items())]}
                if args.unsigned_quotient_profile is not None:
                    division_evidence["frame"] = True
                verified_instructions = verify_udivsi3(
                    got, addr, rom, mapping, division_evidence, selector=args.unsigned_quotient_profile)
            elif switch_relocations:
                thunk_names = {target: name for name, target in function_thunk.ALIASES.items()}
                declared = None
                switch_evidence = {
                    "calls": [[site - addr, f"func_{target:08X}"]
                              for site, target in sorted(calls.items())
                              if not (thunk_switch_selector and target in thunk_names)],
                    "switch": selected_switch_layout(got, addr, switch_relocations,
                                                     data_relocations if data_relocations else None,
                                                     allow_preloaded_switch=True,
                                                     interposed_pool=pool_switch_profile,
                                                     owner_switch_tables=True)}
                preloaded_profile = "preload" in switch_evidence["switch"]
                if data_relocations:
                    objects = parse_data_symbols(data_mapping)
                    switch_evidence["data"] = [
                        [offset, name, value - objects[name]]
                        for offset, (name, value) in sorted(data_relocations.items())]
                    if not preloaded_profile and len(data_relocations) > 1:
                        switch_evidence["data_policy"] = SWITCH_MULTIPLE_DATA_POLICY
                if args.switch_data_profile == typed_switch_frame.SELECTOR:
                    if preloaded_profile:
                        raise ValueError("typed outgoing switch excludes preloaded switches")
                    switch_evidence["data_policy"] = SWITCH_MULTIPLE_DATA_POLICY
                    switch_evidence["frame_policy"] = typed_switch_frame.SELECTOR
                elif args.switch_data_profile:
                    if preloaded_profile:
                        raise ValueError("u16 switch-data excludes preloaded switches")
                    thunk_premises = switch_data_thunks.StorePremises() if thunk_switch_selector else None
                    scalar_instructions = verify_leaf_instructions(
                        got, addr, True, calls, switch_relocations=switch_relocations,
                        switch_data_relocations=data_relocations, backward_switch_cases=True,
                        switch_interposed_pool=pool_switch_profile,
                        switch_outgoing_stack=pool_switch_frame.STACK_POLICY if pool_frame_profile else None,
                        switch_outgoing_stack_fixed_pool=pool_frame_profile and not pool_switch_profile,
                        switch_thunks=thunk_switch_selector,
                        engine_track_rom=rom if thunk_switch_selector == music.SELECTOR else None,
                        switch_thunk_premises=thunk_premises)
                    switch_evidence["data_policy"] = SWITCH_MULTIPLE_DATA_POLICY
                    # The argument words of a callee's prototype, from the unit cpp wrote for this compile.
                    declared = control_words.declarations(
                        lambda: runner.read_binary(f"{workspace}/f.i").decode("utf-8"))
                    scalar_records, wide_records, control_records = switch_scalar_word_classes(
                        got, addr, scalar_instructions, switch_evidence["switch"], data_relocations,
                        function_relocations, allow_empty=bool(thunk_switch_selector),
                        bios=(rom, mapping, calls, declared))
                    if scalar_records or wide_records or control_records or not thunk_switch_selector:
                        switch_evidence["scalar_policy"] = SWITCH_U16_SCALAR_POLICY
                        switch_evidence["scalars"] = scalar_records
                    if wide_records:
                        switch_evidence["wide_scalar_policy"] = wide_scalars.POLICY
                        switch_evidence["wide_scalars"] = wide_records
                    if control_records:
                        switch_evidence["control_word_policy"] = control_words.POLICY
                        switch_evidence["control_words"] = control_records
                    if thunk_switch_selector:
                        if thunk_switch_selector == music.SELECTOR:
                            switch_evidence["engine_tracks"] = music.entry_contract(rom, addr, got)
                        switch_evidence["thunk_policy"] = switch_data_thunks.POLICY
                        switch_evidence["thunks"] = [[site - addr, thunk_names[target]]
                                                     for site, target in sorted(calls.items())
                                                     if target in thunk_names]
                        switch_evidence["dependencies"] = function_thunk.dependencies(
                            [record[1] for record in switch_evidence["thunks"]], rom)
                        if thunk_premises.derived:
                            switch_evidence["store_premises"] = switch_data_thunks.premise_manifest(
                                thunk_premises.derived)
                    if pool_switch_profile:
                        switch_evidence["pool_policy"] = SWITCH_POOL_POLICY
                    if pool_frame_profile:
                        switch_evidence["stack_policy"] = pool_switch_frame.STACK_POLICY
                        import local_long_branch_profile as local_long_branch
                        long_branches = local_long_branch.record(scalar_instructions, addr)
                        if long_branches is not None:
                            switch_evidence["local_long_branches"] = long_branches
                    if function_switch_profile:
                        switch_evidence["function_policy"] = SWITCH_FUNCTION_POLICY
                        switch_evidence["functions"] = [[offset, name] for offset, (name, _)
                                                        in sorted(function_relocations.items())]
                if switch_literals_link is not None:
                    # The relinked function literals (owner_switch_literal_profile): never the closed switch walk,
                    # which has no record of a literal; only the owner switch on the function-literal proof.
                    if rom[addr - ROM_BASE:addr - ROM_BASE + len(got)] != got:
                        raise ValueError(owner_literals.BYTES_REFUSAL)
                    if not owner_switch_buffer.retries(switch_evidence, args, calls, data_relocations,
                                                       function_relocations, thumb,
                                                       rom[addr - ROM_BASE:addr - ROM_BASE + len(got)] == got,
                                                       function_literals=True):
                        raise ValueError(owner_literals.SCHEMA_REFUSAL)
                    import default_stack_index_profile as default_index
                    verified_instructions, buffer_proof, data_buffer_schema, data_buffer_evidence = \
                        data_buffer.prove(got, addr, rom, mapping, data_mapping, calls, data_relocations,
                                          function_relocations,
                                          index=inert_spin.index_snapshot(ROOT),
                                          premises=default_index.snapshot(ROOT),
                                          fresh_blocks=fresh_block.snapshot(ROOT),
                                          call_via_premises=call_via_premise.snapshot(ROOT),
                                          watch_bounds=watch_bound.snapshot(ROOT),
                                          switch_relocations=switch_relocations,
                                          readonly_initializer=readonly_binding or None,
                                          owner_switch_literals=True, root=ROOT)
                elif preloaded_profile:
                    verified_instructions, _ = verify_preloaded_switches(
                        got, addr, rom, mapping, data_mapping, switch_evidence)
                else:
                    try:
                        verified_instructions, _ = verify_switches(
                            got, addr, rom, mapping, switch_evidence,
                            data_mapping=data_mapping if data_relocations else None, declared=declared)
                    except ValueError as switch_error:
                        if not owner_switch_buffer.retries(switch_evidence, args, calls, data_relocations,
                                                           function_relocations, thumb,
                                                           rom[addr - ROM_BASE:addr - ROM_BASE + len(got)] == got):
                            raise
                        # The owner's own guarded table, under the typed-data version-2 buffer proof.  Its
                        # callees' stack-index retries read the reviewed premise file, its callee walks the
                        # reviewed call-via premise file and its store-bound retry the reviewed store-bound file,
                        # as the report's replay (data_buffer_profile.verify_source) does.
                        import default_stack_index_profile as default_index
                        import store_bound_premise_profile as store_bound
                        try:
                            verified_instructions, buffer_proof, data_buffer_schema, data_buffer_evidence = \
                                data_buffer.prove(got, addr, rom, mapping, data_mapping, calls, data_relocations,
                                                  index=inert_spin.index_snapshot(ROOT),
                                                  premises=default_index.snapshot(ROOT),
                                                  store_bound_premises=store_bound.snapshot(ROOT),
                                                  call_via_premises=call_via_premise.snapshot(ROOT),
                                                  watch_bounds=watch_bound.snapshot(ROOT),
                                                  switch_relocations=switch_relocations,
                                                  readonly_initializer=readonly_binding or None,
                                                  frame_thunks=frame_thunks_link is not None, root=ROOT)
                        except ValueError as owner_error:
                            raise ValueError(f"{switch_error}; owner-switch data-buffer proof: "
                                             f"{owner_error}") from owner_error
            elif unit_context is not None and addr == 0x08142000:
                import flash_retry_programmer as flash_profile
                flash_profile.check_source(ROOT)
                verified_instructions, flash_evidence = flash_profile.native_proof(
                    got, rom, mapping, empty_index, data_mapping, calls, data_relocations, function_relocations,
                    unit_context, unit_orphan)
            elif unit_context is not None and addr in (0x081418C0, 0x08141EB8, 0x08141F2C, 0x08142160):
                if addr == 0x081418C0:
                    import flash_read_id as flash_profile
                elif addr == 0x08141EB8:
                    import flash_chip_erase as flash_profile
                elif addr == 0x08142160:
                    import flash_sector_programmer as flash_profile
                    flash_profile.check_source(ROOT)
                else:
                    import flash_sector_erase as flash_profile
                verified_instructions, flash_evidence = flash_profile.native_proof(
                    got, rom, mapping, empty_index, data_mapping, calls, data_relocations, unit_context, unit_orphan)
            elif function_relocations:
                objects = parse_data_symbols(data_mapping) if data_relocations else {}
                address_manifest = {
                    "calls": [[site - addr, f"func_{target:08X}"]
                              for site, target in sorted(calls.items())],
                    "data": [[offset, name, value - objects[name]]
                             for offset, (name, value) in sorted(data_relocations.items())],
                    "functions": [[offset, name] for offset, (name, value)
                                  in sorted(function_relocations.items())]}
                try:
                    verified_instructions, _ = verify_function_addresses(
                        got, addr, rom, mapping, data_mapping, address_manifest)
                except ValueError as address_error:
                    import default_stack_index_profile as default_index
                    try:
                        if data_relocations:
                            # Typed objects beside the function-buffer proof.
                            verified_instructions, buffer_proof, data_buffer_schema, data_buffer_evidence = \
                                data_buffer.prove(got, addr, rom, mapping, data_mapping, calls,
                                                  data_relocations, function_relocations,
                                                  index=empty_index, premises=default_index.snapshot(ROOT),
                                                  fresh_blocks=fresh_block.snapshot(ROOT),
                                                  call_via_premises=call_via_premise.snapshot(ROOT),
                                                  watch_bounds=watch_bound.snapshot(ROOT),
                                                  readonly_initializer=readonly_binding or None, root=ROOT)
                        else:
                            # The buffer proof binds a call-via call by its canonical thunk name (T1);
                            # a manifest without one is the frameless proof's, unchanged.
                            # A summarised runtime site keeps its compiler name (data_buffer.call_name).
                            buffer_manifest = dict(address_manifest, calls=[
                                [site - addr, remainder_leaf.entries()[target]
                                 if remainder_leaf.hosts_literals() and target in remainder_leaf.entries() else
                                 next((name for name, value in function_thunk.ALIASES.items()
                                       if value == target), f"func_{target:08X}")]
                                for site, target in sorted(calls.items())])
                            verified_instructions, buffer_proof = verify_function_buffers(
                                got, addr, rom, mapping, buffer_manifest, default_index.snapshot(ROOT),
                                fresh_block.snapshot(ROOT), call_via_premise.snapshot(ROOT),
                                watch_bounds=watch_bound.snapshot(ROOT),
                                leaf_index=empty_index if remainder_leaf.hosts_literals() else None, root=ROOT)
                            address_manifest = buffer_manifest
                    except ValueError as buffer_error:
                        raise ValueError(f"{address_error}; "
                                         f"{'function-data-buffer' if data_relocations else 'function-buffer'} "
                                         f"proof: {buffer_error}") from buffer_error
            else:
                # The one policy object for immediate DMA fills (kit #239); each later walk takes a
                # fresh one only when this one exists.
                dma_fills = dma_fill.Fills(rom, dma_fill_premise.snapshot(ROOT)) if thumb else None
                # Kit #538: R2/R3 frame addresses at a return, under the discarded-exit-scratch premise.
                return_scratch = return_scratch_profile.ReturnScratch()
                try:
                    verified_instructions = (
                        # The #350 callee walk runs here too, recording its premises with the
                        # (otherwise unused) buffer proof, whose report lines state them.
                        verify_leaf_instructions(got, addr, thumb, calls, self_calls=self_sites,
                                                 callee_watch=buffer_proof,
                                                 return_scratch=return_scratch) if self_sites else
                        verify_leaf_instructions(got, addr, thumb, calls, buffer_proof=buffer_proof,
                                                 incoming_narrow_reads=thumb, dma_fills=dma_fills,
                                                 return_scratch=return_scratch))
                except ValueError as first_error:
                    if not thumb or self_sites:
                        raise
                    if not calls and mapping is None:
                        raise                        # a stack-buffer report binds the function map
                    return_scratch = None            # the stack-argument walks refuse R0-R3 themselves
                    import default_stack_index_profile as default_index
                    import store_bound_premise_profile as store_bound
                    # One fresh recorder per walked proof: the stack-argument walk, the default retries
                    # (stack index, closure slots) and the store-bound retry's passes (kept with their
                    # proofs, so ids stay unique).
                    walk_fills = {}
                    fills_for = lambda proof: walk_fills.setdefault(
                        id(proof), (proof, dma_fill.Fills(rom, dma_fill_premise.snapshot(ROOT))
                                    if dma_fills is not None else None))[1]
                    # The reviewed fresh-block entries go only where call-via targets do (fresh_block_profile).
                    default_route = default_call_route(args, unit_context)
                    stack_buffer_proof = lambda: BufferCallProof(
                        rom, mapping, stack_arguments=True, loop_replay=True, bios_wrappers=True,
                        copy_helper_index=inert_spin.index_snapshot(ROOT),
                        switch_callee_index=inert_spin.index_snapshot(ROOT), dead_registers=True,
                        call_via_targets=default_route, forward_slots=True,
                        fresh_blocks=fresh_block.snapshot(ROOT) if default_route else None,
                        stack_index_premises=default_index.snapshot(ROOT),
                        call_via_premises=call_via_premise.snapshot(ROOT) if default_route else None,
                        watch_bounds=watch_bound.snapshot(ROOT) if default_route else None)
                    # A frame-buffer owner's R2/R3 exit scratch (function_literal_exit_scratch_profile).
                    stack_buffer_walk = lambda proof: function_exit.walk(
                        proof, got, addr, mapping, lambda: verify_leaf_instructions(
                            got, addr, thumb, calls, buffer_proof=proof, incoming_narrow_reads=True,
                            dma_fills=fills_for(proof)), kind=function_exit.FRAME)
                    if calls:
                        # The default retries (default_stack_index_profile, closure_slot_profile), then
                        # the reviewed store-bound retry (store_bound_premise_profile).
                        verified_instructions, buffer_proof = store_bound.walk(
                            stack_buffer_proof, stack_buffer_walk, got, addr, default_index.snapshot(ROOT),
                            store_bound.snapshot(ROOT), root=ROOT)
                    elif r12_join.triggered(first_error, got, addr, calls) is not None:
                        # A call-free body refused only at a join where IP holds its own frame address on
                        # one path, dead to the returns: the stack-argument walk (r12_exit_join_profile).
                        verified_instructions, buffer_proof = r12_join.retry(
                            first_error, stack_buffer_walk, stack_buffer_proof, got, addr, calls, rom, ROOT)
                    else:
                        # A call-free body has no buffer call to inspect: only the stack-index retry.
                        verified_instructions, buffer_proof = default_index.retry(
                            first_error, stack_buffer_walk, stack_buffer_proof, got, addr,
                            default_index.snapshot(ROOT))
                    dma_fills = fills_for(buffer_proof)
                if thumb and data_relocations and buffer_proof.buffer_evidence():
                    # Typed objects beside the version-2 buffer proof, rerun as one composed proof.
                    import default_stack_index_profile as default_index
                    dma_fills = dma_fill.Fills(rom, dma_fill_premise.snapshot(ROOT)) if dma_fills is not None else None
                    import store_bound_premise_profile as store_bound
                    verified_instructions, buffer_proof, data_buffer_schema, data_buffer_evidence = \
                        data_buffer.prove(got, addr, rom, mapping, data_mapping, calls, data_relocations,
                                          index=inert_spin.index_snapshot(ROOT), dma_fills=dma_fills,
                                          premises=default_index.snapshot(ROOT),
                                          store_bound_premises=store_bound.snapshot(ROOT),
                                          fresh_blocks=fresh_block.snapshot(ROOT),
                                          call_via_premises=call_via_premise.snapshot(ROOT),
                                          watch_bounds=watch_bound.snapshot(ROOT),
                                          readonly_initializer=readonly_binding or None, root=ROOT)
            if readonly_binding and data_buffer_evidence is None:
                raise ValueError("a read-only initialiser is admitted only with data-buffer evidence")
            if args.signed_quotient_profile is not None and quotient_evidence is None:
                raise ValueError("framed signed quotient requires canonical __divsi3 ELF calls")
            if args.unsigned_quotient_profile is not None and division_evidence is None:
                raise ValueError("framed unsigned quotient requires canonical __udivsi3 ELF calls")
            verify_data_literals(verified_instructions, addr, data_relocations)
            function_thunk.verify_literal_bindings(got, addr, verified_instructions, calls,
                                                    mapping, function_relocations)
            # The thunk profile already applied this with its switch table pointer.
            if not thunk_profile and any(function_thunk.reserved(target) for target in calls.values()):
                function_thunk.verify_own_span_literals(
                    got, addr, verified_instructions,
                    switch_evidence["switch"]["literal"] if thunk_switch_selector else
                    owner_thunks.table_pointer(buffer_proof))
            # The retried link (owner_switch_thunk_profile.link_retries) admits nothing but this schema.
            if frame_thunks_link is not None and data_buffer_schema != data_buffer.OWNER_SWITCH_FRAME_THUNKS_SCHEMA:
                raise ValueError("the relinked thunk beside the owner's table requires the owner switch frame "
                                 "thunks schema")
            # The relinked function literals (owner_switch_literal_profile.link_retries) admit nothing else.
            if switch_literals_link is not None and not (
                    data_buffer_schema == data_buffer.FUNCTION_SCHEMA and
                    owner_literals.replays(data_buffer_schema, data_buffer_evidence)):
                raise ValueError(owner_literals.SCHEMA_REFUSAL)
            # data_buffer.prove returns the owner switch frame schema only for the walk it admits without one.
            if buffer_proof.stack_arguments and not buffer_proof.buffer_evidence() and \
                    data_buffer_schema not in data_buffer.FRAME_SCHEMAS:
                raise ValueError("stack-buffer evidence requires an inspected buffer call")
            if buffer_proof.buffer_evidence() and data_relocations and data_buffer_evidence is None:
                raise ValueError("buffer-call evidence does not support data relocations")
            if buffer_proof.buffer_evidence() and len(buffer_proof.span(addr)) != len(got):
                raise ValueError("buffer caller requires an exact complete mapped span")
            if dma_fills is not None and dma_fills.records and buffer_proof.buffer_evidence() and \
                    data_buffer_evidence is None:
                raise ValueError("DMA fill records require the plain frame, call, data or data-buffer schemas")
            if dma_fills is not None and dma_fills.records and not uses_stack_frame(verified_instructions):
                # render_report writes the block after the stack-frame line; refuse here, before writing
                raise ValueError("DMA fill records require the stack-frame line")
            if data_buffer_evidence is None and remainder_leaf.summary_only_evidence(buffer_proof) and \
                    not uses_stack_frame(verified_instructions):
                # The stack-buffer schema states the stack frame (render_report, report_matches).
                raise ValueError("summarised runtime evidence requires the stack-frame line")
            if remainder_leaf.active():
                remainder_leaf.require_summarised(buffer_proof, calls)
            if return_scratch is not None and return_scratch.sites and (
                    buffer_proof.buffer_evidence() or data_buffer_evidence is not None or
                    not uses_stack_frame(verified_instructions)):
                # Only the plain framed schemas state the premise (render_report, plain_report_fields).
                raise ValueError(return_scratch_profile.ESCAPE)
    except Exception as e:                       # noqa: BLE001
        if frame_thunks_link is not None:
            # The relinked attempt refused: the strict link's refusal comes first, then why.
            e = ValueError(f"{frame_thunks_link}; owner-switch frame thunks: {e}")
        if switch_literals_link is not None:
            # The relinked function literals refused: the strict link's refusal comes first, then why.
            e = owner_literals.refusal(switch_literals_link, e)
        if runtime_branch is not None:
            # A plain runtime branch refused: its exact stack-alias refusal is the retry's trigger.
            e = remainder_leaf.runtime_walk(e, runtime_branch)
        if remainder_leaf.active():
            sys.exit(f"compile failed:\n{e}")
        routed = addressed_signed_runtime.COMPILER_THUNKS_POLICY
        leaf = remainder_leaf.POLICY
        # Read from this run's own walk, before the compiler-thunk route walks the owner again.
        opens = leaf.applies_open(args, gate, original)
        if routed.applies(args, gate, original):
            if not leaf.applies(args, gate, original, e) and not opens:
                return selector_issue(routed.issue(e), unit)
            # The signed remainder leaf retry runs only after the compiler-thunk route refused.
            try:
                return selector_issue(routed.issue(e), unit)
            except SystemExit as stop:
                if leaf.applies(args, gate, original, e) and leaf.routed_refusal(stop, e):
                    return leaf.retry(main, stop.code, addr, ROOT)
                # The open mode, too, runs only after that route refused.
                if not opens or not leaf.routed_refusal(stop, e):
                    raise
                return leaf.retry_open(main, stop.code, addr, ROOT)
        if leaf.applies(args, gate, original, e):
            return leaf.retry(main, f"compile failed:\n{e}", addr, ROOT)
        if opens:
            return leaf.retry_open(main, f"compile failed:\n{e}", addr, ROOT)
        sys.exit(f"compile failed:\n{e}")

    if len(got) < span:
        sys.exit(f"compiled symbol is shorter than the indexed span: {len(got)} < {span}")
    # The row is only a lower bound: the whole compiled symbol is compared.
    row_end, span = addr + span, len(got)
    # A run that only assumed the claims of a missing reviewed entry ends here: no verdict, no report.
    division_premise.finish(got == rom[addr - ROM_BASE: addr - ROM_BASE + span])
    framed_profile = thumb and uses_stack_frame(verified_instructions)
    # A data-buffer report binds the data symbol map even for an owner switch with no typed object
    # (owner_switch_buffer_profile.OWNER_SWITCH_UNTYPED): the map decides which words could be typed.
    data_profile = bool(data_relocations) or data_buffer_evidence is not None
    schema = LINKED_SCHEMA if linked_profile else SCHEMA
    if data_profile:
        schema = FRAMED_DATA_SCHEMA if framed_profile else DATA_SCHEMA
    elif framed_profile:
        schema = FRAMED_LINKED_SCHEMA if linked_profile else FRAMED_SCHEMA
    if buffer_proof.buffer_evidence():
        schema = STACK_BUFFER_SCHEMA if buffer_proof.stack_arguments else BUFFER_SCHEMA
    if function_relocations:
        schema = (FUNCTION_BUFFER_SCHEMA if buffer_proof.buffer_evidence() else
                  FRAMED_FUNCTION_ADDRESS_SCHEMA if framed_profile else FUNCTION_ADDRESS_SCHEMA)
    if data_buffer_evidence is not None:
        schema = data_buffer_schema
    if switch_relocations and quotient_evidence is None and buffer_proof.owner_switch is None:
        schema = (PRELOADED_SWITCH_SCHEMA if preloaded_profile else
                  switch_data_thunks.SCHEMAS[thunk_switch_selector] if "thunk_policy" in switch_evidence else
                  typed_switch_frame.SCHEMA if "frame_policy" in switch_evidence else
                  (SWITCH_FUNCTION_FRAME_POOL_U16_SCALAR_SCHEMA if "pool_policy" in switch_evidence else
                   SWITCH_FUNCTION_FRAME_U16_SCALAR_SCHEMA)
                  if "stack_policy" in switch_evidence and "function_policy" in switch_evidence else
                  pool_switch_frame.schema(switch_evidence) if "stack_policy" in switch_evidence else
                  (SWITCH_FUNCTION_POOL_U16_SCALAR_SCHEMA if "pool_policy" in switch_evidence else
                   SWITCH_FUNCTION_U16_SCALAR_SCHEMA) if "function_policy" in switch_evidence else
                  SWITCH_POOL_U16_SCALAR_SCHEMA if "pool_policy" in switch_evidence else
                  SWITCH_U16_SCALAR_SCHEMA if "scalar_policy" in switch_evidence else
                  SWITCH_MULTIPLE_DATA_SCHEMA if "data_policy" in switch_evidence else
                  SWITCH_DATA_SCHEMA if data_profile else SWITCH_SCHEMA)
    if udivsi3_bindings:
        schema = udivsi3_schema(args.unsigned_quotient_profile)
    if remainder_evidence is not None:
        schema = modsi3.SCHEMA
    if quotient_evidence is not None:
        schema = divsi3.schema(args.signed_quotient_profile, "switch" in quotient_evidence)
    if float_evidence is not None:
        schema = software_float.SCHEMA
    if shift_evidence is not None:
        schema = shift_profile.UNIT_SCHEMA if shift_options else shift_profile.SCHEMA
    if unsigned_remainder_evidence is not None:
        schema = umodsi3.SCHEMA
    if spin_profile:
        schema = inert_spin.SCHEMA
    if double_profile:
        schema = software_double.SCHEMA
    if thunk_profile:
        schema = function_thunk.schema_for(args.function_address_profile)
    control_flow = CALL_SUMMARY if linked_profile else "closed leaf CFG"
    if thunk_switch_selector == music.SELECTOR:
        control_flow = music.CONTROL_FLOW
    if preloaded_profile:
        control_flow = PRELOADED_SWITCH_CONTROL_FLOW
    if spin_profile:
        control_flow = inert_spin.control_flow(spin_evidence)
    elif double_profile and "inert_spin" in double_evidence:
        control_flow = inert_spin.CONTROL_FLOW
    if thunk_profile:
        control_flow = function_thunk.CONTROL_FLOW
    if flash_evidence is not None:
        schema = flash_profile.SCHEMA
        control_flow = flash_profile.CONTROL
    print(f"extent    {span} bytes (complete ELF symbol; {control_flow}; no relocations)")
    want = rom[addr - ROM_BASE: addr - ROM_BASE + span]
    got_body = got
    identical = got_body == want

    # a byte-identical compile is only a match if the source is something a
    # developer could plausibly have written
    here = os.path.dirname(os.path.abspath(__file__))
    plaus_path = os.path.join(here, "plausible.py")
    findings = ["plausibility checker is missing"]
    hand_asm_allowed = None
    if os.path.exists(plaus_path):
        lint_targets = [str(path) for path in source_paths(ROOT, addr)]
        try:
            checker_command = [sys.executable, plaus_path, "--quiet", "--addr", f"0x{addr:08X}",
                               "--json"] + lint_targets
            checker_result = (_run_replay_process(checker_command, ROOT, software_double.REPLAY_TIMEOUT)
                              if double_profile or thunk_profile else subprocess.run(checker_command, capture_output=True, text=True))
            findings, hand_asm_allowed = plausibility_result(checker_result, addr)
            if findings and identical and schema == SCHEMA and thumb:
                try:
                    software_double.fixed_configuration(args)
                    empty_body.check_findings(checker_result, ROOT, addr)
                    empty_body.verify_object(object_data, text_data, addr, thumb, rom, mapping, empty_index)
                except (OSError, ValueError, KeyError, TypeError):
                    pass
                else:
                    findings = []
                    empty_profile = True
                    schema = empty_body.SCHEMA
        except (OSError, ValueError, TypeError, RecursionError, subprocess.SubprocessError) as error:
            findings = [f"plausibility checker failed: {error}"]

    plausible = not findings
    if plausible and not volatile_finding:
        unit_finding = unit_compile_check(runner, args, ROOT, addr, src_rel, thumb, unit)
    if plausible and (volatile_finding or unit_finding):
        findings = [volatile_finding or unit_finding]
        plausible = False
    if not plausible:
        volatile_records = []
        trace_records = []
    if source_fingerprint(ROOT, addr) != fingerprint or \
            volatile_source is not None and volatile_source != fingerprint or \
            consistent_source is not None and consistent_source != fingerprint:
        sys.exit("source or headers changed during verification; re-run match.py")
    if empty_profile and (mapping_snapshot(ROOT) != mapping or
                          empty_body.index_snapshot(ROOT) != empty_index or report_rom_path(ROOT) != rom_file):
        sys.exit("empty-body indexes or selected ROM changed during verification; re-run match.py")
    if (linked_profile or data_profile or function_relocations or switch_relocations or spin_profile) and \
            mapping_snapshot(ROOT) != mapping:
        sys.exit("function mapping changed during verification; re-run match.py")
    if data_profile and data_snapshot(ROOT) != data_mapping:
        sys.exit("data symbol mapping changed during verification; re-run match.py")
    if flash_evidence is not None and empty_body.index_snapshot(ROOT) != empty_index:
        sys.exit("flash sector index changed during verification; re-run match.py")
    if unit_context is not None:
        if schema not in library_units.schemas(unit_context["unit"], addr, unit_orphan):
            sys.exit(f"refused: library unit {unit_context['unit'].name} does not admit {schema} at 0x{addr:08X}")
        try:
            library_units.recheck(ROOT, unit_context)
        except ValueError as error:
            sys.exit(f"refused: {error}")
    if (schema == data_buffer.MENU_LIST_SCHEMA or addr == 0x0801A518) and empty_body.index_snapshot(ROOT) != empty_index:
        sys.exit("function index changed during data-buffer verification")
    if schema in (FUNCTION_BUFFER_SCHEMA, *data_buffer.SCHEMAS) and report_rom_path(ROOT) != rom_file:
        sys.exit("selected ROM changed during verification; re-run match.py")
    if spin_profile and (inert_spin.index_snapshot(ROOT) != function_index or report_rom_path(ROOT) != rom_file):
        sys.exit("inert-spin function index or selected ROM changed during verification; re-run match.py")
    if spin_profile and hand_asm_allowed:
        sys.exit("inert spins exclude hand-ASM exceptions")
    if thunk_profile:
        if hand_asm_allowed:
            sys.exit("function thunks exclude hand-ASM exceptions")
        try:
            function_thunk.verify_source(ROOT, addr, got_body, rom, mapping, function_index,
                                         data_mapping, fingerprint, thunk_evidence)
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
            sys.exit(f"function-thunk source replay failed: {error}")
    if double_profile:
        if software_double.index_snapshot(ROOT) != function_index or report_rom_path(ROOT) != rom_file or hand_asm_allowed:
            sys.exit("software-double index/ROM selection changed or hand-ASM exception requested")
        try:
            software_double.verify_source(ROOT, addr, got_body, rom, mapping, function_index,
                                          fingerprint, double_evidence, data_mapping=data_mapping)
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
            sys.exit(f"software-double source replay failed: {error}")
    if float_evidence is not None:
        if software_float.index_snapshot(ROOT) != empty_index or report_rom_path(ROOT) != rom_file or hand_asm_allowed or \
                spin_profile or double_profile or thunk_profile:
            sys.exit("software-float index/ROM selection changed or unsupported profile requested")
        try:
            software_float.verify_source(ROOT, addr, got_body, rom, mapping, empty_index,
                                         data_mapping, fingerprint, float_evidence)
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
            sys.exit(f"software-float source replay failed: {error}")
    if shift_evidence is not None:
        if shift_profile.index_snapshot(ROOT) != empty_index or report_rom_path(ROOT) != rom_file or hand_asm_allowed:
            sys.exit(f"{shift_profile.NAME} index/ROM selection changed or hand-ASM exception requested")
        try:
            shift_profile.verify_source(ROOT, addr, got_body, rom, mapping, empty_index,
                                        data_mapping, fingerprint, shift_evidence, **shift_options)
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
            sys.exit(f"{shift_profile.NAME} source replay failed: {error}")
    if args.signed_quotient_profile is not None:
        if hand_asm_allowed or report_rom_path(ROOT) != rom_file:
            sys.exit("framed signed quotient excludes hand-ASM exceptions and ROM selection changes")
        try:
            verify_divsi3_source(ROOT, addr, got_body, rom, mapping, fingerprint,
                                  quotient_evidence, selector=args.signed_quotient_profile)
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
            sys.exit(f"framed signed quotient source replay failed: {error}")
    if args.unsigned_quotient_profile is not None:
        if hand_asm_allowed or report_rom_path(ROOT) != rom_file:
            sys.exit("framed unsigned quotient excludes hand-ASM exceptions and ROM selection changes")
        try:
            verify_udivsi3_source(ROOT, addr, got_body, rom, mapping, fingerprint,
                                 division_evidence, selector=args.unsigned_quotient_profile)
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
            sys.exit(f"framed unsigned quotient source replay failed: {error}")
    with open(rom_file, "rb") as original:
        if original.read() != rom:
            sys.exit("base ROM changed during verification; re-run match.py")
    exact = identical and plausible and not exploratory
    byte_rows = lcs_align(got_body, want)

    # Byte-identical output from source that no developer would write is not a
    # match.  It is only acceptable at an address the maintainer has explicitly
    # put on the hand-asm allow list, and then it is reported as HAND-ASM so it
    # never counts as a decompilation.
    if exact:
        verdict = "MATCH - byte identical"
    elif identical and exploratory:
        verdict = ("NOT VERIFIED - bytes equal under a non-default toolchain, which is admitted "
                   "only as a library unit's toolchain inside that unit")
    elif identical:
        verdict = ("HAND-ASM (sanctioned) - byte identical, but the source is "
                   "not code a developer would have written"
                   if hand_asm_allowed else
                   "HAND-ASM REQUIRED BUT NOT ALLOWED - byte identical, yet "
                   f"0x{addr:08X} is not on the hand-asm allow list; park it, "
                   "and only the maintainer may add it")
    else:
        verdict = "NOT MATCHING - bytes differ"

    print(f"\ntarget  {want.hex()}")
    print(f"got     {got_body.hex()}"
          + ("" if len(got_body) == span else f"   ({len(got_body)} bytes compiled)"))
    print(f"bytes   {'identical' if identical else 'DIFFER'}")
    if identical and row_end < addr + span:
        print(f"index   the row ends {addr + span - row_end} bytes early, at 0x{row_end:08X}; "
              f"the compared function ends at 0x{addr + span:08X}")
    print(f"source  {'plausible' if plausible else 'IMPLAUSIBLE'}"
          + ("" if plausible or hand_asm_allowed else " (not on the allow list)"))
    for record in volatile_records:
        print(f"volatile{record.removeprefix('* allowlisted volatile').removeprefix(':')}")
    for record in trace_records:
        print(traced_line(record))
    print(f"verdict {verdict}\n")
    if findings:
        print("plausibility findings:")
        for line in findings:
            print(f"  {line}")
    if hand_asm_allowed:
        print(f"\nhand-asm allow entry for 0x{addr:08X}: "
              f"{hand_asm_allowed.get('reason', 'no reason recorded')}")

    lines, same_instr, want_instr = report_listing(verified_instructions, want, addr, span, thumb)
    width = REPORT_LISTING_WIDTH
    print(f"{'compiled':<{width}}rom")
    print(f"{'-' * width}{'-' * 40}")
    for line in lines:
        print(line)

    same_bytes = sum(1 for k, _, _ in byte_rows if k == "same")
    print(f"\n{same_instr}/{want_instr} instructions identical "
          f"({same_bytes}/{len(want)} bytes)")

    if exploratory:
        print("\nno report written: exploration with a non-default toolchain")
    elif not args.no_write or args.check_report and exact:
        label = f".{args.label}" if args.label else ""
        out = os.path.join(ROOT, "docs", "match", f"{addr:08X}{label}.md")
        report_text = render_report(
            addr=addr, label=args.label, src_rel=src_rel, schema=schema, fingerprint=fingerprint,
            compiler=f"{args.cc} {args.flags}", want=want, span=span, got_body=got_body, verdict=verdict,
            same_bytes=same_bytes, listing=lines, plausible=plausible, volatile_records=volatile_records,
            trace_records=trace_records,
            hand_asm_allowed=hand_asm_allowed, findings=findings, flash_evidence=flash_evidence,
            empty_profile=empty_profile, mapping=mapping, empty_index=empty_index, control_flow=control_flow,
            framed_profile=framed_profile, buffer_proof=buffer_proof,
            mapped=bool(linked_profile or data_profile or function_relocations or switch_relocations or spin_profile or
                        buffer_proof.stack_index_retry is not None or buffer_proof.r12_join_retry is not None),
            self_sites=self_sites, data_profile=data_profile, data_mapping=data_mapping,
            data_buffer_evidence=data_buffer_evidence, address_manifest=address_manifest,
            switches=bool(switch_relocations) and quotient_evidence is None and buffer_proof.owner_switch is None,
            switch_evidence=switch_evidence,
            preloaded_profile=preloaded_profile, thunk_switch_selector=thunk_switch_selector,
            float_evidence=float_evidence, rom=rom, shift_evidence=shift_evidence, shift_profile=shift_profile,
            shift_options=shift_options, unsigned_remainder_evidence=unsigned_remainder_evidence,
            udivsi3_bindings=bool(udivsi3_bindings), division_evidence=division_evidence,
            unsigned_quotient_profile=args.unsigned_quotient_profile, remainder_evidence=remainder_evidence,
            quotient_evidence=quotient_evidence, signed_quotient_profile=args.signed_quotient_profile,
            spin_profile=spin_profile, spin_evidence=spin_evidence, function_index=function_index,
            double_profile=double_profile, double_evidence=double_evidence, thunk_profile=thunk_profile,
            function_address_profile=args.function_address_profile, thunk_evidence=thunk_evidence,
            unit_context=unit_context, unit_orphan=unit_orphan,
            dma_lines=dma_fills.report_lines() if dma_fills is not None else (),
            scratch_lines=return_scratch.report_lines() if return_scratch is not None else (),
            far_jumps=far_jump.record(verified_instructions, addr))
        if exact:
            # The standing frame premise, on every MATCH of a function that holds a frame word
            # (standing_premise); --check-report compares the report with it.
            try:
                report_text = standing_premise.carry(report_text, ROOT, addr)
            except (OSError, ValueError) as error:
                sys.exit(f"standing frame premise not carried: {error}")
            route_levels.require_named(report_text)
        if args.check_report:
            # what status.py --verify requires of a MATCH: the saved report is exactly the one this run
            # would write (a source that does not match keeps its verdict and compares nothing)
            try:
                with open(out, "rb") as f:
                    saved = f.read()
            except OSError:
                saved = None
            if saved != report_text.encode("utf-8"):
                print(f"\nreport  DIFFERS from the saved {os.path.relpath(out, ROOT)}")
                return 1
            print(f"\nreport  identical to the saved {os.path.relpath(out, ROOT)}")
        else:
            os.makedirs(os.path.dirname(out), exist_ok=True)
            with open(out, "w", encoding="utf-8", newline="\n") as f:
                f.write(report_text)
            print(f"\nwrote {os.path.relpath(out, ROOT)}")
    if exact and emit:
        os.makedirs(os.path.dirname(emit), exist_ok=True)
        created = False
        complete = False
        try:
            with open(emit, "xb") as output:
                created = True
                if output.write(got_body) != len(got_body):
                    raise OSError("incomplete verified symbol write")
            complete = True
        finally:
            if created and not complete:
                os.unlink(emit)
        print(f"emitted {span} verified bytes to {os.path.relpath(emit, ROOT)}")
    return 0 if exact else 1


if __name__ == "__main__":
    try:
        sys.exit(route_levels.run(lambda: iwram_image.with_second_retry(main)))
    except resource_abort.ResourceAbort as abort:
        # Stopped for its memory use: neither a match nor a refusal (its own exit code; rerun).
        sys.exit(resource_abort.leave(abort))
    except ValueError as refusal:
        # Refusal is a deliberate refusal; any other ValueError is reported as
        # an error with its type.  Both exit 1.  FFTA_TRACEBACK=1 restores the
        # traceback (unset, empty and 0 leave it off).
        if os.environ.get("FFTA_TRACEBACK") not in (None, "", "0"):
            raise
        sys.exit(f"refused: {refusal}" if type(refusal) is Refusal else
                 f"error ({type(refusal).__name__}): {refusal} "
                 "(set FFTA_TRACEBACK=1 for a traceback)")
