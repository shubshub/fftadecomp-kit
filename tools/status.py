#!/usr/bin/env python3
"""
status.py - how much of the ROM is actually decompiled.

    python tools/status.py                 # print the block
    python tools/status.py --write         # rewrite it into the decomp README
    python tools/status.py --verify        # recompile every src/*.c first
    python tools/status.py --check         # exit 1 if the README is stale
    python tools/status.py --badges badges # shields.io endpoint JSON

The main metrics count matched functions and the union of their indexed bytes.
Both totals use the same main function index. Overlapping bytes count once.
Regional coverage and library units are available in the expandable breakdown.

Additional verified late-ROM functions and complete-body bytes are reported
separately, without a guessed denominator or whole-ROM completion percentage.

A function counts as matched when src/<addr>.c exists *and* its match report
says the bytes are identical.  --verify recompiles instead of trusting the
report, which is what CI should do.
--write --verify also regenerates the reports so offline checks stay current.
--verify alone and --check never rewrite match reports.  --verify alone holds
each saved report to the text match.py writes now and then to the pins a
replay keys by address (match_evidence.address_pins).

--badges writes functions.json and bytes.json in the shields.io *endpoint*
format, to be published on a `badges` branch and rendered with
img.shields.io/endpoint?url=... .
"""

import argparse
from bisect import bisect_left, bisect_right
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from contextlib import nullcontext
import json
import multiprocessing
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from threading import Lock, active_count
from match_evidence import (report_matches, REPORT_REFUSAL, issued_report_pins, saved_selectors,
                            SWITCH_U16_SCALAR_SCHEMA, SWITCH_U16_SCALAR_SELECTOR,
                            SWITCH_POOL_U16_SCALAR_SCHEMA, SWITCH_POOL_U16_SCALAR_SELECTOR,
                            SWITCH_FUNCTION_U16_SCALAR_SCHEMA, SWITCH_FUNCTION_U16_SCALAR_SELECTOR,
                            SWITCH_FUNCTION_POOL_U16_SCALAR_SCHEMA, SWITCH_FUNCTION_POOL_U16_SCALAR_SELECTOR,
                            SWITCH_FUNCTION_FRAME_U16_SCALAR_SCHEMA, SWITCH_FUNCTION_FRAME_U16_SCALAR_SELECTOR,
                            SWITCH_FUNCTION_FRAME_POOL_U16_SCALAR_SCHEMA,
                            SWITCH_FUNCTION_FRAME_POOL_U16_SCALAR_SELECTOR)
import inert_spin_profile as inert_spin
import library_units
import software_double_profile as software_double
import function_thunk_profile as function_thunk
import switch_constants_profile as switch_constants
import typed_switch_outgoing_frame as typed_switch_frame
import switch_pool_outgoing_frame as pool_switch_frame
import switch_data_thunks
import divsi3_profile as divsi3
import division_premise_profile as division_premise
import resource_abort
from rompath import rom_path

# the status block uses block-drawing characters; Windows consoles are cp1252
for _stream in ("stdout", "stderr"):
    try:
        getattr(sys, _stream).reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, ValueError):
        pass

START = "<!-- ffta-status:start -->"
END = "<!-- ffta-status:end -->"
CODE_END = 0x08150000
ROM_BASE = 0x08000000
ROM_END = 0x09000000

# colour thresholds for a percentage badge
COLOR_THRESHOLDS = [(20, "red"), (40, "orange"), (60, "yellow"),
                    (80, "yellowgreen"), (100, "green")]


def color_for(percent):
    for threshold, color in COLOR_THRESHOLDS:
        if percent < threshold:
            return color
    return "brightgreen"


def badge(label, percent, detail=""):
    return {"schemaVersion": 1,
            "label": label,
            "message": f"{percent:.2f}%",
            "color": color_for(percent)}


def static_badge(label, percent):
    """A shields.io *static* badge URL.

    Static (rather than /endpoint?url=...) because shields.io fetches endpoint
    URLs itself and cannot read a private repository - it renders "resource not
    found".  These render for any repo, and the URL is regenerated from the
    numbers whenever the block is rewritten, so they stay current.
    """
    from urllib.parse import quote
    msg = quote(f"{percent:.2f}%", safe="")
    return (f"https://img.shields.io/badge/{quote(label, safe='')}-{msg}-"
            f"{color_for(percent)}")


def endpoint_badge(label, percent, badge_base):
    """A shields.io *endpoint* badge: self-updating, but only for a public repo.

    shields.io fetches the JSON itself, so this only works when the repository
    holding badge_base is public - and the numbers then come straight from the
    JSON on the badges branch without anyone rewriting the README.
    """
    from urllib.parse import quote
    url = f"{badge_base.rstrip('/')}/{label.split()[-1]}.json"
    return (f"https://img.shields.io/endpoint?"
            f"url={quote(url, safe='')}")


def repo_root(arg=None):
    return os.path.abspath(arg or os.environ.get("FFTA_ROOT") or os.getcwd())


def badge_base_from_remote(root):
    """derive the raw badges URL from the repo's origin remote.

    Without this, --write and --check disagree unless both remember
    FFTA_BADGE_BASE, and a stale block slips in whenever one of them runs
    without it.
    """
    import subprocess
    r = subprocess.run(["git", "-C", root, "remote", "get-url", "origin"],
                       capture_output=True, text=True)
    if r.returncode != 0:
        return ""
    m = re.search(r"github\.com[:/]([^/]+)/([^/\s]+?)(?:\.git)?$", r.stdout.strip())
    if not m:
        return ""
    return f"https://raw.githubusercontent.com/{m.group(1)}/{m.group(2)}/badges"


def bar(frac, width=28):
    filled = int(round(frac * width))
    return "█" * filled + "░" * (width - filled)


def report_extent(report, *, strict=True):
    prefix = "* compiled" if strict else "* compiled : "
    records = [line for line in report.splitlines()
               if (line.lstrip() if strict else line).startswith(prefix)]
    if len(records) != 1:
        raise ValueError("missing or duplicate compiled-body evidence")
    match = re.fullmatch(r"\* compiled : `((?:[0-9a-f]{2})+)`", records[0])
    if match is None:
        raise ValueError("malformed compiled-body evidence")
    return len(match[1]) // 2


def matcher_extent(output, *, strict=True):
    prefix = "extent" if strict else "extent    "
    records = [line for line in output.splitlines()
               if (line.lstrip() if strict else line).startswith(prefix)]
    if len(records) != 1:
        raise ValueError("missing or duplicate matcher extent")
    match = re.fullmatch(
        r"extent    ([1-9][0-9]*) bytes \(complete ELF symbol; [^\r\n]+; no relocations\)",
        records[0])
    if match is None:
        raise ValueError("malformed matcher extent")
    return int(match[1])


def late_mapping(root, address, entries):
    matches = [entry for entry in entries if int(entry["rom"], 16) == address]
    if len(matches) != 1:
        raise ValueError("late source requires one unique indexed function")
    entry = matches[0]
    mode = entry.get("mode")
    if mode not in ("thumb", "arm"):
        raise ValueError("late function mode must be thumb or arm")
    end = int(entry["end"], 16)
    alignment = 2 if mode == "thumb" else 4
    if address % alignment or end <= address or (end - address) % alignment:
        raise ValueError("late function entry/body is not positive and mode-aligned")
    selected_end = min(ROM_END, ROM_BASE + os.path.getsize(rom_path(root)))
    if not CODE_END <= address < end <= selected_end:
        raise ValueError("late function extent is outside the original ROM")
    for other in entries:
        if other is not entry and int(other["rom"], 16) < end and \
                address < int(other["end"], 16):
            raise ValueError("late function extent overlaps another indexed function")
    return end - address, mode


def rows_inside_bodies(fns, bodies):
    """(row, start, end) for every index row below CODE_END that starts inside a verified body, in row order.

    bodies holds (start, end) of functions whose complete compiled symbol equals the ROM.  Those bytes
    are one function, so a row that starts after its first byte and before its end names no function of
    its own: it is a false row, or the body's own row is.  A row that overlaps only rows without a
    verified body says nothing here: spans of unverified rows are provisional, and hand-written
    assembly, which is not in bodies, may have several entries.
    """
    rows = sorted({int(f["rom"], 16) for f in fns if int(f["rom"], 16) < CODE_END})
    return sorted({(row, start, end) for start, end in bodies
                   for row in rows[bisect_right(rows, start):bisect_left(rows, end)]})


def refusal_text(reason):
    """The reason a report replay recorded (match_evidence.REPORT_REFUSAL) as one line of the
    needs-attention list (shubshub/fftadecomp-kit#681): every run of whitespace, newlines included,
    becomes one space, and a path in the host's temporary directory (tempfile.gettempdir(), /tmp or
    /var/tmp) loses that directory and the first directory under it, a run's own workspace, to
    `<tmp>`.  The README block and status.py's output then hold one line per problem and no path that
    changes from run to run."""
    roots = sorted({tempfile.gettempdir().rstrip("/") or "/", os.path.realpath(tempfile.gettempdir()),
                    "/tmp", "/var/tmp"}, key=len, reverse=True)
    pattern = r"(?<![\w./-])(?:" + "|".join(re.escape(root) for root in roots) + r")/[^/\s:'\"()]+"
    return re.sub(pattern, "<tmp>", " ".join(reason.split()))


def stop_text(stderr, root):
    """What match.py wrote when it stopped before a verdict, as one line of the needs-attention list.  A
    crash's traceback is reduced to the exception it ends on, and a path in the decomp root or in this
    kit is shown from there, so the README block names no directory of the host (refusal_text)."""
    _, crashed, trace = stderr.rpartition("Traceback (most recent call last):\n")
    if crashed:
        # its frames are indented; the exception that ended the run is not
        stderr = "\n".join(line for line in trace.splitlines() if not line[:1].isspace())
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    for directory in sorted({os.path.abspath(root), os.path.realpath(root), here}, key=len, reverse=True):
        stderr = stderr.replace(directory + "/", "")
    return refusal_text(stderr)


def _initialize_process(check_source):
    # The explicit fork context inherits this invocation's closed checker.
    # Only children receive it; concurrent parent invocations share no state.
    global _process_check_source
    _process_check_source = check_source


def _check_process_group(group):
    return [(index, _process_check_source(path)) for index, path in group]


def _process_results(paths, check_source, workers):
    # A group owns one report destination, including duplicate source names.
    groups = {}
    for index, path in enumerate(paths):
        groups.setdefault(path.stem.upper(), []).append((index, path))
    with ProcessPoolExecutor(max_workers=workers,
                             mp_context=multiprocessing.get_context("fork"),
                             initializer=_initialize_process,
                             initargs=(check_source,)) as executor:
        indexed = [item for group in executor.map(_check_process_group, groups.values())
                   for item in group]
    return [result for _, result in sorted(indexed)]


def hand_asm_addresses():
    """the addresses the maintainer listed for hand-written assembly.

    Read from the kit's tools/asm_allow.json (or $FFTA_ASM_ALLOW) through
    plausible.asm_allow_path(); nothing here writes that file.  A listed address
    is verified byte-for-byte but never counted as a decompiled function.
    """
    import plausible
    try:
        document = json.load(open(plausible.asm_allow_path(), encoding="utf-8"))
    except (OSError, ValueError):
        return set()
    addresses = set()
    for entry in document.get("entries", []):
        try:
            addresses.add(int(str(entry.get("address", "")).strip(), 16))
        except ValueError:
            continue
    return addresses


SANCTIONED_HAND_ASM = re.compile(
    r"^\*\*HAND-ASM \(sanctioned\) - byte identical, but the source is not code a "
    r"developer would have written\*\* - ([1-9][0-9]*)/\1 bytes$", re.M)


def sanctioned_hand_asm_report(text):
    """a report match.py writes for an allow-listed address: byte identical, but not C"""
    return bool(SANCTIONED_HAND_ASM.search(text)) and \
        "* hand-asm allow list: listed (" in text


def collect(root, verify, quiet=False, write_reports=False, jobs=1, worker_processes=0,
            *, progress=None, _publication_results=None):
    """progress, when a dict, receives index_progress() for the matched functions."""
    if not 1 <= jobs <= 64:
        raise ValueError("jobs must be between 1 and 64")
    if not 0 <= worker_processes <= 64:
        raise ValueError("worker_processes must be between 0 and 64")
    if worker_processes:
        if jobs != 1:
            raise ValueError("worker processes require jobs=1")
        if "fork" not in multiprocessing.get_all_start_methods() or active_count() != 1:
            raise ValueError("worker processes require fork and a single-threaded caller")
    cfg = os.path.join(root, "config", "functions.json")
    if not os.path.exists(cfg):
        sys.exit(f"no {cfg} - run analyze first")
    fns = json.load(open(cfg, encoding="utf-8"))

    code = [f for f in fns if int(f["rom"], 16) < CODE_END]
    total_fns = len(code)
    src_dir = os.path.join(root, "src")
    problems = []
    paths = sorted(Path(src_dir).rglob("*.c")) if os.path.isdir(src_dir) else []
    # An address on the maintainer's hand-asm allow list is verified on its own
    # below: it must still be byte-identical, but it is never counted as a
    # decompiled function and never reported as a source that does not match.
    allow = hand_asm_addresses()
    hand_asm_paths = []
    if allow:
        remaining = []
        for path in paths:
            identity = path.stem.upper()
            if re.fullmatch(r"[0-9A-F]{8}", identity) and int(identity, 16) in allow:
                hand_asm_paths.append(path)
            else:
                remaining.append(path)
        paths = remaining
    source_counts = {}
    for path in paths:
        identity = path.stem.upper()
        source_counts[identity] = source_counts.get(identity, 0) + 1

    def check_source(path):
        matched_f, matched_b, problems = 0, 0, []
        verified_bodies = []
        # A reason belongs to this source's own replays: a thread keeps one context across sources.
        REPORT_REFUSAL.set(None)

        def replayed(text):
            # every replay starts with no reason, so a refusal shows only its own
            REPORT_REFUSAL.set(None)
            return report_matches(text, root, int(addr, 16))

        def refused(problem):
            # the problem, with the reason the last replay's catch-all recorded, if any
            reason = REPORT_REFUSAL.get()
            return f"{addr}: {problem}" + (f" ({refusal_text(reason)})" if reason else "")
        name = path.name
        if not name.endswith(".c"):
            return 0, 0, problems, []
        addr = name[:-2].upper()
        late = bool(re.fullmatch(r"[0-9A-F]{8}", addr)) and int(addr, 16) >= CODE_END
        if late:
            try:
                if name != f"{addr}.c" or source_counts[addr] != 1:
                    raise ValueError("late source requires one canonical addressed source")
                span, mode = late_mapping(root, int(addr, 16), fns)
            except (OSError, ValueError, KeyError, TypeError, SystemExit) as error:
                problems.append(f"{addr}: {error}")
                return 0, 0, problems, []
        else:
            span = next((int(f["end"], 16) - int(f["rom"], 16)
                         for f in code if f["rom"][2:].upper() == addr), None)
        if span is None:
            problems.append(f"{addr}: src/{name} does not match a known function")
            return 0, 0, problems, []

        ok = False
        report = None
        rep = os.path.join(root, "docs", "match", f"{addr}.md")
        target_remainder_profile = False
        thunk_profile = False
        owner_profile = False
        typed_outgoing_profile = False
        u16_switch_profile = False
        unsigned_quotient_frame = False
        quotient_frame = False
        signed_runtime_profile = False
        unsigned_runtime_profile = False
        addressed_runtime_profile = False
        saved_arguments = []
        compared = False
        saved_report = None
        if os.path.exists(rep):
            with open(rep, encoding="utf-8") as report_file:
                saved_report = report_file.read()
            try:
                selectors = saved_selectors(saved_report)
            except ValueError as error:
                problems.append(f"{addr}: {error}")
                return 0, 0, problems, []
            unsigned_runtime_profile = selectors.unsigned_runtime
            addressed_runtime_profile = selectors.addressed_runtime
            signed_runtime_profile = selectors.signed_runtime
            owner_profile = selectors.owner
            typed_outgoing_profile = selectors.typed_outgoing
            u16_switch_profile = selectors.u16_switch
            target_remainder_profile = selectors.target_remainder
            thunk_profile = selectors.thunk
            unsigned_quotient_frame = selectors.unsigned_quotient_frame
            quotient_frame = selectors.quotient_frame
            saved_arguments = selectors.arguments
        if verify:
            for selected, kind in ((u16_switch_profile, "u16 scalar switch"),
                                   (typed_outgoing_profile, "typed outgoing switch"),
                                   (unsigned_runtime_profile, "unsigned divmod"),
                                   (addressed_runtime_profile, "addressed signed runtime"),
                                   (signed_runtime_profile, "signed divmod"),
                                   (unsigned_quotient_frame, "framed unsigned quotient"),
                                   (quotient_frame, "framed signed quotient"),
                                   (owner_profile, "complete-owner"),
                                   (target_remainder_profile, "target-state remainder"),
                                   (thunk_profile, "function-thunk")):
                if selected and not replayed(saved_report):
                    problems.append(refused(f"invalid saved {kind} report"))
                    return 0, 0, problems, []
            here = os.path.dirname(os.path.abspath(__file__))
            command = [sys.executable, os.path.join(here, "match.py"), "--root", root, addr]
            if late:
                command += ["--mode", mode]
            command += saved_arguments
            if not write_reports:
                # The saved report must be exactly the one this compile would write.
                command += ["--check-report", "--no-write"]
            result = resource_abort.run(command)
            output = result.stdout.splitlines()
            ok = result.returncode == 0 and "verdict MATCH - byte identical" in output
            compared = any(line.startswith("report  identical to the saved ") for line in output)
            if not write_reports and "verdict MATCH - byte identical" in output and \
                    any(line.startswith("report  DIFFERS from the saved ") for line in output):
                problems.append(f"{addr}: the saved report differs from the one match.py writes now; "
                                "re-run match.py")
                return 0, 0, problems, []
        # match.py compares the report its own writer renders; a selector that
        # writes its own report is held by its replay, which rebuilds it.
        if not verify or (write_reports or not compared) and ok:
            if os.path.exists(rep):
                with open(rep, encoding="utf-8") as report_file:
                    report = report_file.read()
                    ok = replayed(report)
            else:
                ok = False
                problems.append(f"{addr}: no match report in docs/match/")
        elif ok:
            # The comparison binds the saved text to this compile.  Whether this address may
            # carry that schema is asked only by the pins a replay keys by address.  The text
            # pinned is the one read before match.py ran, and only if the file still holds it.
            try:
                with open(rep, encoding="utf-8") as report_file:
                    current = report_file.read()
            except (OSError, UnicodeError):
                current = None
            if current is None or current != saved_report:
                problems.append(f"{addr}: the saved report changed or vanished during the "
                                "comparison; re-run status.py")
                return 0, 0, problems, []
            if not issued_report_pins(current, root, int(addr, 16)):
                problems.append(f"{addr}: match.py writes this report, but the replay pin for "
                                "this address refuses it")
                return 0, 0, problems, []
        if ok:
            extents, extent_errors = [], []
            evidence = [(matcher_extent, result.stdout)] if verify else []
            if report is not None:
                evidence.append((report_extent, report))
            for extract, payload in evidence:
                try:
                    extents.append(extract(payload, strict=late))
                except ValueError as error:
                    extent_errors.append(str(error))
            if late and extent_errors:
                problems.append(f"{addr}: {extent_errors[0]}")
                return 0, 0, problems, []
            if late and any(extent != span for extent in extents):
                problems.append(f"{addr}: complete verified body disagrees with the late indexed extent")
                return 0, 0, problems, []
            body_size = max(extents) if extents else None
            verified_bodies.append((int(addr, 16), body_size, late))
            if not late:
                matched_f += 1
                matched_b += span
        elif not verify:
            problems.append(refused("no current, source-bound MATCH report; re-run match.py"))
        elif report is not None:
            # match.py has just said MATCH, so the refusal is the report replay's, not a byte verdict
            # (shubshub/fftadecomp-kit#681): say so, with the reason the replay recorded.
            reason = REPORT_REFUSAL.get()
            problems.append(f"{addr}: match.py says MATCH, but the replay refuses the report "
                            f"({refusal_text(reason) if reason else 'no reason recorded'})")
        else:
            problems.append(f"{addr}: DOES NOT MATCH")

        return matched_f, matched_b, problems, verified_bodies

    # Duplicate addresses share a report path, so never process them concurrently.
    report_locks = {identity: Lock() for identity, count in source_counts.items() if count > 1}

    def check_locked_source(path):
        with report_locks.get(path.stem.upper(), nullcontext()):
            return check_source(path)

    # Only the live native publication session supplies this private map. It
    # authenticates the complete snapshot/runtime before and after collection.
    prior = _publication_results if _publication_results is not None else {}
    pending = [path for path in paths if str(path.relative_to(root)) not in prior]
    verified_bodies = []
    with ThreadPoolExecutor(max_workers=jobs) if verify and jobs > 1 else nullcontext() as executor:
        if worker_processes:
            results = _process_results(pending, check_source, worker_processes)
        else:
            results = executor.map(check_locked_source, pending) if executor else map(check_source, pending)
        fresh = dict(zip((str(path.relative_to(root)) for path in pending), results))
        if _publication_results is not None:
            _publication_results.update(fresh)
        results = (prior.get(str(path.relative_to(root)), fresh.get(str(path.relative_to(root))))
                   for path in paths)
        # map yields source order even when subprocesses finish out of order.
        for _, _, source_problems, source_bodies in results:
            problems.extend(source_problems)
            verified_bodies.extend(source_bodies)

    hand_asm_bodies = []
    for path in hand_asm_paths:
        addr = path.stem.upper()
        rep = os.path.join(root, "docs", "match", f"{addr}.md")
        span = next((int(f["end"], 16) - int(f["rom"], 16)
                     for f in code if f["rom"][2:].upper() == addr), None)
        if span is None:
            problems.append(f"{addr}: src/{path.name} does not match a known function")
            continue
        if verify:
            here = os.path.dirname(os.path.abspath(__file__))
            command = [sys.executable, os.path.join(here, "match.py"), "--root", root, addr]
            if not write_reports:
                # The saved report must be exactly the one this compile would write.
                command += ["--check-report", "--no-write"]
            result = resource_abort.run(command)
            verdict = next((line for line in result.stdout.splitlines() if line.startswith("verdict ")), "")
            if not verdict.startswith("verdict HAND-ASM (sanctioned)"):
                # Say what match.py said instead (shubshub/fftadecomp-kit#681): its verdict, or the
                # message it stopped on before it reached one.
                reason = verdict or stop_text(result.stderr, root) or f"exit status {result.returncode}"
                problems.append(f"{addr}: hand-asm source does not verify as sanctioned "
                                f"HAND-ASM; re-run match.py ({reason})")
                continue
        if not os.path.exists(rep):
            problems.append(f"{addr}: no match report in docs/match/")
            continue
        try:
            with open(rep, encoding="utf-8") as report_file:
                saved = report_file.read()
        except (OSError, UnicodeError):
            problems.append(f"{addr}: no readable match report in docs/match/")
            continue
        if not sanctioned_hand_asm_report(saved):
            problems.append(f"{addr}: hand-asm source without a sanctioned HAND-ASM report; "
                            "re-run match.py")
            continue
        hand_asm_bodies.append((int(addr, 16), span))
    if progress is not None:
        progress["hand_asm"] = {"functions": len(hand_asm_bodies),
                                "bytes": sum(span for _, span in hand_asm_bodies)}

    matched_main = {address for address, _, late in verified_bodies if not late}
    # match.py refuses a body shorter than its row, so the row's span bounds a body of unknown size from below.
    row_spans = {int(f["rom"], 16): int(f["end"], 16) - int(f["rom"], 16) for f in code}
    main_bodies = [(address, address + (size or row_spans[address])) for address, size, late in verified_bodies
                   if not late]
    for row, start, end in rows_inside_bodies(fns, main_bodies):
        problems.append(f"{row:08X}: the index row starts inside the verified body of {start:08X} "
                        f"(0x{start:08X}..0x{end:08X})")
        matched_main.discard(row)
    spans = index_progress(fns, matched_main)
    if progress is not None:
        progress.update(spans)

    late_f, late_b = 0, 0
    late_matched = set()
    unknown_main_extent = any(size is None and not late for _, size, late in verified_bodies)
    for index, (address, size, late) in enumerate(verified_bodies):
        if not late:
            continue
        if unknown_main_extent:
            problems.append(f"{address:08X}: cannot exclude overlap with an unknown complete main-body extent")
            continue
        if any(other_address < address + size and address < other_address + other_size
               for other_index, (other_address, other_size, _) in enumerate(verified_bodies)
               if other_index != index):
            problems.append(f"{address:08X}: late function overlaps another verified body")
            continue
        late_f += 1
        late_b += size
        late_matched.add(address)
    # a unit in late ROM counts its verified late functions
    unit_problems, unit_summary = library_units.status_summary(root, fns, matched_main | late_matched, CODE_END)
    problems.extend(unit_problems)
    problems.extend(division_premise.status_problems(root))
    if progress is not None and unit_summary is not None:
        progress["library_units"] = unit_summary
    return total_fns, len(matched_main), spans["total"], spans["matched"], problems, late_f, late_b


REGION = 0x10000


def merge_spans(spans):
    """the union of [start, end) spans, as sorted disjoint spans"""
    merged = []
    for start, end in sorted(spans):
        if merged and start <= merged[-1][1]:
            merged[-1][1] = max(merged[-1][1], end)
        else:
            merged.append([start, end])
    return merged


def clipped(merged, lo, hi):
    return sum(max(0, min(end, hi) - max(start, lo)) for start, end in merged)


def index_progress(fns, matched):
    """union index-span totals below CODE_END, per 64 KiB region and overall.

    fns is config/functions.json; matched holds matched main addresses.
    """
    matched = set(matched)
    entries = [(int(f["rom"], 16), int(f["end"], 16)) for f in fns]
    code = [span for span in entries if span[0] < CODE_END]
    done = [span for span in code if span[0] in matched]
    every, hits = merge_spans(code), merge_spans(done)
    regions = []
    for base in range(ROM_BASE, CODE_END, REGION):
        top = base + REGION
        regions.append((base, clipped(every, base, top), clipped(hits, base, top),
                        sum(base <= rom < top for rom, _ in code),
                        sum(base <= rom < top for rom, _ in done)))
    return {"total": clipped(every, 0, ROM_END), "matched": clipped(hits, 0, ROM_END),
            "regions": regions, "late_entries": len(entries) - len(code)}


def render_regions(progress):
    rows = []
    for base, region_total, region_done, count, count_done in progress["regions"]:
        part = region_done / region_total if region_total else 0.0
        rows.append(f"0x{base:08X}  {bar(part, 20)}  {part * 100:5.1f}%  "
                    f"{f'{count_done}/{count}':>9} fns")
    rows.append(f"0x{CODE_END:08X}+ assets and data; "
                f"{progress['late_entries']:,} index entries")
    return ["Matched bytes by 64 KiB ROM region", "", "```"] + rows + ["```"]


def badge_url(label, percent, badge_base):
    """endpoint badges when the repo is public and a badges branch exists,
    otherwise static ones (which render everywhere, but need a rewrite to
    update)"""
    if badge_base:
        return endpoint_badge(label, percent, badge_base)
    return static_badge(label, percent)


def render(total_f, matched_f, total_b, matched_b, problems, prefix="", badge_base=None,
           *, late_f=0, late_b=0, progress=None):
    """Render the checked status block and the fractions used by the badge endpoints."""
    pf = matched_f / total_f if total_f else 0.0
    pb = matched_b / total_b if total_b else 0.0
    lines = [
        START, "", "## Decompilation progress", "",
        "| Metric | Matched / indexed | Progress |",
        "| :--- | ---: | :---: |",
    ]
    for name, done, total, fraction in (("functions", matched_f, total_f, pf),
                                        ("bytes", matched_b, total_b, pb)):
        lines.append(f"| {name.capitalize()} matched | {done:,} / {total:,} | "
                     f'**{fraction * 100:.2f}%**<br><img src="/docs/badges/{name}.svg" width="82" alt=""> |')
    lines += [
        "", "Each match reproduces the original ROM bytes. Byte coverage counts overlapping "
        "function spans once.", "",
        "<details>", "<summary>ROM regions and library units</summary>", "",
        f"The main index covers functions starting below `0x{CODE_END:08X}`. "
        "Its totals can change as function boundaries are recovered.", "",
        f"**Additional verified late-ROM spans: {late_f:,} functions; "
        f"{late_b:,} complete-body bytes.** These are counted separately.",
    ]
    hand_asm = (progress or {}).get("hand_asm")
    if hand_asm and hand_asm["functions"]:
        lines += [
            "", f"**Sanctioned hand-asm sources: {hand_asm['functions']:,} functions; "
            f"{hand_asm['bytes']:,} bytes.** These reproduce the ROM bytes from hand-written "
            "assembly the maintainer listed in the kit's hand-asm allow list. They are not "
            "decompiled C and are not counted above.",
        ]
    label = f"{prefix} " if prefix else ""
    links = [f"[{name.capitalize()} badge]({badge_url(label + name, fraction * 100, badge_base)})"
             for name, fraction in (("functions", pf), ("bytes", pb))]
    lines += ["", " · ".join(links)]
    if progress is not None:
        lines += [""] + render_regions(progress)
    units = (progress or {}).get("library_units")
    if units:
        included = "Library functions are included in the totals above."
        if any(unit["end"] > CODE_END for unit in units["units"]):
            included = (f"Library functions below `0x{CODE_END:08X}` are included in the totals above; "
                        "those at or above it are among the additional late-ROM spans.")
        lines += [
            "", included, "",
            "| Unit | Range | Toolchain | Functions matched | Bytes matched |",
            "|---|---|---|---|---|",
        ] + [f"| {unit['name']} | `0x{unit['start']:08X}`-`0x{unit['end']:08X}` | `{unit['toolchain']}` | "
             f"{unit['matched']:,} / {unit['functions']:,} | {unit['matched_bytes']:,} / {unit['bytes']:,} |"
             for unit in units["units"]] + [
            f"| Everything outside library units | | default | "
            f"{units['outside_matched']:,} / {units['outside_functions']:,} | |"]
    lines += ["", "</details>"]
    if problems:
        lines += ["", "```", "needs attention:"] + [f"  {p}" for p in problems] + ["```"]
    lines += ["", END]
    return "\n".join(lines), pf, pb


def meter_svg(name, fraction):
    """A segmented meter whose fill is proportional to the unrounded count."""
    start, end = (("#efc775", "#bf8950") if name == "functions" else ("#8ae6d6", "#409eaa"))
    return f'''<svg xmlns="http://www.w3.org/2000/svg" width="128" height="12" viewBox="0 0 128 12">
  <title>{name.capitalize()} matched: {fraction:.2%}</title>
  <defs>
    <linearGradient id="ink"><stop stop-color="{start}"/><stop offset="1" stop-color="{end}"/></linearGradient>
    <pattern id="ticks" width="12.4" height="8" patternUnits="userSpaceOnUse" x="2">
      <path d="M0 0v8" stroke="#192535" stroke-width="1.5"/>
    </pattern>
    <clipPath id="filled"><rect x="2" y="2" width="{124 * fraction:.4f}" height="8"/></clipPath>
  </defs>
  <rect x=".5" y=".5" width="127" height="11" rx="3" fill="#192535" stroke="#63747e"/>
  <rect x="2" y="2" width="124" height="8" rx="1" fill="url(#ink)" clip-path="url(#filled)"/>
  <rect x="2" y="2" width="124" height="8" fill="url(#ticks)"/>
</svg>
'''


def progress_assets(root, pf, pb, prefix=""):
    directory = Path(root) / "docs" / "badges"
    assets = {}
    for name, fraction in (("functions", pf), ("bytes", pb)):
        label = f"{prefix} {name}" if prefix else name
        assets[directory / f"{name}.svg"] = meter_svg(name, fraction)
        assets[directory / f"{name}.json"] = json.dumps(badge(label, fraction * 100)) + "\n"
    return assets


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.environ.get("FFTA_ROOT"))
    ap.add_argument("--verify", action="store_true",
                    help="recompile every src/*.c instead of trusting the reports, and require each saved "
                         "report to be the one match.py writes now")
    ap.add_argument("--jobs", type=int, choices=range(1, 65), default=1, metavar="N",
                    help="verify up to N sources concurrently (1..64; default: 1)")
    ap.add_argument("--worker-processes", type=int, choices=range(1, 65), metavar="N",
                    help="recompile or replay reports in N forked processes; requires --jobs 1")
    ap.add_argument("--write", action="store_true",
                    help="update status files; with --verify, regenerate match reports too")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--badges", metavar="DIR",
                    help="write shields.io endpoint JSON (functions/bytes) here")
    ap.add_argument("--label-prefix", default="",
                    help="prefix each badge label, e.g. USA")
    ap.add_argument("--badge-base", default="",
                    help="raw base URL of the badges branch, e.g. "
                         "https://raw.githubusercontent.com/owner/repo/badges ; "
                         "enables self-updating endpoint badges (public repo only)")
    ap.add_argument("--static-badges", action="store_true",
                    help="always use static badge URLs, even with --badge-base")
    args = ap.parse_args()

    root = repo_root(args.root)
    process_options = {"worker_processes": args.worker_processes} if args.worker_processes else {}
    progress = {}
    tf, mf, tb, mb, problems, late_f, late_b = collect(
        root, args.verify, write_reports=args.verify and args.write and not args.check,
        jobs=args.jobs, progress=progress, **process_options)
    badge_base = None if args.static_badges else (
        args.badge_base or os.environ.get("FFTA_BADGE_BASE")
        or badge_base_from_remote(root))
    block, pf, pb = render(tf, mf, tb, mb, problems, args.label_prefix, badge_base,
                           late_f=late_f, late_b=late_b, progress=progress or None)

    assets = progress_assets(root, pf, pb, args.label_prefix)
    if args.badges:
        out = os.path.abspath(args.badges)
        os.makedirs(out, exist_ok=True)
        for name, pct in (("functions", pf), ("bytes", pb)):
            lbl = f"{args.label_prefix} {name}" if args.label_prefix else name
            data = badge(lbl, pct * 100)
            with open(os.path.join(out, f"{name}.json"), "w",
                      encoding="utf-8", newline="\n") as f:
                json.dump(data, f)
                f.write("\n")
            print(f"{name:<10} {data['message']:>8}  ({data['color']})")
        print(f"wrote {os.path.relpath(out, root) if out.startswith(root) else out}")

    readme = os.path.join(root, "README.md")
    current = open(readme, encoding="utf-8").read() if os.path.exists(readme) else ""

    if args.check:
        if problems:
            print(f"{len(problems)} item(s) need attention:", file=sys.stderr)
            for problem in problems:
                print(f"  {problem}", file=sys.stderr)
        if START not in current or END not in current:
            sys.exit("README has no status markers")
        old = current[current.index(START):current.index(END) + len(END)]
        if old.strip() != block.strip():
            print(f"Verified status: {mf}/{tf} functions; {mb}/{tb} indexed bytes; "
                  f"{late_f} late functions, {late_b} late bytes", file=sys.stderr)
            sys.exit("README status is stale - run: python tools/status.py --write")
        status_path = os.path.join(root, "docs", "status.md")
        if os.path.exists(status_path):
            if open(status_path, encoding="utf-8").read().strip() != block.strip():
                sys.exit("docs/status.md is stale - run: python tools/status.py --write")
        if any(not path.is_file() or path.read_text() != content for path, content in assets.items()):
            sys.exit("progress assets are stale - run: python tools/status.py --write")
        print("README status is up to date")
        return 1 if problems else 0

    if args.write:
        if START not in current:
            sys.exit(f"{readme} has no {START} / {END} markers")
        new = re.sub(re.escape(START) + r".*?" + re.escape(END), block,
                     current, flags=re.S)
        # also keep the block standalone, so CI can check the README against it
        # without needing this tool
        status_path = os.path.join(root, "docs", "status.md")
        os.makedirs(os.path.dirname(status_path), exist_ok=True)
        for path, content in assets.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")
        with open(status_path, "w", encoding="utf-8", newline="\n") as f:
            f.write(block + "\n")
        if new != current:
            with open(readme, "w", encoding="utf-8", newline="\n") as f:
                f.write(new)
            print(f"updated {os.path.relpath(readme, root)}")
        else:
            print("README status already up to date")
        print(f"wrote {os.path.relpath(status_path, root)}")
    else:
        print(block)

    if problems:
        print(f"\n{len(problems)} item(s) need attention:", file=sys.stderr)
        for p in problems:
            print(f"  {p}", file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except resource_abort.ResourceAbort as abort:
        sys.exit(resource_abort.leave(abort))
