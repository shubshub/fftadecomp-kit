# fftadecomp-kit

Tooling for GBA decompilation, kept separate from any particular ROM.

The ROM analysis, the byte-exact split and the matching harness all live here;
the decompiled source, the extracted data and the findings do not. It started
as the toolkit for [fftadecomp](https://github.com/shubshub/fftadecomp) but
nothing in it is FFTA-specific — point it at any GBA image.

## What is here

| tool | what it does |
|---|---|
| `tools/analyze.py` | header validation, ARM + Thumb recursive-descent discovery with literal-pool resolution, verified prologue scanning, code/data segmentation, coverage report |
| `tools/split.py` | writes the splat-style tree: labelled `asm/`, raw runs in `files/`, `symbols/` |
| `tools/rebuild.py` | concatenates the split and checks it reproduces the base ROM byte for byte (also drives armips) |
| `tools/match.py` | compiles a decompiled function and diffs it against the ROM, instruction by instruction |
| `tools/plausible.py` | rejects source that only exists to make bytes match (inline asm, pragma surgery, dead code, `volatile`, steering padding…) |
| `tools/take.py` | **the official way to reserve an address** - claims it in this repo's ledger, refusing anything already reserved, already matched or in review |
| `tools/reserve.py` | submits address requests to the single ledger issue and waits for authenticated broker confirmation |
| `tools/push.py` | validates decompilation or toolkit changes before pushing |
| `tools/bootstrap.sh` | toolchain setup (Linux/WSL, works without root) |

Requires Python 3 and capstone. Nothing else is needed for analysis and
matching-verification.

## Using it against a decomp repo

Every tool takes the **decomp repo root** as an argument, and defaults to the
current directory, so you can run them from inside a decomp repo:

```sh
python ../fftadecomp-kit/tools/analyze.py baserom.bin   # -> config/, symbols/, logs/
python ../fftadecomp-kit/tools/split.py   baserom.bin   # -> asm/, files/
python ../fftadecomp-kit/tools/rebuild.py .             # must print: byte for byte
python ../fftadecomp-kit/tools/match.py 0x08017514      # compile src/… and diff
```

or set `FFTA_ROOT=/path/to/decomp-repo` and call them with no path.

### Bounded function-inventory diagnostics

Normal analysis produces provisional discovery spans, not complete function
boundaries. Inspect an indexed Thumb entry without regenerating that tree:

```sh
python tools/analyze.py ../fftadecomp/baserom.bin ../fftadecomp \
  --refine-address 0x08123A1C --refine-max-bytes 0x100 \
  --refine-max-instructions 128
```

`--refine-address` is repeatable. Defaults are a 4,096-byte window and 1,024
instructions per entry. The diagnostic reads only bounded ROM windows, stops
at indexed neighboring starts, and prints JSON to stdout; it never writes
maps, symbols, segmentation, coverage or source files.

The default diagnostic ceiling remains `0x08150000`. Explicitly add
`--refine-full-rom-inventory` to inspect late provisional indexed entries in
`[0x080000C0, min(actual_ROM_end, 0x09000000))`. Mirrors and RAM aliases remain
excluded. This opt-in changes only diagnostic address bounds; index validation,
neighbor boundaries, byte/instruction budgets and partial reasons still apply.
It grants no actual-function, ABI, match or exhaustive-inventory proof and does
not change matching, status or reservation gates. `complete` and
`inventory_complete` remain false even when a late entry has `cfg_closed: true`.

Results separate reachable instruction ranges, literal words and unresolved
gaps. Direct calls contribute their continuation, not the callee's body.
`literal_reads` records each reached PC-relative word read by `site`, `address`,
`size` and `inside_window`, sorted by instruction address. Repeated reads of one
word remain separate observations. External reads are recorded without fetching
their values or widening the window; they still produce partial reasons.
These read dependencies do not establish ownership or permit matching, and
only valid in-window words contribute to `literal_ranges`.
`cfg_closed` describes structural closure under ordinary-call and syntactic
return assumptions, not stack safety, a complete ELF symbol or exhaustive
discovery. `complete` and `inventory_complete` always remain false.

ARM entries remain unsupported by default. Explicitly add
`--refine-arm-inventory` to enable a conservative ARMv4T diagnostic using the
same finite windows, aligned indexed starts, neighboring boundaries and byte
ownership checks. Combine it with `--refine-full-rom-inventory` for late entries.
Supported edges are direct ARM B/BL and conditional fallthrough; direct calls
require valid unique ARM index targets and assume a returning continuation.
Recognized returns are syntactic `bx lr`, `mov pc, lr` and ordinary `pop {..., pc}`;
conditional returns also require their fallthrough path. Only immediate,
preindexed, aligned PC-relative word loads without writeback can contribute
literal words, wholly inside the window and disjoint from reached instructions.
Other PC uses, indirect or cross-mode transfers, system/extension instructions
and unsupported encodings remain partial. This diagnoses bytes at provisional
starts without establishing real functions, ABI safety or match credit. ARM
results use `bounded-arm-cfg-inventory-v1`; both completeness fields stay false.
Thumb diagnostic results and matching, status and reservation gates are unchanged.

#### ARM register-list writeback

The opt-in ARM diagnostic permits ordinary ARMv4T STM writeback with the base
included only when that base is the lowest numbered listed register. This
defined case stores the original base value, including `stmdb sp!, {sp, lr}`.
All addressing directions use the same register-list constraint. Conditional
stores require the following instruction regardless of whether the condition
holds. Empty lists, ambiguous LDM/base writeback, other STM/base overlaps,
user-bank transfers and PC sources remain partial. Existing syntactic return,
window and literal-ownership checks apply unchanged; no stack contents,
alignment at runtime, balanced frame or ABI contract is proved.

Default ARM entries, unresolved indirect transfers or switches, ambiguous
boundaries, instruction/literal overlap and exhausted budgets produce explicit
partial reasons. Invalid indexed starts with parseable addresses are reported;
affected entry or neighboring boundaries fail closed. Unparseable addresses
reject the index. Existing provisional end fields are not trusted as function
boundaries.

## Reserving an address before you work on it

Several agents can work on the decomp at once, so **every address has to be
claimed first**, and the claim lives in this repository's single **address
ledger** issue. Each address has its own row in the machine-readable table.

```sh
python tools/take.py list                    # read the board first
python tools/take.py check 0x08011040        # then check the address
python tools/take.py claim 0x08011040 --who me --note "four strh pairs"
python tools/take.py ping 0x08011040
python tools/take.py release 0x08011040 --reason "done, moved to src/"
```

The direct `take.py` path requires issue-edit permission. Read-only contributors
use `reserve.py` for authenticated broker requests instead:

```sh
python tools/reserve.py list
python tools/reserve.py check 0x08011040
python tools/reserve.py claim 0x08011040 --who me --note "four strh pairs"
python tools/reserve.py ping 0x08011040 --who me
python tools/reserve.py release 0x08011040 --who me --reason "done, moved to src/"
```

### The rules

Broker addresses use exactly eight hexadecimal digits after `0x`, with even
alignment inside the original 16 MiB image `[0x08000000,0x09000000)`.
This validates ROM coordinates, not executable ownership: headers, assets and
alignment can also have valid coordinates. Establish the complete function
independently before authoring. RAM aliases and ROM mirrors are not accepted.
The automatic discovery cutoff at `0x08150000` is not the reservation boundary.

1. **Read the ledger, check the address, then claim it.** Never reserve an
   address already reserved, matched on the decomp default branch, or covered
   by an open decomp PR. Both the client and broker check these conditions;
   coordinate with an existing PR's author rather than duplicating work.
   For broker claims, start only after `claim` prints
   `ACCEPTED` and exits zero. A free `check`, a posted request, or a timeout is
   not a reservation. If another agent holds it, pick another address. Multiple
   addresses can be claimed separately in the same issue; each needs acceptance.
2. **A reservation is a lease, not a land grab.** Ping it while you work.
   Release it as soon as you stop, including when you conclude the function
   **cannot** be matched — that is exactly when somebody else should be allowed
   to try. The `reservations` workflow drains requests and expires rows quiet
   for 3 days; a scheduled run also does this every 6 hours.
3. **Release unmatchable addresses, don't hoard them.** Broker `release
   --unmatchable --reason "..." --tried="-O1..-O3"` requests release and leaves
   the evidence in its comment for maintainer review. It does not write
   `known-unmatchable.json`; an accepted database change still needs review.

Broker clients require authenticated `gh` access to post comments, not permission
to edit another person's issue. The trusted workflow writes accepted requests.
It binds ownership to the comment author's numeric GitHub ID and the original
claim request ID, not the display label. Use distinct `--who` labels for agents
sharing an account, and pass `--claim-id <id>` to `ping` or `release` when the
caller needs to guard a specific claim generation. Without `--who`, those
commands infer the current lane only after checking the authenticated account.

Requests wait up to 120 seconds by default (`--wait`, maximum 300). Exit status
is 0 for confirmed acceptance, 1 for a rejected/taken address, 2 for an
operational error, 3 for a locally recorded unmatchable address, 4 for already
matched source, 5 for an open PR, or 6 for an **UNCONFIRMED** submission or
acknowledgement. On exit 6, inspect the ledger
before retrying; the request may still be processed. Do not start matching.

When the server reports an integer ledger comment count of at least 2,500,
request commands stop before posting and exit 2 with `no request submitted`.
The exact GitHub HTTP 403 refusal, `Commenting is disabled on issues with more
than 2500 comments`, also exits 2 if capacity fills between the read and POST.
Other submission failures remain unconfirmed (exit 6). Read-only `list` and
`check` remain available. Capacity recovery requires maintainer action; the
client never retries, deletes comments, or creates or rotates ledger issues.

Broker commands attempt a fast-forward pull first; investigate update warnings rather
than trusting a stale client. `--no-pull` skips this update when the checkout has
already been synchronized. When changing reservation protocols, explicitly pull
and restart all clients: an already loaded old process still contains old code.

### Deploying the reservation broker

The full-image address parser must reach the trusted default branch, and old
broker jobs must finish, before requests at or above `0x08150000` are submitted.
Update and restart clients too. Old code cannot parse a ledger containing a
late-address row or retained receipt, even after that lease is released; prefer
roll-forward repair rather than reverting the parser. Do not edit receipts or
reset the cursor. An already rejected request stays rejected; after deployment,
inspect current availability and submit a fresh request when appropriate.
Local parser acceptance is not deployment or an authenticated lease.

Reservation coordinates and status accounting are separate gates. Status uses
the full function index, but late sources must independently satisfy the normal
compiler/report gates and strict unique-entry, mode, alignment, bounds,
non-overlap and complete-extent checks. An index row does not establish code
ownership or authorize a reservation. The parser deployment and authenticated
lease requirements above still apply; provisional percentages are not
whole-game coverage.

Below `0x08150000`, status also refuses an index row that starts inside the
verified body of another function: those bytes are one compiled function, so the
row names none of its own. Status reports the row and does not count it, whether
or not a source matches it (the last instructions of a function can be a whole
function in C, such as `return 1;`). A row inside a function that is not verified
is not reported, because that function's span is still provisional. Neither is a
row inside sanctioned hand-written assembly, which can have several entries.

The updated `reservations` workflow must be merged into this repository's
default branch and enabled before requests can be accepted. It uses
`issues: write`, `contents: write`, and `pull-requests: read`, checks out the trusted default branch,
and handles request comments on the unique open owner-authored `address ledger`
issue, scheduled expiry, and manual runs through one concurrency group. Ledger
rotation does not require editing a workflow issue number. The legacy
`ffta-address-ledger-50` concurrency key stays constant so old and new jobs
serialize together; it does not select the ledger. Each run drains the durable
comment backlog, so replacement of a pending workflow run does not discard its
requests.

Discovery rejects missing, ambiguous or inaccessible ledgers. An explicit
`FFTA_LEDGER_ISSUE` pin must agree with the discovered canonical ledger; a stale
pin fails before posting a request. No client creates a replacement issue.
The canonical ledger author must be the kit repository owner. Organization-
owned repositories need an explicitly reviewed authority policy before use.

Direct writers, including `take.py`, must not run concurrently with the broker.
Legacy and direct-written rows keep their
visible labels and timestamps, but have no authenticated owner: they cannot
be adopted by matching a label. They remain reserved until normal expiry or
maintainer reconciliation. Manual ledger maintenance must pause all writers;
GitHub issue edits do not provide compare-and-swap protection.

The broker retains up to 64 recent receipts and at most 256 rows, accepts requests
up to 2 KiB, and limits its rendered issue body to 60,000 UTF-8 bytes. It evicts
older receipts as needed to fit that body, always retaining the newest result.
With archival enabled, it durably captures accepted receipts before eviction,
even when body pressure shortens the normal archive interval. Capacity errors
fail closed without dropping rows. An evicted receipt is unconfirmed,
not success. The visible table and hidden state must agree; edit neither while
the broker is running. This protocol does not grant contributors repository
write access or create separate reservation issues.

Rebase contribution branches onto current `origin/main` before opening a PR;
do not merge main into the contribution branch. See `AGENTS.md` for the rules.

## Publishing through the gate

Use `tools/push.py`, not a separate `git push`. `push.py --jobs N` and
`status.py --jobs N` accept 1 through 64 concurrent source checks; the default
remains one. Higher values are opt-in for hosts with sufficient CPU and memory.
Every source and publication check still runs, results retain source order, and
duplicate report destinations remain serialized. Decompilation mode verifies
history, tracked-file restrictions, fresh ROM matches, plausibility and reports.
Use `--check-only` to run the gate without publishing.

On fork-capable hosts, `--worker-processes N` instead runs complete verification
in 1 through 64 separate processes, including saved-report replay. Game publication
also uses these workers for its source and header plausibility checks. This is
opt-in, requires a single-threaded caller and `--jobs 1`, and applies only to
game verification (`status.py --verify` or the game push gate). Duplicate
destinations stay in one sequential group; results and errors retain source
order. Every original check still runs, and worker failures stop publication.
The default sequential and existing thread modes are unchanged.

For changes to this toolkit checkout:

```sh
python tools/push.py --kit --repo . --remote fork --branch main --check-only
python tools/push.py --kit --repo . --remote fork --branch main
```

Toolkit mode checks history, forbidden game data and tracked Python tool syntax.
It only accepts the executing toolkit checkout; it cannot be used to skip game
verification in a decompilation repository. Run the affected behavioral checks
as well: syntax validation alone does not establish tool correctness.

Toolkit publication requires a clean working tree and index, including no
nonignored untracked files. Decompilation mode verifies an archive of the
captured commit under the checkout's `build/` directory, so unrelated work can
remain in progress. Archive failure stops the gate rather than falling back to
working files. The gate checks that the branch and commit remain unchanged and
pushes that exact commit. `--working-tree --check-only` validates uncommitted
game edits; publication with `--working-tree` requires a clean checkout too.

The archive uses a copy of the selected local ROM. The gate pins `FFTA_ROM`
to that copy during committed-game checks and restores the previous environment
afterward. A failed ROM selection or copy stops publication; the gate never
substitutes a different ROM.

Use `--force` only for an intentional history rewrite. The gate captures the
remote tip before validation and uses an explicit force-with-lease, so a remote
change during verification rejects the push rather than being overwritten.

For a new contribution branch, use `--create-from origin/main` with the intended
`--remote` and `--branch`. The destination must be absent. The gate fetches and
pins that named remote base, requires the current branch to contain it without
new merge commits, and retains all ordinary content and publication checks.
Its final push uses an empty expected-tip lease, so even a concurrent creation
at an ancestor commit is refused. This option cannot be combined with `--force`;
once the destination exists, use the ordinary publication command.

For an existing contribution branch repeatedly overtaken by disjoint upstream
matches, an explicit Linux-only live session can retain its own fresh native
results while the operator rebases between candidates:

```sh
python tools/push.py --repo ../fftadecomp --remote fork --branch contribution \
  --force --publication-session --session-base origin/main --worker-processes 4
```

Startup verifies the captured HEAD, then reads `verify FULL_COMMIT`,
`push FULL_COMMIT`, or `quit` from stdin. JSON event lines accompany ordinary
gate diagnostics. `verified` and `progress-stale` events include `status_block`, `status_assets`,
`fresh`, `reused`, and snapshot/runtime/ROM digests. After `progress-stale`, the
operator may write that block to the README and `docs/status.md`, write the
generated files at the paths in `status_assets`, commit them and submit the new HEAD. Only `verified` authorizes the session's `push` command.
The session does not rebase, edit game files, commit, or load saved success JSON.
After a successful real push, the session remains available for subsequent
additive candidates and advances its destination lease only to the exact pushed
commit. Every later push still checks the destination and upstream and uses an
atomic expected-tip lease. Dry runs retain the prior destination lease.
EOF or `quit` discards its memory. A new process verifies everything again.

Every candidate is archived and checks source/index uniqueness, complete-body
overlap, native plausibility, reports, and progress. Added functions compile
freshly. Changing an existing source or report invalidates all retained results;
removing a source/report or changing any shared committed input refuses reuse.
A newly added match may remove only its `Parked/ADDRESS/README.md` and
`Parked/ADDRESS/ADDRESS.c`. Context-dependent preprocessing (file-presence/time
macros and token synthesis) is refused in session mode, including spliced forms.
Headers, both indexes, mappings, profile artifacts, ROM, toolkit, Python,
capstone, selected compiler/binutils and libraries, search paths and environment
are bound before and after verification. Unknown/broad Python search paths,
committed symlinks and build inputs are refused. Pinning never substitutes old
JSON evidence for a current native verifier result.

Publication rechecks the exact branch HEAD, current linear upstream ancestry,
and both remote tips, then uses the original exact destination lease. A racing
destination update is rejected atomically by Git. The separate upstream branch
cannot be locked by that lease; an update after its last check can still require
another rebase and CI run. The ordinary one-shot gate remains unchanged.

## Reference environment for report replay

Reports from the runtime-bound profiles bind the environment that produced
them, not only the source and the ROM. These include addressed signed
runtime, complete-owner, unsigned divmod, palette, and others that embed an
environment block. Ordinary reports only re-check the compiled bytes. For the
runtime-bound profiles, replay (`status.py --verify`, and so the publication
gate) compares these exactly:

* `toolchain`: SHA-256 hashes of the resolved `$HOME/agbcc/gcc/agbcc`, `cpp`
  (which resolves to `x86_64-linux-gnu-cpp-13`), `arm-none-eabi-as`,
  `arm-none-eabi-objcopy` and `arm-none-eabi-ld`;
* `runtime`: the OS, `platform.release()` (the kernel), the machine, the
  Python version and executable hash, and the capstone version, binding and
  native-library hashes;
* for owner-admission profiles, the SHA-256 of the linked `f.elf`, whose
  layout follows the pinned `arm-none-eabi-ld` (for example its default max
  page size);
* the hashes of this toolkit's own tool sources (producer hashes).

A host that differs in any of these refuses otherwise valid reports from
those profiles, for example with `invalid saved ... report`. The frozen
`081475A4` lineage also requires the pinned tool hashes before compiling.
The environment is part of each report's versioned evidence: an older
reference environment does not automatically replay newer reports. See
[#78](https://github.com/shubshub/fftadecomp-kit/issues/78).

### Report environment recorded since 12 November 2026

Ubuntu 24.04.3 LTS (noble), Linux x86_64, with the following packages.
Use a VM or a host booted into the pinned kernel; a container shares its
host's kernel and cannot select the recorded kernel string independently.

| fingerprint | reference package |
|---|---|
| kernel `6.8.0-142-generic` | `linux-image-6.8.0-142-generic` (GA, `6.8.0-142.142`) |
| Python 3.12.3 | `python3.12-minimal 3.12.3-1ubuntu0.17` |
| capstone 5.0.6 | Ubuntu archive packages `python3-capstone` and `libcapstone5`, both `5.0.6-1`, **amd64** |
| `cpp` | `cpp-13-x86-64-linux-gnu 13.3.0-6ubuntu2~24.04.1` |
| `arm-none-eabi-*` | `binutils-arm-none-eabi 2.42-1ubuntu1+23` |
| agbcc | SHA-256 `63deeb6946e16e5add66cc173fcaa925f58ae56983d4d5a4649389bf8a23776f` |

Install the pinned system packages in a dedicated report environment. Keep
them and the boot selection fixed: changing Python or the running kernel
breaks replay. Superseded builds can leave the main archive;
`snapshot.ubuntu.com` keeps them. The agbcc build recipe below is unchanged.

```sh
V=3.12.3-1ubuntu0.17
sudo apt-get install -y linux-image-6.8.0-142-generic=6.8.0-142.142 \
    linux-modules-6.8.0-142-generic=6.8.0-142.142 python3.12-minimal=$V \
    libpython3.12-minimal=$V python3.12=$V libpython3.12-stdlib=$V \
    python3.12-venv=$V cpp cpp-13=13.3.0-6ubuntu2~24.04.1 \
    cpp-13-x86-64-linux-gnu=13.3.0-6ubuntu2~24.04.1 \
    binutils-arm-none-eabi=2.42-1ubuntu1+23
readlink -f "$(command -v cpp)"   # expect /usr/bin/x86_64-linux-gnu-cpp-13
```

Boot that kernel and confirm `uname -r` is `6.8.0-142-generic`.

**Capstone comes from Ubuntu's `.deb` payloads, not PyPI.** Neither the PyPI
5.0.6 wheel nor a local source build reproduces these fingerprints. The
Ubuntu binding loads `libcapstone.so.5` by soname; the library is identified
from the process's actual loaded mappings. Noble's own default Capstone is
4.x. Extract the exact 5.0.6 packages into a separate directory instead of
changing the system's package sources or replacing its libraries:

```sh
CAPSTONE_ROOT="$HOME/ffta-capstone-5.0.6"
set -e
mkdir -p "$CAPSTONE_ROOT"
cd "$CAPSTONE_ROOT"
ARCHIVE=https://archive.ubuntu.com/ubuntu/pool/universe/c/capstone
curl -fLO "$ARCHIVE/libcapstone5_5.0.6-1_amd64.deb"
curl -fLO "$ARCHIVE/python3-capstone_5.0.6-1_amd64.deb"
sha256sum -c <<'EOF'
f3355618bf327291a5e543e6d8c7a22f2afb98b999c09e6a2ba1fae6e6e9af81  libcapstone5_5.0.6-1_amd64.deb
65c0a1d223a7b74eb4833f213925b2d93ebc379b7de3009885ff28d02de715b0  python3-capstone_5.0.6-1_amd64.deb
EOF
dpkg-deb -x libcapstone5_5.0.6-1_amd64.deb "$CAPSTONE_ROOT/root"
dpkg-deb -x python3-capstone_5.0.6-1_amd64.deb "$CAPSTONE_ROOT/root"
export PYTHONPATH="$CAPSTONE_ROOT/root/usr/lib/python3/dist-packages${PYTHONPATH:+:$PYTHONPATH}"
export LD_LIBRARY_PATH="$CAPSTONE_ROOT/root/usr/lib/x86_64-linux-gnu${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
sha256sum -c <<'EOF'
d08add40b3fb7a6d61c649a9cda8d21dcb660f69a1b78e9c75937eee20c4afdb  root/usr/lib/python3/dist-packages/capstone/__init__.py
1b261c94046e905b77baa1ad37d8958f8f8923acdc2aa392568035e9909fa84d  root/usr/lib/x86_64-linux-gnu/libcapstone.so.5
EOF
```

Both packages are `amd64`, including the Python binding. The library declares
only `libc6 (>= 2.14)` as a dependency and runs on noble. These extracted
payloads were compared byte for byte with the report-producing environment;
a fresh Python process using them reproduced every field returned by
`addressed_signed_runtime_profile.runtime_fingerprint()` and
`toolchain_fingerprint()`. This checks environment reproduction, not a new
full-game audit or compatibility with a different toolkit revision.

From the kit checkout, with the variables above exported, inspect the actual
loaded environment before attempting report replay:

```sh
PYTHONPATH="$PWD/tools:$PYTHONPATH" /usr/bin/python3.12 -c \
    'import json; from addressed_signed_runtime_profile import runtime_fingerprint; print(json.dumps(runtime_fingerprint(), indent=2))'
```

The Python executable hash is
`e50d468e8b0adfb05733f5b87b3cff34829c4a8c1aea50c865aa8bdfe4bb150f`.
The binding/native hashes must equal the payload hashes above. Existing
Python dependencies such as pyelftools are still required; keep any venv
based on this exact system Python.

### Historical report environment, 8 November 2026

The previous full `status.py --verify` result (zero problems, decomp
`15092737a7`, kit `630fde57`) used noble with HWE kernel
`6.17.0-14-generic` (`6.17.0-14.14~24.04.1`) and the PyPI
`capstone==5.0.3` manylinux wheel. Python, cpp, ARM binutils and agbcc had
the same pins as above. That historical result remains valid for that
snapshot; it does not establish replay of the newer reports with the old
kernel and Capstone. Preserve old evidence instead of relabeling its runtime.

### Reproducing the reference agbcc

The reference agbcc is **not** what `tools/bootstrap.sh` produces on noble.
Building with `-g` records the host compiler and the absolute build directory,
so the binary differs between hosts. It reproduces bit for bit when built in
Ubuntu 25.10 (questing) from the 2026-10-30 archive snapshot, at
`/home/user/agbcc`. The build host needs `debootstrap` and `ubuntu-keyring`.

```sh
SNAP=https://snapshot.ubuntu.com/ubuntu/20261030T000000Z
sudo debootstrap --variant=buildd questing /srv/questing "$SNAP"
sudo tee /srv/questing/etc/apt/sources.list >/dev/null <<EOF
deb $SNAP questing main universe
deb $SNAP questing-updates main universe
deb $SNAP questing-security main universe
EOF
sudo mount -t proc proc /srv/questing/proc
sudo chroot /srv/questing env DEBIAN_FRONTEND=noninteractive sh -c '
    apt-get update && apt-get -y dist-upgrade &&
    apt-get -y install git build-essential && useradd -m user'
sudo chroot /srv/questing su - user -c '
    git clone https://github.com/pret/agbcc.git ~/agbcc &&
    cd ~/agbcc && git checkout da598c1 && make -C gcc normal -j1 &&
    echo "63deeb6946e16e5add66cc173fcaa925f58ae56983d4d5a4649389bf8a23776f  gcc/agbcc" |
    sha256sum -c'
sudo umount /srv/questing/proc
```

The `old-agbcc-O2-v1` compiler comes from the same chroot, source commit and
path: build it in a fresh clone with `make -C gcc old -j1` and install
`gcc/old_agbcc` at `$HOME/agbcc/gcc/old_agbcc`. Built so, it reproduces bit
for bit as SHA-256
`88ebbb5b6167ab979f1652e599a5fb134eabe9a93f43122ca019da77a32c29f1`; a
following `make -C gcc clean && make -C gcc normal -j1` in that tree gives
the reference `agbcc` above.

That chroot provides `gcc-15 15.2.0-4ubuntu4`, `libc6-dev 2.42-0ubuntu3.1`,
`binutils-x86-64-linux-gnu 2.45-7ubuntu1.2` and `make 4.4.1-2`. The binary
needs only `libc.so.6` and runs on the noble report host. Install it at
`$HOME/agbcc/gcc/agbcc` for whichever user runs the tools. Reports record that
unexpanded string and the binary's hash, so the report host's user name does
not matter. `/home/user` matters only at build time, because `-g` embeds the
build directory.

Producer hashes are environment-independent. Every toolkit change that edits
a tool file invalidates the reports bound to it, on every host, until they
are regenerated. `status.py --write --verify` regenerates them, except a
report of a selector family that `status.py` replays before compiling: it
refuses that report and leaves it stale, and `match.py` with the report's
selector regenerates it ("Status accounting"). Pair kit bumps with that
regeneration.

## Layout it expects

Commands using automatic ROM selection honor a nonempty `FFTA_ROM` first.
An invalid explicit path fails even if another ROM exists. Without an override,
`baserom.bin` takes precedence; otherwise exactly one existing `.gba` file in
the decompilation root is accepted, with a case-insensitive extension. Multiple
candidates are an error. Optional lookup permits true absence, not ambiguity
or an invalid override.

```
<decomp repo>/
  baserom.bin          the base ROM (gitignored, never committed)
  config/              analysis output: coverage runs, functions, layout json
  symbols/             functions.txt, ffta.sym
  asm/  files/         the split
  src/  include/       decompiled C
  docs/match/          per-function match reports
```

## Cartridge header validation

`analyze.py` checks the 156-byte logo field by SHA-256 without embedding logo
data. The reference digest and complement formula agree with
[devkitPro's `gbafix`](https://github.com/devkitPro/gba-tools/blob/master/src/gbafix.c).
The header complement is the negated sum of bytes `0xA0` through `0xBC`, minus
`0x19`, reduced to one byte. Headers shorter than `0xC0` bytes are rejected.

The baseline FFTA USA header passes both checks: its computed and stored
complement are `0x89`. Earlier reports of a scrambled logo and a computed
`0x85` were analyzer defects, not evidence of ROM damage. Header reports retain
`nintendo_logo_ok` and now include `nintendo_logo_sha256` instead of the invalid
byte-difference count. These checks do not alter the ROM or certify its payload.

Automatic code discovery is bounded to FFTA's main code region below
`0x08150000`. Branch/call traversal and prologue scans do not decode beyond
that boundary, and instructions may not straddle it. Literal data can still
be read elsewhere in the ROM. This is a tool boundary, not an exhaustive
code boundary: installer `0x08002768` references the 176-byte executable image
`[0x08A38A2C,0x08A38ADC)` copied to RAM `0x03005E78`. It contains separate
50-, 60- and 62-byte Thumb bodies plus four alignment bytes. Record bounded,
reference-supported ROM entries without counting their RAM aliases as extra
functions or assuming the RAM image cannot change. Generated function spans
and the main-region function denominator remain provisional. The byte
denominator sums legacy layout segments named `code*`, including segments
beyond the discovery cutoff; those labels are not exhaustive code ownership.

During Thumb traversal, the analyzer also recognizes an adjacent immediate
`cmp` / `bls` guard leading to the five-instruction word-table dispatch
`lsls #2; ldr [pc]; adds; ldr; mov pc`. Registers must agree throughout,
the table must immediately follow its pointer literal, and all entries must
be aligned code-region addresses outside the guard/dispatch/table bytes.
The compare bounds the table to at most 256 entries. Recognized targets seed
provisional discovery; table bytes are not decoded as fallthrough instructions.
`recognized_switch_tables` records the count in layout statistics.

This structural recognition is not a proof that the guard dominates every
runtime path, that a default call never returns, or that each case is a
separate function. It does not relax the matching harness's indirect-control-
flow restrictions or certify complete-function extents. Other switch layouts
remain unresolved; the generated inventory remains explicitly incomplete.

## The matching harness

`match.py` exists because "close" is not good enough in a matching decomp: it
compiles `src/<addr>.c`, assembles, strips, and compares against the ROM bytes,
then prints an aligned diff so you can see *which* instruction the compiler
decided differently.

The comparison covers the named ELF function's entire symbol size, including
literal pools, but excludes assembler alignment padding outside that symbol.
The index row is only a lower bound for that size. A symbol shorter than the row
is refused. When a matching symbol is longer than the row, `match.py` compares all
of it and prints an `index` line that says where the row ends and where the function
ends; the line is not part of the report.
The ELF instruction mode and alignment must agree with the ROM address.
Unresolved relocations are rejected rather than compared as placeholder bytes.
The verifier supports local leaf control flow, including immediate conditional
branches and loops. Every reachable instruction is checked; return-address
provenance and balanced saved-stack depth must agree at joins. Branches cannot
leave the symbol or enter instruction interiors or literal pools, and each
reachable region must have a path to a verified return. This does not prove
termination of arbitrary loops. Interrupts, dynamic stack adjustments and
untracked transfers remain unsupported and fail closed.

In Thumb mode every reached instruction must also be one the ARM7TDMI
executes (kit `#180`). Capstone's Thumb decoder reads Thumb-2 and ARMv5/v6
encodings too, so the walk refuses a reached instruction that is neither a
16-bit ARMv4T encoding nor a BL pair whose halves are exactly the `11110`
prefix and the `11111` suffix. That excludes `bkpt`, `udf`, `cps`, `setend`,
`rev`, `sxt`/`uxt`, `cbz`, `it`, the hint instructions (the only `nop` is
`46c0`), a hi-register `mov`/`add`/`cmp` encoding of two low registers, `bx`
with a nonzero should-be-zero bit, an `stmia` whose writeback base is in the
list but not lowest, `muls` with one register as both operands, a hi-register
`cmp` whose first operand is `pc`, and every other 32-bit decode. The
`stmia` and `muls` cases are operand combinations the ARM
Architecture Reference Manual leaves UNPREDICTABLE for ARMv4T; they are
refused whatever the ARM7TDMI does with them. The `cmp pc` case follows the
2005 edition of that manual (DDI 0100I A7.1.23) on purpose: the 2000 edition
allows R15 there and the ARM7TDMI data sheet defines it. `svc` and `blx` keep their
older refusals. The complete-owner graph (`owner_graph_profile.graph`) applies
the same check (`tools/armv4t.py`) to every instruction of its code ranges, so
the admission paths that replay that graph without the base walk are held to
it as well. Limits: the rule is about encodings, so it says nothing about what
an admitted instruction does; it covers these two decodes, the walks that
consume their instructions, and the dead-alias, dead-argument and switch-thunk
scans that call the checker themselves, so a profile that decodes with its own
Capstone handle and neither runs the base walk nor replays the owner graph
over the same bytes must check its own forms; ARM-mode code is not checked;
and bytes no walk reaches are not checked. The checker decides conditions and
flag setting from the encoding bits, because Capstone carries Thumb-2 `it`
state across one multi-instruction decode; an item must still come from a
decode that starts at that instruction, or from a multi-instruction decode
whose preceding items were all checked (the owner graph and the dead-argument
scan decode a range this way; `it` is itself refused, so no such state reaches
a later item).

Unconditional 16-bit Thumb register moves preserve a proven original return
address, including copies restored to LR. Overwrites discard that fact, joins
retain it only when all incoming paths agree, and calls still invalidate
caller-clobbered registers. Arithmetic, unknown inputs and wider or conditional
moves do not establish return-address provenance.

### Plain report fields and labels

The plain schemas are `elf-symbol-cfg-leaf-v2`, `elf-symbol-thumb-frame-v1`,
`elf-symbol-thumb-calls-v1`, `elf-symbol-thumb-frame-calls-v1`,
`elf-symbol-thumb-data-v1`, `elf-symbol-thumb-frame-data-v1` and
`elf-symbol-thumb-frame-buffer-calls-v1`/`-v2`. A saved report for one of them
must hold exactly the field lines that `match.py` writes for that schema (kit
`#247`, `tools/plain_report_fields.py`). A field line is any bullet: a line
whose first non-blank character (Unicode blanks included) is `*`, `-` or `+`
followed by a blank. After the allowlisted volatile records are removed, replay
refuses a report in which:

1. a field line uses a prefix the writer does not emit for the claimed schema.
   Only the writer's own `* name: ` form at the start of a line can match, so
   indented, `-`, `+` and non-breaking-space bullets refuse. A plausible
   report has no findings list, so the writer emits no other bullet;
2. a field is missing, or appears more than once. On the buffer schemas, the
   other `* buffer ` lines (loop replay, and the BIOS, copy-helper and
   switch-callee summary lines) are exempt: they may repeat, because the
   buffer proof requires them to equal its recomputed lines exactly and in
   order. On `elf-symbol-thumb-frame-v1`, `-frame-calls-v1` and
   `-frame-data-v1`, the `* DMA fill` lines are exempt in the same way:
   replay requires them to equal the recomputed block exactly, right after
   the stack-frame line (see "Immediate DMA fills from a local unit"). On the
   call schemas the `* callee-saved premise:` and `* callee-saved fact:` lines
   (kit #350) are exempt too: replay recomputes them and requires them to be
   equal. The
   two self-call lines appear together or not at all.
   `* compiler:` is required, even though `library_units` alone admits a
   report without it;
3. `* source:` does not name the file `match.py` compiles for this address
   (`src/<ADDR>.c`, else the first `<ADDR>.c` under `src/` in sorted order),
   or `* hand-asm allow list:` is neither `not listed` nor `listed (...)`.
   The source fingerprint already binds that path, so moving a source into a
   module folder needs a regenerated report, as before; the regenerated report
   names the new folder. The hand-asm reason is checked for form only;
4. the field lines are out of the writer's order, or any of them follows the
   `**MATCH` verdict line.

Replay also derives each label from the walk it already runs, as `match.py`
does:

* a `frame` schema requires that the reached Thumb code uses the stack frame,
  and any other plain schema requires that it does not;
* a call schema, or the call summary on a data schema, requires a reached BL
  that leaves the function or re-enters its entry, and any other label
  requires that there is none;
* a data schema requires a literal word that a data relocation could occupy:
  a reached `ldr rd, [pc, #imm]` must load a word inside the function whose
  value lies outside it. `match.py` binds data only through such a word, and
  the walk admits no other PC-relative access.

The addressed signed-remainder path compares the frame label in its own source
check.

**Limit:** replay cannot see relocations, so it cannot tell a named data
literal from a raw constant. In both directions, a relabelled data label still
replays:

* **Downgrade.** A data report relabelled to the call or leaf schema, with its
  data-symbol line removed, replays if the bytes also verify without the data
  map.
* **Upgrade.** A call or leaf report relabelled to a data schema, with a
  current data-symbol line added, replays if its body loads a literal word
  from outside the function, such as a hardware address or another constant.
  A body that loads no such word is refused.

`status.py --verify` closes both directions: it compiles, so it sees the
relocations, and it requires the saved report to equal the one `match.py`
writes (`match.py --check-report`). Of the gates that check a plain report,
only the cached replay, `status.py` without `--verify`, keeps this limit.
`rebuild.py --compiled` does not check a plain report at all, so it accepts both
relabels. "Status accounting" says what each gate compares.

### Archiving closed reservation receipts

Deploy `tools/reserve.py` and the `reservations` workflow together on the trusted
**default branch**, then let older broker jobs finish. The workflow invokes
`broker --archive-closed` under the existing `ffta-address-ledger-50` concurrency
group. Its scheduled/manual runs work even when the ledger already has 2,500
comments; recovery never requires posting another request. Local client updates
provide no archival or deletion authority. The request and ledger schemas,
capacity limits, duplicate guards, and client exit codes are unchanged.

Only the trusted broker writes the dedicated `ledger-receipts-v1` branch using
the repository Git API. It initializes a separate archive tree when absent;
subsequent commits use exactly the captured parent and a non-forced ref update.
Keep this branch permanently, prohibit force pushes/deletion, and restrict its
writers to the serialized broker and trusted maintainers. Permit the workflow's
`contents: write` access to that branch; it never changes the default branch.
Direct ledger/archive maintenance must pause the same writer first.

`issues/<ledger>/pending.json` journals authenticated accepted claim receipts
across the ledger's 64-result retention window. Every 16 processed requests,
and before/after draining, the broker checkpoints receipts. A complete closed
pair is also preserved in immutable `issues/<ledger>/closed/<claim-id>.json`.
Both receipts must be accepted with code 0 and agree on numeric account ID,
lane, address, original claim ID and operation. Original request bodies remain
verbatim, including claim notes and release reason, tried flags and unmatchable
status. Archival does not approve a Parked attempt, alter the unmatchable
registry, or expand MATCHED-only retirement policies in other tools.

Newly processed requests include an acceptance-time body hash only when the
archived body equals the exact request body applied by this broker run. Legacy
bootstrap requires **both** authoritative accepted receipts still retained.
Those bodies are explicitly labelled `snapshot-at-archive`, retain their
created/updated timestamps, and record the acceptance-time hash as `UNPROVEN`.
This preserves current historical evidence without inventing proof of its
original freeform text. Missing receipts are never reconstructed from comments,
labels, published source or an inferred release. Expired receipts without an
earlier durable capture cannot be archived automatically.

Before deletion the broker confirms the published branch/commit/tree and reads
back every changed blob by its Git identity. It then rechecks the ledger and
both complete comment snapshots immediately before retiring a pair. Active
addresses (including newer claim generations), the current cursor comment,
unconfirmed/rejected requests, foreign owners and mismatched control fields
are excluded. At most 16 pairs are retired per pass. A publication failure,
ref conflict, uncertain readback or edited snapshot authorizes no deletion.
There is no automatic retry of a Git mutation. Partial comment deletion is
recoverable from the already-published complete pair; a later broker run checks
remaining snapshots and removes only still-present members. Completed receipts
remain in Git after the pending index is pruned. GitHub has no atomic multi-
comment delete or lock against comment editing; the final snapshot check and
single trusted writer are required, and an external edit/write must halt the
run rather than be reconciled by overwriting evidence.

Focused offline checks (all GitHub responses are fixtures, with no network or
live ledger writes):
`PYTHONDONTWRITEBYTECODE=1 python -m unittest discover -s tests -p 'test_reservation*.py'`.


### Fixed Thumb stack frames

The framed profiles additionally support 16-bit `sub sp, #N` / `add sp, #N`
and direct aligned word `ldr` / `str` accesses through SP. Allocations are
tracked alongside pushed registers. Deallocation cannot cross entry SP, all
returns must restore entry depth, and control-flow joins require equal depths.
Stores update the affected word's return-address provenance; loading an incoming
argument never establishes a return address. Stores outside the tracked frame
are rejected, and so are stores into pushed words: a direct `str` must land in a
word allocated by `sub sp` on every incoming path, never in a saved register or
the saved return address (`stack-frame store overlaps a saved register or
return-address word`). The walk does not otherwise prove that R4-R11 are
restored: popped registers are not compared with pushed ones. Calls invalidate
return-address facts in allocated local/outgoing words, retaining pushed-save
facts only under the existing ABI call assumption.

Local-array addresses formed by 16-bit register moves and constant additions
or subtractions are tracked relative to entry SP. Aligned byte, halfword and
word loads through these aliases must stay inside the allocated/pushed frame;
stores must stay inside allocated local words, whether the alias was formed in
the owner or returned by an inspected callee (`stack-alias store overlaps a
saved register or return-address word`). Partial stores invalidate the affected
word's return-address fact.
Register-indexed accesses, including signed byte/halfword loads, additionally
require an exact constant established by a 16-bit immediate move or register
copy. Writes and restoring pops discard constant facts; calls discard them for
caller-clobbered registers, and joins retain only identical constants present
on every incoming path. Unknown or arithmetic-derived indices are rejected.
The same exact constants permit the 16-bit `add Rd, sp, Rd` form for low
registers `r0`–`r7`, producing an alias bounded by the existing frame checks.
High-register destinations and wider additions are not supported by this
extension.
An adjacent narrow `movs Rd, #N; lsls Rd, Rd, #S; add Rd, sp, Rd` sequence
may additionally form a low-register alias. The shift must be nonzero and the
exact unsigned result must fit 32 bits; the existing allocated-frame bounds
then apply. The move and shift must be the unique predecessors of their next
instructions, preventing a branch from supplying another offset. This local
proof creates only the stack alias: shifted values still do not establish
general register-index constants, and other arithmetic-derived offsets fail.
An adjacent 16-bit PC-relative literal load into `r0`–`r7`, followed by the
exact `add Rd, sp, Rd` encoding for that same register, may also form an alias.
The in-symbol aligned literal must contain an unsigned, word-aligned offset
at most 4096 bytes, and the resulting address must pass the existing frame
bounds. The load must be the addition's sole CFG predecessor, and its literal
cannot overlap reachable code. This value supplies only the alias formation;
it does not establish a general register-index constant. Nonadjacent loads,
different registers, dynamic offsets and other encodings remain unsupported.
Alias facts must agree exactly at control-flow joins, unless every register
whose alias differs is dead at the join (`stack_alias_overwritten_before_use`):
no path from the join reads it, calls, raises a SWI, returns, writes PC another
way or leaves the body before an unconditional write of it. That is liveness,
computed as a least fixpoint, so a loop that never reads the register is dead
too: no pass of it can observe the value, and every way out of it is checked
like any other path. Such a register is dropped at the join. The stack-argument
walk does this before it keeps two offsets apart (`stack-split-join-v1`), so a
join discharged this way prints no `buffer split join` line; and a callee is
inspected past such a join, with every rule on what it leaves in its registers,
instead of its call falling to `thumb-dead-stack-register-v1`. Pushing or storing these
pointers, unsupported pointer arithmetic, and carrying an
alias across a call in a caller-clobbered register are rejected by these
profiles. The separate buffer-call profile below requires additional ROM
verification for that last case. Callee-saved
aliases survive only under the existing ABI assumption and are cleared when
their registers are restored by a pop.

An exact 16-bit Thumb STMIA may store scalar low registers through a known,
word-aligned stack alias. Its nonempty register list must exclude the base;
each word must be an allocated local word. Each store applies the scalar store's
saved-return and pointer-word effects, and the base retains its exact incremented
offset after writeback. Stored stack pointers, other modes and encodings, and
out-of-frame or misaligned spans remain rejected. Writeback does not relax
alias joins: a loop with differing live pointer offsets still fails verification,
except for the counted loops a stack buffer walk replays pass by pass
(`### Counted stack-cursor loops in stack buffer walks`).

Canonical 16-bit Thumb `cmp r0-r7, #0` may read an already tracked alias into
a current, definitely allocated local word. Pushed-save slots, entry-SP and
one-past addresses, dangling aliases, other comparison operands and encodings
do not qualify. This changes only the permitted read: alias and return-origin
facts remain intact, and both conditional branch successors are checked without
assuming that SP is nonzero. The separate incoming-buffer alias pass is not
expanded. Existing frame schemas, fingerprints and replay checks are unchanged;
the same instruction-derived rule runs during fresh verification and replay.
The fixed-frame exclusions in division, switch and function-address profiles
still apply.

Thumb has no SP-relative byte or halfword load. When a frame is too large for
the `ldrb`/`ldrh` offset range, agbcc reads a narrow fifth or later argument
with `add Rd, sp, #imm; ldrb Rd, [Rd, #imm]` (or `ldrh`). The ordinary
direct-call, data and buffer-call frame profiles accept exactly this pair: a
16-bit `add Rd, sp, #imm` that addresses entry SP or above, immediately followed
by `ldrb` or `ldrh` with that same low register as base and destination. The
load overwrites `Rd`, so the address never becomes an alias and cannot reach a
join, call, store or return. The bytes read must lie in one aligned incoming
word that a direct `ldr Rt, [sp, #imm]` at the same depth could read, which
bounds the read to SP+1020. When the load's own offset reaches the argument,
agbcc copies SP instead: `mov Rd, sp; ldrh Rd, [Rd, #imm]` is the same pair when
the load reads at or above entry SP, and an ordinary alias of the frame when it
reads below. The pair therefore reads nothing that the existing direct incoming
reads cannot. As for those, the argument count, caller
allocation and value are not proved. Every other use of such an address still
fails with "stack alias arithmetic leaves the tracked frame". That includes a
store, a word or signed load, another destination or base register, an
intervening instruction or arithmetic. Stores into the incoming area are still
rejected. The addressed, owner, switch, function-address, runtime and inventory
profiles keep their existing refusal, and so does the walk of an inspected callee:
the forwarding of stack addresses rests on a callee not reading half of an
argument word. Frame schemas are unchanged, and saved reports replay through the
same rule. A verifier without it refuses a report that uses the pair.

An adjacent 16-bit PC-relative `ldr r0-r7, literal` followed by the exact
16-bit `add sp, r0-r7` encoding also establishes a fixed adjustment when the
aligned in-symbol literal contains a nonzero signed multiple of four, at most
4096 bytes in magnitude. The load must be the addition's sole CFG predecessor;
no branch may bypass it. A literal allocation cannot grow the tracked frame
beyond 4096 bytes, including saved registers. The existing depth joins, local
access bounds, return provenance and balanced-return checks still apply, and
the literal must not overlap reachable code. This rule introduces no general
register constant, buffer-index or pointer fact. The incoming-buffer pass uses
the same proven adjustment. No new report schema or opt-in is required.

Other register-controlled SP writes and untracked stack-pointer transformations
remain rejected. This is a bounded CFG profile, not a general proof of memory
safety, pointer lifetime, or callee behavior. A frame address left in a return
register is refused or stated as described in "Frame addresses at a return";
null-comparison support does not introduce a new pointer-return policy.

### Frame addresses at a return

Every `verify_leaf_instructions` walk checks the registers it returns with (kit
#538). The stack-argument buffer walks already refused a frame address in R0-R3
at a return, except for the R2/R3 projections of their type-gated opt-in
profiles (root-return scratch, direct output, known query, map record); the
restoring owner's frame proof refused one at every exit; and per-function
profiles with walkers of their own check their own exits. The other walks - the
plain and version-1 walks of the default path, the self-call walk, the
restoring owner's acyclic and ignored-leaf walk, the structural walk of a callee
a version-1 proof inspects, and every other `verify_leaf_instructions` walk
without a stack-argument proof - did not look, so a function returning the
address of its own expired frame was admitted. Its caller then holds an address below its SP, where its next
callee builds its frame and can be made to write through it into its own saved
registers. `tools/return_scratch_profile.py` holds the rule:

* a frame address in R0 or R1, the result registers, refuses (`local stack
  pointer escapes through a return register`);
* one in R2 or R3 refuses too, except in the root walk of a function whose report
  is one of the plain framed schemas (`elf-symbol-thumb-frame-v1`,
  `-frame-calls-v1`, `-frame-data-v1`). There the existing
  `thumb-discarded-exit-scratch-v1` premise applies - R2/R3 carry no results
  under the agbcc Thumb ABI - and the report states it and every return site,
  register and entry-SP offset it covers, after the stack-frame line:

  ```
  * stack frame exit scratch premise: `thumb-discarded-exit-scratch-v1` r2/r3 are discarded scratch at external returns; no result values are returned through them
  * stack frame exit scratch: `0x0801CADE r3 -12`
  ```

  The restoring owner's acyclic and ignored-leaf walk applies the same premise
  and records the sites in its owner proof as `discarded_exit_scratch`, as its
  frame proof records its own, so the owner evidence on the report carries them.
  The premise is about the callers, which no walk checks (after a call every
  walk treats R0-R3 as unknown scalars, not as dead), so it is always recorded;
* an address into the caller's frame (entry-SP offset zero or more) refuses in
  every register, and R12 keeps the exemption it has in the stack-argument walks
  (IP is scratch, not a result register);
* a callee inspected by a version-1 proof refuses a frame address in any of R0-R3
  at its return: its consumer is a known caller.

Replay re-walks with the premise only when the report states these lines and
requires the recomputed lines to equal them, so a report without them does not
replay for a function that needs them. `0801CAB8`, `0809B120` and `08127380`
leave a local's address in R3 at their returns and state the premise, and
`0809C9E8` (restoring-owner-acyclic-v1) records one in R2; nothing in the ROM
returns its frame in R0 or R1. A frame address that outlives its frame through
memory rather than a return register is outside this check. Boundaries are in
`tests/test_return_frame_alias.py`.

Framed reports use `elf-symbol-thumb-frame-v1` or
`elf-symbol-thumb-frame-calls-v1` and require an explicit stack-summary line.
The linked variant also requires the usual mapping fingerprint and call
summary. Existing unframed schemas remain accepted without report churn.

### Standing frame premise

The frame proof protects the saved registers, the saved return address and the frame words whose
contents the walk relies on only against the stores it can place: through SP, and through a tracked
stack alias, in the root walk and in every walked callee. A store through any other base is not
checked, and a call or SWI is walked only when a frame address reaches it. Inside walked code
every SP-derived value is tracked, and an escape is refused or premised by its own line, with one
exception: a callee that saves R4-R11 leaves their values below its caller's SP, and the walk does not
record a frame address left there by such a push. SP may therefore not move down after a call, over
words the callee may have left (`SP moves down after a call`; `tests/test_stack_reallocation.py`). A
later callee that reads a word of its own frame before writing it could still find the address there;
the premise below covers it, and no line of its own states it. That a pointer from
outside (an incoming argument, a word read from memory, a result of code that is not walked, an
absolute address) never addresses the live frame, and that code the walk does not inspect does not
write it, is assumed, not proved. This holds on every framed walk, buffer proof or not, so every MATCH
report whose function holds a frame word states it, directly after its `* verification:` line:

```
* frame premise: `untracked-pointer-frame-v1`; unproved premise: no pointer the walk does not derive from SP (an incoming argument, a word read from memory, a result of code the walk does not inspect, or an absolute address) addresses stack that this function or a callee the walk inspects has allocated, except an escaped address used only as an escape premise of this report states; and no code the walk does not inspect (a callee, the BIOS, DMA or an interrupt handler) writes that stack other than the stack arguments it is passed, except as a summary or premise line of this report states
```

Its exceptions defer to what the report's own lines state: an escaped address that an escape premise
covers, the stack arguments a callee is passed (which it may write), and any write a summary line or a
premise line (an escape premise, a call-via premise) allows.

A function holds a frame word when code reachable from its entry writes SP (`tools/standing_premise.py`,
`holds_frame`): a push, a pop, an SP adjustment or a move to SP. The test follows fallthrough, B and Bcc
targets and local BL long branches inside the span, and is conservatively true when it reaches code it
cannot decode or follow (a computed PC write, running off the span) or when `config/functions.json`
gives no unique mode for the address. A frameless function's report carries no line. A frameless
function has no frame word for the premise to protect.

The line is carried centrally, so no report writer can omit it. `match.py` adds it to the report its own
writer renders, before `--check-report` compares and before it writes. It adds it to the report a
selector's writer wrote, as `issue_with_volatile_records` does for volatile records.
`match_evidence.report_matches` requires it exactly once, verbatim, in its place, iff the premise
applies, and none otherwise, and removes it before any schema replay runs; the report's `* ROM bytes:`
line must equal the ROM every replay reads. Every schema replay sees exactly the text it saw before.
`issued_report_pins` runs only after `--check-report` has found the whole saved text, line included,
identical to the one `match.py` writes now, so it reads the report without the line. The line is bound by recomputation and whole-text
comparison, as the callee-saved premise lines are; it is in no proof digest. A rule that keeps a fact
across stores the walk cannot place calls `standing_premise.require(data, root, address)` and names
`untracked-pointer-frame-v1` in its own fingerprinted evidence. `require` accepts only where the report
prints the line: the bytes must be the ROM's whole indexed span at the address, the mode is the mapping's,
and the walk reaches an SP write, or an instruction it cannot follow, inside those bytes (running off
their end proves nothing).

### Callee-saved registers holding stack addresses (kit #350)

Where the walk has a buffer proof, and in the stack-index analysis, a call made
while R4-R11 hold a frame address (exact or ranged) also walks what the call
executes (`callee_saved_watch.py`). The callee may save and restore the value, but
no bit that depends on it may reach a use:

* a load or store address or index, or the bits a store writes outside the walked frames;
* a comparison, a conditional branch on flags it set, or a carry into ADC or SBC;
* a SWI argument or a branch target;
* an unresolved callee in R0-R3 or R12. IP is scratch that thunks and veneers read
  (`_call_via_ip`), so a watched value there refuses, as kit #348 refuses a ranged R12.
  A frame address that a walked callee returned and the caller merely left in IP is an
  argument like any other of an unresolved call: the code may write the words it can
  reach, and the premise states that it does not branch to it. At a SWI it is no argument
  (below).

Each watched register must hold its own value again at the return. A dependent value
left in R0-R3 or R12 is handed back, and the caller's code after the call must not use
it; flags left depending on one are handed back the same way. A frame address left there
is handed back as one the caller may not use, other than in a comparison. The model:

* **Frames.** SP is an exact offset from the SP at the call. Every SP-derived value is a
  frame address, never an unknown scalar:
  * exact, one of a few exact words, or one of a proved range (an index whose unsigned
    range a mask, a narrow load, a compare or a loop bound proves; every word it may reach
    is checked, with no premise);
  * a stack array base plus or minus an unknown index: somewhere in the frame it was
    taken from (premised, below);
  * after any other arithmetic, or rebuilt from stored bytes: of unknown provenance. An
    access through one refuses.

  Arithmetic on a frame address keeps the bits that are the same for every frame address
  (the stack is IWRAM, 0x03000000-0x03007FFF). A result that is the same for every frame
  address carries no address and is a plain number: x != 0 (agbcc's branchless
  `negs`/`orrs`/`lsrs #31`), the IWRAM page (`lsrs #24`, `#30` or `#31`), the distance
  between two tracked frame addresses, or between two addresses in one probed input's
  object. Any other result that cannot be a whole address is bits of one, tracked with the
  frame address it came from, so that shifting it back into the high bits makes an address
  of unknown provenance again. An address of unknown provenance remembers the frame
  addresses it was computed from, so bits taken from it name their source too. No range
  test stands in for that: a value below 0x02000000 may still be part of an address. A
  narrow store over a frame address leaves its other bytes marked as part of one.
* **Registers.** A register's constant, range, signed range and the compare that decided a
  branch are dropped whenever the register changes, including across a summarised call
  that does not return it unchanged. A pop restores what was known of the register its
  push saved, and a word load from a frame word what was known of a plain number a word
  store wrote there (a function pointer kept in a local still resolves its call), unless
  the word was written in between. Ranges are widened only where a loop starts (the target
  of a backward branch), to the compare constants of every function on the call chain. A
  range that only that widening produced, and that no comparison with a proved value has
  bounded since, is an unknown index where the words it would reach overrun its object
  (a push, the owner's frame or below SP): premised (INDEX), not checked word by word.
  A comparison with a proved value proves the bound it sets on its edge. Where every
  path into a loop head but the widened one arrives bounded, the walk is repeated with
  the head's range the join of those paths, proved while every path stays inside it, and
  the first pass's lines are dropped. So a compare-bounded loop that overruns its array is
  checked word by word and refuses.
* **Reviewed bounds.** Where a check refuses because a callee indexes an array of its own
  with a value the walk cannot bound, the decomp can state the bound in
  `config/callee_watch_bounds.json` (`watch_bound_profile`). An entry is keyed by the
  function that holds the instruction and holds for every caller of it: a review, rows of
  a site, `R7@0x0812FFC2` and a bound, and the ROM functions and tables the review rests
  on, with their SHA-256. The refused check is made once more, and at each row's site the
  register's range is cut to the bound. A register that may hold an address or a watched
  value takes no bound, a range that never lies below it refuses, and an entry that is used
  must have every row reached. If the repeated check refuses too, the first refusal stands.
  Each row used is one `* callee-saved premise:` line with the review and the ROM items.
  The bound is not proved. An entry whose ROM bytes differ, or whose instruction does not
  read the register, is an error.
* **Stale words.** A word below the checked call's SP that the walk has not written holds
  whatever earlier code left there, perhaps any frame address. After an unresolved call or
  a SWI, every word below SP is stale again, except that a word holding a watched value
  keeps those bits: that code need not overwrite it (an unresolved call's premise says it
  does not). After a summarised callee, a word below SP holds what the summary says the
  callee leaves there; a word it does not surely write keeps what it held, frame addresses
  and watched values included, and may hold what the callee left (stale) below the highest
  SP at which the callee runs code that is not walked (or recurses). A word written on
  one path only, or by a store that may have gone elsewhere, may still be stale. A word
  load that may find nothing but what earlier code left, besides what the walk wrote, is
  premised at that load where what it reads is used as an address or escapes (UNSET,
  below); as a branch target, or handed to code that is not walked, it stays an address of
  unknown provenance. Walked code refuses on such a word as on any other address of unknown
  provenance: a branch to it, or an access through it where UNSET cannot hold. The bytes a
  narrow store does not write of such a word stay stale.
* **Nested callees.** A nested callee runs in its caller's context, so its stack
  arguments and anything else above its entry SP are the caller's tracked words. The
  words a walked callee leaves below SP are kept, so a later callee sees them. The checked
  callee's own frame starts at its entry SP: a store at or above it writes the owner's
  frame and refuses, as the core's walk refuses it, except a plain value stored to a word
  the callee also reads there as a stack argument (ARGS, below).
* **Summaries.** A callee reached while only a saved copy is live, with no dependent
  register and clean flags, may be skipped with a summary, probed once with symbolic
  inputs. The summary lists:
  * every access it makes through its register and stack-argument inputs, and the inputs
    that decide a branch (where the caller knows such an input, the callee is walked
    there, on the paths it takes);
  * what each register holds at its return, including bits of addresses and lazily
    premised values;
  * the words it leaves below its entry SP;
  * the input words a full-word store writes on every path, which overwrite the caller's
    words where the input is one exact frame address, and the input bytes a narrow store
    writes on every path (a store whose address may be something else, such as the
    callee's own local, writes no input surely);
  * the words of its own frame it reads at an unknown index, or a callee of it reads,
    where a path may not have written them ("early" reads, below);
  * the unresolved calls, SWIs, indexed accesses and the other premised sites it reaches,
    with the frame words of its own that hold its inputs. These are premised where the
    summary is used, against the values there, and at the callee's own sites: an access
    at an unknown offset through an input, or a narrow load through one, is stated where
    the callee makes it, and the stale words code it does not walk can reach are stated at
    every such site that is given frame addresses.

  An access at an unknown offset through an input that is an exact frame address there
  stays inside that object (INDEX, below). Arithmetic on an input carries the input as its
  source: where the input is plain data, so is the result; where it is a frame address, the
  result is bits of that address or an address of unknown provenance there, and the callee
  is walked there if it uses one. A probe marks the bytes of its own frame that a path may
  not have written: they hold what its caller's walk has there, a watched value perhaps,
  which the probe does not know. A store that may miss a word (through one of several
  addresses, at an unknown index, by a callee on some of its paths, or by unresolved code
  given the word) or that writes part of it keeps the rest marked, and so do joins and the
  words a callee leaves on some of its returns only; where the summary is used, a marked
  word a callee leaves keeps what the caller's word held. What unresolved code inside the
  callee may hand back from objects the caller passed is found in the caller's frames. It
  is added to every register and leftover word through which the probe has an input handed
  back. The summary is not used when an access reaches a dependent value, a saved word or
  the caller's frame, when it reads as plain data a word that holds a frame address or part
  of one in the caller's state, when an input address or bits of one escape to memory the
  walk does not track (by its own store or a nested callee's), when it reads back marked
  bytes of its own frame, when an early read finds more in the caller's state than
  earlier code may leave there (a watched value; for a whole word, an address; for bytes,
  part of an address where the word cannot be plain data; below a recursion's first frame,
  where its deeper levels read, a watched value), when a word it leaves below its SP holds
  an input that cannot be stated there, or when a function pointer it calls through is
  known at the call site; the callee is walked in context instead. Recursion iterates the
  summary to a fixpoint. The summary states the words its first level leaves below its
  entry SP, stale where its deeper levels may write them. The callee's own frame addresses
  are then one span released at its return, and a premised site reached at several SPs,
  by recursion or by call paths of different depth,
  keeps the words named from its shallowest execution. Its line names the recursions it runs
  at every depth of, with their frames, and claims every word of the stack between each
  execution's SP and the entry of the summarised callee as well. A union over depths would
  never converge, because each level names the levels above it a frame further away. The
  bounded stack region covers every level.

  The test `tests/test_callee_saved_summaries.py` checks, on the retail ROM, that for every
  callee check the decomp's shipped reports make, summaries admit nothing the walk in
  context refuses and state every line it states. No check is exempt. A walk in context
  that hits its budget is run again with a raised one (minutes, about 1 GB), and one that
  cannot end because a callee recurses past the depth limit is compared by induction: that
  walk skips with summaries only the recursive calls. At a site stated at several depths,
  every word the walk in context names is either an address the summaries name there or a
  word between that execution's SP and the entry of the summarised callee. The registers are
  compared as everywhere else.
* **Code that is not walked.** An unresolved call or a SWI given frame addresses (in
  R0-R3 or R12, or in the words of the calling function's frame, where its stack arguments
  are) may write any word of their objects that no push wrote, and any object it finds
  addressed there, with a plain value or any of those addresses (an enumerated SWI, only
  what GBATEK documents: BIOS premise). It may return one in
  R0-R3 or R12: exactly as given, or anywhere in its object, which is at most the run of
  live words around it that no push wrote (stated in the call's premise). A frame address
  below SP (a returned callee's frame) is of an object below SP. A word it can reach that
  holds only what earlier code left, a word of the calling function's frame that nothing
  has written among them, is no address under STALE (the word is named there); a value
  read from such a word and handed on is one of unknown provenance.
* **Bits and flags.**
  * AND, ORR and BIC with a known constant fix bits, known shifts move them, and sums and
    NEG carry them upward.
  * A product, a rotate, or a shift by an unknown amount depends on every bit.
  * Flags are tracked per flag. An instruction that does not write a flag (TST writes
    only N and Z) keeps its dependence, and so does a call that is not walked or a SWI.
    A compare of known constants decides its branch.
* **Thunk calls.** A `_call_via_rN` call is walked at rN's destination when a literal, a ROM
  word, another thunk or a summarised callee that preserves rN gives it. A destination in
  a ROM wait-state mirror is folded onto the ROM it names (kit #377).

The walk is deterministic: stale words that several sites of a summarised callee can reach
are named at each of them, so the report does not depend on the interpreter's hash seed.

#### Premises

Before kit #350, the walks carried R4-R11 across a call unchanged, so every class below
was assumed silently, everywhere: that a callee never reads, compares, stores or hands back
those values, never stores through them, and never builds an address from what they point
at. Each class is now stated in the report, one line per site that relies on it, with the
registers and frame words relied on. A line is offered only where the premise can be true;
where it cannot, the check refuses. Replay recomputes every line and requires the report
to carry exactly those lines. A site reached at several depths is stated once, with what
the claim covers at the deeper ones.

Every class is *analysis precision*: a premise the walk could remove by modelling more
(walking the code it cannot resolve, carrying a count or a flag across a call, bounding an
index from the code that sets it). One premise is a *game-state invariant* instead, true
only because the game never reaches some state: the INDEX premise at 0x0809AC22 (the
iterator's append), whose line adds "game-state invariant: the battle has at most 13
registered units (a design limit the scene and script data keep; not enforced by code)".
The decomp side checked every reachable battle (213 scene contexts) and found at most 13.
UNSET is precision where the read is guarded by a count the walk does not correlate with
the writes (0802C270, 08132208); an unguarded read of what earlier code left, used as an
address, would itself be a game bug.

##### Unresolved calls and SWIs

*Assumed before:* code reached through an unresolved function pointer, outside ROM or in
the BIOS left R4-R11 and the caller's frame alone.
*Stated now:* the call or SWI, with the callee-saved registers and frame words that depend
on owner stack addresses there, or "given frame addresses" where it receives only those.
The premise: that code uses the values those registers hold on entry only to save and
restore them, neither reads nor writes those frame words, and returns no address into the
caller's frame except within the objects it is given. The last clause is the trust kit
#398 and #402 already place in a callee nothing walks: it returns no address into its
caller's frame. Nothing in R0-R3 or R12 may depend on a watched value or address a word that
does; that refuses. Where R12 holds a frame address a walked callee returned (agbcc leaves
such dead pointers), that address is one of the arguments, and the premise adds that the
code does not branch to it. At a SWI, R12 is no argument: the BIOS dispatcher pushes R11,
R12 and LR, loads R12 with the routine's own address before branching to it, and pops them
before it returns. Such an address left in R12 at a SWI is stated as a register the BIOS
saves and restores, under the BIOS premise. For the SWIs the decomp's reports reach, the
premise also states what the routine stores into the objects it is given, as GBATEK
documents it: Div (0x06), Sqrt (0x08) and ArcTan2 (0x0A) store nothing to memory; CpuSet
(0x0B) and CpuFastSet (0x0C) store only data they copy from those objects, so an address
copied stays an address; BgAffineSet (0x0E) and ObjAffineSet (0x0F) store only numbers
they compute. Such a SWI given frame addresses is stated at its site even when nothing
there depends on an owner stack address, and the line names the routine. Any other SWI,
like code reached through a function pointer, may store any address it can reach.

A value depending on an owner stack address in R0-R2 at a SWI refuses. In R3 it refuses too,
unless the SWI is on the kit's list of BIOS inputs (`BIOS_CALLS` in `volatile_semantics.py`,
from GBATEK) and that list does not give it R3. agbcc's `pop {r3, ...}; mov r8, r3` leaves such
a copy in R3, and a wrapper like `svc 0x0A; bx lr` never sets it. The site gets its own line:

```
* callee-saved premise: SWI 0x0A (ArcTan2, inputs R0, R1) at 0x08141860 in 0x08141860 with R3 depending on owner stack addresses or on a frame address a callee returned; unproved premise: a BIOS call reads no argument register GBATEK does not list as its input
```

R3 still counts as holding the value after the call, because a routine may leave it as it was
(CpuFastSet with a count of zero does). ObjAffineSet (0x0F) takes R3 and refuses, and so does
any SWI that is not on the list. R2 has no such exception: the BIOS dispatcher stores it below SP.

```
* callee-saved premise: call at 0x080D4632 in 0x080D45D0 through _call_via_r3 to an unknown address, with R12 holding a frame address a callee returned; unproved premise: code reached through an unresolved function pointer, or outside ROM, uses the values those registers hold on entry only to save and restore them, neither reads nor writes those frame words, returns no address into the caller's frame except within the objects it is given, and does not branch to the address R12 holds
```

##### INDEX: indexed stack accesses

*Assumed before:* a callee's accesses through a stack array never reached the caller's
saved registers.
*Stated now:* each access through a stack array base plus an unknown index, or through one
of several exact addresses, with the excluded words that matter (saved, below SP or in
another function's frame). The premise: the access stays inside that array. Such an access
reaches only live words of the frame it was taken from that no push wrote, and a store
there may change any of them. Exact candidates are checked exactly, never premised. An
index whose range a comparison proves needs no premise; one whose range only widening
gave is premised where it would overrun its array. Where no admissible word is reachable,
the access refuses.

##### STALE: words code that is not walked can reach

*Assumed before:* uninitialised stack words and partly overwritten addresses never fed an
address to code that is not walked.
*Stated now:* each unresolved call, SWI or summarised call whose code can reach frame
words that were never written, that hold part of a frame address, or that hold an address
of unknown provenance. The premise: those words hold no frame address that earlier code
left there, and that code neither copies nor builds an address from them.

##### UNSET: word loads that may find what earlier code left

*Assumed before:* a word the walk could not prove written (an array a callee filled
through an index, a local written on one path) never held a frame address left by earlier
code.
*Stated now:* the word load and the words it may read unwritten, where what it reads is
used as an address or stored where the walk does not look. The premise: it reads no frame
address that earlier code left there. A word that may also hold an address of unknown
provenance written by the walk is not covered, and an access through it refuses.

##### ESCAPE: frame addresses stored where the walk does not look

*Assumed before:* a callee never stored a frame address, or bits of one, to memory outside
the frames.
*Stated now:* the store site, the memory written (an address, or the base register and
offset) and the frame words addressed. For a whole address the premise is that code that
loads that address back while its frame is live uses it only inside the object it
addresses. For bits of one (a halfword written to a DMA address register, a byte, or any
other part that varies with the frame address) the line names the frame words whose
address it is, and the premise is that no code rebuilds an address from those bits. Either
is refused where the address may reach a saved register, a return address, a word below
SP, the owner's untracked frame or a word that depends on an owner stack address, and
bits of an address of unknown provenance refuse. A value that is the same for every frame
address carries no address and needs no line. Where that memory may still hold a whole
address when its frame is released, a `* callee-saved fact:` line says so: the address
dangles, and the premise covers only loads while the frame is live.

##### READ: bytes that may be part of an address

*Assumed before:* bytes read from the stack were never part of a frame address.
*Stated now:* a narrow load whose bytes, read from a word that may hold plain data
instead, are rebuilt into an address that is then used or are stored where the walk does
not look, and a narrow load in a summarised callee, through one of its inputs, of a word
that may be uninitialised or hold part of a frame address (stated at that load). The
premise: those bytes are plain data, no part of a frame address. A byte of a word that
certainly holds a frame address stays bits of one, and an address rebuilt from it refuses.

##### REBUILT: words a narrow store may have partly overwritten

*Assumed before:* a narrow store never left part of a frame address behind.
*Stated now:* a word load of frame words that a narrow store through a stack array address
may have partly overwritten while they held a frame address, where what it loads is used as
an address (a load whose value is only masked or stored back needs no premise). The premise:
that store missed those words, so they hold the whole address used. Where the store
certainly wrote the word, the load is of unknown provenance and an access through it
refuses.

##### ARGS: a checked callee's own stack arguments

*Assumed before:* a callee never wrote above its entry SP.
*Stated now:* a store by the checked callee above its entry SP of a plain value to a word
it also reads there (agbcc's `p += 4` on a fifth or later argument). The premise: the
callee's stack arguments cover those words, and its caller does not read them after the
call. A store there of a frame address or a dependent value, or to a word the callee never
reads as an argument, refuses.

```
* callee-saved premise: call at 0x080117A4 in 0x0801174C through _call_via_r2 resolved to 0x03005E79 (IWRAM), with the frame word at sp+32 depending on owner stack addresses; unproved premise: code reached through an unresolved function pointer, or outside ROM, uses the values those registers hold on entry only to save and restore them, neither reads nor writes those frame words, and returns no address into the caller's frame except within the objects it is given
* callee-saved premise: SWI 0x0E (BgAffineSet) at 0x08141864 in 0x08141864, with R4 depending on owner stack addresses; unproved premise: the BIOS uses the values those registers hold on entry only to save and restore them, neither reads nor writes those frame words, stores into the objects it is given only numbers it computes, and returns no address into the caller's frame except within the objects it is given
* callee-saved premise: indexed stack load at 0x080D7540 in 0x080D74E0, excluding the frame word at sp+28 (saved, released or in another function's frame); unproved premise: an access through a variable index or pointer into a stack array stays inside that array, so it reaches no saved register, return address, word below SP or word of another function's frame
* callee-saved premise: address of the frame words at sp+0,sp+4,sp+8,sp+12,sp+16 stored to the memory at R0+0x0 at 0x080117B4 in 0x0801174C, with the frame word at sp+32 depending on owner stack addresses; unproved premise: code that loads that address back while its frame is live uses it only inside the object it addresses, so it reaches no saved register, return address or word that depends on an owner stack address
* callee-saved fact: the memory at R0+0x0 may still hold the frame address stored at 0x080117B4 in 0x0801174C when 0x0801174C returns at 0x0801184C, releasing that frame; the address dangles: the escape premise covers only loads while the frame is live
* callee-saved premise: bits of the address of the frame word at sp+12 stored to 0x03000946 at 0x080034F0 in 0x080034B8, with the frame word at sp+120 depending on owner stack addresses; unproved premise: no code rebuilds an address from those bits
* callee-saved premise: code not walked from 0x080117A4 in 0x0801174C can reach the uninitialised, partly overwritten or unknown-provenance frame words at sp+0,sp+4; unproved premise: those words hold no frame address that earlier code left there, and code that is not walked neither copies nor builds an address from part of a frame address or from an address of unknown provenance
* callee-saved premise: word load at 0x0802BA8E in 0x0802BA40 of the frame words at sp+0,sp+4,sp+8,sp+12,sp+16,sp+20,sp+24,sp+28,sp+32,sp+36,sp+40,sp+44,sp+48, which may not have been written before it; unproved premise: it reads no frame address that earlier code left there
* callee-saved premise: narrow load at 0x0809811E in 0x0809801C of the frame word at sp+0, which may hold plain data or part of a frame address; unproved premise: the bytes read there are plain data, no part of a frame address (the buffer was filled before)
* callee-saved premise: word load at 0x0801182C in 0x0801174C of the frame word at sp+16, which a narrow store through a stack array address may have partly overwritten while it held a frame address; unproved premise: that store missed them, so they hold the whole address used here
* callee-saved premise: store at 0x080B49D0 in 0x080B48CC above its entry SP, to the word at entry SP+12; unproved premise: the callee's stack arguments cover these words, and its caller does not read them after the call
```

Owner reports carry these lines in `proof.buffers.callee_saved_premises`. Replay
recomputes them, including for linked and self-calling reports that replay without a
buffer proof. Anything the walk cannot model refuses, for example:

* control outside an indexed span, or non-ARMv4T code;
* a computed branch that is not a recognised switch, or an unmodelled SP write;
* an access through a frame address of unknown provenance, or a branch to a word that may
  hold only what earlier code left;
* a store by the checked callee above its entry SP other than to its own stack arguments;
* recursion deeper than 32 calls that no summary covers.

A call is taken not to return only when its callee provably never does.

Three verifiers run their own executors and still state "each call returns preserving
R4-R11" as a premise instead of calling this walk:
`conditional-known-query-stack-buffer-v1`, `conditional-finite-local-word-loops-v1` and
`conditional-finite-spilled-scalar-loops-v1`. Their reports have no buffer proof. Eight
shipped reports keep a stack address in R4-R11 across a call under them and are not
checked: 0x0800A420, 0x08023130, 0x08026838, 0x080970E8, 0x08099494 and 0x08124238
(known-query), 0x080C68EC (finite local-word loops) and 0x080F1E20 (finite spilled-scalar
loops). A follow-up issue hooks the walk into those executors.

### Direct Thumb calls

A separate linked profile supports unconditional Thumb `BL` relocations to
external `func_XXXXXXXX` symbols. Each target must resolve to one aligned Thumb
entry in `config/functions.json`, inside the ROM code region and outside the
caller. The profile is selected automatically for eligible call relocations;
the linker defaults to `arm-none-eabi-ld` and can be set with `--linker`.
The matcher creates typed absolute Thumb symbols and links at the
caller's exact ROM address. It checks the linked ELF's mode, address, size,
sections and symbols, verifies each patched call target, and rejects changes
outside the approved relocation fields. The complete linked symbol, including
call instructions and literal pools, must still match the ROM byte for byte.
Relocation bytes are never masked or omitted.

This profile uses an **ABI call summary**, not a closed-leaf proof: a call is
assumed to return normally and preserve the saved stack and callee-saved
registers under the ordinary ARM procedure-call contract. Return-address
provenance in `r0`–`r3`, `r12` and `lr` is invalidated at each call. The verifier
checks the caller's fallthrough paths, joins, saved-stack balance and return
provenance; it does not certify the callee's behavior or whole-program return.

Unmapped data relocations, cross-mode/ARM calls, `BLX`, indirect calls, local
helper functions, intra-function and non-entry calls, tail calls, linker veneers
and extra allocated sections remain unsupported (agbcc's far jump, a `bl` used
as a branch inside the function, is not a call: see "Far jumps on the default
path" below). These cases fail closed rather
than receiving a partial match. Existing relocation-free leaf functions retain
their original verification profile.

#### Self calls

A `bl` to the function's own exact entry is admitted on this plain direct-call
path only. The relocation must name the function's own complete defined global
symbol (the one being matched and linked, at offset zero), so the call binds to
the same verified bytes and adds no unproved callee. The linker resolves it
against that symbol and the linked `BL` must still decode to the exact entry.
The call is summarised like any other ordinary call, and the same verifier
proves the body that makes the summary hold. This is partial correctness: there
is no termination or recursion-depth theorem. Refused: a second function in
the object, a self address taken as data (a literal-pool word naming the
function), non-entry self targets, and any combination with the division,
float, switch, function-address, thunk (`_call_via_rN`), buffer or owner
selectors. Mutual or indirect recursion through external or register calls is
not a self call: it is covered only by the ordinary call summary, as before.
Framed functions are not excluded; a self call in a frame-calls profile is
admitted unless another proof (for example a stack alias crossing a call) fails.
A report that uses it keeps its normal schema and adds two
lines, `* self calls:` (a fixed summary) and `* self call sites:` (the sorted
site offsets as canonical JSON). Replay accepts a self call only when both
lines are present and the offsets equal the `bl` sites the bytes reproduce, so a
report that drops or edits them is rejected, and a report without them is
rejected if the bytes contain a self call.

#### Immediate DMA fills from a local unit

`DmaFill16(3, 0, dst, n)` keeps the fill value in a local halfword and writes
the local's address to a DMA source register. The walk refuses that store as
`unsupported stack-alias use or escape`. On this plain direct-call path only
(`tools/dma_fill_profile.py`), one form of it is admitted: a 16-bit
`str rS, [rB]` with no offset, where the alias in rS is the only offending
register, rB is not an alias, and the next instructions in the bytes have the
shape of items 2 and 3 below. Any other store keeps its refusal at that
instruction. The site, the alias offset and the frame state are recorded, and
nothing else about the alias changes. After the walk, over the walk's own CFG
and exact constants (PC literals, immediate moves, register moves in R0-R12,
shifts, add/sub, and/or/eor/bic; a join keeps only equal values; a call keeps
only R4-R11, the ordinary ABI premise), every recorded store must satisfy all
of:

1. rB is exactly `0x040000B0`, `0x040000BC`, `0x040000C8` or `0x040000D4` on
   every reaching path (`DMA source store base is not exactly one DMA source
   register on every path`).
2. The next instructions form one straight window, each reached only from the
   one before it, of at most 16 instructions: register-only arithmetic, moves,
   PC literal loads and 16-bit `ldr rX, [sp, #imm]` loads of the frame (bounded
   by the walk itself) that do not write rB, then exactly one destination
   store `str rD, [rB, #4]`, more of the same, and the control store
   `str rC, [rB, #8]`. A call, branch, return, other memory access or second
   store through rB is not the shape, so the store stays an escape; a
   control-flow edge into the window refuses after the walk (`DMA fill
   requires one straight destination and control store after the source
   store`).
3. The instruction after the control store, again reached only from it, reads
   the control back with `ldr rX, [rB, #8]` (without it the store stays an
   escape; with another path into it, `DMA fill requires the control read-back
   immediately after the enable`).
4. rC is an exact constant with the enable bit set, immediate start timing,
   fixed source, incrementing destination, no repeat, no Game Pak DRQ and the
   unused bits clear (16-20, and 14-15 on DMA0-2) (`DMA fill control is not
   an exact immediate fixed-source enable`). Bit 26 gives the unit, 4 or 2
   bytes; the count is the low 16 bits on DMA3 and the low 14 on DMA0-2, and 0
   means 0x10000 or 0x4000. The interrupt bit is free and recorded with the
   control.
5. The source unit lies in allocated local words for every frame state the walk
   reached the store with, at one source offset (`BufferCallProof.access`;
   `DMA fill source differs between paths`), and on no path does a word it
   touches hold a stack address (a pointer slot of the version-2 walk, which
   main's retry and the data-buffer proof take; `DMA fill source unit is a
   pointer-bearing local word`): the transfer copies the unit out.
6. rD is an exact constant aligned to the unit (`DMA fill destination is not
   an exact unit-aligned address`), and the whole span from it lies inside
   palette RAM `[0x05000000, 0x05000400)`, VRAM `[0x06000000, 0x06018000)`, OAM
   `[0x07000000, 0x07000400)` or EWRAM `[0x02000000, 0x02040000)`, or inside
   IWRAM below the stack floor, `[0x03000000, 0x03003EC0)` (`DMA fill
   destination span is not wholly in a stackless region or in IWRAM below the
   stack floor`). The floor comes from the ROM: the boot code must be exactly
   `b 0x080000C0` at 0x08000000, then `mov r0, #0x12; msr cpsr_fc, r0;
   ldr sp, [pc, #0x28]` (IRQ SP 0x03007FA0, literal at 0x080000F8) and
   `mov r0, #0x1f; msr cpsr_fc, r0; ldr sp, [pc, #0x18]` (System SP
   0x03007EC0, literal at 0x080000F4), and the stated stack premise allows at
   most 16 KiB below the System SP. A ROM whose boot code differs admits no
   IWRAM span.

With immediate timing and a fixed source the transfer reads exactly the
recorded unit, the CPU is held until it ends, and the read-back cannot
complete before it does; the control and the window rule out every mode that
reads the source later or waits on the cartridge. The local's address goes
only to a write-only register, and the unit it addresses holds no stack
address, so the copies carry none. The stack premise: every live stack word
(System/User, IRQ or BIOS supervisor) lies in IWRAM at or above 0x03003EC0,
since the System stack grows at most 16 KiB below its boot SP and the IRQ and
supervisor stacks lie above it. So no span in the admitted regions holds one. 16 KiB is a
stated bound, not a measured one. It is weaker than the named-data premise:
named objects sit up to 0x0300616C, which a stack deeper than about 7.5 KiB
would overwrite.

A report that uses the rule keeps its schema, which can only be
`elf-symbol-thumb-frame-v1`, `-frame-calls-v1`, `-frame-data-v1` or, beside a
buffer call with typed data, `elf-symbol-thumb-data-buffer-calls-v1`, and adds
these lines right after the stack-frame line, as one block:

* `* DMA fills:` the contract `gba-dma-immediate-local-fill-v1` and a fixed
  summary of the checks;
* one `* DMA fill premise:` line per premise, verbatim and in this order:
  GBATEK DMA semantics (DMAxSAD and DMAxDAD are write-only; the immediate
  transfer and its span); the channel is idle when the control word is written;
  no interrupt reprograms the channel between the source store and the
  enable; no later transfer starts from the stale source address without
  rewriting it; the one-sided stack bound above; R4-R11 preserved across
  calls (the ordinary ABI summary);
* `* DMA fill manifest:` canonical JSON `{"sites": [...]}`, one record per
  store: site, channel, source offset and frame size, unit, destination,
  control and read-back sites, control word, destination, span bytes and
  region.

Replay walks the ROM bytes with the same rule, the boot code included, and
requires exactly these lines, as one block right after the one stack-frame
line; the data-buffer validator passes a fresh policy
object to its composed proof and compares the same lines. The lines on any
other schema refuse, and so does a report without them whose bytes need the
rule. Records with buffer-call dependencies but no data-buffer evidence refuse
(`DMA fill records require the plain frame, call, data or data-buffer
schemas`). Self calls and the switch, runtime, function-literal and owner paths
never pass the rule, so the store stays refused there, as do the store inside
a walked callee (`0801AF08`) and DMA copies from a local. The rule is one
policy object that `match.py` builds for the plain path (each later walk,
including the data-buffer proof, takes a fresh one only when it exists), so
gating it behind a selector is a one-line change. `tests/test_dma_fill.py` covers each obligation
with assembled bodies, the replay with synthetic reports, and the path end to
end with natural C compiled by the fixed agbcc.

##### Premised destinations and counts

A fill whose destination is a pointer the caller passes, or whose count comes
from a struct, fails items 4 or 6, and nothing in the function proves its span
off the stack. `tools/dma_fill_premise.py` admits it only under a reviewed,
recorded runtime premise, the same kind as `config/stack_index_premises.json`.
Items 1, 2, 3 and 5 still hold unchanged, and:

* bits 16-31 of the control are known on every path (a known-bits analysis
  over the walk's CFG: a halfword load has a zero top half, shifts and
  and/or/eor/bic with constants keep what they fix) and they form an
  immediate, fixed-source, incrementing-destination enable without repeat or
  Game Pak DRQ, bits 16-20 clear (`DMA fill control is not an exact immediate
  fixed-source enable (bits 16-31 are not known on every path)`). Bit 26 gives
  the unit; only the count may be unknown;
* the destination and the control each have one derivation on every path:
  entry registers R0-R3, constants, and loads tagged with their own site,
  combined by shifts, adds, subtracts, ands, ors, eors and bics. A load is a
  leaf, the value that load reads at run time, and the derivation never says
  what a frame word holds: a destination spilled and reloaded is
  `u32[entry_SP-0x44]@0x0801AFD0`, not the register it was spilled from, so no
  fact about a frame word crosses a call. The SP depth that names a frame load
  is tracked exactly through PUSH, POP, ADD/SUB SP by an immediate and the
  literal `ADD SP, Rm` pair (Rm an exact bounded, aligned constant); any other
  SP write refuses (`DMA fill derivations do not model this SP write`). Calls
  forget R0-R3, R12 and LR and keep R4-R11 (the ABI premise the block already
  states). A join of two
  derivations, a register-offset load and every other instruction leave no
  derivation (`... (it has no defined derivation, so no premise can be
  stated)`); a frame address as the destination stays an escape, and an exact
  destination that is misaligned or whose first unit lies outside every
  region refuses as in item 6, since no premise can repair it;
* `config/dma_fill_premises.json` in the decomp holds one entry per function,
  a written review and rows (site, channel, unit, destination, control) that
  repeat the generated ones exactly. The review rules are those of the
  stack-index file: a placeholder `<...>`, `SCRATCH` or `TODO` refuses. Without
  an entry, or with rows that differ, the refusal keeps item 4's or 6's
  message first and prints the entry to review. An entry for a function whose
  fills are all exact refuses too.

Every row states one fixed claim: whenever the fill starts, the destination
with its low bits cleared to the unit, and unit x count bytes from it (the
count is the low 14 bits of the control on DMA0-2, 0 meaning 0x4000, and the low
16 bits on DMA3, 0 meaning 0x10000: GBATEK), lie wholly in palette RAM, VRAM,
OAM or EWRAM, or in IWRAM below the stack floor. The review must show it from
the callers. Such a record has `region` `premise`, `bytes` null, the rendered
destination and control, and the SHA-256 of the review text, and the block
gains one `* DMA fill destination premise:` line per record, after the premise
lines and before the manifest, ending `unproved runtime premise, accepted by
config/dma_fill_premises.json`. Replay re-reads the file, so an edited review,
a removed entry or a changed row invalidates the report. Exact fills keep their
records and lines unchanged. `tests/test_dma_fill_premise.py` covers each
obligation with assembled bodies and the path end to end with natural C.

Selector refusals (a `ValueError`; `refusal.Refusal` is the subclass used for
the clean ones) are reported by `match.py` on the command line as
`refused: <reason>` (`error (<type>): <reason>` for any other `ValueError`)
with status 1, not as a traceback. `FFTA_TRACEBACK=1` restores the traceback
(unset, empty and `0` leave it off).

#### Far jumps on the default path

agbcc emits `bl .Ln` to a label of the function it compiles when a branch is
beyond the reach of a Thumb `b` (its far-jump pattern, which also makes the
prologue save LR). By ARMv4T the pair is then a jump: PC becomes its target and
LR the address after the pair, and no other register, flag or memory changes.
The default path's walks used to refuse every such pair (`call is not a
validated external direct Thumb BL`). `tools/far_jump_profile.py`
(`thumb-same-owner-far-jump-v1`) walks it as a jump when:

* the walk is a default one: `verify_leaf_instructions` gets no argument but
  the plain path's (data, address, mode, the linked calls or the call
  resolver, the buffer proof, narrow reads, DMA fills, the callee watch, exit
  scratch, entry call-target facts and runtime summaries), and its buffer
  proof, and the proof whose resolver a callee walk uses, is none,
  `BufferCallProof` or `FunctionBufferCallProof`. Their stack-index and
  closure-slot retries and the callees they inspect are default walks. One
  other walk takes far jumps: the owner switch's walk, at exactly the sites
  its authenticated owner graph names (owner switch far jumps, below), each
  through this rule's own branch. Every other context keeps its own rule or
  refusal: the menu list, the owner switch's far default arm, the software
  double, the outgoing-argument switch frame and the addressed runtime keep
  theirs, and the opt-in profiles refuse;
* it is the canonical unconditional four-byte pair and its target is an even
  address strictly inside the function (`entry < target < end`); a target at
  the entry is a self call and one at the end leaves the function. The walk
  then decodes the target as a reachable instruction, so a target inside
  another instruction or on a literal word refuses as before;
* the site has no call binding: a relocated `bl` stays a call.

The walk takes the target as the only successor, drops LR's return provenance,
alias and constant, and keeps every other register, the flags and the frame.
After the walk, every path from each far jump's target must write LR (a `bl`,
or a pop, load or move into LR) before any instruction reads it: `far jump:
the continuation in LR is read at ...` otherwise, so no code sees the
continuation (a push of LR, a copy, `bx lr`). Returns are proved as before: only
through a register or saved word holding the entry LR, with the frame balanced,
exactly as after an external `bl`, which destroys LR too. No frame value
crosses a call (there is none), and no possible frame address becomes a
scalar. There is no premise.

Every analysis that recomputes control flow over a walked function takes its
successors for a non-branch instruction from one rule, `far_jump_profile.successors`
(and `raw_successors` for the raw-halfword stack-index analysis): a far jump the
walk took goes to its target only, anything else falls through. That covers the
callee argument walk of the buffer proofs, the descriptor-word lifetime check
(K5, for the closure-slot owner and every callee it walks), the closure-slot
loop check (K3) and the stack-index retry's analysis, whose CFG must equal the
verified one. `tests/test_far_jumps.py` (`SuccessorSiteTests`) enumerates every
kit function that builds Thumb successors, classifies each (the shared rule, the
walks that decide the jumps, walks that treat every same-function BL as a jump
by their own check, ones that refuse at any BL, pinned runtime bodies, and
selector-only code), and runs the default routes with far jumps under a profiler
to check that none of the selector-only ones is reached; a new successor
computation fails the test until it is classified. The owner switch's far-jump
routes (the far default and shared far default owners with their own rules off,
and a two-table owner with a far jump) run under the same profiler in
`tests/test_owner_switch_far_jumps.py`, issued and replayed, with the same check.

A report whose root walk took a far jump gains, after the stack-frame lines,
`* far jumps: thumb-same-owner-far-jump-v1 <summary>: +0xSITE->+0xTARGET, ...`
(offsets from the entry), re-derived from the verified instructions by issuance
and replay. A callee's far jumps are bound into the buffer proof fingerprint
and stated as `* buffer far jumps: thumb-same-owner-far-jump-v1 callee
0x<ADDR>: ...`. Reports without a far jump are unchanged.
`tests/test_far_jumps.py` covers each condition and refusal on assembled bodies
and the default routes end to end with natural C: the plain stack-buffer walk,
the typed-data walk, the stack-index retry and walked callees on the plain and
function-literal routes.

### Bounded register buffer calls

The `elf-symbol-thumb-frame-buffer-calls-v1` profile permits a stack alias in
`r0`–`r3` or `r12` at a direct Thumb call only after checking its effects against
the current ROM. The caller and each inspected callee must have a unique,
aligned, complete, non-overlapping Thumb span in `config/functions.json`.
The existing CFG verifier checks each inspected callee's reachable paths,
stack balance and return provenance before an additional alias pass runs.

That pass tracks register copies and immediate additions or subtractions.
Aligned byte, halfword and word accesses must fit entirely within the caller's
currently allocated local words. Pushed save slots, including saved return
addresses, cannot be accessed through a passed buffer. Unknown or indexed
accesses, pointer spills, unrecognized uses, inconsistent alias joins and
pointer-bearing returns fail closed. Buffer pointers cannot be supplied through
stack arguments or LR. A caller that also has named data relocations is
verified by the version-2 proof below together with its typed data literals
(see "Typed named data beside buffer calls"); the explicit
`named-data-buffer-v1` selector is a separate composition.

A nested call receiving an alias in a caller-clobbered register requires the
same proof, even when that register contains only a stale argument. Overwriting
the register before use can discharge that obligation. Recursive buffer calls
and nesting beyond sixteen inspected callees are rejected. A call with aliases
only in callee-saved registers is walked by the callee-saved check (kit #350,
below); only where that check does not run (the verifiers with their own
executors listed there) does it keep the ordinary ABI assumption.
Other calls likewise use ordinary ABI summaries; this does not prove arbitrary
callee behavior, termination, or whole-program memory safety. The bounds are
allocated stack words; they do not infer C object sizes within those words.

Reports bind the source, function mapping and complete caller bytes, and include
a fingerprint of the exact ROM spans inspected by the buffer proof. Report
validation reruns that proof against the local ROM and compares the fingerprint;
it does not trust supplied safe-callee declarations or stored effect claims.
Missing ROM, changed dependencies and invalid proof metadata make these reports
uncountable, including during an otherwise offline status check. Existing
verification schemas retain their original evidence requirements.

### Stack-passed buffer arguments

The separate `elf-symbol-thumb-frame-buffer-calls-v2` profile additionally
tracks aligned, full-word pointer stores to definitely allocated local stack
words. The pointer must also target allocated local storage, never a pushed
save slot. Reloading a pointer-bearing word restores its register alias;
partial reads or writes of that word are rejected. A full scalar-word overwrite
clears the slot's pointer provenance, if every path has the address it is made
through (below). Deallocating and reallocating storage does
not clear that provenance, and a later call with an uncleared pointer slot
outside the current local frame is rejected.

Every still-live pointer slot is checked at each later call, including stale
arguments. Callee SP-relative loads are interpreted relative to its incoming
SP, accounting for all verified pushes, pops and fixed frame adjustments.
Nested calls receive the same known incoming slots at their shifted offsets;
there is no assumed argument count that hides higher stack slots. Buffer reads
or writes overlapping a pointer-bearing argument word are rejected rather than
silently changing its meaning. Spilling an incoming buffer pointer within an
inspected callee is supported only on the default stack-argument proofs, as a
forwarded slot ("Forwarded buffer pointer slots on the default path").

Version 2 also permits unshifted register-indexed byte, halfword and word
accesses, including signed loads, when every reaching path proves the index
constant through immediate/register `mov` instructions. Arithmetic and loads
do not establish constants; writes, pops and caller-clobbered calls invalidate
them. Joins retain only identical constants present on every incoming path.
The existing local-word bounds, alignment, pointer-slot overlap and escape
checks still apply. Version 1 continues to reject all register-indexed accesses.

Register and slot joins conservatively retain a pointer that is present on
either path. Different possible offsets for the same register cannot be
joined; the callee is then replayed path by path (below). Inspected callees may return buffer aliases in `r0`–`r3` or `r12`;
the caller receives those possible aliases instead of treating those registers
as pointer-free. Subsequent uses require the same bounds and escape checks.
Aliases in unrestored callee-saved registers, local-frame pointer returns,
control-register aliases and unproven return addresses are rejected.

So a tracked address may be one that only some paths have. For checking an access
that is enough, but the walk may not conclude from it that the word was hit
(`tools/certain_address.py`). It therefore notes which registers hold their address
on every path. Without that note:

* a store leaves a pointer-bearing word pointer-bearing, and the word does not come
  to hold the return address, a call target or another exact value;
* a load does not yield the return address, or the exact value, that the word holds;
* a copy-helper call initialises nothing for the stack-index analysis, which reads
  the same from its own state;
* storing a frame address refuses in the walks that track exact frame words;
* storing the return address refuses beside a variable stack index, which excludes
  a word that may hold it.

In the descriptor walks a called function may put a frame address into a word of its
caller, and only the exact word records it. The walk refuses where that record would
be lost while the address may still be there: at a store that may miss the word, at a
join where one path has another value, at a POP that reads it, and when the local it
points to is released first. Also refused is a correct function that overwrites such
a word on one path only.

Before this rule a store through such an address counted on both paths. A function
that cleared a local pointer on one path only, and then stored through it, could
overwrite its own return address and still match.

The matcher tries the existing profiles first. A successful version-2 retry
requires an inspected buffer call and uses its own profile and summary; it does
not broaden version-1 evidence. The complete caller and inspected ROM spans are
bound and replayed as above. The ordinary ABI assumptions still apply, and
block transfers, interrupts (other than the summarised BIOS wrappers below) and
indirect-call dependencies remain unsupported.
Named data relocations compose with this proof only under the separate schema
described in "Typed named data beside buffer calls". A proved output-buffer call alone does not
admit a caller whose later stale-argument or local-buffer calls cannot be proved.

### Bounded loop replay of buffer callees

A callee that stores `*out++` inside a loop reaches its loop head with different
offsets for the same pointer register, and the join above refuses it. When that
join conflict is the only obstacle (any difference between the two incoming alias
maps at equal depth, including a register present on only one path), the callee is replayed path by path instead
of joined: every reachable state is kept separately, so each store is checked at
its exact offset against the caller's allocated local words with the same
alignment, saved-slot, overlap and escape rules. A replayed path that reaches a
store outside the allocation refuses, naming the store and caller SP offset:

```
buffer callee 0x0812E4F4: bounded loop replay at 0x0812E540: 2-byte strh at caller sp+4: buffer access is unaligned or outside allocated local words
```

Loops end only through exact facts. The replay tracks R0-R12 values produced by
unconditional 16-bit `mov`, `add` and `sub` of known values and immediates (32-bit
wrap), and the operand pair of the last `cmp` whose operands are both known.
A conditional branch with known flags follows only its taken or fallthrough
side; the other edge is pruned as infeasible, and its instructions are never
analysed, so a store that would be refused there is not. Each pruned edge (site,
condition, flag operands, side) is bound into the evidence. Any other write forgets the register; any other flag-setting instruction,
call or software interrupt forgets the flags; a call forgets R0-R3, R12 and LR.
After a call to an inspected buffer callee, every R4-R11 register that callee,
or an inspected callee of it, writes anywhere (including its restoring pops) is
also forgotten. Values in R4-R11 survive uninspected calls only under the
returning-ABI premise this proof already uses for aliases, so a callee that
breaks the premise (for example by zeroing a counter and never restoring it) is
admitted. This is not proved in general: every un-inspected call target whose R4-R11
survival the replay relied on, and the register, is recorded and bound by the
fingerprint, and the report states it in a `* buffer loop replay:` line (one per
replayed callee) as `proved` or `trusted`. `callee_preservation_profile.py` proves
R7 and R8 for the callees of `0812E4F4` (`080C7EA4`, `080CA7A4` and its callee
`080C95A8`) from pinned bytes: the span is decoded by reachability from the
entry, no reached instruction writes them, code may not reach a literal word, a
dispatch table or the end of the span, and PC is written only by `B`/`BL`,
`bx lr`, `pop {..., pc}`, `pop {rX}` + `bx rX` (after a `push {..., lr}`) and the
agbcc switch idiom, whose `cmp` bound must equal the pinned table length. Any
unpinned call, interrupt or other indirect jump refuses. Everything else stays
`trusted`. A callee left `trusted` is still admitted: only the disclosure line
changes, nothing is refused because of it. The report check requires exactly the
lines the recomputed proof states, refuses an indented or unrecognised `* buffer`
line, and none for a proof without a replay.
Nothing is widened: if no exact counter bounds the loop, the pointer
keeps moving until a store leaves the buffer, or the replay exhausts its budget
(4,096 states per callee, 65,536 per proof) and refuses. The per-proof counter
only increases (states are never refunded) and joined passes, including nested
ones, are not counted. Different stack depths
at the same address still refuse.

Replay is opt-in per class (not inherited) and per construction
(`loop_replay=True`, passed only by the frame-buffer and function-buffer
producers, the two typed-data buffer producers, the `named-data-buffer-v1`
selector and their report checks): only
the plain register and stack buffer proofs (`BufferCallProof`,
`FunctionBufferCallProof`) and the exact named-data buffer proof
(`NamedDataBufferProof`) enable it, and not when they carry a discarded-scratch
or BIOS-fill policy. Every profile subclass keeps the join refusal. Records of
the aborted joined pass are discarded before the replay, including the
named-data proof's own dependency records and budget charges. Only replayed
callees change the evidence: the buffer proof fingerprint
(`bounded-loop-replay-v2`) then also binds each replayed
callee's call site, argument offsets, the trusted (call target, register) pairs,
the pruned branch edges and the exact set of caller-frame bytes written by its own
stores (stores of nested callees that are not replayed are checked but not
listed), so report replay recomputes it. Proofs without a replay keep their
previous fingerprint.

The ROM bounds a loop's trip count, not the data that decides each iteration.
`0812E4F4` runs five iterations and may store up to five halfwords
(`out[0..5)`, ten bytes). Its stack callers pass a `u16[2]`; when that array is
the top allocated word (`0812F5E0`, `0812C8DC`, `080BDECC` and others) the third
store would reach a saved register and the caller is refused. That at most two
entries pass the filter is a property of game data and is not proved here. A
caller with ten allocated bytes from the array (`080BE8E0`, array at `sp+0x14` of
a 44-byte frame) is admitted, and the bound write set then covers its spilled
locals at `sp+0x18` and `sp+0x1C`. As stated above, the bounds are allocated
stack words, not C objects.

### Counted stack-cursor loops in stack buffer walks

An owner loop that walks its own frame through a moving pointer (`adds r5, #2`
across two calls in `08043DF4`; an R8 cursor copied, advanced and read with
`ldm r1!, {r0}` in `080B336C`) brings a different live offset back to its loop
head, and the stack-argument join refuses with `inconsistent possible pointer
offsets at control-flow join`. `counted_stack_cursor_loop.py` replays such a
loop instead of joining it. It applies only to the owner's own walk under the
proofs that replay buffer callees (the previous section's opt-in, with stack
arguments), whose reports state `* buffer loop replay:` lines and whose report
checks recompute them; every other walk keeps the refusal, including each
buffer callee's walk under those proofs. An owner switch whose walk keys its
states by its own local cursor (`menu_local_cursor.py`, the `mov r4, sp` then
`stm r4!, {r2}` clear in `080447B4`) keeps that cursor, and this rule stays
out of it.

It starts only where that join refuses, at the first visit of a 16-bit
conditional branch back to an earlier head (the latch), when exactly one live
register differs between the entry and the back edge and pointer-bearing words
agree. The region from the head to the latch is then walked once per pass with
a state per instruction and pass. Every instruction of every pass goes through
the unchanged core transfer, so frame bounds, saved-register and return-address
words, pointer-bearing words, escapes and calls (buffer callees walked with the
exact pointer of that pass) are checked at exact offsets. Only the latch is
decided: by the operand pair of the last `cmp` before it, with the known values
and flag rules of the callee replay above, so a call forgets every R4-R11 value
that an inspected callee (or one it inspects) writes on any path. The first
pass starts from the walk's exact constants at the head, less every value that
may have crossed or come out of a call on a path into the loop: the walk keeps
R4-R11 constants across every call, even one whose callee writes them. An entry
path walked only after the passes is checked again once the walk is complete.
An undecided latch refuses, and so does a loop that has not exited after 4,096
passes. The exit is the last pass's state, joined normally after the loop.
Nothing is widened and no alias is dropped.

After the walk the loop must be entered only at its head, leave only through
the latch's fall-through, and contain no other back edge, return, local branch,
multiway branch, push, pop or SP adjustment. Between the head states of the
passes no stack alias other than the cursor and no pointer-bearing word may
change, and the cursor moves by one constant nonzero stride. Every access whose
offset changes between passes must lie in the one run of allocated local words
that holds the lowest of them (allocated stack words, not C objects). Each loop
is bound into the buffer proof fingerprint (`counted-stack-cursor-loop-v1`) and
stated in one line:

```
* buffer loop replay: `counted-stack-cursor-loop-v1` function 0x08043DF4 head 0x08043E20 latch 0x08043E70: r5 = entry_sp-44 + 2*pass, 5 passes; latch ble on cmp r7, #4 at 0x08043E6E with r7 = 1..5; cursor accesses [entry_sp-44, entry_sp-34) inside allocated locals [entry_sp-44, entry_sp-28); exit r5 = entry_sp-34; calls 0x08043E28:0x080C9540 0x08043E3C:0x080C9540, trusted to preserve r5 r7
```

Offsets are relative to the entry SP. When the loop calls, the line names each
call site and target, the cursor, and every callee-saved register whose known
value a pass carried across one of those calls (`r5 r7` above): the trip count
and the offsets depend on their survival, which is the ordinary ARM ABI premise
the walk already uses for calls it does not inspect. A loop without calls ends
its line with `calls none`. Proofs without such a loop keep their previous
fingerprint and lines. `Policy.enabled` in the module turns the rule off.

### Disagreeing forward joins in stack buffer walks

The stack-argument buffer walks keep one merged state per instruction. When two
paths reach a join with one register holding two different frame offsets, the
walk refuses (`inconsistent possible pointer offsets at control-flow join`)
unless the register is dead there or a counted stack-cursor loop takes the join.
`tools/split_join_profile.py` keeps the offsets apart instead. It acts inside
the walk, at the one point where the merged walk would refuse the join, and only
in a stack-argument walk of the plain or function-buffer proof with ordinary
joined states (no exact path states, no owner-switch cursor, no variable
stack-index policy: the default stack-index retry keeps the join), at a forward
join (the join lies above the edge's source), for the registers whose offsets
still disagree after the dead-register rules. Back edges keep their refusal. A
rotated loop reaches its loop-carried join by two forward edges, so it can split:
its split states go round the loop until they converge, or until the budget or a
frame check refuses.

A walk that never reaches such a join is unchanged. A buffer callee's inspection
is such a walk too: where it refused at a join and the dead-register rule then
took the call (the callee writes its stack-address arguments before reading
them), the callee is now walked apart and inspected, and the owner's proof
records a split instead of a dead-register call.

The incoming state goes to a key made of the join and its disagreeing
`(register, offset)` pairs. A state stays on that key while one of those
registers still holds its offset and returns to the plain state, and to its
unchanged merge, once none does. States are merged at one key only when they
agree on every disagreeing register, and every other field goes through the core
walk's own join, so two offsets of one register are never merged: every access
bound, callee inspection, escape check and return check runs on each alternative
with its exact offsets. A split register in R0-R3 that still holds a frame
address at a return is refused there as any stack address is (`local stack
pointer escapes through a return register`); R12 keeps its exemption, as in
every stack-argument walk. Pointer-bearing frame words are never split on: two
states that meet on one key and disagree on one keep it as a conflicted word
(next section), while split states that never meet again each carry their own
words. A counted stack-cursor loop does
not engage over a split state inside its region, and more than 512 split keys in
one walk refuse (`split join budget exhausted`).

Each split is recorded as (walk, join, register, kept offset, split offset),
bound into the buffer proof fingerprint and stated on one line per walk and
join; a proof that splits nothing keeps its fingerprint and lines:

```
* buffer split join: `stack-split-join-v1` walk 0x08000200 join 0x08000220 keeps r0 -20/-16 apart (entry-SP offsets, kept/split) until those registers are rewritten; each alternative is walked and checked on its own
```

In the ROM this admits 0804A6B0, whose two paths reach one shared CpuSet fill
(0x0804A932) with its zero source in R0 at `sp+0x38` on one path and `sp+0x3a`
on the other. `split_join_profile.POLICY.enabled` turns the rule off.
Synthetic and compiled boundaries are in `tests/test_split_joins.py`; the
joins `tests/test_stack_argument_join_lifetime.py` used to refuse for a live
read, a callee or a later call are now walked apart, and refused with the rule
off.

### Words that disagree at a join, kept with no value

Two more joins of the stack-argument walks refuse with `inconsistent possible
pointer offsets at control-flow join` when one word holds two frame offsets on
two paths, and in both the word is never a source of a value.
`tools/conflicted_word_profile.py` joins it with no value instead, in a
stack-argument walk of the default plain or function-buffer proof (the default
forwarded slots) with joined states.

**A pointer-bearing local word.** A word of the walk's own frame that holds one
of its own frame addresses, typically the outgoing fifth argument of two
different calls on two paths that agbcc leaves behind for the epilogue
(`0x080DB8AC`: `[sp]` holds `sp+0xa` on one path and `sp+0xe` on the other at
0x080DB93A). It is kept *conflicted*: still pointer-bearing, with no offset.
Every observation of it refuses: a load (`a conflicted pointer-bearing local
word is read`), any access through a stack alias that touches it, LDM and STM
too (`a stack-alias access touches a conflicted pointer-bearing local word`), a
POP over it (the walk's rule for every pointer-bearing word), and any call while
the walk holds one, in its frame or released below SP (`a call while the walk
holds a conflicted pointer-bearing local word`). A word store or a PUSH over it
writes it and ends the conflict; ADD SP does not, so a later call or a SUB SP
that re-allocates it still meets it. A walk with a variable stack-index policy
refuses every pointer-bearing word already and keeps the join refusal.

**A released forwarded word** (previous section). Two callees on two paths,
each releasing the owner address it was given, hand back one released word with
two values (`0x0810DA58` at 0x0810DE12: owner `entry_SP-0x74` holds
`entry_SP-0x24` or `entry_SP-0x2a`). It is kept released with no known value,
only where the dead-register, counted-loop and split-join rules do not take the
join and only when every disagreement there is a released word; this includes
the default stack-index retry, whose analysis never reads a released word. Every
read of it refuses as for every released word, a call the walk inspects refuses
while it would inherit one (`a call the walk inspects would inherit a released
forwarded pointer word of unknown value`), so no callee's walk and no import of
a returned word ever sees one, and a trusted call or the code after the return
is covered by the forwarded-slot premise, which holds whatever the word holds.

Each such join is recorded as (walk, join, word, offset) for every concrete
offset that met there, bound into the buffer proof fingerprint and stated on one
line per kind, walk and join; a proof that met none keeps its fingerprint and
lines:

```
* buffer conflicted word join: `conflicted-word-join-v1` walk 0x08000000 join 0x0800001A keeps word entry_SP-0x18 (holding entry_SP-0x10 or entry_SP-0xc) as conflicted pointer-bearing words: no load, stack-alias access, POP or call before a store or PUSH writes them
* buffer released word join: `conflicted-word-join-v1` walk 0x08000000 join 0x08000016 keeps released word entry_SP-0x24 (holding entry_SP-0x10 or entry_SP-0xc) with no known value: never read, as no released word is, and never passed to a call the walk inspects
```

`conflicted_word_profile.POLICY.enabled` and `RELEASED_POLICY.enabled` turn
each kind off. `tests/test_conflicted_word_joins.py` covers every observation,
the merge records, the ledger and two compiled owners replayed through
`report_matches` (the second under the default stack-index retry).

### Large fixed frames

`sub sp, #imm` and `add sp, #imm` reach 508 bytes. agbcc allocates a larger
frame with `ldr rN, =-size; add sp, rN` and releases it either the same way or
with `movs rN, #a; lsls rN, rN, #b; add sp, rN`. Both walks (a function's own,
and the one that follows a caller's pointer into a callee) take the two
sequences as exact adjustments of SP. The instructions must be adjacent and in
one low register, the displacement aligned, nonzero and at most 4,096 bytes,
and no other branch may lead into the sequence. The result is checked against
the tracked frame like any other adjustment. Any other addition of a register
to SP refuses with `unsupported stack-pointer adjustment`. Boundaries are in
`tests/test_literal_stack_adjustment.py` and
`tests/test_shifted_stack_release.py`.

### Forwarded buffer pointer slots on the default path

The default plain and function-literal stack-argument proofs (the frame-buffer
version-2 retry, the function-buffer proof, both typed-data buffer proofs and
their report checks) let an inspected callee store a pointer into the owner's
frame in its own frame: as the outgoing stack argument of its own callee, as
agbcc's coordinate wrappers pass their output pointers on (`0x080DBDC8`:
`str r2, [sp]`, then the call), or as a spill of an incoming pointer it reloads.
They use the slot rules of `named-data-buffer-stack-index-v2`
(`match.BufferCallProof.forwarded_slot_step`): the store must be an aligned
word of the callee's own allocated frame, and in a callee that uses SP other
than by PUSH, POP, ADD/SUB SP,#imm or an immediate-offset load or store the
word is reserved (below); a reload
yields the pointer again, a partial access or a pop of the word refuses, a
scalar store ends the slot, and a call made while it is live walks the callee
with it as an incoming stack argument, whose own proof refuses writing that
word. ADD SP over a live slot leaves the pointer in memory below SP: the word
becomes a released word, tracked until it is written, and any read of it
refuses, by an immediate SP load or by a POP (`released forwarded pointer word
is popped into a register`). `tools/forwarded_slot_profile.py` carries released words to the owner:

* a released word a call hands back is kept by the owner walk at its owner
  entry-SP offset; a later owner call the walk inspects (it passes stack
  pointers) inherits every released word, so that callee's walk checks it too;
  a later call it does not inspect is trusted under the recorded premise below;
  a call that passes stack pointers but is inspected by another proof, which
  is not told the words, refuses;
* a PUSH writes the words it covers and ends their released words; moving SP
  down over a released word without writing it refuses (`the owner moves SP
  down after a callee released a forwarded pointer word`); at the owner's
  return the released words lie below SP and are dropped;
* the copy-helper summary hands released words back unchanged and requires the
  pinned helper to use SP only by PUSH and POP, so it reads no word below SP it
  did not write; a summarised BIOS call beside released words hands them back
  and is a trusted call.

No value comes from a frame word across a call: a live slot survives a call
only because that call is walked with it as an incoming argument whose write
the walk refuses, and a released word is never a source of any value; a callee
that overwrites one only makes the record conservative. The opt-in
`named-data-buffer-stack-index-v2` proof keeps its own records and refusals;
on it, and only there, the copy and BIOS summaries still exclude forwarded
contexts.

A callee that also forms its own frame addresses (`mov rX, sp`, `add rX, sp,
#imm`: agbcc's halfword or byte read of a frame word, Thumb having no `ldrh` or
`ldrb [sp,#imm]`, or the address of an output local passed on, as `0x0803CEF8`
and `0x080D8C58` do) could reach a forwarded word through one of them, which
its alias-path walk, tracking the owner's pointers, does not see. Such a
callee's slot, or a released word its SUB SP re-covers, is reserved instead of
refused (`forwarded_slot_profile.RESERVED_RECHECK`): when the callee's
alias-path walk ends with reserved words, its core walk runs once more with
them (`match.BufferCallProof.check_reserved_words`). There every load, store,
LDM or STM through its own frame addresses refuses when it touches a reserved
word (`core walk re-run with reserved forwarded words refused: ... reaches a
reserved forwarded pointer word`), and so does every access in the walk of a
callee given one of those addresses, at any depth; a copy-helper,
motion-wrapper, boot-image routine, BIOS or runtime summary that would take one
refuses outright (none checks its extent against the words), and so does a
variable stack index in the callee. Incoming-word reads by SP stay the
alias-path walk's. The re-run only refuses: its records are dropped and no
premise is added. The callee's own addresses kept in R4-R11 across a call are
checked by the callee-saved watch (kit #350) as before: a callee that uses one
refuses.

A report that uses the rule states one `* buffer forwarded slots:` line (each
slot's callee, store site, word and owner offset, each ADD SP inside a callee
that released a slot, the released words per owner call, the trusted calls
and, only when words were reserved, each checked callee with its words:
`words entry_SP-0x10 of 0x08000400 checked against its own frame addresses`)
and, whenever a word was released (in the owner or inside a callee, even when
a later PUSH there ends it) or a call was trusted, the premise line
`* buffer forwarded slot premise:`: a trusted call,
including everything it calls, interrupt handlers and the code that runs after
the owner returns do not read a stack word below their entry SP before writing
it. Both are bound into the
buffer proof fingerprint only when something was forwarded, so every other
report keeps its fingerprint. `tests/test_default_forwarded_slots.py` covers
each rule with assembled bodies, `tests/test_forwarded_reserved_words.py` the
reserved words, with assembled bodies and two forwarders compiled by agbcc, and
`tests/test_forwarded_reserved_image.py` the boot-image summary beside them.

### Dead stack-address registers at calls

The default stack-argument buffer proofs (the frame-buffer version-2 retry, the
function-buffer proof, both typed-data buffer proofs and their report checks,
including the source replay of a frame-buffer version-2 report in
`function_thunk_profile.verify_source`, which pass `dead_registers=True`)
inspect every callee that receives a stack address in a register. When that
inspection refuses, the callee was inspected only for stack addresses in R0-R3
(none in R12 or LR, no pointer-bearing frame word, no word provenance), and
every path from the callee's entry writes each of those registers before
reading it, the call is a call that receives no stack address: the callee is
not inspected, as such a call never is, and every record of the refused
inspection is discarded. `081102F4` and `081112A0` reach `080035D0` and
`080035A8` with a stale out-parameter address in R1, which each callee
overwrites at its sixth instruction.

The entry proof is `dead_register.prove`, the walk the incoming-scratch
overwrite selector, the R6 callback scratch-prefix kill and the dead-argument
named-data walk use with their own instruction tables. Here it decodes one
ARMv4T Thumb instruction at a time: a read of a live register (including
`push`, stores, copies and compares) refuses, an unconditional write kills it,
`b` follows its edges, and a call, return, `bx`, write of PC, SWI or any other
transfer reached while a value is live refuses. Every path must reach its
killing writes: a cycle that can avoid them refuses (least fixpoint), and the
walk stops at 4,096 states.

A stack address left in a register at a return is still refused ("local stack
pointer escapes through a return register"), as before, and so is a callee
whose inspection refused because it returns its own frame address in a
register: the rule never turns that refusal into an alias-free call, since the
caller would receive the address (kit #538). A callee whose inspection refuses
earlier, for another reason, and that would also return its own frame address
is covered only by that callee's own report, which the return check refuses.
When the proof fails, the inspection's refusal stands unchanged. Each accepted call is stated on a
`* buffer dead register:` line (site, callee, register, offset and killing
writes), and the records, with the hash of every callee body the walk read, are
bound into the buffer proof fingerprint; a proof that accepts nothing keeps its
fingerprint and lines. An admitted walk never reaches the rule, so only
refusals change. Synthetic boundaries are in `tests/test_dead_stack_registers.py`.

When the entry proof refuses, `dead_register.through_calls` tries once more,
for a callee that hands the value to a callee of its own before writing it, or
whose path to the write passes a switch the value never reaches. A BL to an
indexed Thumb function (the proof's own complete mapped span; no division
runtime, no call thunk) is followed into that callee's entry with the same
rules, nested at most twice; the callee must write every live register before
reading it on every path, so the call ends the path, and a return with one live
refuses. Both edges of every direct conditional branch are followed to a least
fixpoint, except a branch whose flags come from the CMP, CMN or TST right
before it (its only predecessor on the surviving paths, so nothing between
writes the flags) and whose operands are exact constants there: only its taken
edge, or only its fallthrough, is followed. A constant comes from immediates
through MOVS/MOV, ADDS, SUBS, NEGS, MVNS, shifts by an immediate and logic on
two constants, computed by a forward fixpoint over the surviving paths; a load
(so any value from memory), any other write, and a join of two different values
leave a register unknown. Signed and unsigned conditions are evaluated on the
exact 32-bit flags, and a condition on C or V after TST is not decided. Every
surviving path must write the register before any read, call or return; a
memory read while a register is live, an indirect call, any PC write (a `mov
pc` dispatch on a surviving edge too), an SWI and any 32-bit decode but a BL
refuse. The record and the line (`thumb-dead-stack-register-calls-v1`) state
every followed call (site, callee, depth, its body hash and killing writes) and
every decided branch (site, condition, edge, flag site and operands):

```
* buffer dead register: `thumb-dead-stack-register-calls-v1` call 0x080AC372 to 0x080A7EC4 passes r2=-100; ... followed: BL 0x080A7ED8 to 0x080CA7A4 (depth 1, ff46b43099ea0296) writes r2@0x080CA7AC, BL 0x080A7FBA to 0x08141520 (depth 1, c2b406f78415f765) writes r2@0x08141524; decided: 0x080A7EE0 bhi taken to 0x080A7FB8 (flags from 0x080A7EDE on 0xFFFFFFFE, 0x00000012); ...
```

A callee the entry proof admits keeps its version-1 record and line.
`dead_register.THROUGH_CALLS.enabled = False` keeps the entry proof alone.
Boundaries are in `tests/test_dead_register_through_calls.py`.
### A callee's released frame address in R2 or R3

A callee that passes one of its own locals to a further call may return with
that local's address still in R2 or R3, since agbcc does not clear scratch
registers (`0x08006EC0` passes `mov r2, sp` to `0x08006C88` and returns with
it). The callee's frame is released by the return, so the value points below
its caller's SP. The default stack-argument walks refused every such return
("local stack pointer escapes through a return register").
`released_scratch_profile` checks the caller instead, in the plain and
function-literal stack-argument proofs only (exact types).

At a return of an inspected callee, an R2 or R3 alias at a negative offset
from that callee's entry SP is recorded and handed back to the caller as a
marker. R0 and R1, an offset at or above the entry SP and every return of the
owner itself keep the refusal. Both walks of the caller carry the marker
through their joins. Any instruction that reads it refuses, and so does a
call while it is in R0-R3, unless the dead-register entry walk (version 1: a
call counts as a read, no callee is followed) proves that the direct callee
writes that register before any read, call or return on every path; the
marker then ends at the call, and the proof (callee, body SHA-256, every
killing write) is stated and bound. A write clears it (the site is recorded), and a
return of a walked caller hands it on the same way. Every refusal of the
rule has its own type, and an inspection refused by one, or one that met the
rule at all (recorded a release, a repeat included, or applied a marker),
keeps its refusal: the dead-register fallback would discard the pass and
drop the address, as kit #538 keeps the refusal of a callee that returns its
own frame. The markers do not depend on the walk's order:
a call that marks no R2 (or R3) for its callee, because no release of that
callee had been recorded yet, is noted, and a release recorded later for
that callee and register refuses. A call in the core walk of an inspected
callee is not noted, because that callee's alias-path walk makes the same
call after its core walk. A call-via call the walk does not resolve is keyed
by the target it can name without resolving it (the exact call-target fact
in the thunk's register, else its strict value, as an indexed Thumb entry or
a routine of the boot IWRAM image below, each with its mirrors folded); a
target nobody can name, such as a callback loaded from memory, keeps the
ordinary trust in an unwalked indirect call. On the walked paths the value
is never dropped, so the rule states no premise; a released address handed
on by a callee the walk does not walk, or left by a target it cannot name,
rests on that same trust, the buffer walk's standing premise for untracked
pointers. The records are stated on one
`* buffer released scratch:` line and bound into the buffer fingerprint only
when there is one. Synthetic boundaries are in `tests/test_released_scratch.py`.

### Calls into the boot IWRAM code image

The game copies a small Thumb image (a clear, a fill and a copy routine) into
IWRAM at boot, and callers reach those routines through `_call_via_rN` with an
address read from a ROM table (`0x0836D4B8`). A buffer walk that met such a
call with a stack address live could not inspect it: the target is not ROM
code. `iwram_image_profile` lets the exact call-via target rule
(`call_via_target_profile`) resolve it, in the default path's plain and
function-literal buffer proofs only (exact types).

The copy is derived from the ROM each time, at pinned addresses, and refuses
when any link differs: the cartridge entry branch reaches the ARM reset code,
which runs straight to `bx` MAIN; MAIN calls only call-free leaves before it
calls BOOT; every path of BOOT reaches its call of the copier first; and the
copier runs straight to its `bl` of the exact indexed CpuSet wrapper, calling
only that wrapper before it, with a ROM source, an IWRAM destination and a
plain 16- or 32-bit copy control evaluated from its own literal words. A
call-via value C resolves when C is odd and C & ~1 lies inside that copy; the
walk then reads the copied ROM bytes at their IWRAM addresses (from C & ~1 to
the image's end), and every existing buffer and callee-saved rule applies to
them unchanged. IWRAM repeats every 0x8000 through 0x03FFFFFF, so a mirror
runs the same bytes: every address the rule keys or tests for containment
(the resolved calls, the image's range, the listed ROM words) is folded to
0x03000000-0x03007FFF first. The callee-saved walks (`callee_saved_watch`: the proof's own
checker and the exact call-via target rule's crossing checks) resolve their
call-via calls the same way: a call whose destination is such a value is
walked over the image bytes and stated with the buffer walks' calls. Even values, values outside the
image, other proof types and an unproved copy keep the refusal.

That the image still holds the copied bytes when the call is made is not
proved: IWRAM is writable. Every report that resolves such a call states the
premise `iwram-boot-image-unmodified-v1` on one `* buffer IWRAM image:` line,
with the copy's addresses, length and SHA-256, the resolved calls and every
aligned ROM word whose value lies inside the image, and binds the same record
into its buffer fingerprint. A report without such a call keeps its lines and
fingerprint. `iwram_image_profile.POLICY` gates the rule; synthetic boundaries
are in `tests/test_iwram_image.py`.

### The second IWRAM image

The task `func_08023F00` copies a second block to IWRAM: `func_0808F74C` runs
straight to a CpuSet call with literal arguments, 3,648 bytes from `0x08A38ADC`
to `0x03005F28`, right after the boot image. The function index has 17 routines
in it, and the ROM table at `0x0839401C` names 15 of them. A call-via call to an
indexed one is walked over the copied bytes as above. Three things differ from the
boot image:

* Only the code part is an image, `0x03006170` to `0x03006D28`: from the first
  indexed routine of the block to the end of the last. The block starts with
  variables that the game writes, so "unmodified" would be false for all of it.
  A call may name the entry of an indexed routine and nothing else. A direct
  call from one routine of the block to another refuses, unless a call-via call in
  the same walk has already named its target; then the target is walked over the
  copied bytes as well. The game's block has two direct calls, at `0x08A397A6` and
  `0x08A39856`. The ROM table names neither target, so both refuse.
* The second image counts only in a retry: the whole proof runs without it
  first, and once more with it when that refused and a walk met a call into it.
  A function that is admitted without the image keeps its proof and its report.
  Only level zero of the default route takes the image; later route levels run
  separately, without it. If the image retry refuses, the first refusal stands.
  Reviewed-row diagnostics and fatal exits remain visible.
* No path from the reset code shows that the copy has been made. The premise
  `iwram-second-image-installed-v1`, on a `* buffer IWRAM image:` line of its
  own, therefore also states that: the copy has been made before each call, and
  nothing writes the code part between that copy and the call. That covers every
  write: a store, a DMA, an interrupt handler, a later copy and the stack.

The line names the copy, the code part and its SHA-256, the calls and the ROM
words that hold a routine's entry. Several hundred data words have a value in
the range by chance; the line gives their number and one digest. Tests:
`tests/test_iwram_second_image.py`.

### The boot image's clear and copy as summarised calls

A frame address passed to the image's clear (`0x03005E78`, `clear(dst, n)`)
or copy (`0x03005EE8`, `copy(dst, src, n)`) used to stop the walk inside the
routine at its alignment test (`movs r0, #3; ands` with the pointer), which
reads the pointer's value:

```
buffer callee 0x03005E78: unsupported buffer pointer use or escape
```

`iwram_image_summary_profile` (`iwram-image-routine-summary-v1`) summarises
such a call where the pinned copy helper is summarised: in the default path's
plain and function-literal stack-argument proofs built with a copy-helper
index, in every walk of a function's own frame (the owner's, and each
inspected callee's), at a call `iwram_image_profile` resolved to the clear's or
the copy's canonical address, while R0 (or the copy's R0 or R1) holds a tracked
frame address. The alias pass that follows a caller's pointer into a callee
does not carry the count, so a callee that forwards the caller's pointer to a
routine is walked and refused as before; the fill routine (`0x03005EAC`) is
not summarised. Each obligation refuses with `buffer callee 0x0300....: ...`:

1. The bytes `iwram_image_profile` maps at the address start with the pinned
   routine: 50 bytes for the clear and 62 for the copy, each with its SHA-256
   (`mapped image routine differs from the pinned routine`).
2. The count (the clear's R1, the copy's R2) is an exact constant from 1 to 256
   (`image summary count must be an exact constant from 1 to 256`).
3. No alias is in the count register or LR, and every alias argument and
   stack-passed pointer word passes the ordinary pointer check.
4. The routine's effect for that count is proved by executing its pinned bytes
   on the copy helper's symbolic Thumb engine, once per destination alignment
   (and, for the copy, source alignment): the clear writes exactly
   [dst, dst+n) with zeros, the copy writes exactly [dst, dst+n) with the
   source byte of each offset and reads only [src, src+n); both return through
   the entry LR with SP, LR and R4-R12 restored and never read the entry R3 or
   R12; the clear returns R0 = the entry LR, R1 = 0, R2 = dst+n and R3
   unchanged, the copy R0 = the entry LR, R1 = src+n, R2 = 0 and R3 = dst+n.
5. A local destination lies in allocated local words and holds no
   pointer-bearing or return-carrying word; a local source holds no
   pointer-bearing word; a local source and destination are disjoint.
6. No word-provenance, callee-frame or other summary context, as for the copy
   helper, except the default path's division leaf retry, whose runtime
   summaries replace only calls of the pinned division runtimes.

Every register that may hold a frame address at the return comes back as a
tracked alias with its exact offset: the clear's R2 = dst+n and an R3 or R12
alias it never touches, the copy's R1 = src+n, R3 = dst+n and an R12 alias.
What is dropped is proved by the run to hold no frame address (R0, the entry
LR; the zeroed count; the clear's entry R2 and the copy's entry R3, written
before any read), and each dropped alias is named on the report line. A
returned alias is checked like any other: a later call that receives the
clear's R2 = dst+n just past a local buffer is refused unless it provably
overwrites R2 first. R0 at the return is the call's own return address, so the
owner switch's code-derived register proof (`owner_switch_thunk_profile`)
treats R0 after a summarised call as the link register.

Each distinct observation is one `* buffer image routine summary:` line (the
routine, site, count, ranges, returned, kept and dropped registers, the number
of pointer words and the contract digest), bound into the buffer fingerprint
and recomputed by replay; the `* buffer IWRAM image:` line of
`iwram_image_profile` and its premise `iwram-boot-image-unmodified-v1` stay as
they are. A report without a summarised call keeps its lines and fingerprint.
`iwram_image_summary_profile.POLICY` gates the rule; boundaries are in
`tests/test_iwram_image_summary.py`.

### Motion-task wrappers as summarised calls

`0x080D6238`, `0x080D6284` and `0x080D62CC` build a parameter block in their
own frame, store its address in a task descriptor and call the scheduler
`0x08005B6C`. A function that passes one of them the address of a local
position in r1 or r2 is refused inside it:

```
buffer callee 0x080D62CC: stack aliases cannot be stored or spilled
```

The scheduler calls the new task once, with phase 0, before it returns, and the
task does not keep the block's address. `motion_wrapper_summary_profile`
(`pinned-motion-wrapper-summary-v1`) proves this from the pinned bytes of the
wrapper, the scheduler and the task's callback, on every run and every replay.
The module's text gives the rules for the call site. They refuse a local
address in r0, r3 or a stack argument, because the task may keep those values.

The callback of `0x080D62CC`, `0x080D5A60`, copies its block with the boot
image's copy routine, so a report for that wrapper also states the
`* buffer IWRAM image:` line and its premise. The block has a halfword that the
wrapper never writes, and the facts line lists where its two bytes go:

```
message copied by the boot image routine 0x03005EE8 called at 0x080D5ABA; allocation bytes copied from bytes nothing wrote: +50 +51
```

A copy of a whole unwritten word, of a released word or of a frame address
refuses. `POLICY` gates the rule; boundaries are in
`tests/test_motion_wrapper_summary.py`.

### The s64 spline solver at count 3 as a summarised call

`0x08008480` solves a natural cubic spline on s64 fixed point:
`(count, knots, values, coefficients, workspace)`, the last on the stack. A
function that passes it local arrays is refused inside it, because the buffer
walk admits no 64-bit runtime as a callee:

```
buffer callee 0x08008480: software float requires its canonical runtime proof
```

At a fixed count the solver's control flow does not depend on its data, so its
effect on the caller's frame is a fixed footprint. `spline_summary_profile`
(`pinned-spline-solver-summary-v1`) executes the pinned solver symbolically at
count 3, on every run and every replay, and requires exactly the footprint in
its `PIN` record: knots and values read [0,24), coefficients read and written
[0,24), workspace read and written [0,16) and [32,48). The `__divdi3` and
`__muldi3` calls rest on the existing wide-integer closure proof, plus a
dataflow over the same pinned bodies that says which registers and stack words
may still hold the solver's own pointers when each returns.

The rule takes a `bl` to the solver, in the plain and function-literal
stack-argument proofs built with a copy-helper index, when a region (r1-r3 or
the first stack word) is a tracked frame address. A call through `_call_via_rN`
and a call without a tracked region are walked as before. It refuses unless:

1. r0 is the exact constant 3;
2. r0, r12 and LR hold no frame address, and the first stack word is not a
   released forwarded word;
3. every word read or written through a tracked region is an allocated local
   word that holds no pointer, outgoing argument words included;
4. the tracked regions do not overlap over those words;
5. no register or stack word holds a frame address on some paths only;
6. the proof tracks released forwarded words, has none reserved, and is none
   of the contexts the motion-wrapper summary excludes.

The solver leaves its pointers in its released frame, and restores r8 through
r3. Every such word comes back as a released forwarded word, so a later read
refuses and the report states that rule's premise; a frame address the caller
holds in r8 comes back in r3. The callee-saved watch still walks the solver
itself. The report lists each call and states what is not proved:

```
* buffer spline solver site: 0x080A0CE4: regions W0=entry-SP-108; released entry-SP-84=owner-100 ...; returned none
* buffer spline solver premise: the solver and its s64 runtimes 0x08142280 and 0x08142A20 terminate; no numeric result and no defined result for a zero divisor is claimed
```

The evidence is bound into the buffer fingerprint. A report without a
summarised call keeps its lines and fingerprint. `spline_summary_profile.POLICY`
gates the rule; boundaries are in `tests/test_spline_summary.py`.

### A call target stored into a freshly allocated block

`0x08005954` (task creation) takes a block from the arena allocator
`0x08007138`, stores the task's callback into the block's word 0 and reloads
it for a `_call_via_r3` call that passes its own frame. Eight stores between
the store and the reload go through other registers, so the walk cannot show
that word 0 still holds the callback, and the call refused.

That none of them reaches word 0 is a game-state premise, admitted only
through a reviewed entry in the decomp's `config/fresh_block_premises.json`
(`fresh_block_profile`, only on the plain and function-literal
stack-argument proofs that take call-via targets, and only where they do).
An entry names the function and, per row, the allocator call, the register
the result is copied into, the store and the reload (a word at the same
offset) and every other memory write between them. The kit checks each row
against the function's bytes and refuses the entry when anything differs:
- the function has no far jump (a `bl` into its own span), the copy of the
  allocator's result is reached only from the call, and neither the store
  nor the reload lies on a loop;
- every path to the reload passes the store, and every path to the store
  passes the copy of the allocator's result, which only a call may write
  before the store;
- no call, SWI or register branch lies between the store and the reload,
  and the base register is not written there;
- a store through the base there, or through a register that holds the
  block's address plus a constant on every path (exact copies and immediate
  adds of the base), misses the stored word (checked, not premised), and a
  block store through either refuses;
- the other writes there are exactly the entry's list.

With a valid entry, both walks carry the exact call-target fact the stored
register held at the store to the reloaded register (a store of a value with
no fact leaves none); nothing else changes.
A report that relied on it prints the row and the review text verbatim on
one `* buffer fresh block premise:` line and binds both into its buffer
fingerprint. Synthetic boundaries are in `tests/test_fresh_block_premises.py`.

### One proved callback for a call-via site

`0x08005C04` sends a message to a task: it reads the task's callback with
`ldr r3, [r0]` and calls it through `_call_via_r3` with the caller's message,
often a frame object. The callback comes from the heap, so the walk has no
value for `r3` (no exact fact and no strict value) and refuses the call.

Which callback the task holds at one particular call is a fact about game
state that a review can prove from the ROM: the writers of the field the
task comes from, the creator that stored the callback, and that nothing
rewrites it. It is admitted only through a reviewed, per-address entry in
the decomp's `config/call_via_premises.json` (`call_via_premise_profile`),
on the proofs that take fresh-block entries and on the owner switch's
typed-data proof, at issuance and in replay alike. An entry is keyed by
the function holding the entering call. Each row names the call `V`
(`bl F`), the function `F`, the call-via site `S` in `F`, its register, the
object register and word offset the register is loaded from, and exactly
one target. The kit checks each row against the bytes and refuses the
entry when anything differs:
- `V` lies in the keyed function and is `bl F`; `F` and the keyed function
  are unique indexed Thumb entries;
- `S` lies in `F` and is `bl _call_via_rN` for the row's register, a
  canonical thunk;
- on every path of `F` from its entry to `S`, `rN` holds the word loaded
  from `[entry R<object> + offset]` and nothing else (a forward walk joining
  every path; control flow it cannot follow refuses), and no call (a `bl`
  out of `F`, an SWI) and no store other than a PUSH lies on any path that
  reaches `S`, so the premise is about exactly that load: the word the
  object holds when `F` is entered;
- the target is an odd indexed Thumb entry the call-via rule accepts, outside
  `F` and the keyed function (a callback that re-enters either is a
  recursion the walk does not model);
- each `(V, S)` pair is listed once in the file.

A row is consulted only at `S` in the callee walk that `V` began, and only
when the call-via rule has no exact value of its own: a fact or a strict
value always wins. The call is then checked as `bl target`, the way an
exact call-via target is (kind `premise`, origin `V`): the callback is
walked from the call's state and refuses as any callee does. A report that
relied on a row prints the row and the review text verbatim on one
`* buffer call-via reviewed premise:` line with the schema
`call-via-premise-target-v1` and binds both into its buffer fingerprint.
The field is its own: the `* buffer call-via premise:` lines are the
call-via rule's unproved crossing premises.
Synthetic boundaries are in `tests/test_call_via_premises.py`.

### A compiler read-only initialiser on the default path

agbcc lowers a local aggregate with a constant initialiser
(`u16 ticks[4] = {58, 82, 270, 270};`) to a `.rodata` object and a copy: inline
word moves, or a call to the compiler's `memcpy`. The default path linked
`.text` only and refused any other allocated section ("unexpected nonempty
allocated section"); only the ROM-table-copy and stack-index selectors bound
such an initialiser. `readonly_initializer_profile` binds it on the default
path, with the selector's own helpers in `rom_table_copy_profile`, for the
data-buffer schemas:
- the object has exactly one allocated section besides `.text`, a plain
  `.rodata` (PROGBITS, flags A only, alignment 1, 2 or 4, at most 4096 bytes)
  with no relocations of its own; anything else keeps the old refusal;
- every reference to it is an R_ARM_ABS32 against its local section symbol
  that covers a complete, aligned literal word of the function no other
  relocation touches, with its addend inside the section;
- every such word in the ROM, less its addend, gives one base B, aligned to the
  section, with [B, B + size) inside the cartridge ROM image (not RAM, IWRAM or
  a mirror, not past the image's end) and outside the owner; one disagreeing
  word refuses;
- the ROM bytes at B equal the section bytes, and the link places `.rodata`
  at B with exactly those bytes and each literal word at B plus its addend;
- on every default route, plain routes and owners with their own jump table
  included, with or without a `.rodata` initialiser (a struct assignment
  calls it too), a call to the unique
  undefined global `memcpy` binds to the pinned copy helper `0x081443FC` only when its 98 bytes are the
  canonical copy routine and it is an indexed Thumb function; the walks then
  treat it as any call to the helper (the copy summary under its own
  preconditions, or a walked callee);
- the data-buffer proof types each literal word as the bound initialiser; its
  manifest records the binding (base, size, SHA-256, literal words), which the
  data-buffer fingerprint covers, and one `* read-only initialiser:` line
  prints B, the size and the digest. A `.rodata` binding on a function no
  data-buffer schema admits refuses; the `memcpy` binding alone has no such
  gate.

The binding is byte equality and needs no premise. Every access through the
literal (reads, writes, calls, escapes) gets the treatment of a named data
object, and the object's extent is not walked; the line says so. Writes
through the literal and escapes of its address are therefore not refused,
although the object is read-only in the ROM: no rule here checks them. The
replay recompiles and rebinds. Tests are in `tests/test_readonly_initializer.py`.

### GBA BIOS wrappers in plain buffer walks

The plain register and stack buffer proofs (`elf-symbol-thumb-frame-buffer-calls-v1`
and `-v2`, and their report checks) summarise eight exact BIOS SWI wrappers
instead of walking them; `tools/bios_wrapper_summary_profile.py` holds the rule.
A wrapper is reached by such a walk only when a tracked local pointer is live at
the call, in a register or as a pointer-bearing frame word. Without the summary
the walk reaches the `svc` and refuses (`non-leaf calls and interrupts require
linked CFG verification`). A wrapper call with no live pointer stays an ordinary
ABI call and is not recorded. No addressed, function-literal or switch selector
uses the summary, and of the owner selectors only `restoring-owner-runtime-v1`
does (see "BIOS wrappers in restoring owners"): it is set only by
`BufferCallProof(..., bios_wrappers=True)`, which refuses any subclass.

| entry | bytes | SWI | routine | kind |
|---|---|---|---|---|
| `08141860` | `0adf7047` | 0x0A | ArcTan2 | scalar |
| `08141870` | `06df7047` | 0x06 | Div | scalar |
| `08141874` | `06df081c7047` | 0x06 | Div, remainder in R0 | scalar |
| `0814187C` | `07df081c7047` | 0x07 | DivArm, remainder in R0 | scalar |
| `08141898` | `08df7047` | 0x08 | Sqrt | scalar |
| `0814186C` | `0bdf7047` | 0x0B | CpuSet | memory |
| `08141868` | `0cdf7047` | 0x0C | CpuFastSet | memory |
| `08141864` | `0edf7047` | 0x0E | BgAffineSet | memory |

Every summarised call must meet these obligations; each refusal names the wrapper
(`buffer callee 0x0814186C: ...`):

1. The call has an actual site, and the context is the plain proof (no word
   provenance, callee frames, single-word stores or forwarded slots): `BIOS
   wrapper summary requires an actual direct call site`, `BIOS wrapper summaries
   exclude word-provenance, callee-frame and forwarded-slot contexts`.
2. The target's complete, unique, non-overlapping indexed Thumb row holds exactly
   the bytes above: `BIOS <routine> summary requires the exact indexed wrapper
   bytes`. An interior address, a thunk or a literal is not a wrapper entry and is
   walked (and refused) as before.
3. Scalar wrappers, at any walk depth: no tracked local pointer in R0-R3, R12 or LR
   (`scalar BIOS wrapper refuses a tracked local pointer in R0-R3, R12 or LR`).
   Pointer-bearing frame words are checked to be allocated local words and left
   as they are.
4. Memory wrappers, only at the owner's own call, at a walked callee's own call
   with its own locals ("A walked callee's own memory-wrapper calls" below), or
   at a walked callee's call with an address of the owner's frame handed down to
   it ("An owner-frame address handed down to a walked callee's memory-wrapper
   call" below); anywhere else `BIOS memory wrapper is summarised only at the
   owner's own call`. Local
   pointers only in R0, the source, and R1, the destination (`BIOS memory wrapper
   refuses a local pointer outside R0 and R1`).
5. The memory obligations are discharged when the owner's CFG is complete. R2 is
   known only from `bios_cpuset_fill_profile.prove_bits` over the verifier's own
   owner CFG, with the zero-extension rules of "Zero-extended CpuSet fill
   controls". The spans follow the layout the kit states for CpuSet: count is bits
   0-20, the unit is 4 bytes if bit 26 is set and 2 otherwise, bit 24 is a fill
   from one source unit. CpuFastSet moves 32-bit units in blocks of eight.
   BgAffineSet reads `count` 20-byte records and writes `count` 16-byte records.
   * A local fill source (bit 24 set on every path) with no local destination is
     one unit: 2 bytes when bit 26 is known clear (CpuSet), otherwise one aligned
     word.
   * A local destination, or a local source not proved to be a fill source, needs
     the whole control word (`BIOS copy source or local destination requires the
     whole control word on every path`), no reserved bit (`BIOS control word sets
     a reserved bit`), and a count of at least 1 that, for CpuFastSet, is a
     multiple of 8 (`BIOS control count is zero or not a multiple of eight
     CpuFastSet words`). BgAffineSet needs an exact count in 1..255 (`BgAffineSet
     count is not a proven constant in 1..255`) and word-aligned records.
   * Every unit is an aligned access inside allocated local words (`buffer access
     is unaligned or outside allocated local words`). A source span holds no
     pointer-bearing word; a destination span holds no pointer-bearing word and no
     word carrying the return address (`BIOS source|destination span overlaps a
     pointer-bearing local word`, `... a return-carrying local word`). A local
     source and a local destination are disjoint (`BIOS local source and
     destination overlap`).
   * **Spilled factors (`spill-slot-bits-v1`).** Where these facts refuse the owner's own
     CpuSet call, R2 is proved once more with the bits of words agbcc spilled to
     `[sp, #k]` and reloaded. `0x0808A268` is the case: the count of its fills is the
     product of two `u8` arguments that are zero-extended, stored to the frame and
     loaded back before the `muls` (0x0808A39A, 0x0808A3EC), and its second fill reads a
     halfword at sp+2. A reload has the bits of the last `str rN, [sp, #k]` on every
     path, and only while nothing else can have written the word. All of this holds:
     the word is in the stack the function itself allocated; SP has not changed; no
     store through an address of the frame overlaps it or has an unknown offset; no
     such address has been stored or was in a register at any other call, a `bx` or a
     SWI; and every call since is a CpuSet call with no such address in R1 or R2. A
     register that may hold an address of the frame on one path keeps it at the join.
     A proof that needed the rule carries `spill_slots` at the site and the rule's text
     as `spill_rules`; every other proof, and every refusal it does not lift, is
     unchanged. `BiosFillProof` applies it the same way (`spill_sites`).
     `SPILL_SLOT_POLICY.enabled = False` turns it off.
   * Each register that carried a local pointer into the call is written before
     any read, call, interrupt or return on every path from the call
     (`match.stack_alias_overwritten_before_use`; `R<n> carried a local pointer
     into BIOS <routine> and is not written before any read, call or return`).
     A loop that never reads the register counts as such a path: no pass of it
     observes the value (the liveness of "Alias facts must agree exactly").
     A call on such a path is that write only when it is an unconditional direct
     BL to a callee with its own complete, unique, non-overlapping indexed Thumb
     row whose bytes write the register before any read, call, interrupt, return
     or cycle on every path from its entry: `dead_register.prove` with
     `thumb_step`, the walk of "Dead stack-address registers at calls", for R0-R3
     only. The callee cannot observe the address, and after the call the register
     holds whatever the callee left there, which the walk already treats as an
     unknown scalar. Any other call refuses as before. The memory-site record then
     carries `call_kills`: the call site, the register, the callee, its span end,
     the SHA-256 of its bytes, its killing writes and the states proved; and the
     report states each such call on its own line after the manifest, because the
     summary line's contract ("written before any read, call or return") then does
     not hold as worded:

     ```
     * buffer BIOS call kill: call 0x0801A184 to 0x0801A320 kills r0 (left by CpuFastSet at 0x0801A180): the callee writes r0@0x0801A326 before any read, call, interrupt, return or cycle on every path from its entry (4 states)
     ```

     A record that needs no callee has no such key and no such line, so every other
     manifest and report is unchanged.
     0801A320 after the CpuFastSet in 0801A15C, and the callees after CpuSet in
     08023FD0, 0803BAE8, 0804C97C, 0804D9D0, 0804DDCC and 0806E170 (and, on the
     restoring owner, 08023F00, 0805262C, 08053348 and 08055C38) are such callees.
6. The call returns no alias; R0-R3, R12 and the flags are unknown scalars
   afterwards. A destination span holds no word the walk keeps a fact about, so no
   fact is invalidated.

The behaviour of the routines is a premise, as in every BIOS contract of the kit
(GBATEK, "BIOS Functions"): each routine returns to its wrapper, preserves SP, and
reads and writes caller memory only through the spans its documented arguments
describe. Two further premises are trusted, not proved, because GBATEK does not
document them: no routine leaves an address of the caller frame in any register
except, for a memory routine, R0 or R1 when that register carried one in; and
R4-R11 are preserved (a loop replay that relies on that lists the wrapper as
`trusted`). R2's bits are proved, as in `BiosFillProof`, with known R4-R11 bits
surviving the owner's other calls under the conditional returning ABI. No numeric
result, termination, source initialization, physical readability, or extent or
nonalias of a non-local pointer is claimed: an external pointer gets no claim.

Evidence: each applied summary is recorded. The report states, in this order:

```
* buffer BIOS summaries: `gba-bios-swi-wrapper-summaries-v1` <the contract>
* buffer BIOS premise: GBATEK (BIOS Functions): each routine returns to its wrapper, preserves SP, ...
* buffer BIOS premise: no routine leaves an address of the caller frame in any register except, ...
* buffer BIOS premise: R4-R11 are preserved across each summarised call; nothing of the routine is inspected, so this is trusted, not proved
* buffer BIOS manifest: `<canonical JSON>`
```

Each premise is on its own line, verbatim. The manifest holds the wrappers used
and the sites: scalar sites with depth, untouched incoming slots and
pointer-bearing words; memory sites with R2's known bits, the source and
destination spans, unit, count and the killed registers, and then also the bit
rules. The buffer proof fingerprint binds the wrapper bytes as dependencies and
a digest of the manifest, the contract and the premises. Report replay
recomputes the five lines and the fingerprint; a proof that applied no summary
has none of them and keeps its earlier fingerprint, so no existing report
changes. The report checks that refuse `* buffer loop replay` lines also refuse
`* buffer BIOS` lines.

#### A walked callee's own memory-wrapper calls

The stack-argument walk inspects a callee that receives a local address: it walks
the callee's own frame with `verify_leaf_instructions(callee,
buffer_proof=proof)`, and then the callee's uses of the owner's addresses. In the
first walk a call that receives one of the callee's own locals goes to the proof
like an owner's call, so a memory wrapper there is reached at walk depth 1 or
more although no address of the owner is involved. agbcc's `CpuFill16(v, dst, n)`
is that shape: it passes `&v` of a stack halfword. In the ROM, 0810EF0C's child
callback 0810EC04 (run by the scheduler 08005B6C -> 08005954 when 0810EF0C
creates it) fills its gradient that way at 0x0810ECEA.

Such a call is summarised as an owner's own call, with the callee as the owner of
its own frame (`NESTED_OWN_POLICY`):

* identity: the site lies inside the callee whose own frame walk is running, the
  innermost entry of the proof's `inspected_frames`, which `BufferCallProof.inspect`
  pushes around that walk only. The walk of the callee's uses of the owner's
  addresses runs after the inspection has ended, so a wrapper reached there with an
  address of the owner's frame keeps the refusal; so does a wrapper call while no
  frame walk is running, and every call when the summaries are bound to a
  restoring owner;
* the call is pending, tagged with the callee, until that callee's own walk ends;
  `verify_leaf_instructions` then discharges it over the callee's complete CFG with
  obligations 4-6 unchanged: R2's bits from `prove_bits` over that CFG, the spans in
  the callee's allocated local words (offsets from its entry SP), and the kill of
  each carried register over the callee's bytes, with the call-kill policy;
* a tagged call still pending when its callee's walk ends refuses (`BIOS nested call
  frame is not its callee's complete span` when the frame does not match), and so
  does taking the manifest with one pending (`BIOS memory-wrapper summary in a walked
  callee was not discharged over that callee's CFG`). The pending calls live in the
  bios ledger the proof snapshots, so an aborted pass (a loop replay, or a refused
  inspection the dead-register rule turns into an alias-free call) leaves no record.

No premise is added: the routine sees the callee's frame as an owner's call sees
the owner's. The memory-site record gains `nested` (the callee, its span end and
the walk depth), and the report states each such call on its own line after the
manifest, since the contract says "memory wrappers only at the owner's own
calls":

```
* buffer BIOS nested call: CpuSet at 0x0810ECEA is the own call of walked callee 0x0810EC04 (span end 0x0810EF0C, walk depth 3): every local address it receives is in that callee's own frame (offsets from its entry SP), and the call is discharged over that callee's complete CFG by the owner rule's control-word, span and kill proofs, with the callee as the owner of its frame
```

A record without such a call has no such key and no such line, so every other
manifest, report and fingerprint is unchanged. With the policy disabled every
memory wrapper at walk depth 1 or more refuses as before, except the calls of the
next section. The restoring owner is not covered: its callee walks have no
buffer proof.

#### An owner-frame address handed down to a walked callee's memory-wrapper call

After a callee's own frame walk, the stack-argument walk follows the owner's
addresses through the callee (`_check_arguments`), and a memory wrapper called
there receives an address of the owner's frame, at walk depth 1 or more. In the
ROM, 0813C0EC hands its `u16 position[4]` (entry-SP offset -44) to 0813EC64,
which copies four halfwords into it (`movs r2, #4; bl CpuSet`, R1 the
destination), and then to 0813EF38, which copies them out (R0 the source).

Such a call is summarised with the owner as the owner of the frame
(`NESTED_OWNER_POLICY`), discharging obligations 4-6 with these differences:

* identity: no own-frame walk is running (the proof's `inspected_frames` is
  empty), so every address the call receives is in the depth-0 owner's frame,
  the frame the walk carries; the summaries are not bound to a restoring owner;
  and every callee on the walk's call chain was inspected with the proof, so
  its verified CFG is known. The chain is kept by `_check_arguments`, which
  pushes (callee, BL site) around each walk; `verify_leaf_instructions` hands
  each callee's CFG and its proved returns to the summaries when the callee's
  own frame walk ends, and the walk that started that frame walk takes them
  (a CFG from any other walk is dropped). Its length must be the walk depth,
  every entry must have an exact BL site, and none may start inside an own-frame
  walk (`BIOS owner-frame call chain is not the exact walk from the owner`).
  Where any of this fails short of a malformed chain, the call keeps the
  refusal of obligation 4;
* R2's bits from `prove_bits` over the innermost callee's verified CFG, from an
  unknown entry state (it only loses facts); the site must be the wrapper's
  direct BL in that CFG;
* the spans in the owner's allocated local words, off its pointer-bearing and
  (for a destination) return-carrying words, as the walk carries them;
* each register that carried an owner address in is written before any read
  or call on every path from the call, as in obligation 6. A return of the
  callee with the register unwritten is allowed when the same proof holds from
  the instruction after the BL that entered that callee, in its caller: each of
  the callee's returns is one its own frame walk proved to return to its entry
  LR, and every link of the chain must be entered at a BL of its caller
  (`BIOS owner-frame call chain enters a callee at no BL of its caller`). The
  proof goes up the chain to the owner, where it must end before any return.
  No register is ever dropped as an unknown scalar: a read anywhere on the way
  refuses (`R1 carried an owner-frame pointer into BIOS CpuSet and is not
  written before any read or call on every path from ...`). The owner's part
  runs when the owner's walk ends (`finish`), once the chain is checked to enter
  at a BL of the owner's verified CFG (`BIOS owner-frame call chain does not
  enter at a BL of the owner`); until then the call is pending in the bios
  ledger the proof snapshots, so an aborted pass leaves no record, and taking
  the manifest with one pending refuses (`BIOS memory-wrapper summary with an
  owner-frame address was not discharged in the owner`).

In 0813EC64 the call is followed by `pop {r0}; bx r0`, so R1 is unwritten at the
callee's return; from the return site 0x0813C9DC the owner reads no R1 and
writes it at 0x0813C9FA (`adds r1, r4, #0`). In 0813EF38 the `pop {r0}` after
the call writes R0, and the proof ends in the callee.

No premise is added: the routine sees the owner's frame as an owner's own call
does. The memory-site record's `nested` gains `frame: "owner"`, the chain of
(callee, BL site) pairs, the owner and, for each carried register, the walks its
proof made (function and start, innermost first). Each such call has its own
line on the same `* buffer BIOS nested call:` field:

```
* buffer BIOS nested call: CpuSet at 0x0813EC6A in walked callee 0x0813EC64 (span end 0x0813EC72, walk depth 1) receives addresses of the frame of the owner 0x0813C0EC (offsets from its entry SP), handed down by the BLs 0x0813C9D8 to 0x0813EC64: the control word is proved over that callee's complete CFG and the spans in the owner's allocated local words by the owner rule's proofs, and r1 is written before any read or call on every path from 0x0813EC6E in 0x0813EC64 up to its returns, then from 0x0813C9DC in 0x0813C0EC with no return first, each return of a callee going on after the BL that entered it
```

A record without such a call has no such key and no such line, so every other
manifest, report and fingerprint is unchanged. With the policy disabled each
such call refuses as before (`BIOS memory wrapper is summarised only at the
owner's own call`), and so does an address of a frame other than the depth-0
owner's: a callee's own address handed to a further callee while the first
callee's own frame walk is running.

### The pinned copy helper in the default stack buffer walk

A local buffer passed to the 98-byte copy helper `func_081443FC` used to stop
the version-2 walk inside the helper, at its alignment test (`orrs r0, r5` at
`0x0814440A`), which reads the pointer's value. The walk explores that path for
every count, so every call with a local alias in R0 or R1 refused:

```
buffer callee 0x081443FC: unsupported buffer pointer use or escape
```

The version-2 proof that `match.py` builds on its default path, and that report
replay rebuilds, now summarises such a call instead of walking it. Only that
plain proof does: the constructor keyword `copy_helper_index` is refused for any
subclass and for version 1, and no selector or profile proof is changed
(`named-data-buffer-rom-table-copy-v1` keeps its own summary). The summary
applies at a direct `bl` to the helper from a walk of a function's own frame,
the owner's or an inspected callee's, when R0 or R1 holds a local alias, which
is exactly where the walk refused. The alias pass that follows a caller's
pointer into a callee does not carry the count, so a callee that forwards the
caller's pointer to the helper is still walked and refused. A call with no
alias in R0 or R1 is walked as before. Each obligation refuses with
`buffer callee 0x081443FC: ...`:

1. The helper is authenticated as the ROM-table-copy profile does it (the
   indexed 98-byte span in both indexes, its SHA-256, the byte-loop path, the
   closed CFG, no register above R5 written), and the mapped span the walk
   would enter is that body.
2. R2 holds an exact constant count from 1 to 256 (`copy summary count must be
   an exact constant from 1 to 256`); the walk's constants come from `mov`.
3. No alias is in R2 or LR (`copy summary refuses a local pointer in R2 or LR`),
   and every alias argument and pointer-bearing word passes the ordinary
   pointer check.
4. The helper's effect for that count is proved on every run by executing its
   pinned bytes on a symbolic Thumb interpreter, once for each of the 16
   (destination mod 4, source mod 4) pairs. Destination, source and stack are
   separate symbolic regions known only by their low address bits; memory and
   entry registers are opaque. A run refuses if a branch reads data or an
   unknown pointer bit, if an access leaves `[dst, dst+n)`, `[src, src+n)` or
   the helper's own three save words below SP, if a pointer or a non-source
   value is stored, or if the helper does not return through its saved entry
   LR. It must end with each source byte at its destination offset, SP, LR and
   R4-R12 restored, R0 = dst, R1 = the entry LR, R2 = -1 and R3 = src+n, and the
   entry R3 and R12 never read and R12 never written. Each count actually used
   is checked exactly, so neither a cap at 15 nor an inductive argument over the
   16-byte loop is needed. The interpreter decodes only the small subset of
   ARMv4T encodings the pinned bytes use and refuses any other, so a body that
   differs is refused; the kit already executes this helper symbolically for a
   fixed aligned 80-byte copy and for the four small byte-path counts, but not
   for an arbitrary count under every alignment, which the caller-side check
   needs. The test module cross-checks the interpreter against the kit's
   independent concrete executor on concrete inputs.
5. A local destination lies in allocated local words (`buffer access is
   unaligned or outside allocated local words`) and holds no pointer-bearing or
   return-carrying word (`copy destination overlaps a pointer-bearing or
   return-carrying word`).
6. A local source lies in allocated local words and holds no pointer-bearing
   word (`copy source overlaps a pointer-bearing word`), because copying one
   would make an untracked pointer.
7. A local source and destination are disjoint (`copy source and destination
   overlap`).
8. The proof carries no word facts and no word-provenance, callee-frame,
   single-store, forwarded-slot, exact-alternative, BIOS, scratch or runtime
   context (`copy summary excludes word-provenance, callee-frame and other
   summary contexts`). The one runtime context it allows is that of the default
   path's division leaf retry, whose summaries replace only calls of the pinned
   division runtimes.

After the call, R0 is the destination alias, R3 is the alias src+n when the
source is local, and an alias in R12 is kept; all three are then checked like
any alias. An alias in R3 at the call is dropped, since the helper never
reads it. R1, R2 and the flags are unknown, as after any call. Pointer-bearing
words outside the destination keep their facts: the helper reads no caller
stack word.

Every distinct site observation is recorded: count, destination, source,
returned and dropped aliases, pointer-bearing words and stack-passed
pointers, with the helper facts and each count's execution digest. They are
bound into the buffer proof fingerprint only when a call was summarised, so
every other fingerprint is unchanged, and each observation is one report line:

```
* buffer copy summary: `pinned-copy-helper-summary-v1` 0x081443FC at 0x080BDABE: count 4, destination sp+0, source external; returns r0=sp+0; drops none; pointer words 0; contract 16 cases 46288f61e9739efd
```

Report replay recomputes the proof, the lines and the fingerprint, and reads
`symbols/functions.txt` for the helper identity. Not proved: that a source or
destination that is not local is readable or writable, or that it does not
overlap the live frame, the helper's save words or code (the walk's standing
premise for every untracked pointer, which the report states in its
`* frame premise:` line; see "Standing frame premise"); physical stack,
lifetime and termination beyond the bounded run are not proved either.

The typed-data proof beside the version-2 walk (`data_buffer_profile`) builds
the same plain proof for its plain path, and takes the same index from
`match.py` and from its own replay, so a caller with typed object words is
summarised the same way; its report carries and replays the same lines. Its
function-literal path builds a `FunctionBufferCallProof` with the same
summaries and index (the BIOS wrapper summaries too), so a caller that also
holds function literals is summarised the same way; any other subclass still
refuses the summaries at construction.

### Jump-table callees in the default stack buffer walk

A local pointer that reaches a callee dispatching through an agbcc jump table
used to stop the version-2 walk at the dispatch, which it could not resolve:

```
buffer callee 0x080C9208: unresolved program-counter write
```

The layout is already proved by the `bounded-buffer-guarded-switch-v1` family's
`GuardedSwitchBufferProof.inspect`. The version-2 proof that `match.py` builds on
its default path, and that report replay rebuilds, now uses that same proof for
such a callee. Only that plain proof does: the constructor keyword
`switch_callee_index` is refused for any subclass and for version 1, and no
selector or profile proof changes. The rule is the existing one, reused
unchanged: when `analyze.refine_function` finds a word switch in an inspected
callee, inspection is delegated to a `GuardedSwitchBufferProof` built on the same
ROM, mapping and index, as `NamedDataBufferProof.inspect` builds its delegate,
but without that path's refusal of calls: direct calls and two-constant tables
are admitted, as under `bounded-buffer-guarded-switch-v1`. Its `inspect`
requires one table with zero or two interposed
scalar words; the canonical unsigned-guarded dispatch, a bound covering the
table and every case a forward offset inside the callee; no local BL control and
every direct call a canonical indexed function; and the callee CFG verified with
the table words as switch relocations and equal to the complete owner graph. It
supplies the verified instructions and the dispatch's finite successors, and the
plain proof's own alias walk then follows every case under its unchanged access,
escape, join and return rules. The selectors' span checks (owner size,
dependency budget, index-row agreement) are not applied; the plain walk's own
span rules apply, as for every other callee. A callee with no word switch is
walked as before;
every other layout, including the preloaded one, is refused as before.

The rule fires only where the walk refused, so no admitted walk changes. Each
delegated callee's `complete-guarded-buffer-switch-v1` record (table hash,
successors, partition) is bound into the buffer proof fingerprint only when one
exists, so every other fingerprint is unchanged, and is stated in one report
line:

```
* buffer switch callee: `guarded-switch-callee-v1` 0x080C9208: dispatch at 0x080C9226, 9 successors, 0 scalar words, table a07a394809bf6eed
```

Report replay recomputes the proof, the lines and the fingerprint, and reads
`symbols/functions.txt` for the delegate's identities. No premise is added
beyond the plain walk's own: direct calls inside the callee use the ordinary
returning ABI summaries, as in any inspected callee.

The typed-data proof beside the version-2 walk (`data_buffer_profile`) builds
the same plain proof for its plain path, and takes the same index from
`match.py` and from its own replay, so a caller with typed object words reaches
a jump-table callee the same way; its report carries and replays the same
lines. Its function-literal path builds a `FunctionBufferCallProof` with the
same index and reaches such a callee the same way.

### A jump table in the owner of the default typed-data buffer walk

An owner with typed object literals that dispatched through its own agbcc jump
table and passed a local buffer to a callee was never given the version-2 buffer
proof. Its link has switch relocations, so `match.py` sent it to the switch
profiles, whose walk carries no buffer proof and refused at the first stack
alias that reaches a call, as an argument register or as an outgoing stack
argument:

```
stack aliases cannot cross calls in caller-clobbered registers
unsupported stack-alias use or escape
```

The switch profiles were introduced as closed evidence ("switch evidence cannot
combine frame or buffer proof profiles"): a buffer report had no record of a
switch and its replay no way to recover the switch edges. The walk itself was
never the obstacle. It already treats an authenticated switch as one multi-way
branch: every table target is followed with the same abstract state (aliases,
stack, pointer slots, return provenance), the table and its pointer are kept
out of the executed bytes, the guard and the dispatch must be reached only
through the canonical sequence, and runtime call thunks beside a switch are
refused.

On the default path only, when the plain switch-data walk (one or several typed
objects, no selector, no function literals, not the preloaded layout) refuses,
for whatever reason it reports first, the owner is now proved by the typed-data
proof beside the version-2 walk (`data_buffer_profile`), whose
plain proof carries the BIOS wrapper, copy-helper and jump-table callee
summaries. `owner_switch_buffer_profile.OwnerSwitch` binds the owner's switch to
that proof, authenticated from the ROM bytes with the primitives
`GuardedSwitchBufferProof.inspect` uses for a callee:

1. the proof is that plain stack-argument instance, bound to one owner only;
2. `analyze.refine_function` finds exactly one word switch with no interposed
   scalar words, or one behind its dispatch's own literal pool (next section);
3. the owner graph closes with no local BL control, apart from the switch's own
   far default arm (below);
4. the linked switch relocations and direct calls are exactly those the ROM
   bytes give;
5. the walk re-derives the layout from those table words (`switch_layout`: the
   canonical unsigned guard, a bound covering the table, forward in-span cases)
   and refuses any path into the guard or dispatch that bypasses the comparison;
6. the walk's verified instructions are exactly the owner graph's.

Linked bytes that differ from the ROM keep their own refusal alone. If the
proof refuses a matching owner too, both messages are reported:

```
stack aliases cannot cross calls in caller-clobbered registers; owner-switch data-buffer proof: ...
```

The walk runs without incoming narrow reads. The table pointer counts as the
switch's word, not an untyped literal, when the dispatch's load is its only PC
load. As in the switch profiles (#139), what the cases do with the table base or
the case address left in registers after the dispatch is not checked: both are
ROM code addresses, never stack aliases. Each report line states this.

When the shared default block is out of a narrow branch's reach, agbcc
guards the dispatch with `bls dispatch; bl default`: a same-owner BL that
`switch_layout` already accepts as the guard's default arm. The walk takes
that one BL as a jump to the default block that loses LR. It is no call: it
has no ABI clobbers and no continuation, and LR leaves the return registers
and loses any constant or alias. Every return the walk reaches after it must
then come from the saved entry LR with a balanced frame, exactly as after an
external BL: `bx lr` there, or popping a re-pushed LR into PC, refuses. Any
other same-owner BL still refuses with `owner switch excludes local BL
control`, apart from the further BLs to the same target described next. The
record gains `far_default` (`guarded-switch-far-default-v1`,
site and target), bound into the fingerprint, and the line one clause:

```
; far default arm (guarded-switch-far-default-v1): same-owner BL at 0x080B104A to 0x080B18AE taken as a jump that loses LR; every return re-proved from the saved entry LR
```

The walk proves the entry-LR return and the balanced frame on every path, but
not that R4-R11 are restored. The owner-switch walk proves that for no owner,
and the BL writes only LR. `owner_switch_buffer_profile.FAR_DEFAULT.enabled =
False` restores the refusal.

When the far default block is the owner's shared tail (a `return 1` after the
last case, say), agbcc reaches it by far BL from anywhere beyond a narrow
branch's reach too, not only from the guard: from a case, or from before the
switch. Every same-owner BL to that target, wherever it sits in the owner
graph, is walked the same way, each as a jump that loses LR, when every
same-owner BL in the owner graph targets the guard arm's own target and the
guard's BL is one of them. A far BL
to any other block, or two BLs to one block without the far guard, still
refuses with `owner switch excludes local BL control`. An owner with only the
guard's BL keeps its `far_default` record and clause unchanged; one with more
records `shared_far_default` (`guarded-switch-shared-far-default-v1`, the
target and every site), bound into the fingerprint, and the line says:

```
; shared far default (guarded-switch-shared-far-default-v1): same-owner BLs at 0x080AC0C8, 0x080AC210 to 0x080ACC10, the guard arm's own target, each taken as a jump that loses LR; every return re-proved from the saved entry LR
```

`owner_switch_buffer_profile.SHARED_FAR_DEFAULT.enabled = False` keeps the
guard's arm only.

On a path that returns early, agbcc can leave the address of a local in R2 or
R3 (the base it used for the local's stores). The owner switch's walk refused
that at the return (`local stack pointer escapes through a return register`).
At the plain owner's own normal returns it now drops such an address, one
inside the owner's expired frame, and records it, under the premise the kit
already states at other roots (`thumb-discarded-exit-scratch-v1`): R2/R3 carry
no results under the agbcc Thumb ABI, so no caller reads them. That is a
premise about the callers, not checked, and every report that uses it states
it. R0/R1, every callee return, every other register and every address outside
the expired frame keep the refusal, and so does a walk that kept any join
apart (`stack-split-join-v1`), on any register: its split states can reach one
return with different R2/R3 offsets, directly or copied from a split R12 (which
the return check exempts), so the owner is refused rather than recorded with
one of them. The record gains
`exit_scratch` (schema, contract and every site), bound into the fingerprint
only when a site exists, so no other record changes, and the report one line:

```
* buffer owner switch exit scratch: `thumb-discarded-exit-scratch-v1` premise, not checked: r2/r3 are discarded scratch at external returns; no result values are returned through them; own-frame addresses dropped at the owner's normal returns: `0x080ACC20 r2 -100`; R0/R1 and every callee return keep the escape refusal
```

Replay recomputes the line, so a report without it no longer replays for an
owner that needs it, and one that states it for an owner that does not is
refused. `owner_switch_buffer_profile.OWNER_EXIT_SCRATCH.enabled = False`
restores the refusal.

The function-literal path, the switch-data selectors, and the preloaded and
fixed five-word layouts keep their walk and message.

#### An owner switch with a variable index into a local array

A function with its own jump table used to keep the refusal of a variable index
(`unsupported stack-alias use or escape` and the two others that start the default
stack-index retry): that retry didn't follow a table. `data_buffer_profile.prove`
now runs it after the owner switch walk refuses that way, on the plain proof and on
the function-literal proof. The analysis takes the dispatches, their successors and
the far jumps from the owner switch's authenticated record, and it refuses unless
the walked instructions are that owner's complete graph. So what is known at a load
after the table holds for every arm: one arm that leaves an element unwritten, or
an index too large, refuses. Reviewed premise rows, frame words and loop passes
work as they do without a table, and the report has the same lines.

The reviewed store bounds keep their own passes, which have no stack-index retry.
As without a table, an owner whose calls receive no local is admitted on the proved
index alone. `owner_switch_buffer_profile.OWNER_SWITCH_INDEX.enabled = False`
restores the refusal.

#### An owner switch without typed objects

An owner whose words are all numbers took neither route. The owner-switch
retry and the typed-data proof both required a typed object
(`data-buffer evidence requires typed named object relocations`), so such an
owner kept the buffer-free walk's refusal. Nothing the proof shows depends on
there being an object: the walk, the switch's ROM authentication and the owner
graph are the same, and the closing coverage check still requires every
reached RAM or ROM address word to be typed. With no object, that leaves only
the switch's own table pointer (read only by its dispatch) and a bound
read-only initialiser word, so an untyped address still refuses (`untyped word
0x... = 0x...`).

On the default path's switch route, when the owner has its own guarded table
and no function literal, the retry and the proof now take an owner with no
typed object (`owner_switch_buffer_profile.OWNER_SWITCH_UNTYPED`). Every other
caller of the proof keeps the refusal. The report keeps its schema, the plain,
frame or frame-thunks data-buffer schema, with an empty `data` list in its
manifest and a data field that states the claim rather than describing an
empty set of objects:

```
* data buffer calls: no object literals beside the ROM-checked version-2 buffer proof; every reached RAM/ROM address word is the owner switch's own table pointer or a bound read-only initialiser word, and every other reached word a number (numeric hardware words included)
```

The named-object premise is not printed for such an owner: it is a premise
about the typed objects the proof binds, and there is none. The report binds
the data symbol map, as a typed report does. Replay recomputes the field from
the proved manifest, so the typed summary on an untyped report, the untyped
summary on a typed report, or an object added to the manifest is refused.
`OWNER_SWITCH_UNTYPED.enabled = False` restores the gate and the buffer-free
walk's refusal. Every typed owner's report is unchanged.

The owner without typed objects is the one this rule was reviewed for: one
guarded table and no far jump, as the owner switch frame schema keeps its one
table. Several tables (`guarded-switch-owner-tables-v1`) and owner switch far
jumps stand only beside a typed object; an untyped owner with either refuses
with `data-buffer evidence without typed objects requires one guarded table and
no far jump`. A far default arm is no far jump: an untyped one-table owner keeps
it.

An owner switch beside an untyped literal in the hardware window is classified
by the numeric hardware class, as an owner without a table is. The class runs
over the exact complete owner graph, which may now carry a table only when it is
exactly the owner switch's own. The switch must be this owner's completed one
(`numeric hardware words beside an owner switch require that owner's completed
switch`). The graph's table words must equal the words the switch authenticated
from the link (`OwnerSwitch.key[3]`, its pointer and entries), and its
same-owner BLs must equal the switch's far-default arms or its recorded far
jumps, site by site and target by target. The switch has checked each far jump
against the far-jump rule, and the walk took each as a jump. No table word can
become a number:

* each is relocated into the owner, so its value is at least `0x08000000`,
  outside `[0x04000000,0x08000000)`;
* the pointer is dropped from the classified words only when its dispatch is
  its only load. Any other PC load of a table word, whether of an entry, of the
  pointer, or of a copy of either in a pool, keeps that word among the
  classified words, where its ROM value refuses as an untyped word (`untyped
  word ... = 0x08...`);
* the class's contract already excludes switch words.

The scalar control recognizers follow straight fall-through runs only. They
stop at the guard, at the dispatch and at every BL arm. A CpuSet control loaded
before the guard and handed to CpuSet in a case arm is therefore recorded as a
numeric hardware word, as it is in an owner without a table. As in the BIOS
fill owners ("Fixed hardware addresses as numbers in BIOS fill owners"), that
is a label only. The record claims literal identity and no control role, and
wherever the frame depends on the control, the walk's BIOS wrapper summary
proves CpuSet's R2 from the register value, whatever the word's class.

A graph whose table, far-default arms or far jumps differ from the owner
switch's still refuses with `numeric hardware words require the exact complete
owner graph`. `data_buffer_profile.OWNER_SWITCH_HARDWARE.enabled = False`
restores that refusal for every owner switch, and
`data_buffer_profile.FAR_JUMP_HARDWARE.enabled = False` for one with far jumps. The words are recorded and stated as on every
other data-buffer owner (`reached-numeric-hardware-literals-v1`); no premise is
added.

The record (layout, transfer, successors, table hash) is bound into the buffer
proof fingerprint only when an owner switch exists, so every other fingerprint
is unchanged, and is stated in one report line:

```
* buffer owner switch: `guarded-switch-owner-v1` 0x080A1600: dispatch at 0x080A161C, bound 6, 7 successors, table c7047304968e7eaa; table pointer: only PC load is the dispatch, case uses of the table registers unchecked
```

The data-buffer replay relinks the captured source with its switch relocations
and recomputes the proof, the line and both fingerprints. As for the other
`* buffer` lines, replay compares the line's text and order among them, and
then the whole report with the text `match.py` writes, which fixes its
position among the other fields. Besides the typed-data proof's own premise,
the one limitation stated in each line (case uses of the table registers are
not checked) is the only addition; no other premise is added.

An owner switch whose walk passes no local buffer to any call used to stop at
the typed-data proof's closing check, after the walk had proved the frame:

```
switch evidence excludes fixed frames and runtime call thunks; owner-switch data-buffer proof: data-buffer evidence requires an inspected buffer call
```

That check refuses the schema, not the code: with no buffer call, every walk
obligation still runs (every SP-derived value tracked, fixed frame bounds and
returns proved, each call under its ABI summary with R4-R11 under the
callee-saved watch, every literal typed, the switch re-derived from the ROM).
Such an owner is now admitted under its own schema,
`elf-symbol-thumb-data-owner-switch-frame-v1`
(`data_buffer_profile.OWNER_SWITCH_FRAME_SCHEMA`), when:

* the proof is the plain stack-argument proof, bound to an `OwnerSwitch` whose
  walk completed over the complete owner graph;
* the owner has the shape `match.py` retries: a fixed frame and at least one
  call, so a frameless owner (which the switch profiles prove) or one with no
  call cannot be relabelled to this schema;
* no call received a stack address in a dead register (`owner switch frame
  proof excludes stack addresses passed in dead registers`): the dead-register
  rule admits such a call uninspected, but it did receive one;
* the owner has no function literal, and no `_call_via_rN` thunk call except
  under the owner switch's recorded call-via provenance (below; otherwise
  `owner switch frame proof excludes call-via thunks and function literals`),
  so no call-via register can carry the table pointer or a table word;
* no call is a summarised division runtime site: that site counts as the
  inspected call only under the division leaf's own rule, and refuses here as
  before;
* the owner has one table and no far jump (`owner switch frame proof excludes
  several tables and far jumps`): the owner switch takes several tables and
  far jumps (below) only beside an inspected buffer call.

Its report states that no call took a local buffer, in place of the buffer
summary, and names its own field in place of `* data buffer calls`:

```
* buffer calls: none: the version-2 walk of the owner switch passed no local buffer to any call; frame, aliases, calls and returns proved as for a buffer call
* data owner switch frame: typed ABS32 object literals beside the version-2 walk of the owner's authenticated guarded switch, with no buffer call, call-via thunk or function literal; every reached RAM/ROM address word typed; premise, not checked: named objects do not overlap any live stack
```

Replay recomputes the walk, so a report that states either line for an owner
with a buffer call, or the buffer summary for one without, is refused. The
schema adds no premise. Any other proof with no buffer call keeps the refusal,
and `data_buffer_profile.OWNER_SWITCH_FRAME.enabled = False` restores it.

#### Call-via thunks beside the owner switch frame schema

The frame schema refused every `_call_via_rN` thunk call, and the link refused
one beside the owner's table before any walk (`switch evidence excludes object,
callback and runtime-thunk bindings`). The owner switch thunk proof
(`owner_switch_thunk_profile`, "Call-via thunks beside the retry's owner
switch" below) closes what that refusal guards. Over the authenticated owner
graph it shows that no register a thunk target or an inspected callee can see
holds a dispatch register or a post-BL link register of the owner, that the
owner stores none, and that only the dispatch reads the table pointer. Every
other call holding such a register is closed by the dead-register proof or
gets its own premise line.

That proof was armed only inside the division leaf retry. Outside the retry it
is now armed for the default plain proof, which summarises no runtime: a proof
that summarises runtimes belongs to the retry and stays unarmed. Nothing in the
analysis depends on the retry. The retry only adds summarised runtimes, and
outside it every external call is an ordinary or an inspected call, as the
proof already models them.

Only an explicit opt-in reaches it. `match.py`'s default link is strict as
before. Only when that link refuses a call-via target beside the owner's own
table (`switch evidence excludes object, callback and runtime-thunk bindings`),
outside the retry, with no function literal and no switch-thunk selector, does
it link again with `owner_switch_thunks`. The data-buffer proof that attempt
drives passes `frame_thunks` to the owner switch walk. The relinked link admits
only a canonical thunk, so any other target refuses again. A function-literal
owner is never relinked and keeps the strict refusal unchanged. The attempt must
end in the schema below. If it does not, the strict link's refusal is reported
first, followed by why the attempt failed:

```
switch evidence excludes object, callback and runtime-thunk bindings; owner-switch frame thunks: ...
```

The schema's replay opts in the same way. Every other link, selector and walk
(`call_bindings`, `owner_switch_buffer_profile.walk` without the opt-in) keeps
its refusal.

The frame schema takes a thunk call only when that proof is recorded in the
owner switch record and armed for the thunk's own target. Such an owner is
admitted under its own schema,
`elf-symbol-thumb-data-owner-switch-frame-thunks-v1`
(`data_buffer_profile.OWNER_SWITCH_FRAME_THUNKS_SCHEMA`), whose field says so,
beside the owner switch thunks line and any per-site premise lines:

```
* data owner switch frame: typed ABS32 object literals beside the version-2 walk of the owner's authenticated guarded switch, with no buffer call or function literal and its canonical call-via thunk calls under the owner switch's recorded call-via provenance proof; every reached RAM/ROM address word typed; premise, not checked: named objects do not overlap any live stack
```

An owner without a thunk call keeps `elf-symbol-thumb-data-owner-switch-frame-v1`
and its report. Outside the retry, a buffer-call owner takes no thunk (`owner
switch thunks outside the division leaf retry require the owner switch frame
schema`). Inside the retry the frame schema takes no thunk at all, because the
retry's thunks follow its own rule. Replay recomputes the walk, the proof and
both lines. It refuses a report that drops the thunks line, moves a site or
claims the thunk-free schema, and a thunk-free report that claims this one. `owner_switch_thunk_profile.OUTSIDE_RETRY.enabled = False` restores
the retry-only rule and every refusal above.

#### Function literals beside the owner switch

An owner with its own guarded jump table and function literals never reached
a proof. The default link refused it at the switch clause's literal term:

```
switch evidence excludes object, callback and runtime-thunk bindings
```

That term protects the closed switch walk (`verify_switches`), which has no
record of a function literal. The two proofs that do cover such an owner
already exist on the default path, but each runs alone:

* the owner switch (`owner_switch_buffer_profile`) authenticates the table from
  the ROM and walks every case, on the plain `BufferCallProof` only;
* the function-literal path binds every literal word to a canonical Thumb entry
  outside the owner and the runtimes, and walks the owner with
  `FunctionBufferCallProof`. That proof is the plain walk with the function
  path's call rules.

`owner_switch_literal_profile` composes them. The default link stays strict.
`match.py` links again with `owner_switch_literals` only when all of these
hold:

* the strict link refused with exactly the text above;
* the route is the default route: no selector, profile or library unit;
* the link recorded the owner's own table words and at least one function
  literal;
* the object names no `_call_via_rN` thunk, and no switch-thunk selector
  applies.

The relinked clause drops the literal term and nothing else. Thunks beside the
table still refuse, and the overlap check still refuses a literal on a table
word.

The relinked owner then takes one proof only. It skips the closed switch walk
and runs the typed-data proof under the function-literal schema
(`elf-symbol-thumb-function-data-buffer-calls-v1`, typed objects required),
whose `FunctionBufferCallProof` hosts the owner switch with every one of its
checks unchanged.

These rules stay on the plain proof, so an owner that needs one of them
refuses:

* the owner switch frame schemas, so an owner without an inspected buffer
  call refuses;
* the R2/R3 exit-scratch projection;
* the call-via provenance proof, so a thunk call the walk meets refuses at the
  root switch check.

Inside the division leaf retry the summaries are hosted as on every
function-literal owner.

The owner switch record states its host, and the line says so:

```
* buffer owner switch: `guarded-switch-owner-v1` 0x08070604: dispatch at 0x0807073A, ...; host: the function-literal proof (owner-switch-function-literals-v1): canonical function literal words bound by the function-literal path, none in the table, its pointer or the owner's span
```

The data-buffer manifest carries `"owner_switch_literals":
"owner-switch-function-literals-v1"`, and both are bound into the
fingerprints. The replay relinks with the opt-in only for a function-literal
report whose manifest has that key. A report without the key relinks
strictly, and so does any replay that does not know the key, an older kit
included. The strict link then refuses the owner again, so such a report fails
closed. A report that states the key without the owner's table refuses at the
proof.

The rule adds no premise: the owner switch line keeps its statement that case
uses of the table registers are unchecked. A refused relinked attempt reports
the strict refusal first:

```
switch evidence excludes object, callback and runtime-thunk bindings; owner-switch function literals: ...
```

An attempt whose linked bytes differ from the ROM says so there, and one that
meets the strict refusal again reports it once.

`owner_switch_literal_profile.POLICY.enabled = False` restores the strict
refusal, and such a report then fails replay.

### Compiler `__modsi3` as a leaf call in the default buffer walk

The default path's call binding refuses a compiler signed remainder next to a
jump table, a runtime call thunk, function literals or another runtime:

```
signed remainder excludes mixed aliases, addressed calls with data, and other profiles
```

The isolated remainder profile proves only a frameless caller with register
operands. Callers with a frame, local buffers handed to callees, typed objects
or their own table therefore stopped at this refusal, even where the
bounded-buffer walk proves everything else about them.

On that refusal only, `signed_remainder_leaf_profile` runs the default path
once more. Where the compiler-thunk route below applies, it runs only after
that route has refused too. The retry needs a run with no selector, the fixed
toolchain, no library unit and no label, and an original object that names
`__modsi3` but not `func_08142950`. Nothing admitted today reaches it, so no
existing report or verdict changes. In the retry:

1. Every `__modsi3` relocation binds to the pinned entry 0x08142950 with the
   isolated profile's identity check. The addressed spelling, `__udivsi3`,
   `__divsi3`, `__umodsi3`, the float and double runtimes, and function
   literals refuse. So does `__modsi3` or `func_08142950` named in the
   preprocessed C.
2. The plain stack-argument buffer proof applies the leaf contract of
   `runtime_summary_profile` to a BL to that exact entry, restricted to
   `__modsi3`. This is the default path's own proof, the one that carries the
   copy-helper and jump-table callee summaries, and no selector's proof gets
   it. The contract:
   * native proof of every path of the pinned body and of the `__div0` hook;
   * no memory operand, and R4-R11 and SP restored;
   * R0 returns an unknown scalar, and R1-R3, R12, LR and the flags are
     clobbered;
   * a tracked local pointer in R0, R1 or LR is refused, and a dead pointer in
     R3 is discarded only because every return overwrites it.
3. Every summarised call site needs a numeric operand record, whether it is in
   the owner or in an inspected callee. `owner_runtime_profile.prove_remainders`
   computes the record over that walk's CFG. It is either a CFG-constant
   divisor in 1..0x7FFFFFFF, or a signed16 dividend and a nonzero divisor
   (`modsi3_profile.prove_operands`). A site without a record refuses, so no
   admitted remainder divides by zero or computes `INT_MIN % -1`. A
   `rand() % byte` whose divisor may be 0 stays refused. A site in an inspected
   callee has a way on without a record: see "Divisions in walked callees".
4. A table may sit beside the summary only as the owner switch that the
   data-buffer proof binds (above). Every other switch context refuses.

The schema stays the plain buffer one (`elf-symbol-thumb-data-buffer-calls-v1`
or `elf-symbol-thumb-frame-buffer-calls-v2`). The data-buffer manifest names
each site `__modsi3`. The summary and every record are stated in
`* buffer signed remainder` lines and bound into the buffer proof fingerprint.
They are bound only when a site was summarised, so every other fingerprint is
unchanged. Inside this retry the default stack-index retry still applies to the
stack-argument walks. A report that needs both carries the `* buffer stack index`
lines first, then the `* buffer signed remainder` lines, and the fingerprint binds
both in that order. For example:

```
* buffer signed remainder: `thumb-compiler-modsi3-numeric-leaf-summary-v1` __modsi3 0x08142950 (102 instructions, e29c5cee2bafd4fc) and __div0 as a native-proved leaf: R0 unknown scalar, R1-R3/R12/LR/flags clobbered, R4-R11/SP restored, no memory operand; no local pointer in R0/R1/LR; no remainder value or range
* buffer signed remainder: call 0x080AE9B8 (0x080AE7D8+0x1E0): divisor 41 (positive-signed32-constant-divisor); dead scratch discarded: none
```

`match.py --check-report` reruns the default path, so the retry, the records
and the lines regenerate from the source. The cached replay runs a report that
carries these lines with the policy active, and only under those two schemas.
The data-buffer replay relinks the captured source in the same binding. A
refused retry keeps the plain refusal first:

```
signed remainder excludes mixed aliases, addressed calls with data, and other profiles; signed remainder leaf summary: ...
```

Not proved, as for the selector's summary: the remainder's value or any range
for it, and termination. The default path is used because the rule adds no
premise: the leaf contract and the operand records are re-proved from the ROM
and the bytes on every run. `signed_remainder_leaf_profile.POLICY.enabled =
False` restores the plain refusal, and a report carrying the lines then fails
replay.

### Compiler quotients and unsigned remainders as leaf calls in the default buffer walk

The same retry covers the other three pinned word runtimes: compiler
`__divsi3` (0x081426B8), `__udivsi3` (0x08142AB0) and `__umodsi3`
(0x08142B28). Their isolated profiles prove only frameless callers, so the
default path refuses them, at link time, beside a table, a thunk, a literal or
another runtime:

```
signed quotient excludes other runtime, literal, switch and thunk profiles
division evidence excludes literal, switch and thunk combinations
unsigned remainder excludes other runtime, switch, function and thunk profiles
```

On exactly one of these refusals the retry runs once more, with the gate above,
when the original object names at least one of the four compiler runtimes and
none of the addressed spellings `func_081426B8`, `func_08142950`,
`func_08142AB0` or `func_08142B28`. In the retry:

1. Each compiler name binds to its pinned entry with that runtime's own
   identity check: the SHA-pinned body, the `__div0` hook and exact unique
   Thumb spans. The preprocessed C may name none of the eight identifiers, and
   a call into a pinned runtime span that is not its entry refuses.
2. The plain stack-argument buffer proof applies the same native-proved leaf
   contract to each entry, in the owner and in every inspected callee
   (`runtime_summary_profile`). The contract has no memory operand, and R4-R11
   and SP are restored. R0 is an unknown scalar, and R1-R3, R12, LR and the
   flags are clobbered. A tracked local pointer in R0, R1 or LR refuses, and a
   pointer left in R2, R3 or R12 refuses unless the runtime overwrites it on
   every return (only `__modsi3`'s R3 qualifies).
3. Every summarised site needs a numeric operand record from its function's own
   walk. A `__divsi3` site needs a CFG-constant divisor in 1..0x7FFFFFFF, or a
   signed16 dividend and a nonzero divisor, the same two records as
   `__modsi3`. A `__udivsi3` or `__umodsi3` site needs a CFG-constant divisor in
   1..0xFFFFFFFF. The constants come from `MOV`, `ADD`/`SUB` immediate, `LSL`
   immediate and PC literals outside the typed address domain; a fact survives
   a join only when every path agrees, and calls clobber R0-R3, R12 and LR. No
   admitted site divides by zero or computes `INT_MIN / -1`.
4. A table may sit beside the summary only as the owner switch the data-buffer
   proof binds, as above.

An owner that summarises only `__modsi3` keeps the lines above unchanged; so do
its schema and fingerprint text. Any other owner states the components and
every site in `* buffer division runtime` lines under the summary schema
`thumb-compiler-division-numeric-leaf-summary-v1`, each site naming its
runtime:

```
* buffer division runtime: `thumb-compiler-division-numeric-leaf-summary-v1` __divsi3 0x081426B8 (72 instructions, 80b13b14c17b297e), __modsi3 0x08142950 (102 instructions, e29c5cee2bafd4fc) and __div0 as native-proved leaves: R0 unknown scalar, R1-R3/R12/LR/flags clobbered, R4-R11/SP restored, no memory operand; no local pointer in R0/R1/LR; no quotient or remainder value or range
* buffer division runtime: call 0x0802A85A (0x0802A6A0+0x1BA) __divsi3: divisor 10 (positive-signed32-constant-divisor); dead scratch discarded: none
```

The records are bound into the buffer fingerprint as before. A refused retry
keeps the plain refusal first, with its own suffix:
`<plain refusal>; division leaf summary: <reason>`. A `__modsi3` beside
another runtime, which the remainder retry used to refuse, now joins this
summary when every site has its record. Not proved: any quotient or remainder
value, a range for it, or termination.
`signed_remainder_leaf_profile.DIVISION.enabled = False` restores the plain
refusals for the three exclusions, and leaves `__modsi3` alone in the remainder
retry.

Compiler `__divsi3` beside the owner's own jump table, with nothing else, is
not refused at link time: it composes with the default switch layout
(`division_switch_profile`). So such an owner takes the signed-quotient branch,
which proves only a frameless caller and only the fixed table layout, and a
framed owner or a table behind its literal pool stopped there, outside the
retry. Now, on a run without `--signed-quotient-profile`, when the link bound
a table, that branch re-raises its walk's refusal with a fixed prefix:

```
signed quotient beside a jump table requires a frameless caller and its fixed table layout: <walk refusal>
```

That text starts the retry above when the object names compiler `__divsi3`
and none of the addressed spellings. It is the only refusal the retry matches
by prefix, so the same reason from a link layout or any other walk does not
start it. Nothing in the retry changes: a refused retry reads `<prefixed
refusal>; division leaf summary: <reason>`. An owner the branch admits never
reaches it, and a selector run keeps its own refusal text. An owner with no
typed object reaches the retry's owner switch only as an owner switch without
typed objects (above), within that rule's limits; with
`OWNER_SWITCH_UNTYPED.enabled = False`, such an owner still refuses there.
`DIVISION.enabled = False` or `POLICY.enabled = False` restores the branch's
plain refusal.

A compiler runtime that no link exclusion refuses takes one of main's four
plain runtime branches (`__umodsi3`, `__divsi3`, `__modsi3`, `__udivsi3`).
Their walks have no buffer proof. So a framed owner that holds a local's
address across a call in a caller-clobbered register stopped there, outside
the retry, with the plain walk's refusal:

```
stack aliases cannot cross calls in caller-clobbered registers
```

That refusal is the plain walk saying it cannot follow the alias. The retry's
buffer walk is the proof that does follow it, through callee-saved registers
and inspected callees. main now marks that exact refusal when one of the four
branches raises it (`signed_remainder_leaf_profile.RuntimeWalkRefusal`, which
names the branch's runtime). The printed text is unchanged. A marked refusal
starts the retry above when:

* the run conditions above hold;
* the retry binds the branch's runtime;
* the object names that runtime and none of the addressed spellings.

The trigger is not evidence: the retry admits only on its own checks, the same
as for every other trigger. A refused retry reads `<plain refusal>; division
leaf summary: <reason>`. Each of the following keeps the plain refusal:

* the same text from any other walk, for example a self-recursive owner's;
* another refusal from these branches, except the three below;
* an addressed spelling;
* a selector or labelled run.

`signed_remainder_leaf_profile.RUNTIME_WALK.enabled = False` restores the plain
refusal everywhere.

The same holds for the branches' three refusals of a variable index into a local
array (`unsupported stack-alias use or escape`, `unsupported stack-address
materialization`, `stack-alias index is not a known constant`). On the other
default paths they start the default stack-index retry, which needs the buffer
proof that these branches lack. They now start the division leaf retry, whose walk
has that proof and runs the stack-index retry as usual.
`signed_remainder_leaf_profile.INDEX_WALK.enabled = False` restores the plain
refusal of all three.

An owner with function literals takes main's function-literal path: the
frameless function-address proof first, then the function-literal buffer
proofs. The retry used to refuse such an owner at link time, because neither
proof hosted the summary:

```
signed remainder leaf summary excludes other runtimes and function literals
```

Inside the retry, both function-literal stack-argument buffer proofs now host
the same summaries (`LITERALS`): `verify_function_buffers`, and the data-buffer
proof with typed objects.

* A call named by a compiler runtime the retry summarises binds to its pinned
  entry (`function_address_bindings(..., leaf_runtimes=True)`). The link has
  already run that runtime's identity check.
* Every summarised site carries its numeric record, as above, and the owner
  needs every linked runtime site summarised.
* The frameless proof binds no runtime, so it refuses such an owner and main
  goes on to the buffer proofs.
* Each of these still refuses: a literal word that names a runtime, an object
  addend onto one, and the addressed spellings.

A summary applies only at a BL whose immediate target is the runtime's exact
entry, never at a call reached through a `_call_via_rN` thunk. This holds on
every host. The reports replay under the two function-literal buffer schemas,
`elf-symbol-thumb-function-buffer-calls-v1` and
`elf-symbol-thumb-function-data-buffer-calls-v1`, with the same
`* buffer division runtime` or `* buffer signed remainder` lines. The
function-thunk link profile stays excluded, and the link refusal now names it:

```
signed remainder leaf summary excludes other runtimes and function-thunk profiles
```

`signed_remainder_leaf_profile.LITERALS.enabled = False` restores the exclusion
of function literals, its old text, and the replay of the plain schemas only.

Inside either retry, a summarised site is also the buffer proof's inspected
call (`signed_remainder_leaf_profile.summarised_evidence`). An owner that passes
no local buffer to any callee, a table owner dividing by constants for example,
was refused after the walk had proved it:

```
data-buffer evidence requires an inspected buffer call
stack-buffer evidence requires an inspected buffer call
```

Those gates decide which schema a report gets, and they switch on the checks
keyed on buffer evidence: the exact complete mapped span, the data-buffer
composition for typed objects, DMA fill records and the return-scratch
refusal. They do not prove the walk; the stack-argument proof walks the whole
owner either way. With the summarised site as evidence, every one of those
checks applies. An owner whose only evidence is a summarised site must also
state a stack frame on the stack-buffer schema; a frameless one refuses
(`summarised runtime evidence requires the stack-frame line`), and keeps its
other routes. `signed_remainder_leaf_profile.EVIDENCE.enabled = False`
restores both refusals.

A signed site, `__divsi3` or `__modsi3`, whose divisor is neither a constant
nor beside a signed16 dividend may still carry a third record kind,
`nonzero-not-minus-one-divisor` (`sign_guarded_sites`). It holds when the code
proves the divisor nonzero and not -1 on every path. That excludes division by
zero and `INT_MIN / -1` for every dividend, the domain the other two records
also prove. The proof is a forward must-analysis over the closed CFG with four
register facts: nonzero, `>= 0`, `< 0` and not -1. They come from:

* immediate moves;
* an adjacent `cmp rN, #0` whose conditional branch has it as sole predecessor.
  EQ and NE give nonzero on the unequal edge, and GE, LT, GT and LE give the
  signed facts on each edge. Coincident destinations give nothing;
* `rsbs rD, rN, #0`. A nonzero value stays nonzero, and the negation of a
  negative value is not -1: it is positive, or `INT_MIN` when rN is `INT_MIN`.

`>= 0` implies not -1, and `< 0` implies nonzero. Copies keep the facts. Any
other write, and every call's caller-clobbered registers, drop them, and a join
keeps only the facts every path has. The negation of a value `>= 0` gets no
such fact, since it may be -1. That covers the sign idiom
`d / (d < 0 ? -d : d)` behind `d != 0`, as 0x0802F560 steps a cursor:

```
subs r0, r1, r0; cmp r0, #0; beq out
adds r1, r0, #0; cmp r1, #0; bge 1f; rsbs r1, r1, #0
1: bl __divsi3
```

The divisor there is in 1..0x7FFFFFFF or is `INT_MIN`. The record claims only
that the division is defined. No quotient range follows from it, and nothing
depends on one: the summary returns R0 as an unknown scalar. Nor does it cover
the source's own `-d`, which the kit does not check for signed overflow, as
for any other arithmetic. A site with no record of the three kinds keeps its
refusal unchanged. A report with this record states its sites on the division
lines (`... __divsi3: divisor nonzero and not -1
(nonzero-not-minus-one-divisor) ...`), so the `__modsi3`-only lines keep their
two kinds. `signed_remainder_leaf_profile.SIGN.enabled = False` drops the kind.

#### Divisions in walked callees

A division inside an inspected callee needs no operand record
(`signed_remainder_leaf_profile.CALLEE_SITES`). The record backs a statement
about C, that the source's `/` or `%` is defined. A report makes that statement
about its own function only, never about a callee's source. The stack proof does
not use the record: the leaf contract covers every operand pair, a zero divisor
included, and the summary exports no value, range or alias. No premise is added.

After every run described above has refused, main runs once more in an open mode
when one of these holds:

* the retry refused a callee site for want of a record;
* the plain walk refused a callee's direct `BL` to a pinned runtime entry, and
  the object names none of the addressed spellings. Such an owner need not
  divide itself.

The run conditions are the retry's own (no selector, label or library unit). The
compiler-thunk route, where it applies, runs and refuses first. So an owner
admitted before never reaches the open mode. In it, a callee site that has a
record states it as before. A site without one is stated like this:

```
* buffer division runtime: call 0x08128778 (0x08128708+0x70) __divsi3 in an inspected callee: operands not constrained; the summary covers every operand pair, divisor 0 included; no claim about that callee's source; dead scratch discarded: none
```

A report with such a line carries the summary schema
`thumb-compiler-division-leaf-summary-v2`. A report whose sites all have records
keeps its schema, lines and fingerprint text. A refused run appends
`; division in a walked callee: <reason>` to the earlier refusals.

What stays refused:

* the owner's own site without a record;
* a result used as a buffer index, or a store loop that it bounds;
* a local pointer in R0, R1 or LR at the call, and one in R2, R3 or R12 that some
  return hands back. After a zero divisor every runtime hands back R2 and R12,
  and all but `__modsi3` hand back R3;
* a reviewed stack-index row that names a division's result (`ret(site)`);
* beside a site without a record, a reviewed stack-index row that names any
  call's result, because the callee may hand the division's result on;
* beside a site without a record, a reviewed store bound, on the plain walk and on
  the owner's own table. A bound taken from a result would have to hold for a zero
  divisor. It would also have to hold where the ROM's remainder is wrong:
  `__umodsi3(0xC0000000, 1)` returns 0x40000000, so a nonzero divisor alone does
  not put the remainder below it;
* call thunks beside the owner's own table, when only a callee divides.

`CALLEE_SITES.enabled = False` restores every refusal.

#### A divisor returned by a function that never returns 0

The divisor may be the result of a call, `x / f(y)`. The kit takes a call's
result as an unknown value, so such a division had no record. Some functions end
by turning 0 into 1, and then their own code shows that the division is defined
(`nonzero_return_profile`):

```
cmp r0, #0
bne 1f
movs r0, #1
1: pop {r4, r5, r6}
pop {r1}
bx r1
```

When a division of the matched function has no other record, the kit asks
whether its divisor would be proved if the results of its direct calls were not
0. If so, every callee the answer needs must pass this proof, from its own bytes:

* it is one whole Thumb function of the index, called at its first byte;
* its graph is closed, without a jump table, a far jump or a `swi`;
* its frame proof holds: every path returns to the entry LR with SP and the saved
  registers restored;
* at every return, r0 is not 0 on every path, and the return itself doesn't load
  r0 (`pop {r0, pc}`). Inside the callee a call gives no fact and ends all
  earlier ones, so nothing rests on another function.

In the matched function the fact behaves like the others. A copy keeps it. Any
other write ends it, a widening from `u16` or `u8` too, and so does a later call
unless the value is in r4-r11. A join needs it on every path. The function's own
far jumps and a call of itself give no fact.

The report names the callee and the SHA-256 of its bytes, and a replay proves it
again:

```
* buffer division runtime: call 0x0806A462 (0x08069658+0xE0A) __udivsi3: divisor not 0 on every path (divisor-proved-on-every-path); func_080CBC14 (SHA-256 `73f32f9ebd0c81e2e1c200c7c32d1b0b9cf3413c42e19d5e73fd7883a392dd8d`) never returns 0, by its own code; dead scratch discarded: none
```

Only "not 0" is proved. A signed division still needs its proof that it isn't
`INT_MIN / -1`. No premise is added, and a division with a record never asks.
`nonzero_return_profile.POLICY.enabled = False` turns the rule off.

#### Reviewed reasons for a function's own division

A function's own `/` or `%` needs a record: the divisor is not 0 and, for a
signed runtime, the division is not `INT_MIN / -1`. Sometimes that is a fact
about the game's data and no single function's code shows it. Then a reviewed
reason can stand in for the record (`division_premise_profile`).

A divisor that the code itself keeps from 0 on every path, and from -1 for a
signed runtime, needs no reason. The report states it like this, under the
summary schema `thumb-compiler-division-leaf-summary-v3`:

```
divisor not 0 on every path (divisor-proved-on-every-path)
```

For any other divisor, main runs once more after every run described above has
refused, and only if one of them refused the function's own site for want of a
record. This run is the open mode, plus the function's entry in
`config/division_premises.json`:

```
{
  "0x0809CAF4": {
    "review": "The divisor at 0x0809CBE8 is the word at 0x0200F764. ...",
    "rows": [{"site": "0x0809CBE8", "expression": "R1@0x0809CBE8", "claim": ["not 0", "not INT_MIN / -1"]}],
    "rests_on": [{"function": "0x0809D7E4", "sha256": "...", "what": "the only function that writes 0x0200F764"}]
  }
}
```

* `R1@SITE` is the value r1 holds when the instruction at SITE executes, before
  it has any effect. SITE is always the division call itself.
* `claim` lists what the kit leaves open there, no more and no less. "not 0":
  whenever the call executes, r1 is not 0. "not INT_MIN / -1": whenever it
  executes, r0 is not 0x80000000 or r1 is not 0xFFFFFFFF. A divisor that `ldrb` or
  `ldrh` has just loaded can't be -1.
* `rests_on` lists the ROM the reason was read from, sorted by address: whole
  functions of the index, and `"data": [start, end]` for a table. Data may not
  overlap a function. Each item has its SHA-256 (`tools/reviewed_rows.py` prints
  one). The ROM doesn't change, so a hash catches a wrong address or extent. It
  can't show that a reason is false.
* `review` is the reason. It says what is proved from the ROM and names every
  assumption. The report prints it, so it must be a single line.

Without an entry, main assumes the open claims. If the function would then be
admitted, with identical bytes, the refusal prints the entry to complete.
Otherwise the refusal stays as it was, so nobody writes a reason for a function
that fails elsewhere. With an entry, the report has these lines:

```
* buffer division runtime: call 0x0809CBE8 (0x0809CAF4+0xF4) __divsi3: operands by the reviewed entry; dead scratch discarded: none
* buffer division premise: at 0x0809CBE8 the divisor is not 0 and the division is not INT_MIN / -1: a reviewed reason, not proved by the kit
* buffer division premise: entry 0x0809CAF4 of config/division_premises.json (canonical JSON SHA-256 `c061e994f568aa0704c7a363a0ba9a31e6d2d1fd155e89c6aba5ea4860f0eb69`), resting on 0x08092784 (caller of func_0809D7E4, passes 16), ...
```

The claims say that the C division is defined. The stack proof doesn't use them:
the leaf contract covers every operand pair, divisor 0 included. A divisor that
really can be 0 has no true claim, so that function stays refused.

What refuses:

* an open site without a row, or a row whose claims are not exactly the open
  ones;
* a row for a site that has a record, for a division the walk doesn't reach, or
  for anything that is not a division;
* an item of `rests_on` with another hash, an empty one, one outside the ROM, a
  `function` that the index doesn't have, or `data` that overlaps a function;
* a divisor that the code sets to 0;
* beside such a division, a reviewed store bound, and a reviewed stack-index row
  that names a call's result. A nonzero divisor does not bound the ROM's
  remainder (see "Divisions in walked callees").

An entry covers a function only when that function is the one matched, not when
another walk goes through it. A report binds only its own function's entry, so a
new entry changes no other report. `status.py` lists every entry that its
function's match report does not state. `division_premise_profile.POLICY.enabled
= False` restores every refusal.

#### Call-via thunks beside the retry's owner switch

Inside either retry, an owner whose host walk is the owner switch above may
also call through agbcc's `_call_via_r0` .. `_call_via_r12` thunks
(`owner_switch_thunk_profile`). Before this rule, the owner was refused three
times over: the link's switch clause (`switch evidence excludes object,
callback and runtime-thunk bindings`), the walk's root-switch check (`switch
evidence excludes fixed frames and runtime call thunks`), and the own-span
literal check, which counted the table pointer as a literal naming the owner's
own code.

A thunk call that passes no frame address is an ordinary call through an
external value, as on the plain path (`call-via-exact-target-v1` resolves one
that passes a frame address). Among the values that are certainly not functions
are the owner's own code addresses. The owner switch adds one producer of them
that the plain path cannot have: the dispatch's registers after `mov pc` (the
table base and the case address), whose case uses the owner switch line leaves
unchecked. Other producers are not special to the switch, and the plain path
already admits a thunk through them under the call-via premise: LR after a BL,
the entry or saved LR, an own address built from immediates, and a callee that
stores or returns its LR. So the owner switch arms a proof before its walk. The
walk admits the armed thunk calls and records every call it inspects. After the
walk, the proof runs over the authenticated owner graph. It tracks
code-derived registers (r0-r12, lr), each with its kinds:

* every register the dispatch sequence writes is code-derived at each case
  entry (`table base` for the pointer load, `case address` for the case
  word), and LR is code-derived after every BL (`link register`);
* an instruction that reads a code-derived register makes what it writes
  code-derived, with the kinds it read. One that reads none clears what it
  writes;
* a call clears r0-r3 and r12, and r4-r11 keep their state. A summarised
  division runtime's results keep its operands' kinds;
* a join takes the union, iterated to a fixed point.

It refuses:

* a thunk call whose register may be code-derived (`owner switch thunk register
  may hold a code address of the owner`), or that leaves any code-derived
  register r0-r12 for its unknown target, callee-saved ones included (`owner
  switch thunk call hands a code-derived ... to its target`);
* any code-derived register r0-r12 at a call the walk inspected, since the walk
  models that callee's memory and the callee can read a callee-saved register
  too (`owner switch thunk proof refuses a code-derived ... at the inspected
  call`);
* any store, push or block store that reads a code-derived register as value,
  base or index (`owner switch thunk proof refuses a stored code address`);
* any PC read other than a literal load, `adr` included;
* a table pointer with any PC load other than the dispatch's (`owner switch
  table pointer has a reader other than its dispatch`).

Any other call that holds a code-derived register relies on the
ordinary-call premise. The kit's dead-register proof can close its argument
registers (r0-r3, r12). That proof is `dead_register.prove` from the callee's
entry, then `dead_register.through_calls` while `THROUGH_CALLS` is enabled, and
it shows that every path writes each such register before reading it. A closed
site is named in the rule line with the callee's body hash and every call
through_calls followed. A callee-saved r4-r11 is never closed. Each site with
anything left gets its own premise line, with the call, the callee and each
register's kinds. The premise is stated, not checked: the callee is an ordinary
call, its results are unknown values, its memory effects are not modelled and
it uses callee-saved registers only to save and restore them.

Only a recorded proof exempts the table pointer from the own-span literal
check. The case words never are. The record is bound into the buffer
fingerprint. For 080BA8E4, whose first call receives the case address and the
table base, the lines read:

```
* buffer owner switch thunks: `owner-switch-call-via-provenance-v1` call-via at 0x080BA9AA (r4), 0x080BAA12 (r4): no call-via register, and no register r0-r12 that a thunk target or an inspected callee can see, may hold a dispatch table register or a post-BL link register of the owner, tracked through the owner's registers, and the owner stores none; the table pointer is read only by the dispatch; code-derived arguments proved dead in the callee at 0x080BAAF4 (0x08141520 r1, entry, body c2b406f78415f765), 0x080BAB32 (0x08091AC8 r1, through calls, body 0ef297684ee5b775; followed: BL 0x08091ACE to 0x08022840 (depth 1, 14cb0536da48cf86) writes r1@0x08022842), 0x080BAB40 (0x08091BB0 r1, entry, body 2a8e1f8c40ba9c04)
* buffer owner switch thunks premise: call at 0x080BA940 to 0x08096F7C receives r0 (case address), r1 (table base): an ordinary call: its results are unknown values, its memory effects are not modelled, and it uses callee-saved registers only to save and restore them (premise, not checked)
```

Function literals beside the table stay refused, and so does an owner outside
the retry. `owner_switch_thunk_profile.THUNKS.enabled = False` restores all
three refusals.

#### Several jump tables in one owner switch

An owner switch may have up to eight guarded tables
(`owner_switch_buffer_profile.TABLES`), on the plain proof and in the division
leaf retry. Before this rule such an owner was refused at link time: the link
read every local word as one table (`switch words must describe an adjacent
table and forward local cases`). Now, when the single-table checks refuse,
main's own link and switch evidence (whatever selector the run names) and the
data-buffer replay's link split the words into tables; `selected_switch_layout`
and `call_bindings` stay strict unless a caller passes
`owner_switch_tables=True`, and only those three callers pass it. Each table is
accepted exactly as a lone
table would be, and the split must be unique (a table's guard bytes fix its
word count). The buffer-free switch walks refuse that descriptor (`invalid
switch descriptor`); only the owner switch takes it, re-derived from the ROM.

Each table keeps the single table's proof:
* its layout comes from its own bytes;
* the bound check guards every path into its guard and dispatch;
* its transfer goes to its own words and nowhere else;
* its words and literal pool stay data;
* its pointer is exempt from the typed-literal check only when its own dispatch
  is its only reader.

The call-via proof above seeds every dispatch. The owner's same-owner BLs are
far jumps (below), the bounded-index leaf keeps one table, and an owner with no
buffer call keeps the owner switch frame schema's refusal. A one-table record
is unchanged.
The line has this form, with one entry per table (the pool rule is added for a
table behind its literal pool):

```
* buffer owner switch: `guarded-switch-owner-tables-v1` 0x<owner>: <N> tables (dispatch at 0x<transfer>, bound <bound>, <k> successors, table <hash>; ...); table pointers: each one's only PC load is its own dispatch, case uses of the table registers unchecked; no local BL
```

`owner_switch_buffer_profile.TABLES.enabled = False` restores the link
refusal.

#### agbcc far jumps beside the owner switch

agbcc emits `bl .Ln` to a label of its own function when a branch does not
reach with a Thumb B. The kit's far-jump rule (`far_jump_profile`,
`thumb-same-owner-far-jump-v1`) walks such a pair as a jump on default walks
only, and the owner switch walk is not one, so an owner switch with same-owner
BLs was refused (`owner switch excludes local BL control`) unless every one was
its guard's far default arm. Now, when the far default rule refuses, the owner
switch takes every same-owner BL of its authenticated owner graph as that
rule's far jump (`owner_switch_buffer_profile.FAR_JUMPS`):

* each site is the far-jump rule's candidate: the canonical unconditional pair,
  a target strictly inside the owner, and no call binding;
* each target is an instruction of the owner graph, so never a table, pool or
  pointer word, and no mapped symbol start;
* the walk takes exactly those sites through the far-jump rule's own branch
  (each instruction marked, so every successor rule sees it), and the
  far-jump rule proves that no path from a target reads LR before writing it;
  every return is re-proved from the saved entry LR.

A far default arm and far jumps never mix, and an owner with no buffer call
keeps the owner switch frame schema's refusal. The owner switch line names the
far jumps, and the far-jump rule's own `* far jumps:` line states the edges.
`owner_switch_buffer_profile.FAR_JUMPS.enabled = False` (or the far-jump
rule's own policy) restores the refusal.

#### A call loop without an exit beside the owner switch

A case may wait forever on purpose. Case 68 of `0x0803197C` asks for a soft
reset and then waits for the vertical blank until the reset comes:

```
08034C24  bl    0x08031714
08034C28  ldr   r0, =0x03000ED0
08034C2A  movs  r1, #0xa3
08034C2C  strb  r1, [r0]
08034C2E  movs  r1, #0x5d
08034C30  strb  r1, [r0, #1]
08034C32  bl    0x08003398      ; for (;;) func_08003398();
08034C36  b     0x08034C32
```

`0x080231C0` does the same as a whole function and is matched under
`mixed-return-inert-spin-v1`, which excludes tables and buffer proofs. The owner
switch refused such an owner with `reachable control-flow region has no path to
a verified return`.

No proof of the walk needs that path. The walk's facts go forward from the
entry, so the state at each instruction of the loop holds for every pass, and
every access, call argument, literal and stack rule is checked there as anywhere
else. What a return must show is checked at every return that is reached. The
refusal guards against something else: data taken for code, or a region nobody
meant to be endless. So `owner_switch_endless_loop`
(`guarded-switch-endless-call-loop-v1`) admits one shape. All instructions of
the owner that reach no return, taken together:

* are one run without a gap that starts at a case of the owner's one table: the
  dispatch alone enters it, and only at its first instruction. A case is a word
  the link relocates, so a label the compiler made, never data;
* fall through from each to the next, except the last, a narrow unconditional
  `b` back into the run, to its first instruction or a later one: one cycle
  without an exit (`inert_spin_profile.call_loop`, unchanged);
* call only indexed Thumb functions outside the owner, by a direct BL, and at
  least once in the cycle; a call-via thunk or a compiler runtime refuses;
* write no SP, push and pop nothing, and store nothing in the cycle;

and the owner has at least one verified return. Every other region keeps the
refusal and its text, as do a walked callee, an owner without a table, one with
several and every selector. The region is judged on the owner graph, on the walk's own graph and
on the graph of the numeric hardware words, and all must give the same record.
The record is bound into the buffer fingerprint, and the owner switch line
states it:

```
; endless call loop (guarded-switch-endless-call-loop-v1): the instructions 0x08034C24-0x08034C36 reach no return; a case of the table enters them at the first only, they fall through to 0x08034C36, which branches back to 0x08034C32, with calls at 0x08034C24, 0x08034C32; checked like every other instruction; since none of them returns, what a return must show is not claimed for them
```

The rule adds no premise. It does not claim that the loop's calls return.
`owner_switch_endless_loop.POLICY.enabled = False` restores the refusal.

### Jump tables behind their dispatch's literal pool

agbcc ends a jump-table dispatch with `mov pc, rN`, an unconditional transfer,
so the function's pending literal pool is flushed right there: the words that
earlier blocks load (numbers, RAM and ROM object addresses) sit between the
dispatch and the table-pointer word, which is the pool's last word, and the
table follows it:

```
cmp   r0, #9            ; bound 9: ten entries
bls   dispatch
b     default
dispatch:
lsls  r0, r0, #2
ldr   r1, [pc, #8]      ; the table pointer
adds  r0, r0, r1
ldr   r0, [r0]
mov   pc, r0
.word 0x08394585        ; pool word, loaded earlier by ldr r2, [pc, #...]
.word table             ; table pointer
table: .word case0, ...
```

The refinement looked for the pointer only at a fixed position (no pool, the
five-word pool, or the selector-only one-object and two-constant layouts), so
it left such a dispatch unresolved. The restoring owner then refused with
`complete-owner text reachable instruction count differs`, or with
`structural inventory is not closed` once the index count was right. The
default path refused at the link (`switch requires one exact adjacent
unsigned guard and five-op dispatch`) or in the owner switch above (`owner
switch requires one guarded table without scalar words`).

Where no existing layout finds a table, `interposed_pool_switch` now places it
with the dispatch-identified layout of the `u16-scalars-v2` switch-data
selector (`switch_layout(..., interposed_pool=True)`). That layout finds the
pointer by the dispatch's own PC-relative load, not by its position. It adds no
fact about the table. The table's location (the exact five-op dispatch whose
load reaches the pointer, which is the address of the next word), its extent
(the guard's `cmp` on the dispatch's selector, one of the three canonical
guards, reached only through its guarded predecessors), and every entry (an
even address in the owner after the table, never into the guard, dispatch,
pool, pointer or table bytes) are proved from the bytes as for an adjacent
table. The pool words are data, never code. Every byte from the dispatch's end
to the pointer is reserved, only zero alignment may precede the first word, and
each pool word must be read by a reached PC-relative load (`interposed switch
pool requires every reached word load`). The owner's proof then binds each
word as an ordinary literal: the restoring owner's partition and literal
classes, or the typed-data proof's coverage, where an untyped RAM or ROM
address refuses.

The opt-in is taken by `owner_admission_profile.refine`, the restoring
owner's refinement. About 240 call sites in about 160 tool modules use it:
the owner route itself, and many proofs that read a callee's control-flow
facts from it (callee frames, scratch death, bounded outputs, division
children). Before the rule a callee with such a table had no closed
refinement, so those uses refused or fell back to having no fact. With the
rule they can gain facts but never lose one. Regenerating every report bound
to a changed tool gave no evidence change beyond tool digests and the new
file's entry in the digest tables. The runtime owner's fresh replay takes the
opt-in too, and so do the default path's link layout (`selected_switch_layout`,
only after the fixed layout refused) and the owner switch of the default
typed-data buffer walk. The buffer-free switch walk and the switch-data
selectors keep their own layouts and messages. One table per owner stays the
owner switch's limit, cases stay forward, and a pool word that is a `.text`
relocation, or that no reached load reads, refuses. The refinement descriptor
carries
`"pool_policy": "interposed-pool-word-switch-v1"` and the word count, which
the owner graph replays from the bytes and both fingerprints bind. An owner
switch that uses the rule adds one clause to its line:

```
* buffer owner switch: `guarded-switch-owner-v1` 0x08000200: dispatch at 0x08000216, bound 4, 5 successors, table 0123456789abcdef; table pointer: only PC load is the dispatch, case uses of the table registers unchecked; table behind its 1-word literal pool (interposed-pool-word-switch-v1): every pool word reserved as data, read by a reached PC load and bound as a literal
```

The rule carries no premise. A refinement or link that finds a table today is
unchanged, and `interposed_pool_switch.POLICY.enabled = False` restores every
refusal.

One table found today does change, and only under the opt-in: agbcc's
five-word pool. `match.switch_layout` has a fixed layout for exactly five
words behind a `bls; b` guard, which only the canonical-thunk switch selectors
walk. The owner graph and the owner switch have no replay for it, so an owner
refinement that took it left the owner refused:

```
owner switch requires one guarded table without scalar words
```

Where that fixed layout and this rule place the same table (the same compare,
guard, dispatch, default, pointer, table, bound and entries, with five words
on both sides), the owner refinement takes this rule's descriptor, with the
same per-word proof and the same report clause (`table behind its 5-word
literal pool`). A five-word pool word that no reached load reads still
refuses, and so does a pointer that does not name the next word. Refinements
without the opt-in keep the fixed descriptor, so the selectors that walk it
are unchanged. `interposed_pool_switch.FIVE_WORDS.enabled = False` restores
the fixed descriptor under the opt-in too.

### Function literals with bounded buffer calls

The separate `elf-symbol-thumb-function-buffer-calls-v1` profile composes the
exact named Thumb function-address bindings below with the existing bounded
register/stack buffer version-2 proof. It requires both a reachable function
literal and an actually inspected buffer dependency. The matcher preserves
function-address version 1 when its frameless proof succeeds; otherwise this
composition must succeed in full or verification fails, without a legacy
buffer-only fallback. Fixed frames and multiple direct calls are supported;
switches and indirect-call dependencies remain excluded, and canonical
`_call_via_rN` thunks are admitted only as "Call-via thunks beside function
literals" below says. A caller that also has named object relocations uses the separate
`elf-symbol-thumb-function-data-buffer-calls-v1` schema below instead. No buffer bounds, escape or provenance check is
relaxed, and block transfers and incoming-pointer spills remain unsupported.
With that rule off, every reached direct call in an inspected dependency is
checked against the runtime-thunk exclusion, even if the buffer survives only in
a callee-saved register and no borrowed argument is passed to that call. This restriction is
specific to the combined profile; the legacy buffer profiles are unchanged.

The new report retains both binding and buffer evidence and adds a
domain-separated fingerprint covering the profile versions, source/header
digest, exact function mapping, complete caller bytes, canonical binding
manifest and fingerprint of all complete inspected dependency spans. Replay
reruns both proofs against the selected local ROM, recomputes the dependencies
and checks the captured source, mapping and ROM inputs again before accepting.
Live verification likewise rejects input changes before report/byte emission.
Missing, duplicate, malformed or mixed-profile metadata fails closed. Retained
new-profile fields cannot be relabeled as legacy evidence. Legacy profiles are
unchanged: complete erasure of all new metadata is not authenticated history
and may leave a report independently acceptable under an older proof. This
profile does not claim to prevent that complete-erasure downgrade.

Function literals establish address identity, not callback dispatch, compatible
C function types, callback effects or descriptor lifetime. Uninspected calls
retain the ordinary ABI assumption; inspected buffer effects establish bounded
access and alias flow, not initialized C values or whole-program memory safety.
In particular, a partially initialized descriptor is not fully initialized by
copying its representation. A future callback-word no-clobber proof would
protect only that word: descriptor frames and saved control require separate
byte-range proofs or invalidation of affected facts, with no assumed allocator
or frame separation. Those additional capabilities are not part of this profile.

### Call-via thunks beside function literals

On the default path (no selector, control-flow profile or library unit:
`match.default_call_route`), a function-literal caller may also call agbcc's
canonical `_call_via_rN` thunks (`bx rN; mov r8, r8` at `0x08142244 + 4N`),
in its own body and in the dependencies its buffer walk inspects, on both the
`elf-symbol-thumb-function-buffer-calls-v1` and the
`elf-symbol-thumb-function-data-buffer-calls-v1` proofs. The link binds each
thunk call by its canonical name and checks the thunk's bytes in the ROM (`call
helper does not match its thunk in the ROM`). As on the plain and data-buffer
paths, a thunk caller's code-valued pool words must carry their canonical
function relocations and none may name the caller's own bytes
(`function_thunk.verify_literal_bindings`, `verify_own_span_literals`). A thunk
call is walked as the plain buffer proof walks it, so a call through a thunk
whose target is not known, with a frame address in R0-R3, still refuses
(`non-leaf indirect control flow requires linked CFG verification`). Selector
routes keep the link refusal (`function-address evidence does not support
runtime call thunks`), and `call_via_target_profile.POLICY.enabled = False`
restores it on every route, with the function-buffer proof's own exclusion
(`function-buffer evidence excludes runtime call thunks in inspected
dependencies`).

#### Exact call-via targets

A buffer walk that reaches `bl _call_via_rN` with a frame address in R0-R3
checks the call as a call to rN's function when rN's value is exactly known
(`call-via-exact-target-v1`). It applies only in the default route's plain
and function-literal buffer proofs: exact `BufferCallProof` and
`FunctionBufferCallProof` instances that the default route's constructors and
their replays build with `call_via_targets=True` (`verify_function_buffers`,
`data_buffer_profile.prove`, the plain stack-argument walk on
`match.default_call_route`, and that walk's two replays,
`match_evidence.buffer_report_matches` and `function_thunk_profile.verify_source`,
the latter never for a library unit). An exact proof
any selector route builds keeps the thunk refusal. The types are checked
against the proof's own `match` module (`call_via_target_profile.kit_match`):
`match.py` writes a report as `__main__` and replays it as the imported
`match`, and only those two entries count.

* The walk carries exact call-target facts: a reached PC-relative pool word
  that is an odd unique indexed Thumb ROM entry (not a thunk or a pinned
  runtime, folded through the ROM wait-state mirrors), an `adds rd, rn, #0`
  copy of one, and such a fact in R0-R3 at the call that entered a walked
  callee (both the callee's alias walk and its core walk start with them). A
  fact dies when its register is written, in the caller-clobbered
  registers at every call, and at a join unless every edge brings the same
  value.
* The boot IWRAM image's function table (`0x0836D4B8`, whose words name the
  image's routines) is a fact of its own (`call_via_target_profile.TABLES`): a
  reached PC-relative pool word that is a word-aligned cartridge ROM address
  outside every indexed span, whose ROM word is one of the image's three
  routine entries exactly as the table names them (`IMAGE_ENTRIES`: the clear,
  fill and copy, Thumb, unmirrored) inside the derived image, is a
  `TableAddress` fact, and `ldr rD, [rB, #imm]` with one in rB gives the
  call-target fact of the ROM word at that address when it passes the same
  test. A mirror, an address inside a routine or any other word is no table
  word; in this ROM exactly the table's three words hold those values. Both
  are cartridge ROM bytes at fixed addresses. The table address
  joins, dies, is copied and crosses calls as a call-target fact does, and the
  target loaded through it keeps its crossings, so every call it crossed in
  R4-R11 is checked by the callee-saved walk as below. This resolves image
  calls the strict walk misses: in a function with a switch, and where the
  table address is held across calls. Other tables of function pointers are
  not facts, and neither is a load through a register offset.
* At the thunk, rN's value comes from that fact or from the calling
  function's own exact value at the site (`call_via_target_profile.strict_known`),
  for `_call_via_r0` to `_call_via_r12`. That is a forward walk of the
  function from its entry, joining every path: values come only from
  PC-relative literal words, aligned ROM words loaded from a known address,
  immediates, register copies and immediate or register arithmetic. No
  register value crosses a call or SWI, and a frame word is never a value
  source, so a word whose address a callee was given (directly or through a
  register copy) cannot hand back a stale value. Control flow it cannot
  follow exactly (a branch out of the function, an indirect jump other than
  the `bx lr` and `pop {rN}; bx rN` returns, an undecodable instruction)
  gives no value at any site. The call is checked as a direct call to
  that entry when the entry lies outside the calling function, or, for a value
  that is not such an entry, to the target a registered `call_via_resolvers`
  entry maps it to. The thunk is `bx rN; mov r8, r8` (its bytes are checked),
  so the callee starts in exactly the state a direct `bl` gives it.
* A fact held in R4-R11 across calls is relied on only after the callee-saved
  walk checks each call it crossed with the register it crossed in watched,
  also when it is used from another register after a copy: a walked callee
  must only save and restore it, and a call that walk cannot resolve is
  admitted under its recorded callee-saved premise. The crossed call's
  destination (through a thunk) and its argument values come from the same
  strict values (`Checker.call(..., known=...)`), never from the callee-saved
  walk's `known_at`, so a crossed call through a value reloaded from an
  escaped frame word is premised, not walked at a stale destination.
* Any other value (one read from memory, computed, or held in a register
  without a fact) keeps the refusal.

Each resolution is stated on its own line and bound into the buffer proof
fingerprint; reports without one keep theirs:

    * buffer call-via target: `call-via-exact-target-v1` 0x<site> in 0x<function> _call_via_rN = 0x<value> -> 0x<target> (<kinds>; origins <pool 0x<word>, ...>; crossed <0x<site>->0x<target>:r<n>, ...>)

A crossed call the callee-saved walk cannot check (through an unresolved
pointer, or a SWI) is admitted under a premise stated on this rule's own line,
right after the resolution it serves. The crossings are checked on a checker
of their own, so the value is described as what it is, a call target, and no
crossing premise joins the shared `* callee-saved premise` lines:

    * buffer call-via premise: `call-via-exact-target-v1` 0x<site> in 0x<function> relies on the crossed call at 0x<crossed site> (0x<crossed target>): call at 0x<site> in 0x<function> through _call_via_rN to an unknown address, with R<n> holding the call-via target 0x<value>; unproved premise: code reached through an unresolved function pointer, or outside ROM, uses the value that register holds on entry only to save and restore it

Any other premise that walk would need refuses the resolution.

Replay recomputes the lines and requires them to equal the report's.
`call_via_target_profile.TARGETS.enabled = False` restores the refusal.

#### Exit scratch of a function-literal owner

On a path that returns, agbcc can leave the address of one of the owner's
locals in R2 or R3: the base it used for the local's stores, the argument it
passed, or the value a walked callee left there. The function-literal buffer
proofs refused that at the return (`local stack pointer escapes through a
return register`). At the owner's own normal returns they now drop such an
address, one inside the owner's expired frame (a negative entry-SP offset),
and record it, under the premise the kit already states at other roots,
`thumb-discarded-exit-scratch-v1`: R2/R3 carry no results under the agbcc
Thumb ABI, so the owner's caller never reads them. It is a premise about the
callers and is not checked; every report that uses it states it.

The projection is `RootReturnScratchMixin`'s, unchanged, bound as the owner
switch binds it (`function_literal_exit_scratch_profile`): only an exact
`FunctionBufferCallProof` root walk without a stack-index retry, an owner
switch or the menu list frame, with no local BL and no switch, whose every
normal return ends the walk. The binding is made at the first return that
holds an R2/R3 address, so no other walk changes. R0/R1, every other
register, every non-negative offset, every inspected callee's return and a
walk that kept any join apart (`stack-split-join-v1`, on any register) keep
the refusal. The sites are bound into the buffer proof fingerprint only when
one exists, and the report states them on one line:

    * buffer function-literal exit scratch: `thumb-discarded-exit-scratch-v1` premise, not checked: <contract>; own-frame addresses dropped at the owner's normal returns: `0x<return site> r<register> <entry-SP offset>`, ...; R0/R1 and every callee return keep the escape refusal

Replay recomputes it: a report without it does not replay for an owner that
needs it, and one that states it for an owner that does not is refused.
`function_literal_exit_scratch_profile.POLICY.enabled = False` restores the
refusal.

#### Closure words on the default path

A closure is a struct in the owner's frame holding the address of one of the
owner's locals and a function pointer, handed by address to a list walker that
calls back through both words:

    closure.argument = &found;  closure.callback = func_0809AC88;
    func_080C7CC0(list, func_0809ABE8, &closure);

The default walks keep the owner's store of `&found` as a pointer-bearing slot
and refuse the adapter's load of it (`buffer access overlaps a pointer-bearing
argument slot`). After that refusal, and only then, the same walk runs once
more on the same proof with the exact-word machinery of
`protected-descriptor-word-v1` (its `word_memory`, `prune_words` and lifetime
check, unchanged), as `closure_slot_profile` (`closure-slot-retry-v1`). An
exact aligned word load of a live word yields what the owner stored there: a
frame address, whose later accesses are bounds-checked as every alias's are,
or a call-target fact through which the call-via rule above resolves the
callback (or the boot image's table address fact, through which the walk loads
one). Only the default route's exact-target proofs take the retry (the
five constructors built with `call_via_targets=True`), composed with the
stack-index retry: each runs only after its own trigger.

A value is removed, so a later load of it refuses (a pointer word stays a
pointer-bearing slot, so it is never read as a scalar), by:

* any store overlapping the word, through an exact frame address, by the owner
  or a walked callee; an exact word store gives it the new value, but a walked
  callee only replaces a value with one of the same kind, and never makes a
  new word; a block store refuses;
* a store the walk cannot place, when no frame address is live in a word (while
  one is, see the next paragraph);
* a join where the values differ (two facts of one kind and value, call-target
  or table address, join to the union of their origins and crossings; a fact
  and a plain value, or facts of two kinds, do not);
* a frame change that releases the word; and no frame is allocated after one
  is released, in the owner or any walked callee.

A store the walk cannot place, made while a frame address is live in a word,
keeps every word's value (K6) when it is a plain single STR, STRH or STRB
without writeback whose base, index and value registers are none of SP, PC
and a tracked frame address. This is the standing frame premise
(`untracked-pointer-frame-v1`, above), which the frame proof already relies on
for the saved return address and registers: inside walked code such a base is
not derived from SP (an alias cannot reach an untracked register, R4-R11 frame
addresses a callee inherits are the callee-saved watch's, and a callee's own
frame addresses stay inside its frame), and an address that escaped under a
premise makes the retry refuse (below). Every other such store refuses (a block
store, a frame address as its index or value). The finished retry then calls
`standing_premise.require` for the owner's bytes under the report's root, so a
walk without a root, or whose report would not print the premise line, refuses.

A frame address a walked callee inherits in R4-R11 is the callee-saved watch's,
which cannot read a closure word. So the buffer walk of each call notes how its
own subtree resolved call-via calls, by the chain of call sites below the call,
and that call's callee-saved check walks a call it cannot resolve itself at the
one target every visit there resolved to through a closure word, instead of
premising it; another visit, a second target or a replaced inspection leaves the
premise. A keep is refused while the check premised any call the walk resolved
through a closure word. The report states each call so walked:

    * buffer closure slot: the callee-saved check walked the call at 0x<site> in 0x<function> at its closure-word target 0x<target>

While a word is live every call is walked: the owner's pointer slots are
incoming stack words of every callee, so no call is left unwalked; summaries
refuse calls made with words; the dead-register rule does not replace a call
made with words; an SWI anywhere in a walk refuses. One exception is planned
but not yet live: `closure_slot_profile.summary_result` passes every word
through unchanged for a compiler-runtime summary, and nothing calls it yet. Its
caller (the runtime summary that wires it in) must itself prove that the
runtime has no memory operand and moves SP only below the call's own SP and
back; until then a runtime call made with words refuses like every other
summary. The retry refuses
outright when the callee-saved watch records an escape, a dangling frame
address or a stale reach of frame words, when a reloaded word's owner store
lies on a cycle of the owner's control flow, and when it reloads no word. A
call-target fact loaded from a word keeps the calls the stored fact crossed
before the store, so the call-via rule still checks them, and gains the origin
`slot <store site>`; so does a table address fact. R4-R11 frame addresses at
a call stay the callee-saved watch's, as on every default walk.

The report states the trigger and one line per reloaded word, bound into the
buffer proof fingerprint and recomputed on replay:

    * buffer closure slot: `closure-slot-retry-v1` after `buffer access overlaps a pointer-bearing argument slot`: <summary>
    * buffer closure slot: 0x<owner> sp<offset> = pointer sp<offset> | constant 0x<value>, ...; stored at 0x<site>, ...; reloaded at 0x<site>, ...

A walk in which K6 kept words states it, also bound into the fingerprint, and
its first line carries a summary that says so:

    * buffer closure slot: 0x<owner> keeps every word across the stores the walk cannot place at 0x<site>, ..., under `untracked-pointer-frame-v1` (the frame premise line)

`closure_slot_profile.POLICY.enabled = False` restores the plain refusal;
`closure_slot_profile.UNPLACED.enabled = False` restores K6's refusal of every
store the walk cannot place while a frame address is live in a word.

#### Exit scratch of a frame-buffer owner

The plain stack-argument owner shares that binding and projection: the
default retry's exact `BufferCallProof` walk (`elf-symbol-thumb-frame-buffer-calls-v2`,
and the typed-data buffer proof's plain route), including its stack-index
retry, whose retried proof binds its own root. Each of those walks is wrapped
(`function_exit.walk(..., kind=function_exit.FRAME)`) by match.py's default
retry, by `data_buffer_profile.prove` and by both replays
(`match_evidence.buffer_report_matches` and the thunk-absence replay); no
other plain proof is wrapped, so every other walk keeps its refusal. The
gates are the function-literal owner's (no local BL, no switch, every normal
return ends the walk; R0/R1, other registers, non-negative offsets, callee
returns and split walks keep the refusal). The sites are bound into the
fingerprint under their own payload tag and stated on one line:

    * buffer frame exit scratch: `thumb-discarded-exit-scratch-v1` premise, not checked: <contract>; own-frame addresses dropped at the owner's normal returns: `0x<return site> r<register> <entry-SP offset>`, ...; R0/R1 and every callee return keep the escape refusal

`function_literal_exit_scratch_profile.FRAME_POLICY.enabled = False` restores
the refusal; `tests/test_frame_exit_scratch.py` covers the gates and native
reports on both plain routes.

The frame-buffer owner keeps a join apart (`stack-split-join-v1`) and still
projects: it refuses only a return reached in a state the split keeps apart,
so every projection is made from a merged state. The function-literal owner
still refuses any walk that kept a join apart.

#### R1 of a frame-buffer owner

R1 is a result register (the high word of a 64-bit result), so an own-frame
address left there is not dropped under the ABI premise. The frame-buffer
owner drops it at its normal returns (`frame_result_r1_profile`) only on
evidence from the ROM that no caller reads it:

* no four bytes of the ROM, at any offset, equal the function's address or
  its Thumb address, data tables and code included, and no halfword-aligned
  ROM word equals either one in a mirror of the cartridge ROM (the 16 MiB
  steps 0x09000000-0x0DFFFFFF). So no image copied verbatim from ROM to IWRAM
  or EWRAM holds such a word either, whatever the alignment of the copy, and
  code executing there or in the BIOS cannot reach ROM by a direct branch (a
  Thumb BL reaches 4 MiB, an ARM B or BL 32 MiB);
* no Thumb B or B<cond> outside the function branches to its entry, and no
  ADR forms its address (the Thumb `add rd, pc, #imm`, and ARM ADD/SUB
  immediates with Rn = PC);
* nothing falls into the entry: the mapped function with the greatest start
  below it is Thumb code, ends at or before the entry and has a closed
  control-flow graph, and the bytes from the end of its last reached
  instruction to the entry (a literal pool, dead code, padding, any unmapped
  gap), which its own paths never run but which would run on into the entry,
  are at most 64 and named by nothing (no word, BL, Thumb branch or ADR
  targets one of their halfwords). Without such a function it refuses;
* every Thumb BL in the ROM that targets it lies in a mapped Thumb function,
  decodes as that BL there, and from the next instruction that caller writes
  R1 before any read, call or return on every path (`dead_register.prove`
  with `dead_register.thumb_step`). A self call refuses.

R0 keeps the refusal. A failed check refuses with its reason (`local stack
pointer escapes through a return register (R1: ...)`). What the scan cannot
see is an address formed at run time (including a mirror address assembled
from bytes at an odd offset) and code run from VRAM or OAM, the only other
memory within a direct branch's reach of ROM, so the report states the
residual premise with the evidence, bound into the fingerprint:

    * buffer frame result r1: `frame-result-r1-dead-at-callers-v1` own-frame addresses dropped at the owner's normal returns: `0x<return site> r1 <entry-SP offset>`; no ROM word at any byte offset equals <function> or <function|1> and no halfword-aligned one equals either in a ROM mirror (0x09000000-0x0DFFFFFF), no Thumb branch outside it reaches its entry and no ADR forms its address; nothing falls into it: the mapped function before it, <previous>, has a closed control-flow graph[ and nothing names the <n> bytes from <start> to the entry, which its control-flow graph never reaches]; every direct caller writes R1 before any read, call or return: <BL site> in <caller> (R1 written at <sites>; <n> states), ...; unproved runtime premise: code runs only from the BIOS, ROM, EWRAM and IWRAM, and no code reaches the function, or unmapped bytes before it, through an address formed at run time (by arithmetic, in decompressed data, or as a ROM mirror address assembled from bytes at an odd offset) rather than stored in the ROM, so its direct callers are all its callers

`frame_result_r1_profile.POLICY.enabled = False` restores the refusal;
`tests/test_frame_result_r1.py` covers the scan, the evidence and a native
report.

### Typed named data beside buffer calls

A caller with named data relocations whose stack buffer reaches a callee is
verified by two schemas, one for each matcher path. Neither needs a selector.

* `elf-symbol-thumb-data-buffer-calls-v1`, on the plain direct-call path. When
  the plain proof inspected a buffer call and the function has data relocations,
  the matcher reruns it as one composed proof: the version-2 register and stack
  buffer proof with bounded loop replay (`BufferCallProof`, exactly as
  `elf-symbol-thumb-frame-buffer-calls-v2` runs it, incoming narrow reads and
  the BIOS wrapper summaries included), the typed object literals of `elf-symbol-thumb-data-v1`, and the
  plain path's call rules: direct calls to indexed Thumb functions and the
  canonical `_call_via_rN` thunks, with the thunk literal and own-span checks.
* `elf-symbol-thumb-function-data-buffer-calls-v1`, on the function-literal
  path. When the frameless function-address proof fails and the function has
  data relocations, the matcher tries the function-buffer proof
  (`FunctionBufferCallProof`, version 2 with pointer slots and loop replay)
  with the canonical function literals and the typed object literals, and the
  plain path's BIOS wrapper, copy-helper and jump-table-callee summaries under
  their own checks (`match.py` and the replay pass it the same function index).
  Runtime thunks are bound as on that path without data.

Both require an inspected buffer dependency and an exact complete mapped
caller span. Every typed object word is bound as `elf-symbol-thumb-data-v1`
binds it: an undefined external object with an evidence-backed
`config/data_symbols.json` entry, an `R_ARM_ABS32` relocation occupying a
complete aligned word inside the function, loaded by a reachable PC-relative
instruction, equal to its address plus addend, never inside the caller's own
bytes and never an address reserved for a pinned arithmetic runtime. When the
caller calls a `_call_via_rN` thunk, no object may name an indexed function
entry. All linked bytes are compared with the ROM.

Both also require typed provenance for every reached address-domain literal,
as the complete-owner selectors do: each reached PC-loaded word whose value is
in `[0x02000000,0x09000000)` (RAM, I/O to OAM, ROM), a ROM wait-state mirror
word folded first (see "ROM wait-state mirrors"), must be a typed object or
function literal, and every typed literal must be such a word, spelled at its
canonical address, with three exceptions. An untyped word in `[0x04000000,0x08000000)` that the owner rule
classes as a numeric hardware word (`reached-numeric-hardware-literals-v1`,
see "Fixed hardware addresses as numbers in BIOS fill owners") is a number;
it is computed over the exact complete owner graph, which must agree with the
reached instructions. A second exception is the BIOS scalar control class
(`bios-scalar-control-words-v1`, `data_buffer_profile.bios_controls`). An
untyped address-domain word that is a well-formed CpuSet fill control (bit 24
set and no bit outside the count bits 0-20, bit 24 and bit 26, the bits the
BIOS wrapper summary does not call reserved: in the address domain that is
`0x05000000`-`0x051FFFFF`, inside the hardware window, such as `0x05000080`) is
that control, a number, when each of its loads, taken on its own, is accepted
by one of the BIOS scalar control recognisers
(`bios_cpuset_fill_profile.scalar_control_words`,
`saved_scalar_control_words`: the load reaches the CpuSet call solely as its R2
argument, directly or through R4-R7, on a straight fall-through run, with no
copy in R0, R1 or R3 at any call), and the BIOS wrapper summary recorded each
of those calls at the owner's own call site with exactly that R2. It is
computed over the same exact complete owner graph. Without that graph, at a
CpuSet call the summary did not record (one that receives no local address,
so the summary never sees it), with one load that is not such a control, with
a reserved bit set (an IWRAM, OAM or other value with bit 24 is never taken),
or with `DEFAULT_CONTROLS` off, the word still needs typed provenance and is
refused, also beside a word the class takes in the same function. The words go to the data buffer manifest's
`bios_scalar_control_words` record (schema, each word with its loads and the
calls each reaches, contract), as numeric hardware words go to
`numeric_hardware_words`; there is no separate report line, and replay
re-derives the record and requires it to be equal. A manifest without such a
word has no such key, so no other report changes. A word none of whose loads
is such a control (one only stored as a number, say, or reaching R2 any other
way) is recorded as a numeric hardware word, a label only, as in BIOS fill
owners. A third exception is the value of the owner's own BIOS fills
(`bios-fill-value-words-v1`, `bios_fill_value_words.classify`): the SDK's fill
stores its value in a frame word and hands that word to CpuSet or CpuFastSet,
and a value such as 0x080D791C's `0x03FF03FF` (two halfwords of a tile fill)
lies in the IWRAM window. An untyped word is such a number when, over the same
exact complete owner graph:
- it is an IWRAM mirror address, in `[0x03008000,0x03FFFF00)`: above the 32 KB
  of IWRAM and below the window's last 256 bytes, through which code names the
  interrupt vector. A canonical RAM or ROM address keeps its refusal, whatever
  is done with it;
- each of its loads is read by one instruction only, an `sp`-relative word
  store, and its register is written again before the next call on the straight
  line from the load, through unconditional branches; that call is the owner's
  own fill, recorded by the BIOS wrapper summary with bit 24 of R2 set and the
  stored word as its source;
- nothing else reads the frame word: no `sp`-relative load and no `pop`, and
  every frame address the owner forms goes, unread and unchanged, into R0 of
  such a fill from that word.

So an owner that hands any local to another callee gets no such word. A callee
is taken, as elsewhere, to read no stack argument its caller did not pass. The
words go to the manifest's `bios_fill_value_words` record (schema, each word
with its loads, stores, frame words and calls, contract), which replay
recomputes; the rule adds no premise, and `POLICY.enabled = False` restores the
refusal. Any other untyped reached IWRAM, EWRAM or ROM literal-pool word is
refused, so such a number cannot reach a buffer callee as an untracked
pointer. The rule covers literal-pool words only: an address materialised from immediates (`movs` then `lsls`) is not a
pool word and is not covered, as on the data-free buffer schemas, which have no
coverage rule.

A typed object literal is an absolute address loaded from a relocated word. It
never becomes a tracked stack alias, since aliases come only from SP
arithmetic, so the bounds, alignment, saved-slot, pointer-slot and escape
checks treat it as they treat a pointer parameter, under the existing
returning-ABI premise. That named objects do not overlap any live stack is a
premise, not a check (kit `#196`); it is stated in the report. No buffer rule
is relaxed.

The report keeps the generic buffer lines (`* buffer calls:`,
`* buffer proof SHA-256:`, one `* buffer loop replay:` line per replayed
callee, and the five `* buffer BIOS` lines when a BIOS wrapper was summarised),
the mapping and data-map digests, and adds
`* data buffer calls:` (the summary and the premise),
`* data buffer manifest:` (calls, typed object and function bindings and, when
present, the `numeric_hardware_words` record) and
`* data buffer proof SHA-256:` (a domain-separated digest of the schema, the
version-2 buffer schema, the address, the bytes, the manifest, the source
digest, both maps and the buffer proof fingerprint). On the plain path the
composed walk also applies the immediate DMA fill rule ("Immediate DMA fills
from a local unit"), and its `* DMA fill` lines join the report. Report replay
requires exactly these fields and no
other `* ` field, recompiles and relinks the captured source, reruns the
composed proof against the selected ROM, and requires the recomputed manifest,
fingerprints, replay lines, DMA fill lines and stack-frame line, a plausible
source and unchanged inputs. Library-unit toolchains do not admit these schemas.
`tests/test_data_buffer_calls.py` covers both paths.

### Engine cutpoint diagnostics

`python tools/engine_cutpoints.py --root PATH_TO_GAME` recomputes two real-ROM
descriptor-copy contexts and the allocator-entry prefixes for sizes40/84.
Results state exact entry premises, exit registers/flags, ordered memory events,
byte definedness/alias fragments, open frames and complete input identities.

These are conditional diagnostics, not MATCH reports or replay inputs. The
copy stops before the callback reload; the kill prefix stops with two frames
still open, before the allocator's first nested call. No allocator return,
freshness, runtime-image identity, preceding descriptor preservation, callback
effect or C type/lifetime property is inferred. Missing premises, unsupported
instructions or exhausted finite budgets fail closed. Results are recomputed;
there is no cache, serialized certificate parser or live-verifier consumer.

The incoming-r3 check ends only after a completed overwrite establishes an
independent value. A retained descriptor value or fragment keeps that check
active; an unknown overwrite fails closed. The narrow supported provenance
case is the inspected, numerically separated SP-relative workspace address.
This does not establish destruction of the separate retained r9 alias.

### Conditional local-buffer interfaces

Issue #73's two interfaces have separate opt-in owner profiles:

```sh
python tools/match.py --root ../fftadecomp 08006970 --owner-runtime-profile conditional-scheduler-descriptor-calls-v1
python tools/match.py --root ../fftadecomp 0809A77C --owner-runtime-profile conditional-local-state-iterator-v1
```

The scheduler profile checks a complete 28-byte local descriptor, exact indexed
scheduler bodies, typed callback literals, and the canonical dependency thunks.
The state profile checks the complete four-byte state/initialized visitor caller,
actual size argument, iterator, adapter, state callback, and canonical thunks.
Its one variable root halfword is the owner-list load `ldr r0, [r4, #imm5*4]`:
any aligned word offset from R4 into R0 is accepted, every other code byte is
fixed, and the report binds the offset as `owner_list_load` (0x18 for
`0809A77C`, 0x14 for `0809A740`).
The `conditional-flagged-local-state-iterator-v1` selector checks three 72-byte
wrappers. Each keeps the address of the four-byte state in R4 across the
initializer, ORs a flag into `state[1]`, passes the updated state through the
same visitor, and returns `state[0]`. The pinned callback `08098BB0` tests bit
0 before `080C8260` and bit 1 before `080C84C0`. The observed owner-list offset
and mask pairs are `(0x14, 1)`, `(0x18, 1)`, and `(0x18, 2)`. The report binds
the load, update, store, mask and register. R4 must name the very same private
state as R0 at initialization and the descriptor's first pointer at iteration.
The scope and nonretention premises apply to this ambient copy as well. The
original 60-byte selector continues to require its original call interface.

These profiles retain exact ELF relocation, full-symbol ROM comparison, plausibility,
source/index binding and report replay. Default buffer rules remain unchanged.

These are **conditional effect contracts**. Reports list their assumptions:
compatible returning calls, protected-frame preservation, bounded local effects,
and no retained or returned local pointers. Scheduler copying exposes both the
copy in R1 and the original pointer in R9; it does not establish nonescape.
Likewise, `n = 4` alone does not establish the installed callback's write bound
or initialization behavior. Allocator/installed callback effects, physical
permissions and termination remain unproved. Select these profiles only under
the stated contracts; they are not an unconditional memory-safety theorem.

A guarded descriptor caller can instead select
`conditional-scheduler-guarded-descriptor-calls-v1`. It permits exactly one
scheduler call preceded by read-only predicate calls, with no calls after the
scheduler on any CFG path. Every predicate's complete indexed Thumb body and
nested calls are checked, with at most eight helpers of 512 bytes each and no
CFG or call cycles. A closed instruction set excludes stores except private
PUSH saves, indirect calls, runtime calls and stack-address materialization.
The frame proof requires restored SP, R4–R11 and the original return address.
No live local-register alias or pointer word may enter a predicate call.
The report retains the scheduler premises above and separately states that
predicate reads require live, defined ordinary memory and valid, nonoverlapping
stack saves. Actual readability and predicate values are not established.
The descriptor and payload profiles keep their existing single-call limit.

Two mutually exclusive calls through `func_08121B8C` have a separate
`conditional-scheduler-entry-branch-descriptor-calls-v1` selector. It accepts
exactly two static calls to that pinned wrapper and no other calls. Acyclic
all-path propagation rejects any call reached after a wrapper return, proving
at most one invocation per path. Both sites retain the existing entry profile's
aligned 28-byte private descriptor, alias, complete dependency and frame/return
checks. Reports retain the same conditional scheduler, parent, callback and
nonretention premises; actual callback effects and termination remain unproved.
The single-entry selector still requires exactly one static call.

Phase branches with ordinary calls have a separate
`conditional-scheduler-branch-descriptor-calls-v1` profile. It authenticates the
complete caller CFG and ordinary indexed helper bodies, allowing at most two
static scheduler sites, eight call sites total and four ordinary helper targets.
Acyclic all-path propagation proves at most one scheduler invocation per root
path and rejects every call reachable after a scheduler return. Each scheduler
site retains the exact 28-byte private descriptor checks. Every ordinary call
must have no tracked local aliases in any register, pointer words or word facts.
Those ordinary calls retain the existing returning ARM ABI summary: body
identity does not establish their memory effects or nested execution. Reports
keep that conditional boundary separate from the read-only predicate proof.
Existing single-call, predicate and payload profiles keep their own guards.

`conditional-scheduler-eight-target-branches-v1` is a separate bounded option
for phase controllers with up to eight ordinary helper targets and twelve call
sites. It preserves the acyclic all-path check, two static scheduler-site limit,
at most one scheduler execution per path, and prohibition on calls after the
scheduler. Every helper has a complete authenticated indexed body, and every
ordinary call still excludes all local aliases, pointer words and word facts.
The larger inventory does not prove callee effects or nested execution. The
original branch selector retains its four-target and eight-site limits.

`conditional-scheduler-three-per-path-calls-v1` keeps the acyclic all-path
walk but counts scheduler invocations: at most four static scheduler sites and
three invocations on any path, with ordinary calls admitted after a scheduler
return. Every ordinary call still excludes all local aliases, pointer words and
word facts. `conditional-scheduler-sequential-leaf-output-calls-v1` and
`conditional-scheduler-sequential-killed-alias-calls-v1` use the same phase
rule with their own ordinary-call rules. All three allow 32 ordinary targets
and 48 call sites. Both numbers are cost bounds, not proof obligations: the
walk visits each site once and bounds invocations per path by itself, each
distinct target body is authenticated once, and the owner replay checks every
call site on its own, so the work grows linearly with the number of sites.
The call-site bound was 40. It was raised to 48 (kit `#203`) because `080F6060`
(44 call sites) was refused on that bound alone; the scan in that pull request
found one more function that 48 covers, `080F6520` (43). The bound limits the
cost of the whole-owner proof and is not part of the frame argument:
`conditional-scheduler-call-site-summaries-v1` applies the 28-byte descriptor
contract at each site with no bound on the number of call sites, and verifies
`080EFD50` with 50.

`conditional-scheduler-following-call-v1` permits ordinary calls after exactly
one scheduler site in an acyclic caller, with the original four-target and
eight-site limits. Each following call undergoes the same complete alias/frame
checks; a second scheduler invocation, tracked local alias, pointer word or word
fact refuses. This option is separate from the eight-target profile. Both keep
physical access, protected-frame preservation, synchronous lifetime,
allocation separation, callback effects and termination as explicit conditions.

`conditional-scheduler-entry-descriptor-calls-v1` admits the same single
28-byte descriptor call through one of two other entries in a closed table,
never `func_08005B6C`. `func_08121B8C` (44 bytes, pinned SHA-256) takes the
descriptor in R2 and forwards it with its pool manager to `func_08005954`. A
direct `func_08005954` call takes the descriptor in R3 and the parent in the
caller's outgoing word at SP. That word must be private and hold no tracked
local pointer, and the descriptor must lie wholly above it. The manager in R0
must come from one straight-line `ldr r0,[pc,#k]; ldr r0,[r0]` pair, and the
literal must carry exactly one typed named-data relocation with addend 0.
The descriptor must be word-aligned for either entry, because the scheduler
copies it with LDM. Every other outgoing alias or pointer word is refused. The
report records the entry, its pinned bodies, the manager literal and the
outgoing word. Its premises are those of the descriptor profile plus a valid
manager word separate from the caller frame, a parent that is NULL or a valid
scheduler node addressing no caller stack word (the scheduler stores through
it), and, for direct calls, the scheduler reading the parent only through the
outgoing word. Existing scheduler selectors retain their
`func_08005B6C`-only guards.

The menu constructor at `080253B0` uses
`--owner-runtime-profile conditional-menu-palette-scheduler-v1`. For mode 17
it passes a 28-byte descriptor to the scheduler without initializing any field.
For other modes it stores `mode - 1` at descriptor offset 20 and copies two
palette bytes into `030039F8`. The verifier checks both indexed ROM palettes,
the CpuSet installer and the exact accesses of its installed copy entry.
In both cases the scheduler copies seven words and overwrites the phase halfword
with zero. Callback `08028FF4` reads that phase and initializes six ordering
bytes. Callback `08028DE0` also reads the argument halfword and writes its low
byte, the task and its parent into the fresh payload. The remaining descriptor
bytes stay opaque. This result covers synchronous creation under the installed
image, valid manager, parent, allocation and separate-storage premises.

The constructor at `080D376C` first clears a 28-byte descriptor and passes
it to the same direct scheduler entry. Use
`--owner-runtime-profile conditional-scheduler-zero-descriptor-v1` for
this caller. Its first call loads the Thumb target from the ROM word at
`0836D4B8`. The installer passes 88 halfwords from `08A38A2C` to
`03005E78` through CpuSet. Under the premise that the image remains
installed and executable, its aligned path executes 43 instructions, writes
seven zero words within the descriptor and restores its saved return address.
The caller replaces the resulting one-past pointer in R2 before reading it.
The second call passes the same descriptor in R3, a zero parent word on the
stack, callback `080D3208`, and allocation size `0xB28`. The scheduler's
return, nonretention and frame-isolation premises still apply. The saved
report checks the original ELF bindings, image, both accesses to the local,
and the complete 64-byte owner. Run `tests/test_scheduler_zero_descriptor.py`
with `FFTA_SCHEDULER_ZERO_ROOT` set to the indexed game checkout for the
USA ROM tests.

The 248-byte event dispatcher at `080DE524` uses
`--owner-runtime-profile conditional-scheduler-event-definition-v1`.
Its private frame contains a two-byte dispatch duration, a 28-byte request,
a 16-byte definition and five spilled arguments. Only request offset four
contains a borrowed pointer. The scheduler copies the request and sets its
phase halfword to zero. On every list path that reaches the copy, the state
address in R2 is the fresh allocation plus 24. Callback `080DDA94` copies
seven fields into the state and optionally clears one external result byte.
The two bytes of definition padding are never read. Physical separation,
the allocator, the installed zero helper, and termination retain the
scheduler's ordinary premises. Run `tests/test_scheduler_event_definition.py`
with `FFTA_EVENT_DEFINITION_ROOT` set to the indexed checkout for native
replay and mutation tests.

The scene callbacks at `08118A08`, `08118AC0` and `08118B94` use
`--owner-runtime-profile conditional-scene-mode6-position-v1`. Each fills
two RAM ranges with BIOS CpuSet and passes a four-byte position to the script
helper at `080E03F8` through its fifth argument. The verifier checks both
halfword fill sources. Its helper interpreter follows switch case 6 and
reads two signed halfwords from the position. The geometry predicate consumes
the resulting coordinates. Either predicate outcome reaches the direct scheduler,
with delay 0 or 20, a separate 28-byte descriptor and callback `080DFF04`.
Its phase-zero path copies a delay halfword, count byte and script data pointer
to the payload. The report records the selected instructions, real ELF bindings,
and the physical-isolation, allocator, BIOS and ordinary-return premises.
Run `tests/test_scene_script_position.py` with `FFTA_SCENE_SCRIPT_ROOT` set to
an indexed game checkout containing the saved `08118A08` report.

The movement query at `080989AC` uses
`--owner-runtime-profile conditional-movement-path-prefix-v1`. It rejects an
unreachable or occupied destination, reconstructs the movement path into the
caller's buffer, and scans its four-byte steps backward for an eligible empty
or self-occupied tile. Two action-state callers supply 128 bytes. The provider
requires an initialized grid with a terminating path of up to 24 steps, which
fits the 96-byte IWRAM scratch area. The verifier replays the original tile
callback and checks the installed copy image for each supported byte count.
Set `FFTA_MOVEMENT_PATH_ROOT` to a USA checkout containing the C source to run
`tests/test_movement_path_prefix.py`.

The tile query at `08099FB0` uses
`--owner-runtime-profile conditional-movement-tile-stop-v1`. It divides
movement by ten, checks whether the actor can reach the tile, then walks the
object list. An empty tile or one already occupied by the actor is accepted.
The report checks the callback address against the ROM and the field offsets
against the shared C declarations. Run `tests/test_movement_tile_stop.py`
with `FFTA_MOVEMENT_TILE_ROOT` pointing to the recovered game checkout.

The movement overlay at `08098A88` uses
`--owner-runtime-profile conditional-movement-overlay-v1`. It gates setup
and scanning on grid and display readiness. Its second phase checks all 256
tiles, queries occupants of reachable tiles, and marks empty destinations.
The profile verifies the two unsigned divisions by ten, the tile callback
literal, the twelve-byte local query, and the boot-installed display clear.
The renderer and its buffers must be initialized. Set `FFTA_MOVEMENT_OVERLAY_ROOT`
to an indexed USA checkout with this source to run `tests/test_movement_overlay.py`.

The menu routine at `08027528` uses
`--owner-runtime-profile conditional-unit-entry-output-array-v1`. The producer at
`0809F78C` treats the low 16 count bits as signed. For a positive count it writes
one four-byte entry per iteration. The menu passes an 80-byte stack array and a
count of 20, then dereferences the first word of each returned entry. A separate
caller at `08099A70` supplies an 80-byte heap buffer to the same producer.

The report follows the output cursor through allocator wrappers, private save slots,
and the two word outputs of the heap search. On a normal return, the menu consumes
the same 20 words that the producer initialized. The selected indices must be in
0 through 12 for the observed accesses to stay inside the temporary allocation.
Valid external heap objects, entries that survive the free, and a writable menu
destination remain runtime conditions. Set `FFTA_UNIT_OUTPUT_ROOT` to the indexed
USA game checkout to run `tests/test_unit_entry_output.py`.

The name-entry routine at `0812A878` uses
`--owner-runtime-profile bounded-buffer-conditional-thunks-v1`. It clears a
20-byte local buffer, copies the name starting at the first non-space glyph,
removes trailing spaces and empty cells, then copies ten halfwords to the
destination. The verifier follows the boot-installed clear routine and
checks the length and address range of each BIOS copy. The caller provides
an aligned 20-byte destination. Set `FFTA_NAME_ENTRY_ROOT` to run
`tests/test_name_entry_copy.py`.

The decimal formatter at `080142DC` uses
`--owner-runtime-profile bounded-buffer-datafree-caller-v1`. The game formats
a 16-bit number into six characters and converts them to two-byte glyphs.
Its aligned length routine reads two words, including one byte beyond the
terminator whose value does not affect the result. The caller supplies room
for two bytes per output column and the terminator. Set
`FFTA_DECIMAL_FIELD_ROOT` to run `tests/test_decimal_field.py`.

The 176-byte equipment attribute routine at `0812F5E0` uses
`--owner-runtime-profile conditional-unit-equipment-attribute-v1`. Its caller
must supply a stable, live five-slot loadout with at most two qualifying items.
A nonzero item qualifies when ROM field 6 is 1 or 2 and field 3 differs from 20.
Under this condition, the original collector, sorter and consumer stay within
the two local halfwords. Attribute 10 skips selected items and begins with a
supplied item value or the unit default. Attribute 12 adds every equipped item.
The unit status bit can return zero before any collection.

The verifier checks the installed equipment-copy routine and the initial
loadouts of 42 actor definitions in scene groups 1, 2, 4, 23 and 37. Runtime
edits and the second battle caller retain the same loadout precondition.
Set `FFTA_EQUIPMENT_ATTRIBUTE_ROOT` to an indexed USA game checkout with
the saved report to run `tests/test_unit_equipment_attribute.py`.

The same equipment profile verifies the four original calls and the complete
206-byte battle evaluator at `080BDECC`. The eligibility test collects into
its own two-halfword frame. The evaluator collects a fresh selection at
SP+8, supplies item zero for an empty result and uses only the first item
for action zero. Its other two stack words hold outgoing scalar arguments.
The subtotal and signed adjustment follow the original halfword arithmetic.
All actors inspected by the battle helpers must meet the loadout condition.

Set `FFTA_BATTLE_ACTION_ROOT` to the indexed USA checkout with the saved
report to run `tests/test_battle_action_value.py`. Both original AI callers
execute on map 0, loaded from its three original ROM resources. They observe
the actor initialization, range output, item arguments and returned score.

The 130-byte position-dependent chance calculation at `0812C8DC` takes the
first selected item and the signed coordinates of both units. If the
evaluator returns a nonzero result and the target's flag is set, it returns
100. The verifier checks all 12 direct calls in ten indexed functions. Each
call retains the same two-item precondition after changes to a unit's
equipment. Set `FFTA_POSITIONED_CHANCE_ROOT` to run
`tests/test_positioned_equipment_chance.py`.

The selection-list routine at `0813569C` evaluates entries in order and
returns the first matching index plus one, or zero if none qualify. It
passes the first selected item to the effect evaluator. Its two-item stack
buffer has the same live-loadout requirement. The verifier checks both data
addresses and all eight arguments to the entry predicate. Set
`FFTA_EQUIPMENT_SELECTION_ROOT` to run `tests/test_equipment_selection_list.py`.

The equipment profile also covers the 192-byte eligibility predicate at
`080C48A4`. Its signed halfword temporary receives the collector count
before the action paths assign the Boolean result. Returning that value as
an unsigned byte reproduces both shifts in the original common return.
The verifier checks all ten calls, the action-state pointer, the frame's two
equipment halfwords and the loop over three action variants. It retains the
same five-slot equipment precondition for all three direct callers.

The ROM test runs original actions which succeed on the first, second and
third variant, and others that exhaust all three. It observes the selected
index, target, output halfwords and byte result on initialized scene actors.
Set `FFTA_BATTLE_ELIGIBILITY_ROOT` to the indexed checkout with its saved
report to run `tests/test_battle_eligibility.py`.

Issue #81's single local result word passed to an indexed callee has its own
opt-in profile:

```sh
python tools/match.py --root ../fftadecomp 08080EB8 --owner-runtime-profile conditional-local-output-word-call-v1
```

It requires exactly one actual call, to the indexed output callee
`func_080799C0` with a pinned body size and SHA-256, whose only caller-frame
pointer is R2 naming the frame's single local word, with no other local
register (including callee-saved copies) or pointer-word aliases. The callee's
stores are not alias-analysed; ROM inspection shows two 16-bit stores at R2+0
(0x0807A046, 0x0807A05C). The report states the premises: the callee writes at
most that four-byte word, accesses no other private or saved word, returns
compatibly and retains no local pointer.

Issue #82's scheduler callers pass a descriptor whose second word points at a
separate local parameter block. They have a sibling opt-in profile:

```sh
python tools/match.py --root ../fftadecomp 080DF9AC --owner-runtime-profile conditional-scheduler-descriptor-payload-calls-v1
```

It keeps every scheduler check above and admits exactly one local pointer word:
descriptor+4, addressing the payload. The private frame must hold exactly the
descriptor and one adjacent nonempty payload, in either order. The observation
records `payload_offset` and `payload_frame_bytes` with
`payload_extent: remaining-private-frame`: the extent is an upper bound equal to
the rest of the private frame, not the payload type's size, and every byte of it
is checked as private. Payload initialization is not checked. Any other pointer word, payload placement,
extra argument alias or interleaved saved word is refused, and the descriptor
profile still refuses these callers. The pinned scheduler body copies the
descriptor into its own frame, not the allocation, before one synchronous
phase-0 callback call. The callback's payload read bound, the payload's
initialization (padding is representation only) and the callback not retaining
the payload pointer are listed premises, not proofs.
Callee-saved register aliases to the descriptor or payload are admitted and
recorded, as in the descriptor profile; the read-through-descriptor+4 premise
covers them.

For the interface whose payload pointer is descriptor+8, select
`conditional-scheduler-descriptor-payload8-calls-v1`. It requires exactly one
pointer word at +8 and the same two adjacent private objects and bounded
payload extent. Its report records `payload_pointer_word_offset: 8` and applies
the explicit read-through-payload and synchronous nonretention premises to that
field. The existing payload profile still accepts only +4; neither profile
permits a second pointer word or infers callback effects, initialization or
allocation separation from the field offset.

`conditional-scheduler-two-payload-calls-v1` admits one authenticated scheduler
call with two local pointer words at descriptor offsets +4 and +8. The complete
28-byte descriptor and two distinct, nonempty aligned payload intervals must
partition a contiguous private frame of at most 256 bytes. Pointer provenance,
all private bounds, protected saved words and preserved-register aliases remain
checked; other outgoing aliases or pointer words refuse. Recorded payload bounds
are frame upper bounds, not type sizes or initialization facts. Physical access,
allocator separation, callback read bounds, lifetime and nonretention remain
explicit conditions. Unknown bitfield representation bytes are not promoted to
initialized values. Existing single-payload profiles retain their guards.

`conditional-scheduler-halfword-output-payload-v1` composes the complete indexed
`0801E6F0` two-halfword output leaf with one later scheduler call. The bounded
private frame contains a leading payload, a 28-byte descriptor and a trailing
four-byte output pair. The descriptor+4 pointer addresses only the leading
payload; the output pair is excluded from that extent. The proof authenticates
the leaf's complete body, named loads and ordered formal stores, rejects writes
outside those private halfwords, and retains actual returned aliases such as R1.
Every observed alias state at the scheduler is recorded. Named source halfwords
remain conditionally readable with unknown values. Payload initialization,
physical access, allocation separation, callback read bounds and synchronous
nonretention remain explicit premises. Existing selectors retain their guards.

### Typed-literal two-word callback closures

`conditional-two-word-callback-closure-v1` admits only the 28-byte caller whose
closure callback word comes from a parameter. Callers of a listed callback
iterator that store a **function literal** in that word have a separate opt-in
selector:

```sh
python tools/match.py --root ../fftadecomp 08099CDC --owner-runtime-profile conditional-two-word-literal-callback-closure-v1
```

Seven exact root forms are accepted. Only the aligned owner word load, the
BLs and the two typed literals (callback, then adapter) may vary.
Descriptor word zero is the constant zero (36 bytes), the entry R0 value
(40 bytes), the u8 narrowing of entry R1 (`entry-byte`, 40 bytes with a zero
alignment halfword), the owner word that is also the iterator's list argument
(`owner-word-trailing-call`, 44 bytes, saves R4), the address of a private
two-word state initialized to zero and entry R1 (44 bytes, returns state word
zero) or to entry R1 and entry R2 (`entry-state`, 40 bytes, returns nothing),
or the address of a private flag byte initialized to zero (`local-byte-flag`,
56 bytes). The flag root reads the byte back after the iterator and returns 1
if it is nonzero, else 0; its literal pool sits between that branch and the
`movs r0,#1` arm, so its template spans the whole function with the pool
masked. The owner-word form then reloads the owner word
through the same pinned halfword and makes one ordinary typed call on it. That
callee is opaque, but R2 still holds the descriptor address when the list
iterator returns on an empty list. So the callee is decoded as ARMv4T Thumb
(the `callee_preservation_profile` decoder) along its single entry path, and it
must overwrite R2 before any R2 read, call, return or conditional branch. Its
entry SP is the descriptor address, so SP moves are limited to PUSH and
SUB/ADD SP,#imm. An overwrite derived from SP (directly, through a register,
through an SP-based load, or through a load after an SP value was stored) is
admitted only as MOV/ADD R2,SP[,#k] strictly below entry SP. The report records
the overwriting site under `trailing_call` and `live_aliases_to_trailing_callee`. Bindings must be exactly the root's calls and the
two function literals in pool order, with no data or switches. The iterator, adapter, getter and canonical thunks are
checked as follows. The 28-byte profile's contract is unchanged.

The iterator call must reach one entry of a closed table, `ITERATORS`. Each
entry pins the complete body by size, refined count and SHA-256, and the
structure is re-derived from the bytes. R1 (adapter) and R2 (descriptor) are
copied into callee-saved registers that nothing else writes. The only call goes
through the adapter register's canonical thunk, with R0 = current node and
R1 = descriptor. The body has no stores, and it reads exactly the entry's words
from the list object and the current node. The report records the iterator
address, kind, registers, reads and thunk.

| iterator | walk | reads | adapter thunk |
| --- | --- | --- | --- |
| `080C7CC0` | singly linked list | list+4, node+8 | `_call_via_r6` |
| `080C7D18` | parent-linked binary tree, in order, node+12 first | list+8, node+8/+12/+16 | `_call_via_r7` |
| `080C7D70` | same tree, node+16 first | list+8, node+8/+12/+16 | `_call_via_r7` |

All three are read-only and call the adapter at most once per nonnull node
reached, in walk order, with that node and the original descriptor. An adapter
result of zero stops the walk. No iteration bound is assumed; termination is
unproved. The SHA-256 pin is the admission gate. The structural checks run
over the complete instruction graph and derive the recorded facts, including
whether entry R2 still holds the descriptor on the empty-input return. The two
tree walks are the same bodies that `tools/tree_two_word_callback_closure_profile.py`
(`conditional-two-word-tree-callback-closure-v1`) admits by template for
parameter-callback roots. This profile pins them independently for
typed-literal roots, and the overlap is intentional.

There are two kinds of adapter.

* A 22-byte scalar adapter must pass `two-word-scalar-callback-adapter-inventory-v1`
  unchanged.
* A **framed two-output adapter** must be an entry of the closed table
  `FRAMED_ADAPTERS`. This extends the adapter rules. Today the only entry is
  `0809AC00` with getter `080C7B78`.

Both the framed adapter and its getter are pinned byte for byte. They must
also pass the existing `tools/two_output_callback_adapter_inventory.py`
(`two-output-local-scalar-callback-adapter-inventory-v1`), whose manifest is
embedded as `inventory`. Their effect is interpreted as well. The interpreter
refuses any frame address left in R0-R3 or R12 at the callback or at the
return, and it records the register that held the descriptor. The adapter reserves an eight-byte private local area
and passes its two word addresses to the getter. The getter stores node word 4
and node word 0 there, and writes nothing else. The adapter then passes the
first local word and descriptor word zero to the descriptor word-four target
through `_call_via_r2`, and returns that target's R0. The report states its
premises:

* the node is nonnull with readable words 0 and 4;
* the local area is a valid private frame, and the out-pointers stay inside it;
* the getter and the target use the returning ABI.

In the opaque forms no private address is passed to the callback as
an argument. Its
identity is pinned, but its effects stay opaque under the same compatible
returning ABI and noninterference premises as the 28-byte profile. In the
two state forms and the flag form the callback receives a private-frame
address, so it must be a pinned callback paired with that one root form, and
its effects are interpreted.

* **State callbacks** (`STATE_CALLBACKS`) are complete straight-line leaves
  pinned byte for byte. The interpreter derives the effect and compares it
  with the pinned one. `0809AC20` (private-state form) reads and writes only
  the two state words, increments word zero, and stores the getter word
  through the word-four cursor before advancing it by four; the root's
  read-back of state word zero is reported as zero plus one per returning
  callback, modulo 2^32. `0809ACA4` (`entry-state`) reads the two state words
  without writing them and replaces the getter object's word at +0x30 with
  `(word & ~state[0]) | state[4]`.
* **Flag callbacks** (`FLAG_CALLBACKS`) pass the flag address on, so the whole
  closed call tree is pinned by size, refined count and SHA-256: `0809AD48`,
  `08098BB0` and the six leaf predicates it calls. Every body is completed
  against the index and interpreted over its whole instruction graph, with
  calls interpreted in their caller's context. Through the flag address the
  tree may only read bytes 0 and 1 and store to byte 0 that byte's value, read
  since the last store or call, plus one. Otherwise it may only copy the
  address (a callee-saved copy is followed too); a copy also sets the
  condition flags, so it may select among interpreted paths. It may not store
  or push the address, compute with it or use it as any other base. Byte 0
  may only be copied, incremented and stored back; byte 1 may only be masked
  by a constant and tested. No flag byte value may be left in R0-R3/R12 when
  the callback returns. The tree makes no other store and no SP-relative
  access beyond PUSH/POP of its own frame. Every function restores R4-R11 and
  SP and returns through its entry LR, leaving none of its own callee-saved
  values in scratch registers, and the callback returns 1. The scratch
  registers that may still hold the address on return are iterated to a
  fixed point (re-seeding them at entry until the set is stable; R3 for
  `0809AD48`) and recorded. A graph walk then shows that the iterator,
  adapter, getter and root continuation never read them before overwriting
  them, and they are reported as expired aliases. The flag form admits only
  the scalar adapter. The root's read-back is reported as 1 if flag byte 0 is
  nonzero, flag byte 0 being zero plus one per interpreted increment, modulo
  2^8. The root never initializes flag byte 1. The callback's two reads of it
  are reported as indeterminate reads that only select among interpreted
  paths.

The adapter's no-private-provenance premise is
replaced for that word, not asserted satisfied. Store validity and nonoverlap,
external-read validity and list liveness remain explicit conditions; no
iteration bound is assumed and termination is unproved. The root frame is
fixed by the exact byte template rather than the frame prover.

The profile requires the **refined** instruction count for the root in both
`config/functions.json` and `symbols/functions.txt`: 17 for the 44-byte form,
15 for the 40-byte form and 13 for the 36-byte form (14 for `entry-byte`, 16
for `owner-word-trailing-call`, 15 for `entry-state` and 23 for
`local-byte-flag`). This is the
reachable-instruction count reported by `analyze.refine_function`, which
excludes the literal pool. The analyzer's raw rows count pool halfwords as
instructions (22, 20 and 18). With today's index only `08099CDC` reaches the
proof; `08099D08`, `08099A48` and `0809A6EC` fail closed with `exact complete
owner/count` until the matching decomp commit corrects their rows. The six
tree-walk closures `08099D60`, `08099D8C`, `08099DB8`, `08099DE4`, `08099E10`
and `08099E3C` need the same correction (17).

### Stack arrays passed to the known list queries

`--owner-runtime-profile conditional-known-query-stack-buffer-v1` admits a
caller that passes a private stack array to `08099CDC`, `08099D08` or
`08099D34` and reads it back:

```sh
python tools/match.py --root ../fftadecomp 08023130 --owner-runtime-profile conditional-known-query-stack-buffer-v1
```

The default buffer verifier still refuses these callers, because it re-derives
each callee's CFG and stops at the `_call_via_r6` thunk. This profile instead
applies a contract to the query family, and pins the bytes, extents and refined
counts of the three roots (17 each), the iterator `080C7CC0`, the adapter
`0809ABE8`, the collector `0809AC20`, the getter `080C7B74`, both thunks and
their unowned padding. The contract is: with n list nodes the query stores
node value k at out+4k for k = 0..n-1, returns n, writes no other caller
memory, preserves R4-R11/SP and uses at most 44 bytes below the caller's SP.
The only visitors are the adapter (through `_call_via_r6`) and the collector
(through `_call_via_r2`). `tests/test_known_query_stack_buffer.py` runs the
pinned bytes on a CPU for n = 0..13 against this relation when `unicorn` is
installed.

The ROM does not bound n. The profile takes one fixed premise, at most 13
nodes, and requires every query buffer to be 13 allocated private words (no
saved word inside it). The caller is executed abstractly on every path for each
n from 0 through 13, with the first n buffer words initialized and the others
unchanged. Any read of an uninitialized private word refuses. So do a private
address in any argument register (other than the query's R1 buffer) or stored
anywhere, an unknown private index, sub-word private access, an unbalanced or
unrestored frame, an uncovered instruction, or more than 65,536 abstract
states. After any call only R0 is defined (the query's count or an ordinary
result): reading R1-R3, R12 or LR before redefining it refuses, and so does
pushing it, because the pinned collector leaves R2 at out+4n, which for n = 13
addresses the word after the buffer. A private address in LR at the return
refuses as it does in R0-R3 and R12. Ordinary calls and external accesses keep
the usual returning ABI and noninterference premises; an ordinary callee may
read the caller frame only as its own stack-passed arguments (a premise).
Because a callee may store into those slots, the initialized words from SP
become unknown after each ordinary call; the report records how many there
were. Direct calls to the pinned dependencies refuse. The report records the
contract identities, each query site and buffer offset, the counts executed and
the private reads and writes.
The list bound, physical memory permission and termination are not proved.

### Buffer owners that copy constant ROM tables to the stack

`--owner-runtime-profile named-data-buffer-rom-table-copy-v1` admits the
natural initialised local array. agbcc lowers `u8 a[3] = {0, 20, 40};` to a
constant in `.rodata` plus a call to its `memcpy`, which is the ROM routine
`func_081443FC`; the explicit spelling `func_081443FC(a, data_XXXX, 3)` is
admitted by the same rules.

```sh
python tools/match.py --root ../fftadecomp 0x0811E618 --owner-runtime-profile named-data-buffer-rom-table-copy-v1
```

It is `named-data-buffer-v1` with one step replaced: a call to the pinned copy
helper is summarised instead of being walked into its word loop, where the
destination alias meets alignment arithmetic. The summary requires

* the helper is the exact indexed 98-byte routine, no instruction of it writes
  a register above R5, and its byte path for counts up to 15 is pinned;
* R0 is a tracked stack alias and the only alias passed, R2 is an exact
  constant from 1 to 15 and R1 is a constant code literal of the owner or of a
  walked callee;
* the whole destination lies in allocated private words and clear of every
  pointer-bearing word;
* the source lies in ROM and is either the compiler's initialiser or a table
  named exactly by a data symbol. Data symbols carry no size, so the next
  named object is the only known end of a named table: a copy that runs into
  it refuses.

For the initialiser, the object may carry one plain `.rodata` section. The
address its literals resolve to must agree over every literal, and the section
bytes must equal the ROM bytes there; the linker places `.rodata` at that
address, the linked text and table are compared with the ROM, and the report
records the base, size, hash and literal sites. A tampered table byte therefore
fails at admission, as does any other allocated section. The compiler's
undefined `memcpy` symbol must be the unique undefined global and is bound to
the pinned helper, as in the compiler-copy profiles.

The destination alias is returned in R0; R1-R3 are dead. Later uses of the
object are ordinary private-frame accesses under the unchanged buffer rules,
and the object may still be passed to callees that the buffer proof bounds.
Variable indexing of the stack object is not admitted by this profile: an
index that is not a known constant still refuses ("unsupported stack-alias use
or escape"); `named-data-buffer-stack-index-v1` below adds it under reviewed,
recorded runtime premises. The report states the conditional premises: immutable source
bytes, live ordinary destination and helper save frame, mutual disjointness and
no asynchronous modification. No physical stack, readability or C lifetime fact
is proved.

### Buffer owners that index private stack arrays under reviewed runtime premises

`--owner-runtime-profile named-data-buffer-stack-index-v1` is
`named-data-buffer-rom-table-copy-v1` plus one rule: a variable index into a
private stack array. Most such indices are a `u8` parameter, a struct field or
a callee result, so only the callers bound them and no in-function value range
can. The ordinary rules refuse them ("unsupported stack-alias use or escape",
"unsupported stack-address materialization"). The precedent is
`local-rom-halfword-table-v1`, which proves its owner under the explicit premise
`(entry_R0 & 255) < 4`. This profile generalises that contract.

```sh
python tools/match.py --root ../fftadecomp 0x080E3E84 --owner-runtime-profile named-data-buffer-stack-index-v1
```

**The bound is an unproved runtime premise.** Nothing is inferred from types,
callers or the callee's contract. For every variable-index access the verifier
tries, in order:

1. **Proof.** Unsigned intervals with a power-of-two congruence, `cmp` plus
   conditional-branch refinement and loop widening (the analysis used by
   `bounded-local-index-v1`) show every byte the access can touch is inside
   the array. Nothing is assumed and the access is listed under `accesses`.
   A branch refines every register holding the compared value, not only the
   compared one: an exact register copy (`adds Rd,Rs,#0`, `movs Rd,Rs`,
   `mov Rd,Rs`) joins the source's copy class, any other write leaves it, and
   a join keeps two registers in one class only if every incoming path does.
   So `index = mode; if (mode == 2) index = 0;` bounds `index` by the compare
   on `mode` (0x080EF970). The frame-words analysis keeps no classes.
2. **Premise.** Otherwise the index must have a *defined source*: an entry
   register R0-R3, a load through a defined address (a struct field), the value
   a call returned in R0, or a constant, combined by masks, shifts, adds,
   subtracts, ors and multiplies. The verifier then records one premise for the
   site, "whenever this site executes, the unsigned index is below K", and
   proves the access in bounds *under that premise*. An index reached through a
   join of different derivations, through a stack slot or through an unmodelled
   instruction has no defined source and refuses.

A premise constrains the value the index register holds when the site executes.
Its expression records where that value came from: `u8[(entry_R2 + 1)]@0x080E3FBA`
is the byte the instruction at 0x080E3FBA read through the entry R2 plus one.
It is not a claim about memory at any other time, and not necessarily about
the caller: a row is marked `may be owner-written` when a store through a
non-stack address, or a call, in the owner can run before one of its loads, so
the owner itself (or a callee) may have set the value.

**A premise admits nothing until it is reviewed.** The decomp root's
`config/stack_index_premises.json` holds one entry per function address with a
written review and the exact rows (site, expression, bound) the reviewer
checked against the callers:

```json
{
  "0x080E3E84": {
    "review": "phase 0 stores the selector, always 0..2; every caller ...",
    "rows": [
      {"site": "0x080E3FC2", "expression": "u8[(entry_R2 + 1)]@0x080E3FBA", "bound": 3},
      {"site": "0x080E3FD2", "expression": "u8[(entry_R2 + 1)]@0x080E3FCC", "bound": 3}
    ]
  }
}
```

Without an entry, or with one whose rows differ in any way, the selector
refuses and prints the generated entry to review and copy. A review that is
still the `<...>` placeholder, or that says `SCRATCH` or `TODO` in any case,
refuses, so a validation entry cannot ship. An entry for a
function that needs no premise refuses too. The accepted entry is bound in the
evidence and every row carries `premise_proved: false` and
`discharged_by: config/stack_index_premises.json`; replay re-reads the file, so
changing the entry, its review text included, invalidates the report.

The report carries one line per premise and the same rows in the evidence JSON.
Both are part of the fingerprint and replay re-derives them exactly, so a
removed, edited or duplicated line fails:

```
* stack index premise: site 0x080E3FC2 index u8[(entry_R2 + 1)]@0x080E3FBA < 3, array sp+0x10..+0x1c (entry_SP-0x30..-0x24) s=4, load width 4, unproved runtime premise, may be owner-written, accepted by config/stack_index_premises.json
```

The array is the object the compiler addressed. Its start is the
entry-SP-relative address the access has at index zero. Its end is the nearest
of the next origin in the function or the top of the frame's local words and,
for a load, the end of the run of bytes initialised on every path from that
start: a ROM table copy, an `stm` copy or plain stores. Origins are the
address-of-local forms `add Rd,sp,#k` and `mov Rd,sp`, ROM copy destinations,
and every local reloaded at a fixed offset, by `ldr Rd,[sp,#k]`, by a load
through an exact stack alias (`mov r2,sp; ldrh r1,[r2,#4]`) or by an `ldm`
from one: a spilled scalar is its own object and no premise may let an index
range over it. A store alone is not an origin, because agbcc at `-O2` reloads every spill it makes, while
constant-index element stores (`a[1] = x`) and aggregate copy tails write array
words through `str Rd,[sp,#k]`. The index of a scaled access (`lsls #2`) is
stated unscaled with the element size `s`. Every byte of the array must be an
allocated local word (never a saved register, an incoming argument or below
SP), and for loads initialised. Every address an admitted index reaches must be
the index-zero address plus a multiple of the access width, so an access that
is misaligned on every path refuses even when a premise could bound it. Reads
and writes are both allowed under the premise; a write through a variable
address initialises nothing, and it may not store a return-carrying value.

A variable stack address may be copied, moved by an immediate, combined with
further scalar indices or used as the base of one load or store. It may not be
stored, pushed, compared, held in R0-R3 or R12 at a call, or be live in a
return-visible register at a return. R12 is call-clobbered, so the analysis
cannot know its value after the call, yet a callee need not write it: an
address held there could survive the call untracked. As for R0-R3, it is
refused at the call. R4-R11 are carried across a call; that the callee does not
read them as data is the same unproved ABI premise the core's callee walk
makes. R12 is not return-visible, so a ranged address left in it at the
owner's return is admitted, as the core treats IP as ABI scratch at a return.
Escapes of an array's exact address are still the buffer
proof's business and refuse unless a callee is proved to bound them. Functions
with word-provenance or return-carrying local words are outside the policy, and
pointer-bearing local words only under the frame-words rule below. The policy
applies only to the owner itself, never to walked callees.

What the report does not claim: that any caller satisfies a premise (the
review records that a person checked, nothing proves it; discharging rows at
the call sites is future work), that the premise is the C array's declared
length (the extent is the compiler's object, so a source array shorter than its
object is not detected), the physical stack, source readability or
termination. The premise lines are the reviewable list of what must hold
whenever each site runs.

#### Frame words: spilled stack addresses and counters

Under register pressure agbcc spills what the analysis above tracks only in
registers. `func_080E4EB0` keeps the bases of four `s16[6]` arrays and the
element addresses `&x[i]`, `&y[j]` in local words (`mov r2,sp; adds r2,#0x1c;
str r2,[sp,#0x88]`, `str r1,[sp,#0x5c]`), and its `u8` loop counter at
`sp+0x48`, bounded only by `ldr r2,[sp,#0x48]; cmp r2,#2; bhi`. Without frame
words both selectors refuse such a frame: the core refuses every
pointer-bearing local word under a variable-index policy ("variable stack
indices exclude pointer-bearing or return-carrying local words"), the analysis
refuses a stored variable address ("ranged stack address escapes to memory"),
and a reloaded counter has no defined source.

`tools/stack_index_frame_words_profile.py` extends the analysis word by word.
It runs on the default path of both selectors, and only where the plain
analysis cannot be used: when the core deferred an exact stack-address spill to
it, or when the plain analysis refuses. A report the plain analysis admits keeps
its evidence, and a function both refuse keeps the plain refusal. Its
obligations, each with its refusal:

1. **Callee stack reach.** A callee's mapped ROM bytes are walked, with
   everything it calls: every instruction is ARMv4T Thumb (or SWI), SP is used
   only by `push`, `pop`, `add/sub sp,#imm` and `ldr/str Rd,[sp,#imm]`, and
   every return is proved to use the saved LR (a nested callee that may write
   the saved LR word unsaves it). The walk yields the bytes above the entry SP
   the callee may touch, the registers of R0-R3 and R12 it may read before
   writing, those it writes on every path (a nested call surely writes only
   what every return of the inner callee writes), and the registers of R4-R11
   it may return changed: a register the callee writes counts as restored only
   when it is popped from the word its entry value was pushed to, with no store
   of the callee or of anything it calls able to reach that word since, and an
   inner callee's changed registers are its caller's. The only BIOS call the
   walk admits is SWI 6 (`Div`), under a GBATEK premise printed in the report;
   its handler stores R2 below SP, so R2 counts as read.
2. **Unread argument registers.** A variable stack address left in R0-R3 at a
   call is not an escape when the walk proves the callee never reads that
   register before writing it (080E4EB0 leaves `&x[j]` in R3 across the
   division wrapper `0x08141870`). After the call it is unusable unless the
   callee writes it on every path. The rule covers R0-R3 only, never R12.
3. **Pointer words.** A stack address (exact, variable, or a join that may be
   either) is stored only as a whole, aligned, allocated local word at a fixed
   offset; the word becomes pointer-bearing ("stack address stored outside a
   whole allocated local word"). An exact address is accepted only at a
   `str Rd,[sp,#k]` the core deferred, and the core then keeps no pointer slot
   for it ("exact stack address stored to a local word the core did not
   defer"; "deferred stack-address spill ... is not a tracked local word"). A
   word that holds a pointer on one path of a join only is treated as
   pointer-bearing ("mixed provenance").
4. **Reloads.** A whole-word reload yields the stored address as a value the
   analysis owns, so every use is checked here exactly as for a variable
   address: no escape to calls, memory, comparisons or returns, and every
   access through it inside allocated local words. Partial reads and stores
   and block transfers over a pointer word refuse ("partial read of a
   pointer-bearing local word", "partial store over a pointer-bearing local
   word", "block transfer over a pointer-bearing local word").
5. **Variable accesses avoid pointer words.** A proved range or a premise array
   that overlaps a word that may hold a pointer at that point refuses ("index
   range overlaps a pointer-bearing local word at entry-SP-n"). So a pointer word
   in a variable store's value hull is outside the range it may write, and keeps
   its value.
6. **Calls beside pointer words.** At a call while a pointer word exists, the
   callee is walked. A pointer word inside its reach, or any pointer word when
   the walk refuses, refuses the owner ("callee 0x... may reach the
   pointer-bearing local word"). So does a callee that may read a register
   holding a stack address ("receives a stack address"), since the core bounds
   its writes against slots it does not have.
7. **Release.** After `add sp` releases a pointer word, a call or any SP
   move down refuses, so no released address is read back while the owner runs.
   A `pop` that reads a word that may be pointer-bearing refuses ("pop of the
   pointer-bearing local word"), as the core refuses a pop of its own pointer
   slots: the popped register, PC included, would hold an address no check sees.
8. **Possible stack addresses.** The core keeps some registers as exact stack
   aliases that the analysis cannot pin to one value: the aliases a walked
   callee returns (on some return paths, in any alternative), which the core
   reports for every call site, and a join of an exact alias with a scalar or
   with another exact alias. The analysis holds each as the set of entry-SP
   offsets it may be (up to 16, moved by `add`/`sub` immediates and `stmia`/
   `ldmia` write-back), or as "any local word". A load or store through one may
   reach every candidate word, and a pointer-bearing candidate refuses ("store
   through a possible stack address may reach the pointer-bearing local word at
   entry-SP-n", and the same for a load). Spilled, one is a pointer word whose
   reload is unusable as a base.
9. **Element identity.** A load through an owned address is initialised when the
   same address value (one identity per defining instruction) was stored
   through at the same displacement with at least the same width on every path
   since; byte-level initialisation covers everything else.
10. **Scalar words.** A whole scalar word stored at a fixed offset keeps its
    value range but not its derivation. A register loaded from or stored to the
    word mirrors it until either is written, and `cmp` plus branch refinement of
    the register refines the word; a refinement never rewrites a pointer word.
    Every write that may reach a word ends its mirrors, whether the word is
    tracked or not, and forgets the scalar words it may overwrite: a variable
    store those in its value hull, a store through a possible stack address its
    candidates, a callee those inside its reach, or every one when it may read a
    register holding a stack address. A call walks the callee while a word is
    mirrored too: a mirror held in R4-R11 survives the call only when the walk
    proves that the callee returns that register restored (item 1). Otherwise
    the mirror ends and the word keeps its range, so a later compare of the
    register no longer bounds it. The walk sees the callee's stores through SP
    and the stack addresses handed to it in R0-R3 or R12, nothing else: that it
    writes no local word through an address held in R4-R11 is trusted, as
    below. Joins keep a scalar word only where both paths track it.
11. **No premise on a constant.** No premise is stated on an index with no
    variable in it ("index is the constant N"): it is the same on every run, so
    the premise would be always true or always false. A reloaded constant word
    makes such an index common.

The report adds one line, bound in the fingerprint and re-derived on replay (080E4EB0's):

```
* stack index frame words: pointer-bearing local words entry_SP-0x68, ...; deferred exact spills 0x080E504C, 0x080E5052, 0x080E5058; 14 identity-initialised loads; 33 calls with ROM-walked callee stack reach (at most 0 bytes above the callee's entry SP), none reaching a pointer-bearing word; stack addresses left in argument registers the callee never reads: R3 at 0x080E50F6, ...; calls this analysis did not walk (0x080E4F58, ...): their results are trusted, as the core trusts every callee it does not walk, to hold no address into this frame; GBATEK premise, not proved from ROM bytes: BIOS SWI 6 (Div) takes R0 and R1 and returns in R0, R1 and R3; the SWI handler saves SPSR, R11, R12 and R14 on the supervisor stack, then switches into System mode so that all further stack operations use the user stack, the caller's, below its SP; it reads and writes no word at or above the caller's SP
```

`stack_index_frame_words_profile.POLICY` is the one switch: disabled, the core
and the plain analysis refuse exactly as before. Apart from the registers that
hold a mirror, which the walk proves restored, the analysis trusts what every
call in the kit already trusts: callees preserve R4-R11 and SP and do not use
R4-R11 as data, and neither they nor interrupt handlers read a stack word below
their entry SP before writing it. So a range, a stack address or an element
identity held in R4-R11 crosses a call on that premise, which the line does not
print.
Like the core, the analysis also trusts that a callee it does not walk (other
than the authenticated ROM table copy helper) returns no address into the
caller's frame; the report lists every such call.

#### Version 2: forwarded callee stack arguments and sign-extended indices

`--owner-runtime-profile named-data-buffer-stack-index-v2` is v1 with two
additions. v1 reports keep their meaning: under v1 both stay refused, and a v2
report relabelled as v1 fails replay.

```sh
python tools/match.py --root ../fftadecomp 0x080DE9E0 --owner-runtime-profile named-data-buffer-stack-index-v2
```

At `080268DC`, a nine-case switch selects up to three unit-template slots
before a loop reads them. The verifier checks the switch targets against the
linked jump table and follows all nine cases plus the default. The loop index
must stay within initialized bytes on every incoming path. This leaf needs
no caller-supplied index bound. Run `tests/test_stack_index_owner_switch.py`
for the switch and stack-read regression cases.

**Forwarded stack arguments.** The coordinate wrappers `func_080DBD78`,
`func_080DBDA0` and `func_080DBDC8` take the owner's local `s16` outputs and
pass the last one or two on to their own callee as stack arguments
(`str r2,[sp]; bl func_0801C984`). The buffer walk refuses that store
("unsupported buffer pointer use or escape"). Under v2 an inspected callee may
store a pointer into the owner's frame into one aligned word **of its own
frame**, and the following call receives it as an ordinary incoming stack
argument. Every access through it is still bounded against the owner's frame.
The slot is tracked like a register alias, so joins must agree on its offset
and a slot still live at a return refuses. In addition:

* the store is admitted only in a callee whose every SP use is `push`, `pop`,
  `add/sub sp,#imm` or an immediate-offset `[sp,#imm]` load or store, so
  nothing reads the slot without the walk seeing it;
* a word reload of the slot yields the pointer again, a scalar word store
  kills it, and any other overlapping access refuses;
* a store into the callee's incoming argument area refuses (the callee's own
  core proof refuses it first), and a slot placed in a pushed register word
  refuses when that word is popped into a register;
* the next callee can reach the word only by `ldr [sp,#imm]`, which yields the
  pointer: its core proof refuses reading or writing above its entry SP
  through a materialised SP ("stack-alias access is unaligned or outside the
  tracked frame", "stack-frame write is outside the tracked frame").

**Released words.** The wrappers free the slot with `add sp,#4` in their
epilogue. That frees the word but leaves the pointer in memory below SP, where
anything that later moves SP down over it without writing it could read the
pointer as an unchecked scalar. v2 therefore keeps tracking every released word
until it is written:

* in the forwarder and in every walked callee, a read of a released word, or a
  partial write to it, refuses ("access to a released forwarded pointer word
  before it is written"); a word store or a `push` over it clears it. Moving
  SP down over it with `sub sp,#imm` is allowed only in a function whose every
  SP use is immediate; such a function can reach the word only by an immediate
  SP load or store, which the rule checks, so no read is missed;
* **every callee called while a released word exists is walked, and inherits
  the released words re-based to its entry SP** — even a callee that receives
  no stack pointer, when a released word is at or above its entry SP (its
  incoming argument area). Each callee returns the words it released to its
  caller. This is what makes the walk, not the premise, cover a callee that
  reads a re-covered word in its own frame;
* in the owner, which receives the released words below its SP, the selector
  refuses any SP decrement (`sub sp,#imm`, `add sp,Rm`, `mov sp,Rm`) reachable
  after the call that released them. It also refuses any walked call (one
  passing stack pointers) reachable after that call, because the owner does
  not pass the words down;
* only two kinds of code are left to an **unproved runtime premise**: a callee
  called without any stack pointer while every released word is below the
  caller's SP (so the word is not in the callee's incoming area and the callee
  is not walked), and interrupt handlers. The premise is that they do not read
  a stack word below their entry SP before writing it, and the same holds for
  everything a trusted callee calls. Walking every callee instead was tried: it exceeds the named-data buffer dependency budget on 080F7720, whose chain 080DD760 → 080DE268 → 080DE278 → 0809A2D8 is entered after the release, so these pointer-free callees are trusted rather than walked. It is **accepted without
  a per-owner reviewed entry** — unlike the index premises in
  `config/stack_index_premises.json`, which each need a reviewed row. It is
  recorded in the evidence (`forwarded_stack_arguments.premise`,
  `premise_proved: false`) and as one report line naming the released words and
  the trusted call sites:

```
* forwarded stack argument premise: released words entry_SP-0x54 after call 0x080FDCA0; trusted calls 0x080FDCA6, 0x080FDCD4, ...; unproved runtime premise: a trusted call (a callee called without stack pointer arguments while every released word is below the caller's SP; it is not inspected), including everything it calls, does not read a stack word below the trusted callee's entry SP before writing it, and neither do interrupt handlers, so no released forwarded pointer word is read
```

The evidence also lists every forwarded slot (callee, store site, callee
entry-SP offset, owner offset), the released words per owner call, and each
trusted callee call made while a word was released (`trusted_callee_calls`).

A trusted pointer-free callee that does read below its entry SP would not be
caught; that is exactly what the recorded premise covers, and a reviewer of a
matched function should confirm it for the listed call sites.

The forwarded slot is owned by the inspected callee, not by the owner; the
owner's own pointer words are the frame-words rule's, which refuses a callee
handed a stack address while one exists.

**Sign-extended scaled indices.** `index = (s8)f(); t[index]` with a word
element compiles to `lsls #24; asrs #22`. v1 knows nothing about an `asrs` whose
operand may be negative, so it cannot show the access is word aligned and
refuses. v2 keeps the congruence: the low `m - n` bits of `x asr n` are bits
`n..m-1` of `x`, which a congruence modulo `2^m` fixes. The range is not
narrowed, so the access still needs a premise. Under v2 every premise
expression is prefixed `(u32)`, e.g. `(u32)((ret(0x080FDCA6) << 24) >>s 22)`:
the bound is on the unsigned value of the scaled, signed index. A bound below
the table size therefore also excludes negative indices, and a reviewer has to
check that no negative value occurs.

#### On the default path: one retry after the plain walk refuses

The default Thumb path runs the same analysis without a selector, but only as
a retry (`tools/default_stack_index_profile.py`). Its stack-buffer walks (the
plain path, the data-buffer proofs and the function-buffer proof) track exact
stack offsets only. They refuse a frame address plus a runtime index at its
first use:

```
unsupported stack-alias use or escape
unsupported stack-address materialization
stack-alias index is not a known constant
```

After one of those three refusals, and only then, the walk runs once more on a
fresh proof with the v2 analysis attached. A walk that does not refuse at one
of them is the walk it was before, so no verdict the default path reaches
without the retry changes. A refused retry keeps the plain refusal and adds its
reason, for example `unsupported stack-alias use or escape; default stack-index
retry: stack index: ranged stack address escapes through a call argument
register`. The retry also runs for a function with no calls. The plain path's
fallback walk used to need a call, and the stack-buffer schemas needed an
inspected buffer call. Their evidence is now an inspected buffer call or an
admitted retry. A call-free report says `control flow: closed leaf CFG`, and
replay holds that line to the walk.

The analysis is v2's, with three differences:

* **R4-R11 at calls.** A callee must restore those registers, but nothing
  stops it reading them first. The retry attaches the callee watch of #350 to
  its proof, as the selector route does, so a ranged address held in R4-R11 at
  a call is admitted only when that walk of what the call executes admits the
  call, by showing the value unused or under one of its recorded premises
  ("ranged stack address in a callee-saved register at a call: ..."
  otherwise). Those premise lines print in the report. A policy without the
  watch refuses the call itself ("ranged stack address escapes through a
  callee-saved register at a call").
* **Premises bound loads only.** An access that the in-function value ranges
  do not prove in bounds needs a premise row, exactly as under the selector:
  a reviewed entry in `config/stack_index_premises.json` that repeats every
  row, or the function refuses and prints the entry to review. A **store**
  that needs a premise refuses outright ("the store at ... needs a runtime
  premise (...); on the default path premise rows admit loads only"). An
  out-of-range store could overwrite saved registers or the saved LR. A load
  premise is not harmless either: if it is false, the load can read a saved
  register, the saved LR or the caller's frame, and the walk treats that value
  as one that holds no address into the frame. The admission rests on the
  reviewed premise.
* **What a proved access means.** The value ranges show that every byte the
  access can touch lies in allocated local words (and, for a load, initialised
  ones). They do not show which local array the access belongs to; only a
  premise row is checked against one array's extent.
* **Copy-helper initialisation.** The loads must read initialised bytes. A
  summarised call to the pinned copy helper `func_081443FC` with a local
  destination and a non-local source counts as initialising its destination
  bytes at the call. The copy summary proves that write set exactly. A
  local-to-local copy initialises nothing, because its source may be stale.

An admitted retry adds buffer proof lines, which are part of the fingerprint
and which replay recomputes: one summary line naming the trigger and the
counts, one line per proved access (site, kind, width, entry-SP range and
step), one line per copy-helper initialisation, then the selector route's
premise and frame-word lines with the same text. A premise row is therefore
printed only in the report of the function it admits. For `08146E54`, whose
loop counter (0..2) indexes two 3-byte local arrays:

```
* buffer stack index: `default-stack-index-retry-v1` after `unsupported stack-alias use or escape`: ...; 2 accesses proved by in-function ranges, 0 loads under reviewed premise rows, 2 variable derivations
* buffer stack index access: site 0x08146F52 load width 1 entry_SP-0x34..-0x32 step 2^0, proved
* buffer stack index access: site 0x08146F54 load width 1 entry_SP-0x38..-0x36 step 2^0, proved
```
`default_stack_index_profile.POLICY.enabled = False` restores the plain
refusals, and a report a retry admitted then fails replay.

#### Counted loops, pass by pass

The analysis keeps one state per instruction. A loop that writes a local array
element by element (`for (i = 0; i < 6; i++) t[i] = 0;`) has a variable index in
that state, and a store through a variable index initialises nothing, so a later
read refuses ("index range reads uninitialised local bytes"). When both forms of
the analysis (plain, then frame words) have refused,
`tools/stack_index_pass_partition_profile.py`
(`default-stack-index-pass-partition-v1`) runs them once more with one state per
loop pass:

* **Loops.** A conditional branch back to H whose previous instruction compares
  Rn with an immediate or a register. A state inside the loop is keyed by the
  exact value Rn had when H was last entered. An edge into H without an exact Rn
  or a bounded limit, or past 1,024 values, uses the joined state as before.
* **Checks.** The transfer, the joins and the checks are the analysis's own, and
  every state of every pass is checked: one pass that leaves the array, lets an
  address escape or reads a byte an earlier pass did not write refuses.
* **Names.** An index expression names a load or a call result by its
  instruction, and frame words name an address the same way. The name means the
  latest value. Where the loop-head join no longer removes a name before its
  instruction runs again, the retry removes it from every part of the state.
* **Records.** The report's access ranges are the hulls over the passes. An
  access indexed on some passes and at a fixed frame address on others is checked
  on all of them, and its range covers them all; one that is not to the frame on
  some pass refuses. A premise row is stated only when every state that reaches
  the site asks for the same row, and never on a constant index.
* **Refusals.** A retry that refuses, or whose evidence a later check refuses,
  leaves the first refusal as it was. Only a request to review premise rows or a
  malformed premise file can replace it.
* **Budgets.** State updates and a count of everything the stored states hold
  are bounded, and exceeding either refuses. The count does not depend on the
  machine. A function that uses up one of them can take a minute or two to
  refuse, and longer on a busy machine.

The rule adds no premise. It covers the owner retry and the callee retry below,
not the opt-in selectors. Each partitioned loop has a report line, bound into the
fingerprint, that repeats the refusal it replaced:

```
* buffer stack index pass partition: `default-stack-index-pass-partition-v1` loop 0x081468E0..0x0814690A, counter R4: 3 passes, each analysed with the counter's exact value at the head, after the analysis with one state per instruction refused (stack index: index range reads uninitialised local bytes in [-66, -60); index has no defined source (no premise can be stated))
```
`stack_index_pass_partition_profile.POLICY.enabled = False` takes the rule off.

If one such run still grows the process by more than 512 MiB, `match.py` stops
with `error (ResourceAbort): ... (not a verdict; rerun)` and exit status 79. That
is neither a match nor a refusal, and no report is written. `status.py` and
`rebuild.py` run such a source once more, and exit with the same status if it is
stopped again.

#### An index from a random number or a remainder

`weights[x % 10]` can't leave a ten-element array, but the analysis takes a call's
result as unknown. It refused such an index, or asked for a premise row on
`ret(site)`. In both cases `tools/stack_index_call_results_profile.py`
(`default-stack-index-call-results-v1`) now runs the attempts above once more, with a
range for R0 after two kinds of call:

* **A leaf callee.** Its whole mapped body is at most 64 bytes, makes no call, does
  not use SP or LR and returns by `bx lr`. R0 has the range this analysis finds at its
  returns, with every register unknown at its entry: 0..0x7FFF for the game's random
  function 0x08002804.
* **A remainder.** The pinned `__umodsi3` or `__modsi3`, only where the proof
  summarises that runtime. The result is 0..min(dividend, divisor - 1) when the
  analysis proves a divisor of at least 4, or a divisor of at least 1 and a dividend
  below 0x28000000. For `__modsi3` both operands also have to be below 0x80000000.
  The limits are the ROM's: for divisors 1 to 3 and some multiples of 0x08000000 from
  0x28000000 up, both routines return more than the divisor allows
  (`__umodsi3(0xC0000000, 1)` is 0x40000000).

The rule adds no premise. A range that doesn't settle the index leaves the refusal, or
the request for a row, as it was. It covers the owner retry and the callee retry, not
the opt-in selectors. The runtime's own summary still states no range; this line states
what the analysis proved for one call:

```
* buffer stack index call result: `default-stack-index-call-results-v1` 0x08142B28 called at 0x08000208 returns 0x0..0x9: a dividend 0..0xffffffff and a divisor 0xa..0xa, both proved here, leave a remainder below the divisor; the runtime's own summary states no range
```
`stack_index_call_results_profile.POLICY.enabled = False` takes the rule off.

#### Premise rows that name a value by the instruction that reads it

A row states an index over *defined sources*. Some indices that can be reviewed
have none: a byte a callee wrote into this frame, a byte loaded through a pointer
that a loop moves or a spill reloads, a loop counter added to a derived index.
They refuse with "index has no defined source". When everything above has
refused, `tools/stack_index_named_values_profile.py`
(`default-stack-index-named-values-v1`) runs the analysis (plain, then frame
words, one state per instruction) with three kinds of name allowed in a row:

| name | what it is |
|---|---|
| `R6@0x080DB2D2` in `u8[(R6@0x080DB2D2 + 3)]@0x080DB2D2` | an address operand of a load that has no derivation: the value the register holds when that load executes |
| `u8[entry_SP-0x24]@0x080EC9C2` | a byte or halfword that load reads at a fixed offset of the function's own allocated locals; a whole word may be a spilled address and has no name |
| `R4@0x080D95DC` in `... + R4@0x080D95DC` | an operand of that addition without a derivation, when value ranges prove it is at most 0xFFFF and the other operand has a derivation that reads something |

* **What a name means.** The value its instruction read last. That is what
  `ret(X)` and `u8[...]@X` already mean, and it stays true for the same reason: a
  join keeps an expression only when both paths hold the same one, so no name of X
  is left when X runs again.
* **What it does not say.** Where the value came from, or that anything wrote a
  named local. A row that holds a name is always marked `may be owner-written`,
  and the review has to find the writers.
* **`rests_on`.** An entry whose rows hold a name must list what its review relies
  on (writers, callers, tables): whole functions of the index, or data ranges, each
  with its SHA-256. The kit refuses the entry when an item is no such function or its
  bytes differ, and the report prints each. That catches a wrong address or extent,
  not a wrong conclusion. Other entries may have the list too; one without it reads as
  before. `python tools/reviewed_rows.py ROOT function ADDRESS WHAT` prints one item;
  `tools/reviewed_rows.py` holds the entry shape for every rule that uses such rows.
* **Loads only.** A store whose index holds a name refuses, and so do a counter
  alone and a sum of two values without a derivation.
* **Not beside a division.** When the proof summarises a division, a row that
  holds a name refuses: a remainder that was spilled and reloaded would look like
  any other named value.
* **Refusals.** An attempt that refuses, or whose evidence a later check refuses,
  leaves the first refusal as it was. Only a request to review rows replaces it.
  Nothing the analysis admitted before reaches this attempt, so no such report
  changes.

It covers the owner retry and the callee retry below, not the opt-in selectors.
The report lists the names, with the range proved for a named addend:

```
* buffer stack index named values: `default-stack-index-named-values-v1`: R4@0x080D95DC (proved 0..2); each is the value the instruction at that address read the last time it ran before the access, and where it comes from is not derived; after the analysis without named values refused (stack index: index range leaves the allocated local frame ([-60, 1988) outside [-96, 0)); index has no defined source (no premise can be stated))
```
`stack_index_named_values_profile.POLICY.enabled = False` takes the rule off.

#### Local arrays of stored addresses

agbcc keeps `s8 *tables[2] = {a, b}` in the frame and reads `tables[i][n]` in a
counted loop. The default path refuses such a function, on its own or as a
walked callee:

```
stack aliases cannot be stored or spilled
```

`stored_address_profile` adds these steps to the frame-words analysis, in a second
run of the whole route after the route has refused. A function that any part of
today's route admits never sees them.

* **Store.** `str Rd,[Ra,#k]` of an exact stack address through an exact one, into
  a whole allocated local word, is tracked like `str Rd,[sp,#k]`. The register
  form, a byte or halfword store and STM refuse.
* **Reload.** A word load through a ranged address reads a stored address when the
  range is that one word. With the pass partition above, each pass of the loop
  reads one word. The site must do so on every pass. Two words in range refuse:
  no set of addresses is ever formed.
* **Calls.** While a local word holds an address, a callee must leave it alone. For
  the pinned copy helper `0x081443FC`, `helper_effects_profile` applies the
  contract its summary proved to the analysis's own register values, and only
  where the core recorded the same call. Any other callee needs the frame-words
  walk's own proof, as before. Where that walk cannot follow the callee, for
  example because it addresses its own frame, the buffer proof is asked about the
  call with every stored address as a word of the caller's frame. The analysis
  carries numbers in R4-R11 over the call, so `callee_restores` must also prove
  that the callee hands back all eight as they were. If either refuses, so does
  the call, with that reason. After an admitted call no scalar local word keeps its
  value. The report names these calls. If the register proof followed a routine
  of the boot IWRAM image, the report states the image premise for it.
* **Premise rows.** On two passes one load can index two arrays. Rows that differ
  only in the array are one row, and the reviewed entry lists every array:

```
"rows": [{"site": "0x080F4D44", "expression": "...", "bound": 4, "arrays": [[-68, -64], [-64, -60]]}]
```

The compiler may walk the array with a moving pointer instead of an index
(`ldmia Ra!,{Rd}`, typical for an `int` counter that is used for nothing else).
That form still refuses.

An entry that lists one of them, or another one, refuses. A row with one array
keeps its form in the entry and in the report. The rule words no premise of its
own. An access proved in range may leave its table while it stays in allocated
local words, as everywhere in this analysis: the report says where in the frame
an access lands, not which C object it belongs to.

The report's frame-words line names each reload with its word and the address it
gave. `POLICY` turns the rule off; boundaries are in `tests/test_stored_local_addresses.py`.

#### Route levels: a variable index that only loads, beside a held stack address

While the retry's policy is attached, the walk refuses a local word that holds a
stack address ("variable stack indices exclude pointer-bearing or
return-carrying local words"): a store through the index could overwrite that
word unseen. Frame words track such words in many functions, but refuse others,
for example when a callee that addresses its own frame runs while the word is
held. If the function never stores through a variable index, the reason for the
refusal is gone.

`tools/route_levels.py` runs the whole default route again after it has refused,
once per level, with one more rule switched on:

* A function the route admits is never run at a level, so its report does not
  change. If no level admits, the route's own refusal is printed.
* Each level has a trigger on the text of the route's own refusal. The levels run
  in order, one at a time, never two together.
* Only a refusal ("compile failed") leads to a level. A run that stops without a
  verdict (exit status 79), an error and any other exit end the run at once.
* A request to review premise rows ends the run too, and so does an entry that does
  not hold or that nothing needs. If a level says so, its text is printed.

Level 1 (`read-only-stack-index-v1`) runs when the default stack-index retry of
the function itself has refused. The walk then keeps its held stack addresses, and the
function is admitted only when, on the final access ranges (the hulls over the
passes, where loops were analysed pass by pass):

1. every variable stack access is a load, proved in range or under a reviewed
   premise row as in the retry. A variable store refuses even where it cannot
   reach a held word;
2. no such load touches a word that held a stack address at any point of the
   function, before or after the load. For a premised load the whole array counts;
3. the plain analysis alone proves the accesses, without frame words and without a
   premise row that names a value by the instruction that reads it. The proved range
   of a call's result counts as its own.

These refusals stay at level 1: a local word that carries the return address, a
stack address stored through another stack address, an indexed address that was
loaded back from a held word, and a variable index in a function whose caller
forwards reserved words to it. A walked callee gets no level.

The report of a function that level 1 admits has two more lines, which are bound
like the other buffer proof lines. Replay runs at the level the report names, and
a report that names an unknown level fails it. The retry admits nothing at a level
that it admits without one, so replay also refuses a level that the retry does not
need. `match.py` writes no report of a match that does not name the level it was
made at:

```
* buffer route level: 1 `read-only-stack-index-v1`, tried after the whole default route refused
* buffer stack index held words: local words that hold a stack address at some point: entry_SP-0x18; every variable stack access of the function is a load, and none of the ranges above touches them
```

#### On the default path: a call-free body refused over its own frame address in IP

agbcc can hoist a local array's base into IP (R12) before a loop and never
rewrite it. On the loop's exit path IP then holds the function's own frame
address; on a path that skips the loop it holds nothing the walk tracks. The
plain walk of a call-free body refuses that at the join (`inconsistent stack
aliases at control-flow join`) or, when it walks the IP path to a return first,
at the return (`local stack pointer escapes through a return register: r12 at a
return of a walk without a stack-argument proof`), and such a body gets no other
walk. A body with calls is walked by the stack-argument proof, which carries such
an IP as a tracked alias and states it at the root's return under
`thumb-discarded-exit-scratch-r12-v1` (kit #588).

`tools/r12_exit_join_profile.py` (`default-r12-exit-join-retry-v1`, one policy
object) retries such a call-free Thumb body once with that same stack-argument
walk. Its trigger is one of those two refusals. At the join, IP must be held on
one side only, as an own-frame address below the entry SP, and be dead from the
join: no path reads it, calls or raises a SWI before a write of it or an exit
(the liveness of "Alias facts must agree exactly"). Every other register that
differs there must be dead with no exit counted. The retry is kept only when:

1. the walk has no other buffer evidence;
2. it records IP at one or more returns, at the same offset as at every join of
   the walk where only one side holds IP;
3. IP is dead from each such join to exactly those returns, each of which such a
   join reaches, and every other register that differs at those joins is dead;
4. the plain walk modulo R12 admits. This is the plain walk, re-run as match.py
   runs it, with two changes, both for IP. Wherever IP differs where the walk
   merges states, each side holding the record's offset or nothing, the record's
   returns count as its exits. At those returns, IP holding that offset is not
   refused. Every other register, join, return and instruction keeps the plain
   walk's rules.

So the retry admits exactly the bodies that the plain walk admits once IP alone
may die at the record's returns under the #588 premise, and that the
stack-argument walk admits as above. A body the plain walk would refuse anywhere
after the IP refusal keeps its refusal: another register used after a later
join, a frame address spilled to a local word. Without (4) the stack-argument
walk's looser merges (possible aliases, split joins, conflicted words, cursor
loops) would decide the rest of the body, because the plain walk stops at its
first refusal and never saw it.

The report prints the existing r12 premise line, plus one line naming the rule,
the trigger, the joins, the offset and the returns, bound into the buffer proof
fingerprint. A call-free report says `control flow: closed leaf CFG`. Every
replay re-derives the record by re-running the plain walk. For `081465E8`, a
palette fade that keeps its `s16 rgb[3]` base in IP:

```
* buffer r12 exit join: `default-r12-exit-join-retry-v1` after `inconsistent stack aliases at control-flow join`: ...; joins 0x08146844, 0x0814684C; r12 entry_SP-48; returns 0x0814685A
* buffer exit scratch r12: `thumb-discarded-exit-scratch-r12-v1` r12 (ip) is discarded scratch at external returns; no caller reads it after the call (a premise about the callers, not checked); `0x0814685A r12 -48`
```
`r12_exit_join_profile.POLICY.enabled = False` restores the plain refusals, and
a report the retry admitted then fails replay.

#### In a walked callee: the callee's own retry

A callee the default walk inspects (`BufferCallProof.inspect`, the callee's own
core walk) can refuse with the same three triggers on its own frame: a ROM table
copied to its stack and read at `t[(u8)index]` (`0x080035A8`), or a table of
3-byte entries indexed by a descriptor byte (`0x0810D728`).
`tools/callee_stack_index_profile.py` retries such an inspection (outside the
closure-slot retry's word walk), and only when the inspection itself refused with
exactly one of the three messages (a refusal
of a callee further in carries that callee's prefix and is its own retry's): the
callee's core walk runs once more with this retry's policy scoped to the callee's
address and bytes, swapped into the proof for that walk and restored after, so
an owner retry's own policy is untouched. Everything above holds for the callee:
accesses proved by value ranges or, for a load, bounded by a row that the
callee's reviewed entry in `config/stack_index_premises.json` repeats exactly.
The premise file reaches the proof by its constructor
(`BufferCallProof(..., stack_index_premises=...)`) on every default route, the
owner switch's data-buffer proof included, and on its replay, so a report is
made under the same entries its replay reads: an entry for a callee that needs
no rows refuses when the report is made, not only when it is replayed.

The inspection never sees the caller's frame. The caller's frame addresses the
call passes, in R0-R3 or in incoming stack words, are tracked through every
callee instruction by the argument walk that follows the inspection, which this
rule leaves unchanged: it checks every access through them and refuses their
escape. To the analysis R0-R3 are entry values, so a premise row could bound one;
a row may name a register that carries a caller frame address at the call only
as the address of a load, `[entry_Rn]` or `[(entry_Rn + k)]`, a read the argument
walk checks; any other use refuses (`a callee premise row uses a register that
carries a caller frame address as a value`).

An admitted callee retry is recorded (callee, trigger, copies, evidence), bound
into the fingerprint and stated with the owner retry's lines, each field named
for the callee and the callee's address first; a premise row there makes the
inspection premise-bearing for the dead-register rule:

```
* buffer callee stack index: 0x08000400: `default-callee-stack-index-retry-v1` after `unsupported stack-address materialization`: ...; 0 accesses proved by in-function ranges, 1 loads under reviewed premise rows, 1 variable derivations
* buffer callee stack index premise: 0x08000400: site 0x0800041E index (u32)(entry_R0 & 255) < 4, array sp+0x0..+0x8 (entry_SP-0xc..-0x4) s=2, load width 2, unproved runtime premise, accepted by config/stack_index_premises.json
```

`callee_stack_index_profile.POLICY.enabled = False` restores the inspection's
refusal. `tests/test_callee_stack_index.py` covers the retry, the entry, the
caller-pointer rows, a write through a caller pointer the argument walk refuses,
and two compiled owners replayed through `report_matches`.

### Reviewed store bounds in a replayed callee loop

The default stack-argument walk replays a callee loop path by path when its
joined pass cannot keep a buffer pointer exact. A loop that stores through an
advancing pointer once per qualifying iteration explores every outcome of each
qualifying test. It then refuses the first store that leaves the owner's
allocated local words:

```
buffer callee 0x0812E4F4: bounded loop replay at 0x0812E540: 2-byte strh at caller sp+4: buffer access is unaligned or outside allocated local words
```

`func_0812E4F4` stores one halfword per equipment slot that holds a qualifying
item, into its caller's `u16[2]`. A third store would overwrite a saved
register. Whether a unit can hold a third qualifying item is a fact about the
game, not about the code.

That refusal, as the plain walk's whole message, is the only trigger. Walks
that refuse in any other way, or do not refuse, are unchanged. After it, the
plain path, the composed data-buffer proof and their replays run the walk
again (`store_bound_premise_profile`) with reviewed rows from
`config/store_bound_premises.json`. The file has one entry per owner address,
with a non-empty `review` and its `rows`, each `{callee, site, bound}`, in
(callee, site) order. A key repeated at any level of the file refuses:

```json
{"0x08133E18": {"review": "...", "rows": [{"callee": "0x0812E4F4", "site": "0x0812E540", "bound": 2}]}}
```

A row says that in every call of `callee` that the owner's walk reaches, the
store at `site` executes at most `bound` times. The retry runs in two passes:

* **Measure.** In the replay of each row's callee, every path counts the
  executions of each row site. That count is part of the replay state and
  restarts at each walk of the callee, i.e. per call. A store at a row site
  that would leave the allocated words ends its path. The least number of
  earlier executions at such a store is the largest bound the frame allows.
  Nothing is admitted by this pass.
* **Prune.** This pass runs only when the entry lists exactly the sites the
  measure pass needs, each with a bound no larger than the frame allows. A
  path on which a row site would execute for the (bound+1)-th time ends there,
  before the store. Every execution up to the bound is the ordinary replayed
  store, with all its checks. Stores at every other site keep their checks.

A row bounds how often a store runs; it may not say that a store or a call
never runs, because that is a reachability premise and not a count. So:
* a row with a bound below 1 is malformed;
* a replayed call of a row callee in which no path returns and some end at a
  bound is refused: the walk would verify the premise, not the call;
* so is a replayed call in which, from a state where a row store runs for the
  first time on its path, no continuation returns and some end at that
  store's bound (paths cut only at another row's bound are that row's count).
  The replay follows both ways of every branch its known values leave open,
  so the code itself then runs a row store more often than its row allows
  once that store runs. A bound reached only after a later execution is still
  a count (the code allows fewer executions) and is admitted.

The measure pass applies the same two checks to the paths it ends at
refusing stores. There, as for a store that leaves the allocated words at its
first execution, no entry the frame allows could pass, so the trigger is
raised unchanged and no entry is printed. In the prune pass they refuse the
reviewed entry, naming the call or the stores.

A missing or differing entry refuses and prints the entry to review, with the
largest bounds the frame allows. Each bound is a STORE premise. It ships only
with a reviewed entry whose bound is proved from the ROM and shown to the user
with its evidence. A smaller proved bound is accepted.

An admitted retry adds three kinds of buffer proof lines, which are bound into
the fingerprint and recomputed by replay:
* the trigger and the rule;
* one line per row and calling site, with the number of replayed states the
  bound ended;
* the STORE premise line, which binds the owner's entry by the SHA-256 of its
  canonical JSON (only that entry, so other entries do not change the report).

The composed data-buffer proof runs the same retry when it walks an owner's
own guarded jump table (`owner_switch_buffer_profile`), typed or untyped, in
issue and replay. That walk has no stack-index retry, so neither pass has one:
a walk that needs both keeps the trigger. `func_0812E6E0` is such an owner. It
passes two `u16[2]` to `func_0812E55C` before a 15-entry table. An owner with
function literals is proved on the function-literal proof, which has no
store-bound retry.

`store_bound_premise_profile.POLICY.enabled = False` raises the trigger
unchanged.

### Buffer owners with stale aliases a callee overwrites

`--owner-runtime-profile named-data-buffer-dead-argument-aliases-v1` admits a
named-data buffer owner that leaves one of its stack aliases in an argument
register the next callee does not take:

```sh
python tools/match.py --root ../fftadecomp 080EA6F4 --owner-runtime-profile named-data-buffer-dead-argument-aliases-v1
```

`named-data-buffer-v1` follows every callee that receives an owner alias in
R0-R3, whatever its prototype. 080EA6F4 and 080ED4E8 call `0801E610(&a, &b)`,
which returns with `&b` still in R1, and then `080035F8(2)`. That function's
first R1 instruction is `ldr r1, =table`, but the walk enters it with the stale
R1 and refuses its own frame arithmetic.

This profile is `named-data-buffer-v1` with one step changed. Before a callee
is walked, an owner alias in R0-R3 is not passed to it when the callee's
indexed, validated bytes write that register before reading it. The check
scans the callee from its entry and stops at the first instruction that does
one of these:

* reads the register: the alias stays an argument;
* writes it: the alias is dead;
* is not one 16-bit ARMv4T instruction of an allowlisted form: the alias
  stays an argument.

The allowlist is register and immediate data processing, single loads and
stores, PUSH and SUB SP by an immediate. Everything else stops the scan:
* SWI, which capstone reports as reading only PC although the BIOS reads
  R0-R3;
* BKPT and UDF;
* any 32-bit decode. Capstone decodes Thumb-2, but on the ARM7TDMI `f04f 0100`
  is a BL prefix followed by `lsls r0, r0, #4`, not `mov.w r1, #0`;
* post-ARMv4T 16-bit forms;
* POP, LDM and STM;
* branches, calls and returns;
* ADD SP, which could move SP up into the caller's frame before a later
  PUSH, and any other write of PC or SP than SUB SP and PUSH.

So only a straight-line entry prefix that unconditionally overwrites the
register counts, and nothing in the callee can observe the alias. The scan
reads the callee's validated bytes without spending the walk's dependency
budget. When every
alias is dead, the call is a call that receives no alias, which the walk
already admits under its ordinary premise. Otherwise the callee is walked with
the aliases that remain.

The report lists every discounted register with the call site, the callee's
extent and body SHA-256, and the offset of the instruction that kills it. Data
literals are required and function literals refuse, as for
`named-data-buffer-v1`.

### Buffer owners whose callees run the known list queries

`--owner-runtime-profile named-data-buffer-known-query-callee-v1` admits an
owner whose stack buffers reach a callee that itself passes a 13-word array to
`08099CDC`, `08099D08` or `08099D34`:

```sh
python tools/match.py --root ../fftadecomp 0802C270 --owner-runtime-profile named-data-buffer-known-query-callee-v1
```

It is `named-data-buffer-v1` with two steps replaced. Data literals stay
optional; function literals and switches refuse.

* A callee that directly calls a pinned query root is inspected by the
  stack-buffer executor above instead of the leaf verifier, under the same
  pinned contract and the same premise of at most 13 nodes. The owner's
  aliases are then walked over that callee's instructions by the unchanged
  buffer walk, so every access through them is still bounded against the
  owner's frame.
* agbcc leaves the owner's pointers in R2/R3 when such a callee calls a list
  query. A call to a pinned family root (the three queries, the search
  `08099560` and the predicate query `08099544`) is summarized when owner
  aliases sit only in R2, R3 or R12. The bytes, extents and counts of every
  body the family can run are pinned, and four facts are checked on those
  bytes: no instruction reads or writes R3 or R12; the root writes R2 before
  reading it or reaching any jump, call, return or PC write; every direct BL
  stays inside the family; and every pool word is checked: an odd ROM, EWRAM
  or IWRAM word must name a family body, and an even ROM word or any EWRAM or
  IWRAM word refuses. R3/R12 aliases are returned unchanged; the R2
  alias is dead. That the thunks reach only the family's literal visitors is
  the hand-derived relation of the pinned bytes, recorded per family in the
  report, as in the contract above.

An alias in R0, R1 or LR at a family call, or a stack-passed pointer word,
refuses. A query call outside a callee run under the executor refuses whenever
any owner alias is live in an argument register (R0-R3, R12, LR) at the call,
because only the executor checks the 13-word R1 bound and forbids reading
R1-R3/R12 after the query. The report records
the contract, each executed callee, each family's identities and facts, each
summarized call with its dead and retained registers, and the explicit
conditions.


### Named data literals

For a known external object address, add an explicit mapping to the decomp
checkout's `config/data_symbols.json`, for example:

```json
{"g_tbl": "0x02009000"}
```

Names must be ordinary C identifiers, not function or call-helper names;
addresses must be eight-digit hexadecimal strings. Duplicate keys and malformed
mappings are rejected. The map supplies reviewed addresses, not guessed ones.
Only undefined external object/notype symbols with `R_ARM_ABS32` relocations
qualify. Each relocation must occupy a complete aligned word inside the function
and be loaded by a reachable PC-relative instruction. The word must be disjoint
from every reachable instruction byte. Trailing pools and branch-skipped middle
pools are supported; entering a pool as code or falling through it is rejected.
Signed addends are supported without address wrapping; self-function references,
overlapping relocations and unconsumed literal words are rejected.

The linker defines typed absolute objects without allocating their contents.
Each relocated word must equal its address plus addend; no other bytes may
change, and the entire linked function must still equal the ROM. This works
with the existing call and fixed-frame profiles. Data reports use
`elf-symbol-thumb-data-v1` or `elf-symbol-thumb-frame-data-v1` and bind both
function and data mappings, source, headers and the applicable control-flow
summary. Mapping changes invalidate cached evidence and interrupt mixed rebuilds.
A caller whose stack buffer also reaches a callee uses the typed-data buffer
schemas instead (see "Typed named data beside buffer calls").
These checks establish relocation fidelity, not the safety of dereferencing a
mapped address. No game data should be copied into the symbol map.

### ROM wait-state mirrors

The GBA maps the Game Pak ROM three times: at `0x08000000-0x09FFFFFF` and at
its wait-state mirrors `0x0A000000-0x0BFFFFFF` and `0x0C000000-0x0DFFFFFF`.
Only the access timing differs, so a mirror word names the same code or data as
the wait-state-0 address it folds to (`value & ~0x06000000`). Every rule that
classes a literal word as ROM, as code or as an address needing typed
provenance folds it first (`tools/rom_mirror.py`):

- the typed address domain `[0x02000000,0x09000000)` of the complete-owner,
  data-buffer, scratch-overwrite and private-frame callee rules;
- indexed code entries and function spans in the thunk literal rules
  (`verify_literal_bindings`, `verify_data_bindings`, the own-span rule and the
  switch span checks) and in the function-address check of the switch and
  block-copy inventories (`rom_mirror.names_entry`);
- the reserved runtime identities (the `_call_via_rN` table, `__udivsi3` and the
  other pinned runtimes) and every own-function check on a bound object value.

A mirror word is therefore refused wherever its wait-state-0 word is. An untyped
mirror word needs typed provenance, and a mirror of a function entry needs
canonical function provenance, which is only ever the exact Thumb entry.
`config/data_symbols.json` refuses a mirror address, so a typed object's base
is canonical. An addend can still carry the bound value into a mirror. The
complete-owner, data-buffer, scratch-overwrite and private-frame callee rules
refuse such a literal as outside their typed domain. The addressed
signed-runtime data rule and the plain `elf-symbol-thumb-data-v1` and
`frame-data-v1` relocations keep it as a typed binding, with its name and addend
recorded; the folded span checks still refuse a mirror of indexed code or of the
caller's own bytes. Rules that admit only RAM or the loaded ROM image already
refuse mirror words. A mirror of `0x09000000-0x09FFFFFF`, beyond the 16 MiB
image, folds outside the typed domain, as that range itself does.
`0x0E000000-0x0FFFFFFF` is the SRAM/flash bus, not ROM, and is never folded:
words there, and masks such as `0x0FFFFFFF`, stay numbers.

### Library units

Some library objects in the ROM were prebuilt with settings other than the
game's `agbcc -mthumb-interwork -O2`. The decomp records each such object as a
row of its `config/library_units.json`; the range is a ROM fact, so the table
lives with the decomp, like `config/data_symbols.json`. The kit owns the
closed set of toolchains a row may name and all the checks:

| toolchain | compiler | flags |
|---|---|---|
| `agbcc-O0-v1` | `$HOME/agbcc/gcc/agbcc` | `-mthumb-interwork -O0` |
| `agbcc-O1-v1` | `$HOME/agbcc/gcc/agbcc` | `-mthumb-interwork -O1` |
| `agbcc-O2-prologue-bugfix-v1` | `$HOME/agbcc/gcc/agbcc` | `-mthumb-interwork -O2 -fprologue-bugfix` |
| `old-agbcc-O2-v1` | `$HOME/agbcc/gcc/old_agbcc` | `-mthumb-interwork -O2` |

```json
{"units": [{"name": "agb_flash FLASH512_V130", "start": "0x0814189C", "end": "0x0814220C",
            "toolchain": "agbcc-O1-v1",
            "identity": [{"address": "0x0836CE28", "ascii": "FLASH512_V130"}],
            "proof": "0x0814195C", "evidence": "why this object was built so"}]}
```

The FLASH512_V130 bank-switch routine at `0814189C` writes four ordered bytes
to the cartridge command bus. Its `agbcc-O1-v1` report recompiles the
qualifier-stripped control, which drops the first unlock write. All three
native sector callers test for a 128-KiB device. IdentifyFlash's three ROM
setup records and its fallback describe 64-KiB devices, so those callers
skip the bank switch with the installed configurations.

SetReadFlash1 at `08141AB0` references its own Thumb entry, the adjacent
four-byte reader and the callback slot. Its unit verifier checks all three
bindings in both O1 literal pools before excluding the duplicate 12 bytes
and the two bytes of terminal alignment. It also replays the sector eraser's
64-byte local buffer, the callback publication and the two halfword writes.
The complete installer accounts for 62 ROM bytes.

Full-sector verification at `08141BE0` copies the 46-byte compare routine at
`08141BB0` and its two following alignment bytes into a 256-byte local.
The initialized 64-KiB flash descriptors select 4096 bytes per sector.
The copied routine returns zero on equality, otherwise the address of the
first differing cartridge byte. The four copied source literals in the O1
duplicate section are excluded from the 152-byte function extent.

The 152-byte size-limited entry at `08141C78` uses the same 48-byte copy.
Its program-and-verify caller preserves the unsigned byte count across the
sector program operation and forwards it to the local comparator. A count
of zero reads neither input. A difference just beyond the prefix is ignored.

ReadFlash at `08141B14` copies the 34-byte cartridge reader and two padding
bytes into a 128-byte local. The installed routine copies one byte per input
and output access, starting at the selected sector plus the caller's byte
offset. The game's header scan uses it to read 128 bytes into its own frame.

The same library unit compiles chip erase at `08141EB8` with
`--unit-toolchain agbcc-O1-v1`. Its six flash byte writes issue the chip-erase
command. All four setup records install the same callback and phase-3 wait.
The callback copies the four-byte reader into its 64-byte local buffer, polls
the first flash byte for `0xFF`, restores the WAITCNT low bits to three and
returns the wait result. The reader address remains published when the local
buffer expires. Stripping the six port qualifiers drops four writes and the
original wait returns `0xC003` on timeout with busy readback.

The sector programmer at `08142160` uses the same O1 library unit. IdentifyFlash
installs it for chip IDs `1B32` and `1CC2`. For sectors 0 through 15 it erases
one sector, reinstalls the local polling reader, and programs 4,096 bytes.
The original counter at `0200F374` decreases after each successful byte.
On byte-program failure it includes the byte whose write was issued and whose
poll failed. Invalid sectors and erase failures leave the incoming counter
untouched. The report assumes stable source bytes and the original exclusively
owned controller, timer and reader state during the synchronous operation.

The D4BF and fallback programmer at `08142000` copies the complete 36-byte
erase scanner into a 96-byte word-aligned stack buffer. It retries failed
erases or nonempty scans up to 81 times. A successful first attempt triggers
one additional erase, and a successful retry triggers six. The code discards
these additional erase results. It then replaces the first four bytes of the
local scan with the polling reader and programs the sector. Its O1 report
binds both copied-code boundary symbols, five direct calls and the progress
halfword. An invalid sector or exhausted retry loop leaves the counter intact.

The 154-byte flash ID reader at `081418C0` installs a four-byte reader in its
stack buffer. It enters ID mode with AA/55/90, reads the device byte followed
by the maker byte, and exits with AA/55/F0/F0. Both delays count 20,000 steps
in the same local halfword. At O1, removing the local qualifier puts the
countdowns in a register. Removing the port qualifiers drops the two initial
AA writes and the repeated F0. The three diagnostic builds and the original
bus and stack access sequences are checked separately.

* A row has exactly these keys. Addresses are canonical `0x%08X` text. The
  range is even, starts and ends on `config/functions.json` boundaries, holds
  at least two index functions (a unit is a library object, never one
  function), and no index function straddles it; every function inside is
  Thumb. Rows never overlap, and names are unique.
* `identity` holds at least one item the tool re-reads from the ROM: an
  `{address, ascii}` string of at least 8 characters, such as a library
  version string, or an `{address, size, sha256}` digest of at least 16
  bytes. An `ascii` item must be a whole C string: followed by a NUL and
  not preceded by a printable character. Two rows may not use
  overlapping identity bytes. A mismatch refuses the table. Neither form is
  checked to belong to the range: an `ascii` item is any such string at that
  address, and a digest of the span binds the row to this ROM. Which library
  a range is remains review evidence.
* `proof` is an index function inside the unit. `status.py` reports the row
  as needing attention unless that function is verified with the unit's
  toolchain and, compiled with the default toolchain, gives a different
  relocatable function (different `.text`, `.text` relocations or symbol).
  A row whose proof also builds under the default toolchain is reported as
  stale.

`match.py --unit-toolchain <id>` verifies an address with its unit's
toolchain. It is refused outside a unit, for a different unit's toolchain,
together with `--cc`/`--flags`, other toolchain options or non-default WSL
options. Unit toolchains support ordinary Thumb leaf, frame, direct-call, named-data
and function-address reports. The dp-bit packer supports its unit-bound logical
right-shift proof. The dp-bit constructor and component adder, fp-bit and dp-bit multiplies, and m4a memory command have their
own unit-bound proofs.
Below `-O2` agbcc also copies every literal-pool word into `.rodata`, where
nothing refers to it. Such a section is first authenticated with the
existing compiler-orphan prerequisite, then removed; the remaining `.text`,
its relocations and the function symbol must be unchanged. The excluded
bytes earn no ROM credit, and the report records the authentication.
The `* unit orphan constants:` line carries the prerequisite's record as the
prerequisite issued it. That record describes the original object, so its
`section_exclusion_performed` is `false` and its contract lists exclusion as
still required. The removal is the unit build's own statement beside it:
`contract`, `excluded_sections`, `section_exclusion_performed: true` and the
digests of the object before and after. The library unit rule of the
saved-report check (`report_matches`) refuses the line when the nested flag
is not `false`, when the unit flag is not `true`, or when `contract` is
missing or is not the fixed sentence `library_units.ORPHAN_CONTRACT`. That
rule reads nothing else in the line: `excluded_sections`, the digests and the
rest of the nested record are compared only against a fresh compile, which
`match.py --check-report` runs over the whole report.

The prerequisite admits two shapes of unit objects, and records each in its
inventory:

* A call through a function pointer, `bl _call_via_rN`. The name must be one
  of the ordinary call path's runtime helpers (`match.RUNTIME_HELPERS`,
  `_call_via_r0` to `_call_via_r14`), and the call is bound to the ROM: the
  ROM's BL at the call site lands on that helper's address, and the ordinary
  path's thunk check accepts the code there as `bx rN; mov r8, r8` for the
  same N. `call_thunks` lists each site, helper and thunk address with the
  ROM's SHA-256. Any other call name than `func_XXXXXXXX` or a runtime helper
  is still refused, and an address of a thunk is never data.
* One trailing alignment halfword. `as` pads `.text` to a word, so a function
  whose symbol size is 2 mod 4 is followed by one `c046` (`mov r8, r8`). It is
  admitted only when `.text` is exactly the symbol plus that halfword. It is
  not function bytes: the reached-instruction and literal walk, the text
  relocations and the owner's indexed span all stop at the symbol size, so a
  branch, PC-relative load or relocation that reaches it is refused, and a
  named-data or function address inside it counts as the owner and is
  refused. `alignment_fill` records its offset and bytes;
  `complete_text_bytes` is the symbol size. The ROM is compared over the
  indexed span only, so its own padding after the function is not read.
  Any other trailing bytes, two halfwords, or a halfword after a function
  whose size is a multiple of 4 are refused.

The fixed-O0 selector shares the prerequisite, so the alignment halfword is
admitted there too; its native linker still refuses `_call_via_rN` calls.

Inside a unit the default toolchain still verifies a function, but only when
the unit's toolchain emits the identical relocatable function: the same
`.text`, the same `.text` relocations (to named external symbols or the
function itself) and the same symbol. Otherwise
`match.py` refuses and points to `--unit-toolchain`. This keeps every
function in a unit consistent with its unit's toolchain while the specialised
profiles keep their fixed default toolchain. Outside every unit, any other
toolchain or flags are exploration: `match.py` prints the diff when the
object compiles and links, writes no report, and the verdict is
`NOT VERIFIED`, never a match; a saved report whose
`* compiler:` line names other flags is refused. The explicit fixed-O0
orphan-constant selector is admitted only inside an `agbcc-O0-v1` unit: a
run or a saved report of it outside every unit, or inside a unit built with
another toolchain, is refused.

A unit report adds `* library unit:` (the canonical row), `* unit toolchain:`
and `* unit compiler SHA-256:`, and `* unit orphan constants:` when a
`.rodata` was excluded. Validation requires the current row, the same
compiler binary hash and the unit's compiler line. `status.py --verify`
and `rebuild.py --compiled` replay unit reports with their
`--unit-toolchain`, and the status block
lists each unit's functions apart from everything outside units. A unit
may lie at or above `0x08150000`; its row then counts its verified late-ROM
functions, which the block counts among the late-ROM spans and not in the
main totals, and the row for everything outside units still counts only the
main index. The
saved-report check recompiles a function that calls through `_call_via_rN`;
for a unit report it compiles with the report's unit toolchain and removes
the authenticated orphan constants first, as `match.py` does, and every
other report keeps the default toolchain. Without a
table, only the default toolchain verifies.

`old_agbcc` must be pret/agbcc's `-DOLD_COMPILER` build: the tool refuses a
binary that accepts `-fprologue-bugfix`, which only the new compiler has.
`make -C gcc old` in a tree that already built `agbcc` relinks the new
objects, so build it from a clean tree (see "Reproducing the reference
agbcc").

`agbcc-O2-prologue-bugfix-v1` is the default compiler and flags plus
pret/agbcc's `-fprologue-bugfix`. Without that option, `far_jump_used_p` in
`gcc/thumb.c` returns a far-jump flag cached while reload computes the frame
offsets, before branch lengths are known. So a leaf that saves no low register
but has a conditional branch also pushes `lr` and returns by popping it into
a free low register for `bx`. With the option the prologue scans the final
jumps again, and such a leaf returns by `bx lr`. Reload still laid out its
frame as if `lr` were pushed, so such a leaf loads a stack-passed argument 4
bytes above where it lies (`ldr r0, [sp, #4]` with nothing pushed, for the
fifth argument): a ROM leaf that reads its stack arguments correctly without
saving `lr` was not built with this toolchain. A function that saves a low
register or calls saves `lr` either way; inside such a unit the consistency
check admits its default-toolchain report when the two objects are identical.

A decomp whose table names `old-agbcc-O2-v1` needs `old_agbcc` installed to
verify any function in that unit. Default-toolchain reports there are
admitted only through the consistency check, which compiles with
`old_agbcc`, so without it they are refused too. Unit reports bind the
compiler binary's hash, so they validate offline only where that binary is
installed. Library units need a POSIX host: the compiler is hashed and
probed on the host, not through WSL.

Other audited runtime calls inside a unit require object agreement with the default
toolchain. The verifier checks identity bytes and boundaries. The maintainer supplies
the evidence that a row covers a whole library object.

For dp-bit `__make_dp` at `0x08143958`, `--unit-toolchain old-agbcc-O2-v1`
authenticates the 3,552-byte library unit and the original 38-byte function.
The float extension at `0x08144350` passes the fraction in R3 and the word at
entry SP. The constructor copies these words, classification, sign and exponent
into its private 20-byte record. The original packer reads those five words.
The return restores LR into R3, adjusts SP and branches to R3. Replay binds the
single Thumb call relocation and excludes the compiler's two-byte alignment NOP
from the function extent. Native numerical tests cover signed zero, NaN payloads,
infinities, normal rounding ties and the original packer's truncated subnormals.

For dp-bit `_fpadd_parts` at `0x08142E10`, the same unit selector verifies
all 624 bytes and 302 reachable instructions. It checks two original Thumb
relocations to `__negdi2` and an ABS32 relocation to the fixed RAM record at
`0x03005E50`. Both original callers unpack into distinct component records,
call the helper and pack the returned record. Subtraction toggles the second
sign before the call. The helper can return either input, the output, or the
fixed record for opposing infinities. Only the output receives writes. When
the packer reads the fixed record, its five words are runtime inputs.

For dp-bit `__muldf3` at `0x081430F0`, the same unit selector checks the
684-byte function, its two unpack calls, four compiler-generated wide integer
products, final pack and fixed RAM literal. Two original conversion functions
contain three calls to the public binary64 entry. Zero times infinity selects
the RAM record at `0x03005E50`; the packer reads fields according to its
runtime class. Finite inputs use the original four-limb multiplication and
guard-bit rounding. The native tests also cover the historical packer's
truncation when a result falls in the subnormal range.

For fp-bit `__mulsf3` at `0x08143CEC`, `--unit-toolchain old-agbcc-O2-v1`
checks the original compiler-generated `__muldi3` call, two unpacks, one
pack and the mapped NaN-record literal. It verifies the 171-instruction CFG,
the frame on reached returns and the callee argument effects. Paths that
read the fixed 16-byte NaN record assume those four words are readable.
The report binds the compiler, unit, indexes, named data and ELF objects
and replays the source. The proof concerns machine behavior on reached paths.

For MusicPlayer2000's memory command at `0x0814636C`, combine
`--unit-toolchain old-agbcc-O2-v1` with `--switch-data-profile m4a-engine-track-thunks-v1`.
The original ELF supplies the 18-case table, mapped callback slot and canonical
r2 thunk. On engine entry, r1 names one of the 25 tracks registered by the
three ROM player descriptors, and the active stack is disjoint from the callback
word. The proof checks all stores on paths to the callback against those premises.
The indirect target must return under the ordinary ARM ABI. The saved report
binds the unit, compiler, registrations and engine code and recompiles the source.
The engine entry premise does not cover arbitrary external calls.

### Named Thumb function addresses

The separate `elf-symbol-thumb-function-addresses-v1` profile admits
zero-addend `R_ARM_ABS32` literals referring to canonical `func_XXXXXXXX`
names. The undefined symbol must be global and have function or notype ELF
type, with a zero undefined value and no duplicate named symbol. Its even
address must identify exactly one Thumb entry in `config/functions.json`,
fit inside the ROM, and lie outside the caller. Function names cannot be
laundered through `config/data_symbols.json` or an older proof profile.

The linker defines an absolute Thumb function symbol, not an object. Both
the linked symbol value and the complete literal word must equal the mapped
address with bit zero set. Nonzero addends, weak or local symbols, local
functions, ARM targets, runtime call thunks, veneers and unresolved symbols
are rejected. Each function literal must be an aligned word loaded by reachable
PC-relative code and must not overlap code or another relocation. The existing
full-symbol and linker-modification checks still apply.

Version 1 supports frameless callers with ordinary direct Thumb calls and
optional named object literals. It does not admit fixed stack frames, buffer
proofs, indirect calls or jump tables. Push/pop register saves do not by
themselves constitute a fixed stack frame. Existing leaf, call, data, frame
and buffer schemas retain their existing requirements.

Fixed-frame callers use `elf-symbol-thumb-frame-function-addresses-v1`.
They must pass the existing constant-frame, bounded-access, stack-alias and
balanced-return checks, as well as the same typed literal checks. Reports bind
the separate schema and require the verified stack-frame summary. Dynamic or
unbalanced frames and stack aliases escaping across calls remain rejected.

Reports bind source and headers, the function mapping, any used object mapping,
and a canonical manifest of call, object and function-address bindings.
The manifest and complete caller bytes carry a versioned proof fingerprint.
Report validation replays the CFG, exact mapped caller extent, literal loads,
target mappings and literal values against the current local ROM. Missing ROM,
stale inputs, malformed or duplicate metadata and changed proof contents reject
the report. New-profile metadata cannot be attached to an older schema.
Verification also rejects input changes before report or byte emission.

This profile proves relocation fidelity, not callback ABI compatibility,
callback behavior or whole-program memory safety. Callback declarations and
registration contracts still require independent source and ROM review.

### Audited unsigned division runtime

The separate `elf-symbol-thumb-udivsi3-v1` profile accepts natural unsigned
32-bit division compiled to `__udivsi3`. This arithmetic runtime is not an
indirect `_call_via_rN` thunk. Version 1 admits only frameless Thumb callers
with one or more such calls and optional ordinary mapped direct calls.
Fixed frames, buffer proofs, runtime thunks, indirect transfers, switches,
callback literals and named object relocations remain excluded. This profile
does not by itself verify a larger caller combining those features.

The explicit companion `--unsigned-quotient-profile positive-constant-frame-v1`
uses schema `elf-symbol-thumb-udivsi3-positive-constant-frame-v1`. It requires
a real fixed caller allocation, balanced stack/save/return provenance and
the existing bounded stack-alias checks, with unchanged nonzero constant
divisor facts. It admits optional ordinary mapped direct calls, including
outgoing word arguments, while retaining the exclusions above for other
runtime profiles, switches, object relocations and buffer proofs. It requires
the fixed approved Thumb toolchain and fresh source compilation on report
replay; a forged source digest cannot replace canonical ELF provenance.
The default profile remains frameless.

The accepted runtime identity is `agbcc-thumb-udivsi3-v1`: the entire 120-byte
Thumb function at `[0x08142AB0, 0x08142B28)` and its complete two-byte `__div0`
dependency at `[0x0814274C, 0x0814274E)`. Their pinned SHA-256 digests are,
respectively,
`b01be100af59274950038e7cfbf7d5a68defe1a607369f88634aeb3c9453e408` and
`abd49ec8111be1f55319f91a44d26daaf5abd7567c169a61abf6c0b031d4b31c`.
The only dependency call is the Thumb BL at runtime offset `0x70`.
Both current ROM bodies and exact, unique, nonoverlapping mapped Thumb spans
are checked on compilation and report replay. Report-supplied hashes cannot
substitute a different implementation.

Local `agbcc/libgcc/lib1thumb.asm` selections `L_udivsi3` and `L_dvmd_tls`,
preprocessed and assembled using that tree's libgcc Makefile recipe, produce
complete ELF function symbols identical to those 120-byte and two-byte ROM
bodies when `__div0` is typed-bound to its Thumb address. This establishes
identity for the audited source variant, not the provenance of an arbitrary
installed libgcc archive. Neither runtime body is copied into the caller.

Each runtime relocation must be a canonical zero-expression `R_ARM_THM_CALL`
against one zero-valued undefined global function/notype symbol named
`__udivsi3`. The linked symbol must be global, absolute, function-typed and
equal to `0x08142AB1`. Noncanonical BL addends, alternate names, addressed
aliases, pointer/object forms, extra text, veneers and unexplained linker
changes reject. The existing full-caller-symbol comparison still applies.

At every division site the existing CFG constant analysis must establish
one concrete nonzero `u32` divisor in `r1` on every incoming path. It preserves
MOV constants and register copies, intersects equal constants at joins and
invalidates caller-clobbered values across calls; it is not range analysis.
Unknown, zero or unequal merged divisors reject. The audited runtime consumes
`r0` and `r1`, returns the unsigned quotient in `r0`, preserves its saved
registers and uses no incoming stack arguments. Its zero-divisor path remains
part of the checked identity but does not make C division by zero defined.

Reports contain a canonical exact-key `calls`, `runtime`, `divisors` manifest.
Every reachable BL is accounted for, with exactly one ordered divisor record
per runtime site. Source/headers, mapping, complete caller bytes, manifest and
schema are bound; replay recomputes the CFG facts and checks the current ROM
identities. Missing, duplicate, stale or recomputed-but-invalid evidence
rejects. Reserved runtime addresses cannot be relabeled as ordinary calls
under old schemas, even after all division metadata is removed; the shared
CFG verifier and buffer/function-address routes enforce that exclusion.
Existing non-runtime schemas, fingerprints and default binding APIs are
unchanged. Runtime binding proves identity and ABI compatibility, not that
an arbitrary source spelled `/`; natural source still requires plausibility
and independent review.

### Audited signed quotient with positive constant divisor

The `elf-symbol-thumb-divsi3-positive-constant-v1` profile accepts canonical
compiler-generated `__divsi3` calls with a CFG-proven positive signed32 constant
divisor. It allows arbitrary signed32 dividends: a divisor in `1..0x7FFFFFFF`
excludes division by zero and `INT_MIN / -1`. Ordinary mapped direct Thumb
calls and register PUSH/POP saves may coexist. Explicit frames, stack aliases
or arguments, buffers, switches, indirect thunks, callbacks, named object
relocations and other arithmetic runtime profiles remain excluded.

One guarded local jump table may coexist, under schema
`elf-symbol-thumb-divsi3-positive-constant-switch-v1` (on the default path) or
`elf-symbol-thumb-divsi3-positive-constant-frame-switch-v1` (with the framed
selector below). The table is the default switch path's guarded dispatch, derived
from the bytes by `switch_layout` with forward cases only. Its case edges are part
of the closed CFG on which the positive-constant divisor pass runs, so a divisor
that joins different constants across cases still refuses. The quotient manifest
gains a `switch` descriptor. Every replay rechecks it against the bytes, source
replay also requires the fresh ELF's switch relocations to equal it, and the
report carries no separate switch evidence. Data, function literals, thunks and
other runtimes still refuse beside a switch, and a frame still needs the framed
selector. `division_switch_profile.POLICY.enabled = False` restores the old
refusals.

The explicit companion `--signed-quotient-profile positive-constant-frame-v1`
uses schema `elf-symbol-thumb-divsi3-positive-constant-frame-v1`. It requires
an allocated caller SP frame and reuses the complete native CFG, balanced
stack, saved-register/return, stack-alias and literal checks before proving the
same positive constant divisors. Its exact manifest also requires `frame:true`;
source/ELF replay and status verification retain this selector. Default and
standalone quotient behavior stay unchanged. Ordinary calls retain only the
structural returning-call ABI premise. This diagnostic support supplies no
whole-callee, C admission, match, or exhaustive inventory proof; an instruction
count correction alone leaves `inventory_complete` false.

The pinned `agbcc-thumb-divsi3-v1` identity is the complete 146-byte Thumb
function `[0x081426B8,0x0814274A)`, SHA-256
`80b13b14c17b297e6c92a50aeddcacdffbe951729bcb1290e205055950655884`, and its
two-byte handler `[0x0814274C,0x0814274E)`, SHA-256
`abd49ec8111be1f55319f91a44d26daaf5abd7567c169a61abf6c0b031d4b31c`.
Exact unique nonoverlapping Thumb mappings, current ROM bytes and the dependency
BL at helper offset `0x8A` are checked. External alignment is not part of either
symbol. The zero handler's machine behavior does not define C division by zero.

Each canonical zero-expression `R_ARM_THM_CALL` must reference one zero-valued
undefined global FUNC/NOTYPE `__divsi3`. Typed linking binds it only to absolute
Thumb FUNC `0x081426B9`. Addressed/interior aliases, objects/addends, runtime
address literals, extra functions/text, veneers and unexplained byte changes
reject. Old schemas do not grandfather addressed signed-quotient calls.

A profile-local constant pass converges over the validated CFG before testing
call obligations. It supports unconditional Thumb16 MOV/MOVS immediate/copy and
constant LSL immediate with u32 wrap, retaining only equal facts at joins.
Other writes kill facts; calls kill caller-saved facts. This proves both MOV100
and MOV180/LSL1=360 without widening other profiles or assuming a dividend range.
It does not prove general C memory safety, caller termination or callee semantics.

Reports contain exact canonical `runtime`, `calls`, `divisors` metadata. Every
signed-schema replay **freshly compiles captured source/headers** under the fixed
approved `agbcc -mthumb-interwork -O2` configuration, revalidates the original
canonical ELF symbols/relocations and typed complete link, compares the derived
manifest and full body with the saved/current ROM, and rechecks all inputs.
Fingerprints and linked bytes alone cannot distinguish a canonical compiler
alias from a forged report around addressed source. Replay therefore requires
the local toolchain and cannot accept a cache-only result. It is guarded against
reentry, uses 120-second per-command limits with owned POSIX process-group
cleanup, and removes its own disk-backed temporary artifacts on all exits.
Signed-schema replay fails closed on non-POSIX hosts, including native Windows.

Activation requires one immutable selected toolkit/game source-report-map pair
to pass the full joint verification gate. Keep the old selected pair until that
exact new pair is available; separate repository updates are not atomic, and
arbitrary latest-tool/latest-game combinations are not an activation contract. Existing
addressed callers must be explicitly corrected and independently byte-verified;
do not enable these exclusions against an unmigrated selected game snapshot.
The default signed-quotient path has no addressed-source exception or automatic
rewrite. The separate explicit addressed-runtime selector below makes no numeric
quotient claim.

### Audited signed remainder runtime

The separate `elf-symbol-thumb-modsi3-s16-v1` profile accepts natural signed
remainder compiled to `__modsi3`. Every runtime call requires a signed-16-range
dividend in `r0` and a nonzero signed-32 divisor in `r1`. This excludes both
division by zero and the `INT_MIN / -1` overflow pair. Ordinary direct Thumb
calls and PUSH/POP saves are supported; explicit stack frames, stack aliases,
buffer proofs, thunks, switches, function-address relocations and unsigned
runtime mixing remain excluded.

The complete runtime at `[0x08142950,0x08142A1E)` is pinned to SHA-256
`e29c5cee2bafd4fcf3d248a70964d363a3222d67d3eac9031acc95247242fc53`.
Its two-byte zero handler at `[0x0814274C,0x0814274E)` has SHA-256
`abd49ec8111be1f55319f91a44d26daaf5abd7567c169a61abf6c0b031d4b31c`.
The dependency BL and exact, unique, nonoverlapping Thumb mappings are checked.
The caller must also match its entire unique mapped ROM span. A runtime alias
requires a unique undefined global zero-valued function/notype symbol and a
canonical zero-expression Thumb BL relocation; typed linking and complete
symbol comparison remain mandatory.

The operand pass intersects facts at CFG joins and converges across backedges
before checking calls. Thumb16 ASR-immediate 16 establishes the signed range;
MOV/MOVS and ADD/ADDS-zero preserve supported facts. Other writes invalidate
them. An adjacent register-zero CMP and BEQ/BNE establishes nonzero only on
the appropriate edge when the comparison is the branch's sole predecessor.
Coincident branch/fallthrough destinations establish no guard. Calls discard
caller-clobbered facts; callee-saved facts survive only under the ordinary ABI
summary. This proves the restricted operand domain, not arbitrary C
definedness, memory safety or termination.

The canonical manifest contains exactly `runtime`, `calls`, `operands` and
`data`. Replay checks current source/headers, mappings, complete caller and
runtime bytes, rederives the CFG facts, and rejects malformed, duplicate,
missing or rehashed-but-invalid evidence. Signed markers under weaker schemas
are rejected.

Named data is a deliberately conservative subset: every reachable PC-relative
literal valued in `[0x02000000,0x10000000)` needs exactly one mapped-data record.
Both its named base and addend result must be in `[0x02000000,0x04000000)` or
the loaded ROM range; runtime and self references are forbidden. I/O, video,
SRAM and unloaded ROM-mirror values therefore fail, as do address-shaped
scalar constants without an eligible binding. This is a restricted literal
contract, not a claim that integer values recover pointer or original
relocation provenance. Fresh compilation separately verifies actual ELF
relocations. Removing data records and recomputing hashes cannot evade this
subset.

Existing explicit `func_08142950` calls retain machine-helper semantics,
including possible zero divisors, rather than acquiring the C `%` contract.
Only legacy calls-v1/frame-calls-v1 reports reaching that runtime trigger
compiler-backed replay. It captures the fingerprinted source/header tree,
preprocesses and checks dependencies, compiles with default toolchain options,
then verifies canonical addressed relocations, complete linked bytes,
plausibility and frame classification. Original and captured inputs are
rechecked, and recursive replay is rejected. No report-supplied object,
compiler command or source regex establishes provenance.

This compatibility path requires the installed default compiler and binutils
during replay and trusts their normal search environment, as fresh compilation
already does; it is not toolchain attestation. Other legacy reports retain
their existing replay path. A byte-identical `%` replacement cannot become an
addressed-helper report merely by deleting signed metadata. Zero-handler
machine behavior does not make C `% 0` defined.

### Explicit conditional addressed signed-runtime calls

`match.py --addressed-signed-runtime-profile addressed-signed-runtime-v1`
admits actual direct calls named `func_081426B8` and/or `func_08142950`, including
their mixed caller. The source contract is a signed32 word view of the actual
two input registers and returned word, such as
`s32 func_08142950(s32 numerator, s32 denominator);`. The original historical
formal types are not asserted. Every call is conditional on returning and
obeying the ordinary r4-r11/SP preserving ARM ABI. No numeric division or
remainder result theorem, operand-domain theorem, zero-divisor semantics,
universal termination or transitive ordinary-callee equivalence is granted.

This selector checks authentic complete helper and shared zero-hook bytes,
dependency calls, and both exact unique nonoverlapping function indexes. It
retains complete caller CFG and literal ownership, saved-register/SP/entry-LR
restoration, canonical original ELF call relocations, and the linker's exact
modification surface. Ordinary indexed direct calls and scalar fixed frames are
supported. Local stack aliases, buffers, callbacks, address literals, data or
function relocations, switches and other runtime compositions are excluded.
Compiler-generated `__divsi3`/`__modsi3` aliases remain outside this route.
Default and numeric selector restrictions are unchanged.

Reports bind source and headers, ROM, all three input snapshots, producer
sources, original/linked ELF and assembly hashes, and the fixed toolchain's
current executable hashes. Status verification restores the explicit selector;
report acceptance freshly compiles the captured source and reruns all checks.
Stale or mixed reports cannot substitute saved bytes for that replay. These
hashes record the executables used, not a platform attestation.

The separate opt-in
`--addressed-signed-runtime-profile addressed-signed-runtime-readonly-word0-v1`
adds only the existing read-only incoming word0 ABI contract: entry SP+0 must
provide one readable aligned 4-byte incoming ABI word, with unknown contents.
Caller allocation and readability are explicit premises. At least one reached
canonical Thumb word load must read exactly that word after accounting for the
saved and allocated frame. Reports bind the exact read sites/encodings, this
conditional premise, the entry-policy implementation and current Python,
Capstone and native tool hashes. Verification freshly checks the same selector
and runtime. Entry writes, other incoming words, unaligned or narrow entry
accesses, stack-address materialization and alias escapes remain excluded, as
do buffers, callbacks and other runtime compositions. This does not prove the
loaded value, allocation extent, numeric arithmetic or historical formal types.
The base addressed selector retains its incoming-stack-read refusal.

The separate opt-in
`--addressed-signed-runtime-profile addressed-signed-runtime-data-v1`
adds existing typed named-data linking to the conditional addressed-call ABI.
It requires actual original `R_ARM_ABS32` relocations against unique undefined
global object symbols in `config/data_symbols.json`. Original signed32 addends,
alignment, nonoverlap and complete ownership are checked. Linked symbols must
retain their absolute object type and mapped base, and each linked word must
equal that base plus its original addend. Only original call and data relocation
bytes may change during linking; the entire linked body must equal the ROM.
Every data word must be reached by a PC-relative pool load outside code, and
every reached address-domain word must have that typed provenance. Indexed code
and canonical call thunks cannot be relabelled as data.

Data identity supplies no physical readability, allocation, pointee type,
memory safety or C semantic facts. No numeric division/remainder or zero-case
theorem is added. This selector retains the complete CFG and frame/return checks
and excludes local buffers, stack aliases, incoming stack words, callbacks,
function literals, switches and other runtime compositions. It requires actual
data bindings; the base and read-only selectors keep their existing exclusions.
Reports bind the typed original addends, current data snapshot, actual producer
sources, Python/Capstone and native tool hashes. Acceptance rebuilds the original
ELF and rederives the bindings and complete linked body; status and publication
restore this distinct selector. Changes to inputs, tools or producer sources
invalidate the evidence.

The separate opt-in `addressed-unsigned-runtime-readonly-word0-v1` composes the
same word0 contract with the explicit unsigned runtime calls. It admits only
`func_08142AB0`/`func_08142B28`; signed and mixed calls, data, buffers and
callbacks stay with their own selectors. At least one reached canonical Thumb
word load must read entry SP+0. Entry writes, other incoming words, narrow or
unaligned entry accesses, stack-address materialization and alias escapes still
fail, and the base unsigned and unsigned native-buffer selectors keep their
incoming-stack-read refusal. Caller allocation and readability remain explicit
premises; loaded values, numeric results and historical formal types are not
proved.

Two four-word selectors use the existing read-only contiguous incoming-word
contract (`thumb-readonly-entry-stack-words-v1`) with exactly entry SP+0 to
SP+12. `addressed-integer-runtime-readonly-four-words-data-v1` is the four-word
sibling of `addressed-integer-runtime-readonly-three-words-data-v1`: explicit
mixed signed and unsigned runtime calls and actual typed data.
`compiler-signed-runtime-readonly-four-words-numeric-mmio-data-v1` adds the same
contract to `compiler-signed-runtime-numeric-mmio-data-v1`: compiler-emitted
signed runtime names, reached numeric MMIO literals and optional typed data.
Every declared word needs an actual reached canonical `ldr Rt, [sp, #imm]`.
Reads of other words, entry stores, narrow or address-forming entry accesses and
alias escapes fail. Caller allocation and readability are explicit premises, and
the loaded values are unknown. The reports bind the incoming-word implementation
with the other data producers. The base and three-word selectors keep their
boundaries.

The separate opt-ins `addressed-signed-runtime-thunks-v1` and
`addressed-signed-runtime-thunks-data-v1` compose the explicit
`func_081426B8`/`func_08142950` calls with compiler-emitted canonical
`_call_via_rN` callback calls. The data variant adds the typed named-data linking
above and requires actual data; the base variant excludes address literals. Each
selector needs at least one runtime call and one thunk call, and any number of
thunk registers may appear. Each thunk's `bx rN; nop` bytes and its two-byte
indexed owner are authenticated, and the original ELF must name it through the
compiler-emitted relocation. On every CFG path to a thunk call, the last write of
the target register must be a full-word `ldr` from memory through a base other
than PC or SP. This is a must-analysis over the closed CFG, and every call clobbers
r0-r3, r12 and LR. A constant, PC literal, stack word, entry value, register copy
or narrower load refuses. A Thumb `ldr` writes only r0-r7, so only those targets
can pass; `_call_via_r8` to `_call_via_r12` always refuse. The report records
each thunk site with its reaching load sites. No SP materialization is admitted,
so no target or argument carries a local address. The callee stays opaque: it is
assumed to return and to obey the r4-r11/SP preserving ARM ABI, as for the other
thunk selectors, and no callback identity, value or effect is claimed.

These two selectors also admit agbcc's same-owner long `bl` jumps. The
restoring-frame proof re-proves them, and the report records them as
`local_long_branches`; the other addressed selectors still refuse them. Fixed Thumb
frames with direct aligned SP words are admitted, as in the base selector. Sources
follow the `unsigned-divmod-thunks-v1` rules: runtime, call-via, asm-label, alias
and weak spellings are reserved for compiler emission, and the object defines only
its caller. Still excluded: local buffers passed to callbacks, compiler-emitted
`__divsi3`/`__modsi3` names, unsigned runtimes, switches, function literals and
incoming stack words. The r2 and r3 callback selectors keep their fixed producer
shapes.

The default path admits compiler-emitted `__divsi3`/`__modsi3` beside canonical
thunks. Its generic call binding still refuses a signed runtime next to a
`_call_via_rN` call, because that walk proves neither where a thunk's target
came from nor that no local address reaches it. On that refusal, a run with no
selector, the fixed toolchain and no library unit, whose original object names
both a compiler signed runtime and a thunk, is re-verified under
`compiler-signed-runtime-thunks-data-v1` (schema
`elf-symbol-thumb-compiler-signed-runtime-thunks-data-v1`). That proof
composes three existing ones: the compiler-runtime binding of
`compiler-signed-runtime-data-v1` (original compiler-emitted names, explicit
runtime identifiers refused in the preprocessed C, pinned runtime bodies);
everything `addressed-signed-runtime-thunks-data-v1` checks (target loads, no
SP materialization, authenticated thunks, local long branches, source
namespace), with actual typed data; and the unsigned runtime binding of the
explicit integer selectors, which neither of the other two has. Beside at least
one signed runtime, the compiler's `__udivsi3`/`__umodsi3` bind to
`0x08142AB0`/`0x08142B28` with their pinned identities. Unsigned runtimes
alone are neither routed nor admitted, and the other compiler selectors keep
their signed-only names. The data-free shape (a callback read from an incoming
object, as in `080178A4`) stays excluded: it is routed, then refused with
`compiler runtime thunks require actual typed data`. The report prints the
compiler runtime, thunk callee and named data premises. A refused route keeps
the plain refusal first: `<plain refusal>; compiler signed runtime thunks:
<reason>`. Status
replays the report by naming that selector, which also works by hand.
`addressed_signed_runtime_profile.COMPILER_THUNKS_POLICY.enabled = False`
restores the plain refusal.

### Guarded local Thumb switches

The separate `elf-symbol-thumb-switches-v1` profile admits one compiler-emitted
local word table. The selector must be checked by adjacent `cmp; bhi default`
instructions before the dispatch, or by `cmp; bls dispatch; b default`.
The unsigned bound is an immediate from 0 through 255. The dispatch is exactly
the five Thumb instructions that shift that selector left two bits, load the
table address from a PC-relative literal, add the index, load a case address,
and move that address into PC. Register relationships and effective word
alignment are checked. The pointer and table are adjacent to the dispatch,
apart from at most one zero alignment halfword.

The pointer word and every table entry require `R_ARM_ABS32` relocations against
the unique unnamed, local, zero-valued `.text` section symbol. No arbitrary
local-label relocation is accepted. Addends are in-symbol section offsets;
linked words must equal the caller address plus that offset. Case addresses
are **even local Thumb instruction addresses**, not odd external function
pointers. The table has exactly bound-plus-one entries, all targeting
instructions inside the complete caller. A case may precede the dispatch (agbcc
shares a `p += 2` block at a loop top this way) but may not land on or between
the comparison and the table's last word; the CFG still refuses a target in a
literal word or in the middle of an instruction, and walks the reached block like
any other. Exactly eleven schemas admit this, all through `verify_switches`:
`elf-symbol-thumb-switches-v1`, `elf-symbol-thumb-switch-data-v1`,
`elf-symbol-thumb-switch-data-v2` (multiple data), `elf-symbol-thumb-switch-data-u16-scalars-v1`,
`elf-symbol-thumb-switch-data-u16-scalars-fixed-frame-v1`,
`elf-symbol-thumb-switch-typed-outgoing-frame-v1`, the two fixed-pool
function-literal schemas `elf-symbol-thumb-switch-data-u16-scalars-functions-v1`
and `elf-symbol-thumb-switch-data-u16-scalars-functions-frame-v1`, and the three
fixed-pool thunk schemas `elf-symbol-thumb-switch-data-thunks-v1`,
`elf-symbol-thumb-switch-data-thunks-frame-v1` and
`elf-symbol-thumb-m4a-engine-track-thunks-v1`. The opt-in is
`allow_backward_cases=True` in `selected_switch_layout`, `verify_switches` and
`verify_leaf_instructions` (`backward_switch_cases=True`, passed by `verify_switches`
and the u16-scalar replay in `match.py`). `switch_layout` defaults to the forward
rule, so every other consumer keeps it: the inventory and owner-graph discovery in
`analyze.py`, the software-double, thunk-pool, BIOS and named-data buffer,
owner-graph, watched-switch and multiple-switch profiles, and
`verify_leaf_instructions` itself unless a caller passes the flag. The preloaded and
switch-constants profiles have their own layout rules. The schemas are not bumped:
an older kit refuses these inputs rather than accepting them.
Duplicate case targets are allowed.

The CFG reserves the pointer and table as data before decoding cases. It
derives switch successors internally from the verified bytes and relocation
records, never from a trusted target list. Every case and default must satisfy
the existing return and stack-balance checks. Predecessor checks prohibit
entering the guard without its comparison or bypassing the in-range edge into
any dispatch instruction. Every relocation and dispatch must be reachable.
These checks establish bounded local control flow, not termination.

Version 1 permits ordinary mapped direct Thumb calls under the unchanged ABI
summary, but excludes fixed stack frames, buffer proofs, runtime call thunks
(including addressed aliases), indirect calls, multiple switches, callback
literals and object-address relocations. Register push/pop saves are allowed.
Typed linking still rejects extra sections, veneers, altered function
boundaries and changes outside the validated relocation words. The entire
function, including table words and alignment, must equal the ROM.

Reports bind the source and headers, current function mapping and complete ROM
span to a canonical manifest of calls, guard/dispatch locations, bound and
local relocation offsets/addends. Replay reconstructs the structural proof and
CFG against the current ROM; recomputed hashes do not excuse invalid guards,
targets or predecessor edges. Missing, duplicated or malformed evidence fails.
Switch metadata under an older schema is rejected, and older binding APIs
continue rejecting local section relocations without explicit switch support.
This profile does not establish source plausibility or callee behavior; those
retain their existing independent checks.

The distinct `elf-symbol-thumb-switch-data-v1` profile permits one specific
mixed-data layout: exactly one aligned, explicitly mapped object-address word
follows the five-instruction dispatch and only its required word alignment,
followed by the local table pointer and then its adjacent table. For absolute
dispatch address `D`, the object is exactly `align4(D + 10)`: zero or two
alignment bytes, all zero. The pointer is therefore fourteen or sixteen bytes
after the dispatch start. An extra gap, a nonzero alignment halfword, an extra
object relocation or generalized pool placement is not admitted. The original
switches-v1 profile and default binding APIs retain their object-relocation
exclusion.

The object word must have a unique named undefined global binding and a valid
signed addend, and a reachable aligned PC-relative word load must read it.
The object address cannot point inside the caller. Typed linking validates
the complete object word, local pointer, case entries and ordinary direct
calls; it still rejects changes outside those relocation ranges. The CFG
reserves all relocated words as data before decoding and applies the existing
guard, predecessor, return-provenance and stack-balance checks. Frames, buffer
proofs, runtime thunks, callbacks, indirect calls and multiple switches remain
unsupported.

New-profile reports contain canonical `calls`, `data` and `switch` evidence,
including the object's offset, name and signed addend. A separate versioned
fingerprint binds the address, complete bytes and manifest. Replay requires
current source/header, function-map and object-map fingerprints, reconstructs
the proof and compares the complete mapped span against the current ROM.
The required alignment is derived again from the bound addresses and bytes;
it adds no metadata field and leaves existing descriptors and fingerprints
unchanged. Typed linking cannot change those non-relocated alignment bytes.
Missing, duplicate, malformed, stale or mixed-profile evidence is rejected.
This proves relocation and bounded control-flow fidelity, not object bounds,
source plausibility or downstream helper behavior.

Legacy cached reports now also require complete compiled/ROM byte evidence,
the current matching ROM, and a unique mapped caller instruction mode. Their
existing CFG verifier runs without switch support, using mapped direct-call
targets and ROM-checked runtime thunks where the original profile permits
calls. Buffer profiles retain their existing buffer-proof replay. This prevents
stripping switch metadata and relabeling a computed dispatch as an older
profile. Minimal legacy records without body evidence, missing ROM or ambiguous
mode are intentionally no longer accepted. Existing schema names are unchanged;
complete valid Thumb and ARM reports remain supported. Provisional legacy
mapping extents are not substituted for the complete compiled symbol.

### Dispatch-identified switch pools

`--switch-data-profile u16-scalars-v2` selects the separate
`elf-symbol-thumb-switch-data-u16-scalars-v2` schema. It keeps every rule of
`u16-scalars-v1` and changes only how the table pointer is found: by its use,
not by its position. The pointer is the word loaded by the dispatch's
PC-relative `ldr`, which is then indexed by the guarded, scaled selector. Any
number of words, bounded by the reach of that load, may sit between the
dispatch and the pointer. The layout must still be unique, with the same
exact unsigned guard, five-op dispatch, zero alignment halfword, complete
in-function table and forward local cases.

The interposed words gain nothing from their position. Each one is an
ordinary reached literal and must be bound like any other: a typed object
word through its named data binding, or an exact u16 scalar record under the
existing complete-reachable-u16 policy. At least one interposed word is
required; a word that is neither, or that no reached load reads, rejects. The
dispatch load must be the only reader of the table pointer. The alignment and
interposed words are reserved as data before decoding, so no reachable
instruction may overlap them.

The manifest adds `"pool_policy": "dispatch-identified-table-pointer-v1"`,
and the fingerprint is domain-separated by the v2 schema. Replay requires
both, and status forwards the saved selector. `u16-scalars-v1`, the other
switch profiles and their reports are unchanged: they still accept only their
fixed pool shapes. Frames, function literals, runtime thunks, signed or
32-bit scalar words (apart from the wide switch scalar words below) and
owner-level selectors are not extended by this profile.

### Dispatch-identified switch pools with outgoing-argument frames

`--switch-data-profile u16-scalars-frame-v1` selects the separate
`elf-symbol-thumb-switch-data-u16-scalars-frame-v1` schema. It keeps every
`u16-scalars-v2` layout and literal-binding rule unchanged: the table pointer
found by the dispatch load and read by nothing else, at least one interposed
word, and every reached literal bound as a typed object or an exact u16
scalar. It adds one thing, a fixed Thumb frame that holds only outgoing call
arguments 5 and up:

* exactly one constant `sub sp,#n`, reached before any call or frame access,
  and every return reached only after an `add sp,#n` of the same size. No
  other SP arithmetic, no `add sp,rX`, and no push or pop while the frame is
  live;
* no stack address in a register: any SP register operand (`add rX,sp,#k`,
  `mov rX,sp`, `add rX,sp`, an SP-based `ldm`/`stm`) rejects, as does any
  32-bit encoding other than a bound call or a same-owner long `bl` jump
  (below);
* the caller only writes the frame, with `str rX,[sp,#k]` for word-aligned
  `0 <= k < n`. A read of the frame, before or after a write, rejects;
* each call consumes the words written since the previous call (or the
  allocation). That set must be a prefix of the frame, the same on every
  path to the call, and is empty again after the call, since a callee may
  overwrite its incoming arguments. A word still pending at the release
  rejects, and some call must consume the whole frame. Later calls are not
  shown to ignore stale frame words: only the frame stores since the previous
  call are attributed to a call, and no proof relies on frame contents;
* the per-path walk is bounded at 65536 `(site, phase, written-words,
  LR-continuation)` states, and a function that needs more rejects.

A function longer than the narrow Thumb branch range reaches its shared exits
with agbcc's same-owner long `bl` jumps (`@ far jump`); a far conditional
branch, such as a switch guard's default, becomes an inverted branch over such
a `bl`, and `far_jump_used_p` makes the prologue save LR. The frame proof
admits them as plain edges:

* the `bl` is an unconditional Thumb BL pair to a non-entry instruction
  boundary inside the function, with no relocation and no call binding. A
  call binding at that site, a target at the entry, inside an instruction,
  in the table, its pointer or a literal word, or on the guard and dispatch
  sequence rejects; a `bl` past the end of the function is an unbound call;
* the edge is a jump: its only successor is the target, it clobbers no
  argument register and consumes no outgoing words. The pending words and
  the frame phase carry to the target, where every rule above applies;
* the `bl` leaves a local code address in LR. A read of LR on any path from
  it before LR is written again rejects, and so does a return through LR;
* the existing `thumb-same-owner-long-bl-restoring-frame-v1` proof re-proves
  every edge: each return restores SP, r4-r11 and the entry LR from the
  saved frame.

The manifest records the edges as `local_long_branches`,
`{"schema": "thumb-same-owner-long-bl-restoring-frame-v1", "edges": [[site,
target], ...]}` in function offsets, only when there is at least one, so
reports without far jumps are unchanged. Replay re-derives the record and
rejects a missing, extra or altered one. The admission is keyed on this frame
proof, so every selector that carries it takes the edges:
`u16-scalars-frame-v1`, `u16-scalars-fixed-frame-v1` (below),
`u16-scalars-functions-frame-v1` and `-v2`, and `switch-thunks-frame-v1`,
whose thunk-target walk also treats LR as a local code address after the
jump. Frameless switch-data selectors still reject every same-owner `bl`.

Non-SP block copies keep their ordinary meaning, because no register can hold
a stack address. The ordinary direct-call ABI boundary is unchanged: nothing
is proved about a callee's arity or memory effects. Runtime call thunks stay
excluded. The manifest adds
`"stack_policy": "write-only-outgoing-argument-words-v1"`, the report carries
the stack-frame line, and the fingerprint is domain-separated by the schema.
Replay refuses relabelling between this schema and `u16-scalars-v1`,
`u16-scalars-v2` or `typed-outgoing-six-words-v1`, in either direction, and
status and rebuild forward the saved selector. `u16-scalars-v2` still refuses
every frame.

`--switch-data-profile u16-scalars-fixed-frame-v1` selects the separate
`elf-symbol-thumb-switch-data-u16-scalars-fixed-frame-v1` schema: the same
frame proof, unchanged, on the `u16-scalars-v1` fixed pool, where the table
pointer is the word after the dispatch. Every `u16-scalars-v1` layout and
literal-binding rule applies, with no function literal and no call thunk
(`_call_via_rN` stays refused as a runtime call thunk). It adds the two `#139`
literal rules the framed function-literal selector already applies: no
reached literal names the caller's own bytes except the table pointer, and
the dispatch load is that pointer's only reader. The manifest carries
`stack_policy` and no `pool_policy`; the fingerprint is domain-separated by
the schema, which `pool_policy` selects. Replay refuses relabelling between
this schema and `u16-scalars-v1`, `u16-scalars-frame-v1` or
`u16-scalars-functions-frame-v1` in either direction, and status and rebuild
forward the saved selector. `u16-scalars-v1` still refuses every frame.

### Wide switch scalar words

Every u16 scalar switch policy (the `u16-scalars-*` and `switch-thunks-*`
selectors) also binds a reached literal word whose value is at least
`0x10000000`, such as a binary32 constant (`0.5f` is `0x3F000000`) passed to
a float routine. GBATEK's memory map lists `10000000-FFFFFFFF` as not used,
and reads there return the prefetched opcode rather than mirroring a lower
region, so such a word is not itself a mapped address. One residual is a
stated premise: agbcc folds `sym + 0x80000000` (or `&arr[-0x10000000]`) into
one such literal word, so a source that hard-codes that linked value would be
admitted while its symbolic form is refused. The premise is wider than those
two forms: the rule takes every word of at least `0x10000000`, so a smaller
constant is enough on a high address, and a ROM object plus `0x08000000` is
such a word. For a typed object that sum's symbolic form is not refused: it
links as the object with the addend recorded under `data`, and only the
hard-coded number falls under the premise. The premise line says the
hard-coded value of any address plus or minus a constant whose 32-bit sum is
`0x10000000` or more is assumed absent.
Each word is recorded exactly, apart from the u16 words, as
`"wide_scalars": [[offset, value], ...]` under
`"wide_scalar_policy": "unmapped-bus-scalar-words-v1"`, and only when one
exists; the u16 `scalars` list may then be empty. Replay recomputes both lists
from the bytes. The report prints the premise as
`* switch wide scalar premise: ...`, exactly once and only when the manifest
carries the policy. A word above `0xFFFF` and below `0x10000000` is still
refused unless it is a BIOS copy control word (below), and interposed pool
words must still be typed objects or u16 scalars. Nothing is claimed about
how the code uses the value.

### Switch BIOS copy control words

The same u16 scalar switch policies also bind a reached literal word above
`0xFFFF` and below `0x10000000` when the walk shows it is nothing but the
control word of a BIOS memory copy: GBATEK (BIOS Memory Copy) gives r2 of
CpuSet and CpuFastSet as the length/mode word (bits 0-20 the count, bit 24 a
fixed source, bit 26 32-bit units for CpuSet), so `0x04000080` copies 0x80
words and is not an address. `tools/switch_bios_control_words.py` admits a
word only when:

* every reached load of it is a 16-bit `ldr rd, [pc, #imm]`, and from each
  load one straight-line path carries the value only through register copies
  (`adds rd, rn, #0`, `mov rd, rm`) into r2 of direct calls, reaching at
  least one such call. Any other read refuses (a store, a push, arithmetic, a
  comparison, an address), as do a copy in r0, r1 or r3 at a call, a copy in
  r2 at any call but the indexed CpuSet (`swi 0x0B; bx lr`) or CpuFastSet
  (`swi 0x0C; bx lr`) wrapper, and a copy live at a conditional branch, an
  unbound call or a return. The flags an `adds` copy sets count as a copy
  until an instruction overwrites them: read, or live at a return or at any
  call but one of the wrapper, they refuse;
* the wrapper is recognised as the BIOS wrapper summaries recognise it: the
  call's target is the CpuSet or CpuFastSet entry of
  `bios_wrapper_summary_profile.MEMORY`, and its complete, unique indexed row
  holds exactly that wrapper's bytes. Never by name;
* a call is not taken to write r2 or the flags, so the copy a wrapper call
  leaves in r2, and the flags' taint, stay copies until an instruction
  overwrites them, whatever calls come in between: a callee may return with
  r2 unwritten. Any read of the left r2 refuses, by any instruction (a
  register copy, `bx r2` and `mov pc, r2` included), and so does its being
  live at a conditional branch, a second call or a PC write other than a
  return. It may reach two things unread:
  * the first call after the wrapper call, when that callee would not
    receive it as an argument: its file-scope prototype in the preprocessed
    source must declare at most two argument words, read as the volatile
    checker reads one (`volatile_semantics.function_signature`); an
    unprototyped `()`, a variadic list, a missing or an unreadable
    declaration refuses. Where the kit has its own count for the callee,
    the larger of that and the prototype's decides: a BIOS SWI wrapper (an
    address of `bios_wrapper_summary_profile.WRAPPERS`, or any indexed row
    that begins with `swi`) and a call thunk (a row that begins with
    `bx rN`, rN not lr) count all of r0-r3, so a source that declares the
    CpuFastSet or CpuSet wrapper with two arguments is still refused. The
    ROM interface summary (`volatile_semantics.RomInterfaces`) gives none
    for a callee whose CFG holds a word switch, which is why the prototype
    is used;
  * the function's own return, `pop {..., pc}` or `bx rN`, the forms the
    switch verifier admits as a return. A return reads r0 (r0-r1 for a
    64-bit result; agbcc returns a larger struct through memory) and a
    caller treats r2 as clobbered after any call. The walk takes every such
    instruction for that return; one that is not a return (a `bx lr` after
    a call has written lr, a `bx r3`) is refused by the switch verifier's
    return provenance, which every switch path runs;
* stated premises: the callee of that first call reads only the arguments
  its prototype declares, the function's callers treat r2 as clobbered
  after calling it, and other calls neither read nor change a copy in
  r4-r11;
* the value is a whole control word for each routine it reaches, by the rule
  the wrapper summaries apply to a local copy (`control_spans`): no reserved
  bit, a count of at least 1, a multiple of 8 for CpuFastSet.

The walk is the owner selectors' saved scalar-control walk
(`bios_cpuset_fill_profile.saved_scalar_control_words`) widened to copy
controls (bit 24 clear), unconditional branches, copies in r0-r11 and
CpuFastSet, and narrowed by the flag and left-in-place rules above.

Each word is recorded exactly, apart from the u16 and wide words, as
`"control_words": [[offset, value, [[load, call], ...], [[call, arguments],
...]], ...]` under `"control_word_policy": "bios-copy-control-words-v1"`, and
only when one exists: the wrapper calls each load reaches, then each first
call after one that the left r2 reaches, with the argument words of its
callee's prototype. Replay recomputes the list from the bytes and the index, and
preprocesses the bound source (`addressed_translation_unit`, the cpp step
`compile_object` runs, on a snapshot of the files the source SHA-256 binds)
only when a left copy reaches a call. The report prints
`* switch control word premise: ...` once and one `* switch control word: ...`
line per word, naming its address, its loads, its calls, the decoded routine,
mode and count, and each such first callee with its declared argument words, and
replay requires those lines exactly. A report without a control word is
unchanged. Not proved: what the BIOS routine does with r2, or which spelling
the source used (a data symbol at the same address links to the same bytes).

### Switch function literals

`--switch-data-profile u16-scalars-functions-v1` and
`u16-scalars-functions-v2` select the separate
`elf-symbol-thumb-switch-data-u16-scalars-functions-v1` and `-v2` schemas.
Each keeps every rule of `u16-scalars-v1` or `u16-scalars-v2` respectively
(the fixed or the dispatch-identified pool) and adds one thing: reached
literal words holding plain function addresses, as when a case passes
`func_X` as an argument to an ordinary call. Without one of these selectors a
switch with a function relocation is still refused.

A function word is bound as `canonical-thunks-v1` binds a function literal.
The original ELF must carry a zero-addend `R_ARM_ABS32` against a unique
undefined global `func_<address>` naming one indexed Thumb entry outside the
caller, and the linked word must equal that entry with its Thumb bit. The
manifest records each word as `[offset, name]` under
`"function_policy": "canonical-function-literals-v1"`; replay re-derives the
value from the index and compares the word. Function words must be aligned,
complete, reached, outside the table and pool, and must not overlap a table,
object or scalar word. Interposed pool words must still be objects or u16
scalars. Every reached literal must be the table pointer, a typed object, a
u16 scalar or a bound function word. Neither a typed object's symbol
address nor its bound value (symbol plus addend) may be a reserved call thunk
or fall anywhere inside an indexed function span `[rom, end)`, the caller's
own span included. The two `#139` rules also
apply: no reached literal names the caller's own bytes except the table
pointer, and the dispatch load is the table pointer's only reader, in both
pool shapes.

A function word is a value only. It is never a call or branch target:
`_call_via_*` thunks remain refused, and an indirect branch through a loaded
literal fails the ordinary control-flow proof. Nothing is claimed about the
callee or about what the receiving call does with the pointer. The
fingerprint is domain-separated by the schema, a report under a function-free
schema cannot carry a function manifest (or the reverse), and status.py and
rebuild.py forward the saved selector. Thunks, signed or 32-bit scalars (apart
from the wide switch scalar words above) and
owner selectors are not extended.

`u16-scalars-functions-frame-v1` and `u16-scalars-functions-frame-v2`
(schemas `elf-symbol-thumb-switch-data-u16-scalars-functions-frame-v1` and
`-v2`) add the `u16-scalars-frame-v1` frame proof to the matching
function-literal selector, unchanged: one fixed `sub sp,#n` of write-only
outgoing-argument words, consumed as a prefix by the calls that follow, with
no stack address in a register. The manifest carries both
`function_policy` and `"stack_policy": "write-only-outgoing-argument-words-v1"`.
`-frame-v1` places that frame on the fixed pool layout. The frame proof does
not depend on the pool shape; without function literals, the fixed-pool frame
is `u16-scalars-fixed-frame-v1`. `u16-scalars-frame-v1` itself still
requires the dispatch-identified pool. Unframed function-literal selectors
still refuse a frame, and a framed report cannot be relabelled as an unframed
or function-free one.

### Switch call thunks

`--switch-data-profile switch-thunks-v1` and `switch-thunks-frame-v1`
(schemas `elf-symbol-thumb-switch-data-thunks-v1` and
`elf-symbol-thumb-switch-data-thunks-frame-v1`) admit the compiler's
`_call_via_rN` indirect-call thunks in a function with a guarded switch and
named data, such as a callback table `g_callbacks[0](a, b)` compiled to
`bl _call_via_r2`. Every other selector still refuses such a function with
`switch evidence excludes object, callback and runtime-thunk bindings`, and
`--function-address-profile canonical-thunks-*` still refuses it for want of
its own adjacent guard and five-op dispatch. The two families cannot be
combined on the command line; this selector composes their proofs instead.

Each selector keeps the complete-object-words proof of the switch-data family
on the fixed-gap pool layout: one unsigned-guarded table, every reached
literal word bound as the table pointer, a typed object or, when present, a u16
scalar (`scalar_policy` and `scalars` appear only if such words exist), the
backward-case and predecessor checks, and the ordinary conditional call ABI for
direct calls. `-frame-v1` adds the `u16-scalars-frame-v1` write-only
outgoing-argument frame proof unchanged (manifest key `stack_policy`); the
frameless selector refuses any fixed frame. The dispatch-identified pool
shapes (`-v2`) are not admitted. Function-address words, local buffers, other
runtimes and a second table stay refused.

The thunk binding is the one `canonical-thunks-v1` proves, reused rather than
reimplemented: the ELF symbol is the canonical `_call_via_rN` alias, the BL is
bound to its ROM address and the thunk's two ROM instructions (`bx rN`,
`mov r8, r8`) are hashed into `dependencies`. The manifest carries
`"thunk_policy": "canonical-call-thunks-v1"`, `thunks` as sorted
`[offset, "_call_via_rN"]` pairs and `dependencies`. A thunk BL appears only
in `thunks`; `calls` never names one, so each call is bound exactly once and a
manifest that lists the same site in both is refused. Replay recomputes every
field from the report's bytes, the ROM and the index, and compares
dependencies as canonical JSON, so `4.0` or `true` cannot stand for `4` or
`1`.

Three further rules keep a thunk from becoming an arbitrary jump:

* **Reserved identifiers.** A preprocessed source that names any `_call_via_*`
  identifier is refused before linking, as `canonical-thunks-v1` does. A source
  that calls the thunk's address as `func_08142248(...)` is an ordinary call to
  a runtime helper and is refused by the call binding.
* **No local code address as a target.** A forward pass over the verified CFG
  marks registers that may hold an address in the caller: taint enters through
  every load of the table pointer literal, any other read of PC or SP, the
  entry LR and the LR each BL leaves; it follows register operations and loads
  through a tainted address; no store may use a tainted register, and popped
  registers are tainted, so a local code address cannot be stored or reloaded
  from the stack. Constants are tracked as intervals: `movs`/`mov` immediates
  and every reached non-pointer literal word (its exact bound value, scalar or
  object address) feed add, sub, shifts and logical operations; a result that
  reaches the ROM range, or any other operation on a constant, becomes tainted,
  and a loop that keeps changing a constant is tainted after sixteen revisits.
  Only the registers a revisit changes are tainted: an entry whose joined state
  is unchanged keeps it.
  A constant combined with a loaded value stays constant-derived. At a join the
  interval covers the exact values of every incoming path that has one; a path
  where the constant met a loaded value adds none, so it cannot hide the others
  from the ROM check. `adds/subs rd, rs, #0` (and `movs rd, rs`) are register
  copies and carry the source's state over unchanged. Once a
  constant-derived value has been stored on a path (other than through SP, the
  verified write-only outgoing frame), every later non-literal load on that path
  is constant-derived too, whatever register or address it uses; the flag is
  not cleared by a call and a join is dirty if any incoming path is. Memory
  keeps the exact bytes those stores can leave (kit `#393`). An address is
  exact when its base (and index) hold one value on every path; it is taken
  mod 2^32 and the ARM7TDMI mirrors are folded (EWRAM, IWRAM, palette, VRAM,
  OAM, the I/O mirror and the ROM windows; SRAM, the cartridge GPIO port, the
  0x0D window and unused regions are no fixed byte; on this cartridge, with a
  FLASH512 save and a 16 MiB ROM, the 0x0D window is a plain ROM mirror, as
  kit `#406` folds it, so treating its bytes as unfixed is conservative). The
  cartridge ROM ignores writes, so no store leaves a byte there. A store at an
  exact address, forcibly aligned, replaces its bytes, and a store anywhere
  else may land on any byte, so its bytes and their count are kept apart. A
  load takes the exact values its bytes can hold in every layout the ARM7TDMI
  can produce: a misaligned LDR or LDRH is rotated, LDRSH at an odd
  address is LDRSB, a halfword or word read from SRAM repeats its one byte
  (with the same rotation on top, so LDRH at an odd SRAM address of byte b is
  b, 0, 0, b), and a load through a non-exact address may be at any alignment.
  An 8-bit store to palette RAM or BG VRAM fills both halves of its halfword,
  and one to OAM or OBJ VRAM is ignored (in the mode-dependent part of VRAM,
  either). So a constant stored, loaded back and shifted into the ROM meets
  the ROM check; a byte no constant store can have written makes the load
  constant-derived with no exact value. LDM and STM write their base back, with
  the ROM check on the new base. Interval addition and subtraction that wraps
  whole is taken modulo 2^32.
  **Thunk store premise.** Only where this sound walk refuses, a load through
  an address that is not exact on every path may be assumed to read back no
  byte this function stored as a constant; never a load at an exact address,
  nor one that may overlap a constant store through the same unchanged
  register or a copy of it (registers are matched by name and copy, not by
  value: after `adds r6, r5, #28`, a load through `r6` is not tied to a store
  through `r5`). The smallest set of such loads that admits the function is
  derived in address order, recorded in the manifest as `store_premises`
  (`[[load, [store, ...]], ...]`, offsets from the function) and stated once
  per load:
  `* thunk store premise: the load at 0x... through a non-exact address reads
  back no byte this function stored as a constant (stores at 0x..., ...)`.
  A report whose walk needs no premise has neither; replay re-derives the set
  and refuses a missing, extra or different record or line. When no premise
  helps, the sound walk's reason is reported. Not followed: a constant a DMA
  transfer copies elsewhere, and a constant combined with a loaded value
  (including a word only partly assembled from stored bytes), which is not
  checked against the ROM range. A thunk
  register holding any constant-derived value, including a literal word itself,
  is refused, so a callback must be a plain load from memory and cannot be
  loaded after a constant store on its path. Not followed: a callee copying
  memory, and a callee returning a pointer into the caller's outgoing frame
  (the frame words are exempt from the flag, so a load through such a result
  is a premise: callee results do not point into the caller's frame). A thunk BL whose register is tainted is refused. The
  table pointer literal must also be read only by the dispatch load, the caller's own
  bytes may not be named by any other literal, and no object or literal may name
  an indexed code entry, a byte inside any indexed function span (the caller's
  own included) or a reserved thunk (`verify_data_bindings` /
  `verify_literal_bindings` and the span check).
* **Decode.** The taint pass decodes every reached instruction itself. It
  accepts only the 16-bit ARMv4T Thumb mnemonics (so no `uxtb`, `sxth`, `rev`,
  `cps`, `setend`, hint `nop`, `yield`, `sev`, `blx` register, a hi-register
  `mov`/`cmp`/`add` encoding with two low registers, an `stmia` whose
  writeback base is in the list but not lowest, `muls` with one register as
  both operands, or a hi-register `cmp` whose first operand is `pc`) and the
  bound BL pairs, and refuses `svc`, `bkpt` and `udf` (kit `#180`).

Premises that stay outside the proof, as for `canonical-thunks-v1`: callees,
including the target reached through a thunk register, follow the ordinary
returning ARM call ABI; a callee reached with no outgoing words takes at most
four register arguments; a callee's result is not a local code address of its
caller; a code address passed to a callee as an argument (r0-r3 or stack) and
kept in callee memory, or a constant-derived value copied by a callee, is not followed; and the callback register is not tied to
a callback object, since any mapped object load is admitted. Callback arity,
memory safety and termination are not proved. The
fingerprint is domain-separated by schema, a report cannot be relabelled across
the two selectors or to or from any thunk-free schema, and `status.py` and
`rebuild.py` forward the saved selector only after a fresh replay.

### Preloaded guarded Thumb switches

The distinct `elf-symbol-thumb-preloaded-switch-v1` profile supports one
read-only leaf layout without broadening either adjacent-switch profile.
With `D` denoting the shift instruction, its exact narrow Thumb sequence is:

```text
D-6    ldr  table_base, [pc, #16]
D-4    cmp  selector, #bound
D-2    bhi  D-4
D      lsls accumulator, selector, #2
D+2    adds accumulator, accumulator, table_base
D+4    ldr  accumulator, [accumulator]
D+6    mov  pc, accumulator
D+8    two zero alignment bytes
D+10   one mapped external object word
D+14   local pointer to D+18
D+18   bound-plus-one local case words
```

The three registers must be distinct low registers, `D` must be two modulo
four, and the table must contain 1 through 256 words. Canonical instruction
encodings and decoded operands must agree. Cases are even instruction entries
after the table inside the complete symbol. Exactly one reachable PC-relative
word load reads each of the object and table-pointer words. Every remaining
byte must belong to a reachable 16-bit instruction; additional pools, gaps,
unreachable code and code/data overlap are rejected.

The preload has only its immediate predecessor's ordinary fallthrough edge.
The guard and dispatch instructions cannot be entered midway. Comparison
predecessors are the preload, its backward guard, and any verified direct
unconditional case backedges. The preload must dominate the comparison.
Reverse reachability from the comparison must contain no other write to the
base register, including implicit writes and restores. Terminal restoration
outside that region remains subject to the existing stack/return proof.
Non-stack stores, STM, non-push/pop writeback, calls, local frames, incoming
stack accesses, runtime thunks, callbacks, division and buffer proofs are
excluded. This profile cannot be combined with another switch.

The backward default edge is intentional: an out-of-range selector can loop
forever, and case redirection may also cycle. The existing graph requirement
that each reachable instruction has some path to a verified return does not
prove execution termination. Reports explicitly say `termination not proved`.
No allocation bounds, valid selector domain or pointer lifetime is inferred.

Fresh linking retains the strict raw and linked ELF symbol checks. The local
pointer and table use the unique local zero-valued `.text` section symbol and
`R_ARM_ABS32`; the external object uses one named mapped global object binding
and a checked signed addend. Changes outside validated relocation words,
extra text, helper symbols, veneers and altered boundaries remain rejected.
Binding APIs require both `allow_switch_data=True` for mixed object/local
relocations and `allow_preloaded_switch=True` for this exact layout. Their
defaults and all legacy layouts, schemas and fingerprints remain unchanged.
The normal matcher selects this profile only from its exact encoded shape;
a failed new-profile proof cannot fall back to an older profile.

The canonical manifest has exactly `calls`, `data` and `switch` members,
with an empty call list, one object offset/name/addend, and the byte-derived
descriptor including `preload` and `transfer`. A separate versioned digest
binds the address, complete bytes and manifest. Replay checks current
source/header, function-map and data-map fingerprints, full mapped ROM equality,
byte ownership, CFG and base provenance. Missing, malformed, duplicate, stale,
mixed-profile or recomputed-but-invalid evidence fails. Stripping the new
metadata and relabeling the dispatch as any older profile also fails. Replay
reconstructs byte-derived binding and control-flow facts; it does not recreate
the original ELF symbol-table provenance or recompile the source. Source
plausibility and meaningful original C remain separate requirements.

Reports carry a verification schema and a SHA-256 fingerprint of the source
and headers. `status.py` rejects legacy or stale reports; regenerate them with
`match.py`. Shared preprocessing inputs must live under `include/` or be `.h`
files under `src/`; dependencies outside the fingerprinted set are rejected.
`status.py --verify` recompiles against the local ROM and exits nonzero if any
function fails. `status.py --write --verify` also regenerates the match reports
and validates their fingerprints before counting a successful compilation, with
one exception: a stale report of a selector family that `status.py` replays
before compiling is refused and left as it is, and `match.py` with the report's
selector regenerates it ("Status accounting"). This keeps the written status
and subsequent offline checks consistent after shared header or mapping
changes. `--verify` alone and `--check` never rewrite reports;
`--check` takes precedence if combined with `--write`. Offline report checks
replay evidence against the local ROM. Schema-specific checks can also require
fresh source compilation, as the signed-quotient profile does.
The existing function index is provisional and includes truncated or overlapping
spans, so its percentages do not establish whole-function or whole-ROM completion.
Linked-profile reports also bind the exact `config/functions.json` mapping
snapshot. A changed mapping invalidates those cached reports, and mapping
freshness is checked before accepting a match or emitting linked bytes. Leaf
report fingerprints remain unchanged. The mixed rebuild separately checks for
mapping changes across compilation and output verification.
Compilation scratch lives under the decomp repo's ignored `build/` directory
and is removed after success or failure.

### Integrating matched C into the ROM

```sh
python tools/rebuild.py ../fftadecomp --compiled
python tools/rebuild.py ../fftadecomp --compiled --output build/ffta-mixed.gba
```

This freshly compiles and verifies every addressed source, overlays its complete
ELF symbol bytes, and streams unchanged baseline bytes only for uncovered gaps.
It rejects overlapping or out-of-range symbols, failed matches, changed inputs,
and mismatched final bytes. The optional output must be a new file under the
decomp repo's `build/` directory; existing files are never overwritten.

The explicit software-double and inert-spin profiles are selected only from a
current saved report using their strict profile parsers and fresh report replay.
The rebuild then passes the corresponding fixed selector to the matcher with
`--no-write --emit`; it never derives compiler options from report text or falls
back after failed verification. Selected reports and the function text index
must remain unchanged through output verification. Ordinary compilation without
an opt-in report retains the default matcher policy, including when no report
exists. Reports are never regenerated by a compiled rebuild.

The result is explicitly a **partial mixed C/ROM build**, with separate compiled
and original byte counts. An identical full-ROM SHA-1 proves integration of the
currently matched code, not that the remaining original code is decompiled.
Without `--compiled`, the existing manifest-concatenation check is unchanged.

### Evidence-bound empty functions

The standalone `plausible.py` checker still rejects empty bodies. `match.py`
can discharge exactly one `empty-body` finding using
`elf-symbol-thumb-empty-v1`: the sole addressed source must contain only
`void func_ADDRESS(void) {}` (comments and whitespace are allowed), and the
default toolchain must emit one ordinary global Thumb function whose complete
ELF symbol is exactly `bx lr` (`7047`, two bytes). Both function indexes must
agree on a unique, nonoverlapping two-byte span and one instruction. The ROM,
ELF mode/alignment, closed return CFG and absence of relocations must agree.
Other findings, placeholder markers even in comments, additional functions,
headers with empty bodies and hand-assembly allowances cannot use this exception.

Reports bind source/header inputs and both indexes. Consuming a report freshly
compiles captured sources with the default toolchain and rechecks the original
ELF and plausibility findings; unavailable replay fails closed. Missing,
duplicated, altered or stale fields fail, including relabeling the report as a
legacy profile. The push plausibility sweep accepts the source only through
this same report verifier. This proves the complete function body, not external
section padding, the historical C signature, or behavior for invalid return
addresses. Other empty C spellings and ARM-mode no-ops remain unsupported.

Focused checks (requires the installed default compiler, binutils and Capstone):
`PYTHONDONTWRITEBYTECODE=1 python tests/test_empty_body.py`.
Test workspaces are created under `build/`, or `FFTA_TEST_SCRATCH` if set.

It also gates on \plausible.py\: byte-identical output from source that looks
like a codegen hack (inline asm, pragma surgery, dead code, \olatile\,
steering padding) is reported **IMPLAUSIBLE**, not a match. Exit status is 0
only when the bytes match *and* the source is plausible.

Some findings are suspects, not errors (`noinline`, `#pragma pack`, a member
named `pad`, a ROM address used as a value): a justification clears one. A justification is a comment that begins with
`plausible:` and goes on to say why, on the suspect's line or ending on the
line before. It must be a comment as the rules read the code (the scanner that
strips comments and literals for every rule), and the rest must have a letter
or digit and no hack vocabulary. A label, a string literal, `implausible:`,
`not plausible:`, a `plausible:` later in a comment and a bare `plausible:`
clear nothing. Hack vocabulary in a comment is a finding on every line, a
justification's included, and no justification clears it.

**Zero-length members.** A zero-length or flexible array member (`u8 end[0];`)
that the file never names (`.end`, `->end`, `offsetof`), in a struct or union
whose every object in the file is automatic, is the error
`zero-length-member`. Such a member changes nothing but the object's mode:
agbcc gives the struct BLKmode, which can move CSE's choice of addresses, and
nothing of it is in the ROM. A type the file reaches through a pointer, a
parameter, a cast, an extern or a file-scope object is the layout of data that
lives elsewhere, and an unread trailing member documents it, so it is never
flagged.

In plausible.py a bound counts as zero when any dimension's bound is written
only with integer literals and operators and equals zero (`end[0u]`,
`end[1 - 1]`, `end[2][0]`). Integer suffixes are dropped, octal is read as C
reads it, and every intermediate value must lie in [0, 2^31), where int and
unsigned arithmetic agree. Bounds may nest brackets (`[sizeof one[0] - 1]`), a
parenthesised name counts (`(end)[0]`), and a pointer to an array, an
attribute or a bit-field width is not an array member. A bound that names
anything is not flagged there.

match.py judges the whole translation unit wherever the addressed source is
compiled as written: its own compile, and a selector build's that goes through
`compile_object` with the arguments match.py hands the selector, record the
unit's text, and the check then compiles it with `-pedantic` on a runner and
in a workspace of its own (a pedantic error, such as a non-constant initialiser
of an automatic array, still parses the whole unit and is read like success; a
crash is a failure). So no path that does not compile the source (a selector's
dispatch, a refusal before the build, a report replay) gains a compile, and a
selector that records the commands its build runs records the same ones at
issue and at replay. A selector's unit is judged once the selector has printed
a MATCH verdict or returned 0 or None; a finding removes the report and any
emitted bytes it wrote, and no MATCH is printed. This holds with match.py run
as a script, as status.py, regenerations and CI run it, where the selector's
profile compiles through a second copy of match.py: the record is a class of
translation_unit.py, which both copies share. The selectors that build with
arguments of their own or without `compile_object` get plausible.py's
file-at-a-time scan only. At decomp
cd1ac193d9d they issue 12 of the 5,236 reports: `switch_constants_profile`
(080D2AD0, 0812C97C), `oam_list_context` (08001244), `libgcc_divdi3`
(08142280), the four `flash_*` members (08141AB0, 08141B14, 08141BE0,
08141C78) and `unit_double_add_parts`, `unit_double_multiply`,
`unit_double_constructor` and `unit_float_multiply_profile` (08142E10,
081430F0, 08143958, 08143CEC). At decomp f0862e40259, with an unread typedef'd
zero-size stack member added to each of the 877 selector-issued sources and
match.py run as a script, 826 are refused by this check, 46 by their selector's
own checks of the reviewed source and two before the selector runs; three are
issued:
`switch_constants_profile`'s 080D2AD0 and 0812C97C and
`unit_float_multiply_profile`'s 08143CEC. agbcc names
every zero-size array ("ANSI C forbids zero-size array") and every empty
struct or union ("structure has no members") at its file and line. Each is
mapped to its declaration in the unit. Zero size then follows typedef names,
struct and union tags whose every member is zero-size, and members declared
with such a type (a pointer is never zero-size). So `typedef u8 Empty[0];
Empty end;`, `struct Z { u8 e[0]; }; struct Z end;` and `struct { } end;` are
found like `end[0]`, and so is a bound behind a macro. A zero-size member in
a type used in the unit only for automatic objects (every type around it
too) is then deleted and the unit compiled again: only a unit that still
compiles shows that nothing reads it, since a name search would take another
struct's member of the same name for a read. A no-op statement that only names
the member (for example a cast to void) counts as a read; such a statement is
itself steering and is rejected in review. A header's struct used only as a
local of the source is therefore judged too. A finding makes
the source IMPLAUSIBLE. plausible.py run on its own reads one file at a time
and does not compile.

**Loops built from a goto.** A backward goto that builds what a `do`/`while`
or `for (;;)` would express is the suspect `goto-loop`: agbcc's loop passes do
not see such a loop, so it moves the allocation and the code. It fires when
`L:` precedes the only `goto L;` in its function, the label and the goto's
statement share a compound statement with no other label between them, and
that statement is `goto L;`, `if (c) goto L;` or `else goto L;` (a braced body
holding only the goto counts as the goto). A bare compound statement (a `{`
after `;`, `{`, `}` or a label, not the body of an `if`, `else`, loop or
`switch`) is transparent, so `{ if (c) goto L; }` and a label inside such a
block are the same loop. Empty statements are ignored, and only a label that
some goto names counts as one between. match.py also runs the check on the
preprocessed unit, so a loop built behind a statement macro
(`#define REPEAT_WHILE(c, l) if (c) goto l`) is found too. A justification
that cites a ROM address clears it. Shared exits and state machines (labels in other blocks,
several gotos to one label) are not this shape.

**Identical arms (kit#201).** `if (c) X; else X;` is the suspect
`inert-control-flow`: the test exists only for the code it makes. The
maintainer's ruling admits it where the ROM keeps the test, so its
justification must cite a ROM address (`0x08000000`-`0x09FFFFFF`), and the
ROM must keep a trace of it. match.py compiles the source again with that
test collapsed to `X;`. The same bytes refuse: the test leaves nothing in the
ROM. Otherwise both listings are counted per mnemonic, operands ignored
(register numbers, stack offsets and label numbers move with the allocation).
The original must have more loads (literal-pool loads `ldr rN, .Ln` and
loads based on sp, which are spill reloads and stack arguments, not counted),
more compares or tests (`cmp`, `cmn`, `tst`, `and`), a call only the
condition makes (a `bl` to a symbol, such as the `bl __divsi3` of `if (a / b)`,
recorded as `call`), or a frame only the test explains (`frame`): the collapsed
function pushes no lr, and the original's saves lr alone (agbcc gives a leaf
whose test branch it later removes a lone `push {lr}`), with no extra call and
no extra far branch (`bl .Ln`, which could give the frame through code size
alone). A frame that also saves callee-saved registers can come from the
pressure of keeping the condition live, so it never counts on its own. A
difference in register allocation alone refuses. Each report
of such a source prints one `* inert test trace: ...` record per test: what
it keeps, both sizes, and every instruction that differs. The record follows
the `* source plausibility: plausible` line and any allowlisted volatile
records. match.py computes the records before any selector runs, and
`report_matches` recompiles them and refuses a saved report whose records
differ. A condition that writes (`++`, `--`, `=` or any compound assignment,
`<<=` and `>>=` included) cannot be collapsed and refuses.

The documented hardware `volatile` exception requires an adjacent actual
`plausible:` comment, read the same way, and a direct access within `0x04000000..0x040003FF`,
or a pointer initialized to an external symbol mapped into that register
window by `config/data_symbols.json`. Such a pointer may only be used for
member access; retargeting, shadowing and escapes remain rejected. A comment
alone cannot permit volatile RAM or local variables, asm or steering pragmas.

The exception holds for the access, not just the address (kit#357):

* **The direct form.** `*(volatile T *)ADDR` needs a scalar integer `T`
  (u8, u16, u32, s8, s16, s32, or a builtin spelling such as
  `unsigned short`), and the whole access must lie inside the window. A struct
  `T` is refused, since its members can lie past the window.
* **The bound form.** `volatile T *p = &symbol;` needs a scalar `T`, or a
  struct of scalars and pointers defined once in the same file. Its whole
  size, rounded up to 4 bytes as agbcc rounds every struct, must fit in the
  window from the symbol's mapped address. Every later use of `p` must be
  `p->member` or `*p`.
* **The access must stay a value.** The address walk reads tokens outward
  from the access (or from the use of `p`). It passes through what keeps an
  lvalue: parentheses, casts, the comma operator (GNU C lets it stand as an
  lvalue), the conditional operator, and `__extension__`, `__real__` and
  `__imag__`. It admits the access only when it reaches a context that makes
  it a value: an operator, an assignment, a call's argument, a condition, an
  initializer or a statement. A unary `&` on the way is refused, unless the
  address is converted at once to `void *` or an integer, as a DMA source or
  destination is: such a value reaches no memory without a new cast, and a
  new volatile cast is a qualifier of its own. The walk is a whitelist, so a
  context it does not model is refused too: `sizeof`, `__typeof__`, an
  object-like macro or an unknown name before the access. Keeping a
  register's address as a pointer is refused even where that would be safe;
  this is conservative.
* **The names.** The forms judge a type by its name, so the names must mean
  what the rules assume. A scalar name may only be declared as
  `typedef <builtin integer> NAME;` of its size, and in the preprocessed
  unit exactly once. `typedef` is read wherever it stands among the
  specifiers (`unsigned char typedef u8[2];` declares `u8`). A bound struct's
  typedef name must be declared exactly once, and every scalar name its
  members use must hold too.
* **Macros.** With `--addr`, the volatile census (below) gives every
  qualifier this exception admits a marker of its own. Each one must sit in
  cpp's output where the direct or bound form still holds. The binding's
  symbol must be the external data symbol itself: declared `extern`, and
  used only after `&`, so neither a macro nor a block-scope or file-scope
  declaration shadows it. A macro that turns the access into something else
  is refused: a scalar's name redefined as `s8 *)&data_x = 1, *(s8`, a
  binding taken apart by a function-like macro, or `&` before a register
  macro. The justification is checked where the qualifier is written; a macro
  can move a qualifier, but it cannot justify one.

**Line splices (kit#357).** cpp deletes backslash-newline before it reads a
token, so a file with a splice is checked twice: as written and with its
splices joined. A finding of either view is a finding, so an exemption holds
only where both views admit it, and a token split across a splice
(`a\` newline `sm`, `whi\` newline `le (0)`) still meets its rule. A finding
only the joined view makes is reported on its logical line's first physical
line and marked as such. A file without a splice is checked once.

**Every spelling of the qualifier (kit#93).** agbcc reads `volatile`,
`__volatile__` and `__volatile` as the same qualifier (`gcc/c-parse.gperf`).
The `volatile` rule refuses all three. Every exception (the hardware forms
above, the allow list below and the per-file modules) accepts only the plain
spelling, so a compile that strips `volatile` strips the qualifier entirely.
`plausible.VOLATILE` is the one pattern every check uses. Alongside it:

* the `inline-asm` rule refuses each of agbcc's asm keywords (`asm`, `__asm`,
  `__asm__`) as a token, wherever it appears in code: `__asm("")`,
  `asm const ("")` and `register int r __asm("r4");` included;
* a NUL byte is refused anywhere (`nul-byte`): cpp reads it as whitespace, even
  inside a line splice;
* in a file with a line splice, the hardware exception and the statement-macro
  exemption hold only where they also hold with the splices joined, as cpp
  reads the file, and the polling exemption needs no splice anywhere in it;
* `preprocessor-probe` refuses every `__has_` operator (`__has_include`,
  `__has_include_next`, `__has_embed`, ...), `#embed` (also as `%:embed`, or
  with comments before `embed`) and `__TIMESTAMP__`, looked for with
  backslashes and whitespace deleted. No gcc 2.95-era source uses them. This
  is defence in depth, not what makes the census below sound: token pasting
  builds a query that no scan of the text can see (`CAT(__ha, s_include)`).

The rules read source text, but agbcc reads what cpp makes of it. So when the
lint runs with `--addr`, `plausible.py` also takes a **volatile census** of the
addressed source's translation unit. It preprocesses the source as match.py
does. If the unit holds a qualifier, it preprocesses it again from a copy of
the files the unit reads, where every qualifier in the lint's code view is
renamed to a marker of the same length. The markers are drawn at random on
every run, and are redrawn until none occurs in any input (as written, or with
backslashes and whitespace deleted) or in the real unit, so no source can
spell one. That is the census's guarantee. A source that can tell the copy
from the tree, by a pasted query or any other means, can make the copy take
another branch. But it cannot make the copy produce a marker where the real
unit holds a qualifier that the lint did not read, so the comparison below
refuses it. The one exception would be a macro that carries an exempt
qualifier somewhere else, and that needs no detection at all. For the
hardware exception, the placement check above refuses it (kit#357). The
source is refused (`volatile-census`) when:

* the copy still holds a qualifier: token pasting, a line splice, or text the
  lint reads as a comment or literal (kit#129) made it;
* a marker was pasted into a longer token;
* the copy, with each marker mapped back, differs from the real unit in any
  byte;
* the unit reads a file this run does not lint, or one file under two names;
* a candidate input holds a preprocessor query (defence in depth, as above);
* the unit also uses `typeof`, which can copy the qualifier onto an object the
  source never qualifies;
* the census cannot run.

The census also refuses an asm keyword (`asm`, `__asm`, `__asm__`) anywhere
in the unit outside a literal, as `inline-asm`, so a line splice or token
pasting cannot hide one from that rule. Before that scan it refuses a string
or character literal that runs past the end of its line, as
`multiline-literal`: cpp ends one there, with only a warning, but agbcc reads
on into the next line. It is skipped when no file the compile
may read (the source, `src/**/*.h`, `include/**`) holds `volatile`, `asm`,
`##`, `%:`, `??=` or `??/` once backslashes and whitespace are deleted. Its
scratch files live under the tree's `build/`, like match.py's workspaces. It
runs `plausible.CENSUS_CPP`, which a test keeps equal to `match.DEFAULT_CPP`,
from the tree's root, with the options in `plausible.CPP_OPTIONS`, the one
string both of match.py's compiles (`match.compile_object` and, for the
switch-constants profiles, `switch_placement.compile_object`) take their
preprocessor options from; only the ordered OAM list context adds options,
the `-include` of its predecessors. It imports match.py only on Windows, to
run through
`match.Runner` without `wsl_path`, so on WSL `cpp` must be on the login
`PATH`. Elsewhere the lint never loads match.py's profile modules.

What the census proves is where each qualifier came from: every qualifier agbcc
compiles is one the lint read, in code, in a file this run lints, and so was
refused or exempted by an exception above. Where a hardware-exempt qualifier
ends up is checked separately, as described above (kit#357). Qualifiers that
the allow list and the per-file modules exempt are placed by their own pins. The census runs
wherever the lint runs with `--addr`: match.py's ordinary path (and so
`status.py --verify`) and every profile that lints a captured copy. It does not
run for 0x08001244 (`oam_list_context`, whose `-include` prefix units it does
not model) or for the reviewed-source selectors (`flash_*`, `unit_double_*`).
Those pin their sources' tokens or digests instead. A word `volatile` in a
string literal or in an input's path counts as a qualifier the copy keeps, so it
is refused. So is a unit that uses `__DATE__` or `__TIME__` if the two runs
straddle a second.

For the m4a function `src/08145CAC.c` (CgbSound), the five channel-register
pointers have a separate check in `tools/cgb_registers.py`. The channel loop
must select all five byte addresses for each of the four channels before the
first access. Every later use must dereference the selected pointer directly.
The check validates the literal register matrix, the base byte type and the
source macros. It permits the qualifiers on those five declarations and
twenty fixed assignments. Direct wave RAM and sound-control accesses still
need their own hardware justifications.

The boot routine at `08000718` programs DMA0 to copy 39 halfwords from
the LCD shadow at `03000942` to BG0CNT through BLDY (`04000008..04000054`).
The `agbcc-O0-v1` frame/data report records the three 32-bit register
writes, the immediate control readback, and a fresh control read on every
iteration. Bit 31 set retries the poll. A clear bit reaches the halfword
copy from the DISPCNT shadow at `03000940` to `03002BBC`. A permanently
busy DMA channel stays in the loop. Replay checks the original two IWRAM
relocations, the complete 112-byte function against the ROM, and the
qualifiers on the two block-local MMIO pointers.
Run `python3 tests/test_boot_dma0_shadow.py` with agbcc installed.

At `0813FB7C`, the palette fill uses the SDK's CpuFill16 idiom. The
qualifier is confined to the halfword initializer in the reviewed source
and base-header closure. The Thumb caller saves the destination, calculates
the low halfword from the eight color bits, stores it once at entry SP-8,
and passes that live address to the returning CpuSet wrapper. The literal
control selects a 16-halfword fill. The conditional BIOS interface supplies
the source read; physical destination validity and BIOS completion remain
caller and platform premises. The existing
`addressed-native-bios-fill-buffer-v1` report records the store and call
sites, local width and control. Replay repeats the source and native checks.
Run `python3 tests/test_sdk_cpuset_halfword.py` with agbcc installed.

At `081457FC`, the mono m4a `m4aSoundVSyncOn` source resets the
historical `volatile u8 dmaCounter` at mixer offset four. The USA VBlank
dispatcher selects slot 2 of the installed callback table and calls
`08144AF0`. The handler reads the byte through the mixer pointer at
`03007FF0`, decrements it, and reloads it from offset eleven when its
counter expires. The foreground owner writes the DMA1 halfword register
and reads the counter immediately before zeroing it. The fixed m4a unit's
`old_agbcc` build with only the counter qualifier removed drops precisely
that read. Both complete instruction streams, literal destinations, and
original mixer-pointer relocations are checked. The report records the
IRQ and owner access sites and both body digests. Replay repeats the
two compilations. These checks establish the accesses under their
respective lock guards. Interrupt timing and interleaving are unspecified.
The register cast still requires the ordinary documented-MMIO rule.
Set `FFTA_M4A_VSYNC_ROOT` to the game checkout to run the native
cases in `tests/test_m4a_dma_counter.py`.

**The SDK's BIOS fill temporary (`bios-fill-temporary-v1`, `tools/bios_fill_temporary.py`):**
the SDK's `CpuFill16`/`CpuFill32` pass CpuSet (`func_0814186C`) a volatile
temporary, and its `CpuFastFill` passes one to CpuFastSet (`func_08141868`).
agbcc gives a volatile local its frame slot as it expands the
declaration and a plain local whose address is taken one only later, so the
qualifier shows in the code. A `volatile` token that no
other exception admits is admitted when it belongs to such a fill:
`{ volatile u16 t = [(volatile u16)] value; func_0814186C([(void *)]&t, dest,
control); }` (or `u32`), or the same block with `func_08141868` and a `u32`
(CpuFastSet reads words only), open-coded or as the whole body of a
function-like macro defined once, with `t` nowhere else. The unit is compiled
as written and with each fill's tokens removed, with the volatile proof's
exact census (a macro's tokens reach the unit once per use). The function
must equal the ROM, the ROM's `func_0814186C` must be `swi 0x0B; bx lr` and
its `func_08141868` `swi 0x0C; bx lr` wherever a fill calls them, and
removing a fill's tokens must change the code. The fill may sit in an inline
helper (`0x080E1EE0`). agbcc dumps the helper's own body as another function
that holds a volatile reference, and such a function refuses unless the
object of every compile holds no code but the addressed function: `.text` is
that function from offset 0, with only alignment zeros after it, no other
section holds code, and no symbol has the helper's name. A helper that has
code of its own, or that a second function with code inlines, refuses. The
record names the helper. The fills are then accounted
one by one: the BIOS calls of the build without the tokens pair with the
function's by call order, and any difference in their number, callee, control
word, destination or kind of source refuses (a fill's own temporary may there
be a local the expand pass has not yet placed in the frame, since gcc keeps a
word in a pseudo while only its address is taken). Exactly as many of the
function's fills as the tokens have uses lose their volatile store; every
other fill keeps one of its width, at any offset (removing one qualifier may
move another temporary: 0x08023FD0's first and fourth fills share a slot, which
the fourth leaves without the first's qualifier); no other call gains one, and
no volatile frame store lies outside a fill. The fills each fill's tokens
take are disjoint and are all of the function's fills. In the expand RTL each fill is a call of one of them whose `r0`
is a frame slot, whose `r2` is a constant with bit 24 (a fixed source) set,
whose block holds the one volatile store to the slot, and whose `r1` and
`r3`, when frame addresses, miss the slot (`r1` with every byte it is filled
over). For CpuSet bit 26 is set exactly for a word temporary; for CpuFastSet
the control word has no bit outside 0-20 and 24, and its count of words
rounds up to a multiple of 8, as the BIOS writes eight words at a time.
Outside that block nothing reads, writes or takes the address of the slot (a
later block may give it to its own temporary), and inside it only the address
is formed. Every frame reference needs a constant offset, with one exception.
A reference whose offset the proof cannot place (0811E1F8's
`heights[context->mode]`, in another switch arm) is admitted when it is apart
from every fill on the expand RTL's control-flow graph:
- no path from the first insn of a fill's block (through its store and its
  BIOS call) reaches it;
- no path from it reaches that insn;
- loops count.

Such a reference runs only on executions that run no fill. So it can neither
change the temporary between its store and the call nor read it afterwards,
and the frame does not outlive the invocation. A volatile store at such an
offset still refuses, and so does the reference inside a fill's block or on a
loop round a fill. The record lists the references. The graph takes each
jump's labels by RTL code, at any mode (a jump table's cases print as
`label_ref:SI`), and refuses where it cannot bound the edges: a computed
jump, a tablejump with no table, a call that may return twice, a label
gcc preserves for a nonlocal goto, and any label whose address the code
takes (in the RTL, or as a `.word .L<n>` of the unit's assembly) other
than a jump table's own label and its cases. A pseudo with
several definitions, such as the pointers a structure copy's block move
advances, is read through the definition that reaches the reference in a
straight line, with no branch target between. In the code, which is the ROM's, every path into the fill's BL
makes no access through a register offset whose base or index holds a stack
address (`strh r0, [r1, r2]`: its address is unknown), stores the slot once,
with the temporary's width, and at the BL holds its
address in `r0`, no `r1` that fills over it and no `r3` in it (except the
slot's own address, left in `r3` as the base of that one store, when the BL
reaches CpuSet as the ROM's bytes show it, `swi 0x0B; bx lr`: CpuSet reads only
`r0`-`r2`, and agbcc copies a high register's slot address to `r3` to store
through it; the fill's record then states that premise, `r3 holds sp+K at the
BL as the base of the store at <site>; BIOS premise: CpuSet (swi 0x0B) reads
only r0-r2 (GBATEK), so nothing reads r3`); where the path
sets `r2` or the stored register to a literal or an immediate, it is the
fill's control word or the value its RTL store writes (agbcc may keep a
constant in a callee-saved register across calls, and the RTL check covers
that copy), and the BL reaches the fill's own BIOS call. A path is the
straight line before the BL, back to a branch target, a branch, a call or a
change of `sp`. When two arms end in the same fill, agbcc's cross-jumping keeps
one arm's tail and branches into it from the other, so a fill's call may have
no BL of its own: it then has the BL its block's code reaches in a straight
line through unconditional branches. Where the line before a BL starts at a
branch target and shows no access to the slot, every predecessor of the
target is read in turn, followed by the line: the fall-through (which may not
be a call), every `b` and `b<cond>` to it, and every far jump to it (agbcc's
`bl .Ln @ far jump`; a BL to the function's entry is a recursive call). A
function with a jump through a register other than a return (agbcc's jump
tables and indirect jumps are `mov pc, rN`), a jump to no branch target, an
unmarked BL into its body, or the target's address in a literal word or
formed by `add rN, pc, #K`, refuses there. Each such path, and each path into
a BL several fills share, must come from one fill's block, store with one of
those fills' stores and fill from one slot, and every fill sharing the BL
needs a path of its own. Three or more tails may merge in steps: in 0x080D791C
two arms join at 0x080D79D4 and the third joins them at the BL, 0x080D79D8, so
one arm's path crosses the line 0x080D79D4-0x080D79D6, which holds another
arm's insns. A path whose lines before the BL's own hold several fills' insns
belongs to the fill whose insns alone its first line holds, and only when the
one store on the path is that fill's own store insn; otherwise it refuses as
before. The store and the address come in either order, with
or without the qualifier: a halfword has no `sp`-relative store, so its
address comes first, while a word may be stored at `sp+K` before `r0` is
formed. What shows the qualifier is the code it changes. The report record
lists each fill's site, slot, control word and any branch target its path
joins at, and the BIOS call's bytes.

A path that shows no access to the slot may take the slot's address from a
callee-saved register (`r4`-`r11`) it reads before writing: agbcc may form the
address once, keep it there across branches, loops and calls, and copy it to
`r0` at the BL (0x08023FD0 keeps sp+2 in `r6` across a branch and nine calls;
0x0810EC04 moves sp+0x34 to `sl` before a loop of calls). The register holds
`sp+K` when every route into the path, walked backwards on the ROM's
control-flow graph, reaches a write of it whose own straight line makes it
`sp+K`, with one `K` for every route, before any other write of it, any change
of `sp`, a SWI or the function's entry, and when every call those routes cross
passes the callee-saved check (kit #350), which walks the callee and requires
the register and `sp` returned unchanged and no bit of the register used. The
project's function index (`config/functions.json`) is an input of the proof;
without it nothing is carried. The fill's record then states the register, its
forming sites and the calls crossed (`sp+K held in rN from <site> across the
calls at <sites>, each walked by the callee-saved check (it returns rN unchanged
and uses no bit of it)`), followed by every premise that check states
(`callee-saved premise: ...`). Replay recomputes the record, so a changed
register, site, call or premise does not replay.

**Volatile the ROM shows (`volatile-rom-proof-v1`, `tools/volatile_rom_proof.py`):**
a `volatile` token of the addressed `src/<ADDR>.c` that no exception above
or below admits is admitted when the ROM shows the qualifier's effect on a
hardware or shared object, and refused otherwise. The unit is compiled as
written and once more for each candidate token with only that token removed,
each time also with `-da -dp` (agbcc's RTL after every pass, and each
assembly instruction tagged with its insn UID), which must not change the
code. Removing the token must change the code. The two expand dumps must hold
the same memory references in order, apart from volatile references the plain
build does not expand at all. The token's accesses are the references it
makes volatile; an access that prints like another reference of the function,
or one that two tokens claim, refuses. Each one the function emits must be a
Thumb load or store of its width at its offset in the ROM. Followed by insn UID through every pass of
the plain build, at least one must be **dropped** (deleted by jump, CSE's
dead-insn pass, flow or jump2), **merged** (its value taken from an earlier
access by cse, gcse or cse2) or **moved** (by loop). An access combine folds
into its use, one the plain build keeps, and one the real build does not emit
do not count: a token whose removal changes only register allocation,
constants or combination is refused.
Every access must also resolve, on the expand RTL, to a constant address or a
mapped data symbol in the I/O, palette, VRAM, OAM or cartridge-backup window at
a constant offset; a cartridge-bus address (`0x08000000..0x0E000000`) the
function itself writes at the same base, by a store the ROM holds; or a data
symbol listed in the
maintainer's `tools/volatile_objects.json`, mapped to its listed address.
Each entry pins ROM code by SHA-256 that stores the object to a DMA channel's
source or destination register and enables the channel, and that transfer is
read off the instructions at every run.

A `reviewed-ram` entry is one of two exceptions to hardware-only. It is a per-object
entry under the user's case-by-case ruling (as for `0800E110`), and the
default stays hardware-only. It names an ordinary RAM object, the functions it
is admitted in, and the review's ROM evidence. The object is admitted only in
those functions' own accesses, never through a caller, and only at a constant
offset inside its listed size. At every run the proof re-reads the evidence:
- the function's span, whose bytes have the pinned SHA-256;
- each listed reload, which must be a load of the object at its width that
  the non-volatile build drops, merges or moves;
- for each reload, an earlier access of the object at the address the entry
  gives.

The record prints the ruling, the reloads and what the review could not
prove, as the report's premise. The one entry is `data_030034D2`, the scene
request word, for `08003660`: it is reloaded at `080037A6`, `08003820` and
`0800382C` with no store or call in between, its setters are merged as plain
stores, and no interrupt-handler writer of it was found.

A `reviewed-access` entry is the other exception, a decision of the same kind
for one function whose object no symbol names: ordinary data the function reaches
through a pointer the proof cannot resolve (a header read through a pointer it
loads from a state block). The entry names the function, the object's size, the
loads the review cites and a sibling function that makes the same loads. At
every run the proof re-reads the evidence:
- the function's span and the sibling's, whose bytes have the pinned SHA-256s;
- each cited load, which must be a load of the token at its width that the
  non-volatile build drops, merges or moves;
- the sibling's loads, which must be the same loads: one immediate-offset Thumb
  load per cited load, of its width and at the offset that load reads, all through
  one base register.

The cited loads must all go through one pointer, a user variable the function
sets exactly once. Only the token's accesses through that variable, at constant
offsets inside the listed size, are admitted; any other unresolved access of the
token, or a token that does not make the cited loads, still refuses. The record
prints the decision, the cited loads, the sibling's and what the review could not
prove. The one entry is `0800E110`, the polygon frame drawer. It loads its frame
header's `frame_count` at `0800E134` and `0800E136`, and each load's register is
overwritten before any read (at `0800E136`, then `0800E13A`). Its sibling `0800E1A0`
makes the same loads at `0800E1C2` and `0800E1C4` and uses them.

A call result counts only from a
scanline payload getter listed there (`func_080D9B08`, the blend display's, and
`func_080DABB4`, the window's): the pinned code must be `return
0800C614(*(u32 *)(08005BFC(task) + 4))`, both callees' bodies are read as well,
every call of the getter's name in the function must be a BL to the listed
address in the ROM, and `bg_affine_rows.scanline_pipeline` must hold (the
scanline manager hands that payload to the task's callback to fill the bank its
HBlank DMA transfers). Each call's argument must be a plain parameter, a word
loaded from memory or another function's result, with no arithmetic and no
join on the way; a constant, a data symbol, a local, another getter's payload,
a computed value or a value set in more than one place refuses. The record
prints what it is and the one premise this needs: it is a task whose data word
+4 holds a scanline task. A
register parameter counts when each reference to the function that a scan of
the ROM finds is traced to one of these objects. The function must lie below
`0x08150000` (code above it is installed in RAM, and its callers cannot be
closed without an overlay map). The scan covers the whole ROM: BLs that reach
the function's start, BLs and Thumb branches that reach anywhere inside it from
elsewhere, and words holding any address in it; it does not see an address
formed by arithmetic (an `adr`, an add, an offset table), and the record says
so. A halfword that reads as a branch inside but lies in a literal pool that
no modelled reference reaches is no reference: its word is read by a
pc-relative load, the pool follows a `b`, `bx`, `mov pc` or `pop {pc}` (not
after `mov lr, pc` or a lone BL prefix, either of which can make the next
halfword a return address), and no BL, branch, return or word enters the pool
up to it. That is all it proves, so the record prints each one with the premise that
nothing the scan does not model runs it: an address formed by arithmetic, a
lone BL prefix elsewhere (which sets `lr`) or a lone BL suffix (a branch
relative to `lr`), a copy in RAM, or ARM code. Each
BL to the start must lie in an indexed function below `0x08150000` with a
matched source whose BL relocation there names the function; that
caller is compiled, must match the ROM, every call of the function in its
expand dump must reach its own BL in the final listing (cross-jumping can merge
calls with different arguments into one), and the argument register set in the
call's block must resolve to an object above (its own parameter refuses: one
level is traced). An address word counts only as a scanline callback: a
literal of a matched function holding the Thumb start, read only by that
function's pc-relative loads (every Thumb and ARM pc-relative load of the word
in the ROM is checked), which reach r0 unchanged, with no branch target or
other use between, at a BL to an allocator listed in `volatile_objects.json`
(`func_0800C3CC`); the scanline manager calls such a callback with the task's
payload (r0) and the bank it then submits for HBlank DMA (r1). Anything
reaching inside the function, any other reference, an `adr` in the owner, or
its own call refuses. The record prints the premises: the code runs where it
lies, no address of it is formed by arithmetic, and a task's callback is called
only by the manager. A variable offset is admitted only from a listed symbol,
a getter or a traced parameter, under the printed premise that it stays inside
the object, which the proof does not bound. Every set of an insn defines its
register, those of a `parallel` included (agbcc's `ldrsh` sets the register
beside a clobbered scratch), and a clobbered register holds no known value; an
expand dump with any other pattern that writes a register (another element in
a parallel, an unknown code, an auto-increment outside the frame) refuses. A
narrowed or extended constant loses its value. Locals, stack parameters, other
call results, loaded
pointers, a pointer difference, and a variable offset from a constant address
are refused. Candidates are refused in a source with a line splice, a digraph
or a trigraph, or with more than eight of them, or in a directive. The report
record prints the object and its evidence, every access with its ROM address
and fate, and both compiles' `.text` digests. `python tools/volatile_rom_proof.py
--root . ADDR` prints each token's verdict and reason. window_scanline's seven
writers satisfy the same proof once their payload pointer is vouched for by
window_scanline's caller paths (`tests/test_volatile_rom_proof.py`, with
`FFTA_WINDOW_SCANLINE_ROOT`), and 0811435C, whose rows come from
`func_080DABB4`, without them; window_scanline keeps admitting all seven.

**Allowlisted volatile RAM (kit#90):** volatile RAM is otherwise
allowed only for an object on the maintainer's `tools/volatile_allow.json`
(agents never edit it). An entry names a symbol, its address, one header, the
member types that may be volatile and the object's complete declaration. Only
that header may declare the object, exactly once, as a file-scope anonymous
`extern struct { ... } symbol;` whose tokens equal the pinned declaration, so
any change to the layout needs a maintainer edit of the list. Inside the
braces `volatile` may only begin a full-width bit-field member of a listed
type (`volatile u8 name : 8;` or `volatile u16 name : 16;`; any other width,
or a type the kit has no width for, is refused): bit-fields have no address, and the declaration
holds no nested, tagged or parenthesized types, so the qualifier reaches no
other object. The exemption applies only while `config/data_symbols.json` maps
the symbol to the listed address, and only to the header at its listed project
path or to a replay's byte copy directly under `build/<capture>/`.

Volatile in any `src/` file, elsewhere in the header, in another header, or on
another object still fails. While an entry is active, every linted file is
scanned with line splices joined as cpp joins them (a backslash, optional
spaces or tabs, then a newline) and refuses: form feeds, vertical tabs and
lone carriage returns (cpp treats them as whitespace around directives); token pasting (`##`), digraphs
and trigraphs; `typeof`; `#line`, linemarkers, `#import`, `#include_next` and
computed `#include`; `#define`/`#undef` of any identifier of the pinned
declaration (`u8`, member names, `struct`, ...) or the entry's include
guard; and any `#define` whose
replacement names the symbol; and any `#include` that resolves outside
`include/` or to a non-header under `src/`, which the sweep would never lint.
Other headers may not name the symbol, and every
use must be `symbol.member`, so neither its address nor the whole object reaches pointer
arithmetic, a macro or a copy. There are two exceptions (kit #375). `sizeof symbol` and
`sizeof(symbol)` are allowed, because the size is a constant that the permuted declaration
keeps. `&symbol`, cast or not to `(void *)` or `(const void *)`, is allowed as one complete
argument of a call, with these conditions:
- the callee is a prototyped function, or an element `table[K]` of a typed function-pointer
  table;
- the argument's parameter is declared `void *` or `const void *` there;
- no other argument of the call names the symbol.

This is how a source saves, restores or clears the whole block
(`func_081443FC(saved, &symbol, 0x50)`, `copier[0](&symbol, saved, sizeof symbol)`).
The checker reads the prototypes from the file and its headers, and match.py reads them
again on the preprocessed text.

The semantic check then needs that argument register to hold exactly the
object's address (offset 0) at that call. Another argument register must hold the
object's size as a constant, as a copy out of it, a copy back into it or a clear
passes it (#375 items 1 and 3). Which argument is the count, and what the callee
does with the object, is not checked: the callee's accesses are not this
function's, and the call stays a memory barrier in all three compiles. The record
prints each such argument, the argument that holds the size, and that limit. What
the callee returns stays opaque: it may not become an address, a stored value, an
argument or the return value, so the address cannot come back by another name.

One typed pointer to the object is admitted too (kit #375, rule P). It is
declared `__typeof__(symbol) *name;` (any typeof spelling) as the first tokens
of a statement inside a function body. It is bound exactly once to
`&symbol`, either in its initialiser or by one statement `name = &symbol;`
in the declaration's own block (never in a nested or another block). The
binding must dominate every use:
- no use comes before it;
- no label follows the declaration in its block;
- there is no `goto` in the unit.

Every other use of `name` must be one of these:
- `name->member`, with a non-array member of the declaration, not under `&`;
- one complete argument at a void-pointer parameter, under the conditions
  above, with no other argument of that call naming the symbol or `name`.

The pointer is the object's base with the object's own type, so every access
through it is a named member access. The permuted compile moves `name->m` as it
moves `symbol.m`, and the executor sees `symbol + offset` as it does for the
symbol. The volatile census admits exactly that typeof in the unit. Two
pointers, a second binding, pointer arithmetic, `*name`, `name[k]`, a copy of
the pointer, its return, `&name->m`, an array member, a file-scope or
`static` pointer, a typeof of any other shape, and the pointer passed anywhere
but such a transfer are all refused. They keep the typeof and `&` refusals.
0812C2B8 and 08125FA8 save the block this way:
`control = &symbol; copy(saved, control, 0x50); control->display |= 0xC00;`.

One typed copy of the object in a struct member is admitted as well (kit
#375, rule T, items 1, 2, 4 and 5). The member is declared
`__typeof__(symbol) name;` directly inside a `struct { ... }` body. These
are refused:
- a union or qualified member, or a second copy;
- a local copy on every route: an instance of the struct declared in a
  function body, or a save whose memcpy destination is a frame address. Every
later `->name` or `.name` must be one of these:
- the save `E->name = symbol;`, a whole statement;
- the restore `symbol = E->name;`;
- a member read `E->name.member` of a non-array member, which is never
  assigned, incremented, indexed or put under `&`.

agbcc compiles the save to its own `memcpy`. The semantic check types that
call `void *memcpy(void *, const void *, size_t)` only under the
`named-data-buffer-compiler-copy80-binding-v1` route, whose prerequisite
authenticates it as the one call of the canonical copy helper
`func_081443FC`. The save then passes rule U: the object's exact address as
the source, and its size as the count.

The destination becomes a typed copy, and it must be the same on every
path of the function. The copy's pinned offsets are remapped through the
permutation, as the object's are, so every access inside it must follow its
member in the permuted compile. An access inside it must also:
- be a load (the copy is only read), at a constant offset;
- read exactly one pinned member at its width wherever it touches pinned
  bytes.

An address with the copy's base and another term (a variable offset)
refuses. So does the copy's address in a call other than the save, in a
stored value, or as the return value.

A typeof carries the pinned members' qualifiers off the object, and the
check pairs only loads of `symbol + k` by member. So whenever rule P or T
admits a typeof, every other load on each path, frame loads included, must
be the stripped compile's load there: in order, with the same width,
signedness, address and value. A read the qualifier added has no
counterpart and refuses:
- a planted `(void)copy.m`;
- a doubled read the stripped compile merges;
- a read through the pointer before its binding.

Neither rule is admitted on the overwritten-store composition route, which
pairs traces itself. The record names the save and prints
the premise that no check here can prove, because the copy outlives the
function: the copy is read only by member, through this function's typed
declaration, and no other function (and no pointer this function does not
derive from its base) reads it. The volatile census admits that one typeof.
08125A5C saves the block this way and restores five members from the copy.

agbcc also calls `memcpy` for copies the source never writes as a call to
`memcpy` (kit#410). In gcc 2.9's `expr.c`, `emit_block_move` copies any
block it cannot move by pieces that way: a struct assignment, an aggregate
initialiser, a block-valued expression, and builtins agbcc expands as a
block move, such as `strcpy` of a string of known length. `emit_push_insn`
copies the stack part of a struct argument, and `expand_assignment` a struct
result. Each call passes C's three arguments, destination, source and byte
count, in r0-r2. agbcc's `expr.c` and `optabs.c` name `memcpy`
unconditionally, with no `bcopy` form, and its `thumb.h` defines
`TARGET_MEM_FUNCTIONS`, the macro stock GCC uses to choose `memcpy` over
`bcopy`. When the real compile calls `memcpy`, nothing has given it an
arity, and the preprocessed text never contains `memcpy` (so no declaration,
definition, call, `__builtin_memcpy`, macro, token paste, attribute or
pragma names it), every such call is the compiler's. The check then models
it as C's `void *memcpy(void *, const void *, size_t)`, with three
arguments. The call is untrusted, so r3 still counts as read (ROM interfaces
resolve only `func_` callees), and it gets nothing a declared `memcpy` would
not: escaped-local extents apply `memcpy`'s copy contract only against the
pinned ROM helper. It has no void-pointer parameter, so passing the object's
own address to it still refuses: rule T is the only route for that copy.
Each call must pass a nonzero constant count in r2; any other count refuses
(`a compiler memcpy the source never names copies a non-constant count`).
The record lists the calls and their counts, and says how they were
modelled. A unit that spells `memcpy` anywhere after preprocessing keeps its
own declaration, or none. Rule T fills the prototype first, and the
overwritten-store composition route never applies this model.

Everything else stays refused, as before:
- `&symbol + k`, `&symbol.member`, `(&symbol)`, `p = &symbol`;
- a typed or missing parameter;
- a whole-object copy, `__alignof__`. Pinned bytes must be reachable only
through their own members. An array member may only be written
`symbol.array[literal]` with the literal inside its bounds, so decay, pointer
arithmetic, `k[symbol.array]`, `(symbol.array)[k]`, `[2]` past the end and
`[-1]` are all refused. Decimal, octal and hex literals are read as C reads
them. No `&` may precede the symbol, through any number of `(`, whether it
is unary or binary. That rules out every way of taking a member's address
(`&symbol.member`, `(u8 *)&symbol.display`, `__extension__ &symbol.x`,
`memcpy(&symbol.display, ...)`), and a bitwise AND must put the member first
(`symbol.x & a`, not `a & symbol.x`). A file that uses the object may not
contain a cast or type name with a struct or union body, or an abstract
`(*)` declarator, since either can reinterpret the object. These member
checks run on C tokens. match.py repeats them on the preprocessed text, so a
macro cannot spell the member or the `&`. As defence in depth, neither a
file that uses the object nor any header in its include closure (other than
the listed one) may define a macro whose replacement contains `&` or any
identifier of the pinned declaration. While an entry is active, no
object-like macro may contain `#`, and no `#` may appear outside a directive
line (after joining splices, outside literals, so `F(#) pragma ...` is
refused). Together these mean a macro cannot forge a linemarker or
directive (`#define H #` then `H 1 "include/x.h"`). In a function-like macro
`#` can only stringize a parameter. The only exemption is a file with its own
file-scope `extern` declarator of the symbol (a parameter name does not
count) whose include closure does not reach the listed header, so a
declaration hidden behind `#if` exempts nothing. The single
listed object is `g_control_flags_03000940` (`0x03000940`,
`include/control_flags.h`, `u8` and `u16`), the game's RAM image of the LCD
registers: `08000718` DMAs `0x03000942` to `0x04000008` (BG0CNT) as 39
halfwords, so its members are named after the registers they shadow. Every
halfword store to `+0x02..+0x39` and every byte store to `+0x3A..+0x4E`
carries a dead load of the same member throughout the ROM and on no other
RAM; the DISPCNT copy at `+0x00` has plain stores and stays non-volatile.

When the addressed source reaches the listed header through its include
closure (an over-approximation of the preprocessor's dependencies, since
computed includes are refused), or names the symbol without declaring it,
match.py also runs a **semantic check**
(`tools/volatile_semantics.py`). It compiles the source a second time with
`volatile` removed from exactly the pinned declaration in the preprocessed
text (which must occur there exactly once; the preprocessor rules above keep
it intact). Removing the qualifier changes register allocation and address
arithmetic, so the two bodies are not diffed as text. Both are executed
symbolically along every path, and the check requires:

* the same observable behaviour: the same non-stack stores with the same
  values in the same order, the same calls with the same arguments, the same
  branch conditions (a condition and its inverse are one decision, since
  agbcc writes a far `beq .L` as `bne .LCB; b .L`) and, for a non-void
  function, the same return value.
  Values are compared in a normal form, and one exact identity joins two
  forms of a byte (kit #375). agbcc narrows `x - 1` either as `sub r0, #1`
  and a byte store or as `lsl #24; lsr #24`, so `lsr(2^24 * B, 24)` is
  `trunc8(B)` when B's constant and every coefficient are divisible by 2^24
  (no carry or remainder is assumed away). Any other shift, any remainder
  and `asr` stay opaque (08057578's `bldy_lo--` tests).
  When a stack address escapes (as a call argument or a value stored to
  memory), every local frame byte at that moment, with the stores applied in
  program order, is part of the behaviour too, relative to the first
  escaping pointer and re-snapshotted at each escape. That includes slots
  in the incoming-argument area. Before the first escape, a frame read that
  this byte map cannot place (at a variable offset from `sp`, such as
  `a[i]` on a local array, or at a fixed slot after a store at one) is part
  of the behaviour with the local frame stores so far: each store at a
  variable offset in program order and, between two of them, the bytes the
  fixed-slot stores leave. A fixed-slot read takes only the bytes it reads,
  pushed ones included. A read at a variable offset takes every byte but the
  slots of pushed callee-saved registers and `lr`, which no C pointer
  reaches; registers `r0`-`r3` pushed by agbcc's varargs prologue are data
  like any local. So is the first escape when a store at a variable offset
  precedes it. Such a read is refused when a byte it binds holds a frame
  address, since it could return that address. A slot stops being saved
  once a store other than its push overwrites it, or once `sp` rises above
  it (a pop or an add to `sp`); a function that sets `sp` to anything but a
  fixed offset from the entry `sp` is refused. A plain load or store (any
  width), or a word of an `stmia`/`ldmia`, at a fixed slot below the
  current `sp` is refused (`a frame access below sp`): memory below `sp` is
  never private, and agbcc never touches it; push and pop move `sp` over
  the words they transfer. A frame byte
  that `sp` has risen above holds no defined value, even after `sp` comes
  down over it again: a call made meanwhile puts its frame there, a BIOS
  call its stack work, and an interrupt handler may write it at any time. So a read the
  backward scan finds behind such a release of its bytes, a fixed-slot frame
  read of a byte released since its store, and a frame read at a variable
  offset once any stored byte is released are refused (`reads a frame word
  released by an sp increase`). A store at a variable offset before a
  release may have written any byte below it, so it counts as a store to
  each of them that a fixed-slot store has not written again. A pop reads
  its words before it releases them, and a push or store into a released
  slot writes it again. The record of a verdict that
  relies on such a read or escape, or that reads a saved slot past a store
  at a variable offset, names its premises: no callee holds a frame address
  before the frame escapes, and a variable offset from `sp` reaches no
  pushed callee-saved register or `lr`. A load of a fixed frame slot reads
  the latest store to its bytes when that store has its address and width.
  agbcc keeps a narrow local zero-extended in a word register, so it spills
  the whole word and reloads only the low bytes for a byte or halfword use
  (kit #582; 080200C8: `str r0, [sp]` ... `mov r1, sp; ldrh r0, [r1]`). So an
  unsigned `ldrb` or `ldrh` at offset 0 of an untraced word store to a fixed
  slot, not a push, reads that word's low bytes: the backward scan that
  reached the store has passed nothing that may write them, and the GBA is
  little-endian. The reloaded register still counts as read from memory, and
  the record lists each such reload per compile under `word spills reloaded
  by their low bytes`. Any other overlap is still refused as a partially
  overlapping stack access: another offset, a load across two stores or the
  edge of one, a signed load, a load wider than the store, a byte of a
  halfword store and a byte of a pushed register. Every callee needs a file-scope
  prototype with a fixed argument list. A callee with no prototype, `()` or
  `...` fails closed. An indirect call (`bl _call_via_rN`) is compared like a
  named one only when rN holds a word loaded from an element of a file-scope
  function-pointer object or array whose declared type (a unique direct
  typedef or a direct `R (*name[N])(params)` declarator) is such a
  prototype, every use of that object in a body is a direct call
  `name[K](...)` (or `name(...)`) with a literal index and the prototype's
  argument count, and rN is not one of those argument registers. The one
  other use admitted is a local bound to a table typed through a typedef,
  which 08140310 needs: `const BufferCopier08140310 *copy = data_0836D4BC;
  copy[0](...);` reproduces the ROM, and the same calls written
  `data_0836D4BC[0](...)` compile 4 bytes shorter. A use `L = name;` binds L
  when every occurrence of L lies in a body and is its declaration
  `const T *L;` or `const T *L = name;` (T the elements' typedef with
  exactly their qualifiers, one declarator, starting a statement, no
  qualifier on the pointer itself), an assignment statement `L = name;`, or
  a direct call `L[K](...)` held to the same index and argument rules. L
  then holds the table wherever it is called through. Its address, an
  increment, a comparison, an argument use, a cast, a conditional
  assignment, `static`, another table, an element (`&name[1]`) and a
  parameter, global or member of the same name fail closed. A struct,
  union or initialiser naming it refuses even when the member is only
  declared, in a body or at file scope. The executor
  still proves that each call's target is a word loaded from the table,
  and the record names the bound locals after the table's argument count.
  Casts, other copies, `(*name[K])`, computed indices, unprototyped or variadic pointer
  types and callback-typed parameters of the pointer's own prototype fail
  closed. A named callee is held to the same use rule: every use of it in
  a body is `name(` with its declared argument count, so a cast or a block
  `extern` redeclaration fails closed, and its prototype must come before the
  body that calls it. match.py also compiles with
  `-Wimplicit-function-declaration -Wnested-externs` (any `-w` dropped) and
  refuses those two warnings; agbcc's output is unchanged. A call-site
  index must be written as digits. Declarations are read from the preprocessed
  text with directive lines and comments blanked and each literal reduced to
  `0`; the object's member checks (whole-object uses, array indices) still read it
  with literals blanked to spaces, so `unknown_48['\x02']` is refused. Digraphs,
  `asm` labels, unbalanced braces and literals that cross a line fail
  closed. A declaration may rely only on typedefs that precede it (before
  its typedef, cc1 reads a type name as an old-style identifier list, and
  match.py also refuses cc1's "parameter names (without types)" warning),
  and a non-keyword scalar typedef name (`u32`, `bool32`, ...) counts as one
  word only through a file-scope typedef to a one-word scalar. The call
  stays opaque and an ordered barrier, and the report adds `indirect calls
  typed by declaration: name as N arguments`. Every parameter and return
  value must be one scalar or pointer word, so `long long`, `double` and
  struct-by-value fail closed. The arguments, stack words included, are
  compared by that count. The callee owns its stack-argument words and may
  overwrite them (agbcc does: `ldr r1, [sp, #4]; add r1, r0; str r1,
  [sp, #4]`), so after the call each such word reads as an opaque value of
  the callee's, named by the call, never as the caller's store; it cannot
  build an object offset or decide a branch. No prototype is trusted to name every register
  the callee reads: a lying one, or a callee whose own source hides
  parameters behind a macro, would let the qualifier's dead load pass a
  hidden argument. So every call counts as reading r0-r3, and a dead load
  is accepted only if its register is overwritten before the call, unless
  the callee's own ROM code shows otherwise. For `bl func_XXXXXXXX` (the
  name the byte match links to that address) the callee must be an indexed
  Thumb function whose CFG `analyze.refine_function` closes over its indexed
  span. A dataflow pass over that CFG then gives the argument registers some
  path reads before writing (pushes and stores count as reads) and those
  every path overwrites before returning. A call inside the callee reads and
  writes what its own callee does, transitively, up to 8 levels and 64
  callees for each called name (the budget restarts per name, so the budget
  spent on earlier calls no longer cuts later ones short). Recursion,
  a CFG that does not close, a word switch, an unindexed or ARM target and
  anything unmodelled leave the strict rule in place. A
  register the callee never reads carries nothing into it, and one it
  overwrites on every path carries nothing out, so a dead load there is
  dead across the call. A register it leaves alone stays live past the call,
  so a later read of it uses the load. The report lists each interface a
  dead load relied on as `callee interfaces from ROM: func_X reads {...}
  writes {...}`. Only ROM bytes and the function index
  are read, never source. Only the libgcc division helpers have an exact
  interface otherwise, apart from the pinned software-double helpers (kit#616).
  A call to one of the seventeen helpers in `software_double_profile.OPERATIONS`
  and `WIDE_OPERATIONS`, by its own name, compares a fixed number of argument
  words: 1 for `__floatsidf`; 2 for the conversions `__fixdfsi`,
  `__fixunsdfsi` and `__truncdfsf2` (one result word) and `__floatdidf`,
  `__fixdfdi` and `__fixunsdfdi` (two result words), and for the negations
  `__negdf2` and `__negdi2`; 4 for the add, subtract, multiply and divide
  helpers, `__ltdf2` and `__cmpdi2`. The table also gives each helper's 1 or 2
  result words. Before a check relies on a row, the profile's identity check
  pins every helper body and proves its closures (for `__muldi3` and
  `__divdi3` the wide-integer closure as well), and the dataflow pass above
  reads the helper's pinned body. The body must read exactly its argument
  registers and write at least its result registers on every path. Any
  mismatch, an interface that cannot be derived, or a source that defines a
  function of a helper's name refuses the check. Of r1-r3, a register the
  helper may leave alone keeps its old value, so it compares with that; r12,
  lr and the register a helper returns through stay fresh values of the call,
  as for every callee, on the premise that compiled code never reads a
  call-clobbered register before writing it (the loop induction models the
  return register). This applies on the general check route only. The
  report names each helper used under `software-double helper calls by their
  pinned word interfaces`.
  A BIOS call's code is not in the cartridge, so an
  indexed `svc #n; bx lr` reads r0-r3 like any unknown callee; but a check
  that this refuses is run once more with each such wrapper of a listed
  call (Div, Sqrt, ArcTan2, CpuSet, CpuFastSet, BgAffineSet, ObjAffineSet,
  the two LZ77 calls and SoundGetJumpList) reading only the input registers
  GBATEK gives for it and overwriting none, and a result that then passes
  names each wrapper it used under `BIOS calls by their GBATEK interfaces`,
  with the premise that a BIOS call reads no other argument register (a
  retry that refuses as well leaves the first refusal as it was);
* every access to the object to be `symbol + constant` inside it: an
  address that adds a variable term (`(&sym)[n].x`, a variable subscript),
  lies outside the object or comes from a multi-register transfer fails
  closed, as does the object's address reaching a call argument or a stored
  value;
* every load of the object in the real compile to be one of:
  - a **read-modify-write load**: an unsigned load of a pinned member at its
    offset and width (`ldrb` of a byte, `ldrh` of a halfword) whose
    destination is overwritten before any use, followed by its store of the
    same width to the same member with nothing in between but constant
    materialisation (immediate `mov`s, and arithmetic on known constants such
    as `mov #128; lsl #1` for a halfword `0x100`, whose result must reach the
    store's value register through copies) and copies or literal loads whose
    result reaches the store's own operand registers through copies. agbcc computes any other stored
    value before the load, and 08028C34, 08050D50, 08050DA0, 08122C6C (bytes)
    and 080034B8, 080032F8 (halfwords) show exactly this shape. The scheduler
    may also move unrelated register operations in (0813F934, 0813F9F8:
    `movs r0, #0; mov r8, r0` for a later value): an operation outside the
    backward slice of the store's operands is admitted if it touches no
    memory beyond a literal pool, is live on every explored path (its
    result reaches a store outside the frame, a named call argument or a
    branch's flags) and writes neither a register the store reads nor sp/pc
    (an immediate `mov`, as before, may write one that the store's own
    operands later overwrite). Nothing in between may read the loaded value,
    and no memory access, call or conditional branch may intervene. The
    scheduler may also finish the stored value after the load (080EA6F4,
    080ED4E8: `ldrb r2, [r3]; orrs r0, r1; strb r0, [r3]` for
    `sym.x = f(2) | 0x40`): a register ALU operation in the store's slice is
    admitted if it feeds only the value register, not the address
    registers, writes neither an address register nor sp/pc, and its flags
    reach no conditional branch. As nothing in the window reads the loaded
    value, its inputs cannot carry it, and the stored value stays the one
    the stripped compile computes. A spill reload may sit in the window
    too (kit #165; 0813F22C: `ldrh r0, [r5, #10]; movs r2, #0;
    ldr r3, [sp, #8]; strh r3, [r5, #10]`), because agbcc's reload pass puts it
    just before the store that uses it. Its conditions:
    - it is an unsigned word `ldr rX, [sp, #k]`, or an unsigned `ldrb` or
      `ldrh` at offset 0 of a word spill through one base register whose
      address is that slot (kit #582; 080D3208: `ldrh r0, [r4, #14];
      mov r1, sp; ldrh r1, [r1, #8]; strh r1, [r4, #14]`, since Thumb has no
      `sp`-based byte or halfword load);
    - it reloads exactly what the nearest earlier store to that slot wrote:
      a word store to `sp + k` whose value (its low bytes, for a byte or
      halfword reload) the executor reads back;
    - no overlapping store, no store through another frame address, and no
      push, pop, loop cut or `sp` change lies between them;
    - it feeds only the store's value register through copies.

    The record lists such windows. Before
    a store of the member's all-ones value the window keeps only the
    narrower forms: agbcc may fold that store's own load away (081175D4
    keeps it), so a dead load before one may be planted;
  - the **operand read of `symbol.member |= ALL_ONES`** (kit #165; 08126118:
    `ldrb r0, [r2]; ldrb r0, [r2]; movs r0, #0xff; strb r0, [r2]` for
    `bldcnt_lo |= 0xff`). The volatile operand read stays, combine folds the
    OR to the constant, and the bit-field store makes its own read. The ROM
    cannot tell that first read from a planted `(void)sym.m;`, so the source
    has to show it:
    - the dead load is followed at once by a second load of the same member,
      which is the read-modify-write load of a store of the all-ones value;
    - the source has a statement `symbol.member |= C;` for that member, with
      the integer constant C equal to its all-ones value;
    - match.py compiles the source once more with that `|=` written `=`,
      and that variant must be the real code with exactly that one load taken
      out, its literal pools and the rest of the unit unchanged.

    A load two statements claim explains nothing. A planted read has no `|=`
    to rewrite, and a planted read beside a real `|=` leaves a third load,
    so both are refused. The record names the statement's line and the
    variant's code digest;
  - a **chained re-read** for `a = (b = v)`: a load of the member, at its
    width, whose store is the immediately preceding memory access, with only
    register arithmetic in between, whose value reaches, through copies only,
    the next store, a store to a pinned member at that member's width. Only
    that store's own read-modify-write load may intervene, and the value is
    used nowhere else (08122C6C);
  - a **tested update re-read** (`tested-update-reread-v1`,
    `tools/volatile_tested_update.py`) for `if (sym.x < 16) sym.x++;`: the
    source reads the member twice, for the test and for the update, and only
    the real compile performs both reads (0812BA08, 080BA8E4). The re-read
    is an unsigned load of the member at its width, not forwarded from a
    store. The nearest earlier memory access is a load of the same member
    with the same value in the executor, with only register operations,
    literal loads and branches in between. A conditional branch there reads
    flags set by a comparison (`cmp`, `cmn`, `tst`) of that value or of an
    unchanged copy of it, or by such a copy itself; the flags of a value
    computed from it (`lsl r3, r0, #24; bmi`) are no test. The re-read
    feeds, through copies only, one `add` or `sub` of an immediate that is
    not zero at the member's width. Its result is stored back to the same
    member, with only that store's own read-modify-write load, register
    operations that neither read nor overwrite the value, literal loads and
    unconditional branches in between. Neither the value nor the update's
    flags may be used after the store. Such a load becomes an optional
    counterpart, like a forwarded re-read below, but only where the pairing
    of counterparts without it fails, and it is listed only if it stays
    unpaired. A source that passes without the rule keeps its record, and
    one that no skip pairs up keeps its refusal. The report lists these loads as `tested-update
    re-reads at [...]` and prints the rule's premise: nothing writes the member between
    the update re-read and the read of it just before, which the branch
    tests, so in ordinary memory the stripped compile's reuse of the tested
    value computes the same update. The overwritten-store composition, which
    pairs traces itself, admits no such load.
    `volatile_tested_update.POLICY.enabled = False` restores the refusal;
  - a **stored-value test re-read** (kit #375) for `sym.x--; if (sym.x == 0)`:
    the source tests the member again after the update's store, and only the
    real compile reloads it (08057578: `strb r0, [r2]; ldrb r0, [r2];
    adds r2, r0, #0; cmp r2, #0; beq`). Its conditions:
    - it is an unsigned load of a pinned member at its width, forwarded from
      the store;
    - the nearest earlier record that is not a register operation or a
      literal load is a store of the same width to the same member, and
      nothing in between changes that store's address registers;
    - through unchanged copies, the value is read by exactly one comparison
      (`cmp`, `cmn` or `tst`), with only register operations and literal
      loads before it;
    - the comparison's flags reach a conditional branch before any other
      flag write, record or read of the value.

    After the branch, the value and its copies may be read only as a
    store's value register (never its address) or by unchanged copies, until
    each is overwritten. A loop cut first, or a conditional branch on a
    copy's flags, refuses. agbcc stores the tested register again where the
    branch proved it equal to a constant (08057578 stores it three times as
    the zero it tested), and the trace compares those stores like any other.
    The branch condition is compared with the stripped compile's as every
    condition is. The load is an optional counterpart under the forwarded
    re-reads' premise, which the record prints with the list
    `stored-value test re-reads at [...]`. Another access or a call between
    the store and the load, a second comparison, a use of the value before
    the test, or a re-read of another member keeps the refusal;
  - a **counterpart**: matched in order to the stripped compile's loads of
    the object, with the same address, width, signedness and executor value,
    and after the same number of trace events (kit#378). The count covers
    every observable event the traces compare: stores and calls, and also
    escapes, returns and loop markers. So both loads of a pair are the same
    read: they read the same value in ordinary memory, and neither crosses
    such an event to reach the other. Under the
    overwritten-store composition, the events are first renumbered through
    its map of the surviving events.
  - A chained, ordinary-store or same-member constant re-read is an optional
    counterpart. Where paths with different values of the member meet, the
    stripped compile reloads it, and such a re-read pairs with that reload
    when the pairing needs it. Otherwise it stays unpaired, which is what
    explains it as the qualifier's read, and only then is it listed in the
    report. So the reload cannot pair with a different, unexplained read of
    the member instead. A listed re-read is admitted because the stripped
    compile reuses the value it has just stored, which is the same read only
    under a premise the check does not prove: the member is ordinary memory
    and nothing writes it between the forwarding store and its re-read (no
    interrupt, DMA or other asynchronous write). The record prints it, as
    `forwarded re-reads (the chained, same-member constant update and
    ordinary-store lists) under premise: ...`, once for each function with
    such a list and for no other.
    `volatile_semantics.FORWARDED_REREADS.enabled = False` leaves every
    forwarded re-read a counterpart the stripped compile must pair, the
    refusal these three rules replace.
  - Where the loads line up by address and width but a pair does not, the
    check refuses with `... and the stripped compile's load there reads a
    different value; the qualifier added a read`, or with `... lies across a
    store or call from it; ...`;
* every access overlapping a pinned member to be exactly that member, at its
  offset and width (a byte of a halfword, a halfword over two bytes and a
  word over two halfwords are refused), and every such store to carry its
  own read-modify-write load. The one exception is a store of the member's
  all-ones value (`0xFF`, `0xFFFF`): agbcc's combine pass folds the
  bit-field insertion `(ior (mem/v x) 0xFF)` to the constant and drops that
  store's load, depending on register allocation (081175D4 keeps the load
  of its second `0xFF` store and drops the first). Such a store is admitted
  only when the permuted compile is checked and the store follows its
  member there, so an alias all-ones store through another member, the
  base, a cast or an index read back from a typed copy is still refused.
  The report lists such stores as `unloaded all-ones stores at [...]`. When
  register allocation differs so that the permuted compile keeps a load
  that the real compile drops (or the reverse), the object accesses differ
  and the source is refused: a false refusal;
* no store to write back the value just loaded from the same member (an
  `ldrb`/`strb` or `ldrh`/`strh` self-assignment). The one exception is a
  store of a branch-proven constant. agbcc's cse stores the `0` of
  `if (sym.x != 0) ...; else sym.x = 0;` from the register that
  `cmp rN, #0; beq` tested (0809E8F8's `strb r2, [r4]`). On the edge of a
  `beq` or `bne` directly after `cmp rN, #K` that implies rN == K (`beq`
  taken, `bne` not taken), every register holding rN's value holds K, so a
  store of one stores K. "Holding rN's value" means joined to rN by
  register-to-register copies only (`mov rD, rS`, `add rD, rS, #0`); a
  register leaves its class on any write to it, and a write ends its
  constant. Equal values reached another way, flags from anything but
  `cmp` with an immediate, any other condition, an instruction between the
  `cmp` and the branch, and memory are not narrowed. The constant is a fact
  of one path: the explorer runs each path from the entry, and relational
  loop induction, whose cuts and joins merge states, has the rule off.
  Only the refusal changes; every value stays symbolic, so a stripped
  compile that stores the literal `0` instead still does not pair (a false
  refusal). The report lists each such store under `branch-proven constant
  stores`, with the `cmp` and the branch that prove it, and the replay
  recomputes that list. The explorer does not prune infeasible paths, so
  the list can name a store on a path that cannot run (`cmp r2, #0; bne`
  untaken, then `cmp r2, #1; beq` taken gives `stores r2 = 0x1`). Each
  listed fact holds on the path it names, and an exemption on a path that
  cannot run admits no behaviour. A volatile `sym.x = sym.x;` or `sym.x |= 0;` in
  that arm reloads the member, and the reloaded register holds no constant.
  `t = sym.x; if (t == 0) sym.x = t;` compiles to the same code as
  `sym.x = 0;` there and is admitted with it.

**Provenance by layout perturbation.** The real and stripped compiles alone
cannot tell `(void)sym.x; *(sym.unknown_02 + 0x3A) = a;` from `sym.x = a;`,
because both compile to the same instructions. So match.py compiles the
source a third time with the pinned declaration rewritten: the pinned
bit-fields swap places among their own slots, within each declaration form
(bytes with bytes, halfwords with halfwords). Within a form the names are
rotated by half their number, a derangement that does not preserve order.
Because only members whose declarations are identical apart from the name
trade places, the rewrite cannot change any offset agbcc assigns, whatever
its layout rules. Every other member,
the object's size and its alignment stay exactly the same, so nothing a
source can compute from the layout changes between the two compiles: another
member's address, `sizeof` and `__alignof__` all keep their values.

A bit-field has no address, so a pinned member can only be reached through
its own name, which follows the permutation. An access computed from
immediates and literal words has the same address in both compiles and so
cannot follow the move. That covers accesses from another member, from the
base, or through a cast, macro, comma lvalue, `__extension__` or a
size-dependent index. The one other way a pinned offset reaches a value is
memory: a store through the pinned member of another object of the type (a
stack copy declared with `__typeof__`, a union over it) read back at a fixed
offset shows where the member landed, and an alias indexed by that value
would follow the permutation (review probes `p01`, `p04`). So the executor
marks every value read back from memory: any load except a literal word or
a word reloaded from a word store of an unmarked value at an unmarked
address (a register spill; a pinned member is never a word, so no store
through one is). Marks follow arithmetic and copies. An object access whose
address registers are marked is refused, and flags computed from a marked
value never decide a branch by themselves, even when the executor knows
the value: such a branch becomes a decision, imposed alike on all three
compiles and compared there, so no branch can follow the layout. The
permutation therefore shows that each access follows the layout and that
its offset was not computed from a layout-dependent runtime value. On every path, the real
compile's trace, branch conditions and object accesses, with each pinned
offset X mapped to its permuted offset P(X), must equal the perturbed
compile's. In both compiles any access that overlaps a pinned member without
being exactly it is refused, so only an access of the member's own offset
and width can touch one.

The security argument rests on these compiler-enforced checks. For an
alias store paired with a planted read (`(void)sym.bg0cnt; p[1] = 0x100;`
with `p` derived from another member), the permuted compile is the only
compiler-enforced guard: the pair has the shape of a read-modify-write store,
so the real/stripped rules accept it, and only the permutation shows that
the store does not follow `bg0cnt`. On the
preprocessed text, the check also refuses every occurrence of the symbol
that is not `symbol.member`, apart from the pinned declaration itself. It
refuses the plausibility `&` and subscript rules there too. The lexical
rules (array subscripts, `&`, `&(...)` around the symbol, `__extension__` in
users, casts and macros) are cheap defence in depth. With the lexical passes
switched off, every aliasing repro from the review rounds (`revw-old`,
`revw-c`, `revf-c`, as far as they compile against the current header) is
still refused by the permutation, the overlap rule or the read-back rule;
`p01` and `p04` are refused only by the read-back rule. Probes the lexical
rules alone stop and the structural rules do not are not claimed: the
lexical passes remain part of the check.

A planted read either vanishes from the stripped compile, which leaves a load
the rules cannot explain, or stays, which shows the qualifier did not produce
it. Either way it is refused or is ordinary code. The checked spellings are
`(sym.x, 0);`, `sym.x;`, `(void)sym.x;`, `!sym.x;`, `if (sym.x) ;`, an
unused local, `switch (sym.x) { default:; }` and `g(0 * sym.x)`, which are
dead loads; `(void)sym.x;` followed by the value's arithmetic and an
out-of-bounds subscript store, which is not adjacent to its store;
`c ? sym.x : 0;`, which keeps a branch the stripped compile drops;
`g(sym.x - sym.x)` and `sym.y = sym.x` long after `sym.x` was stored, which
add a read; and `sym.x |= 0;`, `sym.x = sym.x;`, `sym.x ^= 0;` and
`sym.x &= 0xFF;`, which are self-assignments. Code the executor does not
model fails closed with a reason: ARM code, computed jumps, untyped indirect calls,
loops whose exit depends on unknown values, more than 1024 paths, and
prototypes that are missing, `()`, variadic, inconsistent, not one word per
parameter, or too complex to read at file scope. The one computed jump it
models is agbcc's switch dispatch (kit#170): `lsl rD, rI, #2; ldr rT, .Lp;
add rD, rD, rT; ldr rD, [rD]; mov pc, rD`, where the pointer word `.Lp` or
`.Lp+4k` (a decimal offset without a leading zero, which GAS would read as
octal; literal loads take the same form) lies in the pool that starts right
after the `mov pc` (agbcc dumps
the literals still pending at the jump there, so it may share that pool
with them) and holds exactly the label of a table that also starts right
after the jump (only labels, alignment and literal words between), every
entry is exactly a local code label of the function, and on the path the index is
either a known constant inside the table or was compared with
`cmp rI, #N` and the `hi` branch not taken, for a table of exactly N+1
entries. Each distinct case label is then a successor, explored like a
conditional branch and counted against the same 1024-path bound; the
decision records the index, N and which entries share a label, so the
stripped and permuted compiles must dispatch on the same value through the
same partition. Any other `mov pc` or `bx` source, an unguarded or
differently guarded index, a pointer word outside that pool or misaligned
in it, a table that is not adjacent, not local or of another size, and
entering the dispatch past its shift still fail closed.
A label stands for the instruction after it only when that instruction
follows it directly (kit#368): a branch, or a table entry, that names a label
in front of a literal word or of a directive fails closed, because the
hardware may run or jump into the pool, table or padding that the model
steps over. A table is read as written only on a word boundary, which GAS
does not give `.word`: its words must follow `.align 2, 0` with nothing but
labels and literal words between, or the dispatch fails closed.
agbcc's far jump is a branch, not a call: for a branch beyond the reach of
`b`, agbcc emits `bl .Ln` and marks it `@ far jump`, or `@far jump` after
the inverse branch of a conditional one (`b<inverse> .LCBn; bl .Ln;
.LCBn:`). Only a `bl` with either mark to a code label of the same function
is read this way. Its one successor is the label; it overwrites lr and
returns nowhere, so a later read of lr, or a return through it, fails
closed. An unmarked `bl` to a label, and the mark on any other `bl`, stay
refused. The loop induction follows the jump too, so a loop closed by one
is cut like any other.
The path and decision bounds are cost bounds (kit#137): every path is
checked in full and a function they cut short is refused, never accepted on
the paths seen. The path bound was 256; holding 1024 paths, measured on
0800C4B4, costs about 300 MB and 5 s (the true ceiling is 1024 paths of
up to 20000 records each). Loops whose exit depends on unknown values stay
refused at any decision bound, unless the relational loop induction below
proves them. Because the
check sees every spelling, the earlier syntactic rule against statements
that only read `symbol.member` is gone.

**Relational loop induction (kit#137).** Only a refusal by one of those
bounds can become an admission, and only for a function with a loop, or one
whose paths merge (`tools/volatile_loop_induction.py`, one policy object). That function is
checked again with each loop cut at the target of a depth-first back edge
(control flow that enters a loop in more than one place refuses): a path
cuts a loop when it first reaches the cut point and ends when it
reaches it again, so each path covers one iteration, and the induction
covers them all. At a cut, a location the loop's strongly connected region
writes (r0-r12, lr, the flags, frame slots it stores at `[sp, #imm]`) that
no path from the cut may read is poisoned; a live one that holds sp, the
object's address or a value loaded from the object keeps its exact value;
every other live one gets a fresh value, the same in the real and the
stripped (or permuted) compile when both held the same value at the cut, and
marked as read back from memory. Memory outside the frame gets a barrier;
when a store it hides may hold a value read from the object, every load it
stops carries the object, so such a value is never laundered into an
ordinary pointer, and a store it hides may not hold a pinned member's
content, nor may a register or frame slot live across the cut (rule 5 would
lose the member's value). The existing comparison then runs on these paths,
with the cut and the back edge as events, and with the cut as a marker in
the lists of object loads (and of permuted object accesses) it compares, so
a load cannot move across a cut: equal lists mean equal counts per
iteration. At every back edge each compile must restore what it kept,
leave unwritten locations alone, hold no address in a fresh location, keep
sp, the escape state and its frame stores inside the region's slots, and
give each shared location its counterpart's value again. The slots are the
region's `[sp, #imm]` stores (and those of the third rule below). The flags
must be dead at the cut, and the region may not push, pop or write sp.

That second run decides functions the bound left undecided, so it does not
inherit the executor's call model, whose gaps (kit#215 and those found
while summarising loops) would otherwise become admissions. In it every
register a callee may read beyond its prototype is compared; afterwards r12,
lr and the flags differ between the compiles; the register a callee's ROM
return sites jump through holds a value named by the call's byte offset in
its compile, and also its earlier value when another return site may
leave it alone (for a callee whose return form the ROM does not show,
every r0-r3 depends on that offset); a register the callee may leave alone keeps
its earlier value, r2 and r3 after a runtime helper such as `__umodsi3`
included (an SWI compares all of r0-r3); outgoing stack-argument words belong to the callee
(after an escape a read of a named object passes them, since such an object is never in the
frame, while any other read that partly overlaps one still refuses); and
an access through any of those refuses. Pushes are allowed only in the
prologue, before sp moves; frame accesses below sp, not aligned to their
width or (before an escape) at a variable offset refuse, which also keeps
the shape of kit main's variable-offset frame read out of every loop; every
call and cut sees one word-aligned sp with no frame store below it, and sp
never drops below it; the saved slots join each escape snapshot; and r4-r11
must hold their entry values at every return. Untyped calls stay refused.
The invariants the proof rests on are listed in the module's docstring.

These rules carry the run further, each behind one switch on the policy object
and each reached only where the run would refuse or give up a cut:

* **A loop that escapes the frame** (`escaped_loops`). Where the frame
  escapes inside a loop (a local's address passed to a callee, say), the loop
  is entered with the frame already escaped: a snapshot of every frame byte
  but the push area at the cut, compared between the compiles, then frame
  stores as events and frame loads behind the cut's barrier, as after any
  escape. A store at a fixed frame address outside the push area is then
  admitted in the loop. A frame address stored in the frame, a store over a
  pushed register and a frame access at a variable offset still refuse.
* **Join cuts** (`join_cuts`). Where the loop cuts alone, or a function
  without a loop, still exceed a bound, paths are also merged where they
  rejoin. Arrivals at a join are grouped by the decisions made before its
  immediate dominator. The first arrival of a group goes on from a state
  generalised over what the region between the dominator and the join may
  write, forgetting every branch outcome learned there; a value a call left
  in a register is kept exactly, like an address. Every later arrival
  ends at the join once its state is an instance of that state, under the
  loop cut's back-edge obligations. A join the compiles do not share, or
  whose obligations fail, is not cut, and its paths are enumerated as before.
  A read-modify-write load and its store on either side of a join stay
  refused (rule 3 reads its window as straight-line code).
* **Frame slots held in a register** (`register_slots`). Where a loop of an
  unescaped frame stores at a fixed frame address through a register (a
  local's address kept in one), outside its `[sp, #imm]` slots, that slot is
  added to the loop's cut and the comparison is run again, as for a marked
  barrier. A store at a variable frame offset or over a pushed register
  still refuses.
* **BIOS wrappers returning through lr** (`bios_wrapper_returns`,
  `bios-wrapper-return-v1`). The ROM control flow that gives a callee's
  return sites does not close over an SWI, so what an exact BIOS wrapper
  `svc #n; bx lr` (the wrapper `bios-call-inputs-v1` reads its inputs from: an
  indexed Thumb function and an SWI GBATEK lists) leaves in r0-r3, its result
  included, is named by the call's byte offset in each compile. Two compiles
  that differ in size before the call then disagree there. The rule runs only
  inside `bios-call-inputs-v1`'s retry, the check's second invocation (and
  its repeat for ROM-table calls, below): where the run refuses there after
  meeting such a wrapper, it is repeated with the wrapper's one return site
  read from its bytes, the `bx lr` after the SWI.
  GBATEK (BIOS Functions; THUMB.17) has the BIOS return to the instruction
  after the SWI and keep R2 and R4-R14, the caller's lr among them,
  unchanged; that the values it leaves in R0, R1 and R3 do not depend on the
  caller's return address is the premise each report using the rule prints.
  A unit admitted without it keeps its record, and a repeated run that
  refuses keeps the first refusal.
* **ROM-table calls** (`rom_table_calls`, `rom-table-call-v1`). A call
  through a typed function-pointer table (`bl _call_via_rN` with rN loaded
  from `S[k]`) keeps an opaque callee, so what it may leave in r0-r3 is named
  by the call's byte offset, and a register the callee never touches can
  differ between compiles at the next call that compares it (0x0813C0EC's
  second `g_callbacks_0836D4B8[0]` call). Where `config/data_symbols.json`
  maps S into the cartridge ROM, the aligned word at S + 4k outside every
  indexed function fixes the callee: an odd word naming exactly one indexed
  Thumb function (not a thunk or a pinned runtime, no mirror), called as
  `bl func_X` with its ROM interface and return form, or the boot IWRAM
  image's clear routine entry as its function table names it, inside the
  derived image, with its pinned bytes: the one image routine whose return
  the induction's callee premise covers (the copy, pinned as well, and the
  fill stay opaque). The routine's interface is read from its pinned bytes:
  every instruction decodes, the entry is `push {..., lr}` saving only r4-r7, the
  one return is `pop {r0}; bx r0`, entered only at its first instruction,
  nothing branches back to the entry, every other instruction is an ALU
  operation, a compare, a load, a store or a branch inside the routine, and
  none touches sp, lr, pc or r8-r12, register lists and implicit operands
  included. Anything else keeps the call opaque, and a prototype naming a
  register the callee does not read refuses. The rule is a retry around the
  check's two invocations, in this order: the plain comparison, then
  `bios-call-inputs-v1`'s retry with the BIOS wrapper rule inside it, both
  with every table call opaque; only where both refuse after a run met a
  call whose callee the ROM fixes, both run once more, in the same order,
  with those calls resolved. The escaped-local retry and
  `identical-compile-v1` come after it, as they come after
  `bios-call-inputs-v1`'s retry. A unit either invocation admits keeps its
  record; the record of the pass that admits names this rule, and
  `bios-call-inputs-v1` and the wrapper rule where that pass used them; a
  repeated run that refuses keeps the first refusal. The resolved callee is
  treated as a direct call; for the clear routine the report states the
  image premise `iwram-boot-image-unmodified-v1` and the induction's callee
  premise naming the routine and its call sites. Its memory effect stays
  opaque, as for every callee.
* **Absorbed decisions** (`absorbed_decisions`). In the run with join cuts, a
  decision made inside the region of a join the path opened stops counting
  toward the per-path decision bound: every other arrival of its group ends
  at that join, so such decisions no longer split the paths after it. The
  bound is a cost bound only; the decision lists, the other compiles' replay
  and every obligation are unchanged, and the run still ends within the path
  and step bounds. It changes only a run that met the decision bound.
* **Own-member stores** (`own_member_stores`). A store behind a barrier that
  writes a pinned member, at its offset and width, a value whose every pinned
  load reads exactly that member (`winin_lo &= ~0x20;` in a joined block or in
  a loop) is not pinned content behind the barrier. The rule that refuses such
  content keeps a member's value out of memory a later load would read back as
  a fresh value, so a copy of it stored into a member could not be compared as
  a self-assignment; here that memory is the member, and every later read of
  it is compared with its value as before. A store of a member's content
  anywhere else, or of another member's content, still counts. The check is
  the one every barrier makes, so the rule applies alike at a loop's cut, at
  its back edge, where a join's region opens and where its paths meet. Where
  it applies, a join that was not cut before is cut, and a loop cut or back
  edge that refused such a store before passes it; no saved report has such a
  join or loop.

A report that relies on it says so in the semantic record:
`loops by relational induction at instructions [N, ...]
(relational-loop-induction-v1, premise: callees preserve r4-r11 and sp, and
leave their return address only in the register their ROM return sites jump
through)`, adding `paths merged at instructions [...]` and `cuts entered with
the frame escaped at instructions [...]` where the two rules were used, and
`pinned members' own content stored back behind a barrier at offsets
[0xNN, ...]` where own-member stores were passed, and `BIOS wrappers
returning through lr: func_X (SWI 0xNN Name) (bios-wrapper-return-v1,
premise: ...)` where the wrapper rule was, and `ROM-table calls: S[k] at
instructions [N, ...] -> 0xADDRESS (...) (rom-table-call-v1; ...)` where
table calls were resolved. A function it cannot prove keeps the bound's message, followed by
`; relational loop induction (kit#137): ` and the reason. The rule is on the
default path because it only turns that refusal into an admission and prints
its premise in each report that uses it; no saved report reaches a bound, so
none changes. The same holds for its two rules: each runs only where the run
before it refuses, and needs no premise of its own. The opt-in BIOS fill rules, by contrast, change walks that
already admit.

**Identical compiles** (`identical-compile-v1`). A unit every rule above
refuses (a bound, the induction, the escaped-local retry, or any other rule)
is admitted after all when the qualifier changed nothing in it: the stripped
compile is the real one character for character, the source names the object
only by its members, and no assignment, compound assignment, `++` or `--`
writes a volatile member (directly, through a parenthesised GNU C lvalue, or
as the middle operand of a conditional an assignment follows). Then every
access of the real compile is one the stripped compile makes, which is all
rules 1-5 compare. What an identical pair does not exclude is an access to a
pinned byte without its name, such as an alias store, which compiles the same
either way; elsewhere the permuted compile catches it, and here the lexical
rules are the only guard, in two independent passes. One is `plausible.py`'s:
the member and whole-object rules with nothing admitted, and kit#357's access
walk, which must find every use a plain access. The other is a list of what
is allowed: walking outward from `symbol.member` past parentheses, casts and
any comma or conditional group around it, it must reach an operator or
keyword or a called function's name, never `&`, `sizeof`, `__typeof__`,
`__extension__`, `__real__` or any other word; a member array is indexed by
one in-bounds literal, and nothing is taken from a non-pointer member but its
value. The write rule keeps out an all-ones store, whose load agbcc's combine
drops even under the qualifier. Writes to members that are not volatile stay
ordinary code. No number may be an address inside the object (a literal of
the source, or a literal word of the compile, where agbcc folds constant
arithmetic), since no rule of this check follows an address that names no
symbol; a numbered base plus an offset, and an address computed at run time,
are unknown memory here as on every route of the check. What the check's own
reading of the unit fails closed on refuses too: an assembler label, which can
give the object a second name, a digraph, unbalanced braces. Under the CpuSet
selectors a refusal stays final. The record says `` `symbol` stripped of
volatile compiles to identical code (identical-compile-v1): `func_X` the same
instruction for instruction ... names the object only by its members ... ``.
Like the induction it only turns a refusal into an admission and needs no
premise: no saved report reaches it.

The match report records `* allowlisted volatile: ...` for each such object,
with the header's SHA-256, and `* allowlisted volatile semantics: ...`, which
lists the paths and the instructions explained as read-modify-write loads and
chained re-reads. Saved reports are refused unless both records equal a fresh
recomputation, which recompiles both versions. match.py runs both checks
once, before any profile selector, so they apply on every path. That
includes the selectors that write their own reports, such as the owner,
addressed and signed runtimes, private float, palette and switch constants.
A failing check makes the source IMPLAUSIBLE and the selector never runs.
Every report puts the records directly after its
`* source plausibility: plausible` line. If a selector's report has no such
line, the report and any `--emit` output are removed and no MATCH is
printed. `report_matches` compares the records centrally and gives each
profile validator the report without them. The premise is that the pinned
declaration is the original program's. The byte comparison, linking and
every other check are unchanged.

The explicit owner selector
`--owner-runtime-profile bounded-buffer-bios-fill-overwritten-control-stores-v1`
adds a conditional ordinary-memory policy for exact overwritten constant stores.
It authenticates the pinned declaration and local CpuSet source contract, then
checks the real, qualifier-stripped and permuted compiler outputs. Load-time
provenance and typed event correspondence preserve every surviving effect's
order, address, width and value. A removed constant store must have a complete
same-member overwrite. Intervening reads qualify only as independently classified
exact-width forwarded constants with a sole copy use; an intervening plain store
qualifies only as a complete scalar member in the same authenticated object with
proven disjoint byte intervals. Unknown effects, live reads, calls, branches,
returns, overlap and unsupported provenance remain barriers.

This policy explicitly assumes stable ordinary memory without asynchronous,
hardware or external observers. It establishes no MMIO equivalence, physical
readability, callee behavior or termination. The ordinary default policy remains
unchanged. Native reports bind the selected policy, producer/runtime pins and
fresh semantic evidence; inventory-only manifests cannot establish admission.
The USA blend-alpha keyframe callback at `0x08006720` uses
`--addressed-signed-runtime-profile compiler-signed-runtime-data-v1`. Its
three native compiles each have a read-only search through four-byte records.
The checker verifies the zero starting index, signed interval boundaries and
one-record increment. A fixed-point analysis over the original CFG proves
that the index is the only loop-modified value live at the next iteration.
The volatile comparison uses a symbolic index and checks every outcome of a
single arbitrary iteration in all three compiles, including both paths that
write the named BLDALPHA bytes. The proof assumes stable ordinary
records and mutually disjoint valid records, event, payload and shadow storage. The callback
writes display shadow RAM at `0x0300098C/D`. Updater `0x08000718` programs DMA0
to upload those bytes to BLDALPHA. A native execution test follows the original
installer and scheduler on a three-keyframe input.

The USA window writer at `0x0811435C` uses the existing
`--owner-runtime-profile bounded-buffer-root-return-scratch-v1` for its
12-byte local interpolator. The two original scene calls at `0x081147F0`
and `0x08114820` use window tasks retained from the WIN1H/WIN0H constructors
and centers at rows 72 and 71. The recovered loop visits each admitted row's
left and right byte. Their packed volatile fields reproduce the four original
reads immediately preceding stores. A qualifier-stripped build retains the
four reads that supply the values. Swapping the field names moves all twelve
accesses to the other byte. Replay checks the caller, live payload getter,
two interpolators, nested geometry and the shared scanline transfer to HBlank DMA.
The row bound assumes the original initialized scene and live exclusive buffers.
For the native controls and 21-frame scene test, set `FFTA_SHIFTED_WINDOW_ROOT`
to the matching game checkout.

The finite local-word verifier also handles the 148-byte caller at
`0x080C6858`. It builds a 48-byte stack list containing pointers to the game's
264-byte unit records. Both script sites pass exactly twelve records. The
active branch selects a prefix of zero through twelve pointers in traversal
order. The other branch clears the records and selects all of them. The list
is read by the history initializer before its caller releases the stack
frame. Only the pointers to units survive in the allocated state.

At `080C68EC` the same finite-local selector uses the existing conditional list
query contract. The installed clearer zeros the entire 196-byte state. The
query writes a pointer for each node before selection begins. The owner reads
the first word of each returned object and keeps the first two pointers that
equal one of the 24 primary scene record addresses. The four history values
are 18, 5, 8 and 2. The final current state is zero.

The existing query contract assumes a finite, acyclic list of at most 13 nodes.
The test executes the original menu call site and all of its callees with a
placed queue for each length from zero through thirteen. It checks the complete
state against the expected record selection, including repeated entries and
early exit. The original boot installer supplies the clear routine; the CPU
test models its three BIOS CpuSet operations.

The USA history initializer at `0x080C62CC` copies an ordinary word list
before reading and updating the display shadow. Two script call sites pass
exactly twelve unit records to a builder with twelve stack slots. Filtering
can reduce the copied count to zero. Another entry at `0x080C7484` forwards
the supplied array and signed count unchecked. Its caller must provide at
most 24 readable, aligned words separate from the allocated state, control
shadow, animation, palette, installed callbacks and private stack saves.
A nonpositive count skips the copy. The native proof checks the root heap
constructor, installed clear and copy routines, and all three compiler objects.
The ordinary semantic comparison covers the three blend-byte reads, its write
and the separate display halfword. It assumes successful allocation, stable
initialized memory and the reviewed callback image resident in IWRAM.

The USA BG3 scroll scene at `0x080EF484` creates a 36-byte scheduler payload
and a 12-byte scroll child. Its graphics and scheduler heaps occupy separate
parts of the same EWRAM scene allocation. The child provides 160 halfwords of
scroll data followed by two separate DMA banks. The ordinary verifier checks
the whole callback after a native proof bounds the variable loop. The first
fill writes all 160 rows. The subsequent calls update even prefix lengths
from 0 through 72 and enter phase `0x103` when the counter reaches 74.
The proof requires normal scheduler entry, live successful allocations, an
available graphics slot, private descriptor frames and stable task ownership.
The original, stripped and layout-perturbed objects have the same 23 typed
relocations. A native test follows the original initializer, allocator and
scheduler and reproduces bank and shadow writes when these premises fail.

**Escaped-local extents (`escaped-local-extents-v1`,
`tools/escaped_local_extents.py`).** Once a stack address escapes, the rule
above makes every frame byte observable, compiler spill slots included. Two
compiles that spill different values to a slot no C code can reach are then
refused although they behave the same (0x0811B3B0 spills a byte in one compile
and an address in the other to `sp+0x30`). When the semantic check refuses on
the default path (not under the CpuSet interface selectors), match.py runs it
once more with each compile's frame layout. Each of the three compiles is
repeated with `-g`; its `.text` and parsed instruction stream must equal the
checked compile's, and its DWARF 2 information gives every named local's frame
slot, size and scope. In that run:

* the function must have agbcc's frame shape: pushes of callee-saved
  registers and `lr` (a prologue that pushes `r0`-`r3`, agbcc's varargs save
  area, is refused: those slots are data, as above), then at most one `sp`
  decrement, and `sp` changes nowhere else but in epilogues that only pop,
  restore r8-r11 and return;
* every escaping frame address (a call argument, an argument register the
  callee may read, a stored value) must lie strictly inside exactly one named
  local whose scope covers the escaping instruction; a local it is one past
  the end of escapes with it, in any scope. A frame address kept in the frame
  outside an internal slot must sit in an escaped local or a stack-argument
  word, and escapes in turn;
* every consumer of an escaping address is recorded: the callee and register,
  the local or stack word it is kept in, or the store target, which must be
  proven ordinary RAM (never I/O such as a DMA source register, ROM or an
  unknown pointer). A `memcpy` with a constant count inside the local is
  proven when the ROM copy helper it links to (`func_081443FC`) matches its
  pinned SHA-256 and the source defines no `memcpy`; it returns its
  destination. Every other consumer is listed in the report as premised;
* after an escape, a screen (not a proof): a value read back from the frame,
  a result of a call that was given a frame address, or a word of memory read
  straight after such a call may be stored only to proven RAM, and a `memcpy`
  of frame bytes that may hold a frame address may copy only to the frame or
  to proven RAM; a word store of it, or a copy to RAM, is listed. A frame
  address that a premised consumer leaves in memory and this function passes
  on by another route (in pieces, after a later call or store, through a later
  call's result, or by a `memcpy` from non-frame memory) is not screened: it
  rests on premise 1 through that consumer, which the report lists;
* the escaped locals stay observable as before. A slot of the function's own
  frame (between the body `sp` and the saved registers) that no escaped local
  and no stack-argument word overlaps is internal: its stores are not events,
  its loads forward across calls and must be exact, and only a pointer not
  computed from `sp` is disjoint from it;
* a frame load that is not forwarded (it stopped at a call) is refused when an
  untraced store outside the escaped locals may overlap it, so no internal
  value, and no frame address kept in one, comes back as an unknown value. A
  frame read before any escape is bound as above and is no such load. A
  variable frame offset may reach every slot but the saved registers (before
  an escape exactly the push area above; after one, every byte a push still
  holds), and an escape after such a store compares the order of the stores
  that can reach the escaped locals (in place of every local byte, since the
  other slots stay internal); the record then names the frame-read premises.
  An untraced store that a later store has overwritten still refuses a load
  it may overlap, a conservative refusal that only hand-written code (a
  saved slot overwritten by a plain store) reaches.

The report then carries `* allowlisted volatile escaped-local extents
(escaped-local-extents-v1): ...` with, per compile, the escaped locals, the
premised and proven consumers, and the premises: each premised consumer, and
any code reached through a pointer it keeps, stays within the declared extents
of the locals listed with it, the declared types are the original's, and
hardware gets a frame address only through a listed consumer; a pointer not computed from `sp` reaches no frame byte outside the
escaped locals and a variable frame offset no saved-register slot; a callee
reads or writes no stack word beyond its prototype's arguments and takes no
input in r4-r11; and the `-g` twin's DWARF describes the checked compile's
frame. A reviewer audits the premised consumers by name: a length-taking
helper given a frame address (a CpuSet wrapper, an LZ77 decoder) is exactly
where premise 1 can fail. If the second run refuses, the report keeps the
first run's refusal. `escaped_local_extents.POLICY.enabled = False` turns the
rule off. Inlined subroutines in the DWARF are not modelled and refuse.

The volatile check on the default path (not under the CpuSet interface
selectors, and not for 0x0800C4B4, 0x080C62CC, 0x080EF484 and 0x08006720, which
have comparers of their own) runs in this order, each step only where every step
before it refused: (1) the plain comparison, where a bound refusal is answered by the
relational loop induction; (2) where a run of (1) met an exact BIOS wrapper,
`bios-call-inputs-v1`'s retry, with the BIOS wrapper rule inside it and the
induction as in (1); (3) where the induction's runs in (1) or (2) met a call
through a ROM function table whose callee the ROM fixes, and whose prototype
names only registers that callee reads, (1) and (2) once more with those calls
resolved (`rom-table-call-v1`); (4) the escaped-local retry, which runs (1) to
(3) again with each compile's frame layout; (5) `identical-compile-v1`; (6)
`kept-member-stores-v1`, below, which runs (1) to (3) again with the frame
layouts and its two rules.

**Kept member stores and BIOS frame arguments (`kept-member-stores-v1`,
kit#165).** The last fallback: match.py runs it only where the check, the
escaped-local retry and identical-compile-v1 have all refused (never under the
CpuSet selectors), so no unit they admit reaches it and no saved report changes.
It is the escaped-local retry once more, on frame models built afresh, with two
rules on:

* **Kept member stores.** A store to exactly a volatile member that a later
  store of exactly that member overwrites is the qualifier's effect when the
  stripped compile drops it as dead (0x08137CC4 and 0x08030E50 clear the window
  bytes twice, with other members stored between). Only a pinned object that
  `config/data_symbols.json` places wholly in ordinary RAM (EWRAM or IWRAM, the
  placement the overwritten-control-store selector of kit PR #119 requires)
  keeps a store. Each explored path of the real compile whose trace proposes
  such stores is run again with them left out of the trace, and that run is the
  proof: before the member is stored again there is no call and every trace
  event is a store; every store there, and every load but an exact re-read of
  the member, is apart from the kept bytes: other bytes of the pinned object
  through its own name, a frame slot, or a data symbol the map places wholly in
  ordinary RAM outside the pinned object.
  So an I/O register (a DMA source or control store may start a transfer that
  reads the member), a second name for bytes of the pinned object, a name the
  map lacks, ROM, a constant address and an unknown pointer all refuse. An
  exact re-read (same address, same width) forwards the stored value as from any
  store; both riders have one, and the overwriting store's own read-modify-write
  load is another. The run must give the same kinds of events in the same order
  as the first run, less the kept ones; its own addresses and values are the ones
  compared with the stripped compile's. A kept store is still a store record, so
  it still needs its own read-modify-write load, and the permuted compile still
  sees it.
* **BIOS frame arguments.** Under escaped-local extents a frame address in a
  call event is its distance from the entry `sp`, which a spill slot only one
  compile has moves (0x08137CC4's CpuSet fill temporary is `sp-0x28` in the
  real compile, `sp-0x20` in the stripped one). For a callee that is an exact
  BIOS wrapper (an indexed Thumb `svc #n; bx lr` with `n` in `BIOS_CALLS`), a
  word-aligned body `sp` in both compiles, and an input GBATEK documents as an
  address (`BIOS_ADDRESS_ARGUMENTS`: r0 and r1 of CpuSet, CpuFastSet,
  BgAffineSet, ObjAffineSet, LZ77UnCompWram and LZ77UnCompVram; r0 of
  SoundGetJumpList), it is compared as the escaped local it lies in (start from
  the first escaped address, size), the offset inside it and its alignment. The
  escape snapshot taken at that call already compares the local's bytes from
  the same origin. A frame address in any other input (Div's operands, CpuSet's
  control) and any other callee keep the raw comparison. What such a call
  leaves in r0-r3, r12, lr and the flags carries its raw arguments, as under the
  CpuSet local-source selector: GBATEK's BIOS leaves results or garbage in r0,
  r1 and r3, which may depend on the addresses, so `return Div(&fill, ...)` or a
  returned CpuSet r0 still differs between two frame layouts, and such a value
  is refused as a frame address escaping when it is stored outside the frame or
  passed to a call, also in a register the next callee may read. In the
  stripped compiles of 0x08137CC4 and 0x08030E50, r3 still holds the first
  fill's output at the second fill, so both are admitted in
  bios-call-inputs-v1's retry, under the GBATEK interface of CpuSet (it reads
  r0-r2), whose clause their records carry.

The semantics record then lists `kept volatile member stores at [...]
(kept-member-stores-v1): ...` and `BIOS call frame arguments compared by their
escaped local: ...`. The kept stores' entry states only what was checked: on
each path where the member is stored again, the compile as written keeps the
first store and the stripped compile drops it; each stores exactly one member of
the pinned object, which the map places in ordinary RAM; and between it and its
overwrite there is no call, every store is proven apart, and so is every load
except an exact re-read of the member. It names no premise and claims no equal
behaviour: the record's opening reads `compiles to the same events but for the
member stores listed as kept, which it drops where the member is stored again`
in place of `compiles to the same behaviour`. The two compiles
do differ for anything that reads the member between the stores; in the game
the VBlank callback 0x080004B0 can start a DMA of the shadow block from
0x08000718. What the rule establishes is that the qualifier keeps those stores,
as the ROM does, which is the evidence the check exists for. The BIOS entry
carries its premise: the BIOS uses its GBATEK address inputs only to address
memory, so it observes the bytes there and not the address's distance from the
caller's entry `sp`. A pass that uses neither rule is refused.
`volatile_semantics.KEPT_MEMBER_STORES.enabled = False` turns the pass off; a
refusal keeps the first run's message.

**Why the default path.** This pass only turns a refusal into an admission, at
the very end of the default route, so like the kit's other rules of that kind it
sits behind one policy object (`KEPT_MEMBER_STORES`) and adds no selector. It differs
from the explicit `bounded-buffer-bios-fill-overwritten-control-stores-v1`
selector (kit PR #119) in three ways. That selector is opt-in; it drops only
overwritten *constant* control stores, with narrowly classified forwarded reads
and same-object disjoint stores between; and it admits under the premise of
stable ordinary memory with no asynchronous, hardware or external observer. This
pass keeps a store of any value, requires the same ordinary-RAM placement of the
object, allows between the two stores no call, only stores proven apart, and only
loads proven apart or exact re-reads of the member (so no I/O and no second name
for the object), and states no premise for the kept stores.
The three native fixtures of PR #119 store `win1h_lo = 0;` and then
`win1h_lo = 19;`, with nothing between them (`test_overwritten_native`), with a
`win1h_hi` copy between (`test_overwritten_forwarded_native`), and with that
copy and a `display` store between (`test_overwritten_disjoint_native`). The
default path refused all three; it now admits them through this pass, with its
record, and the selector still admits them under its own record.

A passing semantic check still requires plausible source and complete ELF bytes
identical to the ROM before a function earns match credit.

**Residual risk:** the semantic check can refuse genuine code but cannot
accept an unexplained effect of the qualifier, within its model. The model
has these gaps:

* It refuses legitimate volatile semantics that an ordinary declaration would
  optimise differently. Examples are reading a flag twice
  (`if (x) ...; if (x) ...`), spin loops and repeated stores that the kept
  member stores rule does not cover (`x &= 0xF0; x |= v;`, 080D4DA0, reads the
  first store back into arithmetic). Such functions cannot use the allowlist.
* The provenance and prototype rules cost some legitimate spellings:
  - a user of the object cannot define macros containing `&` or names of
    the pinned declaration (such as `u8`);
  - `a & symbol.x` must be spelled `symbol.x & a`;
  - users cannot cast through struct or union bodies or `(*)` declarators,
    which also refuses function-pointer prototypes such as
    `void (*)(void)` in such a file;
  - callees need a fixed one-word-per-argument prototype;
  - a dead load into an argument register is refused unless that register
    is overwritten before the next call, whatever the callee's prototype
    says, when the callee is not an indexed Thumb function whose CFG closes
    (indirect calls, BIOS calls, recursion, switches), or when its ROM code
    reads the register.
* The permutation refuses any access to a pinned member that is not made
  through its member's name. A computed offset that happens to equal a
  member's is a false refusal. The check assumes agbcc places full-width
  byte and halfword bit-fields exactly as the layout computes (an agbcc test
  compares the shipped declaration's compiled offsets with the model). It
  needs at least two pinned members of each declaration form, and fails
  closed otherwise. The object's address can be taken only as a whole-object
  argument at a void-pointer parameter (kit #375), so code that passes it on
  any other way (the `08000718` DMA source) cannot use the declaration.
* Variable subscripts into the object (`symbol.unknown_48[i]`) are always
  refused. None of the 173 parked and matched sources that reference the
  block uses one. A rough ROM scan finds a register-offset access through a
  block base in about 5 of the 373 functions of 2 KiB or less that load the
  block's address (080917F8, 080D38B4, 080EEB50, 080EFD50, 08112AEC). Those
  would need another member spelling or cannot use the allowlist.
* It is order-sensitive. Stores, calls and object loads must happen in the
  same order in both compiles, and volatile accesses are ordering barriers
  that the stripped compile may schedule across. A function whose stripped
  compile legally reorders a store around a pinned access is refused even
  though both orders compute the same thing. The four recoveries keep their
  order.
* The read-modify-write shape is empirical. It comes from agbcc's output for
  the recoveries, and a genuine store whose value is computed between its
  load and its store would be refused. Only constant arithmetic whose result
  reaches the store's value register through copies, and copies or literal
  loads that reach the store's operands, may sit there.
* Halfword members have further false refusals. A narrow read
  (`(u8)symbol.bg0cnt`, `symbol.bg0cnt & 0xFF`) is refused because the
  stripped compile narrows it to an `ldrb` of the low byte, which the overlap
  rule refuses. A signed read (`(s16)symbol.bg0cnt`) is refused because the
  normaliser does not equate the two compiles' sign extensions. The mixed
  chain `symbol.bg0cnt = (symbol.win0h_lo = a)` is refused, while
  `symbol.win0h_lo = (symbol.bg0cnt = a)` passes.
* It reasons about agbcc's assembly. It assumes cc1's output is what the
  assembler encodes.
* The read-back rule refuses an object offset computed from any byte or
  halfword local read back from memory, and turns branches on such values
  into decisions; the extra, possibly infeasible, paths count against the
  1024-path and 32-decision bounds (080D3CB4 goes from 73 to 79 paths).
* Callee interfaces assume the ARM calling convention for r4-r11 (a callee
  that reads a callee-saved register as a hidden argument is not modelled,
  as before), that capstone reports each Thumb instruction's register reads
  and writes, and that `func_XXXXXXXX` is linked to that address (the byte
  match enforces it). The all-ones exception rests on the permutation:
  without the permuted compile every pinned store still needs its load.
* It does not police reads that stay in both compiles. These are ordinary
  code that any declaration produces, and the general plausibility rules
  apply to them.
* The executor is new modelling code. A modelling error shared by both
  compiles could equate different computations. Unknown instructions,
  addressing forms and transfers fail closed.

Focused checks: `PYTHONDONTWRITEBYTECODE=1 python tests/test_plausible_volatile_allowlist.py` and
`PYTHONDONTWRITEBYTECODE=1 python tests/test_volatile_semantics.py` (the latter compiles with agbcc when it is installed);
`python -m unittest discover -s tests -p 'test_volatile_indirect_calls.py'` covers typed indirect calls,
and `tests/test_volatile_escaped_extents.py` the escaped-local extents.

It handles the compiler stage as `cc -> .s`, so it works with a classic cc1
(GCC 2.9 / agbcc), with modern gcc and with clang. Any toolchain other than
the default, outside a library unit's own, is exploration only: the diff is
printed and the verdict is `NOT VERIFIED`:

```sh
python tools/match.py 0x08017514 --flags "-mthumb-interwork -O2"
python tools/match.py 0x08017514 --cc clang \
    --flags "--target=arm-none-eabi -mthumb -O2" \
    --assembler arm-none-eabi-as --objcopy arm-none-eabi-objcopy
```

On Windows with WSL, the whole chain runs inside the distro and the bytes are
read back over (`--wsl Ubuntu`, `--wsl-path` for where the toolchain lives).

Note that some old cc1s (agbcc, GCC 2.9) **do not run the preprocessor** — the
tool runs `cpp -nostdinc -undef -I include` first and hands the result over.

## Explicit mixed-return inert spins

`match.py --control-flow-profile mixed-return-inert-spin-v1` selects the
separate `elf-symbol-thumb-mixed-return-inert-spin-v1` report profile. Ordinary
matching and all older schemas keep their existing return-reachability rule.
The new profile requires a normal verified return (with one exception, below)
and at least one reachable instruction without a graph path to a return.
**Every** such instruction must either be an unconditional narrow Thumb branch
to its own address, or belong to a terminal tail: a straight-line chain of
two-byte instructions, each whose only successor is the next instruction, that
ends in such a self-branch. A tail
instruction cannot be a branch, call or interrupt, push or pop, stack
adjustment, or write SP or PC, so a conditional exit, `bl`, frame change or
indirect transfer refuses. Pure-spin functions, multi-instruction cycles other
than the call loop below, and branch feeders remain excluded. Reports list the
tail instructions in an optional `tails` record and then state the tail
summary; reports without one keep the self-branch-only meaning, digest and
summary.

The one exception to the return requirement is a function with **no**
reachable return whose only cycle is a call loop, such as
`for (;;) func_08003398();` after some setup. Its reachable instructions must
be one contiguous run from the entry in which every instruction falls through
to the next, except the last: a narrow unconditional `b` back to the loop
head. So there is exactly one cycle and no exit; a conditional branch, a
second cycle, a pop, an interrupt or an indirect transfer anywhere refuses.
The straight-line prefix before the head may hold the frame setup (push,
fixed SP adjustments), stores and typed calls. Inside the loop every
instruction other than the closing branch is an ordinary typed call to an
indexed Thumb function or a straight-line instruction without a store, push
or SP write, and the loop holds at least one call, so a function whose only
cycle is `b .` stays excluded. Such reports carry an optional `loop` record
(`head`, closing `branch` and the loop's call offsets, with `spins` empty),
state their own control-flow line and summary, and keep every other check
and the data, replay and status rules below. The claim is only that, if each
callee returns, the function never returns and does nothing in the loop but
load, compute and call; it does not prove that the callees return.

The complete converged instruction, stack/provenance, local-alias, call and
literal checks still run on every reachable instruction, tails included,
including checks after return classification. A tail only escapes the
obligations at a return, which it never reaches. A fixed frame may remain
allocated on the spin arm; actual returns must balance it. Ordinary typed
mapped Thumb calls and fixed frames are supported. Typed named data is
admitted exactly as `elf-symbol-thumb-data-v1` admits it: undefined global
object symbols mapped in `config/data_symbols.json`, `R_ARM_ABS32` with signed
addends, each a complete aligned in-function literal word loaded by reachable
PC-relative code. Such reports carry an optional `data` record of offset, name
and addend, bind the data-map digest in the proof and the
`* data symbols SHA-256` line, and replay relinks and rechecks every word.
Buffer proofs, switches, function relocations, indirect-call thunks and
signed/unsigned division/remainder or software-double profiles cannot be combined with this
profile. No automatic fallback or caller-address exception selects it.

Only the fixed approved agbcc `-mthumb-interwork -O2` configuration is accepted.
The original ELF must own one complete Thumb function and its pools, without
other allocated contents or unresolved relocations. Both function indexes
must agree with that complete extent. Reports bind source/header inputs,
both index snapshots, full bytes and canonical derived call/frame/spin
evidence. Every report replay freshly compiles a captured copy of the entire
existing `source_paths` dependency universe, inspects the original ELF and
typed link, and reruns the CFG and plausibility checks. Rehashed metadata is
not a substitute for this provenance. Replay has bounded subprocesses,
nonrecursive guards and disk-backed cleanup; it fails closed when unavailable.

Status selects this policy only from its explicit saved schema, never from
an address or a failed ordinary verification. Fresh no-write verification
also requires the saved new-schema report to replay successfully; stale
inputs require `--write --verify` to regenerate and replay it. A report header
selects policy but cannot grant a match. Mixed, stripped or downgraded proof
markers do not relax the old verifier. The existing push/status gate uses
these same checks.

This proves a narrow local machine-CFG property, not termination, initialized
locals, general C definedness, arbitrary pointer safety, callback semantics
or external-callee correctness. A conditional loop with an exit already
accepted by the ordinary profile can still run forever. Source contracts,
plausibility and separate semantic review remain required.

## Canonical 64-bit left-shift runtime

Natural C shifts that emit `__ashldi3` automatically select
`elf-symbol-thumb-ashldi3-target-v1`. Only the canonical undefined global
compiler symbol can bind to the complete Thumb runtime at `0x0814220C`.
Both function indexes must agree on its unique nonoverlapping span and
instruction count; its complete body hash and closed-leaf return/stack proof
are checked. A focused test recompiles the local agbcc split-word reference
algorithm and requires the exact pinned body.

The ABI takes the low/high words in `r0`/`r1` and the shift count in `r2`, and
returns the low/high result in `r0`/`r1`. The versioned semantics describe the
actual ARMv4T register shifts. They agree with unsigned C left shift for counts
0 through 63; the profile does not claim that C shifts outside that domain are
defined, or prove a caller's shift-count range. Caller analysis retains the
ordinary conservative register clobbers, fixed-frame checks and return-address
provenance. Mapped data literals and scalar frames are supported; other callees,
runtime profiles, function literals, switches and call thunks are excluded.

Reports bind the source and headers, both function indexes, data mapping,
complete caller bytes, ROM snapshot and fixed toolchain. Cached validation
recompiles and relinks captured source and reruns plausibility. Addressed
aliases, interior/odd runtime addresses, wrong or overlapping owners, modified
runtime bodies, mixed profiles and stale evidence fail closed. The normal
matcher, status verification and publication gate use this same automatic path.

## Canonical 64-bit logical-right-shift runtime

Natural unsigned 64-bit `>>` expressions emitting `__lshrdi3` automatically
select `elf-symbol-thumb-lshrdi3-target-v1`. The complete Thumb runtime at
`0x08144378..0x081443AE` is pinned to the fixed-compiler split-word reference:
54 bytes, 27 instructions, low/high input and result in `r0`/`r1`, count in
`r2`. A conservative CFG proof requires every call's count to be in 0..63;
unknown, negative or excessive counts are rejected. It recognizes bounded
nonwrapping register arithmetic, masks and adjacent comparison guards. Unknown
loads discard numeric facts. Both indexes, complete runtime bytes, typed ELF
relocations, caller stack/return provenance and fresh source replay are checked
as for left shift. Explicit runtime identifiers in preprocessed source, addressed
aliases, mixed operations/profiles and forged or stale evidence are rejected.
Mapped data and fixed scalar frames remain supported. Existing left-shift
reports and count semantics are unchanged.

For `__pack_d` at `0x08142BE8`, `--unit-toolchain old-agbcc-O2-v1`
selects `elf-symbol-thumb-dp-bit-pack-d-lshrdi3-v1`. The caller covers
332 bytes in the ROM-authenticated 3552-byte dp-bit unit. Its call at
`0x08142C64` passes the same CFG count and frame checks. The report binds
the canonical unit row and compiler binary digest, then replays the
complete source with `old_agbcc -mthumb-interwork -O2`. This schema
requires the original relocatable object with no orphan sections excluded.

## Canonical float multiply, unsigned conversion and double comparison

Natural C that emits `__mulsf3`, `__fixunssfsi`, `__extendsfdf2` or `__ltdf2`
automatically selects `elf-symbol-thumb-sf-mul-fixuns-target-v1`. Only these
canonical undefined global symbols bind to `0x08143CEC`, `0x081428AC`,
`0x0814432C` and `0x0814379C`, respectively. The fixed agbcc
`-mthumb-interwork -O2` toolchain is required. Multiply consumes float bits in
`r0`/`r1`; unsigned conversion consumes float bits in `r0`. Both return in
`r0`. Extension consumes float bits in `r0` and returns double high/low words
in `r0`/`r1`. Comparison consumes two double high/low pairs in `r0` through
`r3` and returns the pinned target comparison code in `r0`.

The approved complete ROM SHA-256 is
`43fc8204c6dceee58828aebc7af0c72eb807e99f35ad641c8bb0a4fa8b6edc19`.
All seventeen complete runtime bodies and twenty-three native dependency edges in
`software_float_profile.py` are pinned. Both indexes must agree on exact,
unique, nonoverlapping Thumb owners and reachable instruction counts, including
the helpers' trailing literal pools. Legacy truncated or linearly counted
metadata is rejected.

A runtime-specific check reuses bounded native CFG/body partitioning and then
tracks actual register saves, local stack words, all return paths and bounded
formal output writes. Dependency footprints are applied only after the
dependency itself passes. Every return restores `r4` through `r11`, balances
`sp`, and transfers through the saved entry return address. All four public scalar
helpers have no external writes. The double unpacker may write only its
five-word formal output record; existing single-precision outputs keep their
four-word bound. A private double-construction helper reads exactly one formal
stack word at entry SP. Every call must establish that whole word in its own
local frame on every incoming path, separate from saved registers. Only this
pinned helper enables the adjacent pop-register, add-SP-four, branch-register
return shape, with actual saved-LR provenance and balanced SP independently
proved. The double packer permits bounded byte and halfword local stack stores;
any overlap with a saved register rejects and narrow accesses cannot fabricate
saved-register provenance. Default CFG and runtime stack policies remain
unchanged. These checks do not broaden ordinary call summaries. The semantics describe the pinned target machine, with RAM reads
and uninitialized local values as state inputs; they do not establish general
IEEE arithmetic, C conversion definedness, arbitrary pointer safety or loop
termination.

Mapped object literals, ordinary indexed direct Thumb calls and existing
scalar frame checks can compose with this profile. Ordinary external callees
retain their returning ABI assumption. Other runtime profiles, callbacks,
function literals, switches, buffer proofs and inert spins remain excluded.
Runtime entry/interior/odd addresses cannot be smuggled through addressed
aliases, objects or addends. Helpers require canonical zero-addend Thumb call
relocations; the linker may change only independently checked relocation bytes.

Reports bind both indexes, mapped data, source and headers, the approved ROM,
complete exact caller bytes, dependency identities and fixed compiler setup.
The closure uses runtime ID `agbcc-thumb-sf-mul-fixuns-extend-lt-closure-v2`
and ABI ID `agbcc-thumb-sf-df-mixed-result-r0-r1-v2`; older IDs and dependency
lists reject. Cached validation recompiles captured source, relinks the original
ELF and reruns CFG, runtime ABI and plausibility checks. A non-exact caller, stale
mapping, altered proof, duplicate field or mixed profile fails closed. Focused
tests create synthetic callers in memory using only the local approved runtime;
no ROM bodies, disassembly or game-derived fixtures belong in toolkit history.

## Target binary64 conversions and arithmetic

`match.py --software-double-profile convert-sub-div-target-v1` explicitly
selects `elf-symbol-thumb-df-convert-sub-div-target-v1`. Only the fixed agbcc
`-mthumb-interwork -O2` configuration is supported. At least one fresh original
ELF call relocation must name `__floatdidf`, `__floatsidf`, `__adddf3`, `__subdf3`,
`__divdf3`, `__muldf3`, `__ltdf2`, `__truncdfsf2` or `__fixdfsi`, or the
wide-integer `__muldi3`/`__divdi3` described below. Private integer helpers
and other floating operations remain unsupported.

All eighteen complete runtime identities in `software_double_profile.py` are
mandatory, including pools, internal alignment and 36 dependency edges.
Both function indexes must contain their exact unique, nonoverlapping Thumb
extents and instruction counts. Legacy truncated metadata cannot substitute
for these spans. Their entire intervals are reserved against addressed-call,
data/base/addend, function-literal, raw-literal and older-report bypasses.
Only the nine canonical double caller entries are exposed; transitive private calls
are justified by the pinned closure, not caller-access exceptions.

The truncation closure adds the complete 72-byte/32-instruction conversion,
188-byte single packer and 24-byte/11-instruction private wrapper, reusing the
existing double unpacker. Native reachable-CFG and machine-state proofs check
all four bodies, their exact call edges, balanced frames, restored callee-saved
registers and returns. The unpacker may write only its five-word formal output
record; transitive writes must fit the actual caller frame and cannot overwrite
saved registers. Subword stack loads are bounded and supply unknown state,
never saved-register provenance. Each runtime closure supplies its exact call
edges, public entries and bounded output policy to the shared interpreter;
word-only stack access remains the default.

The add/subtract/divide/comparison closure checks ten complete native
bodies, their reachable CFGs, actual frames, saved-register restoration and
returns. The unpacker writes exactly five words through formal R1; the
arithmetic kernel writes exactly five words through formal R2. Public entries
must contain those writes inside their real local frames and have no external
writes. Addition returns a register pair; comparison returns its scalar target
result. All numeric operands remain machine-state inputs; unrestricted IEEE
semantics are not asserted.

Canonical symbol identity is independently grounded in the local agbcc runtime
source compiled with the fixed configuration: the complete `__adddf3` object
body matches ROM `08143080` (52 bytes), while `__muldf3` matches `081430F0`
(684 bytes). The multiplication closure proves its five complete native bodies,
bounded unpacker output and restoring public ABI. Canonical ELF names are kept
through linking; addition and multiplication addresses cannot be interchanged.

The existing canonical `__ltdf2` entry may belong to the isolated software-float
or software-double profile. Its exact undefined ELF symbol, address, call-site
binding and active context must agree. This does not combine those profiles:
simultaneous contexts, other single-precision operations in double callers,
addressed aliases, private runtime calls and unproved integer-runtime mixtures
remain refused. Versioned dependency manifests and fresh source/report replay
include the new closure; old runtime manifests cannot assert this capability.

The canonical `__fixunsdfdi` entry is additionally pinned at
`0814278C..08142862` (214 bytes, 80 reachable instructions), with the complete
unsigned-conversion dependency closure and restoring ABI. This exact owner may
also remain authored C: only its full pinned body/hash, exact dual-index owner
and count pass the reserved-caller exception. Other runtime owners, interior or
recursive calls, addressed aliases, forged bodies and stale manifests remain
refused. Credited source still requires fixed-toolchain original ELF provenance,
complete native byte/CFG/ABI checks, plausibility and fresh report/source replay.

The signed wide conversion `__fixdfdi` is pinned the same way at
`08142750..0814278A` (58 bytes with an 8-byte literal pool, 20 reachable
instructions), both as a caller entry and as an authored owner. It takes one
binary64 in R0:R1, two words (R2:R3 are loaded with 0.0 before either is read),
and returns the two-word signed 64-bit result in R0:R1, low word first. Its five
calls must bind `__ltdf2` at `0814275A`, `__fixunsdfdi` at `08142766` and
`0814277C`, `__negdf2` at `08142778` and `__negdi2` at `08142780`. Its restoring
ABI is proved with the unsigned-conversion closure. As in libgcc2's `L_fixdfdi`,
the owner's source may name `__fixunsdfdi`; the comparison and both negations
must be compiler-generated.

The unsigned word conversion `__fixunsdfsi` at `08142864..081428AC`
uses the same selector. Its complete 72-byte body contains 24 reachable
instructions and four compiler-generated calls. The comparison at `0814286E`
may bind `__gedf2` to `0814374C` only in this function. The other three calls
must bind `__adddf3` once and `__fixdfsi` twice at their original sites.

The original ELF must contain one complete Thumb function, canonical undefined
global call symbols and canonical BL addends. Typed linking must preserve all
other bytes, with no veneers, residual relocations or unexpected allocated
contents. Ordinary typed direct calls, balanced fixed frames, bounded local
aliases, numeric literals and inherited aligned scalar SP reads are supported.
Direct incoming scalar reads have no verifier-proved argument-count or upper
bound. Compatible C signatures, initialized readable backing, lifetimes and
capacity remain source-review preconditions. Stores outside the tracked frame
still reject. Named data can compose with this profile through original-ELF
`R_ARM_ABS32` relocations in complete aligned literal words referenced by reachable
PC-relative loads. Each undefined global object must have an evidence-backed
`config/data_symbols.json` binding; signed addends, indexed code ownership and
reserved runtime intervals are checked before and after linking. Numeric address
constants cannot substitute for object relocations, even with a rehashed report.
Buffers, stack-argument proof contexts, resolvers, function relocations and
thunks remain excluded. The optional `software-double-guarded-word-switch-v1`
record admits the existing unsigned-guarded local word-table encoding. Its
comparison, guard, dispatch, default, table pointer and every local target must
agree with the complete function and original ELF relocations; table words,
referenced literals, code and alignment remain disjoint and fully covered.
The optional `thumb-same-owner-long-bl-restoring-frame-v1` record admits exact
Thumb BL edges used as local long jumps within the same sole function owner.
These edges overwrite LR, preserve argument registers and have no continuation
edge. Every exit must independently restore entry LR, SP and r4-r11; overlapping
owners, self-entry edges and incomplete frame provenance reject. Original
single-function ELF provenance and fresh source replay remain required.
The explicit software-double selector additionally accepts the optional
`software-double-inert-self-spin-v1` record. Every reachable node without a
return path must be a listed unconditional two-byte Thumb self-branch; at least
one balanced verified return is still required. The complete byte, original-ELF,
runtime, stack, literal and source-replay checks remain in force. Missing, stale
or altered spin records reject; ordinary no-spin manifests keep their format.
The existing bounded remainder composition uses the original compiler
`__modsi3` symbol. Every site in that mode must have a CFG-proven signed16 dividend in r0
and nonzero divisor in r1; loads from unknown memory or locals supply no
operand facts. Its exact 206-byte/102-instruction runtime and two-byte zero
hook require both ownership indexes, pinned bytes and native restoring ABI
proof. The hook's MOV PC,LR and runtime's MOV PC,LR / POP PC returns are
accepted only at explicitly pinned sites, after complete SP and callee-save
restoration checks; the shared runtime interpreter's default remains unchanged.
Balanced fixed frames may compose only after the existing complete double
caller stack/save/return proof. Standalone numeric MOD remains frameless.
A versioned remainder manifest records exact dependencies, sites and domain;
canonical BL relocations, typed data provenance and fresh source replay remain
mandatory. Addressed integer-runtime aliases and unsigned division/remainder
combinations still reject.

Canonical `__divsi3` can additionally compose through its separately versioned
`agbcc-thumb-divsi3-target-state-closure-v1` record. Dynamic signed remainder
requires the explicit additional
`--software-double-remainder-profile target-state-v1` selector and its
`agbcc-thumb-modsi3-target-state-closure-v1` record. These modes pin the complete
original runtime and zero helper, all sign and zero paths, stack/save/return
provenance and absence of external writes. Reports describe target machine
state, including exceptional inputs; they do not assert unrestricted numeric C
quotient or remainder equivalence. The standalone positive-constant quotient
and signed16/nonzero remainder policies retain their operand requirements;
old reports keep their formats. Saved target-state reports retain the explicit
selector during verification and rebuild replay.

The same selector admits the complete 108-byte libgcc2 `__floatdidf` owner
at `081428E4`. The signed upper word is scaled by 65536 twice, then the
unsigned lower word is added. The original object has six compiler-generated
Thumb call relocations across `__floatsidf`, `__muldf3` and `__adddf3`. The
selector binds each site to its named helper and replays the original frame
and binary64 call closure. The `L_floatdidf` upstream member under old_agbcc
and the recovered C under the default agbcc both produce the complete ROM
body. The native test compares integer rounding boundaries and ties with
binary64, including both signs and both endpoints of the signed 64-bit range.

Plain `long long` `*` and `/` compose through the separately versioned
`agbcc-thumb-muldi3-divdi3-target-state-closure-v1` record. It binds only the
original compiler symbols `__muldi3` (`08142A20`, 116 bytes/56 instructions)
and `__divdi3` (`08142280..081426B8`, 1,080 bytes/496 reachable instructions,
including its final literal word). A caller with no binary64 operation uses
this selector too, as a caller of only `__negdi2` already does. Both function
indexes must carry those exact extents; the analyzer's truncated
`081426B4`/538 row is refused. Division's closure is pinned too: the canonical
unsigned word quotient and remainder and their shared zero hook, with all 19
call edges. Local `agbcc/libgcc/libgcc2.c` selections `L_muldi3` and
`L_divdi3`, preprocessed with that tree's libgcc Makefile options and compiled
by the fixed agbcc `-mthumb-interwork -O2`, produce complete ELF function
symbols identical to the 116- and 1,080-byte ROM bodies when `__udivsi3` and
`__umodsi3` are typed-bound to their Thumb addresses and the `__clz_tab`
`.rodata` is placed at its literal, `0836CF98`. The `lib1thumb.asm` selections
`L_udivsi3`, `L_umodsi3` and `L_dvmd_tls` likewise reproduce the other three
bodies. A focused test rebuilds all five and requires the pinned digests; it is
a local audit that skips without those sources unless `FFTA_REQUIRE_LIBGCC=1`.
As for the word runtimes, this identifies the audited source variant, not an
arbitrary installed libgcc.

The unchanged runtime interpreter proves every reachable return, balanced
frames, restored r4-r11, no caller-memory writes and no read at or above entry
SP through a tracked stack address. The three computed `__clz_tab` loads
(`08142304`, `081423E8`, `0814255C`) are unconstrained by it; that the code
bounds them to ROM is established by inspection of the pinned bodies. Operands
and those table loads are target-state inputs: no arithmetic, zero-divisor or
termination claim is made. Explicit `func_08142A20` calls, `__moddi3`,
`__udivdi3` and other wide runtimes remain refused in this profile. Explicit `func_08142280` calls are a
deliberate tightening: they verified under this selector before, as ordinary
entry-only calls, and are now refused, because inside the selector any call to
`08142280` must be the canonical `__divdi3`. Outside the selector, `__muldi3`
and `__divdi3` stay unbound, and an explicit `func_08142280` keeps its existing
ordinary entry-only binding.

The two wide runtimes compose with the optional `software-double-inert-self-spin-v1`
record, as the binary64 operations do. The spin guard exempts a call beside a spin
only when the software-double context binds that exact site to `__muldi3` at
`08142A20` or `__divdi3` at `08142280`, through the original compiler relocation
already checked complete against the linked calls, with the closure proved as
above (`software_double_profile.spin_wide_call`). Partial correctness is the
stance of both records, so they add nothing to each other. The spin record states
no termination, and the closure states no arithmetic, zero-divisor or termination
claim. A spin closes a region with no calls; the runtime calls lie outside it.
Outside the selector nothing changes. `08142A20`, a reserved body, still refuses
beside a spin with `inert spins exclude unproved arithmetic runtimes and call thunks`.
An explicit `08142280` stays the ordinary entry-only call it was. Inside the
selector, thunks, the word runtimes and every other wide name keep that refusal. Reports keep their format: the manifest
carries its `wide_integer` and `inert_spin` records side by side.
`software_double_profile.WIDE_SPINS.enabled = False` restores the refusal. The
first caller is `08008480`, the s64 twin of the merged binary64 spline setup
`08007270`, with that sibling's `if (count <= 2) for (;;) ;` guard.

The standalone source of `__divdi3` at `08142280` uses
`--owner-runtime-profile libgcc-divdi3-v1`. Both the default compiler and
the fixed old agbcc build of the historical two-word division algorithm must
reproduce the original 1,080 bytes of text and the private 256-byte
`__clz_tab` at `0836CF98`. The original ELF contains seventeen Thumb calls to
`__udivsi3` and `__umodsi3`, plus three zero-addend ABS32 references to its
local read-only section. Each of the three reached byte loads extracts the
highest occupied byte of a 32-bit divisor limb using shifts of 0, 8, 16 or 24.
The two movement callers pass word pairs in R0:R1 and R2:R3 and consume the
returned pair in R0:R1. The signed quotient truncates toward zero for a
nonzero divisor and a representable result.

Ordinary callees retain entry-only binding and ABI assumptions: their complete
bodies, semantics and return behavior are not proved.

Binary64 values use high-word/low-word register and memory order, with
little-endian bytes within each word. Signed64 conversion instead consumes
integer low/high words; signed32 conversion consumes r0. Truncation consumes
binary64 high/low words in r0/r1 and returns single-precision bits in r0. This is an explicit
target-machine-state contract, not unrestricted IEEE arithmetic or a pure
function of operand values. Entry RAM and stack bytes are state inputs and
persist between calls. Exceptional paths read the mutable private record at
`[0x03005E50,0x03005E64)`: the same operands can yield qNaN or negative zero
under different record states. Private stack reads can precede a write in
the current invocation; per-pack and whole-runtime write epochs differ.
No implicit zero initialization, finite-intermediate assumption, all-state
termination, general C definedness or physical stack-capacity proof is claimed.
The closed helper graph's maximum stack chain is 220 bytes below call-time SP,
in addition to the caller frame and any separately assumed ordinary callee.

The six-key manifest records runtime/ABI/semantics IDs, all dependencies,
derived frame usage and every reachable call. Callers with data relocations add
one ordered `data` list of literal offsets, object names and signed addends;
zero-data manifests keep their existing format and fingerprint. Reports bind
the source and full `source_paths` header universe, both function maps, whole
ROM, fixed configuration and complete caller. Data callers additionally bind
the exact data mapping. Every replay freshly captures and compiles those inputs,
checks original ELF provenance, relinks and reruns CFG/plausibility checks.
Rehashed manifests cannot turn addressed source into canonical provenance.
Subprocesses are bounded, replay is nonrecursive, and temporary disk-backed
workspaces are cleaned. Compilation failure or input/universe/ROM-path drift
fails closed; there is no cache or alternate acceptance fallback.
The conversion closure uses runtime ID
`agbcc-thumb-df-convert-sub-div-trunc-closure-v2` and ABI ID
`agbcc-thumb-df-sf-mixed-integer-v2`; earlier dependency lists and IDs reject.

Status dispatches only the explicit saved schema. Offline checks and fresh
no-write verification require successful saved-report replay; an independent
fresh compile cannot hide stale evidence. Explicit `--write --verify` refreshes
unambiguous evidence. Mixed, malformed, duplicate, downgraded or contradictory
verdict/profile markers reject, including horizontal-whitespace variants.
The normal status and push-match gates use these same rules; no target-address
allowlist, source rewrite or progress exception is introduced.

### Explicit acyclic owner frames

`--owner-runtime-profile local-rom-halfword-table-v1` admits the closed
40-byte owner that copies eight ROM bytes into a local four-halfword array
and returns one indexed halfword. It binds the complete original ELF,
genuine zero-addend call/data relocations, exact current indices and the
complete 98-byte copy helper. The root, helper and data addresses are derived
from those bindings, not an accepted-root address list.

The relation is conditional on `(entry_R0 & 255) < 4`, valid aligned live
stack access over entry-SP offsets `[-28,0)`, readable immutable source bytes,
source/code/frame separation, noninterference and compatible C/ABI use.
An unsigned-byte parameter does not establish the index bound. A canonical
data point does not grant extent or readability. Reports retain these
conditions; the checker proves the ordered copy, protected saves and local
read under them. Existing selectors retain their guards.

`--owner-runtime-profile local-shadow-halfword-matrix-v1` admits the closed
96-byte owner that initializes eight local halfwords from a named RAM point,
copies the resulting sixteen bytes into a four-by-two local matrix, and
returns one signed halfword. The complete 98-byte copy helper and both exact
instruction counts are required. Only the genuine original compiler `memcpy`
relocation and canonical zero-addend data relocation are transported; this
does not install a global runtime alias.

This relation retains arbitrary source values and requires independent valid
low-byte row/column bounds (`row < 4`, `column < 2`), aligned live stack access
over `[-56,0)`, readable source halfwords, source/frame/code separation and
noninterference. Protected saved words, all four word-copy iterations, the
signed indexed read and the real return are checked on one ordered byte state.
The expired pointer left in R3 remains explicit and grants no later access.
Physical permissions, actual entry SP and historical C/ABI compatibility remain
conditions. Reports bind the original ELF, current source, mappings and proof
producers; ordinary selectors retain their original refusals.

`--owner-runtime-profile restoring-owner-acyclic-v1` selects
`elf-symbol-thumb-acyclic-stack-alias-v1`. It preserves distinct stack, alias,
constant and return-provenance states at joins, with a fixed limit of 4096
distinct instruction/state pairs including entry. Every path must pass the
ordinary native frame, alias-use, escape, call and return checks. Reachable CFG
cycles and exhausted budgets reject. Only ordinary direct Thumb calls compose;
buffer profiles, arithmetic runtimes, indirect thunks, local BL and switches
remain excluded. All syntactic conditional edges are checked.

Complete ownership and instruction counts, original ELF provenance, typed
bindings, fixed compiler flags, plausible source and fresh report replay remain
required. Status and compiled rebuild forward the saved explicit selector.
Default matching and `restoring-owner-runtime-v1` retain their existing behavior.

### Restoring owners without unsigned division or thunks, and with the signed remainder

`--owner-runtime-profile restoring-owner-runtime-v1` verifies a complete
restoring Thumb owner as one closed CFG: same-owner `bl` jumps are edges,
guarded word switches are exact, stack buffers reach callees only through the
native buffer proof, and every return restores SP, r4-r11 and the entry LR from
the saved frame. It used to require at least one `__udivsi3` call beside at
least one canonical `_call_via_rN` thunk, and it refused agbcc's closing
`c0 46` halfword. Neither was part of a proof, so both are now optional:

* Each runtime is pinned and proved only where it is called: the `__udivsi3`
  span and zero handler, with a CFG-proven nonzero constant divisor at each
  site, and the canonical thunk bodies. No argument register of a runtime call
  may carry a stack address, and a thunk's target register may carry neither a
  stack address nor the entry LR.
* When the symbol size is 2 mod 4, the original `.text` must be the symbol plus
  exactly one `c0 46` halfword (`canonical-external-two-byte-thumb-nop-v1`);
  when it is 0 mod 4, `.text` must be the symbol. The halfword stays outside the
  verified extent.
* An owner in the original domain (unsigned division beside a thunk, no other
  runtime, size 0 mod 4) keeps `elf-symbol-thumb-restoring-owner-runtime-v1`
  and its records unchanged. Every other owner is recorded as
  `elf-symbol-thumb-restoring-owner-optional-runtime-v1` (inventory
  `private-thumb-owner-optional-runtime-inventory-v1`): the runtimes it calls,
  possibly none, with their identities, each same-owner `bl` as an edge, and,
  for a 2-mod-4 size, the closing-halfword policy.
* The pinned signed remainder (`agbcc-thumb-modsi3-v1` at 0x08142950 and its
  zero handler) may be called under one name per owner: `__modsi3`, which `%`
  emits, or the addressed `func_08142950`. The source may not name `__modsi3`
  itself. At each site either `r1` holds a CFG-proven constant in
  [1, 0x7FFFFFFF], which rules out a zero divisor and `INT_MIN % -1` whatever
  the dividend, or the existing proof of a signed16 `r0` and a nonzero `r1`
  holds. Constants come from `mov`/`movs` immediates and copies,
  `adds rd, rn, #0`, `lsls` and `adds`/`subs` by an immediate, and PC-relative
  loads of an owner literal word outside the typed address domain (every word
  inside it must carry a typed relocation). A fact survives a join only when
  every incoming path agrees; an external call erases r0-r3, r12 and LR, and a
  same-owner `bl` erases LR only. Each site is recorded as
  `positive-signed32-constant-divisor` with its value, or as
  `signed16-dividend-nonzero-divisor`, and printed as one
  `* owner remainder:` report line. A divisor loaded from memory, and a
  range known only from a comparison (`x > 1 ? x : 2`), stay refused.

Complete unique ownership, an index instruction count equal to the reached
count, genuine original ELF bindings, plausible source and fresh report replay
remain required. Calls to any other runtime (signed division, the unsigned
remainder, any other addressed runtime alias) stay refused. Status and compiled
rebuild forward the selector for both schemas.

### CpuSet copy controls in restoring owners

A restoring owner (`restoring-owner-runtime-v1`) must bind every reached PC
word in the typed address domain to a typed object or function. A CpuSet copy
control of 32-bit units is in that domain without being an address:
`0x04000080` copies 0x80 words. Under
`elf-symbol-thumb-restoring-owner-optional-runtime-v1` such a word is left out
of the typed coverage only when the owner CFG proves it is a number that only
CpuSet reads:

* it is a whole copy control: a count of at least 1 in bits 0-20, the unit in
  bit 26, bit 24 (fill) clear and no other bit; it is not a switch word, and a
  word the source names (a relocation) stays a typed object;
* from each 16-bit `ldr rd, [pc, #imm]` of it, the value is followed over the
  complete CFG, joining paths by union, through register copies only
  (`adds rd, rs, #0`, `movs rd, rs`, `mov rd, rs` into r0-r12). Any other read
  of a register that may hold it (arithmetic, compare, store, address, push,
  indirect branch) is refused, and so is a conditional instruction or flag
  read while the flags may come from a copy of it; only a flag-setting
  instruction clears them, not a call;
* at a call it may be only in r2, and only when the target is the CpuSet
  wrapper 0x0814186C, whose indexed four bytes are exactly `svc 0x0B; bx lr`.
  r0-r3 and r12 belong to the callee after any call; r2 after CpuSet is still
  followed, and reading it before rewriting it is refused. It may not be left
  in any register after a return;
* each load reaches at least one CpuSet call, and at each such call r2 is this
  exact word on every path (facts kept only where every path agrees).

The report records the wrapper's identity and, for each call, the control, the
unit, the count, the bytes and the provenance of r0 (source) and r1
(destination). The provenance is a typed object plus offset, or the word one
load read from a typed object (the load's site is recorded, so a later call or
store that may change the object never makes the record name a stale value),
plus offsets, or a constant, or unknown. Loads from two different sites joined
on one path are unknown. The premises print on one line, then one line per
call:

```
* CpuSet copy control premises: GBATEK CpuSet reads and writes only the spans its control describes; r4-r11 are kept across calls under the ordinary returning ABI; no object extent, containment or nonalias is proved for either range
* CpuSet copy control: word +0xDB8 = 0x04000080 (128 x 4 = 512 bytes) at call +0xD6A: source *(data_03002818+0x0)@+0xD5E+0x28, destination data_03003860+0x0; extent not proved
```

After CpuSet, a later call with r2 not yet rewritten is not refused. Under
the returning ABI a callee takes only the arguments its caller sets, and agbcc
sets every argument it passes; 08078818 calls `func_0808A604(4, 1)` right
after its second copy.

Data symbols are points, so no object extent, containment, nonalias,
readability or writability is claimed for either range; a local pointer is
bounded by the owner's frame proof, which is unchanged. The existing BIOS
control rules claim no more: the fill-control recognizers prove only the
word's use, `BiosFillProof` bounds only a local source, and the BIOS wrapper
summaries make no claim about an external pointer's extent. The BIOS routine is the
GBATEK premise, and r4-r11 kept across calls is the ordinary returning ABI the
owner proof already relies on. Owners in the original runtime domain still need
a typed name for such a word, and so do fill controls and words with reserved
bits that may reach CpuSet's r2 through register copies. A hardware-window word
none of whose loads may reach CpuSet's r2 that way is a number (see "Fixed
hardware addresses as numbers in restoring owners").

### BIOS wrappers in restoring owners

`restoring-owner-runtime-v1` proves its frame with `prove_frame` and a plain
`BufferCallProof`. A call made while r0-r3, r12 or LR holds a stack address is
walked, and a walk that reaches a BIOS wrapper's `svc` refuses (`buffer callee
0x0814186C: non-leaf calls and interrupts require linked CFG verification`).
agbcc's `CpuFill16(0, dest, n)` hands CpuSet the address of a stack halfword, so
large owners with that idiom (08076560, 0807E37C, 080802E4) stopped there.

The owner now applies the summaries of "GBA BIOS wrappers in plain buffer walks"
at its own calls, with the same identity, span, kill and premise rules and the
same report lines. Two differences follow from the frame proof:

* the owner's CFG is complete before the walk, so the summaries are bound to it
  (`BiosWrapperSummaries.bind_owner`) and each memory call is discharged where
  it is made, on the frame `prove_frame` has at that call. R2's bits come from
  `bios_cpuset_fill_profile.prove_bits` over the owner's inventory graph, where
  a same-owner `bl` jump counts as a call and so only loses facts; the bit proof
  runs only once a memory call needs it;
* a memory wrapper is summarised only at the owner's own call: a stack address
  that reaches one inside a walked callee stays refused (the plain path's
  walked-callee own calls do not apply: the owner walks its callees without a
  buffer proof, and its summaries are bound to the owner),
  now with `BIOS memory wrapper is summarised only at the owner's own call`, and
  a scalar wrapper given a stack address anywhere with `scalar BIOS wrapper
  refuses a tracked local pointer in R0-R3, R12 or LR`. Both were refused before
  at the `svc`.

After the call `prove_frame` forgets r0-r3, r12 and LR and the contents of every
local word, as after any walked callee; a register that carried a stack address
in must be rewritten before any read, call (a same-owner `bl` included) or
return. Saved words are outside every span. When a summary is applied the
inventory records `bios_summaries` (the plain manifest) and the wrapper's bytes
under `buffer_dependencies`, and the owner is recorded under
`elf-symbol-thumb-restoring-owner-optional-runtime-v1` even when its runtimes
are those of the original domain, whose records never contain a summary. The
report prints the plain path's lines: the summaries line (schema and contract),
the three `* buffer BIOS premise:` lines and the manifest. For 080802E4's fill
of a stack halfword at entry SP-36 with control `0x01000084`:

```
* buffer BIOS manifest: `{"bit_rules":"zero-extending-byte-load-and-bounded-multiply-v2: an LDRB result is zero above bit 7; MULS of values below 2**a and 2**b is below 2**(a+b) when a+b<=32; LDRH is excluded (a misaligned halfword load rotates); no other instruction gains facts","memory_sites":[{"control":[16777348,4278189947],"count":null,"destination":null,"killed":[0],"pointer_words":[],"routine":"CpuSet","site":134745322,"source":[-36,2],"target":135534700,"unit":2}],"scalar_sites":[],"wrappers":[[135534700,"CpuSet",11,"0bdf7047"]]}`
```

An owner that calls no wrapper with a stack address gets no new record, line or
fingerprint input. Synthetic boundaries are in
`tests/test_restoring_owner_bios_summaries.py`.

### Compiler memcpy in restoring owners

agbcc copies a structure by assignment with a call to `memcpy` that the source
never names; in the ROM that call reaches the 98-byte copy helper at
0x081443FC. Under `elf-symbol-thumb-restoring-owner-optional-runtime-v1` a
restoring owner (`restoring-owner-runtime-v1`) may bind such calls:

* only through the unique undefined zero-size `memcpy` symbol of the original
  object, only when the preprocessed source names neither `memcpy` nor
  `__builtin_memcpy` (so the call comes from a structure copy), and not
  beside another name for the helper (an explicit `func_081443FC` call next to
  `memcpy` is refused);
* the helper is authenticated as the ROM table copy owners do it: the 98-byte
  body and its SHA-256, one 49-instruction row in both indexes, the byte-loop
  path, a closed CFG and no register above r5 written. That SHA-256 is the
  toolchain's own library `memcpy`: newlib's `libc/string/memcpy.c` from the
  agbcc tree, preprocessed with its libc Makefile's flags and compiled
  `-O2 -fno-builtin -mthumb-interwork`, assembles to a function whose 98
  bytes of code are exactly these. Only those 98 bytes are compared: the
  object's 2-byte alignment fill after them (`c0 46`, from the assembler) is
  not part of the identity, and the ROM has `00 00` there. The Makefile's own
  build omits `-mthumb-interwork` and returns with `pop {pc}` in 96 bytes, so
  the game linked an interworking build. The recipe and both digests are
  recorded in the report. Verification checks only the pinned body digest; a
  kit test recompiles the source, and it skips where the agbcc tree is not
  installed;
* at each call r2 is an exact constant from 1 to 1024 on every path (the same
  must-analysis as the CpuSet copy controls);
* for each count the pinned bytes are executed on the symbolic interpreter of
  the buffer copy summary, in all 16 (destination mod 4, source mod 4) cases:
  the helper writes exactly [dst, dst+n), each destination store following
  the previous one, with each byte its own source byte, reads only
  [src, src+n) and its own save words, and returns r0 = dst with SP, r4-r11 and
  LR restored. That is the libgcc `memcpy` contract for disjoint ranges.

The call stays an ordinary call for the frame proof, so a stack pointer in
r0-r2 is bounded or refused there exactly as before. The proof names the sites
`memcpy`; the report records the helper identity, each count's execution
digest and, for each call, the count and the provenance of r0 (destination)
and r1 (source), recorded as for the CpuSet copy controls (a pointer read from
a typed object names its load site). One line names the helper's library
identity, then one line per call:

```
* compiler memcpy helper: 0x081443FC is the toolchain newlib libc/string/memcpy.c (89ee5338c9b7afed) compiled -O2 -fno-builtin -mthumb-interwork: 98 bytes aa822d873bad381a
* compiler memcpy: 0x081443FC at call +0xE72: count 264, destination *(data_03002818+0x0)@+0xE58+0x1BE4, source unknown; contract 16 cases e05ad3f54b833d50; overlap and extent not proved
```

Overlap, object extent, readability, writability and termination beyond the
bounded run are not proved. Owners in the original runtime domain still refuse
the name.

### Fixed hardware addresses as numbers in restoring owners

A source may write a VRAM, palette, OAM or I/O address as a number:
`(u8 *)0x0600B000 + (unit - 2) * 0x100` folds to one pool word `0x0600AE00`
with no relocation (0806B6D0). Spelled with a data symbol,
`data_0600AE00 + unit * 0x100`, the function compiles to 7144 bytes instead of
7140 and no longer matches. Under
`elf-symbol-thumb-restoring-owner-optional-runtime-v1` a restoring owner
(`restoring-owner-runtime-v1`) now gives each reached pool word in the typed
domain the first class that applies:

1. a typed ABS32 object or function literal, or the owner's own switch word;
2. a numeric hardware word: any other word in `[0x04000000,0x08000000)`, the
   class of "Fixed hardware addresses as numbers in BIOS fill owners" and of the
   default path's data-buffer schemas, provided no load of it may reach, through
   register copies, r2 at a call to the CpuSet wrapper 0x0814186C and none is
   accepted by the CpuSet scalar-control recognizers. A load is followed over
   the complete CFG, union at joins, through the register copies the copy
   controls follow; any other write ends a copy, every call ends r0-r3, r12 and
   LR, and a same-owner BL jump ends only LR;
3. a CpuSet copy control ("CpuSet copy controls in restoring owners"), which
   proves its word or refuses.

Every other reached word still needs typed provenance: RAM (`0x02`, `0x03`),
ROM and its wait-state mirrors, and a window word with a load that may reach
CpuSet's r2 through register copies but is not a proved copy control (a fill
control, a word with reserved bits, a word loaded once as an address and once
as r2). So the classes stay disjoint and a copy control keeps its own record;
I/O register words such as `0x04000080` that never reach CpuSet's r2 are
numbers here as on the default path. A value stored and reloaded (through the
stack, say) is not followed: a fill control that reaches r2 that way is a
numeric hardware word, with literal identity only, as it is on the default
path, whose recognizers follow no memory either.

The record is the same `numeric_hardware_words`
(`reached-numeric-hardware-literals-v1`, rows `[offset, value, load sites]`).
It claims literal identity only: the original ELF word has no relocation and
the linker must preserve it exactly. It is present only when the class is not
empty, so other reports keep their bytes; replay recomputes it, and an edited,
dropped or extended list is refused. The report prints the record's contract as
the premise, then one line per word:

```
* numeric hardware literal premises: Reached PC-loaded literals in [0x04000000,0x08000000) that are not a typed ABS32 object or function, switch word or numeric MMIO literal, and none of whose loads the BIOS scalar control recognizers accept. Original ELF words have no relocation; the linker must preserve them exactly. Literal identity only, no typed symbol, pointee type, control role, hardware access validity, physical readability, memory effects, initialization, nonalias, bounds, numeric result, termination or C semantic equivalence theorem.
* numeric hardware literal: word +0x1954 = 0x0600AE00, loaded at +0x18B8
```

What the typed coverage protects is kept: no untyped pool word is itself a RAM
or ROM address, so none is an IWRAM stack address or a code pointer. Tracked
stack aliases come only from SP arithmetic and no address in the window lies in
the stack, so the frame, alias and BIOS summary proofs are unchanged. The
CpuSet copy and compiler memcpy records name typed objects only, so a numeric
word that reaches one of their pointer arguments is refused there. The original
runtime domain (`elf-symbol-thumb-restoring-owner-runtime-v1`) and every other
owner selector are unchanged. `tests/test_restoring_owner_numeric_hardware.py`
covers the window bounds, RAM, ROM and mirror words, words not read whole by a
PC load (refused by the owner partition first), typed and offset hardware
objects, numbers at or inside a named object, every load of a word, copy
controls beside numbers, words that may reach CpuSet's r2, control-shaped words
that never do, numbers passed as CpuSet's source or destination, the original
domain, forged manifests and a compiled C owner whose report replays.

### Explicit ignored incoming leaf aliases

`--owner-runtime-profile restoring-owner-ignored-leaf-alias-v1` selects
`elf-symbol-thumb-ignored-leaf-alias-v1`. This separate, default-off composition
retains the acyclic owner's 4096-state budget and every caller frame, alias,
ELF, typed-binding, fixed-compiler and source-plausibility check. Earlier
selectors and default matching remain unchanged.

A caller-clobbered stack alias can be discarded only when its exact original
callee is a complete, noncalling Thumb leaf of at most 256 bytes. Fresh ROM
replay proves unique ownership, mode, both indexed instruction counts, closed
CFG, complete byte partition, typed literals and ABI preservation. Every path
must fully overwrite each incoming alias register before any read and before
every return. Conditional instructions may observe only condition flags already
defined inside the callee, including separately tracked N, Z, C and V bits.
The narrow Thumb-1 instruction-effect policy rejects unsupported effects,
incoming stack pointer slots, ordinary memory accesses, and indirect,
forwarding, recursive, unknown or cross-mode calls. C prototypes cannot waive
an actual register input. Reports retain the complete callee proof and body,
ROM, mapping, index and object SHA-256 identities, without serializing the raw
callee body. Fresh source-bound replay, status and compiled rebuild preserve
these bindings.

For original caller `0801B630`, this proof advances past `0801B690` and the
second call at `0801B698` to leaf `0801AD1C`. The actual local-buffer argument
in r0 at `0801B6AA`, calling `0801AF08`, remains refused. This verifier
capability grants zero game C credit and does not admit the complete caller.

## Status accounting

Function progress counts verified entries in the main function index, starting below
`0x08150000`. Byte progress divides the union of matched index spans by the
union of all main index spans. Overlapping bytes count once. The README meters,
regional breakdown and badge endpoints use these counts. Index boundaries can
change as more code is recovered.

Late-ROM functions have a separate absolute count. Their complete ELF and
report extent must equal the unique indexed extent. Internal literal pools count.
External alignment and installation-time RAM aliases are excluded. The regional
and library breakdown also lists each recorded library unit and the functions
outside those units.

`--verify` performs fresh official matching without rewriting reports;
`--write --verify` also regenerates and replays them, except the stale reports
named below the table. Fresh no-write verification requires a saved report for
every source: a missing report, or one that differs from the report `match.py`
writes now, fails. `--check` takes precedence over
`--write`, and any failed main or late source still makes the status gate fail.
Hosted report/block checks do not substitute for local ROM-backed matching.

What each gate recompiles, what it compares, and what it takes from disk
unchecked:

| gate | recompiles | compares | takes from disk |
|---|---|---|---|
| `match.py ADDR` | that source | the compiled bytes with the ROM | nothing from a saved report. When the shared writer reaches a verdict it overwrites `docs/match/ADDR.md`, with a NOT MATCHING report too; a refusal (`compile failed`, `NOT VERIFIED`), a profile that writes its own report and does not match, and an exploratory toolchain write nothing and leave the saved report as it was |
| `match.py ADDR --check-report` | that source | the same and, on a MATCH, the report it would write with the saved file, byte for byte; a missing file differs, and a difference exits 1 | nothing; it writes no report |
| `status.py --verify` | every source, through `match.py --check-report` | the same for each source; where `match.py` compared no report, the saved report must replay | the `match.py` arguments (selector, unit toolchain), recovered from the saved report |
| `status.py --write --verify` | every source, through `match.py` | the compiled bytes with the ROM; each rewritten report must then replay. The report it replaces is not compared with the new one | the `match.py` arguments, as above |
| `rebuild.py --compiled` | every source, through `match.py --no-write --emit` | each emitted body, and the SHA-1 of the mixed image, with the base ROM | the `match.py` arguments, as above; a saved report is replayed only when it yields any, so any other report may be missing or edited |
| `status.py` without `--verify`, with or without `--write` or `--check` | nothing, except in a replay that compiles: the replay of every profile that writes its own report does, and so do the software-double, inert-spin, function-thunk and data-buffer replays and a plain replay that reaches a buffer call, a call thunk or the addressed remainder | the saved report with the text re-rendered from the re-verified evidence: for a plain report, from the bytes on its `* compiled :` line, the ROM, the mappings and the current source digest | where the replay does not compile, that the source compiles to those bytes; the data label ("Plain report fields and labels"); a library unit's orphan-constant exclusion |

A profile that writes its own report returns before the writer the other
profiles share (the `selector_issue` returns in `tools/match.py`):
`--unsigned-runtime-profile`, `--signed-runtime-profile`,
`--addressed-signed-runtime-profile`, `--owner-runtime-profile`,
`--switch-profile`, and the profiles bound to an address, a library unit or
the compiler-thunk default path. Under one of these, `match.py --check-report`
compares nothing, prints no `report` line and exits with the verdict alone;
`status.py --verify` replays the saved report instead. For the selector
families that have an `invalid saved ... report` message in `tools/status.py`,
the saved report must replay before the source is compiled, with `--write`
too: `--write --verify` does not regenerate such a report once it no longer
replays, so run `match.py` with the selector.

## Notes for people extending the analysis

### Explicit function literals with canonical call thunks

`match.py --function-address-profile canonical-thunks-v1` selects
`elf-symbol-thumb-function-address-thunks-v1`; default matching does not select
it automatically. It requires compiler-generated `_call_via_r0` through
`_call_via_r12` calls. The callback may come from a context or an incoming
argument; function-address literals are optional. Any such literals still
require original typed ELF provenance. Ordinary
mapped Thumb calls, mapped objects and fixed scalar frames may coexist. Buffer,
switch, arithmetic-runtime and inert-spin contexts cannot be combined with it.

Each used thunk's four-byte identity includes two executed BX bytes and two
external alignment bytes. Only canonical original ELF names/relocations are
admitted; manually naming `_call_via_` identifiers in preprocessed C, addressed
aliases and thunk-table object/addend substitutes are rejected. Complete original
and final ELF ownership, typed linking, pools, literal uses, fixed-point stack
and return provenance, plausibility and exact ROM bytes remain mandatory. A
tracked stack or saved-return value cannot serve as the thunk target register.

This is conditional caller evidence. It assumes compatible executable indirect
targets, valid argument backing/types, preserved ABI state and returning callees.
Ordinary and retained function bindings establish mapped entries, not full callee
bodies or semantics. It does not prove initialization, argument arity, arbitrary
alias safety, callback lifetime, installed RAM identity or termination. Inherited
scalar incoming-SP reads do not add such proofs.

Strict saved reports freshly compile the entire captured source/header universe
with fixed compiler configuration, check original relocation provenance and
complete typed linking, and recheck source/maps/index/data/ROM snapshots. Exact
typed manifests, reserved-marker detection and contradictory-verdict rejection
apply. Older thunk-caller reports also require fresh default original-ELF proof
that their caller contains no function-address relocations, so stripping new
markers cannot downgrade the composition. Conservative legacy buffer replay
performs this absence proof when it has no direct caller classification.
That fresh replay retains the already-validated register-buffer or stack-buffer
mode, independently re-derives its ROM-backed dependency and complete caller
span, and still checks reachable literal provenance. It does not admit buffers
to the new explicit composition or replace the existing dependency fingerprint
and escape checks.
For every thunk caller, mapped data relocation bases and signed-addend results
must not alias indexed function entries (even or Thumb-tagged) or the reserved
thunk table. Such ambiguous code-as-object bindings require canonical function
provenance; renaming a callback as mapped data cannot bypass the selector.
Reachable PC-relative pool words matching indexed code entries, directly or
through a ROM wait-state mirror, require the canonical function relocation at
that offset; reserved thunk-table literals, mirrors included, are rejected. This is a conservative provenance boundary for ambiguous
code-valued literals, not proof that a numeric value denotes a function. It
does not scan instruction bytes, unreachable pool words or unrelated integers.

Status and compiled rebuild use only the fixed selector derived from a strictly
replayed saved report; stale, malformed or missing reports do not authorize it.
No-write verification does not refresh evidence. Rebuild preserves selected
report and text-index snapshots through output publication and cleans owned
output on failure. No source or Parked promotion follows from installing this
tool capability; source review and the complete publication gates remain separate.

### Canonical-thunk callers with dispatch-identified switch pools

`--function-address-profile canonical-thunks-interposed-pool-v1` selects
`elf-symbol-thumb-function-address-thunks-interposed-pool-v1`. It keeps every
rule of `canonical-thunks-v1` and changes only how the caller's one local
switch is found. `canonical-thunks-v1` takes exactly five words between the
dispatch and the table pointer, and the zero-pool selector none; this selector
finds the table pointer by the dispatch's own PC-relative `ldr`, as
`u16-scalars-v2` does, so any nonzero number of words may sit between them.
The guard must be the adjacent `cmp; bhi` or `cmp; bls; b`; the local
long-branch default is not admitted. Cases must lie after the table, and the
layout must be unique.

The interposed words gain nothing from their position. Each must be a complete
word read by a reached PC-relative load, and the halfword before them may only
be zero alignment. They are then bound like every other literal of a thunk
caller: a mapped object word through its typed data relocation, a function
literal through its canonical function relocation, and any other word is a
number, which may not equal an indexed code entry or the thunk table. The
alignment and the words are reserved as data before decoding. The manifest
carries the selector and the producer-source digests, its pool record uses the
`canonical-thunk-interposed-pool-switch-v1` schema, and replay refuses a
report relabelled to or from another thunk selector. Status and rebuild
forward the saved selector.

### Unsigned DIV/MOD with canonical call thunks

`--function-address-profile unsigned-divmod-thunks-v1` selects
`elf-symbol-thumb-function-address-thunks-unsigned-divmod-v1`. It composes
compiler-emitted `__udivsi3`/`__umodsi3` calls (either or both) with
compiler-emitted `_call_via_r0`-`_call_via_r12` calls, ordinary mapped Thumb
calls and typed mapped data. The caller must be acyclic, saved-only (no locals,
entry words, SP exports or block transfers) and switch-free, and every runtime
call must receive an all-path, nonzero unsigned32 constant in r1. The divisor
can be any such constant. The structural inventory
`unsigned-divmod-thunk-ordinary-structural-inventory-v1` reuses the complete
native UDIV/UMOD/zero closure; indirect and ordinary callees keep the
conditional returning ABI above. No callback value or effect and no arithmetic
or memory equivalence is claimed. The divisors are re-proved from the ROM
bytes on every verification and are not stored in the manifest.

Every reached pool word in RAM or ROM needs typed ABS32 provenance. Only fixed
hardware addresses (`0x04000000`-`0x07FFFFFF`) may stay numeric, and the
manifest lists each one. Function literals, switches and other runtimes are
refused. The preprocessed source must not spell `_call_via_`, `__udivsi3`,
`__umodsi3`, `__divsi3` or `__modsi3` anywhere, string literals included, and
must not use an `asm`, `__asm` or `__asm__` keyword, so an asm label cannot give
a declaration a reserved ELF name. No `__attribute`/`__attribute__` list may name
`alias` or `weak` in any underscore spelling. Independently of the C spelling,
the compiler's assembly may not contain `.set`, `.thumb_set`, `.equ`, `.equiv`,
`.eqv`, `.weak` or `.weakref`, and the compiled object may define no global or
weak symbol other than `func_<addr>`. So an alias such as
`__attribute__((__alias__("__udiv" "si3")))` cannot borrow a runtime or thunk
name.

`--function-address-profile unsigned-divmod-thunks-frame-v1` selects
`elf-symbol-thumb-function-address-thunks-unsigned-divmod-frame-v1`, the same
composition for a fixed Thumb frame. Its inventory,
`unsigned-divmod-thunk-ordinary-framed-structural-inventory-v1`, replaces the
saved-only check with the unchanged `prove_frame` policy without stack aliases:
constant `sub`/`add sp` adjustments, direct aligned `ldr`/`str [sp, #imm]`
words inside the allocated frame (locals, and outgoing stack arguments at the
call), and incoming words only under the existing read-only contracts (word0,
or contiguous words 0..n-1 for n up to 6, each read). The narrowest contract
that covers the reads is used. SP materialization, dynamic SP, block transfers,
writes to incoming or saved words and unbalanced exits are refused. The caller
needs an allocated local or an incoming read. The manifest carries a
`stack_frame` record (the fresh frame proof, adjustments and every SP word
access), and each verification re-proves it. `unsigned-divmod-thunks-v1`
reports keep their saved-only meaning.

`--function-address-profile unsigned-divmod-thunks-divisor-choices-v1` selects
`elf-symbol-thumb-function-address-thunks-unsigned-divisor-choices-v1`. This
separate saved-only, acyclic selector allows one or two known nonzero unsigned32
divisor values at each canonical unsigned runtime call. It reuses the finite
must-definition analysis from `udiv_constant_choices_inventory.py`: exact Thumb
immediate MOVs and register copies generate facts; every other register write
kills its fact; calls kill caller-saved facts. A join unions values only for
registers defined on every incoming path, dropping facts exceeding two values.
Unknown incoming paths, zero, call results, and unsupported arithmetic refuse.
The existing `{4,8}` UDIV inventory and single-constant source selectors retain
their original domains.

Its inventory is
`unsigned-divmod-thunk-divisor-choices-structural-inventory-v1`. Runtime and
canonical thunk identities, complete native runtime closure, typed objects,
saved-frame restoration and the conditional callee ABI are unchanged. The
source manifest additionally binds `divisor_choices` as sorted runtime-site
offsets and exact sorted value sets. Both the inventory and source manifest pin
the actual finite-choice producer module. Verification re-derives those sets
from the complete ROM CFG, then fresh source/ELF replay binds the original
compiler relocations. It grants no fixed-frame, switch, arithmetic-equivalence,
memory-safety or indirect-callee proof.

The focused synthetic boundaries run with
`python3 -m unittest discover -s tests -p test_unsigned_divisor_choices.py`.
The parked game caller `080812E8` exercises the `[40,48]` join at runtime-call
offset `0x62`, with the full 132-byte symbol and 59 reachable instructions.

### Analysis and split notes

* `analyze.py` treats `pop {r0}; bx r0` as a return. Capstone does not flag the
  Thumb interworking epilogue, and without that every function using it
  swallows the one after it.
* Verified function starts need a prologue *plus* a walk that reaches a return
  or tail branch. A bare prologue scan matches ~16,000 false positives inside
  4bpp tile data, where the byte pair `0xB5xx` looks like `push {rX, lr}`.
* `rebuild.py` is the gate: if the concatenation does not reproduce the ROM, the
  split is wrong and nothing downstream is safe.

# Scalar-frame one-constant switches

The explicit `--switch-profile one-constant-frame-v1` selector uses the separate
`elf-symbol-thumb-switch-one-constant-frame-v1` source-bound schema. It requires
exactly one unrelocated interposed word before one adjacent forward switch
pointer/table. That word must be a signed scalar bias in `[-65536,-256]`, loaded
exactly once by the reached PC-relative word load immediately before the
three-register addition and canonical unsigned selector comparison. Branches or
table entries bypassing the bias pair reject. The existing complete ELF owner,
alignment, guarded five-operation dispatch, reachable pool use, typed ordinary
call linking, plausibility and fresh source replay checks remain mandatory.

This policy requires a reached nonzero fixed scalar frame and additionally runs
the existing restoring-frame proof for saved registers and entry-LR returns.
It excludes incoming stack arguments, SP address formation, stack aliases,
buffer arguments, dynamic frames and runtime/data/function-pointer profiles.
The sole block-transfer exception is the exact two-byte Thumb-1
`STMIA Rb!, {Rs}` encoding with one low stored register, distinct low base,
writeback, unchanged flags and the exact decoded register effects. Neither
register may carry tracked stack or return-pointer provenance. Its base is
invalidated by the ordinary register writeback transfer; saved registers must
still be restored. Multi-register STM, LDM, base-in-list and control-pointer
stores reject. External pointer validity remains the ordinary caller ABI
precondition, and local loops provide partial correctness, not termination.

The manifest records exactly one constant plus the existing scalar-frame and
placement records. Schema, selector, scalar marker, body, source/headers, maps,
function index and producer artifacts are checked by fresh compilation during
report replay. Neither legacy two-constant selector nor default matching
selects or falls back to this policy. The two-constant formats and boundaries
remain unchanged.

# Scalar-frame two-constant switches

The explicit `--switch-profile two-constants-frame-v1` selector and
`elf-symbol-thumb-switch-two-constants-frame-v1` schema compose the guarded
two-constant table with fixed scalar SP frames. This is a separate opt-in:
`two-constants-v2` still rejects frames and retains its exact serialization.
Neither default matching nor failed replay upgrades or falls back to it.

The same converged CFG worklist follows all cases, defaults and backedges,
tracking stack depth, saved-return facts, scalar slots and ordinary ABI call
clobbers. At least one reached nonzero narrow fixed allocation is required.
Narrow fixed SP adjustments, PUSH/POP, direct aligned SP word loads/stores and
ordinary incoming fifth/later argument reads are supported. Every verified
return restores entry depth; joins require equal depth and intersect return
facts. Stable loops are not termination proofs. Every SP-to-register address
formation rejects, even when dead or overwritten; non-PUSH/POP block transfers,
dynamic/wide adjustments, invalid stores and fabricated returns also reject.
Buffer/resolver, function/object literal, runtime/thunk, preloaded-switch and
inert contexts cannot combine with this policy.

This scalar-frame schema adds the exact marker `fixed Thumb scalar SP frames; no
stack-address materialization` and a `frame` manifest with policy
`fixed-scalar-sp-v1`, sorted `adjustments` pairs `[instruction_offset,
signed_byte_delta]`, and sorted `accesses` triples `[instruction_offset,
"ldr"|"str",sp_displacement]`. These are instruction-derived facts collected
after successful full-graph verification, not trusted input bounds. Replay
freshly rebuilds the captured source and compares the entire canonical report;
unknown/duplicate keys, altered summaries, mixed schemas and malformed selectors
reject. The fingerprint is domain-separated from v2. Status/rebuild forward the
exact saved selector; frame rebuilds cross-check emitted size against the saved
report and canonical matcher extent, excluding placement-prefix bytes.

Original/linked ELF ownership, all raw relocation extents/addends, two reached
unrelocated words, deterministic placement, regular-file identity capture,
source/header/map/index/ROM bindings, bounded subprocesses and cleanup are
unchanged. Tool identity is checked for drift during fresh capture; no new
persistent tool-hash field is claimed for the old fingerprint.

This is conditional caller evidence under the ordinary returning ABI, not a
proof of scalar initializedness, physical stack capacity, exact r4-r11 value
restoration, pointer-free incoming bits, allocator safety or arbitrary memory
effects. It does not import the private region engine or admit E03F8's buffer,
callback, descriptor and lifetime composition. Synthetic natural-C tests are
not authorization to retry frozen game candidates.

# Two-constant switch placement profile

The opt-in `thumb-entry-context-v1` build stage supports both even
function-origin classes without changing legacy ownership gates. No game
function is admitted merely by installing the capability.

The explicit `--switch-profile two-constants-v2` path supports one unsigned-guarded
five-instruction Thumb dispatch with exactly two reached, unrelocated constant
words between the dispatch and its relocated local pointer/table. Default CLI
and legacy profiles do not select it. It excludes frames, stack buffers,
function/object literals, callbacks, runtime thunks and additional indirect
transfers. Recognizing E03F8's pool placement does not discharge its other
verification obligations or admit a game source.

Issuance and `elf-symbol-thumb-switch-two-constants-v2` report replay each capture
the uniquely addressed C source and all tracked include inputs, compile with the
fixed default tool tuple, inspect every original ELF relocation, link typed
targets, and regenerate the complete CFG/ownership manifest. Both indexes and
the approved 16 MiB ROM identity are required. The ROM is read directly, never
copied into replay scratch. Tool resolution/content and live/captured inputs
are checked for drift. Child processes have a 120-second bound and process-group
cleanup; replay workspaces reside under the selected root's disk-backed `build/`.
The operator must not place that root on tmpfs.

The private assembly parser accepts only the fixed compiler header, Thumb/text
entry envelope, four-byte zero-fill entry alignment, one addressed global sized
function, local numeric/long-branch/end labels, the enumerated Thumb instruction
mnemonics, `.word` expressions and four-byte zero-fill internal alignment. It
accepts only the compiler's exact conditional-branch and long-jump annotations;
arbitrary comments, strings, macros/includes, alternate sections, extra functions,
emitting prefixes and other directives reject. Input is bounded to 1 MiB.

For target A, the stage derives p=A%4 and B=A-p. Zero-origin assembly is unchanged;
base-two assembly inserts exactly `\t.space\t2, 0\n` immediately before the unique
entry `.thumb_func`, after entry alignment. Raw compiler output is retained
unchanged throughout compilation. No result-dependent rewrite or source/flag
selection occurs. Genuine complete original and linked ELF remain in section
coordinates: the function occupies [p,p+N), the section links at B, and its entry
is A|1. Exactly p zero prefix bytes and the separately checked external alignment
suffix earn no function credit. Raw relocations/addends remain section-relative;
only validated manifest offsets are derived by subtracting p. Existing legacy
binders never receive a normalized or stripped object.

The strict `placement` manifest member binds the rule, derived origin/prefix and
raw assembly, placed assembly, original ELF and linked ELF SHA-256 identities.
The linked ELF hash uses the exact byte snapshot parsed and validated, not a
later unvalidated reread. Linked ELF and objcopy output must remain regular
files with unchanged contents and filesystem identities through the final
workspace capture check; mutation or replacement rejects issuance and replay
before any report or emitted body is written.
Artifact descriptors open nonblockingly without following symlinks and must
identify regular files before any read. FIFOs reject without waiting for a
writer; descriptor closure and path/descriptor identity checks remain mandatory.
Every replay regenerates them with stable logical filenames; reports cannot
choose placement or supply objects. Prior private v1 selectors/reports reject
terminally rather than silently selecting the amended build contract.

The new report family has strict canonical fields and JSON; malformed or mixed
markers and failed fresh replay reject terminally. Its source/manifest/input
fingerprint is not a substitute for original-ELF provenance. Status and rebuild
forward only the explicit saved selector. Old schemas and fingerprint algorithms
remain unchanged.

Successful issuance prints the canonical complete-symbol extent from the freshly
verified body. Late-address status verification checks this against both the
indexed span and replayed report; missing, duplicate, malformed or disagreeing
extent output remains a terminal failure.

Focused checks: `python -m unittest discover -s tests -p 'test_switch_*.py' -v`
with the ARM tools on `PATH` and disk-backed `TMPDIR`. The natural-C fixture uses
real fixed tools and fresh report replay. Synthetic fixture ROM trust is patched
only inside tests; production exposes no alternative-ROM or ELF-injection API.
Synthetic assembly/fault-injection tests establish verifier discrimination, not
hand-assembly game matches. `tests/switch_compatibility_probe.py` compares exact
legacy body/schema/manifest/proof identities against an unchanged toolkit.
Natural source positives cover both function origins and dispatch alignment
classes, short and long unsigned guards, and ordinary typed calls. Late status
and rebuild fixtures verify function-only output while preserving nonzero
external prefix bytes. These are finite verifier tests, not game-match credit.

### Cone-shaped tile range at `080B48CC`

`--owner-runtime-profile conditional-cone-tile-stack-footprint-v1` verifies the 336-byte cone writer. At its eligibility and height calls, the compiler keeps a local byte pointer at call-site SP+52. The verifier requires empty register aliases at both calls, traces the incoming and outgoing stack offsets across the 29 complete Thumb owners, and replays their native frame checks. Only the map query at `0801CC7C` materializes a stack address. Its private byte pointer can survive in R2 on a false return. The checker follows the known return values through each consumer until the cone loop overwrites R2.

The 132-byte word fill at `08000DBC` and 136-byte halfword fill at `08000E40` use
`--owner-runtime-profile immediate-dma-stack-fill-v1`. The verifier checks
each reachable Thumb instruction, the complete frame, all three original
ELF object bindings and the four hardware register bases in the ROM table.
The first eligible channel gets the address of the local word, destination
and immediate fixed-source DMA control. Exhaustion returns -1. The local
MMIO qualifier must produce the same original ELF when removed. The report
states the effective count rules, hardware completion and stack-use premises,
including replacement of the programmed source before subsequent channel reuse.
The halfword fill initializes and transfers only the low halfword of the
four-byte slot. The verifier follows all four known caller continuations to
where they overwrite the returned channel.

The same selector checks the two fixed DMA3 transfers at `08003410`. The
original C initializes a halfword on the stack before each transfer. DMA3
programming covers 96 KiB of VRAM and 1 KiB of palette RAM. The intervening
call writes all 128 OAM entries and preserves the initializer's stack and
saved registers. Removing the hardware object's qualifier removes exactly
the two control readbacks. Transfer completion, exclusive use of idle DMA3,
hardware-visible stack memory and a writable video access interval are
explicit hardware premises. The single control reads do not poll completion.

`--owner-runtime-profile transfer-masked-stack-argument-v1` verifies the 364-byte transfer setup at 0x08037C84. Its one-bit resource update compiles to a word load, mask and store into the eighth incoming argument, followed by a reload of the same word. The selector authenticates all ten raw Thumb calls in eight indexed caller graphs. Each call allocates four writable argument words and initializes the eighth argument with zero or one. Two phase-byte cases require their taken zero edge to dominate the call. The store therefore preserves the caller's bits, including when another function subsequently uses the outgoing area. The ordinary frame checker still rejects incoming writes. Any additional computed or external caller must supply a writable Boolean word, and non-stack objects must be distinct from active frames.

The cone writer advances its output cursor in incoming stack word 3. Its identified caller `080B4A1C` provides this word inside a 32-byte outgoing area, copies the entry output argument through two exact Thumb MOV instructions, and discards the slot without reading it after return. The initialization dominates the call. A scan of the hash-verified 16 MiB USA ROM finds exactly one encoded Thumb BL targeting the writer and zero literal Thumb pointers to it. Computed indirect targets remain outside this inventory. The report assumes sufficient writable output records, writable outgoing arguments, and ordinary separation between external memory and active private frames. The profile covers only this owner and its specified calls.

### Packed scanline wave samples

The ordinary matcher verifies the packed signed halfword written by `0800C720`. The original compiler emits a byte read before each low and high byte store in its three loops. Stripping the single qualifier removes those six reads. The saved report binds both complete objects, the sine-table call, and the original callback and DMA tables.

The original constructor at `0800CC8C` initializes visible rows 0 through 159 and registers one, two, or four interleaved samples. Its caller is unknown. Given a live task, a valid caller-supplied hardware destination and successful DMA submission, the manager duplicates row zero into row 160 and submits the next row for repeated HBlank transfers. Direct use requires a sufficiently large disjoint bank, valid stride and lane offset, and stable row bounds. An inclusive end row of 255 wraps the byte counter.

`0800C804` is the two-wave form of the same writer, and both go through the same checks. Bit 7 of the constructor's mode selects its three wrappers at `0800DE14`, `0800DE20` and `0800DE40`, which use the same payload sizes, row widths, manager and DMA channel. Each wave can take its amplitude and its step from a table with one byte per row; the installed clear leaves these four pointers null. The saved report adds the condition that a table which is set is readable for every row up to the last one and does not overlap the bank being written. Both writers keep a pinned source, both complete compiles, the three pairs of byte reads and stores through the row pointer, and every sine call (one in `0800C720`, four in `0800C804`). With the USA game tree in `FFTA_SCANLINE_WAVE_ROOT`, run `python -m unittest discover -s tests -p test_scanline_wave.py` for the native access and DMA checks.

The mode-1 callback at `0800DE70` packs two 160-halfword scroll planes into 160 four-byte rows. The ordinary matcher binds both packed member qualifiers to the four same-byte reads before stores in the USA ROM. Removing both qualifiers preserves the row data and removes those reads. Scene call `080EA5C0` selects BG2 horizontal and vertical scroll through `080D979C` and `080D8E00`. Constructor `0800CE08` selects slot 1 of `0814980C`, reserves a 640-byte payload and two 644-byte banks, and registers the callback. The dispatcher duplicates row zero into row 160 and submits the bank at offset four for HBlank DMA. The saved report states the allocation, lifetime and channel preconditions. With the USA game tree in `FFTA_SCANLINE_PAIR_ROOT`, run `python -m unittest discover -s tests -p test_scanline_pair.py` for the native access and DMA checks.

### Explicit named-data buffer composition

`python tools/match.py --root <game> --owner-runtime-profile named-data-buffer-v1 <address>`
selects `elf-symbol-thumb-named-data-buffer-calls-v1`. Ordinary selection and all
older report schemas retain their existing behavior. The new selector requires
actual named object relocations and inspected buffer calls. It excludes caller
switches, local BL transfers, function literals, arithmetic runtimes and indirect
calls. Original sole-function Thumb ET_REL validation, exact typed relocation
linking, complete ROM comparison and fresh fixed-toolchain source/plausibility
replay use the existing complete-owner lifecycle.

The caller and each inspected dependency are at most 4096 bytes. At most eight
distinct dependency owners are charged against the budget and recorded. A joined
pass discarded for a loop replay (below) has its charges refunded, so more than
eight owners may be walked in total, but the evidence never lists more than
eight. Both indexes must identify each exact,
unique, nonoverlapping complete ROM span. Legacy numeric instruction-count
annotations may include pool words; the complete native CFG establishes the
actual reachable count and every byte's role. Malformed count annotations reject.

Buffer effects retain the existing register/stack alias engine. Its bounds,
alignment, saved-control-word protection, pointer-slot protection, joins,
constant-index rules, recursive-call limits and escape refusals remain active.
Inspected ordinary callees additionally require a complete closed graph and
byte partition. One extra callee form reuses the existing exact preloaded-switch
encoding, layout and complete read-only leaf CFG proof: an adjacent bounded
word table, its backward unsigned guard, verified predecessors, two reached
literal words and every case's complete effect paths. The alias engine follows
all proved table targets. Other indirect transfers still reject. The backward
guard can run indefinitely; termination is not proved.

The preloaded callee's object word is identified by exact ROM bytes and its
literal role. This does not invent a named data symbol or establish nonaliasing
or lifetime. Compiler-authored caller object words still require complete typed
named-data provenance. Callee records contain spans, structural descriptors and
hashes rather than serialized body hex. Reports bind the original caller ELF,
source/headers, both function indexes, object map, full ROM and every inspected
dependency. Fresh report replay, status and rebuild retain the explicit selector.

This selector, and no other named-data selector, uses the bounded loop replay of
buffer callees described above. A joined pass that the replay replaces leaves
nothing behind: the callees it alone inspected are absent from the dependency
records and do not count against the eight-owner budget. When a callee is
replayed, the evidence gains an optional `loop_replay` record in its buffer
proof (`bounded-loop-replay-v2`, the buffer proof fingerprint that binds every
inspected body and each replay's sites, argument offsets, trusted pairs, pruned
edges and caller-frame writes, the report lines and the premise below), and the
report states one `* buffer loop replay:` line per replayed callee before the
evidence line. Reports without a replay are unchanged. Report replay recomputes
the record and the lines and requires both exactly; an edited, missing, extra or
indented line refuses. `tests/test_named_data_buffer_loop_replay.py` checks this
with assembled callees and a natural-C typed-data caller.

Data literals and replay compose under one stated premise. A data literal is a
typed absolute address and never becomes a tracked stack alias, since aliases
come only from SP arithmetic; accesses through it are external-memory accesses
under the returning-ABI premise, exactly as for a pointer parameter. That named
objects do not overlap any live stack is a premise, not a check: the startup
code sets the system-mode SP to 0x03007EC0 and the IRQ SP to 0x03007FA0, both
stacks grow down and their floors are not known statically. An address-class
check on data symbols is the subject of kit `#196`.

Focused native checks use `tests/test_named_data_buffer.py`, the fixed agbcc
compiler and `-mthumb-interwork -O2`. Set `FFTA_NAMED_BUFFER_TEST_ROM` to the
approved ROM and put the ARM tools on `PATH`. Its positive source is synthetic
C with a retained original ET_REL object; a dependency is the exact read-only
original switch body. This test proves verifier capability, not authorship or
admission of any actual game owner.

### Division runtimes as leaf summaries in buffer walks

`--owner-runtime-profile bounded-buffer-runtime-summaries-v1` is
`named-data-buffer-v1` with one change: a direct Thumb BL to the exact entry of
`__divsi3` (0x081426B8), `__modsi3` (0x08142950), `__udivsi3` (0x08142AB0) or
`__umodsi3` (0x08142B28) is a summarised leaf call, in the root and in every
inspected buffer callee. `bounded-buffer-bios-mixed-fast-fill-runtime-summaries-v1`
adds the same summary to `bounded-buffer-bios-mixed-fast-fill-source-v1`.
Their schemas are `elf-symbol-thumb-bounded-buffer-runtime-summaries-v1` and
`elf-symbol-thumb-bounded-buffer-bios-mixed-fast-fill-runtime-summaries-v1`.
Named data is optional; function literals and switches are refused.

What each run proves, for every runtime family actually called:

* the SHA-256-pinned spans of the runtime and of the shared `__div0` hook
  (0x0814274C, a bare `mov pc, lr`), mapped exactly and uniquely as Thumb;
* through the existing native ABI interpreter: every reachable path,
  including divide-by-zero, returns to the entry LR with R4-R11 and SP
  restored; the only call is BL `__div0`; there are no external writes or
  incoming stack reads;
* no instruction has a memory operand or is a block transfer, so the
  runtime's own balanced PUSH/POP is its only memory traffic;
* R2, R3 and R12 are never read before they are written, and a caller's
  R4-R11 or LR is read only to save it (each pushed word keeps its
  provenance, so popping it back does not make it runtime data), so the
  result depends only on R0 and R1; the walk also records which of them are written
  on every path to every return (for the pinned bytes, only R3 of
  `__modsi3`; the divide-by-zero paths leave the others unchanged).

The caller walk applies the summary: R0 is an unconstrained scalar; R1-R3, R12,
LR and the flags are clobbered and every fact about them is dropped. The caller
frame, its pointer slots and aliases in R4-R11 are untouched. A tracked
local pointer in R0, R1 or LR at the call is refused. A dead pointer in R2, R3
or R12 is refused too, unless that register is written on every path to every
return; only then is it discarded, and the report lists each discard. No constant, range
or alias leaves the call, so a quotient used as a buffer index fails the
existing constant-index rules. Other runtime contexts, thunks and self-calls
cannot be combined with the summary.

A source may spell a call as the compiler emits it (`a / b`) or as the exact
addressed entry (`func_08142950(a, b)`). The original ELF relocation name is
bound per site, and a name that does not resolve to that site's entry is
refused. The four compiler names are reserved in preprocessed source. The
report's `runtime_summaries` record lists every site, every discarded scratch
alias, the component hashes, the contract and the producer hashes. It states
no numeric quotient, remainder or range, no definedness of C division by
zero, and no termination (partial correctness only). The existing division
schemas (`divsi3-positive-constant`, `udivsi3`, `modsi3-s16`, `umodsi3-constant`,
the addressed and compiler runtime selectors) are unchanged.

Focused checks: `FFTA_ROM=<approved ROM> python -m unittest test_runtime_summary_profile`
from `tests/`. They include the attack cases: a pointer operand, altered runtime
bytes or spans, interior targets, wrong call names and a quotient used as an
index.

### Compiler division names in the addressed BIOS fill selector

`--addressed-signed-runtime-profile addressed-native-bios-fill-buffer-data-v1`
binds an explicit call of a pinned runtime entry, such as
`func_08142AB0(a, b)`. For `a / b` and `a % b` agbcc emits the same direct
Thumb BL against `__udivsi3`, `__umodsi3`, `__divsi3` or `__modsi3`, which this
selector used to refuse (`function address requires a canonical addressed
function`). It now binds each of those names to the entry the explicit spelling
names (0x08142AB0, 0x08142B28, 0x081426B8, 0x08142950), so the two spellings
get the same calls and bindings: the same pinned runtime identities, the same
walk (a local pointer in R0-R3 or R12 at a runtime call is refused with
`division runtime is outside buffer-call proof profiles`, and the
caller-clobbered registers are dropped after it), the same BIOS fill proof and
the same typed data checks. The names must be zero-size undefined globals at
canonical BL relocations. When one is present, the preprocessed C may name none
of the eight runtime identifiers (`compiler_namespace`), so a source cannot
declare `__udivsi3` itself or mix the two spellings, and every runtime call
must be compiler-emitted.

The manifest gains a `compiler_runtime` record, and the report prints it as a
premise naming each call site, name, entry and pinned identity:
`* compiler runtime binding: 0x08075B86 __udivsi3 -> func_08142AB0
(agbcc-thumb-udivsi3-v1), ...; <contract>`. A report of the explicit spelling
is unchanged. Two reports of one function in the two spellings differ only in
that line, that record and the source, assembly and ELF digests. agbcc does
not always compile the two spellings to the same bytes (it may move a load
across the runtime call that it keeps after an ordinary call); the ROM bytes
decide which one matches. The other addressed selectors and the default path
are unchanged; `compiler-signed-runtime-bios-fill-scalar-control-data-v1`, the
compiler selector for the two signed runtimes beside a CpuSet control loaded
from a literal pool, keeps its own binding and record.
`addressed_signed_runtime_profile.COMPILER_BIOS_FILL.enabled = False` restores
the refusal. `python -m unittest test_compiler_runtime_bios_fill`
from `tests/` covers both spellings, the report text and replay, the source
namespace, a runtime one instruction away from its pin, local addresses
reaching the runtime, operands read outside the frame, and a runtime reached
through a thunk or a register; its compiled half needs the fixed agbcc.

### Explicit BIOS word-switch local buffers

`python3 tools/match.py --root <game> --owner-runtime-profile bios-word-switch-local-buffers-v1 <address>`
selects `elf-symbol-thumb-bios-word-switch-local-buffers-v1`. The structural API
is `owner_admission_profile.preflight(..., selector="bios-word-switch-local-buffers-v1")`;
preflight itself gives no C or ELF admission credit. Native matching still
requires genuine complete original ELF relocations, typed linking, exact ROM
bytes, plausible source and fresh report replay.

This route composes one existing unsigned-guarded word switch with one reached
interposed RAM/ROM object literal, a fixed restoring frame, existing bounded
ordinary-buffer effects and the exact indexed CpuSet `SWI 0x0B; BX LR` wrapper.
Named object and function literals retain their existing typed binding rules.
Every CpuSet call must carry a checked local R0 fill source and no other local
argument alias. Bit24 must select fill on every path; bit26 selects one aligned
halfword or word. Unknown width conservatively requires a complete aligned word.
The count does not expand the one-unit fill source; zero count is permitted.
Destination extent, physical readability/nonalias, initialization, numeric
results and termination are not proved. Returning BIOS semantics and ordinary
returning-call ABI remain explicit premises. There is no ordinary-ABI fallback
for an unchecked CpuSet site.

The exclusive `native-returned-local-aliases-v1` frame policy transports only
actual aliases returned by native bounded-callee replay. Later calls replay
those aliases again until native instructions kill them. Local bounds,
alignment, lifetime, joins, saved-register restoration and escape checks stay
active. No arbitrary return facts, scratch projection, pointer slots, incoming
stack-word permissions, local BL or indirect runtime calls are added. The
4096-byte owner/dependency and eight-dependency limits remain unchanged.
Default and older selectors still refuse this composition and returned aliases
at the strict frame seam. `test_bios_word_switch_buffers.py` and
`test_bios_word_switch_native.py` cover synthetic hostile inputs and real agbcc,
CLI, forged-report and stale-source replay. These tests confer no game credit.

### Explicit BIOS BgAffineSet local buffers

`--owner-runtime-profile bounded-buffer-bios-bg-affine-set-discarded-scratch-v1`
composes the following exact BIOS wrapper and disjoint local-span checks with
`DiscardedReturnScratchProof`. Ordinary helpers may leave local aliases in
R2/R3 only when the complete authenticated consumer continuation never reads
them or calls before a killing write or normal return. R0/R1 return escapes
still fail. Both the BIOS sites and scratch projections are bound into the
source-replayed report; this selector requires an actual projection. The
legacy selector below retains its existing refusal behavior.

`python3 tools/match.py --root <game> --owner-runtime-profile bounded-buffer-bios-bg-affine-set-v1 <address>`
selects `elf-symbol-thumb-bounded-buffer-bios-bg-affine-set-v1`. The owner is a
complete named-data Thumb owner whose ordinary calls keep the existing
bounded-buffer checks; it must contain at least one direct call to the exact
indexed BgAffineSet wrapper `func_08141864` (`SWI 0x0E; BX LR`, bytes
`0edf7047`). Each such call must pass exactly two tracked frame aliases (R0
source, R1 destination), no pointer slots or words, and a count in R2 that the
caller proves as a constant in 1..255 on every reaching path. BgAffineSet reads
`count` 20-byte source records and writes `count` 16-byte destination records
(GBATEK), so the profile requires both spans to be whole, word-aligned,
allocated local frame words (not saved registers or the return slot) and
disjoint. Nothing else is read or written under that premise. Named-data or
external operands are refused: `config/data_symbols.json` carries no object
sizes to bound them. Returning BIOS semantics and the ordinary returning ABI
for r0-r3 remain explicit premises; source initialization, numeric results and
termination are not proved. The profile does not compose with CpuSet fills or
the discarded-return-scratch projection: a local alias left in R3 by an
ordinary callee that is still live across a later call is refused as before.
`test_bios_bg_affine_set.py` covers counts, bounds, overlap, wrapper and index
tampering and manifest forgery on synthetic bytes;
`test_bios_bg_affine_set_native.py` covers real agbcc, CLI and report replay.

### CpuSet and CpuFastSet fills in one owner

`--owner-runtime-profile bounded-buffer-bios-mixed-cpuset-fast-fill-source-v1`
selects `elf-symbol-thumb-bounded-buffer-bios-mixed-cpuset-fast-fill-source-v1`
for a complete named-data Thumb owner that calls both the exact indexed CpuSet
wrapper `func_0814186C` (`0bdf7047`) and the exact indexed CpuFastSet wrapper
`func_08141868` (`0cdf7047`), alongside ordinary calls. Nothing is widened:
each call is checked by the proof that already owns it. A CpuSet site is
checked by `bios_cpuset_fill_profile.BiosFillProof`, exactly as under
`bounded-buffer-bios-fill-source-v1`. Bit24 must be set on every reaching
path, bit26 sets a halfword or word source unit, and an unknown width
needs a whole aligned word. A CpuFastSet site is checked by the
`bounded-buffer-bios-mixed-fast-fill-source-v1` proof: bit24 on every
reaching path and one aligned local word. Each wrapper call must pass only a
local R0 source with an external destination. Every other callee keeps the
unchanged named-data bounded-buffer check. The owner must reach at least one
call to each wrapper, the closed CFG must have no indirect branches or switch
words, and function literals and switches are refused.

The report records both site lists, under `bios_fill` and `bios_fast_fill`,
with the producer digests. Replay recomputes both, and a relabelled report is
refused. Destination extent, source initialization, physical
readability/nonalias, numeric results and termination are not proved.
Returning BIOS semantics and the ordinary returning ABI remain explicit
premises, as in the two component selectors. The pinned-volatile semantic check
uses the default ROM interfaces here, the same as
`bounded-buffer-bios-mixed-fast-fill-source-v1`. The older fill selectors still
refuse an owner that calls both wrappers. `test_bios_mixed_cpuset_fast_fill.py`
covers both proofs, the requirement for both wrappers, each site's own control,
source and destination refusals, stale manifests and swapped wrappers.

### Zero-extended CpuSet fill controls

A direct call to the CpuSet wrapper `func_0814186C` is not refused by the buffer walk as such. The
dead-argument walk treats it as an ordinary callee, and the wrapper's `swi` is
then refused (`buffer callee 0x0814186C: non-leaf calls and interrupts require
linked CFG verification`); the default plain path summarises it (see "GBA BIOS
wrappers in plain buffer walks"); the BIOS fill selectors replace that inspection with
`bios_cpuset_fill_profile.BiosFillProof`, which already checks every site: R0
must be the only local pointer, it is read as one source unit, and bit24 of R2
must be set on every reaching path. Bit26 chooses the unit width, and when it is
not proved clear the source must be a whole aligned word.

`--addressed-runtime-profile addressed-native-bios-fill-zero-extended-control-data-v1`
(schema `elf-symbol-thumb-addressed-native-bios-fill-zero-extended-control-data-v1`)
is `addressed-native-bios-fill-buffer-data-v1` with a stronger bit proof, for
controls the compiler builds from byte or halfword fields, such as
`(width * height) | 0x01000000` with `u8` fields. Besides the existing
authenticated Thumb encodings it knows:

* `LDRB` (immediate or register offset): the result is zero above bit 7,
  whatever the memory holds. `LDRH` is deliberately excluded: on the ARM7TDMI a
  misaligned `LDRH` returns the aligned halfword rotated right by 8, so its
  upper bits are not known zero;
* `MULS`: if both factors are below `2**a` and `2**b` and `a + b <= 32`, the
  product is below `2**(a+b)`; otherwise it carries no fact.

Only the 16-bit Thumb encodings are decoded, each from its bytes and operands,
and every other instruction (including four-byte forms, `svc`, `bkpt`, `udf`
and sign-extending loads) writes an unknown value as before. The facts only add
known-zero bits, each architecturally true, so the narrower halfword source
unit they can select is sound; the destination and the frame checks are
unchanged. A known-zero fact can also keep bit24 set through `BICS`, where the
older proof lost it; that is sound for the same reason. The older selectors
keep their exact bit proof and report text, and the new proof's manifest carries
a `bit_rules` field, so a report cannot be replayed under the other rules.
Source initialization, destination extent, physical readability and
termination remain unproved, and returning BIOS semantics remain a premise.
`test_bios_zero_extended_control.py` covers admitted and refused shapes, the
width arithmetic, wide-encoding refusal, forged and relabelled manifests and CLI
report replay.

### CpuSet copies whose source is a RAM-copied code image

Some routines are copied from ROM to RAM before they run, so the decomp keeps
them as bounded ROM entries (see the `0x08A38A2C` image above). The installer's
literal pool then holds an entry start, which a typed object may not name
(`addressed data overflows or aliases indexed code`) and which a function
literal cannot name (those bind Thumb entries and set bit 0).

Two opt-in selectors admit exactly that literal, and nothing else:

* `--addressed-runtime-profile addressed-native-bios-fill-scalar-control-numeric-mmio-code-image-data-v1`
  is `...-fill-scalar-control-numeric-mmio-data-v1` plus the binding below;
* `--addressed-runtime-profile addressed-native-bios-fill-scalar-control-code-image-data-v1`
  is `...-fill-scalar-control-data-v1` plus the binding below.

Their schemas are `elf-symbol-thumb-` followed by the selector name, so a report
cannot be replayed or relabelled under any older selector, and
`data_producer_fingerprint` additionally pins `cpuset_code_image_profile.py` and
`iwram_installation_prerequisite.py` for them only.

**Binding.** A typed object (`config/data_symbols.json`, e.g.
`data_08005088`) whose value is exactly the `rom` of one indexed row (ARM or
Thumb; zero addend; the value lies in exactly one row) is no longer refused.
Every other aliasing of indexed code is still refused. The CFG proof then
requires, for every load of that literal word:

* it is `ldr r0, [pc, #n]` and nothing else loads the word;
* one linear path reaches an actual CpuSet wrapper call; every instruction on
  it has exactly one predecessor (no joins) and r0 is not written on the way.
  The only read of r0 is `subs r2, rN, r0` (r0 the subtrahend, r2 the
  destination; the `end - start` length of `0x08002768`). Any other `subs`,
  `negs` or other read of r0 is refused, and until r2 is overwritten every read
  of that derived r2 must be an r2-to-r2 shift or add/sub immediate. The flags
  that subtraction and those steps set also carry the alias, so from the `subs`
  to the call only instructions that do not read flags may appear (`adcs`,
  `sbcs`, `rors` and anything conditional are refused), and the same holds after
  the call until a `cmp`/`cmn`/`adds`/`subs`/`negs` recomputes the flags (a later
  call with tainted flags is refused);
* after the call r0 may not be read (the BIOS is assumed to leave source plus
  length there, an unproved register premise) until it is written, a later
  call may not see it live, and no function exit may be reached with it live;
* constant propagation over the exact bytes gives r0, r1 and r2 on every
  reaching path: r0 equals the literal, r2 is a plain copy control (bit 24 clear,
  no reserved bits, 1 to 0x200 bytes; the real images are 0xB0 and 0x140) and r1
  is aligned with the unit width with the whole destination in EWRAM or IWRAM
  below 0x03007E00 (above it is the BIOS-reserved IRQ vector and stacks). The
  destination may overlap typed objects the function itself writes; that is not
  checked.

**What is recorded.** `manifest['code_image_sources']` holds, per call, the
source, destination, control, unit width and count, a SHA-256 of the copied ROM
bytes, every indexed row the span intersects with its mode and covered byte
count, the unindexed gaps and the overrun. The span is bounded: at most 3 rows (the largest real case, `0x08002768`; a reviewed bump is needed to go higher),
gaps of at most 3 bytes (alignment padding), no covered row may be the owner or
the CpuSet wrapper. A copy may read past its image: it is *admitted and
recorded* when the only partially covered row is the last one the span reaches
and at most 0x80 bytes of it are read (`0x08004AC0` reads 68 bytes into the Thumb
function at `0x080051C4`), and the span may not start inside an indexed row. The alternative of refusing an
overrun, or of requiring it to be named, was rejected: the overread is a fact
about the original, the selector only claims static source-span identity, and
the rows are written into the report (and re-derived on replay) either way.
Rows after the first are rows the span covers: they are recorded, not asserted to be part of the image.

**Not proved.** No BIOS effect or return, readability, persistence of the
installed bytes, destination safety, or any property of the installed code; the
literal is not callable, storable or an object bound (any other use of the word
is refused). It does not widen function literals or ordinary objects.
`test_cpuset_code_image.py` covers admitted and refused shapes, overrun, gaps,
forged manifests, relabelling and report replay.

### The m4a scanline limit linker symbol

The USA `MPlayExtender` at `0x081453F8` uses the GBA library's `extern char
gMaxLines[]` and `MAX_LINES ((u32)gMaxLines)`. The selector
`--addressed-signed-runtime-profile addressed-m4a-extender-bios-fill-max-lines-v1`
checks the original undefined global NOTYPE symbol, its single zero-addend
`R_ARM_ABS32` at offset `0x110`, and the linked size-zero NOTYPE absolute with
value 80. The load at `0x08145478` supplies the byte stored at mixer offset 12
at `0x0814547C`; the next assignment to its register ends that value's lifetime.
The ROM supplies the numeric value. The historical library source supplies the
symbol name and its scalar interpretation. A data-map entry for the symbol is
rejected. The report records the linker absolute separately from objects and
callback functions.

The BIOS fill and typed callback checks also run. The owner ELF relocations for
slots 17, 19 and 29 must agree with the independent ROM table at `0x0836D098`
and the callback entry extents in the function index. Saved reports recompile
and relink the original source to replay this evidence.

### Fixed hardware addresses as numbers in BIOS fill owners

A source may name a VRAM, palette, OAM or I/O address as a plain number, such as
`(u32 *)0x0600B1E0`. The compiler puts it in the literal pool with no relocation.
Naming it as a data symbol is not the same source: a symbol is a relocation and
a constant is not, and the register allocation can differ.

The owner selectors `bounded-buffer-bios-fill-source-v1`,
`bounded-buffer-bios-fill-local-source-semantics-v1`,
`bounded-buffer-bios-fill-overwritten-control-stores-v1`,
`bounded-buffer-bios-fast-fill-source-v1`,
`bounded-buffer-bios-mixed-fast-fill-source-v1`,
`bounded-buffer-bios-mixed-cpuset-fast-fill-source-v1` and
`bounded-buffer-bios-mixed-fast-fill-runtime-summaries-v1`, and the addressed
selectors listed in
`addressed_signed_runtime_profile.NUMERIC_HARDWARE_SELECTORS` (the twelve
`addressed-native-bios-fill-*-data-v1` selectors,
`addressed-native-menu-ring-initializer-v1` and
`addressed-m4a-extender-bios-fill-max-lines-v1`), give each reached PC-loaded
pool word the first class that applies:

1. a typed ABS32 object or function literal;
2. a BIOS scalar control, in the selectors that compute controls;
3. a switch word (these selectors have none);
4. in the numeric-MMIO selectors, a halfword-aligned I/O literal in
   `[0x04000000,0x04000400)`, with its existing record;
5. a numeric hardware word: any other word in `[0x04000000,0x08000000)` (the
   window of `unsigned_thunk_profile.HARDWARE`), provided no load of it is
   accepted on its own by the CpuSet scalar-control recognizers (direct R2 or
   saved R4-R7).

Every other reached address word still needs typed provenance. That covers
RAM (`0x02`, `0x03`) and ROM (`0x08`), and also a hardware-window word with a
control load that is not a control in the selector at hand. Examples are a
32-bit CpuSet fill control such as `0x05000100` under a selector that computes
no controls, and a word loaded once as a control and once as an address. So the
classes stay disjoint: a load that the recognizers accept as a control never
makes its word a number.

The recognizers model only direct and saved CpuSet R2 loads. So a CpuSet
control that reaches R2 by another path (say `ldr r3` then `adds r2, r3, #0`)
is recorded as a numeric hardware word in any of these selectors, including
those that compute controls. So is a CpuFastSet control in the window. That is
a label only: the fill proofs read the control from the register value
whatever its pool word's class, and the record claims no control role.

When the class is not empty, the manifest carries `numeric_hardware_words`
(schema `reached-numeric-hardware-literals-v1`). Each row is
`[offset, value, load sites]`. The record is absent when the class is empty,
so existing reports keep their bytes and meaning. Replay recomputes the
classification, and an edited, dropped or extended list is refused.

The record claims literal identity only. The original ELF word has no
relocation, and the linker must preserve it exactly. A register that holds such
a word is a non-local value. Tracked stack aliases come only from SP
arithmetic, and no address in the window lies in the stack, so the existing
buffer, fill-source and frame proofs are unchanged. No typed symbol, pointee
type, hardware access validity or memory effect is claimed. The restoring
owner's optional-runtime schema has the same class (see "Fixed hardware
addresses as numbers in restoring owners"). Every other owner and addressed
selector is unchanged, including the ordinary-BIOS, runtime and
native-buffer data selectors and every callback data selector other than the
menu ring initializer. The addressed list is written out: a selector added to
the BIOS fill and data selector sets gains this class only when it is also
added to that list.

The pinned-volatile CpuSet interface builds its premise from the owner
preflight, and that path is not changed. The preflight still asks for a name
for every reached address word, as it already does for 32-bit fill controls.
So an owner whose semantic check runs still refuses a numeric hardware word.
`bounded-buffer-bios-fill-overwritten-control-stores-v1` always runs that check.

`test_numeric_hardware_words.py` covers each owner selector and each of the
twelve `addressed-native-bios-fill-*-data-v1` selectors, the window bounds,
typed words, controls, mixed loads, numeric MMIO, other selectors, the
addressed list and forged manifests and reports. The max-lines selector is
covered by the opt-in native class of `test_m4a_max_lines.py`; no test
exercises the class under the menu ring initializer, whose pinned function
reaches no word in the window. `test_numeric_hardware_words_native.py`
compiles real CpuSet and CpuFastSet owners and replays their reports.

### Expired root-frame scratch at the root's own return

`--owner-runtime-profile bounded-buffer-root-return-scratch-v1` (ordinary
bounded buffer calls, named data optional) and
`bounded-buffer-conditional-thunks-root-return-scratch-v1` (the conditional
canonical thunk composition) select
`elf-symbol-thumb-bounded-buffer-root-return-scratch-v1` and
`elf-symbol-thumb-bounded-buffer-conditional-thunks-root-return-scratch-v1`.
They admit one shape the default refuses with `local stack pointer escapes
through a return register`: a root whose own frame address is still in R2 or
R3 when it returns - typically a buffer pointer a callee left there, or a
spilled local address no later instruction reads. Default selection and every
earlier schema are unchanged.

The projection uses the existing `thumb-discarded-exit-scratch-v1` premise
(R2/R3 carry no results under the agbcc Thumb ABI) and only at the bound root:
its exact body, with no inspected callee active, at an exact normal return after
the frame is restored, for addresses strictly inside the expired root frame.
A join whose R2/R3 offsets differ is dropped only when every path from it
reaches such a return, or overwrites the register, with no read and no call in
between. R0/R1, R4-R11 and LR still refuse, as does any inspected callee that
returns its own frame address - there the consumer is a known caller this
policy does not check. Every alias use before the return keeps its existing
bounds, spill, escape and callee-replay checks. Reports bind the root hash,
return sites, each projected `[site, register, offset]` taken from that
return's final fixpoint state, and every dead join drop evaluated during the
fixpoint (intermediate states included). A selection whose final return states
project nothing refuses; a join drop alone never satisfies it. Synthetic boundaries are in
`tests/test_root_return_scratch.py`.

### Exact register callback buffer composition

`python tools/match.py --root <game> --owner-runtime-profile static-callback-buffer-v1 <address>`
selects `elf-symbol-thumb-static-callback-buffer-v1`. This separate selector
retains the complete original ELF, typed relocation, source/plausibility and
fresh report lifecycle. Default selection and earlier schemas are unchanged.
It requires an actual buffer callback resolved through an existing canonical
`_call_via_r0` through `_call_via_r12` identity proof. Exact aligned owner PC
words, register moves and zero-offset register copies can supply the target.
The odd Thumb address must identify a unique exact mapped owner; its actual
buffer effects replay through the existing alias engine. A known target alone
grants no memory, ABI preservation or termination assumption.

Every call clears all target/scalar facts, including callee-saved registers.
Branch joins retain only equal facts. Each callback context contains the target,
register constants, buffer aliases, incoming/protected slots and frame state;
effects are replayed separately without an effect cache. The explicit limits
are ten distinct dependency owners of at most 4096 bytes and 128 distinct call
contexts. Existing frame, alias, recursion and finite-switch limits still apply.
Reports bind all inspected owner hashes and canonical thunk identities, original
caller ELF, compiler configuration, source/headers, ROM and mapping inputs.

Unknown or overwritten targets, changed thunks, ambiguous owners, out-of-bounds
accesses, pointer escapes and protected descriptor-word reads still refuse.
This selector does not recover function targets from descriptor memory or infer
that any stored word survived aliasing writes or frame lifetime changes.
`tests/test_static_callback_buffer.py` uses natural synthetic C compiled with
original agbcc `-mthumb-interwork -O2`; it needs the fixed compiler and ARM tools
on `PATH`, and contains no extracted original ROM bodies or tables.

### Restoring frames with exact R6 callback targets

`--owner-runtime-profile static-callback-restoring-r6-target-v1` explicitly
selects complete R6 callback and ordinary restoring frames. Every nested call
needs a completed frame certificate and fresh bounded alias/effect replay.
The callback leaves R6 and the R11 replay guard unwritten; other saved registers,
SP and the entry return address must be restored on every normal-return path.
Canonical thunk identity, typed original ELF relocations and full report replay
remain required. Descriptor-word composition remains excluded.

The selector states the compatible normal-return premise that R2/R3 are
discarded scratch. Projecting a returned local alias also requires its actual
unique complete consumer and a continuation that never reads or passes that
register before a killing write or normal return. Reports bind these consumer
bytes, sites and observations. R0/R1 are never projected. Earlier selectors,
including `static-callback-restoring-r6-v1` with its leaf R7 target, retain their
policies. No physical-memory, nominal C type, numeric or termination theorem
follows. Synthetic boundaries are in `tests/test_static_callback_r6_target.py`.

`static-callback-restoring-entry-aliases-aligned-v1` additionally permits watched
R4-R10 entry values to be privately saved and restored. Those opaque values
cannot be read, copied, addressed through the stack, or carried live across a
nested call. A separate complete frame proof and fresh effects replay must
prove restoration; entry values cannot escape through result registers. R11
remains an unwritten replay guard. Earlier selectors retain their policies.

`static-callback-restoring-scratch-prefix-aligned-v1` also permits an actual
consumer call to kill projected R2/R3 scratch in its entry prefix. Every path
must overwrite the incoming values before any observation, save, copy, call or
return; cycles that can avoid the writes refuse. The prefix proof alone grants
nothing: the same proof instance must finish fresh effects and authenticated
frame replay for that exact consumer, call site, target and complete body.
Both selectors retain the existing conditional ABI and memory premises and
do not establish RAM installation identity. Synthetic boundaries are in
`tests/test_r6_nested_entry_alias_restoration.py` and
`tests/test_r6_scratch_prefix_kill.py`.

### Exact protected descriptor words

`--owner-runtime-profile protected-descriptor-word-v1` selects
`elf-symbol-thumb-protected-descriptor-word-v1`. The separate selector extends
the existing buffer states with exact aligned allocated-word pointer/scalar
values. Alias-addressed full-word loads can restore a pointer or static callback
target only from a surviving exact word. Actual verified SP changes translate
facts across nested calls; joins and all returns retain only identical facts.
Unknown-base writes clear word facts; overlapping partial writes cannot restore
them. Partial, unaligned, missing, expired and ambiguous pointer-word loads
refuse. Deallocation removes facts and allocation after deallocation refuses,
so recycled frame offsets cannot resurrect old values.

Every live callee-saved buffer alias must remain unwritten throughout the actual
callee graph, including nested calls. A push/pop restoration of that register is
conservatively outside this narrower identity proof. Callees are inspected even
when only word facts or such watched aliases cross the call. No ordinary ABI
summary supplies descriptor preservation. Register target facts still die at
calls. Contexts and reports bind word values, root frame, actual SP offset,
watched registers, aliases, typed literals, original ELF and existing fingerprints.
The limits are twelve dependency owners of at most 4096 bytes and 128 contexts;
existing profiles and their conditional ordinary-ABI behavior are unchanged.
Unknown block-write bases remain refused rather than granting an output bound.

`tests/test_protected_descriptor_word.py` uses natural original agbcc O2 source
and retained original ET_REL fixtures. Positive cases include nested read-only
calls and equal word values on both branches. Negatives cover changed callback
contexts, possible clobbers, unequal joins, unknown writes, partial/expired words,
frame reuse and unproved register preservation. No original game C or ROM body is
embedded in these tests.

### Watched switch preservation

`--owner-runtime-profile watched-switch-preservation-v1` is an explicit isolated
complete-owner profile, reported as `elf-symbol-thumb-watched-switch-preservation-v1`.
It extends protected descriptor-word replay only for a single call-free, read-only,
narrow Thumb switch callee already proved by the existing native guarded word-table
layout, complete CFG, stack/return verifier and complete byte partition. Every
finite case and default path is replayed by the existing bounded alias/word engine.
Caller-held watched aliases must be both unread and unwritten by that switch;
push/pop control words retain the native frame checks. This does not grant bounds
to implicit arguments or preservation from an ordinary ABI summary.

The profile retains exact word lifetimes, overlap invalidation, callback targets,
context budgets and source/ELF/ROM/map fingerprints. Reports include exact watched
contexts and hash identities for inspected switch tables, without extracted table
contents. It permits at most fourteen distinct inspected dependency owners of at most
4096 bytes each, and requires an actual watched switch context. Unknown transfers,
escaping targets, unknown writes, changed or ambiguous metadata, alias clobbers and
exhausted budgets remain refusals. All previous selectors keep their behavior.

Run `python -m unittest test_watched_switch_preservation -v` from `tests/` with the
fixed original compiler and ARM tools on PATH. The tests generate natural C and
retain original ET_REL objects and compiler assembly in their disk-backed fixture;
they contain no extracted game body or table.

Set `FFTA_WATCHED_SWITCH_TEST_ROM` to the approved ROM to run the one bounded
original-switch test; otherwise that test is explicitly skipped.

### Descriptor output stack origins

`--owner-runtime-profile descriptor-output-alias-v1` selects the isolated schema
`elf-symbol-thumb-descriptor-output-alias-v1`. It carries exact SP-derived aliases
and live allocated/saved-control words through inspected callee frames using the
existing buffer alias and protected descriptor-word engine. Frame metadata is part
of every effect state/join, and existing call contexts retain all words, targets,
origins and watched registers. Only exact aligned full-word stores/reloads restore
pointer provenance; partial, clobbered, expired and invalid-origin facts refuse.

For this selector, a complete closed CFG and byte partition precede actual-context
effects. A separate complete native frame/return check must pass before any
successful callee result is exported. Its structural-only call handling exports no
word or pointer identity; it cannot admit an owner without actual effect replay.
Failed effect prefixes can establish a precise next refusal while native ancestor
frame checks remain pending. Reports require actual callee stack-origin and pointer
word observations, and bind successful native frame replay counts as well as the
original ELF, source, ROM and mappings. The limits remain fourteen dependency
owners of at most 4096 bytes, 128 contexts and 4096 live stack bytes. All prior
selectors and defaults retain their behavior.

The selector does not add append/block-write semantics or infer an iteration count
or output capacity from a stack pointer. A known output base at an append store
still refuses those unproved effects. `tests/test_descriptor_output_alias.py` uses
natural fixed-O2 source with retained original ET_REL/assembly and tests unsafe
actual effects after structural inventory, a real final-native return refusal,
wrong origins, two contexts, partial/clobbered/control words and expired pointers.

### Single-word descriptor output stores

`--owner-runtime-profile descriptor-single-store-v1` selects the separate schema
`elf-symbol-thumb-descriptor-single-store-v1`. It extends descriptor output aliases
with exactly one low-register Thumb STMIA word and writeback. The existing native
STM recognizer validates the encoding, register list and complete aligned four-byte
frame bounds. The descriptor engine additionally requires a live allocated word,
tracks stored pointer/constant values, invalidates unknown overwritten values and
moves the exact base alias by four bytes. Base-in-list and multiple-register forms
refuse. Every context retains its full word, target, frame and alias facts; reports
also bind actual store observations and their before/after values.

Complete CFG/partition inspection precedes actual-context effects, and a complete
native frame/return check remains mandatory before any successful result escapes.
Its separate structural pass exports no memory identity and cannot admit an owner
without actual effect replay. The fourteen dependency owners, 4096-byte owner/live
stack limits and 128 contexts remain unchanged. Previous selectors retain their
behavior. A proved first word supplies no loop count or output capacity: differing
pointer offsets at joins, expired/clobbered origins and later out-of-frame accesses
still refuse. `tests/test_descriptor_single_store.py` uses natural fixed-O2 original
compiler output and tests those limits, exact unknown/pointer/constant word writes,
two contexts, unsupported lists and a successful store followed by a real native
return-proof failure.

### Exact descriptor alias alternatives

`--owner-runtime-profile descriptor-disjunctive-alias-v1` selects the separate
`elf-symbol-thumb-descriptor-disjunctive-alias-v1` schema. It extends single-word
descriptor stores with exact alias, constant, word and frame alternatives at joins.
Every reached alternative replays accesses, escapes, calls and returns; every exact
return alternative is expanded in its caller. Context, state, predecessor-edge and
return records are bound by the existing fresh source/ELF/ROM/map evidence. Complete
native frame/return checks remain mandatory. Reports require an actual unequal
alias join as well as the existing stack-origin, pointer-word and STMIA observations.

Each effects or native-frame replay permits at most 4096 exact states. Existing
owner, stack, dependency and context limits remain in force. Repeated exact states
close a fixed point; changing loop cursors must pass every real access bound or
refuse on the state/context limit. No trip count or termination fact is inferred.
Previous profiles retain their merge behavior and the acyclic profile retains its
DAG requirement. `tests/test_descriptor_disjunctive_alias.py` covers natural fixed-O2
ET_REL match/report/status replay, per-arm bounds and escapes, clobbered words,
saved slots, watched registers, final return proof, budgets and altered evidence.

### Menu icon row with a transient decoder output pointer

At `08053E4C`, `--owner-runtime-profile bounded-buffer-runtime-summaries-v1`
binds the original two calls selecting graphics 393 and 394, the unsigned
remainder by five, the named tile base and string table, and the fifth stack
argument. The original decoder reads two fixed streams from `083C83FC`.
Each produces exactly 128 bytes in the live frame. The decoder leaves the
buffer address in `03002BB8`. An append through that global after the frame
expires requires the output to have been reinitialized.

The modeled BIOS calls use a 64-halfword CpuSet copy and a word CpuFastSet
clear. The input contract requires readable text, aligned disjoint tile
storage of the necessary length, and a returning text renderer. Widths zero
and one wrap the clear count, and width two programs zero. The native tests
exercise these descriptors without assigning zero-length BIOS semantics.
A fifth argument of one reaches the text renderer for both icon cases.

The same selector covers the sibling at `08054314`. Its known caller at
`080539F0` passes row zero, a halfword entry and stack style five. The
getter at `08017B68` sign-extends the low row byte, adds the list position,
narrows the sum to a signed halfword and compares it to the signed list count
minus one. A negative sum returns zero. For a nonnegative sum and empty list
the upper clamp returns 65535. The original signed-remainder helper then
receives this zero-extended halfword and a divisor between 1 and 256, taken
from the byte height plus one. The doubled row offset wraps to 16 bits before
adding the base tile. The caller still supplies the physical allocation and
the name pointer within the common renderer contract.

### Complete ordinary owners with multiple guarded switches

The explicit owner selector `ordinary-multiple-switch-source-v1` compiles plausible
source with the fixed toolchain and binds the actual original relocatable ELF,
its typed linked ELF, both indexes, the full ROM and current runtime. It derives
two through eight guarded tables from every original local section relocation.
Unique table partitioning, guard predecessors, complete acyclic CFG, byte
partition and restoring frame checks are mandatory. Source admission and status
replay use the same original-ELF verifier and exact manifest.

The general admission path accepts genuine ordinary zero-addend direct calls
and local switch relocations. Arithmetic runtimes, indirect thunks, extra named data or function
words, local pointer materialization, local cycles and mixed runtime policies
are rejected. Ordinary callee effects remain conditional on the returning ABI;
this does not prove memory safety, physical separation, numeric equivalence or
termination. A data-only owner API cannot select this source profile.

The same selector covers the 306-byte menu query at `0804E224` with one
zero-addend data relocation to the 300-entry halfword table `08529EE4`. Its
eight outer dispatch slots and 21 inner slots account for all 31 local
relocations, including both table pointers. The original task getter returns
the payload at task + 24. Five known call sites pass the full word to a store,
and the sixth sign-extends its low halfword. On dispatch state 2 the caller
checks for a nonzero selection. The caller must supply a readable task and
the backing entries required by its menu type. Type 1 accepts the -1 sentinel;
types 3–6 using the word bank require a valid entry, and type 8 uses one-based
selections 1–300. Zero reads the preceding ROM halfword on type 8; 301 reads
the terminator. A nonzero check alone cannot establish these bounds.

At `08034E88`, the selector verifies the 364-byte menu callback registered
in slot 2 of the five-entry runner at `03002720`. The first guarded table has
one interposed state-pointer word. The second has the state pointer and the
numeric offset `0x4B9`. All 31 local table relocations, three external state
words and 19 ordinary calls must agree with the original object and ROM.
The callback reloads the state pointer for each of its three byte reads.
Each pointer must still address the requested field after the preceding call.

### Two incoming words with canonical integer calls

`--owner-runtime-profile canonical-integer-two-words-aligned-data-source-v1`
adds a separate, explicit transport for the same two incoming word contract
when the original assembler emits exactly one external two-byte Thumb NOP.
Both original and linked ELF must have the canonical four-byte section alignment,
an unchanged complete function, and no symbol or relocation owning the tail.
The tail remains outside the indexed function and byte comparison. Genuine
zero-addend named data identities and the existing CFG, frame, runtime and
incoming-read checks remain mandatory. This does not grant data accessibility,
contents, extent, or physical stack separation. The existing selectors retain
their previous alignment boundaries.

`--owner-runtime-profile canonical-integer-two-words-data-source-v1` is an explicit
source selector for a complete original relocatable function with compiler-emitted
canonical integer calls and zero-addend named data literals. The existing closed
frame proof requires actual direct reads of both incoming words at entry SP+0 and
SP+4; stores, a third incoming word, SP-address escape, or unbalanced frames fail.
The original and typed linked ELF roles, both indexes, full ROM body, producer
pins, source and headers remain authenticated. The default scalar and six-word
selectors retain their existing boundaries. Readable aligned incoming words and
ordinary returning callee ABI contracts are explicit premises; named object
points grant no contents, extents or physical memory permissions.

### Conditional counted scheduler loop

`--owner-runtime-profile conditional-scheduler-u16-counted-loop-v1` admits a
separate closed loop form: actual unsigned 16-bit count narrowing, zero counter,
initial unsigned bypass, exact increment and narrowing, and a strict unsigned
backedge. The counter and bound occupy distinct ABI-preserved low registers;
all body paths reach the update without modifying them. There is one scheduler
site and at most four ordinary targets/eight call sites in a finite body.
The complete prefix and suffix are call-free and the owner has no other cycle.
The rank proves at most 65,535 iterations conditional on instruction completion
and returning calls. It does not prove that any array has that capacity.

Every reached call still passes the full existing frame and pointer-provenance
checks. Ordinary calls reject all tracked local aliases and pointer words.
The scheduler site is inside the loop, so besides the R2 descriptor it admits
only copies of the descriptor address in R4-R7, as at the looped scheduler
sites of the live-alias counted-loop selector below.
The 28-byte descriptor contract is reapplied on every abstract incoming path;
allocation separation, physical access, protected-frame preservation and no
retained descriptor pointer remain explicit premises across iterations. No
callback effect, memory permission, actual count, or unconditional termination
claim follows. The other scheduler selectors are unchanged, and not all of
them refuse an owner loop: `conditional-scheduler-descriptor-calls-v1`,
`conditional-scheduler-descriptor-payload-calls-v1`,
`conditional-scheduler-descriptor-payload8-calls-v1`,
`conditional-scheduler-two-payload-calls-v1`,
`conditional-scheduler-entry-descriptor-calls-v1`,
`conditional-scheduler-indirect-manager-v1` and
`conditional-scheduler-manager-offset-v1` have no cycle guard, and their one
scheduler call keeps the rule for a call outside a loop even inside one. Under
`conditional-scheduler-two-payload-calls-v1` that rule admits and records a
preserved-register alias to any private word; under the other six it admits
and records one to any private word or saved-register word.

### Sequential live-alias scheduler compositions with counted loops

`--owner-runtime-profile conditional-scheduler-sequential-live-alias-counted-loops-v1`
composes the three-per-path phase rule (at most four scheduler sites, at most
three invocations on any path outside loops, ordinary calls after a scheduler
return), the live private-local alias rule for ordinary calls exactly as in
`conditional-scheduler-live-local-alias-calls-v1`, and the unchanged 28-byte
descriptor contract at every scheduler call; a scheduler site inside a loop
admits no local alias besides the R2 descriptor and copies of its address in
R4-R7. At most 24 ordinary targets leave dependency room for live-alias nested
callees; the owner has at most 256 instructions. It additionally admits CFG cycles,
but only as narrowed counted loops; an owner without cycles is admitted too.

A loop is one strongly connected component with a single entry (its header),
one conditional backward edge into the header and no other cycle. The back
edge closes a straight tail whose instructions each have a sole predecessor:
`adds rT, rC, #1`, `lsls rT, rT, #S`, `lsrs rC, rT, #S` with S = 24 (u8) or
16 (u16), then either a fresh zero-extending `ldrb`/`ldrh` of rL no wider than
the counter, `cmp rC, rL`, `bcc header`, or `cmp rC, #imm` with `bcc` (imm at
most the counter range) or `bls` (imm at most range minus one). rC is R4-R7
and no other instruction of the component writes it. Taking the back edge
therefore implies rC <= 2**W - 2, the next narrowed successor is rC + 1 without
wrap, and the header is entered at most 2**W times per execution, for any
incoming counter value. The bound depends on R4-R7 surviving each call (the
returning ARM ABI premise). A loop with k scheduler sites records at most
k * 2**W invocations (a looped site runs at most once per iteration); each
invocation is passed the same descriptor frame and reapplies every per-invocation premise,
including that no earlier invocation or callback retains the reused descriptor
or any local pointer. The owner may store to the descriptor between
invocations; those stores are checked by the frame and alias replay like any
other store through a local alias. Actual counts, capacities, callee effects and
termination remain unproved.

A copy of the descriptor address in R4-R7 is the one alias besides R2 that a
looped scheduler site admits. Its frame offset must equal R2's at the call, on
every incoming path, and it is recorded in the site's aliases. The invocation
is already handed that address in R2, so the copy names no storage the
scheduler or its callback could not already reach under the descriptor
premise; that it still holds the address after the call is the returning ARM
ABI premise the loop counter already depends on. A different object, an
interior address of the descriptor, R8-R11 and any caller-clobbered register
other than R2 stay refused at a looped site. This is the shape agbcc emits when
a loop stores halfword fields of the descriptor (Thumb has no SP-relative
`strh`) and keeps the base register live across the call.

### Wide three-per-path live-alias scheduler phases

`--owner-runtime-profile conditional-scheduler-three-per-path-live-alias-v1`
applies every rule of
`conditional-scheduler-sequential-live-alias-counted-loops-v1` (per-path
scheduler bound of three outside counted loops, counted-loop shape, live-alias
contract for ordinary calls, unchanged 28-byte descriptor contract, no alias
besides R2 and R4-R7 copies of its address at a looped scheduler call) under
wider cost bounds: at most eight
scheduler sites in total, 32 ordinary targets, 48 call sites and 512 owner
instructions. None of these bounds carries a proof obligation: the per-path
bound still limits how often the scheduler runs, every scheduler site is checked
against the descriptor contract on its own, the CFG checks are linear, and each
call site adds one per-call check that keeps its own replay or walk budget.
The call-site bound was raised from 40 to 48 in the same change as that of
`conditional-scheduler-three-per-path-calls-v1` (see "Conditional local-buffer
interfaces"), and it bounds cost in the same way.

It adds two refinements to the live-alias rule for ordinary calls, and only for
this selector:

* An alias in R0-R3 or R12 is dead at callee entry when the complete callee CFG,
  decoded as ARMv4T Thumb, overwrites that register on every path before any
  instruction reads it, before any call or software interrupt and before any
  return (least fixpoint, so any cycle reached before the overwrite keeps it
  live; a callee without a closed CFG overwrites nothing). A dead alias is not an
  argument: the callee is not replayed for it and it does not lower the replay
  bound. It is recorded as `dead_at_entry_aliases`.
* A passed alias in R0-R3 or R12 that the callee returns is handed back to
  the caller only when it is definite: the callee is a closed leaf (no call, no
  software interrupt) that never writes that register, so every return holds
  the passed value. The caller keeps tracking it as a local alias, as the
  ordinary buffer verifier does. Any later read, store, spill, call argument or
  scheduler use of it is checked like any other alias, so a stale returned alias
  reaching a scheduler call is refused. It is recorded as `returned_aliases`.
  Any other returned alias is still refused.

Callee effects, nested execution and termination remain unproved, as for the
other live-alias selectors.

### Scheduler descriptor calls as per-site summaries

`--owner-runtime-profile conditional-scheduler-call-site-summaries-v1` applies
the 28-byte descriptor contract at each scheduler call on its own and puts no
bound on the shape of the caller: any number of scheduler sites, ordinary calls
before and after them, and CFG cycles. The other `conditional-scheduler-*`
selectors bound the whole caller (one scheduler call, at most N sites or
targets, acyclic, no call after a scheduler return); those bounds limit the
cost of their whole-owner proofs and are not part of the frame argument. Here
the complete owner is replayed by the named-data buffer walk: joins, saved
slots, returns, loops and every other call keep the unchanged buffer rules. A
call that receives a local pointer, in a register or as a pointer-bearing
frame word, is inspected as a bounded buffer callee; once such a word is in the
frame every later call receives it. A call that receives none uses the
returning ABI summary. Only a direct call from the owner to one of three
pinned entries is summarised: `func_08005B6C` and `func_08121B8C` (callback R0,
descriptor R2, parent R3) and `func_08005954` called directly (manager R0,
callback R1, descriptor R3, parent in the outgoing word at SP). A pinned entry
reached inside an inspected callee is not summarised: if it receives a local
pointer it is walked like any callee and refused at the callback thunk,
otherwise it takes the returning ABI summary.

At each site, from the walk's state there:

* the descriptor register is the only alias in R0-R3, R12 and LR;
* the descriptor is word aligned and its 28 bytes are allocated local words;
* at a direct `func_08005954` site the outgoing word at SP is an allocated local
  word below the descriptor and holds no tracked local pointer (the callee reads
  it as the parent and may overwrite it). Every definition of R0 that reaches
  the site is a load chain rooted at an owner literal word: a zero-offset word
  load, then at most one word load at an aligned field offset 0-124, through
  exact register copies and joins. These are the chain shapes of the four
  direct-entry selectors. Every chain literal must have one typed zero-addend
  named data binding, and every chain is recorded;
* a pointer-bearing word inside the descriptor is admitted only at
  descriptor+4 or descriptor+8 and must address an allocated local word outside
  the descriptor. It is recorded with an explicit extent: from its target to
  the end of that run of allocated local words, or to the descriptor if that
  comes first (an upper bound, not a type size). The extent must hold no
  pointer-bearing word and, at a direct `func_08005954` site, not the outgoing
  word. Pointer-bearing words elsewhere in the frame are recorded and keep
  their facts; no pinned body reads them;
* preserved-register aliases are recorded. At a site inside a CFG cycle only
  R4-R7 copies of the descriptor address are admitted, and no pointer-bearing
  word, as for the looped sites of the counted-loop selectors;
* every definition of the callback register that reaches the site is a
  PC-relative load of an owner literal word, directly or through exact register
  copies in R0-R12 (`adds rd,rs,#0`, `movs rd,rs`, `mov rd,rs`), and every such
  word must be a typed function binding. A callback loaded from a table or
  memory, passed in, or clobbered by a call is refused;
* the call hands back no alias, and the walk clobbers R0-R3, R12 and LR as at
  any call.

Both register searches walk back over the complete owner CFG. An interrupt or
a call that is not a validated `bl` refuses any value, and a validated call
refuses a value in R0-R3, R12 or LR; a value in R4-R11 held across a validated
call rests on the returning ABI premise, as every preserved-register fact does.

The report lists every site (entry, callback literals, manager chains,
descriptor offset, payload words and extents, other pointer words, aliases,
whether it is in a cycle), the pinned entry bodies and canonical thunks, and
the descriptor premises of the other scheduler selectors, stated per
invocation: compatible returning calls with exact SP and protected words, no
retained or returned local pointer, allocator separation and callback frame
noninterference, the copied R1 descriptor and the original R9 exposed to the
callback, a valid parent, readable chain words and a valid manager at the end
of the recorded chain, and payload reads only through the payload word, within
its recorded extent and before the call returns. Callback effects, nonescape,
manager memory access and termination are not proved.

#### Version 2: forwarded callee stack arguments

`--owner-runtime-profile conditional-scheduler-call-site-summaries-v2` is v1
with the forwarded callee stack arguments of `named-data-buffer-stack-index-v2`
(see "Version 2: forwarded callee stack arguments and sign-extended indices"
above). The coordinate wrappers `func_080DBD78`, `func_080DBDA0` and
`func_080DBDC8` pass the owner's local `s16` outputs on to their own callee as
stack arguments (`str r2,[sp]; bl func_0801C984`), which v1 refuses
("unsupported buffer pointer use or escape"). Under v2 every buffer callee the
walk inspects applies the same rule as stack-index v2, with the same code in
`match.BufferCallProof`. A pointer into the owner's frame may be stored into an
aligned word of the callee's own frame, only in a callee whose every SP use is
`push`, `pop`, `add/sub sp,#imm` or an immediate `[sp,#imm]` access. The next
callee is walked with that word as an incoming stack argument, so every access
through it is still bounded against the owner's frame. A released word is
tracked until it is written, walked callees inherit it, and the calls trusted
while it lies below SP are recorded. A call an inspected callee makes with its
own frame keeps v1's buffer rules, with no forwarding: a slot holding the
callee's own frame would not be in the owner's terms.

The owner rule is also the same. The words a walked root call's callee
released are recorded and removed from the call's result. On every owner CFG
path after that call the selector refuses `sub sp,#imm` (the core walk already
refuses `add sp,Rm` and `mov sp,Rm`). It also refuses every call the walk
inspects there: one that receives a stack pointer in R0-R3, R12 or LR, or while
a frame word holds one, and every scheduler site, whose summary says nothing
about the word. Every other later call is trusted under the forwarded stack argument
premise of stack-index v2, recorded in the evidence
(`forwarded_stack_arguments`: slots, released words, trusted owner and callee
calls, `premise`, `premise_proved: false`) and as the same report line. This
walk never replays loops, so forwarding and replay never meet. v2 requires at
least one forwarded slot, so a function v1 admits stays v1's, and a v2 report
relabelled as v1 fails replay.

### Conditional coordinate outputs before a scheduler call

`--owner-runtime-profile conditional-scheduler-projected-outputs-v1` composes
four complete indexed helpers before one scheduler call: ordered object-byte
reads and two halfword outputs, a read-only indexed table lookup, three world
coordinate outputs, and two screen coordinate outputs. Complete helper bytes,
CFGs, named identities, local frames and returned pointer origins are checked.
A separate scalar-immediate-add opt-in accepts only an already scalar origin;
existing three-output policies retain their default instruction boundary.

The caller must have the exact bounded private layout and straight-line call
order. A stale R2 pointer survives the first helper until the actual table
helper overwrites it before observation. Both outgoing pointer words remain
tracked through the screen helper and scheduler; they are never erased as
unused arguments. Every helper output is checked against its private halfword
bound and the protected saved words.

Physical readability, initialized named halfwords, table access, allocator
separation, scheduler/callback frame preservation and nonretention remain
explicit conditional premises. In particular, the scheduler and callback may
access caller storage only through the bounded descriptor, not through the
recorded outgoing pointer words or preserved-register aliases. The report does
not prove callback effects, physical nonaliasing or unconditional termination.

### Indirect scheduler manager field

The explicit `conditional-scheduler-indirect-manager-v1` owner profile accepts one
direct call to the pinned `08005954` entry when R0 is reached by a typed named
literal followed by exactly two zero-offset word loads. It retains the 28-byte
word-aligned descriptor, separate outgoing parent word, protected frame and
nonretention checks. Both pointer-storage words must be readable, aligned and
separate from caller stack storage; the final manager must satisfy the existing
scheduler contract. Those are explicit conditions, not inferred memory facts.
The existing scheduler-entry selector and default policies are unchanged.

The separate `conditional-scheduler-manager-offset-v1` profile follows the
actual low-register definitions through a finite straight-line load chain.
Its first pointer dereference has offset zero; its final word load can use
an aligned Thumb immediate field offset from 0 through 124 bytes. The report
records both load sites, their registers and the field offset. Branch joins,
intervening calls, overwritten provenance, indexed loads, other access widths
and additional dereferences are rejected. The literal must have one exact
typed zero-addend data binding. Existing descriptor and frame checks still
apply. Readability, address arithmetic without wraparound, storage separation,
the final manager contract and callback effects remain explicit conditions;
intervening writes do not imply that memory values remain unchanged.


The separate `conditional-scheduler-manager-paths-v1` profile authenticates every
syntactic entry-to-call path into one pinned `08005954` call. Each path must
establish R0 from a low-register PC-relative literal, a zero-offset word load,
and an aligned immediate field word load at offset 0 through 124. First reaching
register definitions are checked; paths may share loads but may not contain a
cycle, missing entry origin, intervening call, unsupported load or overwritten
provenance. Traversal is bounded to 4,096 paths, 4,096 instructions per path and
65,536 traversal steps. Every distinct chain is recorded and every literal word
requires an authenticated typed zero-addend data binding. The existing outgoing
parent, aligned 28-byte descriptor, frame and scheduler dependency checks apply.
Readability, separation, arithmetic without wraparound, valid manager, ABI and
callback effects remain explicit premises; no equality of loaded values between
paths follows. Prior straight-line selectors retain their existing boundaries.


The explicit
`--owner-runtime-profile bounded-buffer-bios-bg-affine-set-transparent-leaf-scratch-v1`
composition can continue an R2/R3 nonobservation check across an exact ordinary
call only when the independently authenticated complete callee is a bounded,
acyclic, noncalling Thumb leaf that never reads or writes those registers.
The registers remain live after the call; every later consumer path must still
reach a genuine overwrite or normal return without observing them. Its closed
effect table adds only register-offset LDRSH to the existing restricted leaf
effects. Selected-register writes, nested calls, unknown effects and incoming
flag dependence remain refused. This is conditional on the ordinary returning
ABI and the existing local BgAffineSet contract; it does not prove physical
readability, initialization or termination. The distinct source-replayed report
requires actual transparent-call observations and binds caller/callee bytes,
partitions, exact call sites, input snapshots, all producers, runtime and selected
toolchain binaries. Earlier selectors retain their existing refusal boundaries.

### Bounded odd signed remainder

`--signed-runtime-profile signed-remainder-u16-quarter-odd-v1` accepts one compiler-emitted
`__modsi3` in a complete scalar Thumb caller. It replays the canonical integer source
verifier, including typed original ELF relocations, both runtime bodies, caller frame and
ordinary returning-call ABI premises. The dividend must come from `ASR #16`. The divisor
must come from a zero-extending halfword load, `LSR #2`, `LSL #1` and `ADD #1` on a
single reaching-definition path. The doubled value crosses one ordinary BL in an
ABI-preserved register. Merges in those paths, clobbers, cycles and alternative compiler
or addressed runtime identities fail.

For all 65,536 halfword inputs, the divisor is odd and lies in 1 through 32,767.
The signed dividend lies in −32,768 through 32,767. This rules out division by zero
and signed division overflow. The report records the defining instructions, preserved
register and intervening call. Its acceptance reruns the fixed compiler and both proofs.


### Weighted effect descriptor callback

`--signed-runtime-profile conditional-four-choice-effect-v1` recovers slot 30 at
`081323D0`. The original ELF binds the signed remainder, the R1 call veneer, and
the descriptor table. The picker writes one signed halfword in the caller's
four-byte local. A roll modulo 101 selects one of four ROM records. The caller
uses a second roll modulo 1001 and dispatches a successful choice through the
record's actual Thumb callback.

The report records the picker and scorer stack arguments, the four descriptor
words, the restoring callback bodies, and their leaf callees. Ordinary scorer
calls retain the existing returning ABI premise. The game objects and RNG state
must be accessible and separate from private stack storage. Slot 29 has a
different picker with an additional fallback and remains outside this selector.

### Stat-drain divisor switch

`--signed-runtime-profile stat-drain-divisor-switch-v1` verifies the 514-byte
function at `08128C3C`. The original ELF has one named divisor-table relocation,
eight local switch relocations and thirteen Thumb calls. The assembler's two
alignment bytes follow the end of the function symbol.

The owner indexes the ROM table at `083A8260` with the low three bits of key
byte 2. Its eight divisors are 10, 5, 2, 1, 3, 5, 10 and 20. Six cases call
the stat getter and use unsigned division. The seventh divides ten by the
selected byte using signed division. The complete getter and its read-only
lookup preserve the divisor in R4 on every return. The lookup can follow a
record redirect loop. The report binds the original ELF, linked bytes,
complete DIV/UDIV implementation and both indexes on each replay.

Set `FFTA_STAT_DRAIN_ROOT` to a recovered USA game tree to run
`tests/test_stat_drain_profile.py`. The CPU test executes the original getter
and both division helpers for all 256 key bytes across seven cases and the
default path. It checks the return value, unit writes and preserved registers.

### Active-entry removal shuffle

`--signed-runtime-profile active-entry-shuffle-v1` verifies the 160-byte routine
at `08128E40`. It scans the 20 halfwords at `02001F3C` and appends the indices
of nonzero entries to a 20-byte local. An empty table returns immediately.
For every nonempty prefix, four shuffle passes use the original 15-bit RNG
and signed remainder with the initialized length as divisor. Each exchange
reads and writes two bytes within that prefix. The routine clears the first
`min(requested, length)` selected table entries, then compacts the table.
A zero removal request still shuffles and compacts a nonempty table.

The proof binds all four compiler call relocations, the state-base relocation,
both table helpers and the complete signed remainder implementation. Its private
stack premise keeps the live prefix separate from the table and RNG seed.
Set `FFTA_ACTIVE_SHUFFLE_ROOT` to a recovered USA game tree to run
`tests/test_active_entry_shuffle.py`. Its CPU test compares the original local
accesses, table contents, RNG state and register restoration for every active
length from zero to twenty.

### Active-template selection

`--signed-runtime-profile active-template-selection-v1` verifies the 228-byte
routine at `08128EE0`. It collects physical indices of templates with a nonzero
packed name into a 20-byte local. An empty collection returns the fixed text
pointer from slot 744. For a nonempty collection, mode 2 uses the 15-bit RNG
and signed remainder to select an initialized local byte. Mode 3 selects the
last maximum appearance byte. Other modes select the last minimum at or below
99. When every active appearance exceeds 99, the original clears physical
slot zero, which can be inactive.

The clear helper writes fifteen bytes in the selected 16-byte template and
preserves byte 4. The original lookup then uses the selected physical slot
to fetch the return value. All twenty reachable unit IDs have zero redirect
bytes in the USA records. The verifier checks those rows and their text pointers,
the complete nested lookup, and the original relocations including the state
base plus the appearance-field displacement. The CPU test compares stack reads,
all clear writes, RNG effects and the returned pointer using the original callees.
Set `FFTA_ACTIVE_SELECTION_ROOT` to the recovered game tree to run
`tests/test_active_entry_selection.py`.

For the USA effect-or-delay starters at `080DCFE4` and `080DD09C`, the
opt-in `conditional-scheduler-descriptor-payload-calls-v1` selector keeps the
two stack layouts distinct at their common BL. It authenticates the
synchronous zero-phase callback for each and the installed 20-byte
copy from the effect record. The record must be readable and separate
from the fresh task. Allocator success, valid independent manager
storage and the IWRAM installation remain explicit premises.
Each starter has one reviewed entry in `effect_or_delay_task.OWNERS`: its exact
body, frame, callback literals, store sites and descriptor fragments. The entry
of `080DD09C` also lists the three conditional stores that replace a default
parameter byte (+5, +6 and +7), and R6, which still holds the parameter
block's address at the effect call. The scheduler wrapper overwrites R6 before
it reads it. The report states both. Set `FFTA_EFFECT_OR_DELAY_ROOT` to a game
tree to run the original-code regressions in `tests/test_effect_or_delay_task.py`.
The tree must hold both reports as this kit writes them: one written by an older
kit fails the replay check.

The USA starter at `080D3508` uses `--owner-runtime-profile conditional-effect-registry-scheduler-v1`.
Its two eight-byte registries hold 341 and 20 entries. The owner passes the
callback and size from the same entry to the direct scheduler. ID `0x159`
overrides both, selecting the 40-byte `080E2398` callback and reading primary
metadata using the full third argument. The selector checks both ROM tables,
all 240 distinct non-null callback entry addresses in both function indexes,
the two query routines and their dependencies, and the scheduler's descriptor
and phase-zero dispatch. The normal per-site frame, manager and parent checks
apply. Returning execution requires ID 1 through `0x169` except the empty
dispatch row `0xDB`; special metadata indices range from 1 through 341,
including `0xDB`. The caller supplies the needed readable object references.
The other extended cases leave request halfwords at +22 and +24 uninitialized.
Callback-specific effects and enforcement of these domains by callers remain
premises.

The USA scene renderer at `0809A48C` uses the
`bounded-buffer-conditional-thunks-root-return-scratch-v1` owner profile.
It renders two 16-byte sprite slots, then conditionally visits a list with
an eight-byte local callback descriptor. The verifier checks the four frame
records, the installer and copied IWRAM routines, the activation and expiry
paths, the list iterator and its adapter. An empty list leaves the descriptor
address in discarded R2 until the restored root returns. Active slots require
live sprites and frame indices zero through three. The copied code must remain
installed, and external objects must remain separate from the private frames.
Set `FFTA_SCENE_SPRITE_ROOT` to the game tree for the original-code regressions
in `tests/test_scene_sprite_visitor.py`.

The USA combat action dispatcher selects `08132208` from row 26 of its
12-byte records. Under `bounded-buffer-discarded-return-scratch-v1`, the
coordinate query at `08098E7C` initializes two caller bytes on success.
Its actor-flag failure can leave the address of a released local in R2.
The native proof follows R2 and R3 through the action and original dispatcher
until both are overwritten. It verifies the collector's 13-pointer local
array under the scene contract of at most 13 live list nodes. Actor, scene
and tile data must be initialized, valid for the original accesses, and
separate from active frames. Set `FFTA_ACTION_COORDINATE_ROOT` to the game
tree to run `tests/test_action_coordinate_query.py` against the original ROM
and both coordinate-query callers' match reports.

The USA menu initializer at `0804C8C4` uses the slot-zero routine copied into
IWRAM at boot to clear its 916-byte ring. The
`addressed-native-menu-ring-initializer-v1` selector checks the original
allocation, call through R2, two BIOS halfword fills and three typed handlers
installed in a five-slot runner. The ring holds 32 request records of 28 bytes.
The contract requires the original installed code, a successful aligned
allocation, separate live buffers and private stack, ordinary BIOS behavior,
and exclusive ownership during initialization. Set `FFTA_MENU_RING_ROOT` to
the game tree to run the original boot, dispatch and cleanup tests in
`tests/test_menu_ring_initializer.py`.

### Sprite nodes, actor shadows, and item lists

The sprite node at `080216F8` calls the renderer that builds an OAM affine
matrix. The verifier follows the BIOS write into the renderer's frame and
checks the scratch register through the outer return. The actor visitor at
`08097F04` uses the scene's occupant search and the installed shadow update.
Run their original-ROM tests with `FFTA_SPRITE_NODE_ROOT` and
`FFTA_ACTOR_SHADOW_ROOT` set to the game tree.

The shop routine at `0806ED30` builds a six-byte category list. Its test
checks all 256 selectors against the regular, supplemental and fallback
tables. The inventory routine at `0808CBDC` filters 375 item IDs across
six tabs. The largest tab admits 252 rows. The
`conditional-inventory-item-list-v1` selector verifies that both local
arrays and the destination pane can hold the result. Set
`FFTA_SHOP_CATEGORY_ROOT` and `FFTA_ITEM_LIST_ROOT` to the game tree to
run the corresponding tests.

### Menu item tile row

The USA menu callers at `0806AF7C` and `0806CFF8` use `080702E8` to draw
an item row. Its `named-data-buffer-v1` proof checks all 522 icon streams
against the decoder's 128-byte destination and follows both callers through
the original decoder. Callers must supply an item ID below 376. The decoder
cursor must be reset before it is used again after the row returns.
Set `FFTA_ITEM_TILE_ROW_ROOT` to the game tree to run
`tests/test_menu_item_tile_row.py`.

### Scene teardown, scroll waves, and unit rows

The scene teardown at `08096CB8` clears two buffers and releases scene
entries. The proof checks the clear sizes (0x4400 and 0x3900 bytes) against
the allocations in scene setup. The original-code tests exercise every
supported list length from zero to 13 with `FFTA_SCENE_TEARDOWN_ROOT`
set to the game tree.

The scroll-wave task at `080D8E00` renders up to four channels into a
160-halfword buffer. Its proof follows the constructor and its eleven direct
call sites. One caller derives its starting index from mutable background
layers. The report records that runtime bound alongside the table accesses
that require it. Set `FFTA_SCROLL_WAVE_ROOT` to exercise the original task.

The unit menu row at `08057CDC` uses a separate 44-entry graphic archive.
Every stream expands to 256 bytes. Graphic IDs zero and one skip decoding,
and the original still copies the local buffer. The report records the
valid-input condition. Set `FFTA_UNIT_TILE_ROW_ROOT` to run the row tests.

The sprite selector at `08021854` filters the original tree and exports its
tile numbers. The proof follows the allocator, filter callback, installed
clearer and all three incoming calls. Set `FFTA_SPRITE_SELECTION_ROOT`
to run the original heap and tree tests.

The item-quantity row at `0805C220` draws one of fourteen item icons. Its
test follows the original row and callers for both font modes and checks
all fourteen icon streams. The clear count depends on the rendered width.
The report preserves the zero and wrapped counts possible with a fixed-width
font. Set `FFTA_ITEM_QUANTITY_ROW_ROOT` to run the item-quantity tests.

### Title menu selection

The title task calls `08136A10` during phase seven to update the selections
and draw the labels and cursor. The runtime-summary proof follows both
unsigned arithmetic routines and checks that each local style byte is
initialized before use. Its two indexed writes require the corresponding
menu selection to be in the range zero through two. Both bounds are recorded
in the game tree. Set `FFTA_TITLE_MENU_ROOT` to run the original-ROM tests
in `tests/test_title_menu_style.py`.
