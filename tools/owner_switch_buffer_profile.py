"""A guarded jump table in the owner of the default typed-data buffer walk.

An owner with typed object literals that passes a local buffer to a callee is
proved on the default path by `data_buffer_profile.prove`, which runs the plain
stack-argument `BufferCallProof`; an owner switch with no typed object is taken
the same way under `OWNER_SWITCH_UNTYPED`, where the proof's coverage check
still types every reached RAM or ROM address word.  When the owner itself dispatched through an
agbcc jump table, that proof never ran: the link had switch relocations, so
`match.py` sent the owner to the switch profiles, whose walk carries no buffer
proof and refuses at the first stack alias that reaches a call (`stack aliases
cannot cross calls in caller-clobbered registers`, or `unsupported stack-alias
use or escape` for an outgoing stack argument).  When that walk refuses a plain
switch-data owner for any reason, `match.py` now runs the typed-data proof; if
it refuses too, both messages are reported.  The switch profiles were
introduced as closed evidence that no buffer proof could join ("switch evidence
cannot combine frame or buffer proof profiles"): a buffer report had no record
of a switch, and its replay no way to recover the switch edges.

This module supplies that record; the walk itself is unchanged.  It already
treats an authenticated switch as one multi-way branch, following every table
target with the same abstract state (aliases, stack, pointer slots and return
provenance), keeps the table and its pointer out of the executed bytes, and
refuses runtime call thunks beside a switch.  `OwnerSwitch` authenticates the
switch from the ROM bytes with the primitives `GuardedSwitchBufferProof.inspect`
uses for a callee (named_data_buffer_profile, reused for callees by
switch_callee_profile):

1. the proof is the default path's plain stack-argument `BufferCallProof`
   (the instance with jump-table callee summaries), or its function-literal
   twin for a relinked owner (owner_switch_literal_profile), bound to one owner only
   (`owner switch requires the default plain stack-argument buffer proof`);
2. `analyze.refine_function` finds exactly one word switch, with no interposed
   scalar words (`owner switch requires one guarded table without scalar words`),
   unless the words are the dispatch's own literal pool placed by
   `interposed_pool_switch` (each reserved as data, read by a reached PC load and
   bound by the typed-data proof as an ordinary literal; the report line says so);
3. `owner_graph_profile.graph` closes the owner CFG with no local BL control
   (`owner switch excludes local BL control`), apart from the switch's own far
   default arm: agbcc's `bls dispatch; bl default` guard, a same-owner BL the
   layout already recognizes.  The walk takes it as a jump that loses LR (no
   call ABI, no continuation), so every later return must still come from the
   saved entry LR; the report line states the arm (FAR_DEFAULT).  When the
   default block is the owner's shared tail, agbcc reaches it with a far BL
   from elsewhere in the owner too (a `return 1` beyond a narrow branch's
   reach, from a case or from before the switch).  Every same-owner BL to that
   target, wherever it sits, is walked the same way when every same-owner BL
   targets the guard arm's own target and the guard's BL is one of them
   (SHARED_FAR_DEFAULT); a far BL to any other block still refuses;
4. the linked object's switch relocations and direct calls are exactly those the
   ROM bytes give (`owner switch differs from its linked relocations`);
5. the walk re-derives the layout from those table words (`match.switch_layout`:
   the canonical unsigned guard, a bound covering the table, forward in-span
   cases) and refuses any path into the guard or the dispatch that bypasses the
   comparison (`switch selector bound is bypassed by an unverified predecessor
   edge`);
6. the walk's verified instructions are exactly the owner graph's
   (`owner switch walk differs from the complete owner graph`).

At the owner's own normal returns, an address inside its expired frame left in
R2 or R3 is dropped and recorded (OWNER_EXIT_SCRATCH), under the
`thumb-discarded-exit-scratch-v1` premise the kit already states at other
roots: R2/R3 carry no results under the agbcc Thumb ABI, so the owner's caller
never reads them (a premise about the callers, not checked; every record and
line states it).  R0/R1, every callee return and every other alias keep the
escape refusal (`local stack pointer escapes through a return register`), and
so does a walk that kept any join apart (split_join_profile), on any register:
its split states can reach one return with different R2/R3 offsets (directly,
or copied from a split R12, which the return check exempts), and the record
names one offset per return.  It binds only the plain proof's owner with its
authenticated far default arms and table, whose returns end the walk; the
stack-index leaf keeps its own binding.  The hook is exit_scratch_aliases,
which match.py calls at every stack-argument return.

A walk refused over a variable index into a local array is run once more with the
default stack-index retry (OWNER_SWITCH_INDEX; default_stack_index_profile), as an
owner without a table is.  Its analysis follows the authenticated dispatches and
far jumps, and the exit scratch binding is the same.

The walk runs without incoming narrow reads.  The table pointer counts as the
switch's word, not an untyped literal, when the dispatch's load is its only PC
load; as in the switch profiles (#139), what the cases do with the table base or
the case address left in registers after the dispatch is not checked (both are
ROM code addresses, never stack aliases), and the report line says so.  The
record (layout, transfer, successors, table hash) is bound into the buffer
fingerprint and stated in one `* buffer owner switch:` line; the data-buffer
replay relinks the source and recomputes both.
"""
import hashlib
import json

POLICY = 'guarded-switch-owner-v1'
LINE = '* buffer owner switch'
# Stated in each report line: what the typed-literal coverage checks of the table pointer.
POINTER_RULE = 'table pointer: only PC load is the dispatch, case uses of the table registers unchecked'
# The switch's own far default arm (a same-owner BL in the guard), taken as a jump that loses LR.
FAR_DEFAULT_NAME = 'guarded-switch-far-default-v1'
FAR_DEFAULT_RULE = ('far default arm ({name}): same-owner BL at 0x{site:08X} to 0x{target:08X} taken as a jump '
                    'that loses LR; every return re-proved from the saved entry LR')


class FarDefault:
    """The far-default arm's single switch; False restores `owner switch excludes local BL control`."""
    enabled = True


FAR_DEFAULT = FarDefault()
# Further same-owner BLs to the far default arm's own target (the owner's shared tail).
SHARED_FAR_DEFAULT_NAME = 'guarded-switch-shared-far-default-v1'
SHARED_FAR_DEFAULT_RULE = ('shared far default ({name}): same-owner BLs at {sites} to 0x{target:08X}, the guard '
                           'arm\'s own target, each taken as a jump that loses LR; every return re-proved from '
                           'the saved entry LR')


class SharedFarDefault:
    """Further same-owner BLs to the far default's target; False keeps the guard's arm only."""
    enabled = True


SHARED_FAR_DEFAULT = SharedFarDefault()
# R2/R3 own-frame addresses at the plain owner's normal returns.
EXIT_SCRATCH_LINE = '* buffer owner switch exit scratch'


class OwnerExitScratch:
    """The plain owner's R2/R3 return projection; False restores the escape refusal."""
    enabled = True


OWNER_EXIT_SCRATCH = OwnerExitScratch()


class OwnerSwitchUntyped:
    """An owner switch with no typed object: its retry and data-buffer proof (data_buffer_profile.UNTYPED_SUMMARIES).
    False restores `data-buffer evidence requires typed named object relocations` and the buffer-free walk's
    refusal for such an owner."""
    enabled = True


OWNER_SWITCH_UNTYPED = OwnerSwitchUntyped()


class OwnerSwitchIndex:
    """The default stack-index retry of an owner switch walk (data_buffer_profile.prove).  False keeps the walk's
    refusal of a variable index into a local array."""
    enabled = True


OWNER_SWITCH_INDEX = OwnerSwitchIndex()
# The plain switch-data manifests (typed objects, or none under OWNER_SWITCH_UNTYPED); every other switch
# policy keeps its own walk and refusal.
PLAIN_FIELDS = frozenset(('calls', 'switch', 'data', 'data_policy'))


# Several guarded tables in one plain owner, each authenticated as the single table is.
TABLES_NAME = 'guarded-switch-owner-tables-v1'
TABLES_POINTER_RULE = ('table pointers: each one\'s only PC load is its own dispatch, case uses of the table '
                       'registers unchecked')
MAX_TABLES = 8


class Tables:
    """The several-table owner; False restores `owner switch requires one guarded table without scalar words`."""
    enabled = True


TABLES = Tables()


def require(condition, message):
    if not condition:
        raise ValueError(message)


# agbcc's far jumps beside the owner switch: the far-jump rule (far_jump_profile) on the owner's own walk.
FAR_JUMPS_RULE = ('far jumps ({schema}): {count}, each the canonical pair to an instruction of the owner graph '
                  'that is no symbol start, walked by that rule')


class FarJumps:
    """Same-owner BLs of the owner switch as far jumps; False restores `owner switch excludes local BL control`."""
    enabled = True


FAR_JUMPS = FarJumps()


def far_jumps(instructions, address, end, branches, calls, starts):
    """{site: target} of the owner graph's same-owner BLs once each is a far-jump candidate.

    branches are owner_graph_profile.graph's same-owner BL edges, instructions its decoded code
    ranges (a table, pool or pointer word is never one).  Each site must be far_jump.target's
    canonical pair with no call binding; each target an instruction of the owner graph and no mapped
    symbol start.  The walk takes them through the far-jump rule's own branch, which marks them and proves LR
    dead.
    """
    import far_jump_profile as far_jump
    require(FAR_JUMPS.enabled and far_jump.POLICY.enabled and branches, 'owner switch excludes local BL control')
    jumps = {}
    for site, destination in sorted(branches.items()):
        instruction = instructions.get(site)
        require(instruction is not None and far_jump.target(instruction, address, end, calls) == destination and
                destination in instructions, 'owner switch far jump requires the canonical pair to an owner instruction')
        require(destination not in starts, f'owner switch far jump at 0x{site:08X} targets a symbol start')
        jumps[site] = destination
    return jumps


def link_layout(relocations, table):
    """match.selected_switch_layout's last link-time fallback: the unique partition into 2..MAX_TABLES tables.

    table(words) is that function's own single-table check of one table's words (the fixed layout,
    then the interposed pool), so each table is accepted exactly as a lone table would be.  The
    tables are found from the lowest remaining word: its pointer word and the one word count whose
    guard bytes bound it, which must be unique.  No walk takes the result as it is: the buffer-free
    switch walks refuse its shape (`invalid switch descriptor`) and OwnerSwitch re-derives every
    table from the ROM bytes and the closed owner graph.
    """
    require(TABLES.enabled and isinstance(relocations, dict) and relocations,
            'owner switch tables require their enabled policy and local words')
    remaining, switches = dict(relocations), []
    while remaining:
        require(len(switches) < MAX_TABLES, 'owner switch tables exceed their budget')
        first = min(remaining)
        candidates = []
        for count in range(1, min(256, len(remaining) - 1) + 1):
            positions = range(first, first + 4 * (count + 1), 4)
            if any(at not in remaining for at in positions):
                break
            try:
                candidates.append(table({at: remaining[at] for at in positions}))
            except ValueError:
                continue
        require(len(candidates) == 1, 'local relocation words have no unique complete guarded-table partition')
        switches.append(candidates[0])
        for at, _ in candidates[0]['relocations']:
            del remaining[at]
    require(len(switches) >= 2, 'owner switch tables require at least two tables')
    return dict(policy=TABLES_NAME, switches=switches)


def walk_tables(owner, data, address, relocations):
    """match.verify_leaf_instructions' view of a several-table owner: (layouts, {transfer: successors}, pool bytes).

    Each table is re-derived from its own words of the linked relocations (the fixed layout, or the
    interposed pool its authenticated descriptor carries) and must equal the owner's record.
    """
    import match
    import interposed_pool_switch as pool
    tables = owner.record.get('tables')
    require(TABLES.enabled and isinstance(tables, list) and len(tables) >= 2 and
            sorted(offset for table in tables for offset, _ in table['switch']['relocations']) == sorted(relocations),
            'owner switch tables differ from their linked relocations')
    layouts, transfers, reserved = [], {}, set()
    for table in tables:
        expected = table['switch']
        words = {offset: relocations[offset] for offset, _ in expected['relocations']}
        marked = pool.marked(expected)
        layout = match.switch_layout(data, address, words, None, interposed_pool=marked)
        require(all(expected.get(key) == value for key, value in layout.items()),
                'owner switch table layout differs from its authenticated owner')
        transfer = address + layout['dispatch'] + 8
        transfers[transfer] = tuple(sorted({address + addend for offset, addend in words.items()
                                            if offset != layout['literal']}))
        require(transfer == table['transfer'] and list(transfers[transfer]) == table['successors'],
                'owner switch table transfer differs from its authenticated owner')
        if marked:
            reserved.update(range(address + layout['dispatch'] + 10, address + layout['literal']))
        layouts.append(layout)
    return layouts, transfers, reserved


def far_default(switch, address, branches):
    """{site: target} of the switch's own far default BL and of every other BL to that target.

    branches are the owner graph's same-owner BL edges.  The guard's BL to the layout's
    default must be one of them; any BL to another block refuses.  More than one edge
    needs SHARED_FAR_DEFAULT.
    """
    if not branches:
        return {}
    branches = dict(branches)
    site, target = address + switch['guard'] + 2, address + switch['default']
    require(FAR_DEFAULT.enabled and switch['dispatch'] - switch['comparison'] == 8 and
            branches.get(site) == target and set(branches.values()) == {target} and
            (len(branches) == 1 or SHARED_FAR_DEFAULT.enabled), 'owner switch excludes local BL control')
    return branches


class OwnerSwitch:
    """The guarded jump tables of the owner a plain or an opted-in function-literal buffer proof walks."""

    def __init__(self, proof, data, address, calls, linked, function_literals=False):
        import analyze
        import match
        import owner_graph_profile as graph
        import owner_switch_endless_loop as endless_loop
        import owner_switch_literal_profile as owner_literals
        from stack_index_precondition_profile import StackIndexV2BufferProof
        plain = type(proof) is match.BufferCallProof and proof.switch_callees is not None
        # The function-literal twin of the plain proof, for an owner the default link relinked with its
        # function literals (owner_switch_literal_profile); every check below treats it as the plain proof's
        # owner, except the plain-only rules (exit scratch, the frame schemas, call-via provenance).
        literal_host = owner_literals.hosts(proof, function_literals) and proof.switch_callees is not None
        walked = plain or literal_host
        indexed_leaf = type(proof) is StackIndexV2BufferProof and not calls
        require((walked or indexed_leaf) and proof.stack_arguments is True and proof.owner_switch is None,
                'owner switch requires the default plain stack-argument buffer proof or a bounded-index leaf')
        import interposed_pool_switch as pool
        data = bytes(data)
        self.address, self.size = address, len(data)
        refinement = analyze.refine_function(data, address, json.loads(json.dumps(proof.entries)),
            max_bytes=len(data), max_instructions=len(data) // 2, rom_end=0x09000000,
            same_owner_long_branches=True, interposed_pool_switch=pool.POLICY.enabled)
        switches = refinement['word_switches']
        several = len(switches) > 1
        require((len(switches) == 1 or TABLES.enabled and walked and 2 <= len(switches) <= MAX_TABLES) and
                all(not switch.get('interposed_words', 0) or pool.marked(switch) for switch in switches),
                'owner switch requires one guarded table without scalar words')
        # A call loop without an exit, admitted only in its one shape (owner_switch_endless_loop).
        self.proof, self.dispatches = proof, [address + switch['dispatch'] + 8 for switch in switches]
        self.endless, self.endless_graphs = None, set()
        instructions, edges, branches, actual, words = graph.graph(data, address, refinement,
                                                                   no_return=self.no_return('owner graph'))
        # The closed owner graph the walk must equal; the call-via provenance proof runs over it.
        self.graph = (instructions, edges)
        self.thunks = None
        self.returns = frozenset(int(site, 16) for site in refinement['returns'])
        self.returns_end = bool(self.returns) and not any(edges[site] for site in self.returns)
        require(walked or not branches, 'owner switch excludes local BL control')
        # The walk takes the far default arm as a jump; match.verify_leaf_instructions re-derives it.
        # Several tables, or any BL the far default rule refuses, take every same-owner BL as a
        # far jump instead (far_jumps); the two are never mixed.
        self.far_jumps = {}
        try:
            require(not (several and branches), 'owner switch excludes local BL control')
            self.branches = far_default(switches[0], address, branches)
        except ValueError:
            if not FAR_JUMPS.enabled:
                raise
            self.branches = {}
            self.far_jumps = far_jumps(instructions, address, address + len(data), branches, actual,
                                       frozenset(int(row['rom'], 16) for row in proof.entries))
        require(dict(linked) == words and dict(calls) == actual,
                'owner switch differs from its linked relocations')
        layout = {key: value for key, value in switches[0].items() if key != 'schema'}
        transfer = address + layout['dispatch'] + 8
        if indexed_leaf:
            partition = graph.partition(data, address, refinement, instructions, words)
            for word in partition['words']:
                if word['switch_word']:
                    expected = [transfer - 6] if word['address'] == address + layout['literal'] else []
                    require(word['load_sites'] == expected,
                            'bounded-index leaf switch words may only feed the canonical dispatch')
        self.key = (data, address, dict(actual), dict(words))
        self.instructions = frozenset(instructions)
        if several:
            tables = []
            for switch in switches:
                table = {key: value for key, value in switch.items() if key != 'schema'}
                at = address + table['dispatch'] + 8
                tables.append(dict(switch=table, transfer=at, successors=list(edges[at]),
                    table_words_sha256=hashlib.sha256(b''.join(
                        data[offset:offset + 4] for offset in sorted(dict(table['relocations'])))).hexdigest()))
            self.record = dict(policy=TABLES_NAME, address=address, end=address + len(data), bytes=len(data),
                               body_sha256=hashlib.sha256(data).hexdigest(), tables=tables)
        else:
            self.record = dict(policy=POLICY, address=address, end=address + len(data), bytes=len(data),
                body_sha256=hashlib.sha256(data).hexdigest(), switch=layout, transfer=transfer,
                successors=list(edges[transfer]),
                table_words_sha256=hashlib.sha256(b''.join(
                    data[offset:offset + 4] for offset in sorted(words))).hexdigest())
        if len(self.branches) == 1:
            # Only an owner whose switch has the far default arm carries this key.
            (site, target), = self.branches.items()
            self.record['far_default'] = dict(policy=FAR_DEFAULT_NAME, site=site, target=target)
        elif self.branches:
            # An owner that reaches the same target by further far BLs carries this key instead.
            target, = set(self.branches.values())
            self.record['shared_far_default'] = dict(policy=SHARED_FAR_DEFAULT_NAME, target=target,
                                                     sites=sorted(self.branches))
        if self.far_jumps:
            import far_jump_profile as far_jump
            self.record['far_jumps'] = dict(policy=far_jump.SCHEMA, edges=[
                [site - address, destination - address] for site, destination in sorted(self.far_jumps.items())])
        if self.endless is not None:
            # Only an owner with such a loop carries this key.
            self.record[endless_loop.KEY] = self.endless
        if literal_host:
            # Only an owner on the function-literal proof carries this key (owner_switch_literal_profile).
            self.record[owner_literals.HOST_KEY] = dict(policy=owner_literals.NAME, proof=owner_literals.HOST)
        self.cursor = None
        from menu_local_cursor import OWNER, END, MenuCursor
        if plain and address == OWNER and address + len(data) == END:
            self.cursor = MenuCursor(instructions, edges)
        self.complete = False

    def no_return(self, which):
        """The judge of one graph of the owner in which some instruction reaches no return: ``which`` is the
        'owner graph', whose record is the owner's, or a later graph, which must give the same one."""
        import owner_switch_endless_loop as endless_loop
        import match

        def ordinary(target):
            try:
                return match.function_address_target(f'func_{target:08X}', self.proof.entries, self.address,
                                                     self.size, len(self.proof.rom)) == target
            except ValueError:
                return False

        def judge(instructions, edges, returns, calls):
            found = endless_loop.record(instructions, edges, returns, calls, ordinary, self.dispatches)
            if which == 'owner graph':
                self.endless = found
            require(found == self.endless, 'owner switch endless call loop differs from its owner graph')
            self.endless_graphs.add(which)
        return judge

    def evidence(self):
        require(self.complete, 'owner switch walk is incomplete')
        if self.cursor is not None:
            self.record['local_cursor'] = self.cursor.evidence()
        return self.record

    def pointer_words(self, address, words):
        """The table pointer offsets whose only PC load is their own table's dispatch.

        words are data_buffer_profile.reached_words: {offset: (value, [PC load sites])}.  A pointer
        with any other reader stays an untyped literal there, and the typed-data proof refuses it.
        """
        return {layout['literal'] for layout in self.layouts()
                if words.get(layout['literal'], (None, []))[1] == [address + layout['dispatch'] + 2]}

    def layouts(self):
        """Every authenticated table layout of the owner, in address order."""
        if 'tables' in self.record:
            return [table['switch'] for table in self.record['tables']]
        return [self.record['switch']]

    def transfers(self):
        """{dispatch: successors} of every authenticated table."""
        return {table['transfer']: tuple(table['successors']) for table in self.record.get('tables', [self.record])}

    def lines(self):
        import interposed_pool_switch as pool
        record = self.evidence()
        if 'tables' in record:
            return self.tables_lines(record)
        cursor = record.get('local_cursor')
        detail = (f"; counted local STM at 0x{cursor['store']:08X} through SP offsets {cursor['offsets']}, "
                  f"adjacent output at SP+{cursor['adjacent_output']}" if cursor else '')
        if 'pool_policy' in record['switch']:
            detail += '; ' + pool.RULE.format(words=record['switch']['interposed_words'])
        if 'far_default' in record:
            arm = record['far_default']
            detail += '; ' + FAR_DEFAULT_RULE.format(name=arm['policy'], site=arm['site'], target=arm['target'])
        if 'shared_far_default' in record:
            arm = record['shared_far_default']
            detail += '; ' + SHARED_FAR_DEFAULT_RULE.format(
                name=arm['policy'], target=arm['target'], sites=', '.join(f'0x{site:08X}' for site in arm['sites']))
        detail += self.far_jumps_detail(record)
        detail += self.endless_detail(record)
        detail += self.host_detail(record)
        lines = [f'{LINE}: `{POLICY}` 0x{record["address"]:08X}: dispatch at 0x{record["transfer"]:08X}, '
                 f'bound {record["switch"]["bound"]}, {len(record["successors"])} successors, '
                 f'table {record["table_words_sha256"][:16]}; {POINTER_RULE}{detail}']
        if 'thunks' in record:
            import owner_switch_thunk_profile as owner_thunks
            lines.extend(owner_thunks.lines(record['thunks']))
        if 'exit_scratch' in record:
            lines.extend(self.exit_scratch_lines(record['exit_scratch']))
        return lines

    @staticmethod
    def endless_detail(record):
        """The owner switch line's statement of its call loop without an exit."""
        import owner_switch_endless_loop as endless_loop
        return '; ' + endless_loop.detail(record[endless_loop.KEY]) if endless_loop.KEY in record else ''

    @staticmethod
    def host_detail(record):
        """The owner switch line's statement of the function-literal host (owner_switch_literal_profile)."""
        import owner_switch_literal_profile as owner_literals
        if owner_literals.HOST_KEY not in record:
            return ''
        require(record[owner_literals.HOST_KEY] == dict(policy=owner_literals.NAME, proof=owner_literals.HOST),
                'owner switch host record differs from the function-literal rule')
        return '; ' + owner_literals.RULE

    @staticmethod
    def far_jumps_detail(record):
        """The owner switch line's statement of its far jumps; their edges are the far-jump rule's own
        `* far jumps:` line."""
        if 'far_jumps' not in record:
            return ''
        jumps = record['far_jumps']
        return '; ' + FAR_JUMPS_RULE.format(schema=jumps['policy'], count=len(jumps['edges']))

    def tables_lines(self, record):
        """The several-table owner's line: each table as the single table states it."""
        import interposed_pool_switch as pool
        tables = []
        for table in record['tables']:
            text = (f'dispatch at 0x{table["transfer"]:08X}, bound {table["switch"]["bound"]}, '
                    f'{len(table["successors"])} successors, table {table["table_words_sha256"][:16]}')
            if 'pool_policy' in table['switch']:
                text += ', ' + pool.RULE.format(words=table['switch']['interposed_words'])
            tables.append(text)
        local = (self.far_jumps_detail(record) or '; no local BL') + self.endless_detail(record) + \
            self.host_detail(record)
        lines = [f'{LINE}: `{TABLES_NAME}` 0x{record["address"]:08X}: {len(tables)} tables ('
                 + '; '.join(tables) + f'); {TABLES_POINTER_RULE}{local}']
        if 'thunks' in record:
            import owner_switch_thunk_profile as owner_thunks
            lines.extend(owner_thunks.lines(record['thunks']))
        if 'exit_scratch' in record:
            lines.extend(self.exit_scratch_lines(record['exit_scratch']))
        return lines

    def exit_scratch_lines(self, scratch):
        sites = ', '.join(f'`0x{site:08X} r{register} {offset:+d}`' for site, register, offset in scratch['sites'])
        return [f"{EXIT_SCRATCH_LINE}: `{scratch['schema']}` premise, not checked: {scratch['contract']}; "
                f"own-frame addresses dropped at the owner's normal returns: {sites}; R0/R1 and every "
                f"callee return keep the escape refusal"]

    def bind_exit_scratch(self, proof, address, data):
        """Bind the R2/R3 return projection (named_data_buffer_profile.RootReturnScratchMixin) to proof."""
        import match
        require(type(proof) is match.BufferCallProof and proof.owner_switch is self and
                getattr(proof, '_return_root', None) is None and self.key[:2] == (bytes(data), address) and
                self.returns_end, 'owner exit scratch requires the plain owner and its complete normal returns')
        proof._return_root = (address, bytes(data), self.returns)
        proof._return_scratch = {}
        proof._return_scratch_joins = set()

    def record_exit_scratch(self, proof):
        """After the walk: the final projected sites, bound into the record only when there are any."""
        from local_long_branch_profile import DISCARDED_SCRATCH_SCHEMA, DISCARDED_SCRATCH_CONTRACT
        sites = sorted((site, register, offset)
                       for site, pairs in proof._return_scratch.items() for register, offset in pairs)
        require(not proof._return_scratch_joins, 'owner exit scratch projects no joins')
        require(not (sites and _split_walk(proof, self.record['address'])),
                'owner exit scratch refuses a walk that kept a join apart')
        if sites:
            self.record['exit_scratch'] = dict(schema=DISCARDED_SCRATCH_SCHEMA, registers=[2, 3],
                                               contract=DISCARDED_SCRATCH_CONTRACT,
                                               sites=[list(site) for site in sites])


def _split_walk(proof, address):
    """Whether the walk of `address` kept any join apart (on any register)."""
    return any(key[0] == address for key in getattr(proof, 'split_joins', {}))


def exit_scratch_aliases(proof, data, address, site, aliases):
    """The plain owner's R2/R3 return projection, bound only by walk() (OWNER_EXIT_SCRATCH).

    Any other proof, an unbound one and a walk that kept a join apart keep the aliases, so the
    walk's escape refusal stands.  The projection itself is RootReturnScratchMixin's: only the bound
    owner's own normal returns, never a callee walk, and only addresses inside its expired frame.
    """
    import match
    if type(proof) is not match.BufferCallProof or proof.owner_switch is None or \
            getattr(proof, '_return_root', None) is None or _split_walk(proof, address):
        return aliases
    from named_data_buffer_profile import RootReturnScratchMixin
    return RootReturnScratchMixin.root_return_aliases(proof, data, address, site, aliases)


def retries(manifest, args, calls, data_relocations, function_relocations, thumb, matches_rom,
            function_literals=False):
    """Whether match.py's default switch path retries a refused owner under the typed-data buffer proof.

    An owner with no typed object is retried too, under OWNER_SWITCH_UNTYPED; the proof then still types
    every reached RAM/ROM address word.

    Structural only: which refusal the buffer-free switch walk raises first depends on its
    walk order, and the data-buffer replay runs the proof whenever the link has a table.
    matches_rom: the linked bytes equal the ROM span; a mismatch keeps its own refusal alone.
    function_literals: main relinked the owner with its function literals (owner_switch_literal_profile), so
    the literals go with it to the function-literal proof; no other owner with a literal is retried.
    """
    import owner_switch_literal_profile as owner_literals
    return matches_rom is True and thumb is True and bool(calls) and \
        (bool(data_relocations) or OWNER_SWITCH_UNTYPED.enabled is True) and \
        (not function_relocations or function_literals is True and owner_literals.POLICY.enabled is True) and \
        args.switch_data_profile is None and isinstance(manifest, dict) and \
        set(manifest) <= PLAIN_FIELDS and 'preload' not in manifest['switch']


def walk(proof, data, address, calls, linked, frame_thunks=False, function_literals=False):
    """Bind the owner's switch to proof and run the unchanged plain walk over it.

    calls and linked are the linked object's direct calls and switch relocations.  frame_thunks, the
    owner switch frame schema's opt-in (data_buffer_profile), arms the call-via provenance proof outside
    the division leaf retry (owner_switch_thunk_profile.arm).  function_literals, an owner main relinked with
    its function literals, lets the function-literal proof host the owner (owner_switch_literal_profile).
    """
    import match
    owner = OwnerSwitch(proof, data, address, calls, linked, function_literals)
    proof.owner_switch = owner
    exit_scratch = False
    import default_stack_index_profile as default_index
    indexed = type(proof.index_policy) is default_index.IndexPolicy
    if indexed:
        # The default stack-index retry: its analysis follows this owner's tables.
        proof.index_policy.tables = owner
    if proof.index_policy is not None and not indexed:
        proof.index_policy.owner_switch = owner
        from named_data_buffer_profile import RootReturnScratchMixin
        RootReturnScratchMixin.bind_return_root(proof, address, data, indexed_leaf=owner)
    elif type(proof) is match.BufferCallProof and OWNER_EXIT_SCRATCH.enabled and owner.returns_end:
        owner.bind_exit_scratch(proof, address, data)
        exit_scratch = True
    _, _, calls, words = owner.key
    # Canonical call-via thunks in the division leaf retry (owner_switch_thunk_profile): armed here,
    # admitted by the walk, proved over the owner graph after it.
    import owner_switch_thunk_profile as owner_thunks
    owner_thunks.arm(owner, proof, calls, frame_thunks)
    instructions = match.verify_leaf_instructions(data, address, True, calls, buffer_proof=proof,
                                                  switch_relocations=words)
    require({item.address for item in instructions} == owner.instructions and
            (owner.endless is None or 'walk' in owner.endless_graphs),
            'owner switch walk differs from the complete owner graph')
    if owner.thunks is not None:
        owner.thunks.prove(data, address)
    if exit_scratch:
        owner.record_exit_scratch(proof)
    owner.complete = True
    return instructions


def context(proof, data, address, calls, words, data_words):
    """True when proof carries the bound switch of exactly this owner walk."""
    owner = getattr(proof, 'owner_switch', None)
    if owner is None:
        return False
    require(data_words is None and owner.key == (bytes(data), address, dict(calls or {}), dict(words)),
            'owner switch differs from its authenticated owner')
    return True
