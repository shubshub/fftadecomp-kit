"""Function literals beside the owner's own guarded jump table, on the function-literal buffer proof.

The default path proves an owner's own guarded jump table only through the owner switch
(owner_switch_buffer_profile), which the plain stack-argument ``BufferCallProof`` walks.  An owner
with function literals is proved by the function-literal path instead: canonical literal bindings
(``match.function_address_bindings``) and the ``FunctionBufferCallProof`` walk, the plain walk
apart from the function path's call rules.  An owner with both never reached either proof.  The
default link refused it first, with the switch clause's literal term:

    switch evidence excludes object, callback and runtime-thunk bindings

That term guards the switch profiles' closed walk (``verify_switches``), which has no record of a
function literal, so admitting a literal beside it would leave the literal word unbound.  The
owner switch needs nothing from the plain proof's subclass.  It authenticates the table from the
ROM bytes, walks every case with the same state, and keeps the table and its pointer out of the
executed bytes.  The function-literal path needs nothing from the absence of a table: it binds
every literal word to a canonical Thumb entry that is neither the owner's span nor a runtime.

The rule composes the two proofs.  Main's default link is strict as before.  It links again with
``owner_switch_literals`` (``link_retries``) only when every one of these holds:

* the strict link refused with exactly ``LINK_EXCLUSION``;
* on the default route (no selector, profile or library unit);
* the link recorded the owner's own table words and at least one function literal;
* the object names no ``_call_via_rN`` thunk (thunks beside a table keep owner_switch_thunk_profile's
  rules, and the relinked switch clause still refuses them);
* no switch-thunk selector applies.

The relinked clause drops only the literal term.  The overlap check still refuses a literal on a
table word.

The relinked owner skips the closed switch walk and takes only ``data_buffer_profile.prove`` with
its literals and its table.  That is the function-literal schema
(``elf-symbol-thumb-function-data-buffer-calls-v1``, typed objects required), whose
``FunctionBufferCallProof`` hosts the owner switch.  Every OwnerSwitch check is unchanged: the
refined table or tables, the closed owner graph, the link against the ROM, the re-derived layout,
and the walk against the graph.  The owner switch frame schemas, the exit-scratch projection and
the call-via provenance proof stay on the plain proof, so such an owner without an inspected
buffer call, with a frame address left in R2/R3, or with a thunk call refuses.  Inside the
division leaf retry the summaries are hosted as on every function-literal owner
(signed_remainder_leaf_profile.LITERALS).

The owner switch record states the host (``HOST_KEY``), and the line says so (``RULE``).  The
manifest carries ``MANIFEST_KEY``, so the report's replay knows to relink this way.  A replay
relinks with the opt-in only for a function-literal report whose manifest has the key.  Without
the key, or under any replay that does not know it (an older kit included), the strict link
refuses such an owner again: a report that drops or ignores the key fails closed.  A report that
claims the key without the owner's table refuses as well.  The rule adds no premise; the
owner switch line keeps its own statement that case uses of the table registers are unchecked.
A refused relinked attempt reports the strict refusal first, then ``SUFFIX`` and why; one that meets
the strict refusal again reports it once (``refusal``).
``POLICY.enabled = False`` restores the strict refusal, and such a report then fails replay.
"""
NAME = 'owner-switch-function-literals-v1'
LINK_EXCLUSION = 'switch evidence excludes object, callback and runtime-thunk bindings'
SUFFIX = '; owner-switch function literals: '
MANIFEST_KEY = 'owner_switch_literals'
HOST_KEY = 'host'
HOST = 'function-literal'
RULE = (f'host: the function-literal proof ({NAME}): canonical function literal words bound by the function-literal '
        f'path, none in the table, its pointer or the owner\'s span')
SCHEMA_REFUSAL = 'the relinked function literals beside the owner\'s table require the function-literal owner switch'
BYTES_REFUSAL = 'the linked bytes of the owner and its function literals differ from the ROM'
TABLE_REFUSAL = 'function literals beside an owner switch require the owner\'s own table'
CONTEXT_REFUSAL = 'owner switch function literals require the default link without thunk or literal selectors'
PROVE_REFUSAL = 'function literals beside an owner switch require the owner switch function-literal opt-in'


class Policy:
    """The rule's single switch; False restores the strict link's refusal."""
    enabled = True


POLICY = Policy()


def thunk_names(original):
    """The object's undefined canonical `_call_via_rN` names."""
    import function_thunk_profile as function_thunk
    return sorted({item.get('name') for item in original.get('symbols', ())
                   if not item.get('section') and item.get('name') in function_thunk.ALIASES})


def link_retries(error, default_route, switch_relocations, switch_thunks, function_relocations, original):
    """match.py's default link: whether its strict link's refusal is retried with function literals beside
    the owner's own table."""
    return POLICY.enabled is True and default_route is True and type(error) is ValueError and \
        str(error) == LINK_EXCLUSION and bool(switch_relocations) and bool(function_relocations) and \
        switch_thunks is None and isinstance(original, dict) and \
        type(original.get('symbols')) is list and not thunk_names(original)


def refusal(strict, error):
    """match.py's refusal of a relinked attempt: the strict link's refusal, then why, unless it is the same one."""
    return ValueError(str(strict) if str(error) == str(strict) else f'{strict}{SUFFIX}{error}')


def check_link(enabled, switch_function_literals, switch_thunks, function_thunks, owner_switch_thunks):
    """The opt-in is Boolean and stands alone: no literal or thunk selector, no thunk relink."""
    if type(enabled) is not bool:
        raise ValueError('owner switch function-literal opt-in must be Boolean')
    if enabled and (switch_function_literals is not False or switch_thunks is not None or
                    function_thunks is not False or owner_switch_thunks is not False):
        raise ValueError(CONTEXT_REFUSAL)


def link_admits(enabled, function_relocations):
    """call_bindings' and linked_function_bytes' literal term: the relinked owner opted in."""
    return POLICY.enabled is True and enabled is True and bool(function_relocations)


def hosts(proof, enabled):
    """OwnerSwitch: the function-literal proof hosts the owner switch for an opted-in owner."""
    import match
    return POLICY.enabled is True and enabled is True and type(proof) is match.FunctionBufferCallProof


def check_prove(enabled, switch_relocations, function_relocations):
    """data_buffer_profile.prove: literals beside a table only with the opt-in, and the opt-in only there."""
    if type(enabled) is not bool:
        raise ValueError('owner switch function-literal opt-in must be Boolean')
    if switch_relocations and function_relocations and not (enabled and POLICY.enabled is True):
        raise ValueError(PROVE_REFUSAL)
    if enabled and not (switch_relocations and function_relocations):
        raise ValueError(TABLE_REFUSAL)


def replays(schema, manifest):
    """data_buffer_profile.report_matches: the report states the rule (function-literal schema and key)."""
    from data_buffer_profile import FUNCTION_SCHEMA
    return schema == FUNCTION_SCHEMA and isinstance(manifest, dict) and manifest.get(MANIFEST_KEY) == NAME
