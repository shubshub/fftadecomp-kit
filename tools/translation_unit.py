"""Plausibility rules judged on the preprocessed translation unit, with agbcc's own diagnostics.

plausible.py reads one file at a time and sees what is written.  A zero-size
member can be spelt in more ways than a text scan can follow (a typedef of a
zero-size array, a struct whose only member is one, an empty GNU struct, a
bound behind a macro), and a header's type can be used as a local of the
source.  match.py therefore preprocesses the addressed unit, compiles it once
with `-pedantic`, and passes the unit and the diagnostics here.

zero_size_members: agbcc names every zero-size array ("ANSI C forbids
zero-size array `NAME'") and every empty struct or union ("structure has no
members") at its file and line.  Each is mapped to its declaration in the
unit: an array member, a typedef name, or a struct or union body.  Zero size
then propagates to typedef names, to struct and union tags whose every
member is zero-size, and to the members declared with such a type (a pointer
is never zero-size).  Each zero-size member of a struct or union in a type
used in the unit only for automatic objects is a candidate; match.py then
deletes it and compiles the unit again, and only a unit that still compiles
shows that nothing reads it (a name search cannot tell one struct's `end`
from another's).

goto_loops runs plausible.goto_loops over the unit with its macros expanded,
so a loop built from a goto behind a statement macro is seen.
"""
import bisect
import re

import inert_collapse
import plausible


class UnitDiagnostics(list):
    """the unit check's record of one address's source as written (match.unit_compile_check).

    match.compile_object fills it on its first compile of `address` with no
    rewrite, with the unit's text and nothing else, running no command of its
    own.  It also keeps the args (without this record) and the mode that compile
    used, so the check's -pedantic and deletion compiles repeat that compile.  It is defined here,
    not in match.py: match.py runs as __main__ while a selector's profile calls
    the compile_object of its own `import match`, and both copies must test
    for one class."""

    def __init__(self, address):
        super().__init__()
        self.address, self.args, self.thumb = address, None, True


DIAGNOSTIC = re.compile(
    r"^(?P<file>[^\n:]+):(?P<line>[0-9]+): (?:warning: )?(?:ANSI C forbids zero-size array [`'\"]"
    r"(?P<name>[A-Za-z_]\w*)'|(?:structure|union) has no members)[ \t]*$", re.M)
KEYWORDS = frozenset(("const", "volatile", "signed", "unsigned", "char", "short", "int", "long", "float", "double",
                      "void", "static", "extern", "register", "auto", "typedef", "struct", "union", "enum",
                      "inline", "__inline__", "__inline", "__const", "__volatile__", "__signed__"))
IDENTIFIER = re.compile(r"[A-Za-z_]\w*")


def diagnostics(output):
    """[(file, line, name)] of agbcc -pedantic's zero-size array diagnostics, and (file, line, None) for each
    empty struct or union, in `output`"""
    return [(match.group("file"), int(match.group("line")), match.group("name"))
            for match in DIAGNOSTIC.finditer(output)]


def unit_code(preprocessed):
    """the unit with cpp's line markers blanked, comments and literals blanked and digraphs spelt, offsets
    and newlines kept"""
    blanked = re.sub(r"(?m)^#.*$", lambda marker: " " * len(marker.group(0)), preprocessed)
    return plausible.spell_digraphs(plausible.strip_comments_and_strings(blanked))


def blank_attributes(code):
    """code with every `__attribute__((...))` blanked"""
    view, index = list(code), 0
    while True:
        attribute = re.compile(r"\b__attribute__\s*\(").search(code, index)
        if attribute is None:
            return "".join(view)
        level, end = 0, attribute.end() - 1
        for end in range(attribute.end() - 1, len(code)):
            level += {"(": 1, ")": -1}.get(code[end], 0)
            if level == 0:
                break
        view[attribute.start():end + 1] = (" " if char != "\n" else char for char in code[attribute.start():end + 1])
        index = end + 1


def split_depth0(view, start, end, separator):
    """[(start, end)] of the parts of view[start:end] between `separator` characters outside (), [] and {}"""
    parts, depth, first = [], 0, start
    for index in range(start, end):
        char = view[index]
        if char in "([{":
            depth += 1
        elif char in ")]}":
            depth -= 1
        elif char == separator and depth == 0:
            parts.append((first, index))
            first = index + 1
    parts.append((first, end))
    return parts


def statement_end(view, start):
    """the offset of the first `;` at or after start outside (), [] and {}, or len(view)"""
    depth = 0
    for index in range(start, len(view)):
        char = view[index]
        if char in "([{":
            depth += 1
        elif char in ")]}":
            depth -= 1
        elif char == ";" and depth <= 0:
            return index
    return len(view)


def declaration(view, start, end, kinds):
    """(key, body, declarators) of the declaration view[start:end] (no `;`).

    body is the offset of a struct or union body the declaration defines, or None; key is the type it names
    otherwise: "struct TAG", "union TAG", a typedef name, or None for a basic type.  declarators holds
    (name, offset, pointer, bounds, end, start) for each declarator (start and end bound its text, before the
    `,` or `;` that ends it): pointer when the object or its elements are
    pointers, and bounds (the text of each `[...]`) when it is an array; `(*p)[0]` is a pointer, not an
    array, and `*p[0]` an array of pointers."""
    body = next((index for index in range(start, end) if view[index] == "{" and
                 kinds.get(index, ("",))[0] == "aggregate"), None)
    if body is not None and any(view[index] in "([" for index in range(start, body)):
        body = None
    key, region = None, (start, end)
    if body is not None:
        region = (kinds[body][1] + 1, end)
    declarators = []
    for number, (first, last) in enumerate(split_depth0(view, *region, ",")):
        flat = re.sub(r"\[[^\[\]]*\]", lambda group: " " * len(group.group(0)), view[first:last])
        while re.search(r"\[[^\[\]]*\]", flat):
            flat = re.sub(r"\[[^\[\]]*\]", lambda group: " " * len(group.group(0)), flat)
        names = [match for match in IDENTIFIER.finditer(flat) if match.group(0) not in KEYWORDS]
        if not names:
            continue
        name = names[-1]
        before = flat[:name.start()]
        if re.search(r"\b(?:struct|union|enum)\s*$", before):
            continue    # a tag, not a declarator
        if number == 0 and body is None:
            tag = re.search(r"\b(struct|union)\s+([A-Za-z_]\w*)\b", before)
            typedefs = [match.group(0) for match in IDENTIFIER.finditer(before) if match.group(0) not in KEYWORDS]
            key = f"{tag.group(1)} {tag.group(2)}" if tag else (typedefs[-1] if typedefs else None)
            leading = len(before) - len(before.lstrip())
            specifier = re.match(r"(?:\s*(?:[A-Za-z_]\w*))*", before[leading:])
            stars = before[leading + specifier.end():]
        else:
            stars = before
        at = first + name.start()
        after = re.match(r"\s*(\)\s*)*\[", view[first + name.end():last])
        bounds = plausible.bracket_groups(view, first + name.end() + after.end() - 1)[0] if after else []
        if after and after.group(1) and "*" in stars:
            bounds = []     # (*p)[n]: a pointer to an array
        declarators.append((name.group(0), at, "*" in stars, bounds, last, first))
    return key, body, declarators


def declarations(code):
    """(view, kinds, members, typedefs): members maps each struct or union body to its member declarations, as
    (key, body, declarators, start, end) with end the offset of the `;`; typedefs lists the typedef
    declarations as declaration()'s (key, body, declarators)"""
    kinds = plausible.brace_kinds(code)
    view = plausible.declarator_view(blank_attributes(code), kinds)
    members = {}
    for opened, (kind, closed) in kinds.items():
        if kind == "aggregate":
            members[opened] = [declaration(view, first, last, kinds) + (first, last)
                               for first, last in split_depth0(view, opened + 1, closed, ";") if view[first:last].strip()]
    typedefs = [declaration(view, match.end(), statement_end(view, match.end()), kinds)
                for match in re.finditer(r"\btypedef\b", view)]
    return view, kinds, members, typedefs


def deletion(view, start, end, declarators, index):
    """(start, stop) of the text to blank to delete declarator `index` from the member declaration
    view[start:end] (end is its `;`): the whole declaration when it has one declarator, else the declarator
    with the comma after it (the first, keeping the type) or before it (any other)"""
    if len(declarators) == 1:
        return start, end + 1
    _, at, _, _, last, first = declarators[index]
    if index == 0:
        begin = at
        while begin > first and view[begin - 1] in " \t\n*(":
            begin -= 1
        return begin, last + 1
    return first - 1, last


def zero_size_candidates(preprocessed, output):
    """[(file, line, name, start, stop)] of each zero-size member, per agbcc's diagnostics in `output` over the
    unit `preprocessed`, in a struct or union whose every enclosing type is used in the unit only for automatic
    objects; [start, stop) is the text to blank in `preprocessed` to delete the member (deletion).  Whether
    anything reads it is the compiler's to say: match.py compiles the unit with the member deleted, and only a
    unit that still compiles shows that nothing names it (a name search would take another type's member of the
    same name for a read)."""
    found = diagnostics(output)
    if not found:
        return []
    code = unit_code(preprocessed)
    lines = inert_collapse.source_lines(preprocessed)
    where = {}
    for number, place in enumerate(lines):
        if place is not None:
            where.setdefault(place, []).append(number)
    newlines = [index for index, char in enumerate(code) if char == "\n"]
    line_of = lambda offset: bisect.bisect_left(newlines, offset)
    view, kinds, members, typedefs = declarations(code)
    every = [declarators for _, _, declarators in typedefs] + \
            [declarators for declared in members.values() for _, _, declarators, _, _ in declared]
    zero_declarators, zero_bodies = set(), set()
    for file, line, name in found:
        units = where.get((file, line), [])
        if name is None:
            zero_bodies |= {opened for opened, (kind, closed) in kinds.items() if kind == "aggregate" and
                            not view[opened + 1:closed].strip() and
                            any(line_of(closed) <= unit <= line_of(closed) + 1 for unit in units)}
            continue
        zero_declarators |= {at for declarators in every for declared, at, _, bounds, end, _ in declarators
                             if declared == name and bounds and
                             any(line_of(at) <= unit <= line_of(end) + 1 for unit in units)}
    zero_types = set()

    def zero(key, body, declarator):
        """is the declarator zero-size: an array with a zero bound, or no pointer and a zero-size type (an
        array of one is zero-size too)"""
        _, at, pointer = declarator[:3]
        if at in zero_declarators:
            return True
        return not pointer and (body in zero_bodies if body is not None else key in zero_types)

    changed = True
    while changed:
        changed = False
        for key, body, declarators in typedefs:
            for declarator in declarators:
                if declarator[0] not in zero_types and zero(key, body, declarator):
                    zero_types.add(declarator[0])
                    changed = True
        for opened, declared in members.items():
            listed = [(key, body, declarator) for key, body, declarators, _, _ in declared for declarator in declarators]
            if opened not in zero_bodies and listed and all(zero(*entry) for entry in listed):
                zero_bodies.add(opened)
                changed = True
            head = plausible.AGGREGATE_HEAD.search(view[max(0, opened - 200):opened])
            if opened in zero_bodies and head and head.group("tag"):
                tag = f"{head.group('kind')} {head.group('tag')}"
                if tag not in zero_types:
                    zero_types.add(tag)
                    changed = True
    spans = {}
    for declared in members.values():
        for key, body, declarators, start, end in declared:
            for index, declarator in enumerate(declarators):
                if zero(key, body, declarator):
                    spans[declarator[1]] = (declarator[0], deletion(view, start, end, declarators, index))
    found = []
    for offset, name in plausible.unused_zero_length_members(code, sorted((at, name) for at, (name, _) in spans.items()),
                                                            read_check=False):
        place = lines[line_of(offset)]
        if place is not None:
            found.append((place[0], place[1], name) + spans[offset][1])
    return sorted(set(found))


def goto_loops(preprocessed):
    """[(file, line, name)] of plausible.goto_loops over the unit, macros expanded, at each label's file and
    line: a loop built from a goto behind a statement macro is seen only here"""
    if "goto" not in preprocessed:
        return []
    code = unit_code(preprocessed)
    lines = inert_collapse.source_lines(preprocessed)
    found = []
    for offset, name in plausible.goto_loops(code):
        place = lines[code.count("\n", 0, offset)]
        if place is not None:
            found.append((place[0], place[1], name))
    return sorted(set(found))
