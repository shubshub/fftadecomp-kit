"""Refusals of a stack walk that name a wrong access.

Most refusals say that a walk cannot follow something.  A few say that it followed an address and found an access,
or an address, outside the frame or object it belongs to, or on a word that is not to be touched.  A rule that
looks at a refused call again by other means must not admit it over one of those, so they have a type of their own.

Before another refusal gets the type: some retries act only on a plain ``ValueError`` with one exact text
(``type(error) is ValueError`` in r12_exit_join_profile, signed_remainder_leaf_profile, owner_switch_literal_profile
and owner_switch_thunk_profile).  None of those texts belongs to a ``FrameAccess``, and none may.
"""


class FrameAccess(ValueError):
    """A walk's refusal that names an access, or an address, it found outside the frame or object it belongs to, or on
    a word that is not to be touched."""


def names_an_access(error):
    """Whether ``error``, or a refusal it was raised from, is a ``FrameAccess``."""
    seen = set()
    while error is not None and id(error) not in seen:
        if isinstance(error, FrameAccess):
            return True
        seen.add(id(error))
        error = error.__cause__ or error.__context__
    return False
