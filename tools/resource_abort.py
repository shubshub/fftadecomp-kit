"""A verification stopped for the memory it uses: no verdict, and to be rerun.

``ResourceAbort`` is a ``BaseException``.  The verifier has ``except Exception`` handlers that print what
they catch as a refusal (match.py's "compile failed", for one) or go on to another route; neither may
happen to a run that proved and refuted nothing.  match.py, status.py and rebuild.py catch it at the top
(``leave``) and exit with ``EXIT``, a code none of them uses for anything else.  A caller that sees
``EXIT`` runs the command again (``run`` does, once) and records no result.
"""
import shlex
import subprocess
import sys

EXIT = 79           # one past the last sysexits.h code


class ResourceAbort(BaseException):
    pass


def leave(abort):
    """Report ``abort`` and return the exit code."""
    sys.stdout.flush()
    print(f"error (ResourceAbort): {abort} (not a verdict; rerun)", file=sys.stderr)
    return EXIT


def run(command):
    """Run match.py; one that was stopped runs once more, and a second stop leaves the caller without a verdict."""
    for _ in range(2):
        result = subprocess.run(command, capture_output=True, text=True)
        if result.returncode != EXIT:
            return result
    raise ResourceAbort(f"{shlex.join(command[1:])} was stopped twice: " +
                        (result.stderr.strip().splitlines() or ["no message"])[-1])
