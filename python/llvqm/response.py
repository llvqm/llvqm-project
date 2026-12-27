"""Expand @FILE before dispatch, including diagnostics, -v and -###."""
from pathlib import Path
import shlex
import stat

from .core import Error


def expand(argv):
    """Splice arguments in place. All paths are relative to the caller's cwd."""
    result = []
    active = {}
    stack = [(iter(argv), None)]
    while stack:
        args, key = stack[-1]
        arg = next(args, None)
        if arg is None:
            stack.pop()
            if key is not None:
                del active[key]
            continue
        if not arg.startswith("@") or arg.startswith("@@"):
            result.append(arg[1:] if arg.startswith("@@") else arg)
            continue

        path = Path(arg[1:])
        chain = " -> ".join(map(str, [*active.values(), path]))
        try:
            info = path.stat()
            if not stat.S_ISREG(info.st_mode):
                raise OSError("expected a regular file")
            # Check only ancestors. A repeated include later in the command
            # line is significant, even if two paths name the same inode.
            key = (info.st_dev, info.st_ino)
            if key in active:
                raise Error(f"cyclic response file reference: {chain}. Remove the recursive @FILE.")
            source = path.read_text(encoding="utf-8-sig")
        except (OSError, UnicodeError) as exc:
            raise Error(f"cannot read response file {chain}: {exc}. "
                        f"Use a UTF-8 @FILE path relative to {Path.cwd()} or an absolute path.") from exc
        if "\0" in source:
            raise Error(f"invalid response file {chain}: NUL in arguments")
        lexer = shlex.shlex(source, posix=True)
        lexer.whitespace_split = True
        lexer.commenters = ""  # -### and paths containing # are ordinary arguments.
        try:
            words = list(lexer)
        except ValueError as exc:
            raise Error(f"invalid response file {chain}:{lexer.lineno}: {exc}") from exc
        stack.append((iter(words), key))
        active[key] = path
    return result
