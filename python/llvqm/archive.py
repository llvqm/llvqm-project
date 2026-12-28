"""Indexed ZIP libraries of ABI v1 Lean objects, selected by Lean imports."""
import argparse
from contextlib import ExitStack, contextmanager
import json
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile
import zlib

from .abi import validate_manifest
from .artifacts import strict_json
from .core import Error, DRIVER, ROOT, _module_path, _object_name, check_abi, conflicts, invoke
from .objects import Object, digest as _digest, link_digest

SCHEMA = "llvqm.aq/1"


def _member(parts):
    if not parts or any(not isinstance(p, str) or not p or not p.isprintable()
                        or p in (".", "..") or any(c in p for c in "/\\«»") for p in parts):
        raise Error(f"invalid archive module name {parts!r}")
    return "objects/" + "/".join(parts) + ".oq"


class Archive:
    """Validate the index up front. Read and verify a payload only on demand."""

    def __init__(self, path, stack):
        self.path = path
        self.index = {}
        self.links = {}
        try:
            self.zip = stack.enter_context(zipfile.ZipFile(path))
            names = self.zip.namelist()
            if len(set(names)) != len(names) or "manifest.json" not in names:
                raise Error("duplicate ZIP entries or missing manifest.json")
            doc = strict_json(self._read("manifest.json"))
            if not isinstance(doc, dict) or doc.get("schema") != SCHEMA or not isinstance(doc.get("modules"), list):
                raise Error(f"expected {SCHEMA} manifest")
            expected = {"manifest.json"}
            for row in doc["modules"]:
                if not isinstance(row, dict) or not isinstance(row.get("module"), list):
                    raise Error("invalid archive index entry")
                name = tuple(row["module"])
                member = _member(name)
                if name in self.index or row.get("path") != member:
                    raise Error(f"duplicate module or incorrect member path for {member}")
                digest = row.get("digest")
                if not isinstance(digest, str) or not re.fullmatch("sha256:[0-9a-f]{64}", digest):
                    raise Error(f"invalid digest for {member}")
                self.index[name] = digest
                link = row.get("linkDigest", digest)
                if not isinstance(link, str) or not re.fullmatch("sha256:[0-9a-f]{64}", link):
                    raise Error(f"invalid link digest for {member}")
                self.links[name] = link
                expected.add(member)
            if set(names) != expected:
                raise Error("ZIP entries do not match manifest.json")
        except (ValueError, zipfile.BadZipFile) as exc:
            raise Error(f"{path}: invalid .aq archive: {exc}") from exc

    def _read(self, member):
        try:
            return self.zip.read(member)
        except (zipfile.BadZipFile, RuntimeError, EOFError, zlib.error) as exc:
            raise Error(f"cannot read {self.path}!{member}: {exc}") from exc

    def _checked_bytes(self, name):
        member = _member(name)
        data = self._read(member)
        actual = _digest(data)
        if self.index[name] != actual:
            raise Error(f"{self.path}!{member}: SHA-256 mismatch, expected {self.index[name]}, got {actual}")
        return data

    def _check_link(self, name, link):
        if self.links[name] != link:
            raise Error(f"{self.path}!{_member(name)}: link digest mismatch")

    def read(self, name):
        data = self._checked_bytes(name)
        self._check_link(name, link_digest(data))
        return data

    def objects(self):
        """Offline inspection visits every member, including unreferenced ones."""
        for name in sorted(self.index):
            data = self._checked_bytes(name)
            try:
                obj = Object.parse(data)
                if tuple(obj.index["module"]) != name:
                    raise Error("archive module disagrees with .oq index")
            except Error as exc:
                raise Error(f"{self.path}!{_member(name)}: {exc}") from exc
            self._check_link(name, obj.link_digest)
            yield name, obj


def _objects(args, work):
    if args.bundle_deps:
        roots = [args.root] if args.root else [p.parent for p in args.objects]
        report = check_abi(args.objects, list(dict.fromkeys([*args.include, *roots])), args.root)
        for row in report["objects"]:
            path = Path(row["file"])
            if path.suffix == ".oq":
                data = path.read_bytes()
                if _digest(data) != row["digest"]:
                    raise Error(f"object changed during archiving: {path}")
                yield tuple(row["manifest"]["module"]), data
        return
    # Check each object in isolation. Its dependencies may be shipped separately.
    profile = check_abi([], inventory=True)["profile"]
    lean = (ROOT/"lean-toolchain").read_text().strip().split(":v")[-1]
    snapshot = work/"input.oq"
    for path in args.objects:
        data = path.read_bytes()
        snapshot.write_bytes(data)
        name = _module_path(path, args.root).with_suffix("").parts
        try:
            row = json.loads(invoke([DRIVER, "--read-abi", snapshot, _object_name(path, args.root)]))
            if row["manifest"] is None:
                raise Error("legacy .oq without ABI manifest")
            obj = Object.parse(data, row) if row["index"] is not None else None
            validate_manifest(dict(row, module=list(name)), profile, lean,
                              obj.index["dialect"] if obj else "llq1")
        except Error as exc:
            raise Error(f"{path}: {exc}") from exc
        yield name, data


def write_archive(staged, members):
    """Write a fresh, deterministic archive from members in logical-name order."""
    rows = []
    with zipfile.ZipFile(staged, "w") as out:
        for name, data in members:
            member = _member(name)
            rows.append(dict(module=name, path=member, digest=_digest(data), linkDigest=link_digest(data)))
            out.writestr(zipfile.ZipInfo(member), data)
        manifest = json.dumps(dict(schema=SCHEMA, modules=rows), sort_keys=True, indent=2)
        out.writestr(zipfile.ZipInfo("manifest.json"), manifest + "\n")


def _update(args):
    path = args.archive
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        work = Path(tmp)
        staged = work/"library.aq"
        with ExitStack() as stack:
            old = Archive(path, stack) if path.exists() else None
            members = {}
            for name, data in _objects(args, work):
                if name in members:
                    raise Error(f"duplicate input module {'.'.join(name)}")
                members[name] = data
            names = set(members)
            if old:
                names.update(old.index)
            write_archive(staged, ((key, members[key] if key in members else old.read(key))
                                   for key in sorted(names)))
        staged.replace(path)


def qar(argv):
    parser = argparse.ArgumentParser(prog="qar", allow_abbrev=False,
                                    description="Create or update a ZIP library of LLVQM ABI v1 objects, or list it.")
    parser.add_argument("operation", choices=("rcs", "t"), help="rcs adds or replaces modules, t lists members")
    parser.add_argument("archive", type=Path, metavar="LIBRARY.aq")
    parser.add_argument("objects", type=Path, nargs="*", metavar="INPUT.oq")
    parser.add_argument("--root", type=Path, help="base directory for logical module names")
    parser.add_argument("--bundle-deps", action="store_true", help="include transitive .oq imports")
    parser.add_argument("-I", "--include", action="append", type=Path, default=[], help="dependency search directory")
    args = parser.parse_intermixed_args(argv)
    if args.archive.suffix != ".aq":
        parser.error("expected a library path ending in .aq")
    if args.operation == "t":
        if args.objects or args.root or args.bundle_deps or args.include:
            parser.error("t takes only the archive path")
        with ExitStack() as stack:
            for name in sorted(Archive(args.archive, stack).index):
                print("/".join(name) + ".oq")
    else:
        if not args.objects or any(p.suffix != ".oq" for p in args.objects):
            parser.error("rcs requires one or more .oq inputs")
        if args.include and not args.bundle_deps:
            parser.error("-I requires --bundle-deps")
        _update(args)
    return 0


def _find(name, directories):
    if not name or "/" in name or "\\" in name:
        raise Error(f"expected a library name after -l, got {name!r}")
    filename = f"lib{name}.aq"
    for directory in directories:
        path = directory/filename
        if path.is_file():
            return path
    searched = ", ".join(map(str, directories)) or "(no library directories)"
    raise Error(f"cannot find -l{name} ({filename}) in {searched}. "
                f"Use -L DIR to search the directory containing {filename}, or build it with qar rcs.")


class LibraryPaths:
    """Extend the usual -I directories with a per-invocation library index."""

    def __init__(self, args, stack):
        self.includes = args.include
        self.flags = [arg for p in args.library_dirs for arg in ("-L", str(p))]
        self.flags.extend("-l" + name for name in args.libraries)
        self.providers = {}
        self.files = {}
        self.archives = set()
        work = Path(stack.enter_context(tempfile.TemporaryDirectory())).resolve()
        for name in args.libraries:
            path = _find(name, args.library_dirs or [Path(".")])
            if path in self.archives:
                continue
            self.archives.add(path)
            archive = Archive(path, stack)
            for key in archive.index:
                self.providers.setdefault(key, []).append(archive)
        for i, key in enumerate(self.providers):
            versions = self.providers[key]
            if len({a.links[key] for a in versions}) == 1:
                # For the same link identity prefer an available debug map
                # regardless of whether the stripped copy was named first.
                versions.sort(key=lambda a: (a.links[key] == a.index[key], a.index[key]))
            self.files[key] = str(work/f"{i}.oq")
        self.index = work/"index.json"
        self.index.write_text(json.dumps(list(self.files.items())), encoding="utf-8")

    def __iter__(self):
        return iter(self.includes)

    def _select(self, key, chain):
        from .driver import report
        dest = Path(self.files[key])
        if dest.exists():
            raise Error(f"repeated library request: {chain}")
        data = None
        for archive in self.providers[key]:
            report("import", ".".join(key), "from", archive.path)
            try:
                candidate = archive.read(key)
            except Error as exc:
                raise Error(f"{chain}: {exc}") from exc
            if data is not None and self.providers[key][0].links[key] != archive.links[key]:
                first = self.providers[key][0]
                member = _member(key)
                raise Error(f"conflicting library module: {chain}\n"
                            f"  {first.path}!{member} {first.index[key]}\n"
                            f"  {archive.path}!{member} {archive.index[key]}")
            if data is None:
                data = candidate
        dest.write_bytes(data)

    def _scan(self, command, text, env):
        """Feed verified members to one Lean header traversal, including transitive imports."""
        from .driver import report
        args = [*command, self.index, "--fetch-members"]
        report(*args)
        prefix = "llvqm.member/1 "
        output = []
        # Keep diagnostics out of the request stream. A long import chain
        # can exceed the capacity of a second, unread pipe on failure.
        with tempfile.TemporaryFile("w+", encoding="utf-8") as errors, subprocess.Popen(
                args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=errors,
                env=env, text=True, encoding="utf-8") as child:
            try:
                child.stdin.write(json.dumps(text, ensure_ascii=False) + "\n")
                child.stdin.flush()
                for line in child.stdout:
                    if not line.startswith(prefix):
                        output.append(line)
                        continue
                    key, chain = json.loads(line[len(prefix):])
                    if tuple(key) not in self.providers:
                        raise Error(f"unexpected library request: {chain}")
                    self._select(tuple(key), chain)
                    child.stdin.write("ok\n")
                    child.stdin.flush()
            except BaseException:
                # An integrity failure must not leave Lean waiting for a reply.
                child.kill()
                raise
            if child.wait():
                errors.seek(0)
                raise Error(errors.read().strip() or "archive header scan failed")
        return json.loads("".join(output))

    def resolve(self, command, text, env):
        try:
            plan = self._scan(command, text, env)
        except Error as exc:
            message = str(exc)
            for key, file in self.files.items():
                if file in message:
                    origins = ", ".join(f"{a.path}!{_member(key)}" for a in self.providers[key])
                    message = message.replace(file, origins)
            raise Error(message) from exc
        graphs = plan if isinstance(plan, list) else [plan["graph"]]
        for graph in graphs:
            if graph["requests"]:
                raise Error("incomplete archive header scan")
            for row in graph["modules"]:
                key = tuple(row["module"])
                if row["file"] == self.files.get(key):
                    # Keep setup and hash inputs bound to the checked snapshot.
                    row["archives"] = [str(a.path) for a in self.providers[key]]
                    row["file"] = row["archives"][0] + "!" + _member(key)
        return plan


@contextmanager
def library_paths(args):
    if (args.libraries or args.library_dirs) and hasattr(args, "input"):
        fmt = args.fmt or ("llq" if args.input == "-" else Path(args.input).suffix[1:])
        if fmt not in ("llq", "llc", "lean", "oq"):
            raise Error("-L and -l require .llq or .oq input, .llc or .lean")
    if not args.libraries:
        yield args.include
        return
    with ExitStack() as stack:
        paths = LibraryPaths(args, stack)
        protected = {path.resolve() for path in paths.archives}
        for output in (getattr(args, "output", None), getattr(args, "MF", None)):
            if output and conflicts(output, protected):
                raise Error(f"cannot overwrite a library input: {output}")
        yield paths
