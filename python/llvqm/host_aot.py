"""Compile and statically link trusted Lean hosts.

Only generated C and its dependency record cross the build boundary. This
directory is a build intermediate, not a portable IR or a public object ABI.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import sys
import tempfile

from .artifacts import strict_json
from .core import (BUILD, DRIVER, ROOT, Error, ToolUnavailable, _lean_body, _lean_env,
                   _object_name, _source_order, invoke, invoke_parallel)

ARCHIVE = BUILD / "lib/libllvqm_LLVQM.a"
RUNNER = "LLVQMHostMain"


def _digest(data):
    return hashlib.sha256(data).hexdigest()


def _toolchain():
    return (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()


def _compile(work, dest, sources, env):
    """Compile only dependencies of the selected control source, in import order."""
    paths = list(map(Path, sources))
    entry = paths[0]
    if entry.suffix not in (".llc", ".llq") or any(p.suffix != ".lean" for p in paths[1:]):
        raise Error("expected one .llc or .llq entry and Lean helper modules")
    mode = entry.suffix[1:]
    texts = [p.read_text(encoding="utf-8") for p in paths]
    texts[0] = _lean_body(texts[0], entry, classical=mode == "llc", control=True)
    names = [_object_name(p, None) for p in paths]
    if any(p.stem == RUNNER for p in paths):
        raise Error(f"reserved driver module {RUNNER}")
    headers = [(name, [str(p), text]) for name, p, text in zip(names, paths, texts, strict=True)]
    deps = json.loads(invoke([DRIVER, "--source-deps"], json.dumps(headers), env))
    order = _source_order(paths, deps)
    needed = {0}
    for i in reversed(order):
        if i in needed:
            needed.update(deps[i])
    units = []

    def emit(name, body, imports, original=None):
        src = work / f"{name}.lean"
        src.write_text(body, encoding="utf-8")
        code = dest / f"unit{len(units)}.c"
        try:
            invoke(["lean", "-DElab.async=false", "--root", work, "-o", src.with_suffix(".olean"),
                    "-c", code, src], env=env)
        except Error as exc:
            if original is None:
                raise
            raise Error(str(exc).replace(str(src), str(original))) from exc
        units.append(dict(module=name, imports=imports, sha256=_digest(code.read_bytes())))

    for i in order:
        if i not in needed:
            continue
        body = texts[i]
        if i == 0:
            body = invoke([DRIVER, "--prepare-control-module", mode, entry], body, env)
        else:
            invoke([DRIVER, "--check-imports", paths[i]], body, env)
        emit(paths[i].stem, body, [paths[j].stem for j in deps[i]], paths[i])
    # Let Lean generate its own main, module initializers and reference counting.
    # No callback or generated symbol is resolved by its type or C spelling.
    emit(RUNNER, f"""import LLVQM.Control.Standalone
import {names[0]}
def main (args : List String) : IO UInt32 :=
  LLVQM.Control.Standalone.run ({names[0]}.controlProgram ()) args
""", [entry.stem])
    return dict(toolchain=_toolchain(), units=units)


def generate(entry, helpers, destination):
    """Leave no Lean sources, oleans or target objects in the transfer directory."""
    destination = Path(destination)
    if destination.exists():
        raise Error(f"host output already exists: {destination}")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination.parent) as tmp:
        work = Path(tmp).resolve()
        dest = work / "transfer"
        dest.mkdir()
        env = _lean_env([str(work)])
        # Do not accidentally resolve imports against an old user's build.
        env["LEAN_PATH"] = os.pathsep.join((str(BUILD / "lib/lean"), str(work)))
        manifest = _compile(work, dest, [entry, *helpers], env)
        (dest / "modules.json").write_text(json.dumps(manifest, sort_keys=True) + "\n", encoding="utf-8")
        dest.rename(destination)
    return manifest


def _read(directory):
    manifest = strict_json((directory / "modules.json").read_bytes())
    if not isinstance(manifest, dict) or manifest.get("toolchain") != _toolchain():
        raise Error("host code needs the same Lean toolchain")
    units = manifest.get("units")
    if not isinstance(units, list) or len(units) < 2:
        raise Error("missing host modules")
    seen = set()
    for i, row in enumerate(units):
        if not isinstance(row, dict) or not isinstance(row.get("module"), str):
            raise Error("invalid host module")
        name, imports = row["module"], row.get("imports")
        if (not name or name in seen or not isinstance(imports, list)
                or not all(isinstance(dep, str) and dep in seen for dep in imports)
                or (name == RUNNER) != (i == len(units)-1)
                or (name == RUNNER and imports != [units[i-1]["module"]])):
            raise Error(f"invalid host dependency order at {name}")
        path = directory / f"unit{i}.c"
        if not path.is_file():
            raise Error(f"missing generated C for {name}: {path}")
        data = path.read_bytes()
        if _digest(data) != row.get("sha256"):
            raise Error(f"generated C mismatch for {name}")
        seen.add(name)
        yield data


def _link(directory, output, compiler, libraries, flags, env):
    """Use the verified bytes, including when the transfer tree is writable."""
    directory, output = Path(directory), Path(output)
    if (output.resolve().is_relative_to(directory.resolve())
            or any(output.resolve() == lib.resolve() for lib in libraries)):
        raise Error(f"host output conflicts with link input: {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        work = Path(tmp).resolve()
        compile_units(work, _read(directory), compiler, libraries, flags, env)
        (work/"program").replace(output)


def compile_units(work, units, compiler, libraries, flags, env):
    """The caller owns a fresh staging directory and publishes on success."""
    sources = []
    for i, data in enumerate(units):
        src = work/f"unit{i}.c"
        src.write_bytes(data)
        sources.append(src)
    cc = [*compiler, "-O2", "-ffp-contract=off"]
    tail = [*libraries, *flags, "-o", work/"program"]
    if len(sources) == 1:
        invoke([*cc, *sources, *tail], env=env)
        return
    objects = [src.with_suffix(".o") for src in sources]
    invoke_parallel((([*cc, "-c", src, "-o", obj], "") for src, obj in zip(sources, objects)), env)
    invoke([*compiler, *objects, *tail], env=env)


MINIMAL_INIT = "libinitialize_minimal.a"


def _portable_init(env, sysroot=None):
    """Use Lean's reduced initializer only for our closed data-only driver.

    The regular leanc link flags still provide the runtime and all transitive
    dependencies. Older installations can link with the full initializer.
    """
    prefix = env.get("LEAN_SYSROOT") or sysroot
    if not prefix:
        try:
            prefix = invoke(["lean", "--print-prefix"], env=env).strip()
        except (Error, OSError):
            return None
    if prefix and Path(prefix).is_absolute():
        path = Path(prefix)/"lib/lean"/MINIMAL_INIT
        if path.is_file():
            return path
    return None


def native_tools(archive, minimum=None, *, portable=False, sysroot=None):
    archive = Path(archive).resolve()
    if not archive.is_file():
        raise ToolUnavailable(f"missing LLVQM static library {archive}, run lake build LLVQM:static")
    leanc = shutil.which("leanc")
    if not leanc:
        raise ToolUnavailable("linking generated Lean C requires leanc on PATH. "
                              f"Install {_toolchain()} and add its bin directory to PATH.")
    env = dict(os.environ, ELAN_TOOLCHAIN=_toolchain())
    env.pop("LEAN_PATH", None)
    flags = []
    if sys.platform == "darwin":
        # Leanc otherwise writes a deployment target of 99.0 into the Mach-O.
        if minimum:
            env["MACOSX_DEPLOYMENT_TARGET"] = minimum
        env.setdefault("MACOSX_DEPLOYMENT_TARGET", ".".join(platform.mac_ver()[0].split(".")[:2]))
        flags.append("-Wl,-fatal_warnings")
    libraries = [archive]
    if portable and (init := _portable_init(env, sysroot)):
        libraries.append(init)
    return [leanc], libraries, flags, env


def link(directory, output, *, archive=ARCHIVE):
    """Link for the native Lean SDK. Never replace a working file on failure."""
    _link(directory, output, *native_tools(archive))
