"""Build with an explicit macOS Lean SDK without executing target binaries."""
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import tempfile

from . import host_aot
from .core import Error, ToolUnavailable, invoke, invoke_parallel
from .driver import report


def archive_paths(sdk, *, minimal):
    """The SDK archive order is also used for probe-free linker previews."""
    names = ("leancpp", "Init", "Std", "Lean", "leanrt", "cadical", "Lake", "LeanExport")
    files = [sdk/"lib/lean"/f"lib{name}.a" for name in names]
    if minimal:
        files.insert(0, sdk/"lib/lean"/host_aot.MINIMAL_INIT)
    files.extend(sdk/"lib"/f"lib{name}.a" for name in ("gmp", "uv", "ssl", "crypto"))
    return files


def libraries(sdk, arch, *, portable=False):
    """Use the target's copies of the static libraries selected by Lean 4.36."""
    version = sdk/"include/lean/version.h"
    if not version.is_file():
        raise Error(f"missing {arch} Lean headers at {version}")
    header = version.read_text(encoding="utf-8")
    expected = host_aot._toolchain().split(":v")[-1]
    if f'#define LEAN_VERSION_STRING "{expected}"' not in header:
        raise Error(f"{version}: expected Lean {expected}")
    if f'#define LEAN_PLATFORM_TARGET "{arch}-apple-darwin' not in header:
        raise Error(f"{version}: expected macOS SDK for {arch}")
    # Satisfy lean_initialize before libleancpp can pull in the compiler.
    # This archive is optional, and must match the requested CPU as well.
    minimal = sdk/"lib/lean"/host_aot.MINIMAL_INIT
    files = archive_paths(sdk, minimal=portable and minimal.is_file())
    for path in files:
        if not path.is_file():
            raise Error(f"missing {arch} static library {path}")
    slices = invoke_parallel((["lipo", "-archs", path], "") for path in files)
    for path, result in zip(files, slices, strict=True):
        if arch not in result.split():
            raise Error(f"{path}: missing {arch} slice")
    return files


def _fingerprint(compiler):
    """Identify the actual tool behind xcrun, including in-place upgrades."""
    path = invoke(["xcrun", "--sdk", "macosx", "--find", "clang"]).strip()
    with open(path, "rb") as f:
        binary = hashlib.file_digest(f, "sha256").hexdigest()
    sdk = invoke(["xcrun", "--sdk", "macosx", "--show-sdk-path"]).strip()
    config = ["llvqm.macos-object/1", path, binary, invoke([*compiler, "--version"]),
              sdk, host_aot._toolchain(), *map(str, compiler)]
    return hashlib.sha256(json.dumps(config).encode()).digest()


def _restore(slot, key, obj):
    """Use a private copy of exactly the bytes we checked."""
    try:
        if slot.is_symlink() or not slot.is_file():
            return False
        record = slot.read_bytes()
    except OSError:
        return False
    data = record[64:]
    if not data or record[:32] != key or hashlib.sha256(data).digest() != record[32:64]:
        return False
    obj.write_bytes(data)
    return True


def _publish(slot, key, obj):
    # One slot per CPU and Lake member. Concurrent links can replace a
    # complete entry, never observe another build's half-written object.
    try:
        data = obj.read_bytes()
        slot.parent.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=slot.parent) as tmp:
            staged = Path(tmp)/"object"
            staged.write_bytes(key + hashlib.sha256(data).digest() + data)
            staged.replace(slot)
    except OSError:
        pass  # A read-only SDK still supports linking.


def _portable_sources(sources):
    """Select Lake's transitive imports of the closed data driver.

    Only select members of the archive we already have. The paths inside
    a setup file may still point to the SDK's original build directory.
    """
    root = host_aot.BUILD/"ir"
    try:
        setup = json.loads((root/"LLVQM/Control/PortableMain.setup.json").read_bytes())
        imports = setup["importArts"]
        if (setup["name"] != "LLVQM.Control.PortableMain" or not isinstance(imports, dict)
                or "LLVQM.Control.Standalone" not in imports):
            return sources
        required = {root/("/".join(name.split(".")) + ".c") for name in imports}
    except (OSError, ValueError, TypeError, KeyError):
        return sources
    if not required.issubset(sources.values()):
        return sources
    return {i: src for i, src in sources.items() if src in required}


def target_archive(compiler, work, arch, *, portable=False):
    # Lake records the actual library members. Scanning all cached C files
    # would pick up obsolete units, other backends or the compiler's own main.
    response = Path(str(host_aot.ARCHIVE) + ".rsp")
    if not response.is_file():
        raise Error("missing LLVQM archive inputs, run lake build LLVQM:static")
    members = shlex.split(response.read_text(encoding="utf-8"))
    if not members or not all(s.endswith(".c.o.export") for s in members):
        raise Error(f"unexpected LLVQM archive member list: {response}")
    cc = [*compiler, "-O2"]
    cache = host_aot.BUILD/f"llvqm-macos-{arch}"
    fingerprint = None
    if os.environ.get("LLVQM_MACOS_CACHE") != "0" and not cache.is_symlink():
        try:
            fingerprint = _fingerprint(cc)
        except (OSError, Error):
            pass  # No reliable identity. Compile every member as usual.

    sources = {i: host_aot.ROOT / name.removesuffix(".o.export") for i, name in enumerate(members)}
    if portable:
        sources = _portable_sources(sources)
    # Preserve member order and cache slots across portable and host links.
    objects = [work/f"sdk{i}.o" for i in sources]
    pending = []
    if fingerprint is not None:
        # Ask the same compiler to resolve all nested headers and macros.
        # On a miss compile this snapshot, not a second read of the inputs.
        invoke_parallel(([*cc, "-E", src, "-o", obj.with_suffix(".i")], "")
                        for src, obj in zip(sources.values(), objects))
        for obj in objects:
            snapshot = obj.with_suffix(".i")
            h = hashlib.sha256(fingerprint)
            h.update(snapshot.read_bytes())
            if not _restore(cache/(obj.name+".cache"), h.digest(), obj):
                pending.append((snapshot, obj, h.digest()))
    else:
        pending = [(src, obj, None) for src, obj in zip(sources.values(), objects)]
    # Lake lists the large Lower and Frontend modules near the end. Start
    # expensive compilations early, retaining Lake's original archive order.
    pending.sort(key=lambda item: item[0].stat().st_size, reverse=True)
    invoke_parallel(([*cc, "-c", src, "-o", obj], "") for src, obj, _ in pending)
    for _, obj, key in pending:
        if key is not None:
            _publish(cache/(obj.name+".cache"), key, obj)
    report("qlink", "runtime", arch, "reused", len(objects)-len(pending), "compiled", len(pending))
    archive = work/host_aot.ARCHIVE.name
    invoke(["xcrun", "ar", "rcs", archive, *objects])
    return archive


def commands(sdk, arch, minimum):
    """Describe the target tools without spawning them for -###."""
    compiler = ["xcrun", "--sdk", "macosx", "clang", "-arch", arch, f"-mmacosx-version-min={minimum}",
                "-ffp-contract=off", "-fvisibility=hidden", "-I", sdk/"include"]
    flags = ["-lc++", "-Wl,-dead_strip", "-Wl,-fatal_warnings"]
    return compiler, flags


def tools(work, sdk, arch, minimum, *, portable=False):
    for name in ("xcrun", "lipo"):
        if not shutil.which(name):
            raise ToolUnavailable(f"missing {name} on PATH for macOS {arch}. "
                                  "Install the Xcode command line tools or check PATH.")
    libs = libraries(sdk, arch, portable=portable)
    compiler, flags = commands(sdk, arch, minimum)
    archive = target_archive(compiler, work, arch, portable=portable)
    return compiler, [archive, *libs], flags, os.environ.copy()


def explain(error, arch, minimum):
    # ld may print a warning for every incompatible archive member.
    versions = re.findall(r"(\w+\.a)\[.*?was built for newer 'macOS' version \(([\d.]+)\)", str(error))
    versions += re.findall(r"([\w.-]+\.a)\([^)]+\) has version ([\d.]+), which is newer than target minimum",
                           str(error))
    if not versions:
        return error
    required = ", ".join(f"{name} requires {v}" for name, v in sorted(set(versions)))
    hint = "raise the deployment target or change SDK"
    if any(name == host_aot.ARCHIVE.name for name, _ in versions):
        hint += f'. Use --lean-sdk DIR for {arch} to rebuild the LLVQM runtime at the requested minimum'
    return Error(f"{arch} macOS {minimum}: {required}, {hint}")
