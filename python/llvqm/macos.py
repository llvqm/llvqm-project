"""Build with an explicit macOS Lean SDK without executing target binaries."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shlex
import shutil

from . import host_aot
from .core import Error, ToolUnavailable, invoke


def libraries(sdk, arch):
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
    names = ("leancpp", "Init", "Std", "Lean", "leanrt", "cadical", "Lake", "LeanExport")
    files = [sdk/"lib/lean"/f"lib{name}.a" for name in names]
    files.extend(sdk/"lib"/f"lib{name}.a" for name in ("gmp", "uv", "ssl", "crypto"))
    for path in files:
        if not path.is_file():
            raise Error(f"missing {arch} static library {path}")
        if arch not in invoke(["lipo", "-archs", path]).split():
            raise Error(f"{path}: missing {arch} slice")
    return files


def target_archive(compiler, work):
    # Lake records the actual library members. Scanning all cached C files
    # would pick up obsolete units, other backends or the compiler's own main.
    response = Path(str(host_aot.ARCHIVE) + ".rsp")
    if not response.is_file():
        raise Error("missing LLVQM archive inputs, run lake build LLVQM:static")
    members = shlex.split(response.read_text(encoding="utf-8"))
    if not members or not all(s.endswith(".c.o.export") for s in members):
        raise Error(f"unexpected LLVQM archive member list: {response}")

    def compile_one(pair):
        i, name = pair
        src = host_aot.ROOT / name.removesuffix(".o.export")
        obj = work/f"sdk{i}.o"
        invoke([*compiler, "-O2", "-c", src, "-o", obj])
        return obj

    with ThreadPoolExecutor(max_workers=4) as pool:
        objects = list(pool.map(compile_one, enumerate(members)))
    archive = work/host_aot.ARCHIVE.name
    invoke(["xcrun", "ar", "rcs", archive, *objects])
    return archive


def commands(sdk, arch, minimum):
    """Describe the target tools without spawning them for -###."""
    compiler = ["xcrun", "--sdk", "macosx", "clang", "-arch", arch, f"-mmacosx-version-min={minimum}",
                "-ffp-contract=off", "-fvisibility=hidden", "-I", sdk/"include"]
    flags = ["-lc++", "-Wl,-dead_strip", "-Wl,-fatal_warnings"]
    return compiler, flags


def tools(work, sdk, arch, minimum):
    for name in ("xcrun", "lipo"):
        if not shutil.which(name):
            raise ToolUnavailable(f"missing {name} on PATH for macOS {arch}. "
                                  "Install the Xcode command line tools or check PATH.")
    libs = libraries(sdk, arch)
    compiler, flags = commands(sdk, arch, minimum)
    archive = target_archive(compiler, work)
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
