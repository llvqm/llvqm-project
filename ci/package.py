"""Create or verify a reproducible LLVQM source distribution."""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import gzip
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import subprocess
import tarfile
import tempfile
import tomllib
import zlib

BASE = Path(__file__).resolve().parents[1]
VERSION = tomllib.loads((BASE/"lakefile.toml").read_text())["version"]
ROOT = "llvqm-" + VERSION
NAME = ROOT + ".tar.gz"
MANIFEST = "SOURCE.json"
SUPPORTED_IR = ("llvqm.ir/1", "llvqm.ir/2")
INDEX = "ci/source-files.txt"
MAX_SOURCE = 64 * 1024**2
EXECUTABLES = {"bin/llvqm", "bin/qar", "bin/qlink", "bin/qnm", "bin/qobjdump",
               "bin/qsize", "bin/qstrip", "ci/check.sh"}
TOP = {"LICENSE", "NOTICE", "LLVQM.lean", "Main.lean", "Checker.lean", "Tests.lean", "README.md",
       "lean-toolchain", "lakefile.toml", "lake-manifest.json", ".github/workflows/check.yml",
       ".github/workflows/host-matrix.yml"}
FOLDERS = {"Driver", "LLVQM", "proofs", "python", "native", "bin", "ci", "docs", "examples", "profiles", "tests"}
V013_REQUIRED = TOP | EXECUTABLES | {
    "ci/linux_bundle.py", "ci/linux/README.md", "ci/linux/NOTICE.md",
    "ci/linux/libuv/LICENSE", "ci/linux/libuv/LICENSE-extra", "ci/linux/mimalloc/LICENSE",
    "ci/linux/libuv/inet-license.txt", "ci/linux/libuv/tree-license.txt",
    INDEX, "ci/package.py", "ci/check_ux.py", "ci/check_candidate.py", "python/cli.py",
    "python/requirements.txt", "python/requirements-h2.txt", "python/requirements-metrics.txt",
    "proofs/statement_hashes.py", "proofs/statements.json", "proofs/definitions.json",
    "proofs/configuration.json",
    "proofs/Audit.lean", "proofs/lake-manifest.json", "proofs/lean-toolchain", "native/runtime.c", "native/control.c",
    "python/llvqm/control_jit.py",
    "LLVQM/Control/Standalone.lean", "LLVQM/Control/PortableMain.lean",
    "LLVQM/Control/HostMain.lean", "LLVQM/Control/ObjectEntry.lean",
    "python/llvqm/host_aot.py", "tests/test_host_aot.py", "ci/check_host_macos.py",
    "python/llvqm/standalone.py", "python/llvqm/executable.py", "python/llvqm/macos.py", "tests/test_standalone.py",
    "python/llvqm/control_opt.py", "python/llvqm/control_debug.py", "python/llvqm/optimization.py",
    "tests/test_optimization.py",
    "proofs/LLVQMProofs/LogicalLink.lean", "LLVQM/Control/Device.lean",
    "python/llvqm/logical_link.py", "python/llvqm/host_lto.py", "python/llvqm/binutils.py",
    "python/llvqm/response.py", "python/llvqm/control_device.py",
    "python/llvqm/execution_profile.py", "python/llvqm/profile_cost.py",
    "tests/test_logical_link.py", "tests/test_host_lto.py", "tests/test_binutils.py",
    "tests/test_build_systems.py", "tests/test_control_device.py", "tests/test_profile_cost.py",
    "docs/LogicalLTO.md", "docs/HostLTO.md", "docs/Binutils.md", "docs/BuildSystems.md",
    "docs/ControlDevices.md", "docs/ProfileCost.md",
    "ci/check_hosts.py", "ci/host_trials.py", "ci/host_image.py", "ci/host_sdk.sh", "ci/check_gcc.py",
    "tests/test_host_image.py", "tests/test_host_matrix.py", "tests/test_gcc.py", "tests/test_reproducible.py",
    "docs/HostMatrix.md", "docs/GCC.md",
    *("examples/qlink/matrix/" + n for n in ("Main.llq", "Decision.lean", "Feedback.llq")),
    *("examples/gcc/" + n for n in ("Main.llc", "Parity.llc", "Reuse.llc", "Main.c", "Parity.c",
                                    "Parity.h", "Reuse.c")),
    *("examples/qlink/lto/" + name for name in ("Prep.llq", "Read.llq", "Prep2.llq", "Read2.llq",
                                               "HostRead.llq", "Start.llqir", "EntryLoop.llqir")),
    *("examples/qlink/" + name for name in ("CMakeLists.txt", "build.ninja", "graph.py",
                                           "link.rsp", "members.txt", "Makefile")),
    "examples/device/bell.llq", "examples/device/feedback.llq",
    "examples/cost/h2-calibration.json", "examples/cost/h2-noise.json",
    "examples/qlink/host/Decide.lean", "examples/qlink/host/Hit.llq",
    "native/qlink.c", "python/llvqm/qlink.py", "python/llvqm/abi.py", "python/llvqm/deps.py",
    "python/llvqm/archive.py", "tests/test_archive.py", "python/llvqm/driver.py", "tests/test_driver.py",
    "python/llvqm/entries.py",
    "LLVQM/Warnings.lean", "python/llvqm/warnings.py", "examples/warnings.llq", "tests/test_warnings.py",
    "python/llvqm/debug_info.py", "tests/test_debug_info.py",
    "LLVQM/Expansion.lean", "LLVQM/Control/Inspection.lean", "python/llvqm/inspection.py",
    "python/llvqm/diagnostics.py", "tests/test_inspection.py", "docs/Inspection.md",
    "LLVQM/Object.lean", "python/llvqm/objects.py", "tests/test_objects.py", "docs/Objects.md",
    "python/llvqm/machine.py", "tests/test_machine.py",
    "python/llvqm/report.py", "python/llvqm/artifacts.py", "python/llvqm/build.py",
    "tests/test_package.py", "tests/test_release.py", "tests/ux/paths.json", "examples/order.llq", "examples/bell.llq",
    *("python/llvqm/web/report."+ext for ext in ["html", "js", "css"]),
    *("profiles/"+key+".json" for key in ["kingston", "forte", "h2"]),
}
REQUIRED = V013_REQUIRED | {
    "ci/native_smoke.sh", "tests/test_native_bundle.py", "docs/NativeDistribution.md",
    "ci/native_compat.py", "ci/compatibility/v0.1.3.json", "tests/test_native_compat.py",
    "docs/NativeCompatibility.md",
    "ci/native_qualification.py", ".github/workflows/native.yml", "tests/test_native_qualification.py",
    "Driver/Help.txt", "Driver/Commands.txt", "tests/test_native_driver.py", "ci/native_bundle.py", "native/inventory.c",
    *("Driver/"+name+".lean" for name in (
        "ABI", "AdaptiveGraph", "AdaptiveOps", "AdaptiveRead", "Archive", "Arguments",
        "Artifact", "Base64", "Beam", "Binutils", "Breakpoint", "BuildCommand",
        "BuildMetrics", "BuildOutput", "BuildPlan", "BuildReport", "BuildShot",
        "BuildText", "CheckIsa", "Checkpoint", "Circuit", "CommandOptions",
        "Companion", "Comparison", "Compile", "ControlCells", "ControlData",
        "ControlLink", "ControlORC", "ControlPass", "ControlQIR", "ControlRead",
        "ControlSDK", "ControlText", "ControlUnits", "Cuda", "DSLExport",
        "DebugReplay", "Dependencies", "DeviceDriver", "DeviceFailure", "DeviceFile",
        "DeviceIsa", "DeviceLower", "DeviceProfile", "DeviceSchedule", "DeviceSearch",
        "DeviceTrial", "Diagnostics", "Executable", "FloatText", "Frequency", "H2",
        "H2Read", "Hash", "HostLTO", "HostLink", "Input", "Inputs", "Inspection",
        "Ionq", "JointRoute", "Kingston", "LLVM", "Libraries", "LinkTarget",
        "LogicalLink", "Lower", "Manifest", "Modules", "Native", "ORC", "Object",
        "OpenQasm", "OptLog", "Optimize", "PhysicalRead", "Placement",
        "PlacementCost", "Plans", "Policy", "Profile", "QIR", "QIRRead", "QJIT",
        "Qasm", "QasmExpand", "QasmExpr", "QasmGate", "QasmRead", "Qpy", "QpyBytes",
        "QpyControl", "QpyHeader", "QpyOperation", "QpyRead", "QpyWrite", "Quantize",
        "Readback", "Reduction", "ReportPath", "Rewrites", "Route", "Run", "Runtime",
        "RustLink", "Sampling", "Selection", "Source", "SourceMap", "Stages",
        "Structured", "Temps", "Tool", "VerifyBuild", "VerifyDevice", "Warnings",
        "Zip",
    )),
    ".github/workflows/macos-rehearsal.yml", ".github/workflows/macos-distribution.yml",
    "ci/native_release.py", "ci/macos_ci.py", "ci/macos/Distribution.md",
    "tests/test_macos_ci.py", "tests/test_native_release.py",
    "LLVQM/SourceCheck.lean", "proofs/LLVQMProofs/Equations.lean",
    "ci/macos_rehearsal.py", "ci/macos_notary.py", "ci/macos_distribution.py",
    "tests/test_macos_rehearsal.py", "tests/test_macos_distribution.py", "ci/macos/Rehearsal.md",
    "ci/linker_bundle.py", "ci/macos/README.md", "python/llvqm/rust_link.py", "python/llvqm/control_runtime.py",
    "native/qlink/Cargo.toml", "native/qlink/Cargo.lock", "native/qlink/rust-toolchain.toml",
    *("native/qlink/src/" + name + ".rs" for name in ("main", "execute", "image", "lto", "plan")),
}


TOP.update({".github/workflows/macos-rehearsal.yml", ".github/workflows/native.yml",
            ".github/workflows/macos-distribution.yml"})
EXECUTABLES.add("ci/native_smoke.sh")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def allowed(name):
    path = PurePosixPath(name)
    return (not path.is_absolute() and path.as_posix() == name and "\\" not in name
            and bool(path.parts) and not {"..", ".lake", ".venv", ".git", "__pycache__"} & set(path.parts)
            and path.suffix not in {".pyc", ".pyo"}
            and (name in TOP or path.parts[0] in FOLDERS)
            and path.parts[:2] != ("docs", "releases"))


def _sources():
    original, legacy = None, False
    if (BASE/".git").exists():
        raw = subprocess.check_output(["git", "ls-files", "-z"], cwd=BASE)
        names = {p.decode() for p in raw.split(b"\0") if p and allowed(p.decode())}
    elif (BASE/MANIFEST).exists():
        # Preserve the original manifest even after building in the extracted tree.
        original = (BASE/MANIFEST).read_bytes()
        inventory = json.loads(original)
        names = set(inventory["files"])
        legacy = "supportedIR" not in inventory and inventory.get("version") == "0.1.3"
    elif (BASE/INDEX).is_file():
        # GitHub's automatic archives have no Git database or generated manifest.
        # Only collect known sources, even if new files have appeared in the tree.
        paths = (BASE/INDEX).read_text(encoding="utf-8").splitlines()
        if paths != sorted(set(paths)) or not all(map(allowed, paths)):
            raise ValueError(f"invalid export file list in {INDEX}")
        names = set(paths)
    else:
        raise ValueError(f"expected a Git checkout, a distribution with {MANIFEST}, "
                         f"or an exported tree with {INDEX}")
    required = V013_REQUIRED if legacy else REQUIRED
    if not required <= names:
        raise ValueError(f"missing required sources: {sorted(required - names)}")
    return sorted(names), original, legacy


def source_names():
    return _sources()[0]


def source_files():
    files = {}
    names, original, legacy = _sources()
    for name in names:
        path = BASE/name
        if not allowed(name) or path.is_symlink() or path.resolve() != path or not path.is_file():
            raise ValueError(f"expected regular source file: {name}")
        files[name] = path.read_bytes()
    manifest = dict(schema="llvqm.source/1", version=VERSION, ir=SUPPORTED_IR[0],
                    files={name: sha(data) for name, data in files.items()})
    if legacy:
        if files[INDEX].decode().splitlines() != names:
            raise ValueError("legacy source inventory mismatch with export list")
    else:
        manifest["supportedIR"] = SUPPORTED_IR
    files[MANIFEST] = (json.dumps(manifest, sort_keys=True, indent=2) + "\n").encode()
    if original is not None and original != files[MANIFEST]:
        raise ValueError("extracted source inventory mismatch")
    return files


def _mode(name):
    return 0o755 if name in EXECUTABLES else 0o644


def write_payload(dest, root, files, executables):
    """Pack only the named byte strings with canonical ordering, modes and timestamps."""
    with dest.open("wb") as out, gzip.GzipFile(
            filename="", mode="wb", compresslevel=9, mtime=0, fileobj=out) as stream:
        with tarfile.open(mode="w", fileobj=stream, format=tarfile.PAX_FORMAT) as tar:
            for name, data in sorted(files.items()):
                entry = tarfile.TarInfo(root+"/"+name)
                entry.size = len(data)
                entry.mode = 0o755 if name in executables else 0o644
                tar.addfile(entry, io.BytesIO(data))


def write(dest):
    files = source_files()
    if dest.suffixes[-2:] != [".tar", ".gz"]:
        raise ValueError("expected an output ending in .tar.gz")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        staged = Path(tmp)/NAME
        write_payload(staged, ROOT, files, EXECUTABLES)
        check(staged)
        staged.replace(dest)
    return sha(dest.read_bytes())


class Member(tarfile.TarInfo):
    """Refuse extension records at their header. tarfile would read the whole
    record before a caller sees its size, and neither archive contains one."""
    @classmethod
    def fromtarfile(cls, tar):
        start = tar.fileobj.tell()
        kind = tar.fileobj.read(tarfile.BLOCKSIZE)[156:157]
        if kind not in (b"", tarfile.REGTYPE, tarfile.AREGTYPE, tarfile.DIRTYPE):
            raise ValueError(f"unexpected archive member type {kind!r}")
        tar.fileobj.seek(start)
        return super().fromtarfile(tar)


@contextmanager
def reading(archive, limit):
    """Open an untrusted .tar.gz that may expand to at most `limit` bytes."""
    try:
        with gzip.open(archive) as stream, tempfile.TemporaryFile() as plain:
            while chunk := stream.read(1024**2):
                if plain.tell() + len(chunk) > limit:
                    raise ValueError("archive size limit exceeded")
                plain.write(chunk)
            plain.seek(0)
            with tarfile.open(fileobj=plain, mode="r:", tarinfo=Member) as tar:
                yield tar
    except (EOFError, RecursionError, zlib.error) as exc:
        raise ValueError(f"damaged archive {archive}: {exc}") from exc


def check(archive):
    """Match every path, mode and byte to this source tree, including the inventory."""
    expected = source_files()
    seen = set()
    with reading(archive, MAX_SOURCE) as tar:
        for entry in tar:
            name = entry.name.removeprefix(ROOT+"/")
            if (entry.name != ROOT+"/"+name or name in seen or name not in expected
                    or not entry.isfile() or entry.mode != _mode(name) or entry.size != len(expected[name])):
                raise ValueError(f"unexpected source archive member: {entry.name}")
            if tar.extractfile(entry).read() != expected[name]:
                raise ValueError(f"archive content mismatch: {name}")
            seen.add(name)
    if seen != expected.keys():
        raise ValueError(f"missing archive files: {sorted(expected.keys() - seen)}")
    return sha(archive.read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, nargs="?", default=BASE/"dist"/NAME)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="compare an existing archive to these sources")
    mode.add_argument("--list", action="store_true", help="print the source paths for an exported tree")
    args = parser.parse_args()
    try:
        if args.list:
            print(*source_names(), sep="\n")
            return
        checksum = (check if args.check else write)(args.path)
        print(checksum, args.path)
    except (OSError, ValueError, tarfile.TarError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
