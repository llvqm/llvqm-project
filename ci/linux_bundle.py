"""Build and check the supplementary Linux x86_64 archive from exact source bytes."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

import package

ROOT = package.ROOT + "-linux-x86_64"
NAME = ROOT + ".tar.gz"
MANIFEST = "BUNDLE.json"
RECIPE = "ci/linux_bundle.py"
KERNEL = ".lake/build/bin/llvqm"
CHECKER = ".lake/build/bin/llvqm-checker"
CONTROL_ARCHIVE = ".lake/build/lib/libllvqm_LLVQM.a"
PORTABLE_DRIVER = ".lake/build/ir/LLVQM/Control/PortableMain.c"
HOST_DRIVER = ".lake/build/ir/LLVQM/Control/HostMain.c"
EXECUTABLES = {KERNEL, CHECKER} | {p for p in package.EXECUTABLES if p.startswith("bin/")}
EXAMPLES = ("bell", "order", "adaptive", "choose")
NOTICES = ("NOTICE.md", "libuv/LICENSE", "libuv/LICENSE-extra", "libuv/tree-license.txt",
           "libuv/inet-license.txt", "mimalloc/LICENSE")
LEAN_LICENSES = ("LICENSE", "LICENSES")
REFERENCE = f"v{package.VERSION}-linux-x86_64-candidate.json"
SMOKE_LOG = "smoke.log"
MAX_MEMBER = 256 * 1024**2
MAX_TOTAL = 512 * 1024**2
MAX_MANIFEST = 4 * 1024**2


def file_hash(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def index(source, version=package.VERSION):
    """Read the manifest of a source archive checked against a trusted reference."""
    with package.reading(source, package.MAX_SOURCE) as tar:
        member = tar.getmember(f"llvqm-{version}/{package.MANIFEST}")
        require(member.isfile() and 0 < member.size <= MAX_MANIFEST, "invalid source inventory size")
        raw = tar.extractfile(member).read()
    data = json.loads(raw)
    require(data["schema"] == "llvqm.source/1" and data["version"] == version,
            "unexpected source identity")
    return package.sha(raw), data["files"]


def payload_paths(sources):
    copied = {path for path in sources if path.split("/")[0] in
              {"bin", "python", "examples", "profiles", "native"} or path in
              {"LICENSE", "NOTICE", "lean-toolchain", "lakefile.toml", "ci/check_ux.py", "tests/ux/paths.json"}}
    modules = {".lake/build/lib/lean/" + path[:-5] + suffix for path in sources
               if path.endswith(".lean") and (path == "LLVQM.lean" or path.startswith("LLVQM/"))
               for suffix in (".olean", ".ilean")}
    # Keep historical bundle inventories readable. The public version 2
    # linker additionally needs the compiled LLVQM runtime for leanc.
    if "python/llvqm/standalone.py" in sources:
        modules.add(CONTROL_ARCHIVE)
    if "LLVQM/Control/PortableMain.lean" in sources:
        modules.add(PORTABLE_DRIVER)
    if "LLVQM/Control/HostMain.lean" in sources:
        modules.add(HOST_DRIVER)
    require(all(package.allowed(p) for p in copied) and "bin/llvqm" in copied and modules,
            "invalid source inventory for Linux")
    return copied, modules


def binaries(sources):
    """Releases up to 0.1.2 had the checker inside the main executable."""
    return [KERNEL, CHECKER] if "Checker.lean" in sources else [KERNEL]


def identity(commit, source_hash, inventory, sources, version=package.VERSION):
    require(re.fullmatch(r"[0-9a-f]{40}", commit), "expected a full Git commit")
    return dict(schema="llvqm.linux/1", version=version, platform="linux-x86_64",
                commit=commit, sourceArchive=source_hash, sourceInventory=inventory,
                recipe=RECIPE, recipeHash=sources[RECIPE])


def inspect(archive, source, commit, *, version=package.VERSION):
    """Check every path, byte digest, executable mode and source link without executing the payload."""
    historical = version == "0.1.0"
    root = f"llvqm-{version}-linux-x86_64"
    inventory, sources = index(source, version)
    copied, modules = payload_paths(sources)
    expected = copied | modules | {*binaries(sources), "README.md"}
    expected.update(f"examples/{case}.llqir" for case in EXAMPLES)
    expected.update("third-party/lean/" + path for path in LEAN_LICENSES)
    if not historical:
        expected.update("third-party/" + path for path in NOTICES)
        expected.add(MANIFEST)
    files = {}
    record = None
    with package.reading(archive, MAX_TOTAL) as tar:
        for member in tar:
            require(0 <= member.size <= MAX_MEMBER, "Linux bundle size limit exceeded")
            name = member.name.removeprefix(root + "/")
            if historical and member.isdir() and (member.name == root or (
                    member.name == root + "/" + name and any(p.startswith(name + "/") for p in expected))):
                continue
            require(member.name == root + "/" + name and name in expected and name not in files
                    and member.isfile() and member.size > 0
                    and member.mode == (0o755 if name in EXECUTABLES else 0o644),
                    f"unexpected bundle member or mode: {member.name}")
            with tar.extractfile(member) as stream:
                if name == MANIFEST:
                    require(member.size <= MAX_MANIFEST, "Linux inventory size limit exceeded")
                    data = stream.read()
                    record = json.loads(data)
                    files[name] = package.sha(data)
                else:
                    digest = hashlib.sha256()
                    if name in (KERNEL, CHECKER):
                        header = stream.read(20)
                        require(header[:6] == b"\x7fELF\x02\x01" and header[18:20] == b"\x3e\x00",
                                "expected a little-endian x86_64 ELF executable")
                        digest.update(header)
                    for chunk in iter(lambda: stream.read(1024**2), b""):
                        digest.update(chunk)
                    files[name] = digest.hexdigest()
    require(files.keys() == expected, f"missing bundle members: {sorted(expected - files.keys())}")
    for path in copied:
        require(files[path] == sources[path], f"source differs: {path}")
    if not historical:
        for path in NOTICES:
            require(files["third-party/" + path] == sources["ci/linux/" + path],
                    f"notice differs: {path}")
        manifest = identity(commit, file_hash(source), inventory, sources, version)
        manifest["files"] = {k: v for k, v in files.items() if k != MANIFEST}
        require(record == manifest, "Linux inventory, commit, recipe or source digest differs")
    return files


def environment():
    env = dict(os.environ, LLVQM_PYTHON=sys.executable, PYTHONDONTWRITEBYTECODE="1")
    for key in ("LLVQM_ROOT", "LLVQM_OVERRIDE", "LEAN_PATH", "PYTHONPATH"):
        env.pop(key, None)
    return env


def assemble(root, work, manifest, sources):
    env = environment()
    subprocess.run(["lake", "build"], cwd=root, env=env, check=True)
    subprocess.run(["lake", "test"], cwd=root, env=env, check=True)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=root, env=env, text=True).strip())
    copied, modules = payload_paths(sources)
    files = {path: (root/path).read_bytes() for path in copied | modules}
    for path in LEAN_LICENSES:
        files["third-party/lean/" + path] = (prefix/path).read_bytes()
    for path in NOTICES:
        files["third-party/" + path] = (root/"ci/linux"/path).read_bytes()
    lean = (root/"lean-toolchain").read_text().strip().split(":v")[-1]
    files["README.md"] = ((root/"ci/linux/README.md").read_text().replace("@LEAN@", lean)
                          .replace("@VERSION@", package.VERSION).replace("@SOURCE@", manifest["sourceArchive"])
                          .replace("@COMMIT@", manifest["commit"]).encode())
    for path in binaries(sources):
        subprocess.run(["strip", "--strip-debug", "-o", work/"stripped", root/path], check=True)
        files[path] = (work/"stripped").read_bytes()
    for case in EXAMPLES:
        path = work/(case + ".llqir")
        subprocess.run(["bin/llvqm", "export", f"examples/{case}.llq", "-o", path],
                       cwd=root, env=env, check=True)
        files["examples/" + path.name] = path.read_bytes()
    manifest = dict(manifest, files={k: package.sha(v) for k, v in files.items()})
    files[MANIFEST] = (json.dumps(manifest, sort_keys=True, indent=2) + "\n").encode()
    return files


def smoke(archive, work, adapters):
    """Exercise an unpacked archive in a new location, first without Lean or Lake on PATH."""
    location = work/"new location"
    with tarfile.open(archive, "r:gz") as tar:
        tar.extractall(location, filter="data")
    root = location/ROOT
    tools = work/"tools"
    tools.mkdir()
    for name in ("dirname", "readlink"):
        (tools/name).symlink_to(shutil.which(name))
    (tools/"llvqm").symlink_to(root/"bin/llvqm")
    (tools/"python3").symlink_to(sys.executable)
    clean = dict(PATH=str(tools), HOME=str(work), PYTHONNOUSERSITE="1")

    def run(*args, cwd=root, env=clean):
        return subprocess.check_output(args, cwd=cwd, env=env, text=True).strip()

    require(run("llvqm", "--version", cwd=work) == "llvqm " + package.VERSION, "relocated CLI failed")
    for case, draws, expected in [("bell", ".25,.25", "11"), ("order", ".25,.25", "10"),
                                  ("adaptive", ".25,.75,.25,.75", "111")]:
        require(run("llvqm", "run", f"examples/{case}.llqir", "--samples", draws) == expected,
                f"incorrect portable {case} result")
    require(not any((root/"python").rglob("__pycache__")), "portable CLI created bytecode caches")
    require(run("python3", "-B", "-S", "-c", "import llvqm; print(llvqm.__version__)",
                env=dict(clean, PYTHONPATH=str(root/"python"))) == package.VERSION, "portable API failed")
    log = ["Relocated CLI, portable examples and Python API passed without Lean or Lake on PATH"]
    env = environment()
    for case in EXAMPLES:
        path = work/("recompiled-" + case + ".llqir")
        run("bin/llvqm", "export", f"examples/{case}.llq", "-o", path, env=env)
        require(path.read_bytes() == (root/f"examples/{case}.llqir").read_bytes(), f"{case} IR differs")
    log.append("Four examples reproduced using the relocated compiled modules")
    app = work/"factor"
    run("bin/llvqm", "examples/host-v2.llc", "-o", app, env=env)
    for n, bit in ((25, "1"), (29, "0")):
        require(run(app, "--inputs", json.dumps({"n": str(n)}), cwd=work,
                    env={"PATH": "", "HOME": str(work)}) == bit, "incorrect standalone host result")
    log.append("Relocated version 2 host linker produced a standalone program for 25 and 29")
    if (root/PORTABLE_DRIVER).is_file():
        app = work/"parity"
        run("bin/qlink", "examples/parity-v2.llcir", "-o", app, env=env)
        require(run(app, "--inputs", '{"n":"7"}', cwd=work,
                    env={"PATH": "", "HOME": str(work)}) == "1", "incorrect portable control result")
        log.append("Relocated version 2 SDK linked and ran a portable control graph")
    if adapters:
        report = run("bin/llvqm", "build", "examples/bell.llqir", "--target", "all", "--budget", "2",
                     "--jit", "--samples", ".25,.25", "--report", "bell.html", "--json", env=env)
        (root/"bell.json").write_text(report)
        result = json.loads(run("bin/llvqm", "verify-build", "bell.json", "--json", env=env))
        require(result["status"] == 0 and result["rechecked"] == 3 and (root/"bell.html").is_file(),
                "incomplete adapter smoke test")
        log.append("Bell JIT, report and three device readbacks passed")
        stream = run("bin/llvqm", "qjit", "examples/runtime-family.llq", "--samples", ".25",
                     "--request", '{"model":"R3"}', "--request", '{"model":"Rinf"}',
                     "--request", '{"model":"R3"}', env=env)
        rows = [json.loads(line) for line in stream.splitlines()]
        require([(r["model"], r["stage"], r["decoded"]) for r in rows] ==
                [("R3", 3, [False]), ("Rinf", 4, [True]), ("R3", 3, [False])]
                and all(r["orc"]["bitcodeSha256"] for r in rows), "relocated qJIT stream differs")
        log.append("Relocated qJIT passed R3, Rinf, R3 with stages 3, 4, 3 and bits 0, 1, 0")
    return log


def build(source, commit, output, adapters=False):
    require(platform.system() == "Linux" and platform.machine() == "x86_64", "build on Linux x86_64")
    require(source.name == package.NAME, "unexpected source archive name")
    source_hash = package.check(source)
    inventory, sources = index(source)
    manifest = identity(commit, source_hash, inventory, sources)
    if (package.BASE/".git").exists():
        # Do not label a dirty checkout with an unrelated commit.
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=package.BASE, text=True).strip()
        require(commit == head, "the specified commit differs from HEAD")
        subprocess.run(["git", "diff", "--quiet", "--no-ext-diff", head, "--", *sources],
                       cwd=package.BASE, check=True)
    output.mkdir(parents=True, exist_ok=True)
    dest = output/NAME
    checksum = output/(NAME + ".sha256")
    require(not any((output/p).exists() for p in (NAME, checksum.name, REFERENCE, SMOKE_LOG)),
            "use a fresh output directory")
    with tempfile.TemporaryDirectory(dir=output) as tmp:
        work = Path(tmp)
        with tarfile.open(source, "r:gz") as tar:
            tar.extractall(work, filter="data")
        staged = work/NAME
        package.write_payload(staged, ROOT, assemble(work/package.ROOT, work, manifest, sources), EXECUTABLES)
        files = inspect(staged, source, commit)
        log = smoke(staged, work, adapters)
        require(package.check(source) == source_hash, "source changed during build")
        digest = package.sha(staged.read_bytes())
        line = digest + "  " + NAME
        (work/checksum.name).write_text(line + "\n")
        log = [line, *(files[path] + "  " + path for path in binaries(sources)), *log]
        (work/SMOKE_LOG).write_text("\n".join(log) + "\n")
        record = dict(schema="llvqm.linux-reference/1", version=package.VERSION, layout="embedded",
                      archive=digest, commit=commit, sourceArchive=source_hash, sourceInventory=inventory,
                      files=files, logs={SMOKE_LOG: package.sha((work/SMOKE_LOG).read_bytes())})
        (work/REFERENCE).write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
        for path in (NAME, checksum.name, SMOKE_LOG, REFERENCE):
            (work/path).replace(output/path)
    print(*log, sep="\n")
    print(f"Verified {len(files)} files including {MANIFEST} from {source_hash}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="matching LLVQM source distribution")
    parser.add_argument("--commit", required=True, help="full source commit")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path, help="build, verify and smoke-test in this directory")
    mode.add_argument("--check", type=Path, help="check a bundle without running its executable")
    parser.add_argument("--adapters", action="store_true", help="also run the three-device JIT smoke test")
    args = parser.parse_args()
    try:
        if args.check:
            require(not args.adapters, "--adapters is available with --output")
            package.check(args.source)
            files = inspect(args.check, args.source, args.commit)
            print("Linux bundle checked", len(files), file_hash(args.check))
        else:
            build(args.source.resolve(), args.commit, args.output.resolve(), args.adapters)
    except (OSError, ValueError, KeyError, tarfile.TarError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
