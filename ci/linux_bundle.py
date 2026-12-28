"""Build or inspect a relocatable LLVQM developer archive for its native host."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile

import host_image
import linker_bundle
import package

LINUX = "linux-x86_64"
ROOT = package.ROOT + "-" + LINUX
NAME = ROOT + ".tar.gz"
MANIFEST = "BUNDLE.json"
RECIPE = "ci/linux_bundle.py"
KERNEL = ".lake/build/bin/llvqm"
CHECKER = ".lake/build/bin/llvqm-checker"
CONTROL_ARCHIVE = ".lake/build/lib/libllvqm_LLVQM.a"
PORTABLE_DRIVER = ".lake/build/ir/LLVQM/Control/PortableMain.c"
HOST_DRIVER = ".lake/build/ir/LLVQM/Control/HostMain.c"
EXECUTABLES = {KERNEL, CHECKER, linker_bundle.HELPER} | {p for p in package.EXECUTABLES if p.startswith("bin/")}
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


def payload_paths(sources, host=LINUX):
    # Keep the C runtime but ship the built linker instead of a Cargo tree.
    copied = {path for path in sources if not path.startswith("native/qlink/") and
              (path.split("/")[0] in {"bin", "python", "examples", "profiles", "native"} or path in
               {"LICENSE", "NOTICE", "lean-toolchain", "lakefile.toml", "ci/check_ux.py", "tests/ux/paths.json"})}
    modules = {".lake/build/lib/lean/" + path[:-5] + suffix for path in sources
               if path.endswith(".lean") and (path == "LLVQM.lean" or path.startswith("LLVQM/"))
               for suffix in (".olean", ".ilean")}
    # Keep historical bundle inventories readable. The public version 2
    # linker additionally needs the compiled LLVQM runtime for leanc.
    if "python/llvqm/standalone.py" in sources:
        modules.add(CONTROL_ARCHIVE)
    if "python/llvqm/control_runtime.py" in sources:
        modules.add(CONTROL_ARCHIVE[:-2] + (".so" if host == LINUX else ".dylib"))
    if "LLVQM/Control/PortableMain.lean" in sources:
        modules.add(PORTABLE_DRIVER)
    if "LLVQM/Control/HostMain.lean" in sources:
        modules.add(HOST_DRIVER)
    if host != LINUX:
        # A target Lean SDK needs generated C to rebuild the LLVQM runtime.
        modules.update(".lake/build/ir/" + path[:-5] + ".c" for path in sources
                       if path.endswith(".lean") and (path == "LLVQM.lean" or path.startswith("LLVQM/")))
        modules.add(CONTROL_ARCHIVE + ".rsp")
    require(all(package.allowed(p) for p in copied) and "bin/llvqm" in copied and modules,
            "invalid source inventory for host bundle")
    return copied, modules


def binaries(sources):
    """Releases up to 0.1.2 had the checker inside the main executable."""
    paths = [KERNEL, CHECKER] if "Checker.lean" in sources else [KERNEL]
    if linker_bundle.PIN in sources:
        paths.append(linker_bundle.HELPER)
    return paths


def identity(commit, source_hash, inventory, sources, version=package.VERSION, host=LINUX):
    require(commit is None or re.fullmatch(r"[0-9a-f]{40}", commit), "expected a full Git commit")
    require(host in linker_bundle.TARGETS, "unsupported bundle host")
    schema = "llvqm.linux/1" if host == LINUX else "llvqm.macos/1"
    return dict(schema=schema, version=version, platform=host,
                commit=commit, sourceArchive=source_hash, sourceInventory=inventory,
                recipe=RECIPE, recipeHash=sources[RECIPE])


def inspect(archive, source, commit, *, version=package.VERSION, host=LINUX):
    """Check every path, byte digest, executable mode and source link without executing the payload."""
    historical = version == "0.1.0"
    root = f"llvqm-{version}-{host}"
    inventory, sources = index(source, version)
    copied, modules = payload_paths(sources, host)
    expected = copied | modules | {*binaries(sources), "README.md"}
    has_linker = linker_bundle.PIN in sources
    if has_linker:
        expected.update(linker_bundle.FILES)
    expected.update(f"examples/{case}.llqir" for case in EXAMPLES)
    expected.update("third-party/lean/" + path for path in LEAN_LICENSES)
    if not historical:
        expected.update("third-party/" + path for path in NOTICES)
        expected.add(MANIFEST)
    files = {}
    parts = {}
    images = {}
    record = None
    with package.reading(archive, MAX_TOTAL) as tar:
        for member in tar:
            require(0 <= member.size <= MAX_MEMBER, "host bundle size limit exceeded")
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
                    require(member.size <= MAX_MANIFEST, "bundle inventory size limit exceeded")
                    data = stream.read()
                    record = json.loads(data)
                    files[name] = package.sha(data)
                elif name in linker_bundle.FILES:
                    require(member.size <= MAX_MANIFEST, "Rust linker component member too large")
                    parts[name] = stream.read()
                    files[name] = package.sha(parts[name])
                elif host != LINUX and name in (KERNEL, CHECKER):
                    data = stream.read()
                    image, _ = host_image._parse(data)
                    require(image["os"] + "-" + image["cpu"] == host, "wrong macOS executable host")
                    images[name] = image
                    files[name] = package.sha(data)
                elif name == CONTROL_ARCHIVE + ".rsp":
                    require(member.size <= MAX_MANIFEST, "oversized SDK response file")
                    data = stream.read()
                    members = shlex.split(data.decode())
                    require(members and len(members) == len(set(members))
                            and all(p.endswith(".c.o.export") and p[:-9] in modules for p in members),
                            "invalid relocated SDK response file")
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
        manifest = identity(commit, file_hash(source), inventory, sources, version, host)
        if has_linker:
            manifest["rustLinker"] = linker_bundle.inventory(parts, sources, host)
        if images:
            manifest["images"] = images
        manifest["files"] = {k: v for k, v in files.items() if k != MANIFEST}
        require(record == manifest, "bundle inventory, commit, recipe or source digest differs")
    return files


def environment():
    env = dict(os.environ, LLVQM_PYTHON="/absent", PYTHONDONTWRITEBYTECODE="1")
    for key in ("LLVQM_ROOT", "LLVQM_OVERRIDE", "LLVQM_RUST_LINKER", "LLVQM_LTO_LINKER",
                "LEAN_PATH", "PYTHONPATH"):
        env.pop(key, None)
    return env


def assemble(root, work, manifest, sources):
    env = environment()
    host = manifest["platform"]
    if host != LINUX:
        env["MACOSX_DEPLOYMENT_TARGET"] = "15.0"
    subprocess.run(["lake", "build"], cwd=root, env=env, check=True)
    subprocess.run(["lake", "test"], cwd=root, env=env, check=True)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=root, env=env, text=True).strip())
    copied, modules = payload_paths(sources, host)
    files = {path: (root/path).read_bytes() for path in copied | modules}
    if host != LINUX:
        rsp = CONTROL_ARCHIVE + ".rsp"
        entries = shlex.split(files[rsp].decode())
        files[rsp] = (shlex.join([str(Path(p).relative_to(root)) if Path(p).is_absolute() else p
                                  for p in entries]) + "\n").encode()
    for path in LEAN_LICENSES:
        files["third-party/lean/" + path] = (prefix/path).read_bytes()
    for path in NOTICES:
        files["third-party/" + path] = (root/"ci/linux"/path).read_bytes()
    lean = (root/"lean-toolchain").read_text().strip().split(":v")[-1]
    readme = "ci/linux/README.md" if host == LINUX else "ci/macos/README.md"
    files["README.md"] = ((root/readme).read_text().replace("@LEAN@", lean).replace("@HOST@", host)
                          .replace("@VERSION@", package.VERSION).replace("@SOURCE@", manifest["sourceArchive"])
                          .replace("@COMMIT@", manifest["commit"] or "local-snapshot").encode())
    for path in (KERNEL, CHECKER):
        if host == LINUX:
            subprocess.run(["strip", "--strip-debug", "-o", work/"stripped", root/path], check=True)
            files[path] = (work/"stripped").read_bytes()
        else:
            files[path] = (root/path).read_bytes()
            manifest.setdefault("images", {})[path] = host_image.inspect(root/path)
    parts = linker_bundle.build(root, host, env)
    manifest["rustLinker"] = linker_bundle.inventory(parts, sources, host)
    files.update(parts)
    for case in EXAMPLES:
        path = work/(case + ".llqir")
        subprocess.run(["bin/llvqm", "export", f"examples/{case}.llq", "-o", path],
                       cwd=root, env=env, check=True)
        files["examples/" + path.name] = path.read_bytes()
    manifest = dict(manifest, files={k: package.sha(v) for k, v in files.items()})
    files[MANIFEST] = (json.dumps(manifest, sort_keys=True, indent=2) + "\n").encode()
    return files


def smoke(archive, work, adapters, host=LINUX):
    """Exercise an unpacked archive in a new location, first without Lean or Lake on PATH."""
    location = work/"new location"
    with tarfile.open(archive, "r:gz") as tar:
        tar.extractall(location, filter="data")
    root = location/(package.ROOT + "-" + host)
    tools = work/"tools"
    tools.mkdir()
    for name in ("dirname", "readlink"):
        (tools/name).symlink_to(shutil.which(name))
    (tools/"llvqm").symlink_to(root/"bin/llvqm")
    clean = dict(PATH=str(tools), HOME=str(work), LLVQM_PYTHON="/absent", PYTHONNOUSERSITE="1")

    def run(*args, cwd=root, env=clean):
        return subprocess.check_output(args, cwd=cwd, env=env, text=True).strip()

    require(run("llvqm", "--version", cwd=work) == "llvqm " + package.VERSION, "relocated CLI failed")
    capabilities = json.loads(run("llvqm", "--capabilities", cwd=work))
    require(capabilities["driver"] == "lean" and capabilities["python"] is False
            and capabilities["defaultLinker"] == "lean" and capabilities["executableSha256"] == file_hash(root/KERNEL),
            "relocated developer driver differs from the packaged executable")
    for case, draws, expected in [("bell", ".25,.25", "11"), ("order", ".25,.25", "10"),
                                  ("adaptive", ".25,.75,.25,.75", "111")]:
        require(run("llvqm", "run", f"examples/{case}.llqir", "--samples", draws) == expected,
                f"incorrect portable {case} result")
    require(not any((root/"python").rglob("__pycache__")), "portable CLI created bytecode caches")
    require(run(sys.executable, "-B", "-S", "-c", "import llvqm; print(llvqm.__version__)",
                env=dict(clean, PYTHONPATH=str(root/"python"))) == package.VERSION, "portable API failed")
    log = ["Relocated CLI, portable examples and Python API passed without Lean or Lake on PATH"]
    env = environment()
    plan = subprocess.run([root/"bin/qlink", "--linker=rust", "-###", root/"examples/bell.llqir"],
                          cwd=work, env=clean, check=True, text=True, capture_output=True)
    require(str(root/linker_bundle.HELPER) in plan.stderr, "relocated driver did not select the installed Rust linker")
    log.append("Relocated qlink selected the packaged Rust linker without Cargo")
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
        run("bin/qlink", "--linker=rust", "-save-temps", "examples/parity-v2.llcir", "-o", app, env=env)
        require(run(app, "--inputs", '{"n":"7"}', cwd=work,
                    env={"PATH": "", "HOME": str(work)}) == "1", "incorrect portable control result")
        log.append("Relocated version 2 SDK linked and ran a portable control graph")
        log.append(linker_bundle.replay(root, work, Path(run("lean", "--print-prefix", env=env))))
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


def build(source, commit, output, adapters=False, *, host=LINUX):
    system = {"Darwin": "macos", "Linux": "linux"}.get(platform.system())
    require(f"{system}-{platform.machine()}" == host, f"build on {host}")
    require(source.name == package.NAME, "unexpected source archive name")
    source_hash = package.check(source)
    inventory, sources = index(source)
    manifest = identity(commit, source_hash, inventory, sources, host=host)
    if commit is not None and (package.BASE/".git").exists():
        # Do not label a dirty checkout with an unrelated commit.
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=package.BASE, text=True).strip()
        require(commit == head, "the specified commit differs from HEAD")
        subprocess.run(["git", "diff", "--quiet", "--no-ext-diff", head, "--", *sources],
                       cwd=package.BASE, check=True)
    output.mkdir(parents=True, exist_ok=True)
    root = package.ROOT + "-" + host
    name = root + ".tar.gz"
    reference = f"v{package.VERSION}-{host}-candidate.json" if commit else "snapshot.json"
    checksum = output/(name + ".sha256")
    require(not any((output/p).exists() for p in (name, checksum.name, reference, SMOKE_LOG)),
            "use a fresh output directory")
    with tempfile.TemporaryDirectory(dir=output) as tmp:
        work = Path(tmp)
        with tarfile.open(source, "r:gz") as tar:
            tar.extractall(work, filter="data")
        staged = work/name
        package.write_payload(staged, root, assemble(work/package.ROOT, work, manifest, sources), EXECUTABLES)
        files = inspect(staged, source, commit, host=host)
        log = smoke(staged, work, adapters, host)
        require(package.check(source) == source_hash, "source changed during build")
        digest = package.sha(staged.read_bytes())
        line = digest + "  " + name
        (work/checksum.name).write_text(line + "\n")
        log = [line, *(files[path] + "  " + path for path in binaries(sources)), *log]
        (work/SMOKE_LOG).write_text("\n".join(log) + "\n")
        record = dict(schema=f"llvqm.{system}-reference/1", version=package.VERSION, layout="embedded",
                      archive=digest, commit=commit, sourceArchive=source_hash, sourceInventory=inventory,
                      files=files, logs={SMOKE_LOG: package.sha((work/SMOKE_LOG).read_bytes())})
        (work/reference).write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
        for path in (name, checksum.name, SMOKE_LOG, reference):
            (work/path).replace(output/path)
    print(*log, sep="\n")
    print(f"Verified {len(files)} files including {MANIFEST} from {source_hash}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="matching LLVQM source distribution")
    revision = parser.add_mutually_exclusive_group(required=True)
    revision.add_argument("--commit", help="full source commit")
    revision.add_argument("--snapshot", action="store_true", help="local development build with no commit claim")
    parser.add_argument("--platform", choices=tuple(linker_bundle.TARGETS), default=LINUX)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path, help="build, verify and smoke-test in this directory")
    mode.add_argument("--check", type=Path, help="check a bundle without running its executable")
    parser.add_argument("--adapters", action="store_true", help="also run the three-device JIT smoke test")
    args = parser.parse_args()
    try:
        if args.check:
            require(not args.adapters, "--adapters is available with --output")
            package.check(args.source)
            files = inspect(args.check, args.source, args.commit, host=args.platform)
            print(args.platform, "bundle checked", len(files), file_hash(args.check))
        else:
            build(args.source.resolve(), args.commit, args.output.resolve(), args.adapters, host=args.platform)
    except (OSError, ValueError, KeyError, TypeError, tarfile.TarError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
