"""Assemble and check offline native installations. Build-time Python only."""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import shlex
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile

import linker_bundle
import package

SCHEMA = "llvqm.native-bundle/1"
RECORD = "llvqm.native-record/1"
CHECKER = "bin/llvqm-inventory"
LAUNCHERS = ("qar", "qlink", "qnm", "qobjdump", "qsize", "qstrip")
HOSTS = {
    "macos-arm64": ("Darwin", "arm64", "macOS 15", "49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd"),
    "macos-x86_64": ("Darwin", "x86_64", "macOS 15", "476f9dcf7bee6a070e39a6b15cab7ada48b0086bd91d6e61aa1a454d3da409ce"),
    "linux-x86_64": ("Linux", "x86_64", "GNU/Linux glibc 2.39", "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"),
}
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
PIN = "leanprover/lean4:v4.36.0"
MODULE_SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
SHARED = ("libInit_shared", "libleanshared", "libleanshared_1", "libleanshared_2", "libLake_shared")
SAMPLES = ("parity.llc", "select.llc", "bell.llq", "adaptive.llq", "parity-v2.llc", "host-v2.llc",
           "first-hit-v2.llq", "first-hit-v2.llqir", "parity-v2.llcir")
LIMIT = 6 * 1024**3


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run(*args, **kwargs):
    return subprocess.check_output(args, text=True, **kwargs).strip()


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def canonical(data):
    return json.dumps(data, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def save(file, data):
    file.write_bytes(canonical(data) + b"\n")
    file.chmod(0o644)


def platform_id():
    for name, (os_name, cpu, _, _) in HOSTS.items():
        if (os_name, cpu) == (platform.system(), platform.machine()):
            if os_name == "Darwin" and cpu == "x86_64":
                require(run("/usr/sbin/sysctl", "-in", "sysctl.proc_translated") != "1", "Rosetta not supported")
            return name
    raise ValueError("expected x86_64 Linux or a native Mac")


def relative(name):
    path = PurePosixPath(name)
    require(bool(path.parts) and not path.is_absolute() and ".." not in path.parts and path.as_posix() == name
            and not re.search(r"[\x00-\x1f\\]", name), f"invalid bundle path {name!r}")
    return name


def tree(root, *, component=False):
    files = {}
    require(root.is_dir() and not root.is_symlink(), f"expected a directory at {root}")
    for directory, dirs, names in os.walk(root):
        folder = Path(directory)
        if component and folder == root:
            if "lean" in dirs:
                dirs.remove("lean")
            if "BUNDLE.json" in names:
                names.remove("BUNDLE.json")
        for name in dirs:
            require(not (folder/name).is_symlink(), "unexpected symbolic link in installation")
        for name in names:
            path = folder/name
            key = relative(path.relative_to(root).as_posix())
            info = path.lstat()
            mode = stat.S_IMODE(info.st_mode)
            require(stat.S_ISREG(info.st_mode) and info.st_nlink == 1 and mode in (0o644, 0o755),
                    f"invalid file, link or mode at {key}")
            require(path.suffix not in {".py", ".pyc", ".pyo"} and "__pycache__" not in path.parts,
                    f"Python in native payload {key}")
            files[key] = dict(mode=mode, bytes=info.st_size, sha256=sha(path))
    return files


def inventory_hash(files):
    h = hashlib.sha256()
    for name, row in sorted(files.items()):
        relative(name)
        h.update(f"{name}\t{row['mode']}\t{row['bytes']}\t{row['sha256']}\n".encode())
    return h.hexdigest()


def table(files, path):
    return dict(path=path, sha256=inventory_hash(files), bytes=sum(row["bytes"] for row in files.values()), files=files)


def copy(source, destination, executable=False):
    require(source.is_file() and not source.is_symlink(), f"missing or linked input {source}")
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, destination)
    destination.chmod(0o755 if executable else 0o644)


def common_payload(prefix, destination, host):
    """Copy the import closure, excluding compilers, development archives and sources."""
    copy(prefix/"bin/lean", destination/"bin/lean", True)
    for name in ("LICENSE", "LICENSES"):
        copy(prefix/name, destination/name)
    lib = prefix/"lib/lean"
    target = destination/"lib/lean"
    suffix = ".so" if host.startswith("linux-") else ".dylib"
    for name in SHARED:
        copy(lib/(name+suffix), target/(name+suffix), True)
    for module in ("Init", "Lean", "Std"):
        for extension in MODULE_SUFFIXES:
            copy(lib/(module+extension), target/(module+extension))
        folder = target/module
        if host.startswith("macos-"):
            # APFS copies share unchanged storage, never directory entries or inodes.
            subprocess.run(["/bin/cp", "-cR", lib/module, folder], check=True)
            for path in folder.rglob("*"):
                require(not path.is_symlink(), f"linked file in SDK {path}")
                if path.is_file():
                    if not path.name.endswith(MODULE_SUFFIXES):
                        path.unlink()
                    else:
                        path.chmod(0o644)
        else:
            for path in (lib/module).rglob("*"):
                if path.name.endswith(MODULE_SUFFIXES):
                    copy(path, target/path.relative_to(lib))


def dynamic_images(root, host):
    """Record native dependencies without running payload code."""
    images = {}
    mac = host.startswith("macos-")
    cpu = HOSTS[host][1]
    libraries = {x + (".dylib" if mac else ".so") for x in SHARED}
    allowed = {"libc.so.6", "libm.so.6", "libdl.so.2", "libpthread.so.0", "librt.so.1",
               "libstdc++.so.6", "libgcc_s.so.1", "libatomic.so.1", "libresolv.so.2",
               "ld-linux-x86-64.so.2", "libcrypto.so.3", "libz.so.1"}
    for path in sorted([*(root/"bin").iterdir(), root/"lean/bin/lean",
                        *(root/"lib").glob("*.dylib" if mac else "*.so"),
                        *(root/"lean/lib/lean").glob("*.dylib" if mac else "*.so")]):
        name = path.relative_to(root).as_posix()
        if path.parent == root/"bin" and path.name in LAUNCHERS:
            require(path.read_bytes().startswith(b"#!/bin/sh\n"), f"unexpected launcher {name}")
            continue
        if mac:
            require(run("lipo", "-archs", path) == cpu, f"wrong architecture {name}")
            info = run("otool", "-l", path)
            minimum = re.findall(r"\bminos\s+([0-9.]+)", info)
            require(len(minimum) == 1 and tuple(map(int, minimum[0].split("."))) <= (15, 0, 0),
                    f"unexpected deployment target for {name}")
            paths = re.findall(r"\bcmd LC_RPATH\s+cmdsize \d+\s+path (.+?) \(offset ", info)
            require(all(p in ("@executable_path/../lib", "@executable_path/../lib/lean") for p in paths),
                    f"external search path in {name}")
            shared = [row.strip().split(" (compatibility")[0] for row in run("otool", "-L", path).splitlines()[1:]]
            for dep in shared:
                require((dep.startswith(("/usr/lib/", "/System/Library/")) and ".." not in dep.split("/"))
                        or dep in {"@rpath/"+s for s in libraries | {"libllvqm_LLVQM.dylib"}},
                        f"non-relocatable library in {name}: {dep}")
            images[name] = dict(cpu=cpu, linked=shared, minimum=minimum[0], rpaths=paths)
        else:
            info = run("readelf", "-h", "-d", "-V", path, env=dict(os.environ, LC_ALL="C"))
            require(re.search(r"Machine:\s+Advanced Micro Devices X86-64", info), f"wrong architecture {name}")
            shared = re.findall(r"Shared library: \[(.+?)\]", info)
            require(set(shared) <= libraries | allowed, f"undeclared Linux dependencies in {name}: {shared}")
            versions = [tuple(map(int, n.split("."))) for n in re.findall(r"GLIBC_([0-9.]+)", info)]
            require(not versions or max(versions) <= (2, 39), f"glibc too new in {name}")
            paths = re.findall(r"Library (?:rpath|runpath): \[(.+?)\]", info)
            require(all(part in ("$ORIGIN", "$ORIGIN/..", "$ORIGIN/../lib", "$ORIGIN/../lib/lean", "$ORIGIN/../lean")
                        for group in paths for part in group.split(":")), f"external search path in {name}")
            images[name] = dict(cpu=cpu, linked=shared, glibc=max(versions, default=None), rpaths=paths)
    return images


def runtime_sources(source, built, root):
    """Rebuild the macOS runtime from exactly Lake's ordered archive members."""
    response = Path("lib/libllvqm_LLVQM.a.rsp")
    files = []
    for member in shlex.split((built/response).read_text()):
        require(member.endswith(".c.o.export"), f"invalid archive input {member}")
        src = (source/member.removesuffix(".o.export")).resolve(strict=True)
        rel = src.relative_to((built/"ir").resolve())
        require(rel.parts[0] == "LLVQM" or rel == Path("LLVQM.c"), f"unexpected runtime unit {rel}")
        copy(src, root/"ir"/rel)
        files.append("ir/"+rel.as_posix()+".o.export")
    require(files and len(files) == len(set(files)), "invalid runtime member list")
    (root/response).write_text("".join(shlex.quote(p)+"\n" for p in files))
    (root/response).chmod(0o644)
    # The subset of units needed by portable control programs depends on
    # import names. Discard workstation-specific paths from the Lake setup.
    setup = Path("ir/LLVQM/Control/PortableMain.setup.json")
    source_setup = json.loads((built/setup).read_bytes())
    save(root/setup, dict(name=source_setup["name"], importArts=dict.fromkeys(source_setup["importArts"], [])))


def component_payload(source, prefix, root, host, env):
    built = source/".lake/build"
    for tool in ("llvqm", "llvqm-checker"):
        copy(built/"bin"/tool, root/"bin"/tool, True)
    for tool in LAUNCHERS:
        copy(source/"bin"/tool, root/"bin"/tool, True)
    for module in [source/"LLVQM.lean", *(source/"LLVQM").rglob("*.lean")]:
        name = module.relative_to(source).with_suffix(".olean")
        copy(built/"lib/lean"/name, root/"lib/lean"/name)
    for item in ("LICENSE", "NOTICE", "lean-toolchain"):
        copy(source/item, root/item)
    for path in (source/"profiles").glob("*.json"):
        copy(path, root/"profiles"/path.name)
    for item in SAMPLES:
        copy(source/"examples"/item, root/"examples"/item)
    for item in ("runtime.c", "control.c", "qlink.c"):
        copy(source/"native"/item, root/"native"/item)
    for path in (source/"ci/linux").rglob("*"):
        if path.is_file() and path.name != "README.md":
            copy(path, root/"third-party"/path.relative_to(source/"ci/linux"))
    shared = "libllvqm_LLVQM" + (".dylib" if host.startswith("macos") else ".so")
    if host.startswith("macos"):
        # Set the install name at link time. Do not rewrite a signed image.
        subprocess.run([prefix/"bin/clang", "-shared", "-o", root/"lib"/shared,
                        "@"+str(built/"lib"/(shared+".rsp")), "-Wl,-install_name,@rpath/"+shared],
                       cwd=source, env=env, check=True)
        (root/"lib"/shared).chmod(0o755)
    else:
        copy(built/"lib"/shared, root/"lib"/shared, True)
    copy(built/"lib/libllvqm_LLVQM.a", root/"lib/libllvqm_LLVQM.a")
    if host.startswith("macos"):
        runtime_sources(source, built, root)
    for name in ("PortableMain.c", "HostMain.c"):
        copy(built/"ir/LLVQM/Control"/name, root/"native"/name)
    rust = linker_bundle.build(source, host, env)
    sources = {path: sha(source/path) for path in (linker_bundle.PIN, linker_bundle.LOCK)}
    linker = linker_bundle.inventory(rust, sources, host)
    for name, data in rust.items():
        dest = root/("bin/llvqm-link" if name == linker_bundle.HELPER else name)
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_bytes(data)
        dest.chmod(0o755 if name == linker_bundle.HELPER else 0o644)
    return dict(path="bin/llvqm-link", version=linker["version"], protocol=linker["protocol"],
                rust=linker["rust"], target=linker["target"])


def compile_inventory(source, root, identity, build_id, env):
    """The verifier embeds hashes of the payload, excluding the verifier itself."""
    host = identity["platform"]
    common_id = identity["sharedSha256"]
    component_id = identity["payloadSha256"]
    args = ["cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", "-pthread",
            f'-DLLVQM_LEAN_ID="{common_id}"', f'-DLLVQM_COMPONENT_ID="{component_id}"',
            f'-DLLVQM_BUILD_ID="{build_id}"', str(source/"native/inventory.c"), "-o", str(root/CHECKER), "-lz"]
    if host.startswith("linux"):
        args.append("-lcrypto")
    else:
        args.extend(["-arch", HOSTS[host][1], "-mmacosx-version-min=15.0"])
    subprocess.run(args, env=env, check=True)
    (root/CHECKER).chmod(0o755)


def seal(source, root, host, prefix, revision, source_sha, linker, env, *, sdk_verified=False):
    require(re.fullmatch("[a-f0-9]{40}", revision), "expected a full revision")
    require(re.fullmatch("[a-f0-9]{64}", source_sha), "expected a source archive digest")
    pin = (source/"lean-toolchain").read_text().strip()
    version = run(prefix/"bin/lean", "--version", env=dict(PATH=""))
    expected = re.fullmatch(r"Lean \(version 4\.36\.0, ([^,]+), commit ([0-9a-f]+), Release\)", version)
    require(pin == PIN and expected and expected[2] == LEAN_COMMIT, "wrong Lean build")
    require(platform_id() == host, "wrong native host")
    common = table(tree(root/"lean"), "lean")
    core = tree(root, component=True)
    core.pop(CHECKER, None)
    common_id = common["sha256"]
    component_id = inventory_hash(core)
    identity = dict(version=package.VERSION, platform=host, abi=HOSTS[host][2],
                    revision=revision, sourceSha256=source_sha, leanPin=pin,
                    leanCommit=expected[2], leanTarget=expected[1],
                    leanArchiveSha256=HOSTS[host][3], sdkArchiveVerified=sdk_verified,
                    sharedSha256=common_id, payloadSha256=component_id,
                    executableSha256=core["bin/llvqm"]["sha256"], rustLinker=linker)
    build_id = package.sha(canonical(identity))
    compile_inventory(source, root, identity, build_id, env)
    component = table(tree(root, component=True), ".")
    images = dynamic_images(root, host)
    manifest = dict(schema=SCHEMA, version=package.VERSION, layout="standalone", buildId=build_id,
                    identity=identity, common=common, component=component, images=images,
                    staticLean=["bin/llvqm", "bin/llvqm-checker"],
                    entry="bin/llvqm", modules="lib/lean", layoutReference="libexec/llvqm",
                    notices=["NOTICE", "LICENSE", "third-party/NOTICE.md", "lean/LICENSE", "lean/LICENSES"])
    save(root/"BUNDLE.json", manifest)
    capabilities = json.loads(run(root/"bin/llvqm", "--version", "--json", env={"PATH": ""}, cwd=source))
    require(capabilities["installation"] == identity and not capabilities["python"], "backend identity differs")
    manifest["capabilities"] = {k: v for k, v in capabilities.items()
                                if k not in ("installation", "layout", "componentSha256")}
    save(root/"BUNDLE.json", manifest)
    return manifest


def validate(root, *, embedded=False):
    return inspect_bundle(root, platform_id(), embedded=embedded)


def inspect_bundle(root, host, *, embedded=False):
    """Inspect files statically. Only validate() attests to the current native host."""
    manifest = root/"BUNDLE.json"
    require(not manifest.is_symlink() and manifest.stat().st_size <= 8 * 1024**2, "invalid bundle descriptor")
    data = json.loads(manifest.read_bytes())
    require(canonical(data) + b"\n" == manifest.read_bytes(), "noncanonical bundle descriptor")
    layout = "embedded" if embedded else "standalone"
    require(data["schema"] == SCHEMA and data["layout"] == layout and data["version"] == package.VERSION
            and data["entry"] == "bin/llvqm" and data["modules"] == "lib/lean", "unexpected installation identity")
    identity = data["identity"]
    require(data["buildId"] == package.sha(canonical(identity))
            and identity["platform"] == host and identity["abi"] == HOSTS[host][2]
            and identity["version"] == package.VERSION and identity["leanPin"] == PIN
            and identity["leanCommit"] == LEAN_COMMIT and identity["leanArchiveSha256"] == HOSTS[host][3],
            "wrong build, host or toolchain")
    if embedded:
        require(root.name == "llvqm" and root.parent.name == "libexec" and not (root/"lean").exists(),
                "expected the separated backend at libexec/llvqm")
    base = root.parents[1] if embedded else root
    common = table(tree(base/"lean"), "../../lean" if embedded else "lean")
    names = common["files"].keys()
    require({"bin/lean", "LICENSE", "LICENSES", "lib/lean/Init.olean", "lib/lean/Lean.olean",
             "lib/lean/Std.olean"} <= names, "missing shared toolchain files")
    require(common == data["common"] and common["sha256"] == identity["sharedSha256"],
            "wrong installed Lean inventory")
    files = tree(root, component=True)
    require({"bin/llvqm", "bin/llvqm-checker", CHECKER, "bin/llvqm-link", "lib/lean/LLVQM.olean",
             *("bin/"+name for name in LAUNCHERS), "native/PortableMain.c", "native/HostMain.c",
             "lib/lean/LLVQM/ClassicalFrontend.olean", "lib/lean/LLVQM/Control/Frontend.olean",
             "LICENSE", "NOTICE", "third-party/NOTICE.md"} <= files.keys(), "incomplete native installation")
    require(table(files, ".") == data["component"] and identity["executableSha256"] == files["bin/llvqm"]["sha256"],
            "wrong installed LLVQM inventory")
    files.pop(CHECKER)
    require(inventory_hash(files) == identity["payloadSha256"], "changed backend inventory")
    if not embedded:
        require(canonical(data["images"]) == canonical(dynamic_images(root, host)), "changed dependencies")
    return data


def embed(standalone, distribution):
    """Extract the exact component, checking an already installed shared SDK.

    A downstream packager can supply a common tree in advance. Build a new
    distribution root on the side, then switch installations atomically.
    """
    data = validate(standalone)
    private = distribution/"libexec/llvqm"
    common = distribution/"lean"
    require(not private.exists() and not private.is_symlink(), "backend already installed")
    require(distribution.resolve() == distribution.absolute() and not (distribution/"libexec").is_symlink(),
            "redirected installation root")
    if common.exists():
        require(tree(common) == data["common"]["files"], "incompatible shared toolchain")
    else:
        require(not common.is_symlink(), "redirected shared toolchain")
        distribution.mkdir(parents=True, exist_ok=True)
        if sys.platform == "darwin":
            subprocess.run(["/bin/cp", "-cR", standalone/"lean", common], check=True)
        else:
            shutil.copytree(standalone/"lean", common)
    private.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=private.parent) as directory:
        stage = Path(directory)/"llvqm"
        for name, row in data["component"]["files"].items():
            copy(standalone/name, stage/name, row["mode"] == 0o755)
        require(tree(stage, component=True) == data["component"]["files"], "changed component during extraction")
        data["layout"] = "embedded"
        data["common"]["path"] = "../../lean"
        save(stage/"BUNDLE.json", data)
        stage.rename(private)
    validate(private, embedded=True)
    return private


def archive_name(host):
    return f"{package.ROOT}-{host}-native"


def pack(root, dest, host):
    """Write ordinary, sorted, timestamp-free files. Stream the large SDK."""
    name = archive_name(host)
    with dest.open("xb") as output, gzip.GzipFile(filename="", mode="wb", compresslevel=6,
                                                  mtime=0, fileobj=output) as stream:
        with tarfile.open(mode="w|", fileobj=stream, format=tarfile.USTAR_FORMAT) as tar:
            for path in sorted(root.rglob("*")):
                if path.is_dir():
                    continue
                info = path.lstat()
                require(stat.S_ISREG(info.st_mode) and info.st_nlink == 1, "unexpected link in bundle")
                entry = tarfile.TarInfo(name+"/"+relative(path.relative_to(root).as_posix()))
                entry.mode = stat.S_IMODE(info.st_mode)
                entry.size = info.st_size
                with path.open("rb") as inp:
                    tar.addfile(entry, inp)


def extract(archive, record, folder, host):
    """Only install on the matching native host."""
    require(host == platform_id(), "archive or target differs from the approved record")
    return unpack_for_inspection(archive, record, folder, host)


def unpack_for_inspection(archive, record, folder, host):
    """Verify the record before unpacking. Never run the unpacked program."""
    name = archive_name(host)
    require(record["schema"] == RECORD and record["host"] == host
            and record["name"] == name+".tar.gz" and record["archiveSha256"] == sha(archive)
            and record["archiveBytes"] == archive.stat().st_size,
            "archive or target differs from the approved record")
    root = folder/name
    require(folder.resolve() == folder.absolute() and not root.exists() and not root.is_symlink(),
            "choose a fresh installation location")
    seen, total = set(), 0
    with tarfile.open(archive, mode="r|gz", bufsize=1024*1024) as tar:
        for entry in tar:
            member = relative(entry.name)
            total += entry.size
            require(member.startswith(name+"/") and member not in seen and len(seen) < 40000
                    and entry.type == tarfile.REGTYPE and entry.mode in (0o644, 0o755)
                    and not entry.pax_headers and 0 <= entry.size <= 512 * 1024**2 and total <= LIMIT,
                    f"unexpected member {member}")
            seen.add(member)
            dest = folder/member
            dest.parent.mkdir(parents=True, exist_ok=True)
            with tar.extractfile(entry) as src, dest.open("xb") as output:
                shutil.copyfileobj(src, output, length=1024*1024)
            dest.chmod(entry.mode)
    require(record["installedBytes"] == total, "wrong installed size")
    require(record["manifestSha256"] == sha(root/"BUNDLE.json"), "wrong bundle manifest digest")
    data = inspect_bundle(root, host)
    require(data["identity"] == record["identity"] and data["buildId"] == record["buildId"]
            and data["component"]["sha256"] == record["componentSha256"]
            and data["common"]["sha256"] == record["sharedSha256"], "installed identity differs")
    return root


def toolchain(archive, host, work):
    if archive is None:
        return Path(run("lean", "--print-prefix", cwd=package.BASE))
    require(archive.is_file() and sha(archive) == HOSTS[host][3], "unapproved Lean SDK archive")
    name = "lean-4.36.0-" + {"macos-arm64": "darwin_aarch64", "macos-x86_64": "darwin",
                             "linux-x86_64": "linux"}[host]
    with subprocess.Popen(["zstd", "-dc", archive], stdout=subprocess.PIPE) as decoder:
        subprocess.run(["tar", "xf", "-", "-C", work], stdin=decoder.stdout, check=True)
        require(decoder.wait() == 0, "Lean SDK decompression failed")
    return work/name


def describe(root, manifest, archive, capabilities, apple):
    """Bind the transport bytes and the exact installed tree separately."""
    host = manifest["identity"]["platform"]
    return dict(schema=RECORD, host=host, name=archive.name, buildId=manifest["buildId"],
                identity=manifest["identity"], archiveSha256=sha(archive),
                manifestSha256=sha(root/"BUNDLE.json"), capabilitiesSha256=sha(capabilities),
                componentSha256=manifest["component"]["sha256"], sharedSha256=manifest["common"]["sha256"],
                archiveBytes=archive.stat().st_size, installedBytes=manifest["component"]["bytes"]
                + manifest["common"]["bytes"] + (root/"BUNDLE.json").stat().st_size,
                sourceArchive=package.NAME, apple=apple,
                releaseEligible=False)


def build(out, host, revision, sdk):
    require(host == platform_id(), "build on the selected native host")
    require(run("git", "rev-parse", "HEAD", cwd=package.BASE) == revision, "wrong revision")
    subprocess.run(["git", "diff", "--quiet", "--no-ext-diff", revision, "--", *package.source_names()],
                   check=True, cwd=package.BASE)
    out = out.resolve()
    require(not out.exists(), "choose a fresh destination")
    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as folder:
        work = Path(folder)
        result = work/"artifacts"
        result.mkdir()
        source_archive = result/package.NAME
        source_sha = package.write(source_archive)
        with package.reading(source_archive, package.MAX_SOURCE) as tar:
            tar.extractall(work, filter="data")
        src = work/package.ROOT
        prefix = toolchain(sdk, host, work)
        env = {k: v for k, v in os.environ.items() if not k.startswith(
            ("LEAN_", "LAKE_", "ELAN_", "LLVQM_", "DYLD_", "LD_", "PYTHON"))}
        env.update(PATH=str(prefix/"bin") + os.pathsep + env["PATH"], MACOSX_DEPLOYMENT_TARGET="15.0")
        require(Path(run("lean", "--print-prefix", cwd=src, env=env)).resolve() == prefix.resolve(),
                "unexpected Lean toolchain")
        subprocess.run(["lake", "build"], cwd=src, env=env, check=True)
        root = work/archive_name(host)
        common_payload(prefix, root/"lean", host)
        linker = component_payload(src, prefix, root, host, env)
        manifest = seal(src, root, host, prefix, revision, source_sha, linker, env, sdk_verified=sdk is not None)
        require(validate(root) == json.loads(canonical(manifest)), "staged bundle differs")
        capabilities = json.loads(run(root/"bin/llvqm", "--version", "--json", env={"PATH": ""}, cwd=work))
        require(capabilities["installation"] == manifest["identity"] and capabilities["python"] is False,
                "backend identity differs")
        save(result/"capabilities.json", capabilities)
        archive = result/(archive_name(host)+".tar.gz")
        pack(root, archive, host)
        require(package.check(source_archive) == source_sha, "source archive changed")
        apple = "pending" if host.startswith("macos-") else "inapplicable"
        record = describe(root, manifest, archive, result/"capabilities.json", apple)
        save(result/"record.json", record)
        result.rename(out)
    return record


def main():
    p = argparse.ArgumentParser(description=__doc__)
    actions = p.add_subparsers(dest="action", required=True)
    create = actions.add_parser("build")
    create.add_argument("--host", choices=HOSTS, required=True)
    create.add_argument("--revision", required=True)
    create.add_argument("--output", type=Path, required=True)
    sdk = create.add_mutually_exclusive_group(required=True)
    sdk.add_argument("--sdk-archive", type=Path)
    sdk.add_argument("--local-sdk", action="store_true", help="Unqualified local development only")
    verify = actions.add_parser("check")
    verify.add_argument("root", type=Path)
    verify.add_argument("--embedded", action="store_true")
    install = actions.add_parser("extract")
    install.add_argument("archive", type=Path)
    install.add_argument("--record", type=Path, required=True, help="Independently authenticated release record")
    install.add_argument("--output", type=Path, required=True)
    separate = actions.add_parser("embed")
    separate.add_argument("root", type=Path)
    separate.add_argument("--distribution", type=Path, required=True)
    args = p.parse_args()
    try:
        if args.action == "build":
            result = build(args.output, args.host, args.revision, args.sdk_archive)
            print(json.dumps(result, indent=2))
        elif args.action == "extract":
            print(extract(args.archive, json.loads(args.record.read_bytes()), args.output, platform_id()))
        elif args.action == "check":
            data = validate(args.root, embedded=args.embedded)
            print(json.dumps(dict(buildId=data["buildId"], common=data["common"]["sha256"],
                                  component=data["component"]["sha256"])))
        else:
            print(embed(args.root, args.distribution))
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError, tarfile.TarError) as exc:
        p.error(str(exc))


if __name__ == "__main__":
    main()
