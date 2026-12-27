"""Build the developer-host linker once and describe its relocatable file set."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tomllib

import host_image


CRATE = "native/qlink"
PIN = CRATE + "/rust-toolchain.toml"
LOCK = CRATE + "/Cargo.lock"
HELPER = ".lake/build/bin/llvqm-link"
NOTICES = "third-party/rust/"
LIBRARY = "COPYRIGHT-library.html"
CRATES = NOTICES + "crates.json"
FILES = {HELPER, CRATES, NOTICES + LIBRARY, NOTICES + "Cargo.lock", NOTICES + "rust-toolchain.toml"}
TARGETS = {"linux-x86_64": "x86_64-unknown-linux-gnu", "macos-arm64": "aarch64-apple-darwin",
           "macos-x86_64": "x86_64-apple-darwin"}


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _pin(data):
    version = tomllib.loads(data.decode())["toolchain"]["channel"]
    _require(re.fullmatch(r"\d+\.\d+\.\d+", version), "expected an exact Rust version")
    return version


def _notices(metadata):
    rows = []
    for dep in metadata["packages"]:
        if dep["source"] is None:
            _require(dep["name"] == "llvqm-link", "unexpected local Rust dependency")
            continue
        folder = Path(dep["manifest_path"]).parent
        texts = {p.name: p.read_text(encoding="utf-8") for p in sorted(folder.iterdir())
                 if p.name.upper().startswith(("COPYING", "LICENSE", "NOTICE")) and p.is_file()}
        _require(texts and dep["license"], f"missing license for {dep['name']}")
        rows.append(dict(name=dep["name"], version=dep["version"], license=dep["license"], notices=texts))
    return (json.dumps(rows, indent=2, ensure_ascii=False) + "\n").encode()


def build(root, platform, env):
    """Use rustup's actual compiler, even if another rustc precedes it on PATH."""
    crate = root/CRATE
    pin = (root/PIN).read_bytes()
    version = _pin(pin)
    env = env.copy()
    for key in ("RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CARGO_BUILD_TARGET", "RUSTFLAGS",
                "CARGO_ENCODED_RUSTFLAGS", "RUSTUP_TOOLCHAIN"):
        env.pop(key, None)

    def output(*cmd):
        return subprocess.check_output(cmd, cwd=crate, env=env, text=True).strip()

    compiler = Path(output("rustup", "which", "--toolchain", version, "rustc"))
    cargo = compiler.with_name("cargo")
    env["RUSTC"] = str(compiler)
    target = TARGETS[platform]
    info = output(compiler, "-Vv").splitlines()
    _require(f"release: {version}" in info and f"host: {target}" in info,
             f"expected Rust {version} for {target}")
    env["CARGO_TARGET_DIR"] = str(crate/"target")
    if platform.startswith("macos-"):
        env["CARGO_PROFILE_RELEASE_STRIP"] = "none"
    subprocess.run([cargo, "build", "--release", "--locked", "--target", target],
                   cwd=crate, env=env, check=True)
    metadata = json.loads(output(cargo, "metadata", "--locked", "--format-version", "1"))
    library = compiler.parent.parent/"share/doc/rust"/LIBRARY
    _require(library.is_file(), f"install rust-docs for Rust {version} to include library notices")
    return {HELPER: (crate/"target"/target/"release/llvqm-link").read_bytes(),
            NOTICES + LIBRARY: library.read_bytes(), NOTICES + "Cargo.lock": (root/LOCK).read_bytes(),
            NOTICES + "rust-toolchain.toml": pin, CRATES: _notices(metadata)}


def inventory(parts, sources, platform):
    """Recompute the component manifest from payload bytes, without Rust or executing the helper."""
    _require(parts.keys() == FILES, "incomplete Rust linker component")
    hashes = {name: hashlib.sha256(data).hexdigest() for name, data in parts.items()}
    for path in (PIN, LOCK):
        _require(hashes[NOTICES + Path(path).name] == sources[path], f"Rust source mismatch: {path}")
    version = _pin(parts[NOTICES + "rust-toolchain.toml"])
    packages = tomllib.loads(parts[NOTICES + "Cargo.lock"].decode())["package"]
    own, = [p for p in packages if "source" not in p]
    _require(own["name"] == "llvqm-link", "invalid linker lockfile")
    rows = json.loads(parts[CRATES])
    _require(isinstance(rows, list), "invalid Rust notices")
    expected = {(p["name"], p["version"]): p["checksum"] for p in packages if "source" in p}
    deps = []
    for row in rows:
        _require(isinstance(row, dict) and isinstance(row.get("notices"), dict) and row["notices"]
                 and isinstance(row.get("license"), str) and row["license"]
                 and all(isinstance(s, str) and s.strip() for s in row["notices"].values()),
                 "missing Rust dependency notice")
        key = (row["name"], row["version"])
        _require(key in expected, "unexpected Rust dependency")
        deps.append(dict(name=key[0], version=key[1], license=row["license"], checksum=expected.pop(key)))
    _require(not expected, "missing Rust dependencies")
    image, _ = host_image._parse(parts[HELPER])
    _require(platform == image["os"] + "-" + image["cpu"], "Rust linker host mismatch")
    return dict(path=HELPER, version=own["version"], protocol="llvqm.link/1",
                rust=version, target=TARGETS[platform], image=image, files=hashes, dependencies=deps,
                tools={"qir/1": ["clang", "llvm-link", "opt"], "control/2": ["leanc"],
                       "hostLto": ["ld.lld"] if image["os"] == "linux" else ["ld or ld64.lld"],
                       **({"leanSdk": ["xcrun", "lipo"]} if image["os"] == "macos" else {})})


def replay(root, work, prefix):
    """Replay the checked portable driver through Lean and Rust without Python on PATH."""
    replay = work/"offline link"
    inputs = replay/"in"
    inputs.mkdir(parents=True)
    for name in ("index.json", "unit0.c"):
        shutil.copyfile(work/"parity.temps"/name, inputs/name)
    index = json.loads((inputs/"index.json").read_bytes())
    tools = dict(leanc=str(prefix/"bin/leanc"), runtime=str(root/".lake/build/lib/libllvqm_LLVQM.a"))
    minimal = prefix/"lib/lean/libinitialize_minimal.a"
    if minimal.is_file():
        tools["minimalInit"] = str(minimal)
    request = dict(schema="llvqm.link/1", action="build", target=index["target"], tools=tools,
                   input=dict(kind="control/2", portable=True, units=["LLVQMHostMain"]),
                   hostLto=False, saveTemps=False)
    paths = replay/"tools"
    paths.mkdir()
    for name in ("xcrun", "ld", "as", "clang", "cc", "ar", "dirname", "readlink"):
        if program := shutil.which(name):
            (paths/name).symlink_to(program)
    env = dict(PATH=os.pathsep.join([str(prefix/"bin"), str(paths)]), HOME=str(replay), TMPDIR=str(replay),
               LLVQM_PYTHON=str(replay/"no-python"))
    result = subprocess.run([root/".lake/build/bin/llvqm", "--link-native"], cwd=replay,
                            input=json.dumps(request), env=env, text=True, stdout=subprocess.PIPE)
    _require(result.returncode == 0 and json.loads(result.stdout) == dict(
        schema="llvqm.link-result/1", status="ok", program="program", artifacts=[]),
        f"offline Lean driver failed to link: {result.stdout}")
    alone = work/"standalone"
    alone.mkdir()
    app = alone/"app"
    (replay/"out/program").replace(app)
    result = subprocess.check_output([app, "--inputs", '{"n":"7"}'], text=True,
                                     cwd=alone, env={"PATH": "", "HOME": str(alone)})
    _require(result.strip() == "1", "standalone Rust link produced the wrong result")
    return "Lean to Rust replay passed without Python or Cargo on PATH, standalone executable ran alone"
