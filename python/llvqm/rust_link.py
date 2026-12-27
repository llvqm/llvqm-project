"""Private llvqm.link/1 adapter. Only the parent publishes a verified image."""
import os
from pathlib import Path
import subprocess

from . import executable, host_aot, host_lto, macos, qir
from .artifacts import strict_json
from .core import BUILD, ROOT, Error, ToolUnavailable
from .driver import report, verbose


def select(linker, target):
    if linker == "python":
        return None
    if linker != "rust":
        raise Error(f"unknown linker: {linker}")
    if not target:
        raise Error("--linker=rust requires a host executable link")
    override = os.environ.get("LLVQM_RUST_LINKER")
    paths = [Path(override).absolute()] if override is not None else [
        BUILD/"bin/llvqm-link", ROOT/"native/qlink/target/debug/llvqm-link"]
    for path in paths:
        if path.is_file() and os.access(path, os.X_OK):
            return path
    raise ToolUnavailable(f"Rust linker unavailable: {', '.join(map(str, paths))}. "
                          "Build with cargo build --locked --manifest-path native/qlink/Cargo.toml "
                          "or set LLVQM_RUST_LINKER.")


def _jobs(jobs):
    if not isinstance(jobs, list):
        raise Error("llvqm-link: missing job list")
    for job in jobs:
        if (not isinstance(job, dict) or set(job) != {"phase", "argv", "stdin", "output"}
                or not isinstance(job["phase"], str) or not isinstance(job["argv"], list)
                or not job["argv"] or not all(isinstance(arg, str) for arg in job["argv"])
                or not all(job[k] is None or isinstance(job[k], str) for k in ("stdin", "output"))):
            raise Error("llvqm-link: invalid job")
        if job.get("stdin"):
            report("generate", job["stdin"])
        report(*job["argv"])


def _modules(inputs):
    if inputs["kind"] == "control/2":
        return inputs["units"]
    return ["host.c", *(f"part{i}.qir" for i in range(inputs["parts"]))]


def _invoke(helper, target, inputs, tools, save, full, *, work=None, env=None):
    action = "preview" if work is None else "build"
    request = dict(schema="llvqm.link/1", action=action, target=target, input=inputs,
                   tools=tools, hostLto=full, saveTemps=save, verbose=verbose())
    if full:
        if override := os.environ.get("LLVQM_LTO_LINKER"):
            request["ltoLinker"] = os.path.abspath(override)
        report("host-lto", "full", target["os"], target["cpu"], *_modules(inputs))
    report(helper, action, inputs["kind"])
    result = subprocess.run([helper], input=executable.encode(request), cwd=work, env=env, capture_output=True)
    try:
        doc = strict_json(result.stdout)
    except Error as exc:
        detail = result.stderr.decode(errors="replace").strip() or str(exc)
        raise Error(f"llvqm-link exited with {result.returncode}: {detail}") from exc
    if not isinstance(doc, dict) or doc.get("schema") != "llvqm.link-result/1":
        raise Error("llvqm-link: expected llvqm.link-result/1")
    if "jobs" in doc:
        _jobs(doc["jobs"])
    if result.returncode or doc.get("status") == "error":
        error = doc.get("error")
        if isinstance(error, dict) and error.get("diagnostic"):
            raise Error(f"llvqm-link {error.get('phase')}: {error['diagnostic']}")
        raise Error(f"llvqm-link failed (exit {result.returncode})")
    fields = {"schema", "status"}
    if work is not None:
        fields.update(("program", "artifacts"))
    if work is None or verbose():
        fields.add("jobs")
    if (set(doc) != fields or doc["status"] != ("preview" if work is None else "ok")
            or ("jobs" in doc and not doc["jobs"])):
        raise Error(f"llvqm-link: invalid {action} result")
    return doc


def _build(helper, work, index, inputs, sources, tools, env, keep, artifacts):
    incoming, out = work/"in", work/"out"
    incoming.mkdir()
    (incoming/"index.json").write_bytes(executable.encode(index))
    for name, data in sources.items():
        (incoming/name).write_bytes(data)
    full = index["optimization"]["hostLto"]
    target = index["target"]
    if full and keep is not None:
        artifacts.extend(["host-lto.o", "host-lto.json"])
    try:
        doc = _invoke(helper, target, inputs, tools, keep is not None, full, work=work, env=env)
    except (Error, OSError) as exc:
        if full:
            raise host_lto.failure(exc, executable.Target(**target)) from exc
        raise
    # Only open filenames derived here, never paths supplied in the reply.
    names = {"program", *artifacts}
    if (doc.get("program") != "program" or doc.get("artifacts") != artifacts
            or out.is_symlink() or not out.is_dir() or {p.name for p in out.iterdir()} != names):
        raise Error("llvqm-link: unexpected output files")
    for name in names:
        path = out/name
        if path.is_symlink() or not path.is_file() or not path.stat().st_size:
            raise Error(f"llvqm-link: invalid output {name}")
    if not os.access(out/"program", os.X_OK):
        raise Error("llvqm-link: program is not executable")
    if keep is not None:
        keep.update(sources)
        keep.update({name: (out/name).read_bytes() for name in artifacts})
    if full:
        report("host-lto", "verified", target["os"], target["cpu"], "host-lto.o")
    (out/"program").replace(work/"program")


def _llvm(tool):
    return dict(clang=tool("clang"), llvmLink=tool("llvm-link"), opt=tool("opt"))


def build_qir(helper, work, sources, index, keep):
    count = len(sources) - 1
    inputs = dict(kind="qir/1", parts=count)
    tools = _llvm(lambda name: os.path.abspath(qir.llvm(name)))
    artifacts = []
    if keep is not None:
        artifacts = ["host.bc", *(f"part{i}.bc" for i in range(count)), "linked.bc", "linked.ll", "program.s"]
    _build(helper, work, index, inputs, {k: v.encode() for k, v in sources.items()},
           tools, qir._llvm_env(), keep, artifacts)


def build_control(helper, work, names, code, portable, native, sdk, index, keep):
    compiler, libraries, _, env = native
    runtime, *archives = libraries
    if sdk:
        # macos.tools has checked every slice and built the target runtime.
        tools = dict(xcrun=compiler[0], sdk=str(sdk.resolve()), runtime=str(runtime),
                     archives=list(map(str, archives)))
    else:
        # Preserve the leanc basename for toolchain proxies such as elan.
        tools = dict(leanc=os.path.abspath(compiler[0]), runtime=str(runtime))
        if archives:
            tools["minimalInit"] = str(archives[0].resolve())
    inputs = dict(kind="control/2", portable=portable, units=names)
    sources = {f"unit{i}.c": data for i, data in enumerate(code)}
    artifacts = []
    if index["optimization"]["hostLto"] and keep is not None:
        artifacts = [f"unit{i}.bc" for i in range(len(names))]
    _build(helper, work, index, inputs, sources, tools, env, keep, artifacts)


def _preview(helper, target, inputs, tools, save, full):
    platform = dict(os=target.os, cpu=target.cpu, minimum=target.minimum)
    _invoke(helper, platform, inputs, tools, save, full)


def preview_qir(helper, target, count, directory, save, full):
    if target.sdk:
        raise Error("--lean-sdk requires a version 2 executable")
    _preview(helper, target, dict(kind="qir/1", parts=count), _llvm(lambda name: str(directory/name)), save, full)


def preview_control(helper, target, units, save, full):
    if units is None:
        report("qlink", "conditional on selected callbacks", "one representative user unit")
        units = ["<selected user module>"]
    inputs = dict(kind="control/2", portable=not units, units=[*units, host_aot.RUNNER])
    if target.sdk:
        archives = macos.archive_paths(target.sdk, minimal=not units)
        tools = dict(xcrun="xcrun", sdk=str(target.sdk), runtime=host_aot.ARCHIVE.name,
                     archives=list(map(str, archives)))
    elif not target.native:
        raise Error(f"missing target Lean SDK for {target.cpu}. Pass --lean-sdk DIR.")
    else:
        tools = dict(leanc="leanc", runtime=host_aot.ARCHIVE.name)
        if not units:
            tools["minimalInit"] = host_aot.MINIMAL_INIT
    _preview(helper, target, inputs, tools, save, full)
