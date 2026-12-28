"""Developer-side operations for check_hosts.py. Only the builder needs Lake."""
from __future__ import annotations

import gzip
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tempfile
from time import perf_counter

import host_image
from check_hosts import (FLAGS, LINUX, MAC, MINIMUM, ROOT, digest, identity, inspect_app, machine, read,
                         require, sha, write)
from llvqm.host_aot import MINIMAL_INIT
from llvqm.objects import Object

FIXTURE = ROOT/"examples/qlink/matrix"
SOURCES = ("Main.llq", "Feedback.llq", "Decision.lean")
ARCHIVE = ["Main.oq", "-Llib", "-lFeedback"]
OBJECTS = ["Main.oq", "Feedback.oq", "Decision.oq"]
ENTRY = 'retry (input Bool "want")'


def command(work, *args, reject=(), diagnostics=False, overrides=None):
    cmd = list(map(str,args))
    env = dict(os.environ, LLVQM_PYTHON="/absent")
    if overrides:
        env.update(overrides)
    p = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True, timeout=1200)
    if reject:
        require(p.returncode != 0 and all(text in p.stderr for text in reject),
                f"expected diagnostic {reject} from {cmd}, got {p.returncode}: {p.stderr}")
        return p.stderr.strip()
    require(not p.returncode, f"{cmd} exited {p.returncode}:\n{p.stderr}")
    return (p.stderr if diagnostics else p.stdout).strip()


def cli(work, tool, *args, **kwargs):
    return command(work, ROOT/"bin"/tool, *args, **kwargs)


def hashes(files):
    return {name: sha(data) for name,data in sorted(files.items())}


def compile_fixture(work):
    """Materialize one new source tree and relocate only the compiled inputs."""
    work.mkdir()
    inputs = {}
    with tempfile.TemporaryDirectory(prefix="llvqm source ") as tmp:
        src = Path(tmp).resolve()
        for name in SOURCES:
            shutil.copyfile(FIXTURE/name, src/name)
        cli(src, "llvqm", "-g", "-c", *SOURCES)
        cli(src, "qar", "rcs", "libFeedback.aq", "Feedback.oq", "Decision.oq")
        for name in OBJECTS:
            obj = Object.read(src/name)
            inputs[name] = (src/name).read_bytes()
            inputs[name+".c"] = obj.c
            require(str(src).encode() not in inputs[name], f"absolute source directory stored in {name}")
            require(obj.debug_file == obj.index["source"], f"missing debug source in {name}")
        inputs["libFeedback.aq"] = (src/"libFeedback.aq").read_bytes()
    # No source file or original object remains at the original path.
    (work/"lib").mkdir()
    (work/"Main.oq").write_bytes(inputs["Main.oq"])
    (work/"lib/libFeedback.aq").write_bytes(inputs["libFeedback.aq"])
    abi = json.loads(cli(work, "qlink", "--check-abi", *ARCHIVE))
    require({x["manifest"]["module"][0] for x in abi["objects"]} == {"Main","Feedback","Decision"},
            "incomplete ABI closure")
    cli(work, "llvqm", "-S", "-O1", "-g", *ARCHIVE, "--entry", ENTRY, "-o", "retry.llqir")
    portable = read(work/"retry.llqir")
    require(portable["format"]=="llvqm.ir/2" and all(op["op"]!="host" for b in portable["blocks"]
                                                       for op in b["ops"]), "unused host leaked into retry")
    input_map = read(work/"retry.llqir.debug.json")
    require(any(x.get("file")=="Feedback.llq" and x["line"]==28 for x in input_map["locations"]),
            "lost source coordinate in portable IR")
    for name in ("retry.llqir", "retry.llqir.debug.json"):
        inputs[name] = (work/name).read_bytes()
    return inputs, abi["profile"], str(src)


def relink_inputs(work, inputs):
    work.mkdir()
    for name in OBJECTS:
        (work/name).write_bytes(inputs[name])
    return json.loads(cli(work,"qlink","--check-abi",*OBJECTS))["profile"]


def check_negative(scratch, inputs, sdks, *, linker="lean"):
    """Check dependency drift, SDK version and a wrong-CPU library before publishing."""
    results = {}
    work = scratch/"mismatch"
    relink_inputs(work, inputs)
    app = work/"previous"
    app.write_bytes(b"keep")
    with tempfile.TemporaryDirectory() as src:
        changed = (FIXTURE/"Decision.lean").read_text().replace("a == b","a != b")
        (Path(src)/"Decision.lean").write_text(changed)
        cli(src, "llvqm", "-g", "-c", "Decision.lean")
        shutil.copyfile(Path(src)/"Decision.oq", work/"Decision.oq")
    results["transitive"] = cli(work,"qlink","--linker",linker,*OBJECTS,"-o","previous",
                                reject=("Feedback", "Decision", "ABI import mismatch", "rebuild"))
    require(app.read_bytes() == b"keep", "dependency failure replaced output")
    (work/"Decision.oq").write_bytes(inputs["Decision.oq"])
    if len(sdks) == 2:
        for target, sdk in sdks.items():
            other = next(path for key,path in sdks.items() if key!=target)
            wrong = work/target
            (wrong/"include/lean").mkdir(parents=True)
            header = sdk/"include/lean/version.h"
            test = wrong/"include/lean/version.h"
            version = (ROOT/"lean-toolchain").read_text().strip().split(":v")[-1]
            test.write_text(header.read_text().replace(f'"{version}"','"0.0.0"'))
            cpu = target.split("-")[1]
            args = ["--linker", linker, *OBJECTS, "-arch", cpu, "--lean-sdk", wrong, "-o", "previous"]
            results[target+"-version"] = cli(work,"qlink",*args,reject=(cpu,"expected Lean "+version,"Install"))
            require(app.read_bytes()==b"keep", "version failure replaced output")
            shutil.copyfile(header,test)
            (wrong/"lib").symlink_to(other/"lib", target_is_directory=True)
            results[target+"-slice"] = cli(work,"qlink",*args,reject=("libleancpp.a",f"missing {cpu} slice","Install"))
            require(app.read_bytes()==b"keep", "CPU failure replaced output")
    return results


def tools_and_runtime(target, sdk):
    tools = dict(python=platform.python_version(), lean=command(ROOT,"lean","--version"),
                 lake=command(ROOT,"lake","--version"))
    if target in MAC:
        tools.update(compiler=command(ROOT,"xcrun","--sdk","macosx","clang","--version"),
                     linker=command(ROOT,"xcrun","ld","-version_details"),
                     sdk=command(ROOT,"xcrun","--sdk","macosx","--show-sdk-version"))
        from llvqm.macos import libraries
        libs = libraries(sdk, target.split("-")[1], portable=True)
    else:
        tools.update(compiler=command(ROOT,"leanc","--version"), linker=command(ROOT,sdk/"bin/ld.lld","--version"))
        libs = sorted((sdk/"lib/lean").glob("*.a"))
    require(libs, "no static SDK runtime libraries")
    return tools, dict(version=digest(sdk/"include/lean/version.h"), libraries={p.name:digest(p) for p in libs})


def stages(work, inputs, flags):
    temps = work/"app.temps"
    manifest = read(temps/"manifest.json")
    require(set(manifest["files"]) == {p.name for p in temps.iterdir()}-{"manifest.json"},
            "incomplete saved stages")
    for name, h in manifest["files"].items():
        require(digest(temps/name)==h, f"changed stage {name}")
    require(read(temps/"units.json") == ["Feedback","Decision","LLVQMHostMain"], "wrong native closure")
    for i,name in enumerate(("Feedback","Decision")):
        require((temps/f"unit{i}.c").read_bytes() == inputs[name+".oq.c"], f"changed generated C for {name}")
    data = read(work/"app.debug.json")
    require(data["artifactSha256"]==digest(work/"app"), "wrong debug companion")
    points = {(p.get("file"),p.get("line"),p.get("part")) for p in data["locations"]}
    require({("Feedback.llq",9,0),("Feedback.llq",17,1),("Feedback.llq",21,1)} <= points,
            "lost source locations after linking")
    require(sum(op.get("name")=="cx" for block in data["ir"]["blocks"] for op in block["ops"])
            == (0 if flags[1]=="1" else 2), "wrong logical optimization")
    require((temps/"host-lto.json").exists()==(flags[3]=="1"), "missing or unsolicited LTO")
    if flags[3]=="1":
        lto = read(temps/"host-lto.json")
        require(lto["mode"]=="full" and [r["module"] for r in lto["inputs"]]==read(temps/"units.json"),
                "wrong LLVM inputs")
        for item in [*lto["inputs"],lto["output"]]:
            require(digest(temps/item["file"])==item["sha256"], "LTO receipt mismatch")
    # Compare original bytes of emitted files. Target object code and receipts
    # that include executable hashes are inspected separately.
    exact = {p.name:p.read_bytes() for p in temps.iterdir()
             if p.name not in {"manifest.json", "host-lto.json", "host-lto.o"}}
    logical = {k:data[k] for k in ("ir","locations","changes")}
    return exact, sha(json.dumps(logical, sort_keys=True, ensure_ascii=False).encode())


def link(work, output, inputs, target, sdk, flags, variant, *, linker="lean"):
    output.mkdir()
    args = OBJECTS if variant=="objects" else ARCHIVE
    saved = {name:(work/name).stat() for name in (OBJECTS if variant=="objects"
                                                  else ["Main.oq","lib/libFeedback.aq"])}
    options = ["--linker",linker,"-O1","-g","-save-temps","-flto" if flags[1]=="1" else "-fno-lto",
               "-fhost-lto" if flags[3]=="1" else "-fno-host-lto"]
    if target in MAC:
        options.extend(["-arch",target.split("-")[1],"-mmacosx-version-min="+MINIMUM,"--lean-sdk",sdk])
    app = output/"app"
    # Keep a fully uncached SDK rebuild as the reference for each LTO pair.
    overrides = {"LLVQM_MACOS_CACHE": "0" if variant=="first" else "1"} if target in MAC else {}
    started = perf_counter()
    trace = cli(work, "qlink", "-v", *options, *args, "--stage", "preparePair", "-o", app,
                diagnostics=True, overrides=overrides)
    seconds = perf_counter()-started
    require(trace.count("selected compiled entry")==2 and "HostMain.c" in trace
            and "lean --stdin" not in trace and MINIMAL_INIT not in trace, "unexpected host link path")
    runtime = None
    if target in MAC:
        cpu = target.split("-")[1]
        counts = re.findall(rf"^ qlink runtime {cpu} reused (\d+) compiled (\d+)$", trace, re.M)
        require(len(counts)==1, "missing target runtime counts")
        reused, compiled = map(int, counts[0])
        runtime = dict(reused=reused, compiled=compiled)
    for name, before in saved.items():
        path = work/name
        after = path.stat()
        require((before.st_ino,before.st_mtime_ns)==(after.st_ino,after.st_mtime_ns)
                and path.read_bytes()==inputs[path.name], f"link rebuilt {name}")
    exact, logical = stages(output, inputs, flags)
    exe = inspect_app(app, target, flags)
    require(exe["index"] == read(output/"app.temps/index.json"), "embedded/external index mismatch")
    return dict(executable=exe, inputs=hashes(inputs), intermediates=hashes(exact), logical=logical,
                linkSeconds=round(seconds,6), runtimeObjects=runtime), exact


def same(before, after, label):
    different = sorted(k for k in set(before)|set(after) if before.get(k)!=after.get(k))
    require(not different, f"{label}: byte difference in {different}")


def pack(out, key, app):
    with app.open("rb") as source, gzip.open(out/(key+".gz"), "xb", compresslevel=1) as dest:
        shutil.copyfileobj(source,dest)


def portable_link(work, app, target, sdk, *, linker="lean"):
    """Use the same archive, selecting only the feedback loop without hosts."""
    options = ["-v", "--linker", linker, "-O1", "-fhost-lto", *ARCHIVE, "--entry", ENTRY, "-o", app]
    if target in MAC:
        options.extend(["-arch",target.split("-")[1],"-mmacosx-version-min="+MINIMUM,"--lean-sdk",sdk])
    start = perf_counter()
    trace = cli(work, "qlink", *options, diagnostics=True)
    elapsed = perf_counter()-start
    minimal = (sdk/"lib/lean"/MINIMAL_INIT).is_file()
    require("selected compiled entry" in trace and "PortableMain.c" in trace and "lean --stdin" not in trace
            and (MINIMAL_INIT in trace)==minimal, "unexpected portable link path")
    return dict(executable=inspect_app(app, target, "L0H1", portable=True),
                linkSeconds=round(elapsed,6), minimal=minimal)


def route(package, scratch, common, target, sdk, info):
    package.mkdir()
    print("Building",package,flush=True)
    developer = info["developer"]
    tools, runtime = tools_and_runtime(target, sdk)
    programs, comparisons = {}, {}
    for flags in FLAGS:
        with tempfile.TemporaryDirectory(dir=scratch) as tmp:
            case = Path(tmp).resolve()
            for variant in ("first","second","reuse","objects"):
                if variant=="objects" and flags!=FLAGS[0]:
                    continue
                key = flags+"-"+variant
                if variant in ("first","second"):
                    src = case/("new inputs " + variant)
                    files, profile, directory = compile_fixture(src)
                    require(profile==info["profile"], "SDK changed")
                    same(common, files, key)
                else:
                    directory = None
                    src = scratch/("all objects" if variant=="objects" else "common")
                    files = common
                row, exact = link(src,case/variant,files,target,sdk,flags,variant,linker=info["linker"])
                row["directory"] = directory
                programs[key] = row
                app = case/variant/"app"
                if variant=="first":
                    previous = exact
                else:
                    same(previous, exact, key)
                    if variant=="second":
                        comparisons[flags] = host_image.compare(case/"first/app",app)
                pack(package,key,app)
                print(f"{developer} → {target} {key} {row['linkSeconds']:.2f}s "
                      f"{row['executable']['bytes']} bytes",flush=True)
    with tempfile.TemporaryDirectory(dir=scratch) as tmp:
        app = Path(tmp).resolve()/"app"
        portable = portable_link(scratch/"common", app, target, sdk, linker=info["linker"])
        pack(package, "portable", app)
    write(package/"build.json", dict(info, target=target, tools=tools, runtime=runtime, portable=portable,
                                    programs=programs, comparisons=comparisons))


def build(output, cross_sdk, *, linker="lean"):
    # Store the actual implementation used by the public CLI. Historical
    # "python" records must remain distinct during offline reconciliation.
    if linker == "python":
        linker = "lean"
    require(linker in ("lean", "rust"), "unknown linker")
    developer = machine()
    sdk = Path(command(ROOT,"lean","--print-prefix")).resolve()
    sdks = {developer:sdk}
    if cross_sdk:
        require(developer in MAC, "cross-linking requires macOS")
        sdks[next(host for host in MAC if host!=developer)] = cross_sdk.resolve()
    output = output.resolve()
    output.mkdir(parents=True)
    with tempfile.TemporaryDirectory(prefix="llvqm-host-") as tmp:
        scratch = Path(tmp).resolve()
        common, profile, _ = compile_fixture(scratch/"common")
        require(relink_inputs(scratch/"all objects",common) == profile, "relocated ABI differs")
        info = dict(identity=identity(), developer=developer, system=platform.platform(), linker=linker,
                    profile=profile, commonInputs=hashes(common),
                    negative=check_negative(scratch,common,sdks,linker=linker))
        for target, sdk in sdks.items():
            route(output/(developer+"-to-"+target),scratch,common,target,sdk,info)
        require(info["identity"] == identity(), "source changed during the build")
