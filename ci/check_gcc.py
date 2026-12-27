"""Run and regrade the four GNU GCC and LLC 2 parity tasks."""
import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile
from time import perf_counter_ns


ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT/"examples/gcc"
SOURCES = ("Main.c", "Main.llc", "Parity.c", "Parity.h", "Parity.llc", "Reuse.c", "Reuse.llc")
TOOLS = ("gcc", "llvqm")
TASKS = ("initial", "change", "repair", "reuse")
SCHEMA = "llvqm.gcc/1"
TIMEOUT = 300
SETTINGS = dict(clock="perf_counter_ns", timeout_s=TIMEOUT, ccache=False,
                cache="new trial directory, existing SDK and OS caches",
                interval="sum of user commands excluding edits, setup and scoring",
                options=["-v"], order="alternate drivers, GNU GCC first on odd trials")
ENV = dict(os.environ, LC_ALL="C", LANG="C", CCACHE_DISABLE="1", GCC_COLORS="",
           ELAN_TOOLCHAIN=(ROOT/"lean-toolchain").read_text().strip())


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def identify(path):
    path = Path(path).absolute()
    return dict(path=str(path), realpath=str(path.resolve()), sha256=sha(path))


def probe(*args):
    return subprocess.check_output(args, env=ENV, input="", stderr=subprocess.PIPE,
                                   encoding="utf-8", timeout=30).strip()


def gnu_gcc(name):
    """A driver named gcc, and even __GNUC__ alone, can both denote Clang."""
    path = shutil.which(name)
    if not path:
        raise ValueError(f"GNU GCC not found: {name}")
    banner = probe(path, "--version")
    if "Free Software Foundation" not in banner:
        raise ValueError(f"expected GNU GCC, got {banner.splitlines()[:1]} from {path}")
    version = probe(path, "-dumpfullversion", "-dumpversion")
    macros = probe(path, "-dM", "-E", "-x", "c", "-")
    if ("__clang__" in macros or not re.fullmatch(r"\d+\.\d+(\.\d+)?", version)
            or f"#define __GNUC__ {version.split('.')[0]}" not in macros.splitlines()):
        raise ValueError(f"expected GNU C predefined macros for GCC {version} at {path}")
    return dict(**identify(path), banner=banner, version=version,
                target=probe(path, "-dumpmachine"))


def compiler(name):
    if name:
        return gnu_gcc(name)
    if sys.platform == "darwin":
        candidates = {p.name for d in os.get_exec_path() for p in Path(d).glob("gcc-[0-9]*")
                      if re.fullmatch("gcc-[0-9]+", p.name)}
        for candidate in sorted(candidates, key=lambda n: int(n[4:]), reverse=True):
            try:
                return gnu_gcc(candidate)
            except (OSError, ValueError, subprocess.SubprocessError):
                continue
    return gnu_gcc("gcc")


def tools(gcc):
    info = {}
    for name in TOOLS:
        try:
            if name == "gcc":
                driver = compiler(gcc)
                archiver = shutil.which("ar")
                if not archiver:
                    raise ValueError("ar not found")
                ar = identify(archiver)
            else:
                path = ROOT/"bin/llvqm"
                driver = dict(**identify(path), version=probe(path, "--version"),
                              kernel=identify(ROOT/".lake/build/bin/llvqm"),
                              sdk=json.loads(probe(path, "--abi-profile"))["profile"],
                              lean=probe("lean", "--version"))
                ar = identify(ROOT/"bin/qar")
            info[name] = dict(driver=driver, archiver=ar)
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            info[name] = {"unavailable": str(exc)}
    return info


def names(tool):
    return ("c", "o", "a", "ar") if tool == "gcc" else ("llc", "oq", "aq", "qar")


def edit(tool, task):
    """The same line of each client is the edit site for both challenges."""
    original = ', result);' if tool == "gcc" else "return result"
    if task == "change":
        return original, original.replace("result", "!result")
    return original.replace("result", "reslut"), original


def procedure(tool, task):
    src, obj, _, _ = names(tool)
    client = "Reuse" if task == "reuse" else "Main"
    compile_args = [tool, *SETTINGS["options"], "-c", f"{client}.{src}"]
    link_args = [tool, *SETTINGS["options"], f"{client}.{obj}"]
    if task == "initial":
        compile_args += [f"Parity.{src}"]
    elif tool == "llvqm":
        compile_args += ["-L.", "-lparity"] if task == "reuse" else ["-I."]
    link_args += ["-L.", "-lparity"] if task == "reuse" else [f"Parity.{obj}"]
    steps = []
    if task == "repair":
        steps.append(dict(action="diagnose", argv=compile_args))
    if task in ("change", "repair"):
        steps.append(dict(action="edit", file=f"Main.{src}", replace=list(edit(tool, task))))
    steps += [dict(action="compile", argv=compile_args), dict(action="link", argv=link_args+["-o", "app"])]
    for n in (6, 7):
        args = [str(n)] if tool == "gcc" else ["--inputs", '{"n":"%d"}' % n]
        steps.append(dict(action="run", argv=["./app", *args], expected=str((n % 2) ^ (task == "change"))))
    return steps


def plan():
    return {tool: {task: procedure(tool, task) for task in TASKS} for tool in TOOLS}


def order(trials):
    if type(trials) is not int or trials <= 0:
        raise ValueError("trials must be a positive integer")
    for i in range(1, trials+1):
        for tool in TOOLS if i % 2 else reversed(TOOLS):
            yield i, tool


def snapshot(directory):
    """Track byte identity and replacement of protected objects, even on deterministic builds."""
    result = {}
    for p in sorted(directory.iterdir()):
        st = p.stat()
        result[p.name] = dict(bytes=st.st_size, mtime_ns=st.st_mtime_ns, inode=st.st_ino)
        if p.name != "app":
            result[p.name]["sha256"] = sha(p)
    return result


def invoke(directory, argv):
    start = perf_counter_ns()
    proc = subprocess.run(argv, cwd=directory, env=ENV, stdin=subprocess.DEVNULL,
                          capture_output=True, encoding="utf-8", errors="replace", timeout=TIMEOUT)
    return dict(argv=argv, elapsed_ns=perf_counter_ns()-start, code=proc.returncode,
                stdout=proc.stdout, stderr=proc.stderr)


def substitute(path, old, new):
    body = path.read_text()
    if body.count(old) != 1:
        raise ValueError(f"expected exactly one {old!r} in {path.name}")
    path.write_text(body.replace(old, new))


def measure(row, directory, driver):
    row["before"] = snapshot(directory)
    for step in procedure(row["tool"], row["task"]):
        action = step["action"]
        if action == "edit":
            start = perf_counter_ns()
            substitute(directory/step["file"], *step["replace"])
            row["steps"].append(dict(action=action, elapsed_ns=perf_counter_ns()-start))
        else:
            argv = step["argv"]
            result = invoke(directory, argv if action == "run" else [driver, *argv[1:]])
            row["steps"].append(dict(action=action, **result))
            if (result["code"] != 0) != (action == "diagnose"):
                break
    row["after"] = snapshot(directory)


def traces(tool, stderr):
    """Count recognized driver trace entries, without treating them as user commands."""
    internal, compiled = Counter(), []
    for line in stderr.splitlines():
        if not line.startswith(" "):
            continue
        try:
            words = shlex.split(line)
        except ValueError:
            continue
        if len(words) < 2:
            continue
        cmd = Path(words[0]).name
        if tool == "gcc" and cmd in {"cc1", "as", "collect2", "ld"}:
            internal[cmd] += 1
            if cmd == "cc1":  # The same name can also be passed via -dumpbase.
                compiled.extend(sorted({w for w in words if Path(w).suffix == ".c"}))
        if tool == "llvqm":
            if cmd in {"lean", "leanc", "llvqm-checker", "clang"} or (cmd == "llvqm" and words[1].startswith("--")):
                internal[cmd] += 1
            if cmd == "compile":
                compiled.append(words[1])
    return internal, compiled


def diagnostic(tool, message):
    if tool == "gcc":
        return bool(re.search(r"^Main\.c:8:20: error: .*reslut.*undeclared", message, re.M))
    return bool(re.search(r"^Main\.llc:6:10: error: Unknown identifier .reslut.", message, re.M))


def inputs():
    return {name: sha(FIXTURES/name) for name in SOURCES}


def prepare(row, directory, info, seed):
    tool, task = row["tool"], row["task"]
    src, obj, lib, archiver = names(tool)
    module, archive = f"Parity.{obj}", f"libparity.{lib}"
    if task == "change":
        return  # Continue from the first build without replacing anything.
    client = "Reuse" if task == "reuse" else "Main"
    shutil.copyfile(FIXTURES/f"{client}.{src}", directory/f"{client}.{src}")
    if tool == "gcc":
        shutil.copyfile(FIXTURES/"Parity.h", directory/"Parity.h")
    if task == "initial":
        shutil.copyfile(FIXTURES/f"Parity.{src}", directory/f"Parity.{src}")
    elif task == "repair":
        (directory/module).write_bytes(seed)
        substitute(directory/f"Main.{src}", *reversed(edit(tool, task)))
    else:
        with tempfile.TemporaryDirectory() as tmp:
            supplier = Path(tmp)
            (supplier/module).write_bytes(seed)
            setup = invoke(supplier, [info["archiver"]["path"], "rcs", archive, module])
            row["setup"] = dict(**setup, object_sha256=sha(supplier/module))
            if setup["code"]:
                raise ValueError(f"{archiver} failed to prepare {archive}")
            shutil.copyfile(supplier/archive, directory/archive)


def sequence(tool, number, info):
    seed = None
    for group in (("initial", "change"), ("repair",), ("reuse",)):
        # By the time we compile Reuse, the earlier sources and objects are gone.
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            for task in group:
                row = dict(trial=number, tool=tool, task=task, steps=[])
                try:
                    if "unavailable" in info:
                        row["missing"] = info["unavailable"]
                    elif task != "initial" and seed is None:
                        row["missing"] = "initial build did not produce a usable library"
                    else:
                        prepare(row, directory, info, seed)
                        measure(row, directory, info["driver"]["path"])
                        if task == "initial" and grade(row, info, None)["status"] == "passed":
                            seed = (directory/f"Parity.{names(tool)[1]}").read_bytes()
                except (OSError, ValueError, subprocess.SubprocessError) as exc:
                    row["error"] = str(exc)
                yield row


def artifact_error(row, info, initial):
    tool, task = row["tool"], row["task"]
    src, obj, lib, _ = names(tool)
    client = "Reuse" if task == "reuse" else "Main"
    source, module, archive = f"{client}.{src}", f"Parity.{obj}", f"libparity.{lib}"
    before, after = row["before"], row["after"]
    expected = {source} | ({"Parity.h"} if tool == "gcc" else set())
    if task == "initial":
        expected.add(f"Parity.{src}")
    elif task == "change":
        expected.update([f"Parity.{src}", module, f"Main.{obj}", "app"])
        if before != initial:
            return "change must start from the completed initial build"
    elif task == "repair":
        expected.add(module)
    else:
        expected.add(archive)
        setup = row["setup"]
        if (setup["code"] or setup["argv"] != [info["archiver"]["path"], "rcs", archive, module]
                or setup["object_sha256"] != initial[module]["sha256"]):
            return "expected an archive of the original library object"
    if set(before) != expected:
        return f"wrong starting files, expected {sorted(expected)}"
    produced = {"app", f"{client}.{obj}"} | ({module} if task == "initial" else set())
    if set(after) != expected | produced or not all(after[name]["bytes"] > 0 for name in produced):
        return "wrong build outputs"
    if task == "repair" and before[module]["sha256"] != initial[module]["sha256"]:
        return "wrong library object"
    if task == "change" and after[f"Main.{obj}"]["sha256"] == before[f"Main.{obj}"]["sha256"]:
        return "client object was not updated"
    if task != "initial":
        library = archive if task == "reuse" else module
        if before[library] != after[library]:
            return f"library changed during {task}"
    files = inputs()
    for name in expected.intersection(files):
        start = finish = files[name]
        if name == source and task in ("change", "repair"):
            old, new = edit(tool, task)
            text = (FIXTURES/name).read_text()
            if task == "change":
                finish = hashlib.sha256(text.replace(old, new).encode()).hexdigest()
            else:
                start = hashlib.sha256(text.replace(new, old).encode()).hexdigest()
        if before[name]["sha256"] != start or after[name]["sha256"] != finish:
            return f"unexpected edit to {name}"
    return None


def command_error(row, info, compiled, rejected):
    tool, task = row["tool"], row["task"]
    steps = procedure(tool, task)
    if len(row["steps"]) != len(steps):
        return "unexpected command exit, see steps"
    for expected, actual in zip(steps, row["steps"], strict=True):
        action = expected["action"]
        if actual["action"] != action or type(actual["elapsed_ns"]) is not int or actual["elapsed_ns"] <= 0:
            return f"invalid {action} record"
        if action == "edit":
            continue
        argv = expected["argv"]
        if action != "run":
            argv = [info["driver"]["path"], *argv[1:]]
        if actual["argv"] != argv or type(actual["code"]) is not int:
            return f"wrong command record for {action}"
        if action == "diagnose":
            if actual["code"] <= 0 or not diagnostic(tool, actual["stderr"]):
                return "expected an error at the misspelled reslut"
        elif actual["code"] != 0:
            return f"{action} failed"
        if action == "run" and actual["stdout"] != expected["expected"]+"\n":
            return f"wrong answer for {argv[-1]}"
    client = "Reuse" if task == "reuse" else "Main"
    src = names(tool)[0]
    wanted = [f"{client}.{src}"] + ([f"Parity.{src}"] if task == "initial" else [])
    if sorted(compiled) != sorted(wanted) or rejected != (wanted if task == "repair" else []):
        return f"wrong source compilation trace, expected {wanted}"
    return None


def grade(row, info, initial):
    counts, compiled, rejected = Counter(), [], []
    elapsed = 0
    for step in row["steps"]:
        if step["action"] != "edit":
            elapsed += step["elapsed_ns"]
        if step["action"] in ("compile", "link", "diagnose"):
            launches, sources = traces(row["tool"], step["stderr"])
            counts.update(launches)
            (rejected if step["action"] == "diagnose" else compiled).extend(sources)
    reason = (row.get("error") or row.get("missing") or command_error(row, info, compiled, rejected)
              or artifact_error(row, info, initial))
    status = "missing" if row.get("missing") else "failed" if reason else "passed"
    return dict(status=status, reason=reason, elapsed_ns=elapsed or None, compiled=compiled,
                rejected=rejected, internal=dict(counts))


def score(report):
    if (report["schema"] != SCHEMA or report["fixtures"] != inputs()
            or report["procedure"] != plan() or report["settings"] != SETTINGS):
        raise ValueError("wrong parity comparison schema, fixtures, settings or procedure")
    for tool in TOOLS:
        info = report["tools"][tool]
        if "unavailable" in info:
            continue
        driver = info["driver"]
        if (not driver["version"] or not Path(driver["realpath"]).is_absolute()
                or not re.fullmatch("[0-9a-f]{64}", driver["sha256"])):
            raise ValueError(f"missing driver identity for {tool}")
        if tool == "gcc" and ("Free Software Foundation" not in driver["banner"]
                              or driver["version"] not in driver["banner"] or not driver["target"]):
            raise ValueError("missing GNU GCC identity")
    results = {tool: {task: [] for task in TASKS} for tool in TOOLS}
    initial = None
    required = ((i, tool, task) for i, tool in order(report["trials"]) for task in TASKS)
    for expected, row in zip(required, report["records"], strict=True):
        _, tool, task = expected
        if type(row["trial"]) is not int or (row["trial"], row["tool"], row["task"]) != expected:
            raise ValueError(f"expected exactly one ordered record for {expected}")
        assessed = grade(row, report["tools"][tool], initial)
        if task == "initial":
            initial = row.get("after")
        results[tool][task].append(assessed)
    for tool in TOOLS:
        for task, grades in results[tool].items():
            attempts = [s["elapsed_ns"] for s in grades if s["status"] == "passed"]
            edits = sum(step["action"] == "edit" for step in procedure(tool, task))
            results[tool][task] = dict(passed=len(attempts), total=len(grades),
                                       failed=sum(s["status"] == "failed" for s in grades),
                                       missing=sum(s["status"] == "missing" for s in grades),
                                       median_ns=statistics.median(attempts) if attempts else None,
                                       commands=len(procedure(tool, task))-edits, edits=edits, grades=grades)
    return results


def benchmark(gcc, trials):
    info = tools(gcc)
    report = dict(schema=SCHEMA, trials=trials, started=datetime.now(timezone.utc).isoformat(),
                  tools=info, system=dict(os=platform.platform(), cpu=platform.machine(),
                                          python=sys.version, toolchain=ENV["ELAN_TOOLCHAIN"],
                                          llvm_bin=ENV.get("LLVM_BIN"), locale=ENV["LC_ALL"]),
                  fixtures=inputs(), procedure=plan(), records=[], settings=SETTINGS)
    for i, tool in order(trials):
        print(f"{i}/{trials} {tool}", file=sys.stderr, flush=True)
        report["records"].extend(sequence(tool, i, info[tool]))
    report["results"] = score(report)
    return report


def summary(report):
    results = score(report)
    if results != report["results"]:
        raise ValueError("saved scores differ from the recorded commands and artifacts")
    print("| Task | Driver | Passed | Failed | Missing | Median ms | Link median ms | Commands | Edits |")
    print("| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    status = 0
    for task in TASKS:
        for tool in TOOLS:
            r = results[tool][task]
            ms = "-" if r["median_ns"] is None else f"{r['median_ns']/1e6:.3f}"
            rows = (row for row in report["records"] if row["tool"] == tool and row["task"] == task)
            links = [s["elapsed_ns"] for row, grade in zip(rows, r["grades"], strict=True)
                     if grade["status"] == "passed" for s in row["steps"] if s["action"] == "link"]
            link_ms = f"{statistics.median(links)/1e6:.3f}" if links else "-"
            print(f"| {task} | {tool} | {r['passed']}/{r['total']} | {r['failed']} | {r['missing']} "
                  f"| {ms} | {link_ms} | {r['commands']} | {r['edits']} |")
            if r["failed"]:
                status = 1
            elif r["missing"] and not status:
                status = 3
            for i, item in enumerate(r["grades"], start=1):
                if item["reason"]:
                    print(f"{tool}/{task} trial {i}: {item['reason']}", file=sys.stderr)
    return status


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("-o", "--output", type=Path, help="new JSON file for a fresh measurement")
    group.add_argument("--check", type=Path, help="regrade a saved JSON report offline")
    parser.add_argument("--trials", type=int, default=5, help="attempts per driver and task (default 5)")
    parser.add_argument("--gcc", default=os.environ.get("LLVQM_GCC"), help="path or name of GNU GCC")
    args = parser.parse_args()
    if args.check:
        return summary(json.loads(args.check.read_bytes()))
    if args.trials <= 0:
        parser.error("--trials must be positive")
    if args.output.exists() or not args.output.parent.is_dir():
        parser.error("choose a new output file in an existing directory")
    report = benchmark(args.gcc, args.trials)
    with args.output.open("x", encoding="utf-8") as f:
        json.dump(report, f, indent=2, ensure_ascii=False)
        f.write("\n")
    return summary(report)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, KeyError, TypeError, ValueError) as exc:
        print(f"check_gcc: {exc}", file=sys.stderr)
        sys.exit(1)
