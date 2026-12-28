"""Compare the public driver with records made by the released v0.1.3 sources."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

BASE = Path(__file__).resolve().parents[1]
GOLDEN = BASE/"ci/compatibility/v0.1.3.json"
VERSION = "0.1.3"
REFERENCE = dict(version=VERSION, revision="b9539f8f5d3eb0e0d12f3f67a054fbc84284544d",
                 sourceSha256="16ec2a8c249cbe40d55ca5dca33da888e2d4f6b3659764449ea088822e2e1caf")
SAMPLES = ("parity.llc", "select.llc", "bell.llq", "adaptive.llq", "levels.llq", "first-hit-v2.llqir",
           "first-hit-v2.llq", "parity-v2.llcir", "physical.qasm", "runtime-family.llq", "device/bell.llq")
TOOLS = set("compile verify run inspect opt export replay check-isa qjit debug reduce reproduce build verify-build "
            "report profile qlink qar qnm qobjdump qsize qstrip driver".split())
LLVM = {"qjit", "reduce", "reproduce", "orc", "executable", "launch"}
SCHEMA = "llvqm.cli-compatibility/1"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, allow_nan=False, separators=(",", ":")).encode()


def select(doc, *fields):
    return {field: doc[field] for field in fields}


def check_reference(archive, root):
    """Require the published source and compare the supplied build tree with its files."""
    require(sha(archive.read_bytes()) == REFERENCE["sourceSha256"], "wrong v0.1.3 archive digest")
    with tarfile.open(archive, "r:gz") as source:
        for row in source:
            name = row.name.removeprefix("llvqm-0.1.3/")
            if name == "SOURCE.json":
                continue
            path = root/name
            require(path.is_file() and not path.is_symlink() and path.read_bytes() == source.extractfile(row).read(),
                    f"changed reference source {name}")


class Corpus:
    def __init__(self, tool, work, *, offline=False, reference=False):
        self.tool = tool.resolve()
        self.work = work
        self.env = dict(os.environ)
        for k in list(self.env):
            if k.startswith(("LLVQM_", "PYTHON", "LEAN_")):
                del self.env[k]
        self.env.update(LLVQM_PYTHON=sys.executable if reference else "/absent", PYTHONDONTWRITEBYTECODE="1",
                        NO_COLOR="1", TERM="dumb")
        self.reference = reference
        self.offline = offline
        if offline:
            self.env = dict(PATH="", HOME=str(work), LEAN_PATH="/absent", LEAN_SYSROOT="/absent",
                            LLVM_BIN="/absent", LLVQM_PYTHON="/absent", PYTHONHOME="/absent")
        self.files = {}
        self.cases = {}
        for name in SAMPLES:
            # The WSL checkout may be mounted from Windows with CRLF text.
            self.write(name, (BASE/"examples"/name).read_bytes().replace(b"\r\n", b"\n"))

    def write(self, path, data):
        (self.work/path).parent.mkdir(exist_ok=True, parents=True)
        (self.work/path).write_bytes(data)
        self.files[path] = sha(data)

    def read(self, file):
        return json.loads((self.work/file).read_bytes())

    def invoke(self, *args):
        return subprocess.run([self.tool, *args], cwd=self.work, env=self.env, capture_output=True,
                              stdin=subprocess.DEVNULL, timeout=180)

    def case(self, name, args, *, exit=0, project=None, check="stdout", error=None, stderr_json=False):
        require(name not in self.cases, f"duplicate check {name}")
        p = (subprocess.run(args, cwd=self.work, env=self.env, capture_output=True, timeout=60)
             if name == "launch" else self.invoke(*args))
        require(p.returncode == exit, f"{name} exited {p.returncode}, expected {exit}\n"
                + (p.stderr or p.stdout)[:650].decode(errors="replace"))
        if error is not None:
            require(not p.stdout and error in p.stderr.decode(), f"wrong diagnostic for {name}: {p.stderr[:300]}")
            view = error
            check = "diagnostic containing " + error
        elif stderr_json:
            require(not p.stdout, f"{name} unexpectedly wrote stdout")
            view = project(json.loads(p.stderr))
        else:
            require(not p.stderr, f"{name}: {p.stderr[:300]}")
            view = project(p) if project else p.stdout.decode()
        command = args[0] if args[0] in TOOLS else "driver"
        self.cases[name] = dict(command=command, args=args, exit=exit, check=check, sha256=sha(canonical(view)))
        return p.stdout

    def machine(self, name, *args, exit=0, project=None, check="JSON"):
        def read(p):
            result = json.loads(p.stdout)
            return project(result) if project else result
        return json.loads(self.case(name, list(args), exit=exit, check=check, project=read))

    def emit(self, name, args, file, *, exact=False):
        path = self.work/file
        require(not path.exists(), f"unrelated output {file}")

        def check(p):
            require(not p.stdout and path.is_file() and path.stat().st_size, f"missing file {file}")
            return sha(path.read_bytes()) if exact else True
        self.case(name, [*args, "-o", file], check=f"{file} " + ("bytes" if exact else "created"), project=check)

    def sources(self):
        self.case("expand", ["-E", "parity.llc"])
        self.case("syntax", ["-fsyntax-only", "parity.llc"])
        self.case("deps", ["-M", "bell.llq"])
        for name, before, after in [("parity", b"true false", b"true true"), ("select", b"1)) false", b"1)) true")]:
            source = name+".llc"
            changed = "changed "+source
            text = (self.work/source).read_bytes()
            require(text.count(before) == 1, f"changed fixture {name}")
            self.write(changed, text.replace(before, after))
            self.machine("run-"+name, "run", source, "--json")
            self.machine("change-"+name, "run", changed, "--json")
            self.emit("compile-"+name, ["compile", changed], name+".llcir", exact=True)
            self.case("verify-"+name, ["verify", name+".llcir"])
        self.case("data-only", ["run", "select.llcir"], exit=2, error="evaluated result")
        self.case("verify-control", ["verify", "parity-v2.llcir"])
        self.write("ordered.llc", "llc 1\n#run (pure (true,false) : Circuit (Bool × Bool))\n".encode())
        self.machine("ordered", "run", "ordered.llc", "--json")
        self.write("Helper.lean", b"def selected := true\n")
        self.write("Imported.llc", b"llc 1\nimport Helper\n#run (pure selected : Circuit Bool)\n")
        self.emit("helper", ["-c", "Helper.lean"], "Helper.oq")
        self.emit("imported", ["-S", "Imported.llc", "Helper.oq"], "closed.llcir", exact=True)
        self.case("verify-imported", ["verify", "closed.llcir"])
        self.write("previous.llcir", b"keep\n")
        for name, body, error in [("hidden", "def hidden := qubit\n#run (pure true : Circuit Bool)", "LLC 1"),
                                  ("readout", "#run (pure 4 : Circuit Nat)", "Readout")]:
            self.write(name+".llc", f"llc 1\n{body}\n".encode())
            self.case(name, ["compile", name+".llc", "-o", "previous.llcir"], exit=1, error=error)
            require((self.work/"previous.llcir").read_bytes() == b"keep\n", f"{name} replaced a prior output")
        self.case("readout-sarif", ["verify", "readout.llc", "-fdiagnostics-format=sarif-stderr"], exit=1,
                  stderr_json=True, check="diagnostic rule, severity and source range",
                  project=lambda x: [select(v, "ruleId", "level", "locations") for v in x["runs"][0]["results"]])
        self.write("typed.llc", b'llc 1\n#run (LLVQM.Circuit.fail "deliberate failure" : Circuit Bool)\n')
        self.case("typed-failure", ["run", "typed.llc"], exit=1, error="deliberate failure")
        self.emit("stage", ["-S", "bell.llq"], "saved bell.llqir", exact=True)
        self.machine("bell", "run", "saved bell.llqir", "--samples", ".25,.25", "--json")
        self.machine("feedback", "run", "adaptive.llq", "--samples", ".25,.75,.25,.75", "--json")
        for suffix in ("llq", "llqir"):
            self.machine("portable-"+suffix, "run", "first-hit-v2."+suffix, "--inputs", '{"want":true}',
                         "--samples", ".25,.75", "--json")
        self.case("step-limit", ["run", "first-hit-v2.llqir", "--inputs", '{"want":true}', "--max-steps",
                                 "0", "--json"], exit=3, stderr_json=True, check="paused observation", project=lambda x: x)
        self.write("arguments.rsp", b'run "saved bell.llqir" --json --samples .25,.25\n')
        self.case("response", ["@arguments.rsp"], check="response file JSON", project=lambda p: json.loads(p.stdout))
        self.machine("inspect", "inspect", "bell.llq")
        self.emit("opt", ["opt", "levels.llq", "--trace", "steps.json"], "opt.llqir", exact=True)
        self.emit("replay", ["replay", "levels.llq", "--trace", "steps.json"], "replayed.llqir", exact=True)
        require(self.read("opt.llqir") == self.read("replayed.llqir"), "trace replay differs")
        self.emit("qasm", ["export", "bell.llq", "--to", "qasm"], "bell.qasm", exact=True)
        self.emit("qir", ["export", "bell.llq", "--to", "qir"], "bell.ll", exact=True)
        self.machine("isa", "check-isa", "physical.qasm", "--target", "ibm-kingston-composer-v1", exit=1)
        self.machine("profile", "profile", "bell.llq", "--samples", ".25,.25")
        self.machine("debug", "debug", "bell.llq", "--samples", ".25,.25", "--json",
                     project=lambda doc: select(doc, "schema", "bindings", "samples", "result", "events", "cursor"),
                     check="debug events, cursor and results")

    def objects(self):
        self.emit("object", ["-c", "-g", "-MD", "bell.llq"], "bell.oq")
        require("bell.llq" in (self.work/"bell.d").read_text(), "missing dependency")
        abi = self.machine("abi", "--abi-profile", check="ABI inventory including Lean",
                           project=lambda x: sorted(x.keys()))
        require(re.fullmatch("sha256:[0-9a-f]{64}", abi["profile"]) and "bin/lean" in abi["records"],
                "missing toolchain in ABI inventory")
        checked = self.machine("check-abi", "--check-abi", "bell.oq", check="object schema, module and current ABI",
                               project=lambda x: [x["schema"], x["objects"][0]["index"]["module"]])
        require(checked["profile"] == abi["profile"], "object ABI differs from the current profile")
        for cmd in ("qnm", "qsize", "qobjdump"):
            def view(doc):
                row, = doc["files"]
                require(row["bytes"] == (self.work/"bell.oq").stat().st_size, "wrong object size")
                if cmd == "qnm":
                    return [doc["schema"], row["format"], row["symbols"]]
                if cmd == "qobjdump":
                    require(row["digest"] == checked["objects"][0]["digest"], "object digests differ")
                return [doc["schema"], row["format"], row["module"], sorted(row), row["debugPathBytes"] > 0]
            self.machine(cmd, cmd, "bell.oq", "--json", project=view, check="format, symbols or fields, actual size")
        self.emit("qstrip", ["qstrip", "bell.oq"], "small.oq")
        self.machine("stripped", "qsize", "small.oq", "--json", check="debug bytes after stripping",
                     project=lambda x: x["files"][0]["debugPathBytes"])
        self.case("archive", ["qar", "rcs", "libsample.aq", "bell.oq"])
        self.case("members", ["qar", "t", "libsample.aq"])
        self.emit("device-link", ["qlink", "bell.oq", "-march=forte"], "linked.json", exact=True)

    def devices(self):
        def view(doc):
            return [doc["status"], doc["targets"], doc["files"], doc["verdict"], doc["execution"]["matches"],
                    doc["execution"]["original"]["bits"], doc["devices"]["forte"]["artifact"]["sha256"]]
        build = self.machine("build", "build", "device/bell.llq", "--target", "forte", "--budget", "1",
                             "--samples", ".25,.25", "-o", "build", "--json",
                             project=view, check="verdict, bits, device selection and exact file digest")
        require(build["schema"] == ("llvqm.build/3" if self.reference else "llvqm.build/4"),
                "unexpected build manifest revision")
        (self.work/"record.json").write_bytes(canonical(build))
        self.machine("verify-build", "verify-build", "record.json", "--json")

        def report(p):
            html = (self.work/"view.html").read_text()
            doc = json.loads(html.split('id="build-data">')[1].split("</script>")[0])
            return [p.stdout.decode(), doc["schema"], doc["status"], doc["verdict"], doc["files"],
                    [row["bits"] for row in doc["paths"]], "default-src 'none'" in html]
        self.case("report", ["report", "record.json", "-o", "view.html"], project=report,
                  check="offline report schema, verdict, files, path bits and content policy")

    def llvm(self):
        self.machine("qjit", "qjit", "runtime-family.llq", "--request", '{"model":"R3"}', "--seed", "3",
                     project=lambda x: select(x, "schema", "reference", "result", "decoded", "model", "samples"),
                     check="host model, sampled shot, reference and decoding")
        self.machine("orc", "run", "bell.llq", "--samples", ".25,.25", "--jit", "--json")
        self.emit("executable", ["qlink", "bell.oq"], "bell-app")
        self.case("launch", ["./bell-app", "--samples", ".25,.25"])
        reduced = self.machine("reduce", "reduce", "bell.llq", "--mode", "omit", "--gate", "h", "--wire", "0",
                               "--samples", ".25,.25", "-o", "reduce", "--json",
                               project=lambda x: select(x, "schema", "diagnosticOnly", "original", "final", "signature"),
                               check="investigation schema, size and reproduced difference")
        record = Path(reduced["directory"])/"investigation.json"
        shutil.copytree(record.parent, self.work/"saved investigation")
        self.machine("reproduce", "reproduce", "saved investigation/investigation.json", "--json",
                     project=lambda x: select(x, "reproduced", "signature"), check="reproduced difference")

    def run(self):
        self.sources()
        self.objects()
        self.devices()
        if not self.offline:
            self.llvm()
        require({c["command"] for c in self.cases.values()} == TOOLS - (
            {"qjit", "reduce", "reproduce"} if self.offline else set()), "incomplete CLI surface")
        return dict(schema=SCHEMA, reference=REFERENCE, files=self.files, cases=self.cases)


def compare(golden, observed, offline):
    require(observed["schema"] == golden["schema"] == SCHEMA and
            observed["reference"] == golden["reference"] == REFERENCE, "invalid comparison reference")
    require(observed["files"] == golden["files"], "sample bytes differ from reference")
    expected = {key: row for key, row in golden["cases"].items() if not offline or key not in LLVM}
    require(expected.keys() == observed["cases"].keys(), "missing or unknown command cases")
    return [key for key, row in expected.items() if canonical(observed["cases"][key]) != canonical(row)]


def evaluate(tool, work, *, offline=False):
    """Run the installed tool in a new directory and preserve evidence of any mismatch."""
    corpus = Corpus(tool, work, offline=offline)
    capabilities = corpus.invoke("--capabilities")
    require(capabilities.returncode == 0 and not capabilities.stderr, "cannot query native capabilities")
    identity = json.loads(capabilities.stdout)
    require(identity["schema"] == "llvqm.capabilities/1" and identity["driver"] == "lean" and
            identity["python"] is False and sorted(identity["commands"]) == sorted(TOOLS),
            "wrong native capabilities")
    result = corpus.run()
    differences = compare(json.loads(GOLDEN.read_bytes()), result, offline)
    result.update(backend=identity, differences=differences, profile="offline" if offline else "full",
                  passed=not differences)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--driver", type=Path, default=BASE/"bin/llvqm", help="native driver to test")
    p.add_argument("--offline", action="store_true", help="test a relocated package with an empty PATH, excluding LLVM integrations")
    p.add_argument("--reference", type=Path, help="record an already built v0.1.3 tree")
    p.add_argument("--archive", type=Path, help="published v0.1.3 source archive for --reference")
    p.add_argument("--output", required=True, type=Path, help="new JSON evidence file")
    args = p.parse_args()
    if bool(args.reference) != bool(args.archive) or (args.reference and args.offline):
        p.error("--reference requires --archive and all integrations")
    with tempfile.TemporaryDirectory(prefix="LLVQM CLI ") as tmp:
        if args.reference:
            check_reference(args.archive, args.reference)
            corpus = Corpus(args.reference/"bin/llvqm", Path(tmp), reference=True)
            require(corpus.invoke("--version").stdout.decode().strip() == "llvqm "+VERSION, "wrong reference driver")
            result = corpus.run()
        else:
            result = evaluate(args.driver, Path(tmp), offline=args.offline)
    with args.output.open("x") as f:
        json.dump(result, f, indent=2, sort_keys=True)
        f.write("\n")
    if result.get("differences"):
        p.error("compatibility differences in " + ", ".join(result["differences"]))
    print(f"{len(result['cases'])} commands and scenarios recorded in {args.output}")


if __name__ == "__main__":
    main()
