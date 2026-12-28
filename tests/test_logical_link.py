"""Coherent links share the wires. Only logical LTO can rewrite across a part."""
import json
import shutil
import subprocess

from llvqm import ControlSession, Error, load, replay
from llvqm.core import block, flow, instruction as op, kernel
from llvqm.debug_info import read_info
from llvqm.executable import read_index
from llvqm.qlink import _lower
from test_driver import EX, LINK, Project

LTO = EX/"qlink/lto"


def read(path):
    return json.loads(path.read_bytes())


def gates(ir):
    return [o["name"] for b in ir["blocks"] for o in b["ops"] if "name" in o]


def observe(ir, samples):
    with ControlSession(ir, samples=samples, trace_limit=32) as session:
        result = session.run()
    # Repeat with a cut at every instruction, including both measurements.
    with ControlSession(ir, samples=samples, trace_limit=32) as session:
        for i in range(1, result["steps"]+1):
            row = session.advance(1)
            if row["events"] != result["events"][:i]:
                raise AssertionError(f"event prefix changed at step {i}")
    if row != result:
        raise AssertionError("resumed result differs")
    return result


class Boundaries(Project):
    def test_prefix_contracts_are_checked_before_cancellation(self):
        prefix = load(LTO/"Start.llqir", verify_only=True)
        body = load(LTO/"EntryLoop.llqir", verify_only=True)
        b, = prefix["blocks"]
        for term in (dict(op="jump", edge=dict(target=b["id"], args=[])),
                     dict(op="fail", message="unreachable return")):
            invalid = dict(prefix, blocks=[dict(b, term=term)])
            # Valid programs in isolation. Neither can fall through to the main program.
            (self.root/"other.llqir").write_text(json.dumps(invalid))
            load(self.root/"other.llqir", verify_only=True)
            (self.root/"keep").write_text("existing output")
            self.cli("-flto", "-O1", "--stage", "other.llqir", LTO/"EntryLoop.llqir",
                     "-o", "keep", tool=LINK, error="must end in return []")
            self.assertEqual((self.root/"keep").read_text(), "existing output")
        add = dict(op="add", out="sum", args=[{"nat": "1"}, {"nat": "2"}])
        invalid = dict(prefix, blocks=[dict(b, ops=[add])])
        with self.assertRaisesRegex(Error, "add"):
            _lower([invalid, body], [], 20, 1, lto=True)
        with self.assertRaisesRegex(Error, "qubit count"):
            _lower([dict(prefix, qubits=2), body], [], 20, 1, lto=True)
        with self.assertRaisesRegex(Error, "no output"):
            _lower([body, body], [], 20, 1, lto=True)
        with self.assertRaisesRegex(Error, "same IR version"):
            _lower([prefix, flow(1, [block([])], 0)], [], 20, 1, lto=True)
        for name in ("measure", "reset"):
            with self.assertRaisesRegex(Error, name):
                _lower([flow(1, [block([op(name, 0)])], 0), body], [], 20, 1, lto=True)

    def test_legacy_prefix_keeps_angles_and_barriers(self):
        body = load(LTO/"EntryLoop.llqir", verify_only=True)
        prefix = flow(1, [block([op("ry", 0, angles=["theta"]), op("barrier", 0)])], 0,
                      params=["theta"])
        with self.assertRaisesRegex(Error, "unbound"):
            _lower([prefix, body], [], 20, 1, lto=True)
        for lto in (False, True):
            ir, = _lower([prefix, body], [("theta", "pi/3")], 20, 2, lto=lto)
            head = next(b for b in ir["blocks"] if b["id"] == ir["entry"])
            self.assertEqual(head["ops"], [
                dict(op="gate", name="ry", wires=[0], angles=["pi/3"]),
                dict(op="barrier", wires=[0])])
            self.assertEqual(head["term"]["edge"]["target"], 41)
            self.assertEqual(ir["params"], [])

    def test_source_free_prefix_diagnostics(self):
        src = self.root/"Fault.llq"
        src.write_text("""llq 2

@[noinline] def invert (bit : Bool) : Bool := !bit

control def observed : Unit := do
  let a ← qubit
  let b ← measure a
  return ()

control def cleared : Unit := do
  let a ← qubit
  reset a
  return ()

control def caller : Unit := do
  let a ← qubit
  let b ← host invert true
  return ()

control def out : Bool := do
  let a ← qubit
  let b ← measure a
  return b

#run out
""")
        self.cli("-g", "-c", src.name)
        src.unlink()
        (self.root/"app").write_bytes(b"previous")
        for stage, line, reason in (("observed", 7, "measure"), ("cleared", 12, "reset"),
                                    ("caller", 17, "host call")):
            with self.subTest(stage=stage):
                p = self.cli("-flto", "-O3", "--stage", stage, "Fault.oq", "-o", "app",
                             "-fdiagnostics-format=sarif-stderr", tool=LINK, error=reason)
                result, = json.loads(p.stderr)["runs"][0]["results"]
                self.assertEqual(result["ruleId"], "llvqm.link.stage")
                pos = result["locations"][0]["physicalLocation"]
                self.assertEqual(pos["artifactLocation"]["uri"], src.name)
                self.assertEqual((pos["region"]["startLine"], pos["region"]["startColumn"]), (line, 3))
                self.assertEqual((self.root/"app").read_bytes(), b"previous")

    def test_exact_binding_and_model(self):
        prefix = flow(1, [block([op("rz", 0, angles=["a"])])], 0, params=["a"])
        body = flow(1, [block([op("rz", 0, angles=["-pi/4"]), op("measure", 0)], [0])], 1)
        parts = [prefix, body]
        with self.assertRaisesRegex(Error, "unbound"):
            _lower(parts, [], 20, 2, lto=True)
        with self.assertRaisesRegex(Error, "unknown parameter"):
            _lower(parts, [("missing", "pi/4")], 20, 2, lto=True)
        result, = _lower(parts, [("a", "pi/4")], 20, 2, lto=True)
        self.assertEqual(gates(result), ["measure"])
        finite = dict(prefix["coefficients"], name="llvqm.dyadic/3")
        dyadic = dict(prefix, coefficients=finite)
        with self.assertRaisesRegex(Error, "coefficient model"):
            _lower([dyadic, body], [("a", "pi/4")], 20, 2, lto=True)
        # Even if the sum would vanish, both operands must be admissible.
        p = dict(prefix, coefficients=finite)
        q = dict(body, coefficients=finite, params=["b"],
                 blocks=[block([op("rz", 0, angles=["b"]), op("measure", 0)], [0])])
        with self.assertRaisesRegex(Error, "dyadic stage"):
            _lower([p, q], [("a", "pi/8"), ("b", "-pi/8")], 20, 2, lto=True)

    def test_back_edge_once_per_shot(self):
        parts = [load(LTO/name, verify_only=True) for name in ("Start.llqir", "EntryLoop.llqir")]
        for lto in (False, True):
            ir, = _lower(parts, [], 20, 3, lto=lto)
            self.assertNotEqual(ir["entry"], 41)
            self.assertEqual(next(b for b in ir["blocks"] if b["id"] == 41)["term"]["zero"]["target"], 41)
            with ControlSession(ir, {"want": True}, samples=[.75, .25], trace_limit=32) as s:
                first = s.run()
                s.restart(samples=[.75, .25])
                for i in range(first["steps"]):
                    second = s.advance(1)
                    self.assertEqual(second["events"], [dict(e, shot=1) for e in first["events"][:i+1]])
                self.assertEqual(first["bits"], second["bits"])
                self.assertEqual([e["name"] for e in first["events"] if e["kind"] == "gate"], ["x", "h", "h"])
                self.assertEqual((first["bits"], first["draws"]), ([True], 2))

    def test_debug_and_barrier_keep_stops(self):
        pair = op("cx", 0, 1)
        a = flow(2, [block([pair])], 0)
        b = flow(2, [block([pair, op("measure", 1)], [0])], 1)
        for level in (0, "g"):
            ir, = _lower([a, b], [], 20, level, lto=True)
            self.assertEqual(gates(ir), ["cx", "cx", "measure"])
        a["blocks"][0]["ops"].append(op("barrier", 0))
        ir, = _lower([a, b], [], 20, "z", lto=True)
        self.assertEqual(gates(ir), ["cx", "barrier", "cx", "measure"])
        self.assertEqual(ir, kernel(ir))


class Native(Project):
    def test_shared_import_preserves_entry_errors_and_initializers(self):
        body = """llq 1
def okPart : Circuit Unit := pure ()
def badPart : Circuit Unit := .fail "first failed"
def latePart : Circuit Bool := .fail "second failed"
def donePart : Circuit Bool := pure true
"""
        source = self.root/"Parts.llq"
        source.write_text(body)
        self.cli("-c", source)
        for stage, message, name in [("okPart", "second failed", "latePart"),
                                     ("badPart", "first failed", "badPart")]:
            p = self.cli("-v", "Parts.oq", "--stage", stage, "--entry", "latePart", "-o", "failed",
                         tool=LINK, error=message)
            self.assertIn("shared Lean import", p.stderr)
            self.assertIn(f"\n{name}\n", p.stderr)
            self.assertEqual(p.stderr.count("lean --stdin"), 1)
            self.assertFalse((self.root/"failed").exists())
        source.write_text(body + 'initialize IO.eprintln "init Parts"\n')
        self.cli("-c", source)
        log = self.cli("-v", "Parts.oq", "--stage", "okPart", "--entry", "donePart", "-o", "done",
                       tool=LINK).stderr
        self.assertNotIn("shared Lean import", log)
        self.assertEqual(log.count("lean --stdin"), 2)

    def compile_pair(self, version):
        for name in ("Prep", "Read"):
            shutil.copy2(LTO/f"{name}{version}.llq", self.root)
        self.cli("-c", "-g", f"Read{version}.llq", f"Prep{version}.llq")
        self.cli("qar", "rcs", "libprep.aq", f"Prep{version}.oq")
        for src in (f"Read{version}.llq", f"Prep{version}.llq", f"Prep{version}.oq"):
            (self.root/src).unlink()
        return [f"Read{version}.oq", "-L.", "-lprep", "-O1", "-g", "-save-temps"]

    def test_two_dialects_both_branches_and_replay(self):
        for version in ("", "2"):
            args = self.compile_pair(version)
            for lto in (False, True):
                with self.subTest(version=version, lto=lto):
                    app = self.root/"app"
                    flags = ["-flto", "-fno-lto"] if not lto else ["-fno-lto", "-flto"]
                    command = [*args, "--stage", "prep"+version, "--entry", "read"+version,
                               "-fopt-info", *flags, "-o", app]
                    preview = self.cli("-###", *command, tool=LINK).stderr
                    result = self.cli("-v", *command, tool=LINK)
                    if version:
                        self.assertEqual(result.stderr.count("selected compiled entry"), 2)
                    else:
                        self.assertIn("shared Lean import", result.stderr)
                        self.assertEqual(result.stderr.count("lean --stdin"), 1)
                    for stream in (preview, result.stderr):
                        self.assertEqual("logical-lto 2 parts" in stream, lto)
                    self.assertEqual(read_index(app)["optimization"]["lto"], lto)
                    data = read_info(app)
                    self.assertEqual(gates(data["ir"]).count("cx"), 0 if lto else 2)
                    temps = self.root/"app.temps"
                    if lto:
                        trace = read(temps/"opt-trace.json")
                        before = read(temps/"bound.llqir")
                        self.assertEqual(replay(before, trace), read(temps/"optimized.llqir"))
                        applied, = read(temps/"opt-info.json")["decisions"]
                        self.assertEqual([p["part"] for p in applied["originals"]], [0, 1])
                        self.assertEqual((applied["pass"], applied["before"]["gates"],
                                          applied["after"]["gates"]), ("cx", 4, 2))
                        for name in ("Prep", "Read"):
                            self.assertIn(f"{name}{version}.llq:", result.stderr)
                    else:
                        for i in range(2):
                            self.assertEqual(gates(read(temps/f"part{i}.optimized.llqir")).count("cx"), 1)
                    for samples, bits in [([.75, .1], [False, False]), ([.25, .9], [True, True])]:
                        expected = "11\n" if bits[0] else "00\n"
                        self.assertEqual(self.cli("--samples", ",".join(map(str, samples)), tool=app).stdout, expected)
                        record = observe(data["ir"], samples)
                        self.assertEqual((record["bits"], record["draws"]), (bits, 2))
                        self.assertEqual(sum(e["kind"] == "gate" for e in record["events"]),
                                         3 + int(bits[0]) - 2*int(lto))
            if not version:
                self.cli(*args, "--entry", "inlinedPair", "-o", "inlined")
                self.assertEqual(gates(read_info(self.root/"inlined")["ir"]).count("cx"), 0)

    def test_barrier_in_original_prepare(self):
        body = (LTO/"Read.llq").read_text().replace("import Prep", "import Prepare").replace("firstPair", "prepare")
        (self.root/"Client.llq").write_text(body)
        p = self.cli("-flto", "-O1", "-g", "-fopt-info-missed", "Client.llq", EX/"qlink/Prepare.llq",
                     "--stage", "prep", "--entry", "read", "-o", "app")
        self.assertIn("Cannot cross barrier", p.stderr)
        self.assertEqual(gates(read_info(self.root/"app")["ir"]).count("cx"), 2)

    def test_saved_graph_resumes_without_replaying_the_prefix(self):
        start, loop = LTO/"Start.llqir", LTO/"EntryLoop.llqir"
        self.cli("-g", "-MD", "-flto", "-O1", "--stage", start, loop, "-o", "app")
        self.assertEqual((self.root/"app.d").read_text(), f"app: {loop} {start}\n")
        args = ["--inputs", '{"want":true}', "--samples", ".75,.25", "--trace-limit", "20"]
        record = json.loads(self.cli(*args, tool="./app").stdout)
        out = subprocess.run(["./app", *args, "--session"], cwd=self.root, check=True,
                             text=True, capture_output=True, input="1\n"*record["steps"])
        rows = list(map(json.loads, out.stdout.splitlines()))
        self.assertEqual(rows[-1], record)
        self.assertEqual([e.get("name") for e in record["events"] if e["kind"] == "gate"], ["x", "h", "h"])
        self.assertEqual((record["bits"], record["draws"]), ([True], 2))

    def test_saved_maps_are_inputs_even_without_debug_output(self):
        for name in ("Start", "EntryLoop"):
            self.cli("-g", "-S", "--stage", "checked", LTO/(name+".llqir"), "-o", name+".llqir")
        args = ["-MD", "-flto", "--stage", "Start.llqir", "EntryLoop.llqir"]
        data = (self.root/"Start.llqir.debug.json").read_bytes()
        self.cli(*args, "-o", "Start.llqir.debug.json", error="cannot overwrite")
        self.cli(*args, "-o", "app")
        self.assertEqual((self.root/"Start.llqir.debug.json").read_bytes(), data)
        self.assertEqual((self.root/"app.d").read_text().split(),
                         ["app:", "EntryLoop.llqir", "Start.llqir",
                          "EntryLoop.llqir.debug.json", "Start.llqir.debug.json"])
        self.assertFalse((self.root/"app.debug.json").exists())

    def test_legacy_stage_with_control_entry(self):
        (self.root/"Cluster.llq").write_text((LTO/"Prep.llq").read_text() + """
def cluster (n : Nat) : Circuit Unit := do
  if n == 2 then prep else pure ()
""")
        for file in ("Read2.llq", "HostRead.llq"):
            (self.root/file).write_text((LTO/file).read_text().replace("import Prep2", ""))
        self.cli("-g", "-c", "Cluster.llq", "Read2.llq", "HostRead.llq")
        for p in self.root.glob("*.llq"):
            p.unlink()
        for obj, lto, inputs in [("Read2.oq", "-flto", []),
                                 ("HostRead.oq", "-fno-lto", ["--inputs", '{"keep":true}'])]:
            self.cli("-g", "-O3", lto, "Cluster.oq", obj, "--stage", "cluster 2", "-o", "app", tool=LINK)
            app = self.root/"app"
            self.assertEqual(gates(read_info(app)["ir"]).count("cx"), 0 if lto == "-flto" else 2)
            self.assertEqual(self.cli(*inputs, "--samples", ".25,.9", tool=app).stdout, "11\n")
        self.cli("Cluster.oq", "Read2.oq", "-o", "bad", tool=LINK, error="cannot mix version")

    def test_saved_legacy_stage(self):
        p = self.root/"flip.llqir"
        p.write_text(json.dumps(flow(1, [block([op("x", 0)])], 0)))
        self.cli("-flto", "-O3", "--stage", p, LTO/"EntryLoop.llqir", "-o", "app")
        result = json.loads(self.cli("--inputs", '{"want":true}', "--samples", ".75,.25",
                                     "--trace-limit", "20", tool=self.root/"app").stdout)
        self.assertEqual([e["name"] for e in result["events"] if e["kind"] == "gate"], ["x", "h", "h"])

    def test_coherent_prefix_with_real_host(self):
        self.cli("-c", "-g", LTO/"Prep2.llq", LTO/"HostRead.llq")
        for lto in (False, True):
            self.cli("-g", "-O1", "-flto" if lto else "-fno-lto", "HostRead.oq", "Prep2.oq",
                     "--stage", "prep2", "-o", "app")
            app = self.root/"app"
            self.assertEqual(gates(read_info(app)["ir"]).count("cx"), 0 if lto else 2)
            index = read_index(app)
            self.assertEqual([h["name"] for h in index["hosts"]], ["selectBit"])
            for keep in (False, True):
                result = json.loads(self.cli("--inputs", json.dumps({"keep": keep}), "--samples", ".25,.9",
                                             "--trace-limit", "20", tool=app).stdout)
                self.assertEqual(result["bits"], [True, keep])
                hosts = [e["out"] for e in result["events"] if e["kind"] == "host"]
                self.assertEqual(hosts, [index["hosts"][0]["out"]])

    def test_profiled_device_link_from_distribution_copies(self):
        self.compile_pair("2")
        self.cli("qstrip", "Read2.oq", "-o", "dist/Read2.oq")
        self.cli("qstrip", "libprep.aq", "-o", "dist/libready.aq")
        (self.root/"Read2.oq").unlink()
        (self.root/"libprep.aq").unlink()
        self.cli("--check-abi", "dist/Read2.oq", "-Ldist", "-lready", tool=LINK)
        (self.root/"files.rsp").write_text(
            "-O1 -flto -save-temps dist/Read2.oq -Ldist -lready --stage prep2 --entry read2\n")
        flags = ["@files.rsp", "-march=h2", "-mtune=kingston"]
        self.cli(*flags, "-o", "initial.bc", tool=LINK)
        before = self.root/"initial.bc.temps/bound.llqir"
        self.assertEqual(gates(read(before)).count("cx"), 2)
        self.assertEqual(gates(read(self.root/"initial.bc.temps/optimized.llqir")).count("cx"), 0)
        self.cli("profile", before, "--samples", ".75,.25", *(["--samples", ".25,.25"]*9),
                 "-o", "9 of 10.json")
        for name in ("h2-noise.json", "h2-calibration.json"):
            shutil.copy2(EX/"cost"/name, self.root)
        (self.root/"preferred.rsp").write_text(
            " ".join(flags) + "\n--calibration h2-calibration.json --noise-model h2-noise.json "
            "--profile-use '9 of 10.json' --prefer-estimated\n")
        args = ["-MD", "@preferred.rsp", "-o", "selected.bc"]
        preview = self.cli("-###", *args).stderr
        self.assertFalse((self.root/"selected.bc").exists())
        actual = self.cli("-v", *args).stderr
        prefix = " placement --calibration "
        plan, = [line for line in preview.splitlines() if line.startswith(prefix)]
        self.assertIn(plan, actual)
        self.assertIn(r"9\ of\ 10.json", (self.root/"selected.d").read_text())
        saved = self.root/"selected.bc.temps/device.json"
        search = read(saved)["search"]
        cost = search["cost"]
        self.assertEqual(cost["priority"], "estimated")
        self.assertEqual(cost["estimatedOrder"][0], search["selected"])
        self.assertNotEqual(cost["structuralOrder"][0], search["selected"])
        self.assertEqual(cost["scores"][str(search["selected"])]["exact"], "39/10")
        self.assertEqual(json.loads(self.cli("profile", "--replay", saved).stdout), cost)
        old = (self.root/"selected.bc").read_bytes()
        p = self.cli("@files.rsp", "-march=forte", "-o", "selected.bc", tool=LINK,
                     error="no conditional execution")
        self.assertIn("Read2.llq:9:3", p.stderr)
        self.assertEqual((self.root/"selected.bc").read_bytes(), old)
