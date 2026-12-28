"""One trusted Lean host, independently validated instances and real LLVM ORC."""
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from llvqm import Error, FamilySession, kernel, load, qir, run
from llvqm.core import ROOT, digest, run_samples
from llvqm.qjit import _checked

EXAMPLE = ROOT/"examples/runtime-family.llq"
R3 = {"model": "R3"}
LIMIT = {"model": "Rinf"}
# A Bell pair. The request can change its declared reference or its decoder.
PAIR = """llq 1
open LLVQM LLVQM.QJIT
def sig : Signature.{1,0,0} where
  Args _ _ := String
  Output _ n _ := Vector Bool n
  width _ n _ := n
  read _ _ _ qs := measureAll qs
  decode _ _ kind bits := if kind == "strict" && bits.any id then .error "not zero" else .ok bits
def declared : List Op := [⟨"h",[0],[],0⟩,⟨"cx",[0,1],[],0⟩,⟨"p",[1],["pi/4"],0⟩,
  ⟨"measure",[0],[],0⟩,⟨"measure",[1],[],1⟩]
def changed (kind : String) : Array Block :=
  let ops := match kind with
    | "wires" => declared.set 1 ⟨"cx",[1,0],[],0⟩
    | "angle" => declared.set 2 ⟨"p",[1],["2*pi/8"],0⟩
    | "slot" => declared.set 4 ⟨"measure",[1],[],2⟩
    | "short" => declared.take 4
    | _ => declared
  let root : Block := {ops, output := if kind == "output" then [1,0] else [0,1]}
  if kind == "blocks" then #[root,root] else if kind == "edge" then #[{root with test := -2}] else #[root]
def qjit : Host sig where
  family.generator.family.body _ n _ qs := do
    if h : 1 < n then
      gate .h qs[0]
      cx qs[0] qs[1]
      applyGate .p [qs[1]] ["pi/4"]
  family.generator.workspace _ := 0
  family.generator.reference r := some fun _ => changed (r.args : String)
  family.realization _ := ⟨.finite 3, 3, Nat.le_refl _, Nat.le_refl _⟩
  select input := match input.getObjValAs? String "kind" with
    | .error e => .error e
    | .ok kind => .ok ⟨Unit,2,kind⟩
  encode _ output := Lean.toJson (output : Vector Bool _).toArray
"""


EVIDENCE = """def wrong : Nat := match sized (.supplied 3 {}) #[true,false,true] with
  | .ok _ => 2
  | .error _ => 0"""
REPLACED = """unsafe def impl (_ : Nat) : Nat := 2
@[implemented_by impl] def fast (n : Nat) : Nat := n
def slow (n : Nat) : Nat := n
"""


class Contracts(unittest.TestCase):
    def test_inadmissible_instances_never_emit(self):
        with FamilySession(EXAMPLE) as session, patch.object(qir, "render") as render:
            for request, reason in [
                    (dict(R3, gate="pi/8"), "stage 3"),
                    (dict(R3, gate="pi/16"), "stage 3"),
                    (dict(LIMIT, gate="unknown"), "expected gate"),
                    ({"model": "choice"}, "executable width"),
                    ({"model": "sized", "width": 3, "bits": [True]*3}, "erased index"),
                    ({"model": "sized", "width": 2, "bits": [True]}, "payload length")]:
                with self.subTest(request=request), self.assertRaisesRegex(Error, reason):
                    session.run(request)
            render.assert_not_called()

    def test_total_producer(self):
        prefix = "llq 1\nimport LLVQM.Interference\nopen LLVQM.QJIT LLVQM.Interference\n"
        definitions = [
            ("inductive P : Prop where | witness\ndef sameId (n : Nat) := n\n"
             "@[implemented_by sameId] def P.ctorIdx (n : Nat) := n",
             "P.ctorIdx 0", "definition 'P.ctorIdx'"),
            ("def width : Nat := chosen", "width", "noncomputable"),
            ("partial def loop (n : Nat) : Nat := loop (n+1)", "loop 0", "total Lean producer"),
            ("initialize width : Nat ← return 2", "width", "definition 'width'"),
            # Evidence for an erased width is worth no more than its axioms.
            (EVIDENCE.format("sorry"), "wrong", r"depends on \[sorryAx\]"),
            ("axiom wide : Hidden = Fin 3\n"+EVIDENCE.format("wide"), "wrong", r"depends on \[wide\]"),
            ("theorem two : 2 = 1 + 1 := by native_decide\n"
             "def one (_ : 2 = 1 + 1) : Nat := 1", "one two", r"depends on \[two\._native"),
            # The compiler runs other code than the kernel term in each of these.
            (REPLACED+"@[csimp] theorem same : @slow = @fast := rfl", "slow 0", "definition 'fast'"),
            (REPLACED+"section\n@[local csimp] theorem same : @slow = @fast := rfl\n"
             "def used : Nat := slow 0\nend", "used", "definition 'fast'"),
            ("def slow (n : Nat) : Nat := n\ndef fast (_ : Nat) : Nat := 2\n"
             "@[csimp] theorem same : @slow = @fast := sorry", "slow 0", r"'same' depends on \[sorryAx\]"),
            ("def slow._unsafe_rec (_ : Nat) : Nat := 2\ndef slow (n : Nat) : Nat := n",
             "slow 0", "definition 'slow'")]
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder)/"bad.llq"
            for decl, term, message in definitions:
                source.write_text(prefix+decl+"\n"+"""def qjit : Host signature :=
  { host with select := fun j => if """+term+""" == 2 then .ok fixed else host.select j }
""")
                with self.subTest(decl=decl), self.assertRaisesRegex(Error, message), FamilySession(source):
                    self.fail("admitted non-executable producer")

    def test_generated_main_includes_serve_proof(self):
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder)/"family.llq"
            source.write_text("""llq 1
import LLVQM.Interference
open LLVQM LLVQM.QJIT
universe u v w
def sameLoop {s : QJIT.Signature.{u,v,w}} (h : Host s) : IO Unit := Host.serve h
theorem loop_eq : @Host.serve.{u,v,w} = @sameLoop.{u,v,w} := by sorry
def qjit := LLVQM.Interference.host
""")
            with self.assertRaisesRegex(Error, r"'loop_eq' depends on \[sorryAx\]"), FamilySession(source):
                self.fail("accepted an unfinished replacement proof for the generated main")

    def test_checked_replacement(self):
        # A proved replacement by total code, recursion and an unrelated sorry are fine.
        with tempfile.TemporaryDirectory() as folder, redirect_stderr(io.StringIO()) as log:
            source = Path(folder)/"good.llq"
            source.write_text("""llq 1
import LLVQM.Interference
open LLVQM.QJIT LLVQM.Interference
theorem todo : 1 = 1 := sorry
def slow (n : Nat) : Nat := n
def fast (n : Nat) : Nat := id n
@[csimp] theorem same : @slow = @fast := rfl
def length : List Nat → Nat
  | [] => 0
  | _ :: xs => length xs + 1
def half (n : Nat) : Nat := if n < 2 then 0 else half (n/2) + 1
def qjit : Host signature :=
  { host with select := fun j => if slow (length [half 4]) == 1 then host.select j else .ok fixed }
""")
            with FamilySession(source) as session, self.assertRaisesRegex(Error, "expected gate"):
                session.run(dict(LIMIT, gate="unknown"))
        self.assertIn(f"{source}:4:8: warning: declaration uses `sorry`", log.getvalue())
        self.assertNotIn("Host.lean", log.getvalue())

    def test_type_error_alone(self):
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder)/"bad.llq"
            source.write_text('llq 1\nimport LLVQM.Interference\n'
                              'def qjit : LLVQM.QJIT.Host LLVQM.Interference.signature := "a"\n')
            with self.assertRaisesRegex(Error, "Type mismatch") as caught, FamilySession(source):
                self.fail("admitted an ill-typed producer")
        self.assertNotIn("sorry", str(caught.exception))

    def test_request_error_location(self):
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder)/"path.llq"
            source.write_text("""llq 1
import LLVQM.Interference
open LLVQM.QJIT LLVQM.Interference
def bad : FamilyV1 signature := { family.generator with family := ⟨fun _ _ _ qs => do
  for q in qs do applyGate .p [q] ["pi/8"]⟩ }
def qjit : Host signature := { host with family := { family with generator := bad } }
""")
            with FamilySession(source) as session, self.assertRaises(Error) as caught:
                session.run(R3)
            reply = subprocess.run([ROOT/"bin/llvqm", "qjit", source, "-fdiagnostics-format=sarif-stderr",
                                    "--request", json.dumps(R3)], capture_output=True, text=True)
            self.assertEqual(reply.returncode, 1)
            self.assertEqual(json.loads(reply.stdout), {"error": str(caught.exception)})
            result, = json.loads(reply.stderr)["runs"][0]["results"]
            location = result["locations"][0]["physicalLocation"]
            self.assertEqual(location["artifactLocation"]["uri"], source.as_uri())
            self.assertEqual(location["region"], dict(startLine=5, startColumn=18, endLine=5, endColumn=43))
        self.assertTrue(str(caught.exception).startswith(f"{source}:5:18: p argument 0 (pi/8)"),
                        caught.exception)

    def test_first_difference(self):
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder)/"pair.llq"
            source.write_text(PAIR)
            with FamilySession(source) as session:
                for kind, place in [
                        ("wires", "block 0, operation 1: compiled cx [0, 1], declared cx [1, 0]"),
                        ("angle", "block 0, operation 2: compiled p [pi/4] [1], declared p [2*pi/8] [1]"),
                        ("slot", "block 0, operation 4: compiled measure [1] to slot 1, "
                                 "declared measure [1] to slot 2"),
                        ("short", "block 0: compiled 5 operations, declared 4"),
                        ("output", "block 0: compiled output [0, 1], declared [1, 0]"),
                        ("edge", "block 0: compiled test -1, one 0, zero 0, declared test -2, one 0, zero 0"),
                        ("blocks", "compiled 1 blocks, declared 2")]:
                    with self.subTest(kind=kind), self.assertRaises(Error) as caught:
                        session.run({"kind": kind})
                    self.assertTrue(str(caught.exception).startswith(
                        "family_v1 compiler output differs from the declared program"))
                    self.assertTrue(str(caught.exception).endswith(place), caught.exception)

    def test_interrupted_exchange(self):
        with FamilySession(EXAMPLE) as session:
            # The host answers this request, but nobody reads the instance.
            with patch.object(session, "_read", side_effect=KeyboardInterrupt), \
                    self.assertRaises(KeyboardInterrupt):
                session.run(LIMIT)
            for _ in range(2):
                with self.assertRaisesRegex(Error, "open a new session"):
                    session.run(R3)
        with FamilySession(EXAMPLE) as session:
            session._host.kill()
            session._host.wait()
            with self.assertRaisesRegex(Error, "host stopped"):
                session.run(R3)
            with self.assertRaisesRegex(Error, "open a new session"):
                session.run(R3)

    def test_stopped_host_stream(self):
        import cli
        run = FamilySession.run

        def stop(session, request, **options):
            if request.get("stop"):
                session._host.kill()
                session._host.wait()
            return run(session, request, **options)

        requests = [{"model": "choice"}, {"stop": True}, R3, LIMIT]
        with patch.object(FamilySession, "run", stop), redirect_stdout(io.StringIO()) as out:
            status = cli.qjit_command([str(EXAMPLE)] + [f"--request={json.dumps(r)}" for r in requests])
        errors = [json.loads(line)["error"] for line in out.getvalue().splitlines()]
        self.assertEqual((status, len(errors)), (1, 4))
        for error, reason in zip(errors, ("executable width", "host stopped", "new session", "new session")):
            self.assertIn(reason, error)

    def test_reference_allocation_and_individual_gate(self):
        # Change one actual gate without changing the declared model. The
        # producer check must reject it before the backend can see the sum.
        variants = [
            ("reference := fun _ => none", "requires a measured reference"),
            ("reference := fun _ => some (fun _ => #[{}])", "differs from the declared program"),
            ("workspace := fun _ => 1", "expected 2 allocated wires"),
            ("""family := { family.generator.family with body := fun _ _ _ qs => do
        for q in qs do applyGate .p [q] ["pi/8"] }""", "dyadic stage 3")]
        with tempfile.TemporaryDirectory() as folder, patch.object(qir, "render") as render:
            source = Path(folder)/"bad.llq"
            for field, reason in variants:
                source.write_text("""llq 1
import LLVQM.Interference
open LLVQM.Interference LLVQM.QJIT
def changed : FamilyV1 signature := { family.generator with
  """+field+""" }
def qjit : Host signature := { host with family := { family with generator := changed } }
""")
                with self.subTest(field=field), FamilySession(source) as session:
                    with self.assertRaisesRegex(Error, reason):
                        session.run(R3)
            render.assert_not_called()


class Native(unittest.TestCase):
    def test_live_selection(self):
        # All input values arrive after startup. Count real assembly and ORC calls.
        requests = [R3, LIMIT, R3, dict(LIMIT, gate="pi/16"), dict(LIMIT, gate="T")]
        with FamilySession(EXAMPLE) as session, patch.object(qir, "llvm_run", wraps=qir.llvm_run) as tool:
            pid = session._host.pid
            tool.assert_not_called()
            records = []
            for request in requests:
                record = session.run(request, samples=[.25])
                records.append(record)
                self.assertEqual(session._host.pid, pid)
                self.assertIsNone(session._host.poll())
            calls = [c.args[0] for c in tool.call_args_list]
            self.assertEqual(sum(Path(c[0]).name == "llvm-as" for c in calls), len(records))
            self.assertEqual(sum("--jit-kind=orc" in c for c in calls), len(records))
            # The C runtime does not depend on the request.
            self.assertEqual(sum(Path(c[0]).name == "clang" for c in calls), 1)
        self.assertEqual(records[0], records[2])
        self.assertEqual(set(records[0]), {
            "schema", "sourceSha256", "request", "model", "stage", "dataQubits", "workspace", "width", "ir",
            "reference", "checkedSha256", "numericSha256", "samples", "orc", "result", "decoded"})
        self.assertEqual([r["request"] for r in records], requests)
        self.assertEqual([r["model"] for r in records], ["R3", "Rinf", "R3", "Rinf", "Rinf"])
        self.assertEqual([r["stage"] for r in records], [3, 4, 3, 5, 3])
        self.assertEqual([r["decoded"] for r in records], [[False], [True], [False], [True], [False]])
        for i, record in enumerate(records):
            ir, orc = record["ir"], record["orc"]
            self.assertEqual(ir, kernel(ir))
            self.assertEqual(set(ir), {"format", "qubits", "registers", "params", "blocks", "coefficients"})
            self.assertEqual(record["checkedSha256"], digest(ir))
            self.assertEqual((record["dataQubits"], record["workspace"], record["width"]), (1,0,1))
            self.assertEqual(ir["coefficients"]["name"], f"llvqm.dyadic/{record['stage']}")
            phase = ["t", "p", "t", "p", "t"][i]
            ops = ir["blocks"][0]["ops"]
            self.assertEqual([op["name"] for op in ops], ["h"] + [phase]*8 + ["h", "measure"])
            self.assertEqual(ops[1]["angles"], {3: [], 4: ["pi/8"], 5: ["pi/16"]}[record["stage"]])
            numeric = kernel(ir, "lower")
            self.assertEqual(record["numericSha256"], digest(numeric))
            self.assertEqual(orc["qir"], qir.render(numeric))
            self.assertEqual(orc["qirSha256"], hashlib.sha256(orc["qir"].encode()).hexdigest())
            self.assertEqual(orc["driverSha256"], hashlib.sha256(qir._DRIVER.encode()).hexdigest())
            self.assertEqual(orc["bitcodeSha256"],
                             hashlib.sha256(qir.assemble(orc["qir"]+qir._DRIVER)).hexdigest())
            self.assertEqual(record["result"]["bits"], record["decoded"])
            self.assertEqual(run(ir, [.25])["bits"], record["decoded"])
        self.assertEqual(records[0]["ir"], records[4]["ir"])
        self.assertNotEqual(records[0]["orc"]["qirSha256"], records[1]["orc"]["qirSha256"])
        for mutation in [dict(stage=3), dict(model="R3"), dict(width=2), dict(workspace=1)]:
            with self.assertRaises(Error):
                _checked(dict(records[1], **mutation))
        invalid = deepcopy(records[1])
        invalid["stage"] = 3
        invalid["ir"]["coefficients"] = records[0]["ir"]["coefficients"]
        with self.assertRaisesRegex(Error, "dyadic stage 3"):
            _checked(invalid)

    def test_erased_type_and_recovery(self):
        request = dict(model="sized", width=2, bits=[True,False])
        with FamilySession(EXAMPLE) as session:
            self.assertEqual(session.run({"model":"fixed"}, samples=[.75])["decoded"], [False])
            with self.assertRaisesRegex(Error, "executable width"):
                session.run({"model":"choice"})
            with self.assertRaisesRegex(Error, "samples"):
                session.run(R3, samples=[1.0])
            record = session.run(request, samples=[.75,.25])
            self.assertEqual(record["decoded"], request["bits"])
            request["bits"][0] = False
            self.assertEqual(record["request"]["bits"], [True,False])
            self.assertEqual(session.run(LIMIT, samples=[.75])["decoded"], [True])

    def test_shots(self):
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder)/"pair.llq"
            source.write_text(PAIR)
            request = {"kind": "plain"}
            with FamilySession(source) as session:
                with patch.object(qir, "llvm_run", wraps=qir.llvm_run) as tool:
                    record = session.run(request, seed=7, shots=40)
                    names = [Path(c.args[0][0]).name for c in tool.call_args_list]
                self.assertEqual(names, ["clang", "llvm-as", "lli"])
                single = session.run(request, seed=7)
                rows = [[.25,.75], [.75,.25]]
                explicit = session.run(request, rows=rows)
                with self.assertRaisesRegex(Error, "^shot 1: not zero$"):
                    session.run({"kind": "strict"}, rows=[[.75,.75], [.25,.25]])
                with self.assertRaisesRegex(Error, "^not zero$"):
                    session.run({"kind": "strict"}, samples=[.25,.25])
                for options in (dict(shots=0), dict(rows=[]), dict(shots=2, samples=[.5,.5]),
                                dict(rows=rows, shots=2)):
                    with self.subTest(options=options), self.assertRaisesRegex(Error, "shots"):
                        session.run(request, **options)
                self.assertEqual(session.run(request, seed=7), single)
        shots = record.pop("shots")
        self.assertEqual(len(shots), 40)
        self.assertEqual({k: single.pop(k) for k in ("samples", "result", "decoded")}, shots[0])
        self.assertEqual(record, single)
        self.assertEqual({tuple(s["decoded"]) for s in shots}, {(False, False), (True, True)})
        self.assertEqual([s["samples"] for s in explicit["shots"]], rows)
        for traces in (shots, explicit["shots"]):
            lean = run_samples(record["ir"], [s["samples"] for s in traces])
            self.assertEqual([s["decoded"] for s in traces], [s["bits"] for s in lean])
            self.assertEqual([s["result"]["bits"] for s in traces], [s["decoded"] for s in traces])

    def test_interrupted_runtime_build(self):
        def interrupted(args, text=""):
            if Path(args[0]).name == "clang":
                Path(args[-1]).write_bytes(b"partial")
                raise KeyboardInterrupt
            return qir.invoke(args, text)

        with FamilySession(EXAMPLE) as session:
            with patch.object(qir, "llvm_run", interrupted), self.assertRaises(KeyboardInterrupt):
                session.run(R3, samples=[.25])
            # The host waited for bits, so this exchange could be closed.
            self.assertEqual(session.run(R3, samples=[.25])["decoded"], [False])

    def test_missing_draws(self):
        request = dict(model="sized", width=2, bits=[True,False])
        with FamilySession(EXAMPLE) as session, \
                self.assertRaisesRegex(Error, "need at least 2 draws on this path, got 1"):
            session.run(request, samples=[.5])

    def test_workspace_and_typed_decoder(self):
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder)/"read.llq"
            source.write_text("""llq 1
import LLVQM.Interference
open LLVQM LLVQM.QJIT
def sig : Signature.{1,0,0} where
  Args _ n := Vector Bool n
  Output _ n _ := Vector Bool n
  width _ n _ := n
  read _ _ _ qs := measureAll qs.reverse
  decode _ _ mask bits := .ok (Vector.ofFn fun i => bits.get i != mask.get i)
def qjit : Host sig where
  family.generator.family.body _ n _ qs := do
    let aux ← qubit
    gate .x aux
    gate .x aux
    if h : 0 < n then gate .x qs[0]
  family.generator.workspace _ := 1
  family.generator.reference _ := some fun _ =>
    #[{ops := [⟨"x",[2],[],0⟩,⟨"x",[2],[],0⟩,⟨"x",[0],[],0⟩,
               ⟨"measure",[1],[],0⟩,⟨"measure",[0],[],1⟩], output := [0,1]}]
  family.realization _ := Interference.r3
  select _ := .ok ⟨Interference.Hidden,2,#v[false,true]⟩
  encode r output := Lean.toJson (output : Vector Bool r.n).toArray
""")
            with FamilySession(source) as session:
                record = session.run({}, samples=[.25,.75])
            self.assertEqual((record["dataQubits"], record["workspace"], record["width"]), (2,1,2))
            self.assertEqual(record["ir"]["qubits"], 3)
            self.assertEqual(record["result"]["bits"], [False,True])
            self.assertEqual(record["decoded"], [False,False])

    def test_controlled_sign(self):
        for stage in (3, 4, 5):
            with self.subTest(stage=stage):
                ir = load(ROOT/"examples/phase-family.llq", f"controlled 4 with stage {stage} 1")
                self.assertEqual(run(ir, [.75], jit=True)["bits"], [True])

    def test_cli_stream(self):
        rows = [R3, dict(R3, gate="pi/8"), LIMIT, R3]
        result = subprocess.run([ROOT/"bin/llvqm", "qjit", EXAMPLE, "--samples", ".75"],
                                input="".join(json.dumps(r)+"\n" for r in rows), capture_output=True,
                                text=True, timeout=120)
        self.assertEqual(result.returncode, 1, result.stderr)
        data = [json.loads(s) for s in result.stdout.splitlines()]
        self.assertEqual([r.get("decoded") for r in data], [[False],None,[True],[False]])
        self.assertIn("stage 3", data[1]["error"])
        self.assertNotIn("orc", data[1])

    def test_cli_malformed_lines(self):
        good = json.dumps(R3).encode()
        nested = b'{"model":"R3","x":' + b"["*20000 + b"]"*20000 + b"}"
        # A strict stream stands for a UTF-8 locale on any test host.
        result = subprocess.run([ROOT/"bin/llvqm", "qjit", EXAMPLE, "--samples", ".25"],
                                input=b"\n".join([good, b'{"model":"R3\xff"}', good, nested, good]),
                                capture_output=True, timeout=120,
                                env=dict(os.environ, PYTHONIOENCODING="utf-8:strict"))
        self.assertEqual(result.returncode, 1, result.stderr)
        data = [json.loads(s) for s in result.stdout.splitlines()]
        self.assertEqual([r.get("decoded") for r in data], [[False], None, [False], None, [False]])
        for i in (1, 3):
            self.assertIn("invalid JSON artifact", data[i]["error"])

    def test_cli_counts(self):
        command = [ROOT/"bin/llvqm", "qjit", EXAMPLE, "--request", json.dumps(dict(LIMIT, gate="pi/16")),
                   "--request", json.dumps(R3), "--seed", "3"]
        result = subprocess.run([*command, "--shots", "64", "--counts"], capture_output=True, text=True,
                                timeout=120)
        self.assertEqual(result.returncode, 0, result.stderr)
        mixed, fixed = map(json.loads, result.stdout.splitlines())
        self.assertNotIn("shots", mixed)
        self.assertEqual([row["decoded"] for row in mixed["counts"]], [[False], [True]])
        self.assertEqual(sum(row["count"] for row in mixed["counts"]), 64)
        self.assertEqual(fixed["counts"], [dict(decoded=[False], count=64, fraction=1.0)])
        for options, reason in ((["--counts"], "--counts requires --shots"),
                                (["--shots", "0"], "--shots must be positive")):
            bad = subprocess.run([*command, *options], capture_output=True, text=True)
            self.assertEqual(bad.returncode, 2)
            self.assertIn(reason, bad.stderr)
