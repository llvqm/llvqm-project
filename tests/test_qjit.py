"""One trusted Lean host, independently validated instances and real LLVM ORC."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from llvqm import Error, FamilySession, kernel, load, qir, run
from llvqm.core import ROOT, digest
from llvqm.qjit import _checked

EXAMPLE = ROOT/"examples/runtime-family.llq"
R3 = {"model": "R3"}
LIMIT = {"model": "Rinf"}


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
            ("def width : Nat := chosen", "width", "noncomputable"),
            ("partial def loop (n : Nat) : Nat := loop (n+1)", "loop 0", "total Lean producer")]
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder)/"bad.llq"
            for decl, term, message in definitions:
                source.write_text(prefix+decl+"\n"+"""def qjit : Host signature :=
  { host with select := fun j => if """+term+""" == 2 then .ok fixed else host.select j }
""")
                with self.subTest(decl=decl), self.assertRaisesRegex(Error, message), FamilySession(source):
                    self.fail("admitted non-executable producer")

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
            self.assertRegex(orc["bitcodeSha256"], r"^[a-f0-9]{64}$")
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
