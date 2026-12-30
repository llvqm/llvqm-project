"""Checked device specialization of portable, closed, acyclic version 2 programs."""
from copy import deepcopy
import json
from pathlib import Path
from unittest.mock import patch

import llvqm
from llvqm import control_device, execution_profile, h2, kingston, profile_cost
from llvqm.core import flow
from llvqm.report import report_data
from test_control_export import MAX, arithmetic, compute
from test_control_feedback import gate, measure, single
from test_driver import EX, LINK, Project

DEVICE = EX/"device"


def feedback():
    """Deliberately use sparse labels, shuffled blocks and a non-final entry."""
    ir = single(gate("h", 0), measure("m"), compute("and", "run", "m", "enabled"),
                width=2, bits=["m", "r"])
    entry = ir["blocks"][0]
    ir["inputs"] = entry["params"] = [dict(name="enabled", type="Bool")]
    join = dict(id=42, params=[dict(name="p", type="Bool")], ops=[measure("r", 1)],
                term=dict(op="return", bits=[dict(ref="p"), dict(ref="r")]))
    edge = dict(target=42, args=[dict(ref="m")])
    arm = dict(id=10, params=[dict(name="m", type="Bool")], ops=[gate("x", 1)],
               term=dict(op="jump", edge=edge))
    entry["term"] = dict(op="br", cond=dict(ref="run"), one=dict(edge, target=10), zero=edge)
    ir["blocks"] = [join, entry, arm]
    return ir


def aliases():
    ir = single(gate("x", 0), measure("a"), measure("b", 1), bits=["b", "a", "b"], width=2)
    ir["registers"] = [dict(name="pair", width=2), dict(name="extra", width=3)]
    ir["blocks"][0]["term"]["bits"].extend([dict(bool=True), dict(bool=False)])
    return ir


class Contracts(Project):
    def test_computed_readout_explains_output_restriction(self):
        src = self.root/"Parity.llq"
        src.write_text("""llq 2
control def parity : Bool := do
  let a ← qubit
  let b ← qubit
  gate .h a
  gate .h b
  let x ← measure a
  let y ← measure b
  return x ^^ y
#run parity
""")
        for device in ("kingston", "forte"):
            result = llvqm.build(src, targets=device, budget=1, output_dir=self.root)
            issue, = result["diagnostics"]
            self.assertEqual((issue["code"], issue["line"]), ("computed-output", 9))
            self.assertIn("measurement bits", issue["message"])
            self.assertIn("after the shot", issue["suggestion"])
            self.assertNotIn("nested", issue["message"])

    def test_capacity_before_scheduling(self):
        from llvqm.profiles import profile
        width = profile("forte")["qubits"]
        ir = single(measure("a"), bits=["a"], width=width + 1)
        with patch.object(control_device, "check", side_effect=AssertionError("unexpected schedule")):
            with self.assertRaisesRegex(llvqm.Error, "capacity"):
                control_device.validate(ir, arch="forte")
            report = llvqm.build(ir, targets="forte", budget=1, output_dir=self.root)
            self.assertEqual(report["status"], 1)
            self.assertEqual(report["diagnostics"][0]["code"], "capacity")
            self.assertIsNone(report["directory"])
            with self.assertRaisesRegex(llvqm.Error, "capacity"):
                report_data(report, paths=[[.25]])
        # The same schedule can still be used by a larger target.
        mixed = control_device.validate(ir, arch=["forte", "h2"])
        self.assertEqual(mixed["schedule"]["qubits"], width + 1)
        self.assertEqual(control_device.validate(dict(ir, qubits=width), arch="forte")["schedule"]["qubits"], width)

    def test_recheck_capacity_before_scheduling(self):
        from llvqm.core import digest
        from llvqm.profiles import profile
        report = llvqm.build(aliases(), targets="forte", budget=1, output_dir=self.root)
        self.assertEqual(report["status"], 0, report["diagnostics"])
        ir = report["input"]["ir"]
        ir["qubits"] = profile("forte")["qubits"] + 1
        report["input"]["hash"] = digest(ir)
        with patch.object(control_device, "check", side_effect=AssertionError("unexpected schedule")):
            with self.assertRaisesRegex(llvqm.Error, "capacity"):
                llvqm.recheck_build(report)

    def test_classical_values_and_decisions(self):
        schedule = control_device.validate(arithmetic())["schedule"]
        self.assertEqual(schedule["blocks"][0]["output"], [-2, -1])
        ir = single(gate("h", 0), gate("h", 1), measure("a"), measure("b", 1),
                    compute("xor", "odd", "a", "b"), compute("not", "even", "odd"),
                    compute("select", "k", "even", 3, 1), compute("mul", "n", "k", 8),
                    compute("lt", "small", "n", 20), bits=["b", "odd", "even", "small", "a"], width=2)
        plan = control_device.validate(ir)
        self.assertEqual(plan["sites"][-1], [0, 1, 2, 3, 9])
        self.assertTrue(all(label == 7 for label in plan["labels"]))
        for u in (.25, .75):
            for v in (.25, .75):
                a, b = u < .5, v < .5
                result = llvqm.run(plan["schedule"], [u, v])
                self.assertEqual(result["bits"], [b, a != b, a == b, a != b, a])

    def test_phi_and_branch_local_measurement(self):
        ir = feedback()
        arm = ir["blocks"][2]
        # A changed edge argument can be selected using a dominating observation.
        arm["term"]["edge"] = dict(target=42, args=[dict(bool=False)])
        plan = control_device.validate(ir, inputs={"enabled": True})
        self.assertEqual(plan["labels"].count(42), 1)
        self.assertEqual(llvqm.run(plan["schedule"], [.25, .9])["bits"], [False, True])
        # Now only the true edge defines this result. Sharing a block that
        # always reads it would access an uninitialized slot on the false edge.
        arm["ops"].append(measure("local", 1))
        arm["term"]["edge"]["args"] = [dict(ref="local")]
        plan = control_device.validate(ir, inputs={"enabled": True})
        self.assertEqual(plan["labels"].count(42), 2)
        for samples, bits in [([.25, .9, .1], [True, True]), ([.75, .25], [False, False])]:
            observed = control_device.execution(ir, ir, plan, samples, 0, False, 2)
            self.assertTrue(observed["matches"])
            self.assertEqual(observed["scheduled"]["bits"], bits)

    def test_parallel_arguments_to_the_same_successor(self):
        ir = single(gate("h", 0), measure("m"), bits=["answer"])
        entry = ir["blocks"][0]
        ir["inputs"] = entry["params"] = [dict(name="n", type="Nat")]
        n, zero = dict(ref="n"), dict(nat="0")
        entry["term"] = dict(op="br", cond=dict(ref="m"), one=dict(target=3, args=[n, zero]),
                             zero=dict(target=3, args=[zero, n]))
        ir["blocks"].append(dict(id=3, params=[dict(name=x, type="Nat") for x in ("a", "b")],
                                 ops=[compute("lt", "answer", "a", "b")],
                                 term=dict(op="return", bits=[dict(ref="answer")])))
        ports = {"n": str(MAX)}
        plan = control_device.validate(ir, inputs=ports)
        self.assertEqual(plan["record"]["ranges"], [[7, [MAX]], [3, [MAX, MAX]]])
        for u in (.25, .75):
            self.assertEqual(llvqm.run(plan["schedule"], [u])["bits"], [u >= .5])
        entry["term"]["one"]["args"][1] = dict(nat=str(MAX+1))
        with self.assertRaisesRegex(llvqm.Error, "block 7, edge to 3.*uint"):
            control_device.validate(ir, inputs=ports)

    def test_all_edges_checked_before_binding_or_sampling(self):
        ir = feedback()
        arm = ir["blocks"][2]
        arm["ops"].append(compute("add", "overflow", MAX, 1))
        with self.assertRaisesRegex(llvqm.Error, "block 10, instruction 1.*overflow.*uint"):
            control_device.validate(ir, inputs={"enabled": False})
        arm["ops"].pop()
        arm["term"] = dict(op="fail", message="stopped")
        with self.assertRaisesRegex(llvqm.Error, "block 10, instruction 1.*fail"):
            control_device.validate(ir, inputs={"enabled": False})
        for inputs in ({}, {"enabled": 1}, {"enabled": True, "extra": False}):
            with self.assertRaises(llvqm.Error):
                control_device.validate(feedback(), inputs=inputs)
        ir = single(gate("rx", 0, angles=["theta"]), measure("a"), bits=["a"])
        ir["params"] = ["theta"]
        with self.assertRaisesRegex(llvqm.Error, "theta"):
            control_device.validate(ir)
        plan = control_device.validate(ir, bindings={"theta": "pi/7"})
        self.assertEqual(plan["schedule"]["blocks"][0]["ops"][0]["angles"], ["theta"])

    def test_reject_target_with_location_and_preserve_output(self):
        ir = feedback()
        ir["blocks"][1]["ops"][:0] = [gate("x", 0), gate("x", 0)]
        build = llvqm.build(ir, inputs={"enabled": True}, targets="forte", budget=1, output_dir=self.root)
        issue = build["diagnostics"][0]
        self.assertEqual((issue["block"], issue["instruction"]), (7, 5))
        dest = self.root/"kept"
        dest.write_bytes(b"previous")
        for source, arch, ports, pos, message in [
            (DEVICE/"feedback.llq", "forte", "{}", "8:3", "conditional execution"),
            (EX/"feedback-v2.llq", "h2", '{"rounds":"1"}', "8:3", "cycle on edge"),
            (EX/"host-v2.llc", "h2", '{"n":"13"}', "7:3", "host-only")]:
            p = self.cli("-march="+arch, "--inputs", ports, source, "-o", dest, "-save-temps", error=message)
            self.assertIn(f"{source}:{pos}: error: {arch}", p.stderr)
            self.assertEqual(dest.read_bytes(), b"previous")
            self.assertFalse((self.root/"kept.temps").exists())

    def test_forte_receipt_and_replay(self):
        report = llvqm.build(aliases(), targets="forte", budget=1, output_dir=self.root, simulate=True, seed=0)
        self.assertEqual(report["status"], 0, report["diagnostics"])
        item = report["devices"]["forte"]
        self.assertEqual(item["artifact"]["readout"]["output"], [1, 0, 1, -2, -1])
        self.assertEqual(report["execution"]["samples"], [.8833108082136426, .43152799704850997])
        self.assertEqual(report["execution"]["scheduled"]["bits"], [False, True, False, True, False])
        self.assertEqual(llvqm.recheck_build(report)["rechecked"], 1)
        for key in ("labels", "ranges", "sites", "nativeSchedule"):
            broken = deepcopy(report)
            broken["devices"]["forte"]["control"][key] = None
            with self.assertRaisesRegex(llvqm.Error, "control"):
                llvqm.recheck_build(broken)

    def test_split_link_and_source_free_build(self):
        src = self.root/"bell.llq"
        src.write_text((DEVICE/"bell.llq").read_text())
        self.cli("-c", src)
        src.unlink()
        self.cli("bell.oq", "-march=forte", "-mtune=kingston", "-save-temps", tool=LINK)
        device = json.loads((self.root/"a.json.temps/device.json").read_bytes())
        self.assertEqual(device["search"]["objective"], "kingston")
        self.assertEqual(device["control"]["labels"], [0])
        report = llvqm.build(self.root/"bell.oq", targets="forte", budget=1, output_dir=self.root)
        self.assertEqual(report["status"], 0, report["diagnostics"])
        self.assertEqual(llvqm.recheck_build(report)["rechecked"], 1)
        self.assertEqual(report["input"]["ir"]["format"], "llvqm.ir/2")


class Kingston(Project):
    def test_reject_measurement_on_unsampled_arm(self):
        ir = feedback()
        ir["blocks"][2]["ops"].append(measure("local", 1))
        build = llvqm.build(ir, targets="kingston", inputs={"enabled": True}, budget=1,
                            output_dir=self.root, samples=[.75, .1])
        self.assertTrue(build["execution"]["matches"])
        self.assertFalse(build["files"])
        issue = build["diagnostics"][0]
        self.assertEqual((issue["code"], issue["block"], issue["instruction"]), ("conditional-op", 10, 1))

    def test_feedback_and_output_permutation(self):
        qasm = self.root/"feedback.qasm"
        self.cli("-S", "--stage", "device", "-march=kingston", DEVICE/"feedback.llq", "-o", qasm)
        self.assertIn("if (llvqm_out[0])", qasm.read_text())
        rejected = llvqm.build(aliases(), targets="kingston", budget=1, output_dir=self.root)
        self.assertEqual(rejected["status"], 3)
        issue = rejected["diagnostics"][0]
        self.assertEqual((issue["block"], issue["instruction"]), (7, 3))
        self.assertIn("classical output assignment", issue["message"])
        self.assertFalse(rejected["files"])
        ir = single(gate("x", 0), measure("a"), measure("b", 1), bits=["b", "a"], width=2)
        report = llvqm.build(ir, targets="kingston", budget=1, output_dir=self.root)
        self.assertEqual(report["status"], 0, report["diagnostics"])
        program = report["devices"]["kingston"]["transformation"]["program"]
        self.assertEqual(kingston.readout(program)["slots"], [1, 0])
        self.assertEqual(kingston.logical_bits(program, "01", order="classical"), "01")
        self.assertEqual(llvqm.recheck_build(report)["rechecked"], 1)
        path = Path(report["directory"])/report["files"][0]
        path.write_bytes(path.read_bytes()+b"\n")
        with self.assertRaises(llvqm.Error):
            llvqm.recheck_build(report)


class Native(Project):
    def test_static_wire_pairs_on_h2(self):
        file = self.root/"pairs.bc"
        self.cli("-march=h2", EX/"qfor-v2.llq", "--inputs", '{"one":true}', "-o", file)
        native = h2.read(file.read_bytes())
        schedule = flow(native["qubits"], native["blocks"], native["width"])
        self.assertEqual(llvqm.run(schedule, [.25, .75, .25, .75])["bits"], [True, False])

    def test_feedback_on_h2_and_forte(self):
        build = llvqm.build(DEVICE/"feedback.llq", targets=["h2", "forte"], budget=1, output_dir=self.root,
                            samples=[.25, .9], jit=True, report=self.root/"view.html")
        self.assertEqual(build["status"], 1, build["diagnostics"])
        self.assertEqual(build["files"], ["h2.bc"])
        violation = build["devices"]["forte"]["diagnostics"][0]
        self.assertEqual((violation["code"], violation["line"]), ("branch", 8))
        self.assertTrue(build["execution"]["matches"])
        self.assertEqual(llvqm.recheck_build(build)["rechecked"], 1)
        native = h2.read((Path(build["directory"])/"h2.bc").read_bytes())
        schedule = flow(native["qubits"], native["blocks"], native["width"])
        for samples, bit in [([.25, .9], True), ([.75, .1], False)]:
            self.assertEqual(llvqm.run(schedule, samples)["bits"], [bit, bit])
        view = report_data(build, paths=[[.75, .1]])
        self.assertEqual([p["bits"] for p in view["paths"]], ["11", "00"])
        self.assertEqual([p["result"]["path"] for p in view["paths"]], [[0, 1, 2], [0, 2]])
        self.assertIn("llvqm run", view["paths"][0]["command"])
        self.assertIn("--inputs", view["paths"][0]["command"])

    def test_unobserved_arm_still_checked(self):
        ir, inputs = feedback(), {"enabled": True}
        frequency = self.root/"counts.json"
        frequency.write_text(json.dumps(execution_profile.collect(ir, inputs, samples=[[.75, .1]])))
        cost = profile_cost.Inputs(EX/"cost/h2-calibration.json", EX/"cost/h2-noise.json", frequency, True)
        report = llvqm.build(ir, targets="h2", inputs=inputs, cost=cost, budget=3, output_dir=self.root)
        self.assertEqual(report["status"], 0, report["diagnostics"])
        item = report["devices"]["h2"]
        self.assertEqual(item["search"]["cost"]["unobserved"], [dict(block=7, arm="one", target=10)])
        self.assertEqual(item["control"]["labels"], [42, 10, 7])
        program = item["transformation"]["program"]
        self.assertEqual(program["flow"]["blocks"][1]["ops"][0]["name"], "x")
        frequency.unlink()
        self.assertEqual(llvqm.recheck_build(report)["rechecked"], 1)
        broken = deepcopy(report)
        parts = broken["devices"]["h2"]["transformation"]["parts"]
        self.assertEqual(parts[1]["exit"], parts[2]["exit"])
        parts[1]["exit"].reverse()
        with self.assertRaises(llvqm.Error):
            llvqm.recheck_build(broken)
        wires = program["flow"]["blocks"][1]["ops"][0]["wires"]
        wires[0] = 1 - wires[0]
        with self.assertRaises(llvqm.Error):
            llvqm.recheck_build(report)
