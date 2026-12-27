"""Reference counters and profile-guided selection of independently checked placements."""
from copy import deepcopy
import json
import subprocess
from unittest.mock import patch

from llvqm import ControlSession, Error, build, kernel, load, recheck_build
from llvqm import execution_profile as frequency, profile_cost as cost, search
from llvqm.artifacts import Artifacts
from llvqm.core import block, digest, flow, instruction as op
from llvqm.profiles import profile
from test_driver import CLI, EX, LINK, Project

HIT = EX/"first-hit-v2.llqir"
WANT = {"want": True}
CAL = EX/"cost/h2-calibration.json"
NOISE = EX/"cost/h2-noise.json"


def write(path, data):
    path.write_text(json.dumps(data))
    return path


def feedback():
    return kernel(flow(2, [
        block([op("measure", 1, slot=1)], [0, 1]),
        block([op("x", 1)], test=-2),
        block([op("h", 0), op("measure", 0)], test=0, one=1, zero=0)], 2))


def samples(ones):
    return [[.25, .25]]*ones + [[.75, .25]]*(10-ones)


class Frequencies(Project):
    def test_resumptions_and_truncated_trace(self):
        expected = frequency.collect(HIT, WANT, samples=[[.75, .75, .25]])
        for cut in range(18):
            with self.subTest(cut=cut):
                resumed = frequency.collect(HIT, WANT, samples=[[.75, .75, .25]],
                                            trace_limit=1, budgets=[cut, 0, 1, 17])
                self.assertEqual(resumed, expected)
        done = expected["completed"]
        self.assertEqual([b["visits"] for b in done["blocks"]], [1, 3, 1])
        self.assertEqual([(s["kind"], s["zero"], s["one"]) for s in done["outcomes"]],
                         [("measure", 2, 1), ("branch", 2, 1)])
        self.assertEqual(done["steps"], 17)
        with ControlSession(HIT, WANT, samples=[.25], profile=True, trace_limit=1) as live:
            live.advance(2)
            live.snapshot()
            state = live.run()
            self.assertTrue(state["truncated"])
            self.assertEqual(state, live.advance(100))
            self.assertEqual(live.restart(samples=[.25])["profile"], dict(visits=[[0, 1]], outcomes=[]))
            self.assertEqual(live.run()["profile"], state["profile"])

    def test_cutoff_failure_and_completed(self):
        doc = frequency.collect(HIT, WANT, samples=[[.25], [], [.75, .25], [.25]], max_steps=7)
        self.assertEqual([(doc[k]["shots"], doc[k]["steps"]) for k in ("completed", "failed", "cutoff")],
                         [(2, 14), (1, 3), (1, 7)])
        self.assertEqual(doc["completed"]["outcomes"][0]["one"], 2)
        self.assertEqual(doc["failed"]["outcomes"][0]["one"], 0)
        self.assertEqual(doc["cutoff"]["outcomes"][1]["zero"], 1)
        self.assertEqual(doc["cutoff"]["blocks"][1]["visits"], 2)
        # Two early stops cannot change the stream for the third shot.
        data = frequency.collect(feedback(), seed=1, shots=5, max_steps=5)
        self.assertEqual((data["completed"]["shots"], data["cutoff"]["shots"]), (2, 3))

    def test_two_edges_to_one_successor(self):
        ir = flow(1, [block([], [0]), block([op("h", 0), op("measure", 0)], test=0, one=0, zero=0)], 1)
        counts = frequency.collect(ir, samples=samples(3))["completed"]
        site = counts["outcomes"][-1]
        self.assertEqual((site["oneTarget"], site["zeroTarget"], site["one"], site["zero"]), (0, 0, 3, 7))
        self.assertEqual([r["visits"] for r in counts["blocks"]], [10, 10])
        control = load(HIT, verify_only=True)
        term = control["blocks"][1]["term"]
        term["zero"] = term["one"]
        second = frequency.collect(control, WANT, samples=samples(3))["completed"]
        site = second["outcomes"][-1]
        self.assertEqual((site["oneTarget"], site["zeroTarget"], site["one"], site["zero"]), (2, 2, 3, 7))

    def test_session_cli(self):
        args = [CLI, "profile", HIT, "--inputs", json.dumps(WANT), "--samples", ".75,.25"]
        p = subprocess.run([*args, "--session"], input="2\n0\n1\n2\n2\n5\n", capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual(json.loads(p.stdout), json.loads(subprocess.check_output(args)))
        self.assertEqual(json.loads(subprocess.check_output([*args, "--max-steps", "2"]))["cutoff"]["shots"], 1)
        self.cli("profile", HIT, "--inputs", "null", error="JSON object")
        self.cli("profile", HIT, "--inputs", json.dumps(WANT), "--shots", "0", error="at least one shot")
        source = write(self.root/"input.llqir", load(HIT, verify_only=True))
        self.cli("profile", source, "-o", source, error="cannot overwrite")


class Ranking(Project):
    def test_loop_analysis_replay_and_coverage(self):
        usage = self.root/"counts.json"
        self.cli("profile", HIT, "--inputs", json.dumps(WANT), "--samples", ".25", "--samples", ".75,.75,.25",
                 "-o", usage)
        args = ["profile", HIT, "--placements", "[[1],[0]]", "--calibration", CAL,
                "--noise-model", NOISE, "--profile-use", usage]
        report = json.loads(self.cli(*args, "--prefer-estimated").stdout)
        self.assertEqual((report["kind"], report["facts"]["mode"]), ("estimate", "analysis"))
        self.assertEqual([report["scores"][str(i)]["estimatedCost"] for i in (0, 1)], [6, 2])
        self.assertEqual((report["structuralOrder"], report["estimatedOrder"], report["selected"]),
                         ([0, 1], [1, 0], 1))
        default = json.loads(self.cli(*args).stdout)
        self.assertEqual(default["selected"], 0)
        record = write(self.root/"record.json", report)
        usage.unlink()
        self.assertEqual(json.loads(self.cli("profile", "--replay", record).stdout), report)
        report["selected"] = 0
        self.cli("profile", "--replay", write(record, report), error="sha256")

    def test_snapshot_mismatch(self):
        ir = feedback()
        usage = frequency.collect(ir, samples=samples(0))
        path = write(self.root/"f.json", usage)
        places = [[0, 1], [1, 0]]
        trial = cost.Inputs(CAL, NOISE, path, True)
        self.assertEqual(cost.analyze(ir, places, trial)["unobserved"], [dict(block=2, arm="one", target=1)])
        with self.assertRaisesRegex(Error, "IR mismatch"):
            cost.analyze(dict(ir, qubits=3), [[0, 1, 2]], trial)
        with self.assertRaisesRegex(Error, "bindings"):
            cost.analyze(ir, places, trial, bindings=[["a", "1"]])
        with self.assertRaisesRegex(Error, "inputs"):
            cost.analyze(ir, places, trial, inputs={"flag": False})
        with self.assertRaisesRegex(Error, "missing calibration"):
            cost.analyze(ir, [[2, 3]], trial)
        invalid = deepcopy(usage)
        invalid["completed"]["blocks"][1]["visits"] = 1
        write(path, invalid)
        with self.assertRaisesRegex(Error, "checksum"):
            cost.analyze(ir, places, trial)
        invalid["sha256"] = digest({k: v for k, v in invalid.items() if k != "sha256"})
        write(path, invalid)
        with self.assertRaisesRegex(Error, "inconsistent completed"):
            cost.analyze(ir, places, trial)
        write(path, frequency.collect(ir, samples=[[]]))
        with self.assertRaisesRegex(Error, "no completed shots"):
            cost.analyze(ir, places, trial)

    def test_models_zero_visits_and_ties(self):
        ir = feedback()
        c, n, f = self.root/"cal.json", self.root/"noise.json", self.root/"usage.json"
        original = json.loads(CAL.read_text())
        model = json.loads(NOISE.read_text())
        write(f, frequency.collect(ir, samples=samples(0)))
        write(n, model)
        def score(data):
            return cost.analyze(ir, [[0, 1], [1, 0]], cost.Inputs(write(c, data), n, f, True))
        for edits, reason in ((dict(device="forte"), "expected forte"), (dict(revision="old"), "expected h2"),
                              (dict(schema="unknown"), "calibration/1"), (dict(origin="other"), "origin")):
            with self.assertRaisesRegex(Error, reason):
                score(dict(original, **edits))
        for index, change in [(0, dict(wires=[56])), (1, dict(wires=[True])), (2, dict(weight="-1"))]:
            bad = deepcopy(original)
            bad["operations"][index].update(change)
            with self.assertRaises(Error):
                score(bad)
        no_x = [row for row in original["operations"] if row["name"] != "x"]
        with self.assertRaisesRegex(Error, "missing calibration for x"):
            score(dict(original, operations=no_x))
        write(n, dict(model, factors={"h": 1, "measure": 1}))
        with self.assertRaisesRegex(Error, "missing noise factor for x"):
            score(original)
        write(n, dict(model, factors={k: "0.1" for k in model["factors"]}))
        write(f, frequency.collect(ir, samples=samples(5)))
        tied = score(original)
        self.assertEqual([s["exact"] for s in tied["scores"].values()], ["7/20", "7/20"])
        self.assertEqual(tied["estimatedOrder"], tied["structuralOrder"])

    def test_ambiguous_duplicate(self):
        b = block([op("x", 0)])
        doc = dict(flow=flow(1, [b, b], 0))
        with self.assertRaisesRegex(Error, "physical copies of block 7"):
            cost._operations(doc, [7, 7])
        doc["flow"]["blocks"][1] = block([])
        self.assertEqual(cost._operations(doc, [7, 7]), [dict(block=7, name="x", wires=[0], count=1)])


class Interop(Project):
    def test_exact_kingston_comparison(self):
        # Fix only the proposal generator. Both routings, readbacks and costs are real.
        ir = kernel(flow(4, [block([op("measure", 0, slot=1)], [0, 1]), block([op("x", 0)], test=-2),
                             block([op("cz", 0, 1), op("cz", 0, 2), op("h", 3), op("measure", 3)],
                                   test=0, one=1, zero=0)], 2))
        plans = [dict(placement=p, passes=[], alternate=False, retain=True, reverse=False,
                      lookahead=True, phaseSpare=False) for p in ([1, 0, 2, 3], [0, 1, 2, 3], [0, 0, 2, 3])]
        target = dict(device="kingston", revision=profile("kingston")["revision"], id="synthetic-1")
        wires = dict(x=[[0], [1]], measure=[[0], [1], [3]], cz=[[0, 1], [1, 0], [1, 2], [2, 1]],
                     sx=[[q] for q in range(4)], rz=[[q] for q in range(4)])
        weights = {("x", 0): 1, ("x", 1): 5, ("measure", 0): 3, ("measure", 1): 1}
        ops = [dict(name=name, wires=qs, weight=weights.get((name, qs[0]), 0))
               for name, addresses in wires.items() for qs in addresses]
        c = write(self.root/"cal.json", dict(schema=cost.CALIBRATION, **target, origin="synthetic", operations=ops))
        n = write(self.root/"noise.json", dict(schema=cost.NOISE, **target, factors=dict.fromkeys(wires, 1)))
        for count, expected, winner in [(1, [1.5, 3.1], 0), (9, [5.5, 3.9], 1)]:
            f = write(self.root/"freq.json", frequency.collect(ir, samples=samples(count)))
            with Artifacts(self.root) as store, patch.object(search, "proposals", return_value=plans):
                report = search.search(ir, "kingston", store, budget=3, cost=cost.Inputs(c, n, f, True)).report
            first, second, invalid = report["candidates"]
            self.assertEqual([r["metrics"]["path_two_qubit_max"] for r in (first, second)], [2, 5])
            self.assertEqual([r["checks"]["readback"] for r in (first, second)], ["checked", "checked"])
            self.assertNotEqual(invalid["status"], 0)
            doc = cost.replay(report)
            self.assertEqual([doc["scores"][str(i)]["estimatedCost"] for i in (0, 1)], expected)
            self.assertEqual(doc["structuralOrder"], [0, 1])
            self.assertIn("path_two_qubit_max 5 exceeds selected 2", doc["scores"]["1"]["structuralReason"])
            self.assertIn("Lowest estimated cost", doc["scores"][str(winner)]["estimatedReason"])
            self.assertNotIn(2, doc["estimatedOrder"])
            self.assertEqual(report["selected"], winner)


class Devices(Project):
    def test_driver_preference_and_input_dependencies(self):
        ir = feedback()
        source = write(self.root/"feedback.llqir", ir)
        freq = write(self.root/"freq.json", frequency.collect(ir, samples=samples(9)))
        args = [source, "-march=h2", "-mtune=kingston", "--calibration", CAL, "--noise-model", NOISE,
                "--profile-use", freq, "-o", "out.bc", "-save-temps"]
        path = self.root/"out.bc.temps/device.json"
        self.cli(*args, "-MD", "-MF", "out.d")
        for dependency in (CAL, NOISE, freq):
            self.assertIn(str(dependency), (self.root/"out.d").read_text())
        normal = json.loads(path.read_bytes())["search"]
        self.cli(*args, "--prefer-estimated", tool=LINK)
        chosen = json.loads(path.read_bytes())["search"]
        self.assertEqual((chosen["device"], chosen["objective"]), ("h2", "kingston"))
        self.assertEqual(normal["cost"]["facts"]["candidates"], chosen["cost"]["facts"]["candidates"])
        for report, placement in ((normal, [0, 1]), (chosen, [1, 0])):
            selected = report["candidates"][report["selected"]]
            self.assertEqual(selected["plan"]["placement"], placement)
            for row in report["candidates"]:
                score = report["cost"]["scores"][str(row["id"])]
                self.assertEqual(row["reason"], score[report["cost"]["priority"] + "Reason"])
        self.assertEqual(json.loads(self.cli("profile", "--replay", path).stdout), chosen["cost"])
        output = self.root/"out.bc"
        previous = output.read_bytes()
        write(freq, frequency.collect(HIT, WANT, samples=[[.25]]))
        self.cli(*args, error="IR mismatch")
        self.assertEqual(output.read_bytes(), previous)

    def test_manifest_reconstruction(self):
        for source in (feedback(), load(EX/"device/feedback.llq", verify_only=True)):
            with self.subTest(version=source["format"]):
                freq = write(self.root/"f.json", frequency.collect(source, samples=samples(9)))
                frozen = cost.Inputs(CAL, NOISE, freq, True)
                result = build(source, targets="h2", output_dir=self.root, budget=3, cost=frozen)
                self.assertEqual(result["status"], 0, result["diagnostics"])
                freq.unlink()
                report = result["devices"]["h2"]["search"]
                self.assertEqual(cost.replay(result)["estimatedOrder"][0], report["selected"])
                self.assertEqual(report["candidates"][report["selected"]]["plan"]["placement"], [1, 0])
                recheck_build(result)
                winner = report["candidates"][report["selected"]]
                reason = winner["reason"]
                winner["reason"] = "Unverified claim"
                with self.assertRaisesRegex(Error, "reason"):
                    recheck_build(result)
                winner["reason"] = reason
                report["cost"]["scores"]["0"]["estimatedCost"] = 0.0
                with self.assertRaisesRegex(Error, "cost"):
                    recheck_build(result)
