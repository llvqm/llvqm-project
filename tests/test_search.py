import copy
from dataclasses import replace
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from llvqm import search
from llvqm.artifacts import Artifacts, recheck
from llvqm.core import Error, ROOT, block, flow, instruction as op, kernel, load
from llvqm.metrics import candidate_metrics, metrics
from llvqm.native import lower
from llvqm.profiles import UnknownCapability, profile


def diamond(left, right, depth, objective=None):
    # Both paths run a measurement. Use padding on one arm for the chosen depth.
    double = op("cz", 0, 1)
    ir = flow(2, [
        block([double]*left),
        block([double]*right+[op("x", 0)]*(depth-right-1)),
        block([op("measure", 0)], test=0, one=1, zero=0)
    ], 0)
    return candidate_metrics(ir, objective)


def candidates(objective=None):
    return [dict(id=i, metrics=diamond(*values, objective=objective), status=0, verdict="checked",
                 theorem=search.THEOREM, ancillas=0,
                 checks=dict(proof="checked", constraints="checked", readback="checked", isa="checked"))
            for i, values in enumerate([(8, 8, 14), (4, 10, 12), (1, 11, 15)])]


class Ranking(unittest.TestCase):
    def test_objectives(self):
        rows = candidates()
        self.assertEqual([r["metrics"]["two_qubit"] for r in rows], [16, 14, 12])
        self.assertEqual([r["metrics"]["path_two_qubit_max"] for r in rows], [8, 10, 11])
        self.assertEqual([r["metrics"]["path_depth_bound"] for r in rows], [14, 12, 15])
        for objective, expected in [("two-qubit", 0), ("depth", 1), ("total", 2)]:
            self.assertEqual(search.rank(rows, objective)[0]["id"], expected)
        rows.append(dict(rows[0], id=3, metrics=diamond(8, 8, 13)))
        self.assertEqual(search.rank(rows)[0]["id"], 3)
        rows[3]["id"] = 4
        rows.append(dict(rows[3], id=3))
        self.assertEqual(search.rank(rows)[0]["id"], 3)

    def test_no_unchecked_winner(self):
        for key in ["proof", "constraints", "isa", "readback"]:
            rows = candidates()
            rows[0]["checks"][key] = "unverified"
            self.assertEqual(search.rank(rows)[0]["id"], 1)
        rows = candidates()
        rows[0]["ancillas"] = 1
        self.assertEqual(search.rank(rows)[0]["id"], 0)
        self.assertEqual(search.rank(rows, legacy=True)[0]["id"], 1)
        for row in rows:
            row["status"] = 3
        self.assertFalse(search.rank(rows))

    def test_phase_cost_before_wire_count(self):
        # Cost wins for every objective. A spare loses a tie even with an earlier ID.
        for objective in search.OBJECTIVES:
            rows = candidates(objective)
            leader = search.rank(rows, objective)[0]
            cheaper = dict(leader, ancillas=1, id=0)
            tied = dict(leader, ancillas=0, id=1)
            slower = dict(tied, metrics={k: v+1 for k, v in tied["metrics"].items()})
            self.assertIs(search.rank([cheaper, slower], objective)[0], cheaper)
            self.assertIs(search.rank([cheaper, tied], objective)[0], tied)

    def test_deterministic_proposals(self):
        data = profile("kingston")
        ir = flow(3, [block([op("cx", 0, 2)])], 0)
        first = list(search.proposals(ir, data, 10, 3))
        self.assertEqual(first, list(search.proposals(ir, data, 10, 3)))
        self.assertNotEqual(first, list(search.proposals(ir, data, 10, 4)))
        self.assertEqual(first[0]["placement"], [0, 1, 2])
        self.assertEqual(len(first), 10)
        for field in ("passes", "placement", "retain", "reverse", "alternate"):
            self.assertGreater(len({str(p[field]) for p in first}), 1)
        for invalid in [("unknown", 1, 1), ("total", 0, 1), ("depth", 65, 1), ("depth", 1, -1)]:
            with self.assertRaises(Error):
                search.options(*invalid)

    def test_optional_wire_eligibility(self):
        data = profile("forte")
        ir = flow(5, [block([op("cp", 0, 1, angles=["a"])])], 0, params=["a"])

        def choices(angle, target=data, mode="exact"):
            return [p["phaseSpare"] for p in search.proposals(
                ir, target, 2, 0, bindings=[["a", angle]], global_phase=mode)]

        self.assertEqual(choices("pi/4"), [False, True])
        self.assertEqual(choices("pi/4", dict(data, initial_zero=False)), [False, False])
        self.assertEqual(choices("pi/4", dict(data, qubits=5)), [False, False])
        self.assertEqual(choices("pi/4", mode="projective"), [False, False])
        self.assertEqual(choices("pi/32"), [False, False])  # Mandatory for this angle.
        # Without a debt there is nothing to correct. Earlier rules refused this proposal.
        plain = flow(2, [block([op("x", 0)])], 0)
        self.assertIsNone(lower(plain, "forte", phase_spare=True)["allocation"]["wire"])
        with self.assertRaisesRegex(Error, "no phase debt"):
            lower(plain, "forte", phase_spare=True, rules=2)
        # Separate templates have no debt here, and the joined pulses leave one.
        bell = kernel(flow(2, [block([op("h", 0), op("cx", 0, 1)])], 0))
        spare = {rules: [p["phaseSpare"] for p in search.proposals(bell, profile("kingston"), 2, 0, rules=rules)]
                 for rules in (2, 3)}
        # The baseline stays on the data wires, and no layout is proposed twice.
        self.assertEqual(spare, {2: [False, False], 3: [False, True]})
        with self.assertRaisesRegex(Error, "projective"):
            lower(flow(1, [block([op("measure", 0)], [0])], 1), "forte",
                  phase_spare=True, global_phase="projective")

    def test_phase_cost_tie_keeps_data_wires(self):
        # The unrelated work on wire 1 hides both corrections in the same depth bound.
        ops = [op("p", 0, angles=["pi"])] + [op("h", 1), op("barrier", 1), op("x", 1), op("barrier", 1)]*4
        ir = flow(3, [block(ops)], 0)
        with tempfile.TemporaryDirectory() as folder, Artifacts(folder) as store:
            report = search.search(ir, "forte", store, budget=2).report
            base, spare = report["candidates"]
            self.assertEqual((report["selected"], base["ancillas"], spare["ancillas"]), (0, 0, 1))
            self.assertIn("ancillas 1 exceeds selected 0", spare["reason"])

    def test_long_chain_layouts(self):
        data = profile("kingston")
        edges = set(map(tuple, data["coupling"]))
        for n in (30, 60):
            # The interaction order need not coincide with the labels.
            chain = list(range(0, n, 2)) + list(range(1, n, 2))
            pairs = list(zip(chain, chain[1:]))
            ir = flow(n, [block([op("h", 0)] + [op("cx", a, b) for a, b in pairs])], 0)
            plans = list(search.proposals(ir, data, 24, 0))
            self.assertEqual(plans[0]["placement"], list(range(n)))
            self.assertGreater(len({plan["placement"][0] for plan in plans[1:]}), 1)
            for plan in plans[1:]:
                labels = plan["placement"]
                self.assertEqual(len(set(labels)), n)
                self.assertTrue(all((labels[a], labels[b]) in edges for a, b in pairs))
            result = lower(ir, data, labels=plans[1]["placement"], alternate=True)
            self.assertEqual(metrics(result["program"]["flow"])["two_qubit"], n - 1)

    def test_steane_cz_budget(self):
        # Use the three interaction streams in #165. Count actual native
        # gates after the Lean kernel reconstructs the submitted layout.
        code = [(2, 4), (2, 5), (0, 2), (0, 4), (0, 6), (1, 2),
                (1, 5), (1, 6), (3, 4), (3, 5), (3, 6)]
        cross = [(i, i+7) for i in range(7)]
        bell = code + [(u+7, v+7) for u, v in code] + cross
        memory = code + [(v, u) for u, v in cross]
        data = profile("kingston")
        for n, interactions, limit in [(7, code, 32), (14, memory, 57), (14, bell, 119)]:
            with self.subTest(gates=len(interactions)):
                ir = flow(n, [block([op("cx", *pair) for pair in interactions])], 0)
                plans = list(search.proposals(ir, data, search.DEFAULT_BUDGET, 0))
                self.assertTrue(plans[1]["lookahead"])
                self.assertEqual(plans[:2], list(search.proposals(ir, data, 2, 0)))
                p = plans[1]
                result = lower(ir, data, labels=p["placement"], passes=p["passes"],
                               alternate=p["alternate"], retain=p["retain"], reverse=p["reverse"],
                               lookahead=p["lookahead"])
                ops = result["program"]["flow"]["blocks"][0]["ops"]
                self.assertLessEqual(sum(o["name"] == "cz" for o in ops), limit)
                self.assertGreaterEqual(sum(o["name"] == "cz" for o in ops), len(interactions))

    def test_heavy_hex_strips(self):
        data = profile("kingston")
        edges = set(map(tuple, data["coupling"]))
        for m in (4, 5, 6):
            w = 2*m+1
            bonds = [(row*w+x, row*w+x+1) for row in range(2) for x in range(w-1)]
            bonds.extend((2*i, w+2*i) for i in range(m+1))
            n = 2*w+len(bonds)
            gates = [(spin, 2*w+i) for i, pair in enumerate(bonds) for spin in pair]
            ir = flow(n, [block([op("cx", a, b) for a, b in gates]*2)], 0)
            labels = search._layout(ir, data)
            self.assertEqual(len(set(labels)), n)
            self.assertTrue(all((labels[a], labels[b]) in edges for a, b in gates), m)
            if m == 4:
                self.assertEqual(n, 39)
                old = search._layout(ir, data, rules=3)
                self.assertFalse(all((old[a], old[b]) in edges for a, b in gates))
                native = lower(ir, data, labels=labels)
                self.assertEqual(metrics(native["program"]["flow"])["two_qubit"], 84)

    def test_embedding_backtracks(self):
        # Following the lowest-valued edge from 0 reaches the dead end 1.
        edges = [[0, 1], [0, 2], [2, 3], [3, 4]]
        data = dict(qubits=5, coupling=edges + [pair[::-1] for pair in edges])
        chain = flow(4, [block([op("cx", i, i+1) for i in range(3)])], 0)
        self.assertEqual(search._layout(chain, data), [0, 2, 3, 4])
        triangle = flow(3, [block([op("cz", 0, 1), op("cz", 1, 2), op("cz", 2, 0)])], 0)
        labels = search._layout(triangle, data)
        self.assertEqual(len(set(labels)), 3)
        self.assertGreaterEqual(sum(a in labels and b in labels for a, b in data["coupling"]), 4)

    def test_reconstruct_from_original(self):
        ir = flow(2, [block([op("x", 0), op("x", 0), op("cx", 0, 1)])], 0)
        result = lower(ir, "h2", passes=["x"])
        self.assertEqual(result["theorem"], search.THEOREM)
        self.assertEqual(result["optimized"]["blocks"][0]["ops"], [op("cx", 0, 1)])
        wrong = copy.deepcopy(result["optimized"])
        wrong["blocks"][0]["ops"] = [op("cx", 1, 0)]
        with self.assertRaisesRegex(Error, "differs"):
            lower(ir, "h2", passes=["x"], optimized=wrong)
        with self.assertRaises(Error):
            lower(ir, "h2", passes=["made-up"])
        with self.assertRaises(Error):
            lower(ir, "h2", hints=[[]])

    def test_finite_reconstruction(self):
        ir = load(ROOT/"examples/phase-family.llq")
        src = ir["blocks"][0]
        src["ops"][:0] = [op("x", 0), op("x", 0)]
        for passes in (["x"], ["t", "x"]):
            result = lower(ir, "h2", passes=passes)
            self.assertEqual(result["optimized"]["blocks"][0]["ops"], src["ops"][2:])
            self.assertEqual(result["optimized"]["blocks"][0]["output"], [0, 1, 2, 3])
            self.assertEqual(result["realization"], dict(coefficients=ir["coefficients"],
                             target="complex", stage=3, term="LLVQM.Target.Check.rebuild_segments"))
            self.assertIsNone(result["expanded"]["coefficients"]["name"])
        # A fusion that removes both uses must not erase the input obligations.
        ir["params"] = ["a"]
        src["ops"][:2] = [op("rz", 0, angles=[a]) for a in ("a", "-a")]
        with self.assertRaisesRegex(Error, "unsupported angle in dyadic stage 3"):
            lower(ir, "h2", bindings=[["a", "pi/4"]], passes=["merge-rz"])
        self.assertEqual(lower(ir, "h2", bindings=[["a", "pi/2"]],
                               passes=["merge-rz"])["optimized"]["blocks"][0]["ops"], src["ops"][2:])

    def test_empty_pipeline_normalizes_input(self):
        original = flow(1, [block([op("x", 0)])], 0)
        ir = copy.deepcopy(original)
        ir["comment"] = "source metadata outside the Flow schema"
        ir["blocks"][0]["ops"][0]["wires"] = (0,)
        ir["blocks"][0]["ops"][0]["line"] = 12
        direct = lower(ir, "h2")
        self.assertEqual(direct["optimized"], original)
        self.assertEqual(direct["program"], lower(original, "h2")["program"])

    def test_forte_repeatable(self):
        ir = flow(1, [block([op("x", 0), op("measure", 0)], [0])], 1)
        with tempfile.TemporaryDirectory() as folder, Artifacts(folder) as store:
            a, b = [search.search(ir, "forte", store, seed=42, budget=3) for _ in range(2)]
            self.assertEqual(a.report, b.report)
            self.assertEqual((a.report["selected"], a.report["eligible"]), (0, 3))
            self.assertEqual(a.receipt.sha256, b.receipt.sha256)
            self.assertEqual(a.receipt.readout["output"], [0])

    def test_corrupt_leader(self):
        ir = flow(2, [block([op("x", 0), op("measure", 0)], [0])], 1)
        codec = search.CODECS["forte"]

        def damaged(program):
            native = codec.write(program)
            if program["placement"] == [0, 1]:
                return native.replace(b'"target": 0', b'"target": 1')
            return native

        with tempfile.TemporaryDirectory() as folder, Artifacts(folder) as store:
            with patch.dict(search.CODECS, forte=replace(codec, write=damaged)):
                run = search.search(ir, "forte", store, budget=2)
            first, second = run.report["candidates"]
            self.assertEqual(first["status"], 1)
            self.assertIn("readback", first["reason"])
            self.assertEqual(second["status"], 0)
            self.assertEqual(run.report["selected"], 1)
            self.assertEqual(run.receipt.sha256, second["evidence"]["fields"]["artifact"])

    def test_missing_readback(self):
        ir = flow(1, [block([op("x", 0)])], 0)
        with tempfile.TemporaryDirectory() as folder, Artifacts(folder) as store:
            with patch.object(store, "stage", side_effect=UnknownCapability("no reader")):
                failure = search.search(ir, "forte", store, budget=1)
            self.assertEqual(failure.report["status"], 3)
            self.assertIsNone(failure.receipt)
            self.assertIsNone(failure.report["selected"])
            self.assertEqual(failure.report["eligible"], 0)


class IBM(unittest.TestCase):
    def test_layout(self):
        ir = flow(3, [block([op("cx", 0, 2), op("measure", 2)], [0])], 1)
        with tempfile.TemporaryDirectory() as folder, Artifacts(folder) as store:
            trial = search.search(ir, "kingston", store, budget=4)
            self.assertEqual(trial.report["status"], 0, trial.report)
            baseline = trial.report["candidates"][0]
            self.assertEqual(baseline["metrics"]["path_two_qubit_max"], 7)
            best = trial.report["candidates"][trial.report["selected"]]
            self.assertEqual(best["metrics"]["path_two_qubit_max"], 1)
            self.assertEqual(best["rank"], 1)
            self.assertIn("exceeds", baseline["reason"])
            report = store.publish(trial.receipt, "best.qasm")
            recheck(trial.result["program"], search.CODECS["kingston"], Path(folder)/"best.qasm", report)


class H2(unittest.TestCase):
    def test_feedback(self):
        ir = load(ROOT/"examples/adaptive.llq")
        with tempfile.TemporaryDirectory() as folder, Artifacts(folder) as store:
            for name in ("kingston", "forte"):
                failed = search.search(ir, name, store, budget=2)
                self.assertEqual(failed.report["status"], 1)
                self.assertTrue(failed.report["candidates"][0]["diagnostic"]["suggestion"])
                self.assertIsNone(failed.receipt)
            ok = search.search(ir, "h2", store, budget=2)
            self.assertEqual(ok.report["eligible"], 2, ok.report)
            self.assertIsNotNone(ok.receipt)
            self.assertEqual(ok.receipt.checks["h2"], "checked")
