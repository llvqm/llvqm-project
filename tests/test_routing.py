import unittest

from llvqm.core import ROOT, Error, block, flow, instruction as op, kernel, load, run
from llvqm.metrics import metrics
from llvqm.native import lower
from llvqm.profiles import UnknownCapability, profile
from llvqm.routing import RouteError, check_control, control_graph, graph, propose, route, schedule
from llvqm.search import proposals

LINE = dict(device="test-line", revision="1", qubits=3,
            coupling=[[0, 1], [1, 0], [1, 2], [2, 1]])
LABELS = [0, 1, 2]


def line_circuit():
    return flow(3, [block([
        op("x", 0), op("cx", 0, 2), op("barrier", 0, 2),
        op("measure", 0), op("measure", 1, slot=1), op("measure", 2, slot=2)
    ], [0, 1, 2])], 3)


class Routing(unittest.TestCase):
    def test_restored_and_retained(self):
        original = line_circuit()
        for keep in (False, True):
            for reverse in (False, True):
                with self.subTest(keep=keep, reverse=reverse):
                    routed = route(original, LINE, LABELS, retain=keep, reverse=reverse)
                    ir = routed["program"]["flow"]
                    ops = ir["blocks"][0]["ops"]
                    self.assertEqual(sum(u["name"] == "swap" for u in ops), 1 if keep else 2)
                    self.assertEqual(sum(u["name"] == "barrier" for u in ops), 1)
                    self.assertEqual(routed["parts"][0]["exit"] == LABELS, not keep)
                    self.assertEqual(run(ir, [0.5]*3)["bits"], [True, False, True])
                    self.assertEqual(len(ops), len(routed["program"]["origins"][0]))
                    for u in ops:
                        if u["name"] in ("cx", "swap"):
                            self.assertIn(u["wires"], LINE["coupling"])

    def test_lookahead_chooses_the_other_endpoint(self):
        ops = [op("cx", 0, 2), op("barrier", 1, 2), op("cx", 1, 2)]
        ir = flow(3, [block(ops)], 0)
        plain = route(ir, LINE, LABELS, retain=True)
        planned = route(ir, LINE, LABELS, retain=True, lookahead=True)
        self.assertEqual(sum(len(h["moves"]) for h in plain["hints"][0]), 2)
        self.assertEqual(sum(len(h["moves"]) for h in planned["hints"][0]), 1)
        # The next block starts where this one ends. Earlier rules restore the layout.
        joined = flow(3, [block([]), block(ops, test=-2)], 0)
        moved = route(joined, LINE, LABELS, retain=True, lookahead=True)
        self.assertNotEqual(moved["parts"][1]["exit"], LABELS)
        self.assertEqual(moved["parts"][0]["entry"], moved["parts"][1]["exit"])
        self.assertNotIn("entry", moved["parts"][1])
        restored = route(joined, LINE, LABELS, retain=True, lookahead=True, rules=2)
        self.assertEqual(restored["parts"][1]["exit"], LABELS)
        self.assertFalse(any(h["keep"] for h in restored["hints"][1]))

    def test_layouts_across_branches(self):
        """Both arms use a pair that is not adjacent in the layout at their entry."""
        def source(bit):
            return flow(3, [
                block([op("cx", 0, 1), op("cx", 0, 2), op("measure", 1, slot=1), op("measure", 2, slot=2)], [0, 1, 2]),
                block([op("x", 0), op("cx", 0, 1)], test=-2, one=0),
                block([op("cx", 2, 1), op("cx", 0, 1)], test=-2, one=0),
                block([op("x", 0), *([op("x", 1)] if bit else []), op("cx", 0, 2), op("measure", 1)],
                      test=0, one=2, zero=1)], 3)

        for bit in (False, True):
            for lookahead in (False, True):
                with self.subTest(bit=bit, lookahead=lookahead):
                    ir = source(bit)
                    routed = route(ir, LINE, LABELS, retain=True, lookahead=lookahead)
                    parts = routed["parts"]
                    entry = [p.get("entry", LABELS) for p in parts]
                    for i, b in enumerate(ir["blocks"]):
                        if b["test"] != -1:
                            for k in {b["one"], b["zero"]} if b["test"] >= 0 else {b["one"]}:
                                self.assertEqual(parts[i]["exit"], entry[k])
                    for b in routed["program"]["flow"]["blocks"]:
                        for u in b["ops"]:
                            if u["name"] in ("cx", "swap"):
                                self.assertIn(u["wires"], LINE["coupling"])
                    self.assertEqual(run(routed["program"]["flow"], [0.5]*3)["bits"], run(ir, [0.5]*3)["bits"])

    def test_reject_different_layouts_at_a_join(self):
        ir = flow(3, [block([]), block([op("x", 0)], test=-2, one=0),
                      block([op("measure", 0)], test=0, one=1, zero=0)], 0)
        none, move = dict(moves=[], keep=False), dict(moves=[dict(a=0, b=1)], keep=True)

        def replay(*hints):
            return kernel(ir, "route", device="test-line", revision="1", graph=graph(LINE),
                          placement=LABELS, hints=list(hints))

        # One arm changes the layout, and the other one goes straight to the join.
        with self.assertRaisesRegex(Error, "inconsistent routing at join"):
            replay([], [move], [none])
        # The change can be undone after the last operation, or it precedes the branch.
        self.assertEqual(replay([], [move, move], [none])["parts"][1]["exit"], LABELS)
        self.assertEqual(replay([], [none], [none, move])["parts"][0]["entry"], [1, 0, 2])
        with self.assertRaisesRegex(Error, "must be kept"):
            replay([], [none], [none, dict(move, keep=False)])
        with self.assertRaisesRegex(Error, "wrong number of routing hints"):
            replay([], [none], [none, move, move])

    def test_feedback_keeps_the_routing_of_one_block(self):
        """One conditional gate does not change the two-qubit count (issue #205)."""
        pattern = [op("cx", i, j) for i in range(5) for j in range(i+1, 5)]
        syndrome = pattern + [op("h", 5), op("measure", 5)]
        final = pattern + [op("measure", q, slot=q+1) for q in range(5)]
        out = [q+1 for q in range(5)]
        flat = flow(6, [block(syndrome + final, out)], 5)
        feedback = flow(6, [block(final, out), block([op("x", 0)], test=-2, one=0),
                            block(syndrome, test=0, one=1, zero=0)], 5)
        plan = next(p for p in proposals(kernel(flat), profile("kingston"), 4, 0) if p.get("lookahead"))
        for ir in (flat, feedback):
            built = lower(kernel(ir), "kingston", labels=plan["placement"], passes=plan["passes"],
                          alternate=plan["alternate"], retain=True, lookahead=True)
            self.assertEqual(metrics(built["program"]["flow"])["two_qubit"], 49)

    def test_missing_direction_or_path(self):
        for edges, reason in [([], "disconnected"), ([[2, 0]], "direction")]:
            with self.assertRaises(RouteError) as caught:
                route(line_circuit(), dict(LINE, coupling=edges), LABELS, lines={(0, 1): 17})
            self.assertEqual(caught.exception.code, reason)
            self.assertEqual(caught.exception.line, 17)
        with self.assertRaises(UnknownCapability):
            route(line_circuit(), dict(LINE, coupling=None), LABELS)

    def test_reject_bad_proposal(self):
        ir = line_circuit()
        topology = graph(LINE)
        hints = propose(ir, LABELS, topology)
        hints[0][1]["moves"] = [dict(a=0, b=2)]
        with self.assertRaisesRegex(Error, "direction"):
            kernel(ir, "route", graph=topology, placement=LABELS,
                   hints=hints, device="test", revision="1")

    def test_same_condition_and_join(self):
        ir = flow(2, [block([op("measure", 1, slot=1)], [1]),
                      block([op("x", 1)], test=-2),
                      block([], test=0, one=1, zero=0),
                      block([op("measure", 0)], test=0, one=2, zero=0)], 1)
        view = schedule(ir)
        self.assertEqual(view, [dict(block=3),
            dict(slot=0, one=[dict(block=2), dict(block=1)], zero=[]), dict(block=0)])
        self.assertEqual(check_control(ir, profile("kingston")), view)
        with self.assertRaisesRegex(RouteError, "conditional execution"):
            check_control(ir, profile("forte"))

    def test_internal_join_retains_enclosing_outcome(self):
        # Both inner tests read the outer result. Only one of the two
        # predecessors of block 3 can actually reach it in each case.
        for one, zero, yes, no in [(6, 0, [6, 4, 3, 1], []), (0, 6, [], [6, 5, 3, 2])]:
            with self.subTest(outer_one=one):
                blocks = [block([op("measure", 1, slot=1)], [1]),
                          block([op("x", 1)], test=-2),
                          block([op("z", 1)], test=-2),
                          block([], test=0, one=1, zero=2),
                          block([op("x", 1)], test=-2, one=3, zero=3),
                          block([op("z", 1)], test=-2, one=3, zero=3),
                          block([], test=0, one=4, zero=5),
                          block([op("measure", 0)], test=0, one=one, zero=zero)]
                view = check_control(flow(2, blocks, 1), profile("kingston"))
                self.assertEqual(view, [dict(block=7),
                    dict(slot=0, one=[dict(block=i) for i in yes], zero=[dict(block=i) for i in no]),
                    dict(block=0)])

    def test_internal_join_keeps_only_common_facts(self):
        # Inside the true arm of a, both values of b can reach block 6.
        # The next test of a specializes, while b must be tested again.
        blocks = [block([], [0, 1])]
        for slot in (1, 0, 1):
            join = len(blocks)-1
            blocks.extend([block([op("x", 2)], test=-2, one=join, zero=join),
                           block([op("z", 2)], test=-2, one=join, zero=join),
                           block([], test=slot, one=join+1, zero=join+2)])
        blocks.append(block([op("measure", 0), op("measure", 1, slot=1)], test=0, one=9, zero=0))
        graph = control_graph(flow(3, blocks, 2))
        outer, = [n for n in graph if n["block"] == 6]
        inner, = [n for n in graph if n["block"] == 3]
        self.assertEqual((outer["test"], graph[outer["one"]]["block"]), (-2, 4))
        self.assertEqual(inner["test"], 1)

    def test_test_with_equal_successors_forgets_the_outcome(self):
        # An empty conditional joins at once. The operations after it stay
        # unconditional even if the bit is tested again.
        ir = flow(2, [block([op("measure", 1, slot=2)], [2]),
                      block([op("x", 1)], test=-2),
                      block([op("h", 0), op("measure", 0, slot=1)], test=0, one=1, zero=0),
                      block([op("h", 0), op("measure", 0)], test=0, one=2, zero=2)], 1)
        view = check_control(ir, profile("kingston"))
        self.assertEqual(view, [dict(block=3), dict(slot=0, one=[], zero=[]), dict(block=2),
                                dict(slot=0, one=[dict(block=1)], zero=[]), dict(block=0)])
        with self.assertRaisesRegex(RouteError, "measure inside a conditional"):
            check_control(ir, profile("kingston"), rules=2)

    def test_budget_follows_specialized_paths(self):
        blocks = [block([], [0])] + [
            block([op("measure", 0)] if i == 17 else [], test=0, one=i-1, zero=i-1)
            for i in range(1, 18)]
        ir = flow(1, blocks, 1)
        view = check_control(ir, profile("kingston"))
        self.assertEqual([v["block"] for v in view if "block" in v], list(reversed(range(18))))
        self.assertEqual(view[1], dict(slot=0, one=[], zero=[]))
        # Each independent test joins immediately. No path expansion is needed.
        for i, b in enumerate(blocks[1:]):
            b.update(ops=[op("measure", 0, slot=i)], test=i)
        view = schedule(flow(1, blocks, 1))
        self.assertEqual(len(view), 35)
        self.assertEqual([b["slot"] for b in view if "slot" in b], list(reversed(range(17))))

    def test_retest_after_join_keeps_measurements_unconditional(self):
        def trace(nodes, outcomes):
            index = len(nodes)-1
            path = []
            while True:
                node = nodes[index]
                path.append(node.get("block", index))
                slot = node["test"]
                if slot == -1:
                    return path
                index = node["one" if slot == -2 or outcomes[slot] else "zero"]

        for rounds in (2, 17):
            blocks = [block([op("measure", 1, slot=rounds)], [rounds])]
            for gate in ("z", "x"):
                for slot in reversed(range(rounds)):
                    join = len(blocks)-1
                    blocks.append(block([op(gate, 1)], test=-2, one=join, zero=join))
                    ops = [] if gate == "z" else [op("h", 0), op("measure", 0, slot=slot)]
                    blocks.append(block(ops, test=slot, one=join+1, zero=join))
            ir = flow(2, blocks, 1)
            view = check_control(ir, profile("kingston"))
            graph = control_graph(ir)
            for pair in ((0, 0), (1, 0), (0, 1), (1, 1)):
                bits = pair * rounds
                self.assertEqual(trace(graph, bits), trace(blocks, bits))
            self.assertEqual(len(view), 4*rounds+1)
            self.assertEqual(view[-1], dict(block=0))
            for k in range(2*rounds):
                i = 4*rounds-2*k
                self.assertEqual(view[2*k], dict(block=i))
                self.assertEqual(view[2*k+1], dict(slot=k % rounds, one=[dict(block=i-1)], zero=[]))

    def test_adaptive_history(self):
        ir = load(ROOT / "examples/adaptive.llq")
        for device in ("kingston", "forte"):
            with self.assertRaises(RouteError):
                check_control(ir, profile(device))
        routed = route(ir, profile("h2"), [1, 2, 3, 0])
        out = routed["program"]["flow"]
        self.assertIsNone(check_control(out, profile("h2")))
        for draws in ([0.25]*3, [0.75]*3, [0.25, 0.75, 0.25, 0.75]):
            a, b = run(ir, draws), run(out, draws)
            self.assertEqual(a["bits"], b["bits"])
            self.assertEqual(a["measurements"], b["measurements"])
            self.assertEqual(len(b["measurements"]), len(draws))
