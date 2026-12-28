"""Decision-time optimization receipts and checked-IR stopping points."""
from copy import deepcopy
import json
import subprocess
from unittest.mock import patch

from llvqm import Debugger, load, run
from llvqm import control_opt, executable, optimization
from llvqm.control import ControlSession, ControlSource
from llvqm.core import CONTROL_PASSES, optimize, trace_steps, Error, block, digest, flow, instruction, optimize_level, replay
from llvqm.debug_info import read_info, sidecar
from test_control_ir import graph
from test_driver import EX, LINK, Project

LEVELS = EX/"levels.llq"
HIT = EX/"first-hit-v2.llq"
SHOT = ["--inputs", '{"want":true}', "--samples", ".75,.25"]


def read(file):
    return json.loads(file.read_bytes())


def lines(edit):
    return [p["line"] for p in edit["originals"]]


def path(row):
    """Position may change, operands, targets, callbacks and outcomes must agree."""
    return [{k: v for k, v in event.items() if k not in ("index", "instruction")}
            for event in row["events"] if event["kind"] != "gate" or event["name"] != "x"]


class ControlFlow(Project):
    def test_constant_quantum_branch(self):
        from test_control_export import compute
        from test_control_feedback import gate, measure
        p = graph(compute("sub", "x", 2, 3), compute("eq", "yes", "x", 0),
                  term=dict(op="jump", edge=dict(target=1, args=[dict(ref="yes")])))
        p.update(qubits=1, registers=[dict(name="out", width=1)])
        p["blocks"].extend([
            dict(id=1, params=[dict(name="flag", type="Bool")], ops=[],
                 term=dict(op="br", cond=dict(ref="flag"), one=dict(target=2, args=[]),
                           zero=dict(target=3, args=[]))),
            dict(id=2, params=[], ops=[gate("x", 0), measure("m")],
                 term=dict(op="return", bits=[dict(ref="m")])),
            dict(id=3, params=[], ops=[gate("h", 0), measure("unused")],
                 term=dict(op="jump", edge=dict(target=3, args=[])))])
        src = self.root/"feedback.llqir"
        src.write_text(json.dumps(p))
        self.cli("opt", src, "--passes", ",".join(CONTROL_PASSES), "--trace", "trace.json", "-o", "o.llqir")
        after, log = read(self.root/"o.llqir"), read(self.root/"trace.json")
        self.assertEqual(after, replay(p, log))
        self.assertEqual([b["id"] for b in after["blocks"]], [7, 1, 2])
        self.assertEqual(after["blocks"][1]["params"], [])
        self.assertEqual(control_opt.metrics(after)["gates"], 1)
        a, b = [run(ir, [.25], max_steps=20) for ir in [p, after]]
        self.assertEqual((a["bits"], a["draws"]), (b["bits"], b["draws"]))
        self.assertLess(b["steps"], a["steps"])
        log[0]["origins"][0][0][1] = 99
        with self.assertRaisesRegex(Error, "rewrite result mismatch"):
            replay(p, log)

    def test_invariant_and_live_measurements(self):
        from test_control_export import compute
        from llvqm.debug_info import SourceMap
        p = read(HIT.with_suffix(".llqir"))
        body = p["blocks"][1]
        body["ops"][:0] = [compute("not", "inv", "w"), compute("not", "back", "inv")]
        body["ops"][-1] = compute("eq", "hit", "bit", "back")
        body["ops"].extend([dict(op="barrier", wires=[0]), dict(op="reset", wire=0)])
        history = []
        info = SourceMap.start(p, {(1, 0): {"line": 20}})
        after, info = info.follow(p, trace_steps(p, CONTROL_PASSES), history)
        self.assertEqual(info.origins[0, 0][0]["line"], 20)
        self.assertEqual(after, replay(p, history))
        self.assertEqual(len(after["blocks"][0]["ops"]), 2)
        states = []
        for ir in (p, after):
            with ControlSession(ir, {"want": True}, samples=[.75, .25, .25, .75]) as s:
                result = s.advance(60)
                self.assertEqual((result["bits"], result["draws"]), ([False], 4))
                states.append((s.snapshot(), result["steps"]))
        self.assertEqual(states[0][0], states[1][0])
        self.assertEqual(states[0][1] - states[1][1], 2)

    def test_replan_rewritten_graph(self):
        from llvqm import export
        from test_control_export import compute, guarded_add
        safe = optimize(guarded_add(), CONTROL_PASSES)
        self.assertIn(b"uint[64]", export(safe, "qasm", input_bits=64))
        p = graph(compute("add", "sum", "x", 1), compute("eq", "b", "sum", 0),
                  term=dict(op="return", bits=[dict(ref="b")]))
        p["inputs"] = p["blocks"][0]["params"] = [dict(name="x", type="Nat")]
        p["registers"] = [dict(name="out", width=1)]
        with self.assertRaisesRegex(Error, "block 7, instruction 0.*uint"):
            export(optimize(p, CONTROL_PASSES), "qasm", input_bits=64)

    def test_swap_fail_and_diverge(self):
        from test_control_export import arithmetic, compute, swap
        self.assertEqual(run(optimize(swap(), CONTROL_PASSES))["bits"], [False, True])
        self.assertEqual(optimize(arithmetic(), CONTROL_PASSES)["blocks"][0]["ops"], [])
        for term, status in [(dict(op="fail", message="stop"), "failed"),
                             (dict(op="jump", edge=dict(target=7, args=[])), "running")]:
            p = graph(compute("add", "unused", 1, 2), term=term)
            for ir in [p, optimize(p, CONTROL_PASSES)]:
                result = run(ir, max_steps=10)
                self.assertEqual(result["status"], status)
                if status == "failed":
                    self.assertEqual(result["message"], "stop")
        with self.assertRaisesRegex(Error, "without host"):
            optimize({"format": "host"}, CONTROL_PASSES)


class Logical(Project):
    def test_folds_at_speed_and_size_levels(self):
        t = instruction("t", 0)
        pair = flow(1, [block([t, t])], 0)
        self.assertEqual(optimize_level(pair, 1), pair)
        qft = []
        for i in range(5):
            qft.append(instruction("h", i))
            qft.extend(instruction("cp", j, i, angles=[f"pi/{2**(j-i)}"]) for j in range(i+1, 5))
        inverse = [dict(g, angles=["-"+a for a in g["angles"]]) for g in reversed(qft)]
        identity = flow(5, [block(qft+inverse)], 0)
        for level in (2, 3, "s", "z"):
            self.assertEqual(optimize_level(pair, level)["blocks"][0]["ops"], [instruction("s", 0)])
            after, log = optimization.run(identity, level)
            self.assertEqual(after["blocks"][0]["ops"], [])
            self.assertEqual(replay(identity, log.trace), after)
        disabled = optimization.Options(overrides=(("fold-phase", False),))
        self.assertEqual(optimization.run(pair, 3, options=disabled)[0], pair)

    def test_save_then_bind_dyadic_operands(self):
        angle = instruction("p", 0, angles=["theta"])
        ir = flow(1, [block([instruction("h", 0), angle, angle, instruction("h", 0),
                             instruction("measure", 0)], [0])], 1, params=["theta"])
        ir["coefficients"].update(name="llvqm.dyadic/3", features=["phase", "cyclotomic", "half"],
                                  equations=[dict(vars=0, lhs=["h", "star"], rhs=["h"]),
                                             dict(vars=0, lhs=["2", "h", "*", "h", "*"], rhs=["1"])])
        self.assertEqual(optimize(ir), ir)
        self.assertEqual(list(trace_steps(ir, None))[-1][0], ir)
        source = self.root/"dyadic.llqir"
        source.write_text(json.dumps(ir))
        for flags in ([], ["-O3"], ["-ffold-phase"]):
            report = self.cli("opt", source, *flags, "-fopt-info-missed", "-o", "out.llqir")
            self.assertIn("Bind all dyadic angles first", report.stderr)
            self.assertEqual(read(self.root/"out.llqir"), ir)
            self.cli("run", "out.llqir", "--bind", "theta=pi/8", "--samples", ".5", error="dyadic stage 3")
        self.cli("opt", source, "--passes", "fold-phase", error="Bind all dyadic angles")
        self.cli("opt", source, "--bind", "theta=pi/4", "-o", "bound.llqir")
        self.assertEqual([o["name"] for o in read(self.root/"bound.llqir")["blocks"][0]["ops"]],
                         ["h", "s", "h", "measure"])

    def test_size_and_replay(self):
        results = []
        for flags, size in [([], 9), (["-Os"], 6), (["-Oz"], 4)]:
            out = self.root/"program.llqir"
            p = self.cli("-S", LEVELS, *flags, "-save-temps", "-o", out)
            self.assertEqual(p.stderr, "")
            self.assertFalse(sidecar(out).exists())
            folder = self.root/"program.llqir.temps"
            before, after = read(folder/"bound.llqir"), read(out)
            self.assertEqual((folder/"optimized.llqir").read_bytes(), out.read_bytes())
            results.append([run(after, [s])["bits"] for s in (.25, .75)])
            trace = read(folder/"opt-trace.json")
            log = read(folder/"opt-info.json")
            self.assertEqual(log["before"], dict(gates=7, depth=4, staticInstructions=9))
            self.assertEqual(log["after"]["staticInstructions"], size)
            self.assertEqual(sum(1+len(b["ops"]) for b in after["blocks"]), size)
            self.assertEqual(json.loads(self.cli("inspect", out).stdout)["staticInstructions"], size)
            self.assertEqual(replay(before, trace), after)
            for edit in log["decisions"]:
                self.assertTrue(edit["reason"])
                if edit["outcome"] == "applied":
                    stage = trace[edit["step"]]
                    self.assertEqual([edit["input"], edit["output"]], [stage["before"], stage["after"]])
                    self.assertIn(edit["pass"], stage["pass"])
                else:
                    self.assertEqual(edit["before"], edit["after"])
            if size == 9:
                self.assertFalse(trace or log["decisions"])
        self.assertEqual(results, [results[0]]*3)
        self.assertEqual(len(set(map(tuple, results[0]))), 2)
        applied = [e for e in log["decisions"] if e["outcome"] == "applied"]
        self.assertEqual([(e["pass"], lines(e)) for e in applied if e["pass"] != "group-wires"],
                         [("x", [11, 12]), ("merge-rz", [13, 14]), ("cx", [8, 10])])
        self.assertEqual([(e["before"]["gates"], e["after"]["gates"]) for e in applied
                          if e["pass"] != "group-wires"], [(7, 5), (5, 4), (4, 2)])

    def test_diagnostics_and_barrier(self):
        p = self.cli("-S", "-O2", "-fopt-info", "-fdiagnostics-format=sarif-stderr", LEVELS, "-o", "-")
        edits = json.loads(p.stderr)["runs"][0]["results"]
        self.assertEqual([e["ruleId"] for e in edits], ["llvqm.opt.applied"]*2)
        for row, name, line in zip(edits, ("x", "merge-rz"), (11, 13), strict=True):
            self.assertEqual(row["properties"]["pass"], name)
            self.assertEqual(row["properties"]["stage"], "optimize")
            self.assertEqual(row["locations"][0]["physicalLocation"]["region"]["startLine"], line)
            self.assertEqual(row["relatedLocations"][0]["physicalLocation"]["region"]["startLine"], line+1)
            self.assertIn("depth", row["message"]["text"])
        self.assertEqual(executable.static_size(json.loads(p.stdout)), 6)
        src = self.root/"Fence.llq"
        src.write_text(LEVELS.read_text().replace("  gate .x b\n", "  gate .x b\n  barrier [b]\n", 1))
        p = self.cli("-S", "-Os", "-fopt-info-missed", "-save-temps", src)
        self.assertIn("missed x", p.stderr)
        self.assertIn("Cannot cross barrier", p.stderr)
        self.assertNotIn("applied", p.stderr)
        folder = self.root/"Fence.llqir.temps"
        report = read(folder/"opt-info.json")
        missed, = [e for e in report["decisions"] if e["outcome"] == "missed"]
        self.assertEqual(lines(missed), [11, 12, 13])
        self.assertEqual(missed["input"], digest(read(folder/"bound.llqir")))
        self.assertEqual(missed["before"], missed["after"])
        selected = replay(read(folder/"bound.llqir"), read(folder/"opt-trace.json"))
        self.assertEqual(selected, read(self.root/"Fence.llqir"))
        self.assertEqual([op["name"] for op in selected["blocks"][0]["ops"][3:6]], ["x", "barrier", "x"])

    def test_debug_preserves_checked_instructions(self):
        out = self.root/"stop.llqir"
        p = self.cli("-g", "-S", "-Og", "-fx", "-fmerge-rz", "-fgroup-wires", LEVELS, "-o", out)
        self.assertIn("-Og preserves", p.stderr)
        for name in ("x", "merge-rz", "group-wires"):
            self.assertIn("missed "+name, p.stderr)
        self.assertEqual(read(out), load(LEVELS))
        self.assertEqual(read_info(out)["changes"], [])
        debug = Debugger(out, [.25])
        for line, cursor in enumerate(range(3, 7), 11):
            debug.until(line=line)
            self.assertEqual(debug.cursor, cursor)
        self.cli("-g", "-S", "-O2", LEVELS, "-o", out)
        info = read_info(out)
        self.assertEqual([(e["rule"], lines(e)) for e in info["changes"]], [("x", [11, 12]), ("merge-rz", [13, 14])])
        rz = next(e for e in info["locations"] if e["instruction"] == 3)
        self.assertEqual([p["line"] for p in rz["origins"]], [13, 14])
        self.cli("-g", "-S", "-Og", EX/"bell.llq", "-o", out)
        debug = Debugger(out, [.25, .25])
        for cursor in (2, 3):
            debug.until("measure", line=8)
            self.assertEqual(debug.cursor, cursor)

    def test_flag_precedence(self):
        self.cli("-c", LEVELS)
        original = (self.root/"levels.oq").read_bytes()
        self.cli("-c", "-Oz", "-fno-x", LEVELS)
        self.assertEqual(original, (self.root/"levels.oq").read_bytes())
        for args, size in [(["-Oz", "-O0"], 9), (["-Os", "-O"], 7), (["-Og", "-Os"], 6),
                           (["-fno-cancel-x", "-Os"], 8), (["-Oz", "-fno-group-wires"], 6),
                           (["-fno-x", "-Os", "-fx"], 6), (["-fmerge-rz", "-O0"], 8),
                           (["--passes", "x,merge-rz"], 6)]:
            with self.subTest(args=args):
                p = self.cli("-S", *args, "levels.oq", "-o", "-")
                self.assertEqual(executable.static_size(json.loads(p.stdout)), size)
        for option in ("-O0", "-Og", "-O", "-fno-cancel-x", "-fgroup-wires"):
            self.cli("-S", option, "--passes", "x", "levels.oq", error="choose either")
        self.cli("levels.oq", "--passes", "x", "-Oz", tool=LINK, error="choose either")
        self.cli("run", "levels.oq", "--passes", "x", error="unrecognized arguments")
        shot = self.cli("run", "levels.oq", "-O0", "-fx", "-fopt-info", "--samples", ".25")
        self.assertEqual(shot.stdout, "1\n")
        self.assertIn("applied x", shot.stderr)

    def test_size_tie_keeps_the_incumbent(self):
        ir = flow(2, [block([instruction("x", 0), instruction("h", 1), instruction("y", 0)])], 0)
        a = optimize_level(ir, "s")
        b, log = optimization.run(ir, "z")
        self.assertEqual(a, b)
        self.assertNotIn("group-wires", [r["pass"] for r in log.trace])
        decision, = [r for r in log.decisions if r["pass"] == "group-wires"]
        self.assertEqual(decision["outcome"], "missed")
        self.assertEqual(decision["candidate"]["staticInstructions"], decision["before"]["staticInstructions"])
        self.assertEqual([p["instruction"] for p in decision["originals"]], [2, 1])

    def test_bound_control_replays_and_keeps_original_diagnostics(self):
        rz = dict(op="gate", name="rz", wires=[0], angles=["theta/2"])
        ir = dict(graph(rz, rz), qubits=1, params=["theta"])
        ir["coefficients"].update(name="llvqm.dyadic/3", features=["phase", "cyclotomic", "half"],
                                  equations=[dict(vars=0, lhs=["h", "star"], rhs=["h"]),
                                             dict(vars=0, lhs=["2", "h", "*", "h", "*"], rhs=["1"])])
        source = self.root/"angles.llqir"
        source.write_text(json.dumps(ir))
        args = ["-S", "--stage", "optimized", "-Oz", source, "-o", "out.llqir"]
        p = self.cli(*args, "-fopt-info-missed")
        self.assertIn("Bind all dyadic angles first", p.stderr)
        original = read(self.root/"out.llqir")
        self.assertEqual(original, ir)
        p = self.cli(*args, "--bind", "theta=pi/2", error="unsupported angle")
        self.assertIn("block 7, instruction 0", p.stderr)
        self.assertEqual(read(self.root/"out.llqir"), ir)
        self.cli("opt", source, "-Oz", "--trace", "steps.json", "--bind", "theta=pi", "-o", "out.llqir")
        after = read(self.root/"out.llqir")
        self.assertEqual(after, replay(ir, read(self.root/"steps.json")))
        self.assertEqual(after["blocks"][0]["ops"], [dict(rz, angles=["pi"])])
        self.assertEqual(after["params"], [])

    def test_classical_sizes(self):
        self.cli("-S", EX/"parity.llc", "-o", "constant.llcir")
        for file, count in [("constant.llcir", 1), (EX/"parity-v2.llcir", 7), (HIT.with_suffix(".llqir"), 7)]:
            report = json.loads(self.cli("inspect", file, "-Oz").stdout)
            self.assertEqual(report["staticInstructions"], count)

    def test_control_boundaries_and_replay(self):
        # Keep a real cycle, select a sparse exit label, and add the levels
        # fixture to the body. Only gate lists may be rewritten.
        ir = read(HIT.with_suffix(".llqir"))
        ir["qubits"] = 3
        _, body, end = ir["blocks"]
        end["id"] = body["term"]["one"]["target"] = 19
        gates = load(LEVELS)["blocks"][0]["ops"][:-1]
        body["ops"][:0] = [dict(op="gate", name=g["name"], wires=g["wires"], angles=g["angles"]) for g in gates]
        src = self.root/"loop.llqir"
        src.write_text(json.dumps(ir))
        expected = json.loads(self.cli("run", src, *SHOT, "--trace-limit", "40").stdout)
        for flag, count in [("-Og", 14), ("-Os", 11), ("-Oz", 9)]:
            out = self.root/"new.llqir"
            self.cli("opt", src, flag, "--trace", "trace.json", "-o", out)
            selected = read(out)
            self.assertEqual(selected, replay(ir, read(self.root/"trace.json")))
            self.assertEqual(selected, json.loads(self.cli("replay", src, "--trace", "trace.json").stdout))
            summary = json.loads(self.cli("inspect", src, flag).stdout)
            self.assertEqual(summary["staticInstructions"], count)
            self.assertIsNone(summary["path_depth_bound"])
            self.assertIsNone(summary["path_multi_qubit_max"])
            self.assertEqual([b["id"] for b in selected["blocks"]], [0, 1, 19])
            self.assertEqual([b["term"] for b in selected["blocks"]], [b["term"] for b in ir["blocks"]])
            row = json.loads(self.cli("run", src, flag, *SHOT, "--trace-limit", "40").stdout)
            self.assertEqual(row, json.loads(self.cli("run", out, *SHOT, "--trace-limit", "40").stdout))
            self.assertEqual((row["bits"], row["draws"]), (expected["bits"], 2))
            self.assertEqual([e["bit"] for e in row["events"] if e["kind"] == "branch"], [False, True])
            if flag == "-Og":
                self.assertEqual(row, expected)
                self.assertEqual(selected, ir)
            else:
                edits = control_opt.gate_edits(ir, selected)
                self.assertEqual([(e["block"], e["offset"]) for e in edits], [(1, 0)])
        p = self.cli("-S", "--stage", "optimized", "-Oz", "-save-temps", "-fopt-info", src, "-o", "final.llqir")
        self.assertIn("cyclic control flow", p.stderr)
        self.assertEqual((self.root/"final.llqir.temps/optimized.llqir").read_bytes(), out.read_bytes())
        self.assertEqual(read(self.root/"final.llqir.temps/opt-info.json")["after"],
                         dict(gates=3, depth=None, staticInstructions=9))
        damaged = deepcopy(selected)
        damaged["blocks"][1]["term"]["one"]["target"] = 1
        with self.assertRaisesRegex(Error, "unexpected block change"):
            control_opt.gate_edits(ir, damaged)

    def test_non_gate_fences(self):
        ir = read(HIT.with_suffix(".llqir"))
        ops = ir["blocks"][1]["ops"]
        x = dict(op="gate", name="x", wires=[0], angles=[])
        ops[:] = [x, ops[1], x, dict(op="reset", wire=0), x, ops[2], x, ops[3], x]
        after, log = optimization.run(ir, "z")
        self.assertEqual(after, ir)
        reasons = [r["reason"] for r in log.decisions if r["pass"] == "x"]
        self.assertEqual(len(reasons), 4)
        for kind, why in zip(["measure", "reset", "not", "eq"], reasons, strict=True):
            self.assertIn(kind, why)

    def test_host_cannot_be_replaced_or_crossed(self):
        body = HIT.read_text().replace("control def", "def flipLoopBit (b : Bool) := !b\ncontrol def")
        body = body.replace("    odd := !odd", "    gate .x q\n    let other ← host flipLoopBit odd\n"
                                              "    gate .x q\n    odd := other")
        source = ControlSource(body, "Stop.llq", [], False)
        layout = source.inspect(build=True)["layout"]
        after, log = optimization.run(layout, "z")
        self.assertEqual(after, layout)
        self.assertTrue(any("Cannot cross host" in r["reason"] for r in log.decisions))
        gate = layout["blocks"][1]["ops"][2]
        for pos, replacement, why in [(0, [], "stale gate edit"), (3, [], "expected a gate"),
                                      (2, [dict(op="reset", wire=0)], "only gates may replace")]:
            invalid = [dict(block=1, offset=pos, original=[gate], replacement=replacement)]
            chosen = source.optimized(lambda _info, ir: ir)
            with patch.object(control_opt, "gate_edits", return_value=invalid), self.assertRaisesRegex(Error, why):
                with ControlSession(chosen, {"want": True}, samples=[.25]):
                    self.fail("invalid edits must fail during preparation")

    def test_host_initializes_once_per_invocation(self):
        (self.root/"InitCheck.lean").write_text(
            'def negateOne (b : Bool) := !b\ninitialize IO.FS.withFile "counts" .append fun h => h.putStr "I"\n')
        (self.root/"Once.llq").write_text("""llq 2
import InitCheck
control def once (b : Bool) : Bool := do
  let r ← host negateOne b
  return r
#run once true
""")
        self.cli("-c", "InitCheck.lean", "Once.llq")
        for flags in ([], ["-Og"], ["-Oz"]):
            (self.root/"counts").write_text("")
            self.assertEqual(self.cli("run", "Once.oq", "-I.", *flags).stdout, "0\n")
            self.assertEqual((self.root/"counts").read_text(), "I")

    def test_portable_stops(self):
        out = self.root/"stop.llqir"
        self.cli("-S", "-g", "-Og", "-save-temps", HIT, "-o", out)
        self.assertEqual(read(out), read(self.root/"stop.llqir.temps/checked.llqir"))
        for line, cursor, kind in [(7, 6, "gate"), (8, 7, "measure")]:
            args = ["debug", out, *SHOT, "--line", str(line), "--occurrence", "2", "--json"]
            record = json.loads(self.cli(*args).stdout)
            self.assertEqual((record["cursor"], record["event"]["kind"]), (cursor, kind))
            self.assertEqual(record["state"]["draws"], 1)
            self.assertEqual(record["event"]["source"]["line"], line)
            self.assertEqual(json.loads(self.cli(*args, "--back", "1").stdout)["cursor"], cursor-1)
            self.cli(*args, "--max-steps", "5", error="breakpoint not reached")


class Native(Project):
    def test_host_recording_uses_realized_angles(self):
        (self.root/"Turn.llq").write_text("""llq 2
def same (b : Bool) : Bool := b
control def turn : Bool := do
  let q ← qubit
  applyGate .ry [q] ["pi/2"]
  applyGate .rz [q] ["-0.25"]
  let b ← measure q
  let r ← host same b
  return r
#run turn
""")
        app, events = self.root/"turn", self.root/"events.jsonl"
        self.cli("-g", "Turn.llq", "-o", app)
        raw = self.cli("--samples", ".25", "--trace-limit", "10", "--json", tool=app).stdout
        events.write_text(raw)
        args = ["debug", app, "--events", events, "--break", "host", "--json"]
        self.assertEqual(json.loads(self.cli(*args).stdout)["event"]["name"], "same")
        wrong = json.loads(raw)
        wrong["events"][0]["angles"] = ["0e-0"]
        events.write_text(json.dumps(wrong))
        self.cli(*args, error="recorded event disagrees")

    def test_host_loop_and_resumption(self):
        host = EX/"qlink/host"
        src = (host/"Hit.llq").read_text().replace("    gate .h q", "    gate .x q\n    gate .x q\n    gate .h q")
        (self.root/"Trial.llq").write_text(src)
        self.cli("-c", "-g", "-Oz", "Trial.llq", host/"Decide.lean")
        args = [*SHOT, "--trace-limit", "16"]
        expected = json.loads(self.cli("run", "Trial.llq", "-I.", *args).stdout)
        self.assertEqual(expected["steps"], 16)
        for flag, count in [("-Og", 9), ("-Oz", 7)]:
            app = self.root/"app"
            self.cli(flag, "-g", "-save-temps", "Trial.oq", "Decide.oq", "-o", app, tool=LINK)
            index = executable.read_index(app)
            self.assertEqual(index["staticInstructions"], count)
            self.assertEqual(index["optimization"]["level"], flag)
            folder = self.root/"app.temps"
            before, selected = read(folder/"checked.host.json"), read(folder/"optimized.host.json")
            self.assertEqual(replay(before, read(folder/"opt-trace.json")), selected)
            self.assertEqual(read_info(app)["ir"], selected)
            self.assertFalse(list(folder.glob("*.llqir")))
            live = json.loads(self.cli("run", flag, "Trial.llq", "-I.", *args).stdout)
            p = subprocess.run([app, *args, "--session"], cwd=self.root, text=True,
                               input="1\n"*live["steps"], capture_output=True, check=True, timeout=60)
            observations = [json.loads(line) for line in p.stdout.splitlines()]
            self.assertEqual(len(observations), live["steps"])
            for i, row in enumerate(observations, 1):
                self.assertEqual(row["steps"], i)
                self.assertEqual(row["events"], live["events"][:i])
            self.assertEqual(observations[-1], live)
            self.assertEqual((live["bits"], live["draws"]), ([False], 2))
            self.assertEqual(path(live), path(expected))
            if flag == "-Og":
                self.assertEqual(live, expected)
                self.assertEqual(selected, before)
            else:
                self.assertEqual(live["steps"], 12)
                self.assertEqual(lines(read_info(app)["changes"][0]), [8, 9])
            events = self.root/"events.jsonl"
            events.write_text(p.stdout)
            app.chmod(0o600)  # The debugger must not invoke even our trusted program.
            self.cli("debug", app, error="--events")
            debug = ["debug", app, "--events", events, "--break", "host", "--occurrence", "2", "--json"]
            record = json.loads(self.cli(*debug).stdout)
            self.assertEqual(record["event"]["name"], "decideHit")
            self.assertEqual(record["event"]["source"]["line"], 13)
            self.assertEqual(record["cursor"], live["steps"]-3)
            live["events"][0]["next"] = 42
            events.write_text(json.dumps(live))
            self.cli(*debug, error="recorded control edge mismatch")
            doc = read(sidecar(app))
            host_op, = [op for b in doc["ir"]["blocks"] for op in b["ops"] if op["op"] == "host"]
            host_op["out"] = "unknown"
            doc["hash"] = digest(doc["ir"])
            del doc["checksum"]
            doc["checksum"] = digest(doc)
            sidecar(app).write_text(json.dumps(doc))
            self.cli(*debug, error="host layout mismatch")
