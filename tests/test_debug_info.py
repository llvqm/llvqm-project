"""End-to-end source positions for optimized files and linked circuits."""
import json

from llvqm import Debugger, load
from llvqm.core import ROOT
from llvqm.debug_info import sidecar
from test_driver import EX, LINK, Project


class DebugInfo(Project):
    def test_replay_retires_previous_debug_map(self):
        path = self.root/"out.llqir"
        source = EX/"levels.llq"
        self.cli("-S", "-g", source, "-o", path)
        self.assertTrue(sidecar(path).is_file())
        self.cli("opt", source, "-O2", "--trace", "trace.json", "-o", "expected.llqir")
        self.cli("replay", source, "--trace", "trace.json", "-o", path)
        self.assertEqual(load(path), load(self.root/"expected.llqir"))
        self.assertFalse(sidecar(path).exists())

    def test_unrelated_debug_file_preserves_all_outputs(self):
        out = self.root/"levels.llqir"
        out.write_bytes(b"old output")
        sidecar(out).write_text('{"other": 1}')
        for args in (["-S", EX/"bell.llq", EX/"levels.llq"],
                     ["opt", EX/"bell.llq", "-o", out],
                     [EX/"bell.llq", "-o", "app"]):
            sidecar(self.root/"app").write_bytes(b"other")
            self.cli(*args, "-g", error="unrelated debug file")
            self.assertFalse((self.root/"bell.llqir").exists())
            self.assertFalse((self.root/"app").exists())
            self.assertEqual(out.read_bytes(), b"old output")
            self.assertEqual(sidecar(out).read_text(), '{"other": 1}')
            self.assertEqual(sidecar(self.root/"app").read_bytes(), b"other")

    def test_reordered_fused_and_removed(self):
        path = self.root/"build/small.llqir"
        source = self.root/"original.llq"
        source.write_bytes((EX/"levels.llq").read_bytes())
        p = self.cli("-g", "-v", "-S", "-O3", "original.llq", "-o", "build/small.llqir",
                     "-MD", "-save-temps")
        self.assertIn("write build/small.llqir.debug.json", p.stderr)
        self.assertEqual(path.with_suffix(".d").read_text(), "build/small.llqir: original.llq\n")
        self.assertEqual(path.read_bytes(), (self.root/"build/small.llqir.temps/optimized.llqir").read_bytes())
        self.assertEqual(path.read_text(), self.cli("-S", "-O3", source, "-o", "-").stdout)
        source.unlink()
        record = json.loads(self.cli("debug", path, "--samples", ".25", "--file", "original.llq",
                                     "--line", "14", "--json").stdout)
        events = record["events"]
        self.assertEqual([e.get("name", e["kind"]) for e in events], ["h", "rz", "measure", "return"])
        self.assertEqual(events[0]["source"]["line"], 9)
        self.assertEqual(events[0]["source"]["origins"][0]["instruction"], 1)
        self.assertEqual(record["cursor"], 1)
        origins = events[1]["source"]["origins"]
        self.assertEqual([(p["line"], p["column"]) for p in origins], [(13, 3), (14, 3)])
        self.assertEqual(events[2]["source"]["line"], 15)
        edits = record["input"]["changes"]
        self.assertIn("group-wires", [e["rule"] for e in edits])
        self.assertEqual([[p["line"] for p in e["originals"]] for e in edits if e["rule"] in ("cx", "x")],
                         [[11, 12], [8, 10]])
        self.cli("debug", path, "--line", "10", error="removed an operation on line 10 (cx)")
        self.cli("debug", path, "--file", "other.llq", "--line", "14", error="no matching breakpoint")
        path.unlink()
        sidecar(path).unlink()
        self.assertEqual(Debugger.replay(record).current["event"], events[1])

    def test_bound_stages_and_custom_pipeline(self):
        self.cli("-S", "--stage", "checked", "--stage", "bound", "--stage", "llqir",
                 "--stage", "lowered", "--stage", "qir", "-O2", "-g", EX/"rotations.llq", "--bind", "theta=pi")
        for suffix in ("checked.llqir", "bound.llqir", "llqir", "lowered.llqir", "qir"):
            path = self.root/("rotations." + suffix)
            args = {"bindings": {"theta": "pi"}} if suffix == "checked.llqir" else {}
            session = Debugger(path, [.25], **args)
            step = session.until("gate", line=7)["event"]
            self.assertEqual(step["instruction"], 2 if suffix in ("checked.llqir", "bound.llqir") else 1)
            self.assertEqual(step["name"], "rz")
        self.cli("opt", "-g", "rotations.bound.llqir", "--passes", "merge-rz", "-o", "alt.llqir",
                 "--trace", "trace.json")
        self.assertEqual(load(self.root/"alt.llqir"), load(self.root/"rotations.llqir"))
        self.assertEqual(len(Debugger(self.root/"alt.llqir").until(line=7)["event"]["source"]["origins"]), 2)

    def test_adaptive_and_multi_input(self):
        src = EX/"qlink"
        self.cli("-g", "-O3", "-S", src/"Bell.llq", EX/"adaptive.llq", src/"Prepare.llq")
        self.assertFalse(sidecar(self.root/"Prepare.llqir").exists())
        session = Debugger(self.root/"Bell.llqir", [.25, .75])
        self.assertEqual(session.current["event"]["source"]["file"], str(src/"Prepare.llq"))
        self.assertEqual(session.until("measure")["event"]["source"]["file"], str(src/"Bell.llq"))
        adaptive = Debugger(self.root/"adaptive.llqir", [.25, .75, .25, .75])
        edge = adaptive.until("branch", line=11)["event"]
        self.assertEqual(edge["source"]["origin"], "measurement")
        self.assertEqual(adaptive.until("measure", line=14)["event"]["source"]["wireName"], "c")

    def test_library_and_missing_coordinates(self):
        self.cli("-c", "-g", EX/"levels.llq")
        self.assertFalse(sidecar(self.root/"levels.oq").exists())
        self.cli("rcs", "libdemo.aq", "levels.oq", tool=ROOT/"bin/qar")
        (self.root/"levels.oq").unlink()
        (self.root/"Use.llq").write_text("llq 1\nimport levels\n#run levels\n")
        self.cli("-g", "-S", "-O3", "Use.llq", "-L.", "-ldemo")
        session = Debugger(self.root/"Use.llqir")
        self.assertEqual(session.current["event"]["source"]["file"], str(EX/"levels.llq"))
        self.cli("-c", EX/"levels.llq")
        self.cli("-g", "-S", "levels.oq", "--entry", "levels")
        self.assertNotIn("source", Debugger(self.root/"levels.llqir").current["event"])

    def test_dry_run_collisions_and_stale_files(self):
        args = ["-S", "-g", EX/"bell.llq", "-o", "b.llqir"]
        self.assertIn("write b.llqir.debug.json", self.cli("-###", *args).stderr)
        self.cli("-S", "-g", EX/"bell.llq", "-o", "-", error="named output")
        self.cli(*args, "-MD", "-MF", "b.llqir.debug.json", error="overwrite")
        self.assertFalse(list(self.root.iterdir()))
        path = self.root/"b.llqir"
        self.cli(*args, "-g0")
        self.assertFalse(sidecar(path).exists())
        self.cli("-g0", *args)
        self.cli(*args, "-g0")
        self.assertFalse(sidecar(path).exists())
        self.cli(*args)
        artifact = path.read_bytes()
        info = sidecar(path).read_bytes()
        self.cli("-S", "-g", EX/"levels.llq", "-Werror=inverse-pair", "-o", path, error="inverse-pair")
        self.assertEqual(path.read_bytes(), artifact)
        self.assertEqual(sidecar(path).read_bytes(), info)
        path.write_bytes(artifact + b" ")
        self.cli("debug", path, error="artifact mismatch")
        self.cli("-S", "-g", "--stage", "checked", path, error="artifact mismatch")
        path.write_bytes(artifact)
        sidecar(path).write_bytes(info.replace(b"bell.llq", b"fake.llq"))
        self.cli("debug", path, error="checksum mismatch")

    def test_partial_positions_and_zero_rotation(self):
        (self.root/"First.llq").write_text(
            'llq 1\ndef first (q : Qubit) : Circuit Unit := applyGate .rz [q] ["pi/4"]\n')
        self.cli("-c", "First.llq")
        (self.root/"Use.llq").write_text("""llq 1
import First
def demo : Circuit Bool := do
  let a ← qubit
  let b ← qubit
  first a
  applyGate .rz [a] ["pi/4"]
  applyGate .rz [b] ["pi/2"]
  applyGate .rz [b] ["-pi/2"]
  measure a
#run demo
""")
        self.cli("-I.", "-S", "-O2", "-g", "Use.llq")
        session = Debugger(self.root/"Use.llqir")
        self.assertEqual(session.current["event"]["source"]["line"], 7)
        edits = session.record()["input"]["changes"]
        self.assertEqual([[p["line"] for p in e["originals"]] for e in edits if e.get("zero")], [[8, 9]])
        # A file and a line must belong to the same contributor.
        self.cli("-S", "-g", "-O3", "Use.llq", "First.llq")
        session = Debugger(self.root/"Use.llqir")
        for file, line in (("First.llq", 2), ("Use.llq", 7)):
            stop = session.until(file=file, line=line, include_current=True)
            self.assertEqual(stop["event"]["index"], 0)
        with self.assertRaisesRegex(ValueError, "no matching breakpoint"):
            session.until(file="Use.llq", line=2, include_current=True)


class Native(Project):
    def test_direct_and_ir_roundtrip(self):
        args = ["-g", "-O3", "-o", "app"]
        self.cli(*args, EX/"levels.llq")
        direct = self.cli("debug", "app", "--line", "14", "--samples", ".25").stdout
        for line in (13, 14):
            self.assertIn(f"levels.llq:{line}:3", direct)
        self.assertEqual(self.cli("--samples", ".25", tool="./app").stdout, "1\n")
        self.cli("-g", "-S", "-O2", EX/"levels.llq")
        self.cli(*args, "levels.llqir", "-MD")
        self.assertEqual((self.root/"app.d").read_text(), "app: levels.llqir levels.llqir.debug.json\n")
        self.assertEqual(self.cli("debug", "app", "--line", "13", "--samples", ".25").stdout, direct)
        (self.root/"app").write_bytes(b"changed")
        self.cli("debug", "app", error="artifact mismatch")
        sidecar(self.root/"app").unlink()
        self.cli("debug", "app", error="rebuild with -g")

    def test_staged_link(self):
        src = EX/"qlink"
        self.cli("-c", "-g", src/"Prepare.llq", src/"Read.llq")
        self.cli("-g", "-O3", "Read.oq", "Prepare.oq", "--stage", "prep", "--entry", "outputPair", tool=LINK)
        session = Debugger(self.root/"a.out", [.25, .75])
        self.assertEqual(session.current["event"]["source"]["file"], str(src/"Prepare.llq"))
        stop = session.until("measure", file=src/"Read.llq", line=8)["event"]
        self.assertEqual((stop["instruction"], stop["source"]["origins"][0]["part"]), (4, 1))
        self.assertEqual(session.result["bits"], [True, True])
        self.assertEqual(self.cli("--samples", ".25,.75", tool="./a.out").stdout, "11\n")

    def test_host_snapshots(self):
        self.cli("-S", "-g", "-O3", "--stage", "all", EX/"levels.llq")
        for suffix in ("ll", "bc", "s"):
            session = Debugger(self.root/("levels." + suffix), [.25])
            self.assertEqual(session.until(line=14)["event"]["name"], "rz")
            self.assertEqual(session.result["bits"], [True])
