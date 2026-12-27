"""Rebuild from independent source trees and use the outputs after relocation."""
import json
import shutil

from llvqm import Error
from llvqm.core import ROOT, digest
from llvqm.debug_info import read_info, sidecar
from llvqm.objects import Object
from test_driver import EX, Project


class Reproducible(Project):
    def trees(self, *sources):
        first, second = (self.root/name for name in ("one", "二 longer path"))
        for path in (first, second):
            src = path/"source files"
            src.mkdir(parents=True)
            for source in sources:
                shutil.copyfile(source, src/source.name)
        return first, second

    def compare(self, first, second):
        def outputs(root):
            return {p.relative_to(root) for p in root.rglob("*") if p.is_file()}
        self.assertEqual(outputs(first), outputs(second))
        for name in outputs(first):
            with self.subTest(name=name):
                data = (first/name).read_bytes()
                self.assertTrue(data == (second/name).read_bytes(), f"bytes differ for {name}")
                self.assertNotIn(bytes(first), data)

    def test_objects_archive_and_generated_c(self):
        sources = [EX/"levels.llq", EX/"device/feedback.llq", EX/"qlink/host/Hit.llq",
                   EX/"qlink/host/Decide.lean"]
        trees = self.trees(*sources)
        for tree in trees:
            self.root = tree
            src = tree
            if tree == trees[0]:
                src = tree.parent/"directory alias"
                src.symlink_to(tree, target_is_directory=True)
            self.cli("-g", "-save-temps", "-c", *(src/"source files"/p.name for p in sources))
            for path in sources:
                obj = Object.read(self.root/path.with_suffix(".oq").name)
                self.assertEqual(obj.debug_file, f"source files/{path.name}")
                c = self.root/f"{path.stem}.oq.temps/sources/{path.stem}.c"
                self.assertEqual(obj.c, c.read_bytes())
            self.cli("rcs", "libhelpers.aq", "Decide.oq", tool=ROOT/"bin/qar")
            for stem in ("levels", "feedback"):
                self.cli("-S", "-O3", "-g", stem+".oq")
        self.compare(*trees)
        # Only the original consumer and the packed implementation are moved.
        self.root = trees[0].parent/"distribution"
        self.root.mkdir()
        for name in ("Hit.oq", "libhelpers.aq"):
            shutil.copyfile(trees[0]/name, self.root/name)
        self.cli("--check-abi", "Hit.oq", "-lhelpers")
        shot = self.cli("run", "Hit.oq", "-lhelpers", "--samples", ".75,.25", "--inputs", '{"want":true}')
        self.assertEqual(shot.stdout, "0\n")

    def test_direct_builds_keep_relative_paths_and_stops(self):
        trees = self.trees(EX/"levels.llq", EX/"device/feedback.llq")
        for tree in trees:
            self.root = tree
            src = self.root/"source files"
            result = self.cli("-S", "-g", "-O3", "-save-temps", "-fopt-info",
                              src/"levels.llq", src/"feedback.llq")
            # Immediate diagnostics still use the path supplied by the caller.
            self.assertIn(f"{src}/levels.llq:", result.stderr)
            changes = json.loads((self.root/"levels.llqir.temps/opt-info.json").read_bytes())
            self.assertTrue(changes["decisions"])
            for change in changes["decisions"]:
                for p in change["originals"]:
                    self.assertEqual(p["file"], "source files/levels.llq")
        self.compare(*trees)
        self.root = trees[0].parent/"relocated"
        self.root.mkdir()
        alias = self.root.parent/"moved alias"
        alias.symlink_to(self.root, target_is_directory=True)
        for stem, line, sample in (("levels", 14, ".25"), ("feedback", 7, ".25,.25")):
            ir = trees[0]/(stem+".llqir")
            for path in [ir, sidecar(ir)]:
                shutil.copyfile(path, self.root/path.name)
            source = "source files/"+stem+".llq"
            for name in (source, self.root/source, alias/source):
                data = json.loads(self.cli("debug", ir.name, "--samples", sample, "--file", name,
                                           "--line", str(line), "--json").stdout)
                event = data["event"] if "event" in data else data["events"][data["cursor"]]
                self.assertIn((source, line, 3), [(p["file"], p["line"], p["column"])
                                                  for p in event["source"]["origins"]])

    def test_separate_source_root_disambiguates_same_basename(self):
        src = self.root/"external sources"
        self.root = self.root/"build"
        self.root.mkdir()
        names = ["A/Gates.llq", "B/Gates.llq"]
        for name in names:
            (src/name).parent.mkdir(parents=True)
            (src/name).write_text(
                f"llq 1\ndef op{name[0]} (q : Qubit) : Circuit Unit := do\n  gate .x q\n")
        (src/"Main.llq").write_text("""llq 1
import A.Gates
import B.Gates

def program : Circuit Bool := do
  let q ← qubit
  opA q
  opB q
  measure q

#run program
""")
        result = self.cli("-S", "-g", "-save-temps", "-O1", "-fopt-info", "--root", src,
                          src/"Main.llq", *(src/name for name in names))
        folder = self.root/"Main.llqir.temps"
        for name in names:
            self.assertIn(f"{src/name}:3:3:", result.stderr)
            obj = Object.read((folder/"objects"/name).with_suffix(".oq"))
            self.assertEqual(obj.debug_file, name)
        change, = read_info(self.root/"Main.llqir")["changes"]
        decision, = json.loads((folder/"opt-info.json").read_bytes())["decisions"]
        for row in (change, decision):
            self.assertEqual([(p["file"], p["line"]) for p in row["originals"]],
                             [(name, 3) for name in names])

    def test_sdk_relative_map(self):
        self.cli("-S", "-g", "-O3", EX/"levels.llq")
        ir = self.root/"levels.llqir"
        raw = sidecar(ir).read_bytes()
        self.assertNotIn(bytes(ROOT), raw)
        data = json.loads(raw)
        self.assertTrue(data["locations"][0]["sdkRelative"])
        self.assertEqual(data["locations"][0]["file"], "examples/levels.llq")
        info = read_info(ir)
        self.assertEqual(info["locations"][0]["file"], str(EX/"levels.llq"))
        self.assertEqual(info["changes"][0]["originals"][0]["file"], str(EX/"levels.llq"))
        data["locations"][0]["file"] = "../unrelated.llq"
        del data["checksum"]
        data["checksum"] = digest(data)
        sidecar(ir).write_text(json.dumps(data))
        with self.assertRaisesRegex(Error, "SDK source reference"):
            read_info(ir)
