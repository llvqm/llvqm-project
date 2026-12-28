"""Keep the checker executable separate from the source language, simulator and driver."""
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import llvqm
from llvqm import core
from llvqm.core import CHECKED, CHECKER, DRIVER, ROOT, block, flow, instruction as op

BELL = flow(2, [block([op("h", 0), op("cx", 0, 1), op("measure", 0), op("measure", 1, slot=1)], [0, 1])], 2)
PROPOSALS = {"phasePlan", "expandOrigins", "foldTrace", "erased", "passes", "availablePasses", "projectivePreview", "expand", "warnings"}
SIMULATION = {"run", "runMany", "observe"}


def imports(root):
    """Follow project imports from one Lean file and collect the external ones."""
    pending, project, external = [root], set(), set()
    while pending:
        name = pending.pop()
        path = ROOT/(name.replace(".", "/") + ".lean")
        if name in project or name in external:
            continue
        if not path.is_file():
            external.add(name)
            continue
        project.add(name)
        pending += re.findall(r"^import (\S+)", path.read_text(), re.M)
    return project, external


def request(action):
    return json.dumps(dict(flow=BELL, action=action, bindings=[], samples=[], maxQubits=20))


def execute(args, text, **options):
    return subprocess.run(args, input=text, text=True, capture_output=True, **options)


class Boundary(unittest.TestCase):
    def test_import_closure(self):
        project, external = imports("Checker")
        self.assertIn("LLVQM.Target.Standalone", project)
        # Any Lean compiler or elaborator module would arrive as a new external import.
        self.assertEqual(external, {"Lean.Data.Json", "Std", "Std.Internal.Parsec", "Std.Data.TreeMap.Basic"})
        excluded = {"Main", "LLVQM", "LLVQM.DSL", "LLVQM.Readout", "LLVQM.Classical", "LLVQM.ClassicalFrontend",
                    "LLVQM.Control.Interpreter", "LLVQM.Control.Source", "LLVQM.Control.Lower",
                    "LLVQM.Control.Frontend", "LLVQM.Control.Session", "LLVQM.Control.Plan",
                    "LLVQM.Simulator", "LLVQM.QJIT", "LLVQM.Family", "LLVQM.RuntimeFamily", "LLVQM.IR.Rules"}
        self.assertLessEqual(excluded, imports("Main")[0])
        self.assertFalse(project & excluded)
        self.assertNotIn("LLVQM.Control.Standalone", project)
        self.assertNotIn("Checker", imports("Main")[0])

    def test_operations_are_disjoint(self):
        """Each operation has one implementation, so a verdict cannot come from the driver."""
        def cases(name, start):
            text = (ROOT/name).read_text()
            text = text[text.index(start):text.index("def main")]
            return {key for row in re.findall(r'^  \| ("[^=]*) =>', text, re.M) for key in re.findall(r'"([\w-]+)"', row)}
        self.assertEqual(cases("Checker.lean", "def check "), CHECKED)
        self.assertEqual(cases("Main.lean", "def assist "), PROPOSALS | SIMULATION)
        for action in CHECKED:
            p = execute([DRIVER, "--assist"], request(action))
            self.assertEqual((p.returncode, p.stdout, p.stderr), (1, "", "unknown driver operation\n"), action)
        for action in PROPOSALS | SIMULATION:
            p = execute([CHECKER], request(action))
            self.assertEqual((p.returncode, p.stdout, p.stderr), (1, "", "unknown checker operation\n"), action)

    def test_standalone_process(self):
        """The checker needs no Python, Lean installation, environment or project directory."""
        with tempfile.TemporaryDirectory() as tmp:
            p = execute([CHECKER], request("check"), cwd=tmp, env={})
            self.assertEqual((p.returncode, p.stderr), (0, ""))
            self.assertEqual(json.loads(p.stdout), BELL)
            bad = dict(BELL, blocks=[dict(BELL["blocks"][0], output=[0, 7])])
            p = execute([CHECKER], json.dumps(dict(flow=bad, action="check", bindings=[])), cwd=tmp, env={})
            self.assertEqual((p.returncode, p.stdout, p.stderr), (1, "", "block 0: undefined result 7\n"))
            self.assertEqual(list(Path(tmp).iterdir()), [])
        for text in ("", "{", "[]", "llq 1\n#run (pure true : Circuit Bool)\n"):
            self.assertEqual(execute([CHECKER], text).returncode, 1, text)
        p = execute([CHECKER, "run", "input.llq"], "")
        self.assertEqual(p.returncode, 1)
        self.assertIn("usage: llvqm-checker", p.stderr)

    def test_missing_checker(self):
        with patch.object(core, "CHECKER", ROOT/"absent"):
            with self.assertRaisesRegex(llvqm.Error, "missing checker .*absent, run lake build"):
                llvqm.kernel(BELL)
            with self.assertRaisesRegex(llvqm.Error, "missing checker"):
                llvqm.export(BELL, "llqir")


if __name__ == "__main__":
    unittest.main()
