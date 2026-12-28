"""Circuit warnings use the original checked graph and never change compilation."""
import json

from llvqm import kernel
from llvqm.core import block, flow, instruction as op
from llvqm.warnings import GROUPS
from test_driver import EX, LINK, Project

SOURCE = EX/"warnings.llq"


class Diagnostics(Project):
    def setUp(self):
        super().setUp()
        self.env["LLVM_BIN"] = str(self.root)

    def test_groups_sites_and_output(self):
        args = ["-S", "-O3", SOURCE, "-o", "-"]
        plain = self.cli(*args)
        self.assertFalse(plain.stderr)
        self.assertEqual(self.cli(*args, "-Werror").stdout, plain.stdout)
        for group, names in GROUPS.items():
            result = self.cli(*args, "-W"+group)
            self.assertEqual(result.stdout, plain.stdout)
            self.assertEqual(result.stderr.count(": warning:"), len(names))
            for name in names:
                self.assertIn(f"[-W{name}]", result.stderr)
        # The warnings point to the original sites, including the optimized-away pair.
        out = self.cli(*args, "-Wall", "-Wextra")
        self.assertIn("warnings.llq:8:3: warning:", out.stderr)
        self.assertIn("warnings.llq:12:11: warning:", out.stderr)
        self.assertIn("parameter 'φ'", out.stderr)
        self.assertNotIn("parameter 'θ'", out.stderr)
        self.assertNotIn('"name": "x"', out.stdout)

    def test_severity(self):
        self.cli("-S", SOURCE)
        args = ["verify", "warnings.llqir"]
        p = self.cli(*args, "-Wno-unused-parameter", "-Wall", "-Wno-unused-qubit",
                     "-Wno-error=unused-measurement", "-Werror")
        self.assertEqual(p.stderr.count(": warning:"), 1)
        self.assertIn("block 0, instruction 5", p.stderr)
        self.assertIn("valid:", p.stdout)
        p = self.cli(*args, "-Werror=inverse-pair", error="[-Werror=inverse-pair]")
        self.assertIn(": error:", p.stderr)
        self.assertFalse(p.stdout)
        self.assertFalse(self.cli(*args, "-Wextra", "-Wno-extra").stderr)
        self.assertFalse(self.cli(*args, "-Wno-error=inverse-pair").stderr)
        self.assertIn("warning:", self.cli(*args, "-Werror", "-Wunused-qubit", "-Wno-error").stderr)
        self.cli(*args, "-Werror=typo", error="unknown warning option")

    def test_error_before_outputs(self):
        for name in ("bell.ll", "warnings.ll", "warnings.d", "app", "app.d", "steps.json", "report.html"):
            (self.root/name).write_text("keep")
        before = {p: p.read_bytes() for p in self.root.iterdir()}
        opts = ["-Wall", "-Werror"]
        self.cli("-S", "--stage", "llvm", "-save-temps", "-MD", EX/"bell.llq", SOURCE, *opts,
                 error="3 circuit warnings")
        self.cli("-save-temps", "-MD", "-o", "app", SOURCE, *opts, error="unused-measurement")
        self.cli("opt", SOURCE, "--trace", "steps.json", *opts, error="unused-qubit")
        p = self.cli("build", SOURCE, "--target", "h2", "--report", "report.html", "--json", *opts,
                     error="unused-qubit")
        self.assertEqual(json.loads(p.stdout)["status"], 1)
        self.assertEqual(before, {p: p.read_bytes() for p in self.root.iterdir()})

    def test_objects_only_warn_after_specialization(self):
        opts = ["-Wextra", "-Wall", "-Werror"]
        self.assertFalse(self.cli("-c", SOURCE, *opts).stderr)
        self.assertFalse(self.cli("-M", SOURCE, *opts).stderr)
        self.assertNotIn(": warning:", self.cli("-###", SOURCE, *opts).stderr)
        args = ["warnings.oq", "--entry", "warningExample with { params := [\"θ\", \"φ\"] }"]
        self.cli("-S", *args, *opts, error="7 circuit warnings")
        self.cli(*args, *opts, tool=LINK, error="7 circuit warnings")
        # These source lines overlap the positions stored in the imported
        # module. The consumer must never be blamed for an imported operation.
        (self.root/"Use.llq").write_text('llq 1\nimport warnings\n'
            '#circuit warningExample with { params := ["θ", "φ"] }\n' + "-- unrelated line\n"*12)
        p = self.cli("-S", "Use.llq", "-I.", *opts, error="7 circuit warnings")
        self.assertIn("Use.llq: block 0, instruction 1:", p.stderr)
        self.assertNotIn("Use.llq:8:3:", p.stderr)
        self.assertFalse((self.root/"a.out").exists())
        self.assertFalse((self.root/"warnings.llqir").exists())

    def test_check_once_and_no_false_positives(self):
        result = self.cli("-S", "--stage", "bound", "--stage", "llqir", "--stage", "qir",
                          EX/"levels.llq", "-O3", "-Wextra")
        self.assertEqual(result.stderr.count("[-Winverse-pair]"), 1)
        self.assertFalse(self.cli("-S", EX/"feedback.llq", EX/"bell.llq",
                                  "-Wall", "-Wextra", "-Werror").stderr)
        gates = [op("rz", 0, angles=["2*pi"]), op("x", 0), op("barrier", 0), op("x", 0),
                 op("reset", 0), op("reset", 1), op("measure", 0), op("measure", 1, slot=1)]
        self.assertEqual(kernel(flow(2, [block(gates, [0, 1])], 2), "warnings"), [])


class Native(Project):
    def test_saved_prefix_shares_wires_and_reports_its_own_warnings(self):
        prep = flow(2, [block([op("h", 0), op("h", 0), op("rz", 0, angles=["0"]), op("h", 1)])], 0)
        main = flow(2, [block([op("measure", 0)], [0])], 1)
        (self.root/"prep.llqir").write_text(json.dumps(prep))
        (self.root/"main.llqir").write_text(json.dumps(main))
        args = ["main.llqir", "--stage", "prep.llqir", "-Wall", "-o", "app"]
        result = self.cli(*args, "-Wextra", "-Werror", tool=LINK, error="inverse-pair")
        self.assertIn("prep.llqir: block 0", result.stderr)
        self.assertIn("zero-rotation", result.stderr)
        self.assertNotIn("unused-qubit", result.stderr)
        self.assertFalse((self.root/"app").exists())
        self.assertFalse(self.cli(*args, "-Werror", tool=LINK).stderr)

    def test_saved_ir_and_stages(self):
        self.cli("-S", EX/"levels.llq")
        self.cli("levels.llqir", "-Werror=inverse-pair", tool=LINK, error="inverse-pair")
        self.assertFalse((self.root/"a.out").exists())
        p = self.cli("levels.llqir", "-Wextra", "-O3", tool=LINK)
        self.assertIn("levels.llqir: block 0, instruction 4:", p.stderr)
        self.assertEqual(self.cli("--samples", ".25", tool="./a.out").stdout, "1\n")
        # An otherwise idle wire in a prefix stage can be needed by the final entry.
        (self.root/"Parts.llq").write_text("""llq 1
def first : Circuit Unit := do
  let a ← qubit
  let _ ← qubit
  gate .h a
def lastPart : Circuit Bool := do
  let _ ← qubit
  let b ← qubit
  measure b
""")
        self.cli("-c", "Parts.llq")
        args = ["Parts.oq", "--stage", "first", "--entry", "lastPart"]
        self.assertFalse(self.cli(*args, "-Wall", "-Wextra", "-Werror", tool=LINK).stderr)
        self.cli("Parts.oq", "--entry", "lastPart", "-Wall", "-Werror", tool=LINK, error="unused-qubit")
