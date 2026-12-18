import itertools
import unittest

from quantinuum_qircheck import qircheck

from llvqm import qir
from llvqm.core import Error, ROOT, block, flow, instruction as op, kernel, load, run
from llvqm.native import lower
import test_targets


def joined():
    return flow(2, [
        block([op("measure", 1, slot=9)], [9, 6, 6, -2]),
        block([op("x", 1)], test=-2),
        block([], test=-2),
        block([op("h", 0), op("measure", 0, slot=6)], test=6, one=1, zero=2)
    ], 4)


class H2(unittest.TestCase):
    def checked(self, ir, **kw):
        result = lower(ir, "h2", **kw)
        source = qir.render_h2(result["program"])
        self.assertNotIn("; llvqm", source)
        self.assertNotIn("__sx__", source)
        self.assertIn('"adaptive_profile"', source)
        self.assertEqual((result["qir"]["major"], result["qir"]["minor"]), (2, 0))
        qircheck(qir.assemble(source))
        return result

    def test_native(self):
        for name, ir in [("empty", flow(0, [block([])], 0)),
                         ("bell", load(ROOT/"examples/bell.llq")),
                         ("all", test_targets.all_gates())]:
            with self.subTest(name=name):
                self.checked(ir)
        self.checked(test_targets.all_gates(), alternate=True)
        fenced = flow(1, [block([op("gphase", angles=["pi/9"]), op("barrier", 0),
                                 op("reset", 0)])], 0)
        self.assertEqual(self.checked(fenced)["program"]["ancilla"], 1)

    def test_paths(self):
        ir = load(ROOT/"examples/adaptive.llq")
        target = self.checked(ir)
        table = target["qir"]["results"]
        seen = set()
        for draws in itertools.product([.25, .75], repeat=4):
            expected = run(ir, draws)
            actual = run(target["program"]["flow"], draws)
            seen.add(len(actual["measurements"]))
            actual["measurements"] = [[table[k], v] for k, v in actual["measurements"]]
            self.assertEqual(actual, expected)
        self.assertEqual(seen, {3, 4})

    def test_join(self):
        ir = joined()
        image = self.checked(ir)
        self.assertEqual(image["qir"]["results"], [6, 9])
        g = image["program"]["flow"]
        self.assertEqual(g["blocks"][0]["output"], [1, 0, 0, -2])
        self.assertEqual(g["blocks"][-1]["test"], 0)
        for draw in (.25, .75):
            self.assertEqual(run(g, [draw, .5])["bits"], run(ir, [draw, .5])["bits"])

    def test_result_reuse(self):
        source = test_targets.Backend.result_qir("""
  call void @__quantum__qis__x__body(ptr null)
  call void @__quantum__qis__mz__body(ptr null, ptr null)
  %old = call i1 @__quantum__rt__read_result(ptr null)
  call void @__quantum__qis__x__body(ptr null)
  call void @__quantum__qis__mz__body(ptr null, ptr null)
  %new = call i1 @__quantum__rt__read_result(ptr null)
  br i1 %old, label %yes, label %no
yes:
  call void @__quantum__rt__bool_record_output(i1 true, ptr null)
  ret i64 0
no:
  call void @__quantum__rt__bool_record_output(i1 false, ptr null)
  ret i64 0
""")
        for ref, value in [("old", True), ("new", False)]:
            ir = kernel(qir.parse(source.replace("br i1 %old", "br i1 %"+ref)))
            image = self.checked(ir)
            self.assertEqual(image["qir"]["results"], [0, 1])
            self.assertEqual(run(image["program"]["flow"], [.5, .5])["bits"], [value])

    def test_rejects(self):
        ir = joined()
        ir["blocks"][1]["ops"].append(op("measure", 0, slot=7))
        ir["blocks"][0]["output"][0] = 7
        with self.assertRaisesRegex(Error, "undefined result"):
            lower(ir, "h2")
        ir = joined()
        ir["blocks"][-1]["test"] = 9
        with self.assertRaisesRegex(Error, "unmeasured"):
            lower(ir, "h2")
        with self.assertRaises(Error):
            lower(flow(1, [block([op("unknown", 0)])], 0), "h2")
        with self.assertRaisesRegex(Error, "H2 target"):
            qir.render_h2(lower(joined(), "kingston")["program"])
