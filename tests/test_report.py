import base64
from copy import deepcopy
from decimal import Decimal
import hashlib
import json
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

import llvqm
from llvqm.core import block, flow, instruction as op
from llvqm.profiles import UnknownCapability
from llvqm.report import report_data
from test_build import EX, launch
from test_flow import CASES


def model(html):
    match = re.search(r'<script type="application/json" id="build-data">(.*?)</script>', html, re.S)
    return json.loads(match[1])


def check_artifact(test, view, saved):
    rest = dict(saved)
    rows = rest.pop("rounding")
    maxima = {unit: str(max(Decimal(r["absoluteErrorUpperBound"]) for r in rows if r["unit"] == unit))
              for unit in {r["unit"] for r in rows}}
    test.assertEqual(view, dict(rest, roundingSummary=dict(
        count=len(rows), nonzero=sum(Decimal(r["absoluteErrorUpperBound"]) != 0 for r in rows),
        maxAbsoluteErrorUpperBound=maxima)))


class Reports(unittest.TestCase):
    def test_original_v012_manifest(self):
        path = EX.parent/"tests/fixtures/v0.1.2/empty-if/manifest.json"
        with tempfile.TemporaryDirectory() as tmp:
            page = Path(tmp)/"report.html"
            result = launch("report", path, "-o", page)
            self.assertEqual(result.returncode, 0, result.stderr)
            data = model(page.read_text())
            self.assertEqual(data["files"], ["kingston.qasm"])
            self.assertEqual(data["status"], 0)

    def test_family_reference_status(self):
        with tempfile.TemporaryDirectory() as folder:
            for path, entry, kind, status in [
                    ("family.llq", None, "measured", "unproved"),
                    ("phase-family.llq", "measured 1 #v[true]", "measured", "reference-checked"),
                    ("phase-family.llq", "coherent 1", "coherent", "reference-checked")]:
                with self.subTest(entry=entry):
                    saved = llvqm.build(EX/path, entry=entry, targets="forte", budget=1, output_dir=folder)
                    expected = dict(entry=kind, status=status)
                    self.assertEqual(saved["input"]["family"], expected)
                    self.assertNotIn("family", saved["input"]["ir"])
                    self.assertEqual(model(llvqm.render_report(saved))["input"]["family"], expected)
                    self.assertEqual(llvqm.recheck_build(saved)["status"], saved["status"])
                    saved["input"]["family"]["status"] = (
                        "reference-checked" if status == "unproved" else "unproved")
                    with self.assertRaisesRegex(llvqm.Error, "family reference status"):
                        llvqm.recheck_build(saved)
                    with self.assertRaisesRegex(llvqm.Error, "family reference status"):
                        llvqm.render_report(saved)
            plain = llvqm.build(EX/"bell.llq", targets="forte", budget=1, output_dir=folder)
            self.assertNotIn("family", plain["input"])

    def test_success_and_cli(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            page = folder/"reports"/"build.html"
            result = launch("build", EX/"rotations.llq", "--target", "forte", "--budget", "2",
                            "--samples", ".25", "--bind", "theta=pi/3", "--json", "-o", folder, "--max-qubits", "21",
                            "--report", page)
            self.assertEqual(result.returncode, 0, result.stderr+result.stdout[:160])
            saved = json.loads(result.stdout)
            html = page.read_text()
            self.assertEqual(html, llvqm.render_report(saved))
            data = model(html)
            self.assertEqual(data["paths"][0]["bits"], "0")
            self.assertIn("theta=pi/3", data["paths"][0]["command"])
            self.assertIn("--max-qubits 21", data["paths"][0]["command"])
            self.assertEqual(data["optimization"]["rewrites"][0]["rule"], "merge-rz")
            device = data["devices"]["forte"]
            self.assertEqual(device["search"], saved["devices"]["forte"]["search"])
            check_artifact(self, device["artifact"], saved["devices"]["forte"]["artifact"])
            self.assertEqual(data["files"], ["forte.json"])
            self.assertEqual(llvqm.recheck_build(saved)["files"], data["files"])
            for tag, marker in (("style", "style-src"), ("script", "script-src")):
                body = re.search(f"<{tag}>(.*?)</{tag}>", html, re.S)[1]
                sha = base64.b64encode(hashlib.sha256(body.encode()).digest()).decode()
                self.assertIn(f"{marker} 'sha256-{sha}'", html)
            self.assertIn("default-src 'none'", html)

    def test_compact_rounding_without_mutating_receipts(self):
        with tempfile.TemporaryDirectory() as tmp:
            saved = llvqm.build(flow(1, [block([op("x", 0)])], 0), targets="forte", budget=1, output_dir=tmp)
            receipt = saved["devices"]["forte"]["artifact"]
            row = dict(exactRadians="0", unit="turn", value=0.0, absoluteErrorUpperBound="0")
            receipt["rounding"] = []
            small = llvqm.render_report(saved)
            check_artifact(self, model(small)["devices"]["forte"]["artifact"], receipt)
            receipt["rounding"] = [row] * 7094 + [
                dict(row, absoluteErrorUpperBound=bound) for bound in ("9E-402", "1.003E-401", "0.00")]
            full = deepcopy(saved)
            html = llvqm.render_report(saved)
            self.assertEqual(saved, full)
            self.assertLess(len(html), len(small) + 100)
            self.assertNotIn('"exactRadians"', html)
            artifact = model(html)["devices"]["forte"]["artifact"]
            check_artifact(self, artifact, receipt)
            self.assertEqual(artifact["roundingSummary"], dict(count=7097, nonzero=2,
                             maxAbsoluteErrorUpperBound={"turn": "1.003E-401"}))
            for bad in ("-1", "NaN", "Infinity", "bad"):
                receipt["rounding"] = [dict(row, absoluteErrorUpperBound=bad)]
                with self.assertRaisesRegex(llvqm.Error, "rounding bound"):
                    llvqm.render_report(saved)

    def test_named_path_groups_preserve_public_order(self):
        registers = [dict(name="Bell", width=2), dict(name="XX", width=2)]
        ir = flow(2, [block([op("h", 0), op("measure", 0), op("measure", 1, slot=1)],
                            [1, 0, -2, -1])], 4, registers=registers)
        with tempfile.TemporaryDirectory() as tmp:
            saved = llvqm.build(ir, targets="forte", budget=1, output_dir=tmp, samples=[.25, .25])
            view = report_data(saved, paths=[[.75, .25]])
            self.assertEqual(view["input"]["registers"], registers)
            self.assertEqual([row["bits"] for row in view["paths"]], ["0110", "0010"])

    def test_extra_paths_and_records(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = EX/"adaptive.llq"
            saved = llvqm.build(src, targets="forte", budget=1, output_dir=tmp, samples=CASES[0][0])
            original = deepcopy(saved)
            record = llvqm.Debugger(src, CASES[2][0]).record()
            data = report_data(saved, [record], paths=[CASES[3][0]])
            self.assertEqual(saved, original)
            self.assertEqual(data["status"], 1)
            self.assertEqual(data["files"], [])
            self.assertEqual(data["devices"]["forte"]["diagnostics"], saved["devices"]["forte"]["diagnostics"])
            self.assertEqual([p["bits"] for p in data["paths"]], ["000", "100", "111"])
            self.assertEqual([[e["wire"] for e in p["events"] if e["kind"] == "measure"] for p in data["paths"]],
                             [[0, 1, 3], [0, 1, 2, 3], [0, 1, 2, 3]])
            a, b, page = [Path(tmp)/file for file in ("build.json", "debug.json", "a.html")]
            a.write_text(json.dumps(saved))
            b.write_text(json.dumps(record))
            result = launch("report", a, "--debug", b, "--path-samples", ".25,.75,.25,.75", "-o", page)
            self.assertEqual(result.returncode, 1)
            self.assertEqual(model(page.read_text()), data)
            record["bindings"] = [["x", "pi"]]
            with self.assertRaisesRegex(llvqm.Error, "different input"):
                report_data(saved, [record])
            with self.assertRaisesRegex(llvqm.Error, "missing replay sample"):
                llvqm.write_report(saved, page, paths=[[]])
            self.assertEqual(model(page.read_text()), data)

    def test_unverified_and_input_failure(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"test.html"
            with patch("llvqm.build._device", side_effect=UnknownCapability("unavailable profile")):
                data = llvqm.build(flow(1, [block([])], 0), output_dir=tmp, report=path)
            self.assertEqual(data["status"], 3)
            doc = model(path.read_text())
            self.assertEqual(doc["verdict"], "unverified")
            self.assertEqual(doc["devices"], data["devices"])
            invalid = llvqm.build(Path(tmp)/"missing.llq", report=path)
            self.assertEqual(model(path.read_text())["diagnostics"], invalid["diagnostics"])
            self.assertEqual(invalid["status"], 1)
            data["status"] = 0
            with self.assertRaisesRegex(llvqm.Error, "inconsistent"):
                llvqm.render_report(data)

    def test_malformed_report_containers(self):
        with tempfile.TemporaryDirectory() as tmp:
            data = llvqm.build(flow(1, [block([])], 0), targets="forte", budget=1, output_dir=tmp)
            src = Path(tmp)/"build.json"
            dst = Path(tmp)/"report.html"
            for changes in (dict(input=None), dict(devices=[])):
                src.write_text(json.dumps(dict(data, **changes)))
                result = launch("report", src, "-o", dst)
                self.assertEqual(result.returncode, 1)
                self.assertIn("llvqm: expected a build result", result.stderr)
                self.assertNotIn("Traceback", result.stderr)
                self.assertFalse(dst.exists())

    def test_untrusted_text_and_destination(self):
        with tempfile.TemporaryDirectory() as tmp:
            data = llvqm.build(flow(1, [block([op("x", 0)])], 0), targets="forte", budget=1, output_dir=tmp)
            text = '</ScRiPt><img src=x onerror="alert(1)">&\u2028{{JS}}'
            data["input"]["name"] = text
            html = llvqm.render_report(data)
            self.assertEqual(model(html)["input"]["name"], text)
            self.assertNotIn("<img", html)
            self.assertNotIn("innerHTML", html)
            self.assertEqual(html.lower().count("</script>"), 2)
            self.assertNotRegex(html, r"<script[^>]*\bsrc=")
            with self.assertRaisesRegex(llvqm.Error, "html"):
                llvqm.write_report(data, Path(data["directory"])/"forte.json")
            source = Path(tmp)/"input.html"
            source.write_text("original")
            with self.assertRaisesRegex(llvqm.Error, "replace the input"):
                llvqm.build(source, fmt="llq", report=source)
            alias = Path(tmp)/"link.html"
            alias.symlink_to(source)
            self.assertEqual(launch("build", source, "--from", "llq", "--report", alias).returncode, 2)
            self.assertTrue(alias.is_symlink())
            self.assertEqual(source.read_text(), "original")
            data["input"]["name"] = str(source)
            with self.assertRaisesRegex(llvqm.Error, "replace the input"):
                llvqm.write_report(data, source)
            self.assertEqual(source.read_text(), "original")

    def test_previous_build_manifests(self):
        with tempfile.TemporaryDirectory() as tmp:
            report = llvqm.build(EX/"rotations.llq", bindings={"theta": "pi/3"},
                                 targets="forte", budget=1, output_dir=tmp)
            self.assertTrue(report["optimization"]["rewrites"])
            old = deepcopy(report)
            del old["optimization"]["rewrites"]
            del old["input"]["locations"]
            self.assertEqual(llvqm.recheck_build(old)["files"], ["forte.json"])
            self.assertEqual(report_data(old)["input"]["locations"], [])
            step = next(r for r in old["optimization"]["trace"] if r["pass"] == "merge-rz")
            step["changes"][0]["start"] += 1
            report["optimization"]["rewrites"][0]["originals"][0]["instruction"] += 1
            for doc in [old, report]:
                with self.assertRaises(llvqm.Error):
                    llvqm.recheck_build(doc)

    def test_static_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            ir = flow(2, [block([op("cx", 0, 1)])], 0)
            saved = llvqm.build(ir, targets="forte", budget=1, output_dir=tmp)
            data = model(llvqm.render_report(saved))
            self.assertEqual(data["paths"], [])
            self.assertEqual(data["input"]["blocks"], ir["blocks"])


class IBM(unittest.TestCase):
    def test_selected_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            data = llvqm.build(EX/"bell.llq", targets=["kingston", "forte"], budget=2, output_dir=tmp)
            doc = model(llvqm.render_report(data))
            self.assertEqual(doc["status"], 0)
            self.assertEqual(doc["files"], ["kingston.qasm", "forte.json"])
            self.assertEqual(doc["devices"]["kingston"]["artifact"]["checks"]["readback"], "checked")


class Native(unittest.TestCase):
    def test_partial(self):
        with tempfile.TemporaryDirectory() as tmp:
            page = Path(tmp)/"adaptive.html"
            data = llvqm.build(EX/"adaptive.llq", targets="all", budget=2, jit=True, samples=CASES[0][0],
                               output_dir=tmp, report=page, report_paths=[CASES[2][0], CASES[3][0]])
            doc = model(page.read_text())
            self.assertEqual((data["status"], doc["status"], doc["files"]), (1, 1, ["h2.bc"]))
            self.assertEqual(len(doc["paths"]), 3)
            self.assertTrue(doc["comparison"]["jit"] and doc["comparison"]["matches"])
            for device in data["targets"]:
                self.assertEqual(doc["devices"][device]["diagnostics"], data["devices"][device]["diagnostics"])
