"""The timing observations below are synthetic boundary tests only."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

import llvqm
from llvqm.core import ROOT, block, flow, instruction as op
from llvqm.qir import execute_batches, llvm, llvm_run
sys.path.insert(0, str(ROOT / "ci"))
import check_ux as ux


class Protocol(unittest.TestCase):
    def setUp(self):
        self.rows = [dict(participant=p, task=t, llvm_ms=1000, llvqm_ms=(1000 if t == "repair" else 800))
                     for p in range(1, ux.PARTICIPANTS+1) for t in ux.TASKS]

    def test_boundaries(self):
        self.assertEqual(ux.score(self.rows)["verdict"], "pass")
        for task in ux.TASKS:
            slower = [dict(row, llvqm_ms=row["llvqm_ms"] + (row["task"] == task)) for row in self.rows]
            self.assertEqual(ux.score(slower)["verdict"], "fail")
        self.rows[0]["llvqm_ms"] = None
        self.assertEqual(ux.score(self.rows)["verdict"], "fail")
        self.rows[0]["llvm_ms"] = None
        result = ux.score(self.rows)
        self.assertEqual(result["verdict"], "pass")
        self.assertEqual(result["tasks"]["repair"]["paired"], ux.PARTICIPANTS-1)

    def test_insufficient_or_invalid(self):
        for rows in ([], self.rows[:-1], [dict(r, llvm_ms=None) for r in self.rows]):
            self.assertEqual(ux.score(rows)["verdict"], "unverified")
        for rows in (self.rows*2, [dict(self.rows[0], llvm_ms=True)],
                     [dict(self.rows[0], llvqm_ms=ux.LIMIT_MS+1)], [{}]):
            with self.assertRaises(ValueError):
                ux.score(rows)

    def test_trial_limit(self):
        with tempfile.TemporaryDirectory() as d:
            counter = Path(d)/"trials"
            self.assertTrue(all(ux.reserve_trial(counter) for _ in range(ux.TRIALS)))
            self.assertFalse(ux.reserve_trial(counter))

    def test_oracle(self):
        ir = llvqm.load(ROOT / "examples/adaptive.llq")
        shots = [llvqm.run(ir, case["samples"]) for case in ux.PATHS]
        self.assertTrue(ux.replay_ok(shots))
        for key, value in (("bits", [0, 0, 0]), ("measurements", []), ("draws", 4)):
            self.assertFalse(ux.replay_ok([dict(shots[0], **{key: value}), *shots[1:]]))
        self.assertFalse(ux.replay_ok(shots[:-1]))
        self.assertTrue(ux.same_fault(ux.reduction_case()))
        wrong = flow(2, [block([op("x", 1), op("measure", 1)], [0])], 1)
        self.assertFalse(ux.same_fault(wrong))


class Native(unittest.TestCase):
    def test_llvm_tasks(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            original = ux.prepare(d)
            repair = d / "repair.ll"
            with self.assertRaises(llvqm.Error):
                ux.grade("repair", repair)
            repair.write_text(original.replace("label %b4, label %b9", "label %b9, label %b4"))
            self.assertFalse(ux.grade("repair", repair))
            repair.write_text(original)
            self.assertTrue(ux.grade("repair", repair))

            lib = d / "runtime.so"
            llvm_run([llvm("clang"), "-std=c11", "-O2", "-fPIC", "-shared",
                      ROOT/"native/runtime.c", "-lm", "-o", lib])
            raw = llvm_run([llvm("lli"), "--jit-kind=orc", "--entry-function=llvqm_batch",
                            f"--dlopen={lib}", d/"driver.ll"], (d/"samples.txt").read_text())
            runs = d/"shots.jsonl"
            runs.write_text(raw)
            self.assertTrue(ux.grade("replay", runs))
            ir = llvqm.load(d/"replay.ll")
            shots = list(execute_batches(ir, [[case["samples"] for case in ux.PATHS]], 20))
            self.assertEqual(shots, [json.loads(line) for line in raw.splitlines()])

            self.assertTrue(ux.grade("interesting", d/"reduce.ll"))
            self.assertFalse(ux.grade("reduce", d/"reduce.ll"))
            smaller = d/"smaller.ll"
            llvm_run([llvm("llvm-reduce"), "--delta-passes=instructions", "--max-pass-iterations=1",
                      f"--test={sys.executable}", f"--test-arg={ux.__file__}", "--test-arg=interesting",
                      d/"reduce.ll", "-o", smaller])
            self.assertTrue(ux.grade("reduce", smaller))
            smaller.write_bytes(llvqm.export(flow(2, [block([op("measure", 0)], [0])], 1), "ll"))
            self.assertFalse(ux.grade("reduce", smaller))
