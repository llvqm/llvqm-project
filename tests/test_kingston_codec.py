from concurrent.futures import ThreadPoolExecutor
import json
import math
from pathlib import Path
import random
import tempfile
import unittest
from unittest.mock import patch

from llvqm import core, kingston
from llvqm.artifacts import Artifacts, radians, recheck, verify
from llvqm.core import ROOT, Error, block, flow, instruction as op, load
from llvqm.kingston import CODEC, check, logical_bits, qiskit_bits, read, write
from llvqm.native import lower
from llvqm.physical import check_physical
from llvqm.profiles import UnknownCapability, isa, profile
from llvqm.routing import schedule


def adaptive():
    return flow(2, [
        block([op("measure", 1, slot=1)], [1, 0, 1, -2, -1]),
        block([op("x", 1)], test=-2),
        block([op("sx", 1)], test=-2),
        block([op("h", 0), op("measure", 0)], test=0, one=1, zero=2)], 5)


class KingstonCodec(unittest.TestCase):
    def test_atomic(self):
        from qiskit import qasm3
        ir = load(ROOT / "examples/bell.llq")
        p = lower(ir, "kingston", labels=[3, 16])["program"]
        with tempfile.TemporaryDirectory() as root, Artifacts(root) as store:
            staged = store.stage(p, CODEC)
            receipt = store.publish(staged, "bell.qasm")
            path = Path(root) / "bell.qasm"
            source = path.read_text()
            self.assertIn("cz $3, $16;", source)
            self.assertIn("llvqm_out[1] = measure $16;", source)
            self.assertEqual(qasm3.loads(source).count_ops()["cz"], 1)
            self.assertEqual(recheck(p, CODEC, path, receipt)["checks"]["readback"], "checked")
            self.assertEqual(len(receipt["rounding"]), 3)
            with self.assertWarnsRegex(UserWarning, "qiskit_bits"):
                self.assertEqual(logical_bits(p, "10"), "10")
            self.assertEqual(logical_bits(p, "10", order="classical"), "10")
            self.assertEqual(logical_bits(p, "01", order="qiskit"), "10")
            with self.assertRaisesRegex(Error, "order"):
                logical_bits(p, "01", order="unknown")
            self.assertEqual(qiskit_bits(p, "01"), "10")
            for key in ("10 11", "aa", "0"):
                with self.assertRaises(Error):
                    qiskit_bits(p, key)
            with self.assertRaises(Error):
                logical_bits(p, "2")

    def test_register_order_is_part_of_readout(self):
        from llvqm import build, recheck_build
        from llvqm.artifacts import sha256
        from llvqm.core import digest
        ir = flow(4, [
            block([], [3, 2]),
            block([op("measure", 2, slot=2), op("measure", 3, slot=3)], test=-2),
            block([op("x", 2)], test=-2, one=1, zero=1),
            block([op("x", 0), op("measure", 0), op("x", 1), op("measure", 1, slot=1)],
                  test=0, one=2, zero=1)], 2)
        with tempfile.TemporaryDirectory() as root:
            result = build(ir, targets="kingston", budget=1, output_dir=root)
            self.assertEqual(recheck_build(result)["rechecked"], 1)
            path = Path(result["directory"])/"kingston.qasm"
            mem, out = b"bit[2] llvqm_mem;", b"bit[2] llvqm_out;"
            swapped = path.read_bytes().replace(mem + b"\n" + out, out + b"\n" + mem)
            path.write_bytes(swapped)
            item = result["devices"]["kingston"]
            item["artifact"]["sha256"] = sha256(swapped)
            with self.assertRaisesRegex(Error, r"mismatch at \$\.artifact\.sha256"):
                recheck_build(result)
            # Even if the candidate names the new bytes, the reader rejects them.
            proof = item["search"]["candidates"][item["search"]["selected"]]["evidence"]
            proof["fields"]["artifact"] = sha256(swapped)
            proof["sha256"] = digest(proof["fields"])
            with self.assertRaisesRegex(Error, "declaration order"):
                recheck_build(result)

    def test_join_from_dsl(self):
        from llvqm import build, recheck_build
        from qiskit import qasm3
        with tempfile.TemporaryDirectory() as root:
            result = build(ROOT/"examples/feedback.llq", targets="kingston", budget=1, output_dir=root)
            self.assertEqual((result["status"], result["files"]), (0, ["kingston.qasm"]))
            self.assertEqual(recheck_build(result)["rechecked"], 1)
            text = (Path(result["directory"])/"kingston.qasm").read_text()
            self.assertEqual(text.count(" = measure "), 2)
            self.assertGreater(text.rfind(" = measure "), text.rfind("}"))
            self.assertEqual(qasm3.loads(text).count_ops()["if_else"], 1)

    def test_conditions(self):
        p = lower(adaptive(), "kingston")["program"]
        data = write(p)
        with self.assertRaisesRegex(UnknownCapability, "classical output assignment"):
            verify(p, CODEC, data)
        self.assertEqual(data.count(b"= measure $1;"), 1)
        self.assertEqual(logical_bits(p, "10", order="classical"), "01010")
        self.assertEqual(qiskit_bits(p, "01010 01"), "01010")
        from llvqm import build, recheck_build
        with tempfile.TemporaryDirectory() as root:
            result = build(adaptive(), targets="kingston", budget=1, output_dir=root)
            self.assertEqual((result["status"], result["files"]), (3, []))
            self.assertEqual(recheck_build(result)["status"], 3)
        self.assertEqual(check_physical(data.decode(), isa(profile("kingston")))["status"], 3)
        for old, new in [
            (b"measure $0", b"measure $1"),
            (b"mem[1] = measure", b"mem[0] = measure"),
            (b"if (llvqm_mem[0])", b"if (llvqm_mem[0] == 0)"),
            (b"if (llvqm_mem[0])", b"if (llvqm_mem[1])"),
            (b"x $1;", b"x $0;"),
            (b"sx $1;", b"x $1;"),
            (b"out[1] =", b"out[2] ="),
            (b"= llvqm_mem[0];", b"= llvqm_mem[1];"),
            (b"= 1;", b"= 0;"),
            (b"1.5707963267948966", b"1.5707963267948968"),
            (b"3.0;", b"3.1;"),
            (b"stdgates.inc", b"other.inc"),
            (b"sx $0;", b"inv @ sx $0;"),
        ]:
            with self.subTest(change=old):
                self.assertIn(old, data)
                with self.assertRaises(Error) as ctx:
                    verify(p, CODEC, data.replace(old, new, 1))
                self.assertNotIsInstance(ctx.exception, UnknownCapability)
        bad = data.replace(b"x $1;", b"reset $1;", 1)
        with self.assertRaisesRegex(Error, "conditional"):
            check(bad, read(bad))

    def test_exit_projection(self):
        ir = flow(2, [
            block([op("x", 1)], [0, -2]), block([], [0, -1]),
            block([op("measure", 0)], test=0, one=1)], 2)
        p = lower(ir, "kingston")["program"]
        data = write(p)
        with self.assertRaisesRegex(UnknownCapability, "classical output assignment"):
            verify(p, CODEC, data)
        self.assertEqual(logical_bits(p, "1"), "10")
        self.assertEqual(logical_bits(p, "0"), "01")
        self.assertEqual(check_physical(data.decode(), isa(profile("kingston")))["status"], 3)
        with self.assertRaises(Error):
            verify(p, CODEC, data.replace(b"= 0;", b"= 1;", 1))

    def test_direct_permutation_and_constants(self):
        ir = flow(2, [block([op("measure", 0), op("measure", 1, slot=1)], [1, 0])], 2)
        p = lower(ir, "kingston")["program"]
        data = write(p)
        self.assertIn(b"out[1] = measure $0", data)
        verify(p, CODEC, data)
        with self.assertRaises(Error):
            verify(p, CODEC, data.replace(b"out[1]", b"out[0]", 1))
        p = lower(flow(1, [block([], [-1, -2])], 2), "kingston")["program"]
        with self.assertRaisesRegex(UnknownCapability, "classical output assignment"):
            verify(p, CODEC, write(p))
        self.assertEqual(logical_bits(p, ""), "01")

    def test_sequential_feedback(self):
        from qiskit import qasm3
        from llvqm.core import export, kernel
        from llvqm.qiskit_io import read as load_external
        from llvqm.routing import control_graph
        rounds = 24
        blocks = [block([op("measure", 1, slot=rounds)], [rounds])]
        for i in reversed(range(rounds)):
            join = len(blocks)-1
            blocks.append(block([op("x", 1)], test=-2, one=join, zero=join))
            blocks.append(block([op("h", 0), op("measure", 0, slot=i)],
                                test=i, one=join+1, zero=join))
        ir = flow(2, blocks, 1)
        self.assertEqual(len(control_graph(ir)), len(blocks))
        source = export(ir, "qasm")
        self.assertEqual(source.count(b"if ("), rounds)
        self.assertEqual(source.count(b" = measure "), rounds+1)
        self.assertEqual(kernel(load_external(source, "qasm")), ir)
        p = lower(ir, "kingston")["program"]
        data = write(p)
        self.assertNotIn(b"== 1", data)
        self.assertEqual(data.count(b"if ("), rounds)
        self.assertEqual(data.count(b" = measure "), rounds+1)
        self.assertEqual(qasm3.loads(data.decode()).count_ops()["if_else"], rounds)
        self.assertEqual(verify(p, CODEC, data)["checks"]["control"], "checked")
        self.assertEqual(check_physical(data.decode(), isa(profile("kingston")))["status"], 0)
        self.assertEqual(qiskit_bits(p, "1 " + "0"*rounds), "1")
        self.assertEqual(logical_bits(p, "0"*rounds + "1", order="classical"), "1")
        with self.assertRaises(Error):
            verify(p, CODEC, data.replace(b"x $1;", b"x $0;", 1))

    def test_feedback_direct_output(self):
        from qiskit import qasm3
        ir = adaptive()
        ir["blocks"][0]["output"] = [0, 1]
        ir["registers"][0]["width"] = 2
        p = lower(ir, "kingston")["program"]
        data = write(p)
        self.assertIn(b"if (llvqm_out[0])", data)
        self.assertEqual(qasm3.loads(data.decode()).count_ops()["if_else"], 1)
        verify(p, CODEC, data)
        for changed in [b"if (llvqm_out[0] == 0)", b"if (llvqm_out[0] == 1)"]:
            with self.assertRaises(Error):
                verify(p, CODEC, data.replace(b"if (llvqm_out[0])", changed))


def target(ir):
    """A device program without lowering, for flows that use native gates only."""
    return dict(schema="llvqm.target/1", device="kingston", revision=profile("kingston")["revision"],
                angleUnit="radian", placement=list(range(ir["qubits"])), ancilla=None, flow=ir,
                origins=[[] for _ in ir["blocks"]])


def lean(program, text, rules=None, **angles):
    """Ask the checker executable directly, without the Python reader."""
    table = {t: repr(radians(t)) for b in program["flow"]["blocks"] for u in b["ops"] for t in u["angles"]}
    table.update(angles.pop("table", {}))
    return core.check(dict(program=program, angles=list(table.items()), text=text, rules=rules), "--kingston")


def refused(program, text, **options):
    try:
        lean(program, text, **options)
    except Error:
        return True
    return False


def random_flow(rng):
    """A valid graph of native gates with joins, repeated tests, nesting and several returns."""
    n, size, width = rng.randint(2, 4), rng.choice([1, 2, 3, 5, 8, 12]), rng.randint(0, 3)
    ids = list(range(60))
    rng.shuffle(ids)
    shared = None if rng.random() < .4 else ids[-width:] if width else []
    raw, available = {}, {size-1: set()}

    def angle():
        sign = rng.choice(["", "-"])
        return rng.choice([f"{sign}{rng.randint(0, 40)}*pi/{rng.randint(1, 48)}", f"{sign}{rng.randint(1, 99)}/97",
                           f"{sign}1/{10**rng.choice([5, 40, 310])}", "355+-113*pi", f"{sign}{10**20}+pi/3"])

    for i in reversed(range(size)):
        if i not in available:
            continue
        have = available[i]
        body = [rng.choice([op("rz", rng.randrange(n), angles=[angle()]), op("sx", rng.randrange(n)),
                            op("x", rng.randrange(n)), op("cz", *rng.sample(range(n), 2)), op("reset", 0),
                            op("barrier", *rng.sample(range(n), 2))]) for _ in range(rng.randint(0, 4))]
        fresh = [ids.pop(0) for _ in range(rng.randint(0, 2))] + (shared or [] if i == size-1 else [])
        for slot in fresh:
            body.insert(rng.randint(0, len(body)), op("measure", rng.randrange(n), slot=slot))
        have = have | set(fresh)

        def arrive(j, have=have):
            available[j] = available.get(j, have) & have
            return j

        if i == 0 or rng.random() < .1:
            pool = [*sorted(have), -1, -2]
            raw[i] = block(body, [rng.choice(pool) for _ in range(width)] if shared is None else shared)
        elif not have or rng.random() < .25:
            j = arrive(rng.randrange(i))
            raw[i] = block(body, test=-2, one=j, zero=j)
        else:
            raw[i] = block(body, test=rng.choice(sorted(have)), one=arrive(rng.randrange(i)),
                           zero=arrive(rng.randrange(i)))
    number = {old: new for new, old in enumerate(sorted(raw))}
    blocks = [b if b["test"] == -1 else dict(b, one=number[b["one"]], zero=number[b["zero"]])
              for _, b in sorted(raw.items())]
    return flow(n, blocks, width)


class LeanFile(unittest.TestCase):
    def setUp(self):
        ir = flow(3, [
            block([op("rz", 1, angles=["-3*pi/4"]), op("measure", 1, slot=2)], [2, 0]),
            block([op("x", 1)], test=-2),
            block([op("sx", 1), op("rz", 1, angles=["1/7"])], test=-2),
            block([op("sx", 0), op("cz", 0, 1), op("barrier", 0, 1), op("reset", 2), op("measure", 0),
                   op("measure", 2, slot=1)], test=0, one=1, zero=2)], 2)
        self.p = target(ir)
        self.text = write(self.p).decode()

    def test_every_character(self):
        self.assertEqual(lean(self.p, self.text), dict(memory=1, direct=True, slots=[1, 2, 0]))
        text = self.text
        # Any single deletion or replacement is refused. This needs no OpenQASM reader.
        edits = [text[:i] + text[i+1:] for i in range(0, len(text), 5)]
        edits += [text[:i] + new + text[i+1:] for i in range(2, len(text), 5)
                  if (new := "0" if text[i] != "0" else "1")]
        edits += [text + "x $0;\n", text + "\n", "\n" + text, text.replace("\n", "\r\n"),
                  text.replace("x $1;", "x $1; // note", 1)]
        with ThreadPoolExecutor(4) as pool:
            results = list(pool.map(lambda t: refused(self.p, t), edits))
        self.assertEqual([t for t, ok in zip(edits, results, strict=True) if not ok], [])

    def test_structure(self):
        for old, new in (("if (llvqm_out[1])", "if (llvqm_mem[0])"), ("if (llvqm_out[1])", "if (!llvqm_out[1])"),
                         ("} else {\n", "}\n{\n"), ("  x $1;", "x $1;"), ("cz $0, $1", "cz $1, $0"),
                         ("llvqm_out[0] = measure $1", "llvqm_out[0] = measure $0"),
                         ("llvqm_mem[0] = measure $2", "llvqm_mem[1] = measure $2"),
                         ("bit[1] llvqm_mem;\nbit[2] llvqm_out;", "bit[2] llvqm_out;\nbit[1] llvqm_mem;"),
                         ("reset $2;\n", ""), ("barrier $0, $1;", "barrier $0;"), ("OPENQASM 3.0", "OPENQASM 3.1")):
            self.assertIn(old, self.text)
            with self.subTest(old=old):
                self.assertTrue(refused(self.p, self.text.replace(old, new, 1)))
        lines = self.text.splitlines(True)
        yes, no = lines.index("  x $1;\n"), lines.index("  sx $1;\n")
        lines[yes], lines[no] = lines[no], lines[yes]
        self.assertTrue(refused(self.p, "".join(lines)))
        # The text belongs to one target. Another order of the public bits changes it.
        other = target(dict(self.p["flow"], blocks=[dict(self.p["flow"]["blocks"][0], output=[0, 2]),
                                                   *self.p["flow"]["blocks"][1:]]))
        self.assertTrue(refused(other, self.text))
        for key, value in (("device", "h2"), ("angleUnit", "turn")):
            with self.assertRaisesRegex(Error, "Kingston target"):
                lean(dict(self.p, **{key: value}), self.text)
        gate = target(flow(1, [block([op("h", 0)], [])], 0))
        with self.assertRaisesRegex(Error, "unexpected gate"):
            lean(gate, write(target(flow(1, [block([op("x", 0)], [])], 0))).decode().replace("x $0", "h $0"))

    def test_angles(self):
        for exact in ("-3*pi/4", "1/7"):
            written = repr(radians(exact))
            self.assertIn(f"rz({written}) ", self.text)
            x = float(written)

            def attempt(new):
                # Put the same decimal into the file and into the proposal.
                return refused(self.p, self.text.replace(f"rz({written})", f"rz({new})", 1), table={exact: new})

            # The bound leaves room for the next binary64 number on the side of the exact angle,
            # not for the second one. Python requires the nearest.
            sides = [math.nextafter(x, math.inf), math.nextafter(x, -math.inf)]
            near = next(repr(y) for y in sides if not attempt(repr(y)))
            self.assertTrue(attempt(repr(x + 3*(x - sides[0]))) and attempt(repr(x + 3*(x - sides[1]))))
            with self.assertRaisesRegex(Error, "readback number mismatch"):
                verify(self.p, CODEC, self.text.replace(written, near, 1).encode())
            for new in (repr(x + 2**-40), repr(x - 2**-40), repr(x + 2*math.pi), repr(x - 2*math.pi), repr(-x),
                        "-" + written, "+" + written, written + "e", written + "e99999", written + " ", "NaN", "inf",
                        "pi/7", written.replace(".", ","), "0x1", "", "-", "٠.5"):
                with self.subTest(exact=exact, new=new):
                    self.assertTrue(attempt(new))
            # A proposal that differs from the file never passes.
            self.assertTrue(refused(self.p, self.text, table={exact: near}))
        with self.assertRaisesRegex(Error, "missing angle"):
            core.check(dict(program=self.p, angles=[], text=self.text), "--kingston")

    def test_random_flows(self):
        """The writer and the checker agree, including layouts and nesting that the ISA check refuses."""
        programs = [target(random_flow(random.Random(seed))) for seed in range(80)]
        texts = {}

        def compare(seed):
            p, rng = programs[seed], random.Random(seed)
            text = texts[4][seed]
            i = rng.randrange(len(text))
            self.assertTrue(refused(p, text[:i] + text[i+1:]), seed)
            for rules in texts:
                kingston.exact(p, texts[rules][seed].encode(), None, rules)
                for other in texts:
                    if texts[other][seed] != texts[rules][seed]:
                        self.assertTrue(refused(p, texts[other][seed], rules=rules), (seed, rules, other))
            return kingston._layout(p["flow"])[0], "\n  if" in text

        with ThreadPoolExecutor(4) as pool:
            for rules in (1, 2, 3, 4):
                with patch.object(kingston, "check_control", lambda ir, profile, rules=rules: schedule(ir, rules)):
                    texts[rules] = [data.decode() for data in pool.map(write, programs)]
            kinds = set(pool.map(compare, range(80)))
        self.assertEqual(kinds, {(name, nested) for name in (kingston.MEM, kingston.OUT) for nested in (False, True)})
        # The versions of the rules differ on some of these flows.
        self.assertNotEqual(texts[1], texts[3])
        self.assertNotEqual(texts[2], texts[3])
        self.assertEqual(texts[3], texts[4])  # The scheduling rules are unchanged.

    def test_untouched_releases(self):
        """Lean checks an older file with the branch structure of its release, and with no other."""
        from llvqm import recheck_build
        for version, name, rules in [("v0.1.1", "retest", 1), ("v0.1.2", "empty-if", 2)]:
            fixture = ROOT/"tests/fixtures"/version/name
            saved = json.loads((fixture/"manifest.json").read_bytes())
            with self.subTest(version=version), patch.object(kingston, "exact", wraps=kingston.exact) as spy:
                self.assertEqual(recheck_build(saved, fixture)["rechecked"], 1)
                (program, data, _), options = spy.call_args
                self.assertEqual(options, dict(rules=rules))
                text = data.decode()
                self.assertEqual(text, (fixture/"kingston.qasm").read_text())
                self.assertFalse(refused(program, text, rules=rules))
                for other in (None, 3, 4):
                    with self.assertRaisesRegex(Error, "text of the exact target"):
                        lean(program, text, rules=other)
                for unknown in (0, 5):
                    with self.assertRaisesRegex(Error, "unknown version of the build rules"):
                        lean(program, text, rules=unknown)

    def test_codec_requires_lean(self):
        data = self.text.encode()
        verify(self.p, CODEC, data)
        with patch.object(kingston, "kernel_check", side_effect=Error("refused")):
            with self.assertRaisesRegex(Error, "refused"):
                verify(self.p, CODEC, data)
        # The Python reader accepts another spacing. It is still not the checked text.
        spaced = data.replace(b"cz $0, $1;", b"cz $0,$1;")
        self.assertEqual(read(spaced), read(data))
        with self.assertRaisesRegex(Error, "text of the exact target"):
            verify(self.p, CODEC, spaced)
        # The register layout behind the readout is the one that Lean used.
        layout = kingston._layout
        with patch.object(kingston, "_layout", lambda ir: (*layout(ir)[:2], 0)):
            with self.assertRaisesRegex(Error, "readback"):
                kingston.exact(self.p, data, None)
