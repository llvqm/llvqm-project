"""Control flow aware cost and physical gate-set checks."""
import math
import threading
from time import perf_counter_ns


# Structural priorities, with no assumed calibration or gate durations. The
# same order applies to logical candidates and to the actual routed gates.
TUNINGS = {
    "kingston": ("path_multi_qubit_max", "non_rz_gates", "path_depth_bound"),
    "forte": ("path_multi_qubit_max", "gates", "path_depth_bound"),
    "h2": ("path_depth_bound", "path_multi_qubit_max", "gates"),
}


def static_size(ir):
    """Count the terminator of every block once, including a constant return."""
    return sum(1 + len(b["ops"]) for b in ir["blocks"])


def candidate_metrics(ir, objective):
    counts = metrics(ir)
    if objective == "kingston":
        counts["non_rz_gates"] = counts["gates"] - sum(
            op["name"] == "rz" for block in ir["blocks"] for op in block["ops"])
    return counts


def metrics(ir):
    """One backward dynamic-programming step per checked DAG block."""
    depths, worst, worst_multi = [], [], []
    gates = doubles = multi = measurements = 0
    for b in ir["blocks"]:
        times = {}
        local = local_multi = 0
        for op in b["ops"]:
            wires = op["wires"]
            name = op["name"]
            end = max((times.get(q, 0) for q in wires), default=0) + (name != "barrier")
            for q in wires:
                times[q] = end
            if name == "measure":
                measurements += 1
            elif name not in ("barrier", "reset"):
                gates += 1
                local += len(wires) == 2
                local_multi += len(wires) >= 2
        multi += local_multi
        doubles += local
        children = () if b["test"] == -1 else (b["one"], b["zero"])
        depths.append(max(times.values(), default=0) + max((depths[i] for i in children), default=0))
        worst.append(local + max((worst[i] for i in children), default=0))
        worst_multi.append(local_multi + max((worst_multi[i] for i in children), default=0))
    return {"qubits": ir["qubits"], "blocks": len(depths), "gates": gates,
            "two_qubit": doubles, "multi_qubit": multi, "measurements": measurements,
            "path_two_qubit_max": worst[-1], "path_multi_qubit_max": worst_multi[-1],
            "path_depth_bound": depths[-1],
            "cost": gates + 2*multi + depths[-1]}


# A rotation about Z is a change of frame on IBM hardware and costs no pulse.
PULSES = {"kingston": ("sx", "x"), "forte": ("gpi", "gpi2")}


def device_metrics(device, ir, objective=None):
    """Add the number of one-qubit pulses on a device with a native gate set."""
    result = candidate_metrics(ir, objective)
    if device in PULSES:
        result["pulses"] = sum(op["name"] in PULSES[device] for b in ir["blocks"] for op in b["ops"])
    return result


def _memory_reader():
    """Return a sampler scoped to this process and its current descendants."""
    import psutil
    try:
        root = psutil.Process()
    except psutil.Error as exc:
        raise OSError(str(exc)) from exc

    def rss():
        try:
            total = root.memory_info().rss
            for child in root.children(recursive=True):
                try:
                    total += child.memory_info().rss
                except psutil.NoSuchProcess:
                    continue
            return total
        except psutil.Error as exc:
            raise OSError(str(exc)) from exc
    return rss


class Compilation:
    """Collect observations without adding nondeterminism to rewrite records."""
    def __init__(self, interval=0.02):
        if not math.isfinite(interval) or interval <= 0:
            raise ValueError("positive memory sampling interval required")
        self.interval = interval
        self.stop = threading.Event()
        self.passes = []
        self.peak = self.reason = self.worker = self.elapsed = None

    def _sample(self):
        try:
            value = self.reader()
            if value <= 0:
                raise OSError("positive resident memory reading unavailable")
            self.peak = max(self.peak or 0, value)
        except (OSError, RuntimeError) as exc:
            self.reason = str(exc) or type(exc).__name__
            self.stop.set()

    def _observe(self):
        while not self.stop.wait(self.interval):
            self._sample()

    def __enter__(self):
        if self.stop.is_set() or self.worker:
            raise RuntimeError("create one Compilation per measurement")
        self.start = perf_counter_ns()
        try:
            self.reader = _memory_reader()
            self._sample()
            if not self.stop.is_set():
                thread = threading.Thread(target=self._observe, daemon=True)
                thread.start()
                self.worker = thread
        except (ImportError, OSError, RuntimeError) as exc:
            self.reason = str(exc) or type(exc).__name__
        return self

    def __exit__(self, *_):
        self.stop.set()
        if self.worker:
            self.worker.join()
            if self.reason is None:
                self._sample()
        self.elapsed = perf_counter_ns()-self.start

    def report(self):
        return dict(elapsedNs=self.elapsed, passes=self.passes,
                    peakRssBytes=self.peak if self.reason is None else None,
                    memory=dict(method="sampled-process-tree-rss", intervalSeconds=self.interval,
                                unavailable=self.reason))


def check_isa(ir, isa):
    errors, unknown = [], []
    if ir["qubits"] > isa["qubits"]:
        errors.append("qubit count exceeds target")
    gates = isa["gates"]
    for i, b in enumerate(ir["blocks"]):
        if b["test"] >= 0 and not isa.get("feedback", False):
            errors.append(f"block {i}: feedback unsupported")
        for op in b["ops"]:
            if op["name"] == "barrier":
                continue
            name = op["name"]
            desc = f"{i}: {name} {op['wires']}"
            if name not in gates:
                errors.append(desc + " unsupported")
                continue
            allowed = gates[name]
            if allowed is None:
                unknown.append(desc + " undeclared placement")
                continue
            if allowed != "*" and op["wires"] not in allowed:
                errors.append(desc + " invalid placement")
            for arg, limits in zip(op["angles"], isa.get("bounds", {}).get(name, [])):
                if limits is None:
                    unknown.append(desc + " missing angle bound")
                    continue
                try:
                    x = float(arg)
                    if not math.isfinite(x) or not limits[0] <= x <= limits[1]:
                        errors.append(desc + " angle outside bounds")
                except ValueError:
                    unknown.append(desc + " unresolved angle")
    return dict(status=1 if errors else 3 if unknown else 0, violations=errors, undecided=unknown)
