"""Device output for the compiler driver. All targets use pinned offline profiles."""
import json
from pathlib import Path
import tempfile

from .artifacts import Artifacts
from .build import _device, _estimate
from .core import ROOT, Error, UnknownCapability
from .driver import report
from .profiles import DEVICES
from .search import CODECS


# Physical search is independent of the logical passes allowed by -O.
BUDGETS = {0: 3, 1: 4, 2: 6, 3: 10, "g": 3, "s": 6, "z": 10, None: 3}


def add_tune(parser, default="generic"):
    parser.add_argument("-mtune", choices=("generic", *DEVICES), default=default,
                        help="choose the optimization cost model (default: " + (default or "-march") + ")")


def add_options(parser):
    parser.add_argument("-march", choices=("generic", *DEVICES), default="generic",
                        help="generate a checked device file (generic builds the local simulator)")
    add_tune(parser, default=None)


def default_output(arch):
    return Path("a" + (CODECS[arch].suffix if arch else ".out"))


def check_output(files, output):
    if str(output) == "-" or output.suffix.lower() in (".llq", ".llc", ".lean", ".oq", ".aq", ".olean", ".llqir", ".llcir"):
        raise Error("expected a named device output, use -S for intermediate representations")
    if output.is_dir() or any(output.resolve() == p.resolve() for p in files):
        raise Error(f"device output conflicts with a directory or input: {output}")
    if output.resolve() in {(ROOT/"profiles"/(name + ".json")).resolve() for name in DEVICES}:
        raise Error("cannot overwrite a pinned device profile")


def report_selection(arch, tune, level, policy, inputs, cost):
    """Describe the same target and inputs for preview and execution."""
    report("device", f"-march={arch}", f"-mtune={tune}", policy or f"-O{level}", "--budget", BUDGETS[level])
    if inputs is not None:
        report("device", "--inputs", json.dumps(inputs, ensure_ascii=False, sort_keys=True, separators=(",", ":")))
    if cost:
        report("placement", "--calibration", cost.calibration, "--noise-model", cost.noise_model,
               "--profile-use", cost.profile_use, *(["--prefer-estimated"] if cost.prefer_estimated else []))


def emit(ir, arch, tune, level, keep=None, *, info=None, policy=None, inputs=None, cost=None):
    """Select among checked placements of exactly the driver's chosen circuit."""
    budget = BUDGETS[level]
    objective = "two-qubit" if tune == "generic" else tune
    report_selection(arch, tune, level, policy, inputs, cost)
    with tempfile.TemporaryDirectory() as tmp, Artifacts(tmp) as store:
        from .debug_info import _locations_after
        from .diagnostics import LocatedError, from_device
        sites = _locations_after(info.origins, include_origins=True) if info else None
        item = _device(ir, arch, store, [], 0, budget, objective, [], sites, "exact",
                       physical_only=True, inputs=inputs, cost=cost, origins=info.origins if info else None)
        if item["status"]:
            unknown = item["status"] == 3
            failure = UnknownCapability if unknown else Error
            # Mixed failures can contain both a disconnected proposal and a
            # missing tool. Report the reason supporting the overall status.
            issues = [row["diagnostic"] for row in item["search"]["candidates"]
                      if row["status"] == item["status"]]
            unique = [issue for i, issue in enumerate(issues) if issue not in issues[:i]]
            if not unknown:
                raise LocatedError(*(from_device(issue, arch) for issue in unique))
            if any(issue.get("locations") for issue in unique):
                reason = LocatedError(*(from_device(issue, arch) for issue in unique), show_level=False)
                raise failure(str(reason))
            messages = dict.fromkeys(issue["message"] for issue in issues)
            tips = dict.fromkeys(issue["suggestion"] for issue in issues)
            raise failure(f"{arch}: " + " · ".join(messages) + "\n" + " ".join(tips))
        receipt = item["artifact"]
        search = item["search"]
        winner = search["candidates"][search["selected"]]
        report("selected", winner["id"], "of", search["tried"], item["revision"],
               *(f"{k}={winner['metrics'][k]}" for k in search["order"] if k in winner["metrics"]),
               "placement", *winner["plan"]["placement"])
        if estimate := search.get("cost"):
            report("placement", _estimate(estimate))
        if receipt["readout"]:
            report("readout", json.dumps(receipt["readout"], separators=(",", ":")))
        data = (Path(tmp)/receipt["file"]).read_bytes()
        if keep is not None:
            item.update(level=level, tune=tune)
            keep["device.json"] = (json.dumps(item, indent=2, ensure_ascii=False) + "\n").encode()
            keep[receipt["file"]] = data
        return data
