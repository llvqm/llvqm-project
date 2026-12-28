"""A common, per-invocation build for the CLI and Python callers."""
from pathlib import Path
import secrets

from . import control_device, kingston
from .artifacts import Artifacts, Verified, compare, recheck
from .core import (Error, FOLD_PASSES, check, default_passes, digest, kernel, read_program, same_file,
                   replay, samples_for, trace, trace_steps)
from .metrics import Compilation, device_metrics, metrics
from .native import contract, lower, realization, residual_scalar, theorem_for
from .profiles import DEVICES, UnknownCapability, profile
from .search import (CODECS, DEFAULT_BUDGET, TRANSFORMATION, check_capacity, diagnostic, evidence, not_tried,
                     options, proposals, rank, ranking_order, search, transformation_fields)


BUILD_SCHEMA = "llvqm.build/4"
LEGACY_SCHEMA = "llvqm.build/1"
# The kernel rebuilds a manifest with the rules of the release that wrote it.
RULES = {LEGACY_SCHEMA: 1, "llvqm.build/2": 2, "llvqm.build/3": 3, BUILD_SCHEMA: 4}


def devices(targets):
    if targets is None or targets == "all":
        return list(DEVICES)
    names = [targets] if isinstance(targets, str) else list(targets)
    if names == ["all"]:
        return list(DEVICES)
    if not names or len(set(names)) != len(names) or any(name not in DEVICES for name in names):
        raise Error("specify all or distinct devices from kingston, forte, h2")
    return names


def aggregate(states):
    """Definite failure takes precedence over an unverified capability."""
    states = list(states)
    if not states or any(type(s) is not int or s not in (0, 1, 3) for s in states):
        raise Error("incomplete device verdicts")
    return 1 if 1 in states else 3 if 3 in states else 0


def family_info(src):
    """This records source translation validation, independently of device checks."""
    if "family" not in src and "familyHash" not in src:
        return None
    info = src.get("family")
    if (not isinstance(info, dict) or set(info) != {"entry", "status"}
            or info["entry"] not in ("coherent", "measured")
            or info["status"] not in ("unproved", "reference-checked")
            or src.get("familyHash") != digest([src["hash"], info])):
        raise Error("inconsistent family reference status")
    return info


def _checked(ir):
    return check(ir, "--llqir2") if isinstance(ir, dict) and ir.get("format") == "llvqm.ir/2" else kernel(ir)


def _control(src, bindings, inputs, lines, timings, *, warnings=None, arch=None):
    """Validate pre-optimization obligations, then check the selected schedule."""
    ir = src["ir"]
    original = control_device.schedule(ir, bindings, inputs, lines, arch=arch)
    if warnings:
        warnings.scan(original["schedule"], src["name"], control_device.positions(original, lines))
        warnings.finish()
    info, optimized, origins = _optimize(ir, timings, lines=lines)
    plan = (original if ir == optimized else
            control_device.schedule(optimized, bindings, inputs, lines, source=ir, arch=arch))
    plan["origins"] = origins
    return info, optimized, plan


def _input(source, entry, fmt, paths, *, arch=None):
    if isinstance(source, dict):
        if entry is not None or fmt is not None:
            raise Error("entry and input format require a source file")
        ir = _checked(source)
        return dict(name="<IR>", ir=ir, hash=digest(ir), locations=[])
    sites, arguments = {}, []
    if entry is not None:
        arguments.extend(["--entry", entry])
    if fmt is not None:
        arguments.extend(["--from", fmt])
    from .archive import LibraryPaths
    if isinstance(paths, LibraryPaths):
        arguments.extend(paths.flags)
    else:
        paths = list(paths)
    for directory in paths:
        arguments.extend(["-I", str(directory)])
    family = {}
    from .control import ControlSource
    from .debug_info import read_info
    ir = read_program(source, entry, fmt, paths, locations=sites, family=family, verify_only=True)
    if isinstance(ir, ControlSource):
        selection = ir.inspect(build=True)
        sites.update(ir.locations(selection))
        if selection["hosts"]:
            control_device.schedule(selection["layout"], [], {}, sites, arch=arch)
        ir = ir.portable(selection)
    elif ir["format"] == "llvqm.ir/2" and str(source) != "-":
        if info := read_info(source, expected=ir):
            sites.update({(p["block"], p["instruction"]): p for p in info["locations"]})
    src = dict(name=str(source), ir=ir, hash=digest(ir), arguments=arguments,
               locations=[dict(point, block=i, instruction=j) for (i, j), point in sites.items()])
    if family:
        src.update(family=family, familyHash=digest([src["hash"], family]))
        family_info(src)
    return src


def _omitted(rules, passes):
    """The default passes that did not exist yet when a manifest was written."""
    if rules >= 3:
        return ()
    return FOLD_PASSES[2:] if any(name in FOLD_PASSES for name in passes) else FOLD_PASSES


def _optimize(ir, timings, *, omit=(), lines=None):
    from .debug_info import _advance, _locations_after, _origins
    measure = metrics
    if ir["format"] == "llvqm.ir/2":
        from .control_opt import metrics as measure
    optimized, records, rewrites = ir, [], []
    origins = _origins(ir, lines or {})
    passes = default_passes(ir, omit=omit, check_original=True)
    for current, record in trace_steps(ir, passes, timings=timings):
        origins, edits = _advance(optimized, current, record, origins)
        records.append(record)
        rewrites.extend(edits)
        optimized = current
    compare(optimized, replay(ir, records))
    if lines is not None:
        lines.clear()
        lines.update(_locations_after(origins, include_origins=True))
    return dict(before=measure(ir), after=measure(optimized), passes=passes, trace=records,
                replay="checked", rewrites=rewrites, result=digest(optimized)), optimized, origins


def _execute(src, optimized, bindings, seed, samples, jit, max_qubits):
    from .debug import Debugger
    draws = samples_for(src["ir"], samples, seed)
    session = Debugger._from_input(src, draws, bindings=bindings, max_qubits=max_qubits,
                                   max_amplitudes=0)
    comparison = session.compare(jit=jit)
    final = comparison["stages"][-1]
    compare(final["hash"], digest(optimized))
    data = dict(samples=draws, original=session.result, optimized=final["lean"]["result"],
                matches=comparison["matches"], comparison=comparison)
    if jit:
        data["jit"] = final["jit"]["result"]
    return data


def _failure(exc, stage):
    from .diagnostics import LocatedError
    if isinstance(exc, LocatedError):
        # These errors precede the per-device search. Their message already
        # names the requested targets, so keep them in the input diagnostics.
        issues = [dict(code=issue.code, message=issue.message, severity=issue.level,
                       suggestion=issue.hint, locations=issue.points,
                       **{k: issue.context[k] for k in ("block", "instruction") if k in issue.context})
                  for issue in exc.issues]
        return dict(status=1, verdict="error", diagnostics=issues)
    diag = diagnostic(exc, stage)
    if stage in {"input", "output"} and isinstance(exc, OSError):
        diag.update(severity="error", suggestion="Check the file path and permissions.")
    elif stage == "simulation" and diag["code"] == "simulation":
        diag.update(suggestion="Check the draws, simulation width, bindings and local LLVM tools.")
    elif not isinstance(exc, (Error, ImportError, FileNotFoundError)):
        diag.update(severity="error")
    return dict(status=3 if diag["severity"] == "unverified" else 1,
                verdict=diag["severity"], diagnostics=[diag])


def _artifact_name(name, global_phase):
    return name + (".projective" if global_phase == "projective" else "") + CODECS[name].suffix


def _rebuild(ir, bindings, data, row, global_phase, rules=None, *, objective=None):
    """Lower one accepted proposal again and compare everything recorded about it."""
    plan = row["plan"]
    optimized, history = trace(ir, plan["passes"])
    prefix = 0
    if global_phase == "projective" and "residualScalar" not in row:
        # Older builds either kept every gate or removed one scalar suffix of
        # nine gates per wire. This length is only a hint. Lean reconstructs
        # every retained instruction and independently checks all omitted ones.
        prefix = sum(op["name"] != "measure" for op in optimized["blocks"][0]["ops"])
        if row["equivalence"]["residual"]["zeta8Exponent"]:
            prefix = max(0, prefix - 9*optimized["qubits"])
    rebuilt = lower(ir, data, bindings, labels=plan["placement"], alternate=plan["alternate"],
                    retain=plan["retain"], reverse=plan["reverse"], passes=plan["passes"],
                    optimized=optimized, global_phase=global_phase, phase_spare=plan.get("phaseSpare", False),
                    lookahead=plan.get("lookahead", False), projective_prefix=prefix, rules=rules)
    rebuilt["trace"] = history
    cost = device_metrics(data["device"], rebuilt["program"]["flow"], objective)
    if rules in (1, 2):
        cost.pop("pulses", None)
    compare(cost, row["metrics"], "$.metrics")
    for key in ("allocation", "phase", "equivalence", "theorem"):
        compare(rebuilt[key], row[key], f"$.{key}")
    compare(int(rebuilt["program"]["ancilla"] is not None), row["ancillas"], "$.ancillas")
    return rebuilt


def _reconstruct(ir, bindings, data, winner, candidate, global_phase, rules=None, *, objective=None):
    """Rebuild the selected proposal before publication and again during verification."""
    rebuilt = _rebuild(ir, bindings, data, winner, global_phase, rules, objective=objective)
    compare(rebuilt, candidate)
    return rebuilt


def _device(ir, name, store, bindings, seed, budget, objective, timings, lines, global_phase,
            control=None, cost=None, *, physical_only=False, inputs=None, origins=None):
    data = profile(name)
    if ir["format"] != "llvqm.ir/1":
        control = control or control_device.schedule(ir, bindings, inputs, lines, arch=name)
        if origins:
            control["origins"] = origins
        ir = control["schedule"]
        lines = control_device.positions(control, lines or {})
        physical_only = True
    elif inputs is not None:
        raise Error("--inputs requires a version 2 device program")
    local = []
    try:
        selection = search(ir, data, store, bindings=bindings, seed=seed, budget=budget,
                           objective=objective, timings=local, lines=lines, global_phase=global_phase,
                           physical_only=physical_only, cost=cost, control=control)
    finally:
        timings.extend(dict(device=name, **row) for row in local)
    report = selection.report
    result = dict(device=name, backend=data["backend"], revision=data["revision"],
                  profileHash=digest(data), sources=data["sources"], search=report,
                  status=report["status"], verdict=report["verdict"], diagnostics=[])
    if control is not None or origins:
        control_device.locate(control, report, lines, origins)
    if control is not None:
        result["control"] = control["record"]
    if report["status"]:
        # Report a common cause once. Placement-specific details stay with
        # the candidate that failed, including when none qualified.
        errors = [row["diagnostic"] for row in report["candidates"]]
        if all(item == errors[0] for item in errors):
            result["diagnostics"].append(errors[0])
        elif all(item["code"] == "phase-limit" for item in errors):
            note = f"All {len(errors)} candidates exceed the phase limit. Candidate #0 {errors[0]['message']}"
            result["diagnostics"].append(dict(errors[0], message=note))
        else:
            codes = sorted({item["code"] for item in errors})
            result["diagnostics"].append(dict(
                code="candidates", severity=report["verdict"],
                message=f"No checked candidate in {len(errors)} attempts ({', '.join(codes)}).",
                suggestion="Inspect individual candidate diagnostics in the report or JSON output."))
        return result
    ordered = rank(report["candidates"], objective, global_phase=global_phase)
    winner = (ordered[0] if cost is None else
              next((row for row in ordered if row["id"] == report["selected"]), None))
    if (winner is None or winner["id"] != report["selected"]
            or selection.result is None or selection.receipt is None):
        raise Error("missing selected candidate")
    candidate = _reconstruct(ir, bindings, data, winner, selection.result, global_phase, objective=objective)
    receipt = selection.receipt
    compare(winner["evidence"], evidence(ir, bindings, data, winner["plan"], candidate, receipt, global_phase))
    result["transformation"] = candidate
    result["artifact"] = store.publish(receipt, _artifact_name(name, global_phase))
    return result


_ERRORS = (ValueError, ImportError, OSError, LookupError, RuntimeError, TypeError, ArithmeticError)


def build(source, *, targets="all", output_dir="llvqm-build", entry=None, fmt=None, paths=(),
          bindings=(), objective="two-qubit", budget=DEFAULT_BUDGET, seed=0, samples=None,
          simulate=False, jit=False, max_qubits=20, report=None, report_paths=(), global_phase="exact",
          warnings=None, inputs=None, cost=None):
    """Check each selected device and keep only accepted files in a fresh directory."""
    if (report is not None and not isinstance(source, dict) and str(source) != "-"
            and same_file(source, report)):
        raise Error("cannot replace the input with a report")
    if report_paths and report is None:
        raise Error("report paths require a report destination")
    names = devices(targets)
    options(objective, budget, seed)
    theorem_for(global_phase)
    if type(max_qubits) is not int or max_qubits < 0:
        raise Error("nonnegative qubit limit required")
    bindings = [list(item) for item in (bindings.items() if isinstance(bindings, dict) else bindings)]
    if any(len(item) != 2 or any(not isinstance(v, str) for v in item) for item in bindings):
        raise Error("expected parameter and exact angle string pairs")
    result = dict(schema=BUILD_SCHEMA, globalPhase=global_phase, maxQubits=max_qubits,
                  targets=names, bindings=bindings, devices={},
                  files=[], diagnostics=[], directory=None)
    with Compilation() as observations:
        stage = "input"
        statuses = []
        try:
            arch = ", ".join(names)
            src = _input(source, entry, fmt, paths, arch=arch)
            result["input"] = src
            ir = src["ir"]
            lines = {(p["block"], p["instruction"]): p for p in src["locations"]}
            stage = "optimization"
            control = None
            if ir["format"] == "llvqm.ir/2":
                result["inputs"] = {} if inputs is None else inputs
                result["optimization"], optimized, control = _control(
                    src, bindings, inputs, lines, observations.passes, warnings=warnings, arch=arch)
            else:
                if inputs is not None:
                    raise Error("--inputs requires a version 2 device program")
                if warnings:
                    warnings.scan(ir, src["name"], lines)
                    warnings.finish()
                result["optimization"], optimized, _ = _optimize(ir, observations.passes)
            if samples is not None or simulate or jit:
                try:
                    if control:
                        execution = control_device.execution(ir, optimized, control, samples, seed, jit, max_qubits)
                    else:
                        execution = _execute(src, optimized, bindings, seed, samples, jit, max_qubits)
                    result["execution"] = execution
                    if not execution["matches"]:
                        raise Error("sampled execution differs, compare the measurement traces")
                except _ERRORS as exc:
                    failure = _failure(exc, "simulation")
                    result["diagnostics"].extend(failure["diagnostics"])
                    statuses.append(failure["status"])
            stage = "output"
            root = Path(output_dir)
            root.mkdir(parents=True, exist_ok=True)
            # Apply the caller's umask to the publication directory. Artifacts
            # still stages partial and rejected files in its own private directory.
            folder = root.resolve() / ("run-" + secrets.token_hex(12))
            folder.mkdir(mode=0o755)
            result["directory"] = str(folder)
            with Artifacts(folder) as store:
                for name in names:
                    try:
                        item = _device(ir, name, store, bindings, seed, budget, objective,
                                       observations.passes, lines, global_phase, control, cost)
                    except Exception as exc:
                        # A device adapter can raise its own exception type. Always
                        # finish the remaining devices, including on adapter failures.
                        item = dict(device=name, **_failure(exc, "device"))
                    result["devices"][name] = item
                    statuses.append(item["status"])
                    if not item["status"]:
                        result["files"].append(item["artifact"]["file"])
                    else:
                        # Only report reasons supporting this device verdict. A trial
                        # with a known violation cannot rule out an unverified plan.
                        result["diagnostics"].extend(
                            dict(d, device=name) for d in item["diagnostics"]
                            if (d["severity"] == "unverified") == (item["status"] == 3))
            if not result["files"]:
                folder.rmdir()
                result["directory"] = None
        except _ERRORS as exc:
            failure = _failure(exc, stage)
            result["diagnostics"].extend(failure["diagnostics"])
            statuses.append(failure["status"])
        result["status"] = aggregate(statuses)
        result["verdict"] = {0: "checked", 1: "failed", 3: "unverified"}[result["status"]]
    result["performance"] = observations.report()
    if report is not None and not (warnings and warnings.errors):
        from .report import write_report
        try:
            result["report"] = str(write_report(result, report, paths=report_paths, max_qubits=max_qubits))
        except _ERRORS as exc:
            failure = _failure(exc, "report")
            result["diagnostics"].extend(failure["diagnostics"])
            status = aggregate([result["status"], failure["status"]])
            result.update(status=status, verdict="failed" if status == 1 else "unverified")
    return result


def describe(result):
    title = f"LLVQM {result['verdict']}  {len(result['files'])}/{len(result['targets'])} devices"
    lines = [title, f"  Global phase requested {result['globalPhase']}"]
    if "optimization" in result:
        opt = result["optimization"]
        a, b = opt["before"], opt["after"]
        lines.append(f"  Gates {a['gates']} → {b['gates']}   Depth bound "
                     f"{a['path_depth_bound']} → {b['path_depth_bound']}   Replay {opt['replay']}")
    if "execution" in result:
        shot = result["execution"]
        bits = "".join("1" if v else "0" for v in shot["optimized"]["bits"])
        sources = "Lean and LLVM JIT" if "jit" in shot else "Lean"
        label = "matched" if shot["matches"] else "differed"
        lines.append(f"  Local {sources}  {bits}  {shot['optimized']['draws']} draws  {label}")
    for name, item in result["devices"].items():
        if item["status"] == 0:
            report = item["search"]
            best = report["candidates"][report["selected"]]
            eq = best["equivalence"]
            lines.append(f"  {name}  checked  {item['artifact']['file']}  "
                         f"{eq['effective']} ({eq['scope']})  "
                         f"max 2Q {best['metrics']['path_two_qubit_max']}  "
                         f"depth ≤ {best['metrics']['path_depth_bound']}  "
                         + (f"1Q pulses {best['metrics']['pulses']}  " if "pulses" in best["metrics"] else "") +
                         f"phase wires {best['ancillas']}  "
                         f"phase correction {best['phase']['gates']}/{best['metrics']['gates']} gates, "
                         f"{best['phase']['two_qubit']}/{best['metrics']['two_qubit']} 2Q  "
                         f"candidate #{best['id']}  {report['eligible']}/{report['tried']} eligible")
            if eq["effective"] == "projective":
                scalar = residual_scalar(eq["residual"], item["transformation"]["realization"]["stage"])
                lines.append(f"    U = {scalar} V"
                             "  Restore and verify the scalar before coherent reuse.")
            if cost := report.get("cost"):
                lines.append("    " + _estimate(cost))
        else:
            lines.append(f"  {name}  {item['verdict']}")
        for issue in item["diagnostics"]:
            lines.append(f"    {issue['message']}  {issue['suggestion']}")
        for skipped in item.get("search", {}).get("notTried", ()):
            lines.append("    Not tried (budget): the same plan with one clean spare wire for the phase correction. "
                         f"--budget {skipped['budget']} includes it.")
    for issue in result["diagnostics"]:
        if "device" in issue:
            continue
        lines.append(f"  {issue['message']}  {issue['suggestion']}")
    if result["files"]:
        lines.append(f"  Output  {result['directory']}")
    if result.get("report"):
        lines.append(f"  Report  {result['report']}")
    return "\n".join(lines)


def _estimate(cost):
    score = cost["scores"][str(cost["selected"])]["estimatedCost"]
    return (f"Estimated cost {score}  priority {cost['priority']}  "
            f"structural order {cost['structuralOrder']}  estimated order {cost['estimatedOrder']}")


def _recheck_device(ir, bindings, item, folder, global_phase, *, omit, rules, control=None):
    name = item["device"]
    data = profile(name)
    try:
        check_capacity(ir, data)
    except Error as exc:
        raise Error(f"inconsistent build manifest: {exc}") from exc
    report = item["search"]
    if (item["profileHash"] != digest(data) or report["revision"] != data["revision"]
            or item["revision"] != data["revision"] or item["backend"] != data["backend"]
            or item["sources"] != data["sources"] or report["device"] != name
            or item["verdict"] != "checked" or report["status"] != 0 or report["verdict"] != "checked"):
        raise Error("stale or inconsistent hardware profile")
    compare(global_phase, report["globalPhase"])
    options(report["objective"], report["budget"], report["seed"])
    trials = report["candidates"]
    # Older manifests ranked by wire count before comparing physical costs.
    legacy = not control and bool(trials) and "phaseSpare" not in trials[0]["plan"]
    compare(ranking_order(report["objective"], legacy=legacy), report["order"])
    plans = list(proposals(ir, data, report["budget"], report["seed"], bindings=bindings,
                           global_phase=global_phase, legacy=legacy, omit=omit, rules=rules,
                           physical_only=control is not None, calibrated="cost" in report,
                           lookahead=bool(control) or any("lookahead" in r["plan"] for r in trials)))
    compare(plans, [r["plan"] for r in trials])
    compare(list(range(len(plans))), [r["id"] for r in trials])
    for row in trials:
        if row["status"] != 0:
            continue
        eq = row["equivalence"]
        residual = eq["residual"] if global_phase == "projective" else None
        compare(contract(global_phase, row["theorem"], residual, row["phase"]), eq)
        if "residualScalar" in row:
            compare(residual_scalar(eq["residual"], realization(ir)["stage"]), row["residualScalar"])
        compare(digest(eq), row["evidence"]["fields"]["equivalence"])
        compare(digest(row["evidence"]["fields"]), row["evidence"]["sha256"])
    ordered = rank(trials, report["objective"], global_phase=global_phase, legacy=legacy)
    compare(report["tried"], len(plans))
    compare(report["eligible"], len(ordered))
    winner = next((r for r in ordered if r["id"] == report["selected"]), None)
    if winner is None:
        raise Error("unverified or inconsistent winner")
    if rules >= 3:
        compare(not_tried(ir, data, plans, report["budget"], bindings=bindings, global_phase=global_phase, rules=rules),
                report["notTried"], "$.notTried")
    programs = {}
    for row in ordered:
        if row is winner:
            continue
        # The ranking relies on these costs too. Their files were not kept.
        try:
            rebuilt = _rebuild(ir, bindings, data, row, global_phase, rules, objective=report["objective"])
            compare(transformation_fields(ir, bindings, data, row["plan"], rebuilt),
                    {k: v for k, v in row["evidence"]["fields"].items() if k in TRANSFORMATION}, "$.evidence")
            if "cost" in report:
                programs[row["id"]] = rebuilt["program"]
        except UnknownCapability as exc:
            raise UnknownCapability(f"candidate #{row['id']}: {exc}") from exc
        except Error as exc:
            raise Error(f"candidate #{row['id']}: {exc}") from exc
    plan = winner["plan"]
    candidate = item["transformation"]
    rebuilt = _reconstruct(ir, bindings, data, winner, candidate, global_phase, rules,
                           objective=report["objective"])
    if "cost" in report:
        from .profile_cost import recheck as recheck_cost
        programs[winner["id"]] = rebuilt["program"]
        source = control or dict(ir=ir)
        ordered = recheck_cost(report, source["ir"], bindings, data, ordered, programs,
                               labels=source.get("labels"), inputs=source.get("inputs"))
    compare(list(range(1, len(ordered)+1)), [r["rank"] for r in ordered])
    if ordered[0] is not winner:
        raise Error("unverified or inconsistent winner")
    codec = kingston.codec(rules) if name == "kingston" else CODECS[name]
    path = folder/_artifact_name(name, global_phase)
    # Changed bytes with an updated receipt contradict the winning candidate,
    # whether or not the installed tools can read the file.
    compare(winner["evidence"]["fields"]["artifact"], item["artifact"]["sha256"], "$.artifact.sha256")
    if codec.tools:
        # A changed receipt is a manifest error even if the installed tools differ.
        compare(winner["evidence"]["fields"]["tools"], digest(item["artifact"]["tools"]))
    info = recheck(rebuilt["program"], codec, path, item["artifact"])
    compare(dict(proof="checked", constraints="checked", **info["checks"]), winner["checks"])
    compare(evidence(ir, bindings, data, plan, rebuilt, Verified(path, **info), global_phase), winner["evidence"])


def recheck_build(result, directory=None):
    """Reconstruct selected candidates and inspect their original bytes without writing."""
    try:
        if result["schema"] not in RULES:
            raise Error("invalid build schema")
        rules = RULES[result["schema"]]
        if result["schema"] == LEGACY_SCHEMA and "globalPhase" not in result:
            raise Error("llvqm.build/1 lacks phase evidence. For a v0.1.0 manifest, "
                        "use the v0.1.0 verify-build command with the original artifacts. "
                        "For newer builds, restore the complete manifest.")
        global_phase = result["globalPhase"]
        theorem_for(global_phase)
        ir = _checked(result["input"]["ir"])
        compare(digest(ir), result["input"]["hash"])
        family_info(result["input"])
        omit = _omitted(rules, result["optimization"]["passes"])
        control = None
        if ir["format"] == "llvqm.ir/2":
            if rules < 3:
                raise Error("unsupported version 2 build manifest")
            lines = {(p["block"], p["instruction"]): p for p in result["input"]["locations"]}
            optimization, _, control = _control(result["input"], result["bindings"], result["inputs"],
                                                lines, None)
            ir = control["schedule"]
        else:
            if "inputs" in result:
                raise Error("unexpected control inputs in a version 1 build")
            optimization, _, _ = _optimize(ir, None, omit=omit)
        # llvqm.build/1 predates explanatory source ranges. Keep all original
        # replay fields mandatory, and recheck the new ranges whenever present.
        if not control and "rewrites" not in result["optimization"]:
            optimization.pop("rewrites")
        compare(optimization, result["optimization"])
        names = devices(result["targets"])
        if set(names) != set(result["devices"]):
            raise Error("incomplete device set")
        location = directory if directory is not None else result["directory"]
        files, states, unverified = [], [], None
        for name in names:
            item = result["devices"][name]
            if item["device"] != name or (item["status"] == 0) != ("artifact" in item):
                raise Error("inconsistent device status or artifact")
            if control and "search" in item:
                compare(control["record"], item["control"], "$.control")
            elif "control" in item:
                raise Error("unexpected device control record")
            if not item["status"]:
                if not location:
                    raise Error("missing artifact directory")
                files.append(_artifact_name(name, global_phase))
                try:
                    _recheck_device(ir, result["bindings"], item, Path(location), global_phase,
                                    omit=omit, rules=rules, control=control)
                except UnknownCapability as exc:
                    # A definite failure of another device takes precedence.
                    unverified = unverified or exc
            states.append(item["status"])
        states.extend(3 if issue["severity"] == "unverified" else 1 for issue in result["diagnostics"])
        compare(files, result["files"])
        compare(aggregate(states), result["status"])
        compare({0: "checked", 1: "failed", 3: "unverified"}[result["status"]], result["verdict"])
        if unverified:
            raise unverified
        return dict(status=result["status"], files=files, rechecked=len(files))
    except (LookupError, TypeError, AttributeError) as exc:
        raise Error(f"incomplete build evidence: {exc}") from exc
