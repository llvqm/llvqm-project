import Driver.BuildMetrics
import Driver.BuildOutput
import Driver.BuildReport
import Driver.BuildText

/-! Offline multi-target builds. The common source is checked once.
A local simulation is optional. Its result cannot grant device eligibility. -/
namespace LLVQM.CLI.Offline
open Lean System

private structure Request where
  targets : Array String
  search : Device.SearchOptions
  limit : Nat
  inputs : Json
  paths : Array (Array Float)

private def request (a : Arguments) : IO Request := do
  a.oneInput
  let allowed := ["--from","--entry","-I","-L","-l","-o","--inputs","--prefer-estimated","--report",
    "--path-samples","--target","-march","--bind","--global-phase","--objective","-mtune","--budget",
    "--seed","--simulate","--samples","--jit","--max-qubits","--json"] ++ PlacementCost.pathFlags
  for (key,_) in a.options do
    checkOption (key.startsWith "-W" || allowed.contains key) s!"unrecognized arguments: {key}"
  a.choice "-march" Device.names
  a.choice "-mtune" ("generic" :: Device.names)
  a.choice "--global-phase" ["exact","projective"]
  a.choice "--objective" Device.objectives
  checkOption (!(a.has "--target" && a.has "-march")) "choose either --target or -march"
  checkOption (!(a.has "--objective" && a.has "-mtune")) "choose either --objective or -mtune"
  let names := if a.has "--target" then (a.all "--target").flatMap fun group => (group.splitOn ",").toArray
    else #[a.value "-march" "all"]
  let targets ← try devices names catch e => usage e.toString
  let objective := a.value "--objective" (a.value "-mtune" (a.value "-march" "two-qubit"))
  let budget ← a.natural "--budget" Device.defaultBudget
  checkOption (budget > 0 && budget <= Device.maxBudget) s!"--budget must be between 1 and {Device.maxBudget}"
  let search : Device.SearchOptions := {
    budget, seed := ← a.natural "--seed", phase := a.value "--global-phase" "exact",
    objective := if objective == "generic" then "two-qubit" else objective, bindings := toJson (← a.bindings)}
  let paths ← (a.all "--path-samples").mapM samples
  let files ← PlacementCost.paths a
  checkOption (paths.isEmpty || a.has "--report") "--path-samples requires --report"
  if let some dest := a.value? "--report" then
    if a.input != "-" then checkOption (!(← aliases dest a.input)) "cannot replace the input with a report"
    for file in files do
      checkOption (!(← aliases dest file)) "cannot replace a placement input with a report"
  return {targets,search,limit := ← a.natural "--max-qubits" 20,inputs := ← a.deviceInputs,paths}

private def Request.initial (q : Request) : Batch :=
  {doc := Json.mkObj [("schema",.str schema),("globalPhase",.str q.search.phase),("maxQubits",toJson q.limit),
    ("targets",toJson q.targets),("bindings",q.search.bindings),("devices",Json.mkObj []),
    ("files",.arr #[]),("directory",.null)]}

private def load (r : Runtime) (d : Diagnostics) (a : Arguments) (arch : String) : Device.Attempt Json := do
  let p ← checkedProgram r d a
  let src ← inputRecord r a p true
  if hostIR p.ir then
    let info := SourceMap.fromRows (array src "locations")
    discard <| Device.schedule r p.ir (.arr #[]) (Json.mkObj []) info none arch
  return src

private def sourceFailure (d : Diagnostics) (batch : Batch) (issue : Json) : IO Batch := do
  if !(string issue "message").isEmpty then return batch.failure issue
  let mut out := batch
  for entry in ← d.issues.get do
    if entry.level != "error" then continue
    let doc := (Device.diagnostic entry.code entry.message entry.hint entry.level).setObjVal!
      "locations" (toJson entry.points)
    out := out.failure (mergeObject doc (selectFields entry.context ["block","instruction"]))
  if out.states.isEmpty then return batch.failure issue
  return {out with emitted := out.diagnostics.size}

private def perform (r : Runtime) (d : Diagnostics) (a : Arguments) (q : Request) : IO Batch := do
  let arch := String.intercalate ", " q.targets.toList
  let src ← match ← check "input" (load r d a arch) with
    | .ok src => pure src
    | .error issue => return ← sourceFailure d q.initial issue
  let mut batch := q.initial.put "input" src
  if portableIR (field src "ir") then
    batch := batch.put "inputs" (if q.inputs == .null then Json.mkObj [] else q.inputs)
  let prepareAll := prepare r src q.search.bindings q.inputs #[] arch (some (d,a))
  let plan ← match ← check "optimization" prepareAll with
    | .ok plan => pure plan
    | .error issue => return batch.failure issue
  batch := {batch.put "optimization" plan.optimization with timings := plan.timings}
  if a.any ["--simulate","--samples","--jit"] then
    match ← check "simulation" (do execute r d a src plan) with
    | .error issue => batch := batch.failure issue
    | .ok shot =>
      batch := batch.put "execution" shot
      if !boolean shot "matches" then
        batch := batch.failure (Device.diagnostic "simulation" "sampled execution differs, compare the measurement traces"
          "Check the draws, simulation width, bindings and local LLVM tools.")
  let model ← match ← check "input" (do PlacementCost.snapshot a) with
    | .ok model => pure model
    | .error issue => return batch.failure issue
  batch.devices r (a.value "-o" "llvqm-build") q.search model plan

def build (r : Runtime) (d : Diagnostics) (a : Arguments) : IO UInt32 := do
  let q ← request a
  let (batch,performance) ← measuredBuild r (perform r d a q)
  let mut batch := batch.put "performance" (performance.setObjVal! "passes" (.arr batch.timings))
  if let some dest := a.value? "--report" then
    unless (← d.issues.get).any (fun i => i.level == "error" && i.code.startsWith "-W") do
      let doc ← batch.finish
      match ← check "report" (do Report.write r doc dest #[] q.paths q.limit) with
      | .ok () => batch := batch.put "report" (.str dest)
      | .error issue => batch := batch.failure issue
  let doc ← batch.finish
  if a.has "--json" then IO.println (← Artifact.serialize doc) else IO.println (← describe doc)
  for issue in batch.diagnostics.extract batch.emitted do
    d.emit (Device.asIssue issue (string issue "device"))
  return (number doc "status").toUInt32

end LLVQM.CLI.Offline
