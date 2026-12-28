import Driver.DeviceTrial
import Driver.DeviceSchedule
import Driver.PlacementCost

/-! Budgeted native device selection. All candidates have independent
proof, constraints and readback verdicts, including the baseline. -/
namespace LLVQM.CLI.Device
open Lean

structure Context where
  model : Json := .null
  schedule : Option Schedule := none
  source : Option Json := none
  costBindings : Option IR.Bindings := none
  origins : SourceMap := {}
  deriving Inhabited

def Context.reorder (ctx : Context) (r : Runtime) (ir bindings data report : Json)
    (rows : Array Json) (programs : PlacementCost.Programs) : IO (Array Json × Json) := do
  let source := (ctx.source <|> ctx.schedule.map (·.ir)).getD ir
  let pairs ← match ctx.costBindings with
    | some pairs => pure pairs
    | none => IO.ofExcept (fromJson? (α := IR.Bindings) bindings)
  let inputs := (ctx.schedule.map (·.inputs)).getD .null
  let labels := ctx.schedule.map (fun s => s.labels.map some)
  PlacementCost.reorder r ctx.model source inputs pairs data report rows programs labels

structure Selection where
  report : Json
  winner : Option Candidate := none
  timings : Array Json := #[]
  deriving Inhabited

private def initial (data : Json) (o : SearchOptions) (priorities : List String) : Json :=
  Json.mkObj [("device",field data "device"),("revision",field data "revision"),("compiler",.str version),
    ("seed",toJson o.seed),("budget",toJson o.budget),("objective",.str o.objective),
    ("globalPhase",.str o.phase),("unit",.str (units (string data "device"))),
    ("selected",.null),("order",toJson priorities),("candidates",.arr #[])]

def search (r : Runtime) (source data : Json) (o : SearchOptions) (lines : SourceMap := {})
    (ctx : Context := {}) : IO Selection := do
  let o := {o with calibrated := ctx.model != .null}
  let ir ← r.kernel source
  let priorities ← order o.objective
  let plans ← proposals r ir data o
  let mut histories : Std.HashMap (Array String) History := {}
  let mut timings := #[]
  let mut trials := #[]
  let mut kept : Std.HashMap Nat Candidate := {}
  let mut best : Option (List Nat) := none
  for plan in plans, i in [:plans.size] do
    let row := initialTrial i plan
    let passes := strings plan "passes"
    if !histories.contains passes then
      match ← (prepare r ir plan).toBaseIO with
      | .error e =>
        trials := trials.push (failure row (explain "optimization" e.toString) "optimization")
        continue
      | .ok h =>
        timings := timings ++ h.timings.map (·.setObjVal! "candidate" (toJson i))
        histories := histories.insert passes h
    match ← trial r ir data row histories[passes]! lines o with
    | .error rejected => trials := trials.push rejected
    | .ok candidate =>
      trials := trials.push candidate.row
      if o.calibrated then kept := kept.insert i candidate
      else
        let key := priorities.map (score candidate.row)
        if best.all (fun value => compare key value == .lt) then
          kept := ({} : Std.HashMap Nat Candidate).insert i candidate
          best := some key
  let mut ordered ← rank trials o.objective o.phase
  let mut report := updateFields (initial data o priorities)
    [("tried",toJson trials.size),("notTried",.arr (← notTried r ir data plans o)),
     ("eligible",toJson ordered.size),("candidates",.arr trials)]
  if ordered.isEmpty then
    let unavailable := trials.any (number · "status" == 3)
    let verdict := if unavailable then "unverified" else
      if trials.all (string · "verdict" == "error") then "error" else "violation"
    report := updateFields report [("status",toJson (if unavailable then 3 else 1)),("verdict",.str verdict)]
    return {report,timings}
  if o.calibrated then
    let programs := kept.map (fun _ c => field c.result "program")
    let (rows,cost) ← ctx.reorder r ir o.bindings data report ordered programs
    ordered := rows
    report := report.setObjVal! "cost" cost
  let some winner := ordered[0]? | fail "missing selected candidate"
  let selected := number winner "id"
  let some candidate := kept[selected]? | fail "inconsistent ranking of verified proposals"
  for row in ordered, i in [:ordered.size] do
    let id := number row "id"
    let reason := if o.calibrated then string (field (field (field report "cost") "scores") (toString id)) "reason"
      else structuralReason row winner priorities
    trials := trials.set! id (updateFields row [("rank",toJson (i+1)),("reason",.str reason)])
  report := updateFields report [("status",toJson 0),("verdict",.str "checked"),
    ("selected",toJson selected),("candidates",.arr trials)]
  return {report,winner := some candidate,timings}

private def reasons (report : Json) : Array Json := Id.run do
  let errors := (array report "candidates").map (field · "diagnostic")
  let some first := errors[0]? | return #[]
  if errors.all (· == first) then return #[first]
  if errors.all (string · "code" == "phase-limit") then
    let note := s!"All {errors.size} candidates exceed the phase limit. Candidate #0 {string first "message"}"
    return #[first.setObjVal! "message" (.str note)]
  let codes := ((errors.toList.map (string · "code")).eraseDups).mergeSort
  let note := s!"No checked candidate in {errors.size} attempts ({String.intercalate ", " codes})."
  return #[diagnostic "candidates" note "Inspect individual candidate diagnostics in the report or JSON output."
    (string report "verdict")]

structure Product where
  record : Json
  image : Option Image := none
  timings : Array Json := #[]
  deriving Inhabited

def device (r : Runtime) (source data : Json) (o : SearchOptions) (info : SourceMap := {})
    (ctx : Context := {}) : Attempt Product := do
  let name := string data "device"
  let ir := (ctx.schedule.map (·.graph)).getD source
  let lines := (ctx.schedule.map (·.positions info)).getD info
  let o := {o with physicalOnly := o.physicalOnly || ctx.schedule.isSome}
  let selected ← search r ir data o lines ctx
  let report := locateReport ctx.schedule lines ctx.origins selected.report
  let timings := selected.timings.map (·.setObjVal! "device" (.str name))
  let mut doc := Json.mkObj [("device",.str name),("backend",field data "backend"),("revision",field data "revision"),
    ("profileHash",.str (← Artifact.digest r data)),("sources",field data "sources"),("search",report),
    ("status",field report "status"),("verdict",field report "verdict"),("diagnostics",.arr #[])]
  if let some s := ctx.schedule then doc := doc.setObjVal! "control" s.record
  if number report "status" != 0 then
    return {record := doc.setObjVal! "diagnostics" (.arr (reasons report)),timings}
  let some winner := selected.winner | fail "missing selected candidate"
  let row := winner.row
  require (field row "id" == field report "selected") "missing selected candidate"
  let candidate ← rebuild r ir data row o
  Artifact.compareAt candidate winner.result
  let receipt := winner.image.receipt
  let expected ← evidence r ir o.bindings data (field row "plan") candidate receipt o.phase
  Artifact.compareAt (field row "evidence") expected
  require ((← r.sha winner.image.bytes) == string receipt "sha256") "staged bytes changed after verification"
  let artifact := receipt.setObjVal! "file" (.str (fileName name o.phase))
  return {record := updateFields doc [("transformation",candidate),("artifact",artifact)],
          image := some winner.image,timings}

end LLVQM.CLI.Device
