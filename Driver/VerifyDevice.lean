import Driver.BuildPlan

/-! Rebuild every ranked candidate. A receipt for the selected file
alone would allow the other candidates' costs to be changed unnoticed. -/
namespace LLVQM.CLI.Offline
open Lean System Device

private def checkEvidence (r : Runtime) (ir row : Json) (phase : String) : Attempt Unit := do
  let eq := field row "equivalence"
  let residual := if phase == "projective" then field eq "residual" else .null
  Artifact.compareAt (← contract phase (string row "theorem") residual (field row "phase")) eq
  if (row.getObjVal? "residualScalar").isOk then
    let stage ← getAs (α := Option Nat) (realization ir phase) "stage"
    let scalar ← residualScalar (field eq "residual") stage
    Artifact.compareAt (.str scalar) (field row "residualScalar")
  let record := field row "evidence"
  let fields := field record "fields"
  Artifact.compareAt (.str (← Artifact.digest r eq)) (field fields "equivalence")
  Artifact.compareAt (.str (← Artifact.digest r fields)) (field record "sha256")

private def checkOther (r : Runtime) (ir data row : Json) (o : SearchOptions) : Attempt Json := do
  let result ← rebuild r ir data row o
  let facts ← transformation r ir o.bindings data (field row "plan") result
  let recorded := field (field row "evidence") "fields"
  Artifact.compareAt facts (selectFields recorded ((Artifact.entries facts).map Prod.fst)) "$.evidence"
  return field result "program"

def recheckDevice (r : Runtime) (ir bindings item : Json) (folder : FilePath) (phase : String)
    (skip : Array String) (revision : Nat) (control : Option Schedule) : Attempt Unit := do
  let name := string item "device"
  let data ← profile r name
  if let .error e ← (checkCapacity ir data).toBaseIO then fail s!"inconsistent build manifest: {e}"
  let report := field item "search"
  require (string item "profileHash" == (← Artifact.digest r data) &&
    ["revision","backend","sources"].all (fun k => field item k == field data k) &&
    field report "revision" == field data "revision" && string report "device" == name &&
    string item "verdict" == "checked" && field report "status" == toJson 0 &&
    string report "verdict" == "checked") "stale or inconsistent hardware profile"
  Artifact.compareAt (.str phase) (field report "globalPhase")
  let trials ← getAs (α := Array Json) report "candidates"
  let legacy := control.isNone && trials[0]?.any fun row => !((field row "plan").getObjVal? "phaseSpare").isOk
  let o : SearchOptions := {
    budget := ← getAs (α := Nat) report "budget", seed := ← getAs (α := Nat) report "seed", objective := string report "objective",
    phase, bindings, legacy, rules := some revision, omitted := skip, physicalOnly := control.isSome,
    calibrated := (report.getObjVal? "cost").isOk,
    lookahead := control.isSome || trials.any (fun row => ((field row "plan").getObjVal? "lookahead").isOk)}
  o.validate
  Artifact.compareAt (toJson (← order o.objective legacy)) (field report "order")
  let plans ← proposals r ir data o
  Artifact.compareAt (.arr plans) (.arr (trials.map (field · "plan"))) "$.plans"
  Artifact.compareAt (toJson (Array.range plans.size)) (.arr (trials.map (field · "id"))) "$.ids"
  for row in trials do
    let status ← getAs (α := Nat) row "status"
    require ([0,1,3].contains status) "invalid candidate status"
    if status == 0 then checkEvidence r ir row phase
  let mut ordered ← rank trials o.objective phase legacy
  Artifact.compareAt (field report "tried") (toJson plans.size)
  Artifact.compareAt (field report "eligible") (toJson ordered.size)
  let some winner := ordered.find? (fun row => field row "id" == field report "selected")
    | fail "unverified or inconsistent winner"
  if revision >= 3 then
    Artifact.compareAt (.arr (← notTried r ir data plans o)) (field report "notTried") "$.notTried"
  let mut programs : PlacementCost.Programs := {}
  for row in ordered do
    if field row "id" == field winner "id" then continue
    let id := number row "id"
    match ← liftM (attempt "native" (checkOther r ir data row o)) with
    | .error diag =>
      let msg := s!"candidate #{id}: {string diag "message"}"
      if string diag "severity" == "unverified" then unknown msg
      fail msg
    | .ok program => if o.calibrated then programs := programs.insert id program
  let rebuilt ← rebuild r ir data winner o
  Artifact.compareAt rebuilt (field item "transformation")
  let program := field rebuilt "program"
  if o.calibrated then
    programs := programs.insert (number winner "id") program
    let saved := field report "cost"
    let ctx : Device.Context := {model := field (field saved "facts") "model",schedule := control}
    let (rows,cost) ← ctx.reorder r ir bindings data report ordered programs
    Artifact.compareAt cost saved "$.cost"
    ordered := rows
    for row in ordered do
      let id := number row "id"
      let score := field (field cost "scores") (toString id)
      Artifact.compareAt (field score "reason") (field row "reason") s!"$.cost.candidates[{id}].reason"
  Artifact.compareAt (toJson ((Array.range ordered.size).map (·+1))) (.arr (ordered.map (field · "rank")))
  require (ordered[0]? == some winner) "unverified or inconsistent winner"
  let receipt := field item "artifact"
  let proof := field winner "evidence"
  let fields := field proof "fields"
  Artifact.compareAt (field fields "artifact") (field receipt "sha256") "$.artifact.sha256"
  if name == "h2" then
    Artifact.compareAt (field fields "tools") (.str (← Artifact.digest r (field receipt "tools")))
  let record ← recheckImage r program data receipt (folder / fileName name phase) o.rules
  let checks := updateFields (field record "checks") [("proof",.str "checked"),("constraints",.str "checked")]
  Artifact.compareAt checks (field winner "checks")
  Artifact.compareAt (← evidence r ir bindings data (field winner "plan") rebuilt record phase) proof

end LLVQM.CLI.Offline
