import Driver.DeviceFile

namespace LLVQM.CLI.Device
open Lean

structure History where
  optimized : Json
  records : Array Json
  timings : Array Json
  deriving Inhabited

def timing (step : Optimize.Step) : Json :=
  Json.mkObj [("passes",toJson (passNames step.event)),("elapsedNs",toJson step.elapsedNs)]

def prepare (r : Runtime) (ir plan : Json) (replay := true) : IO History := do
  let steps ← Optimize.steps r ir (strings plan "passes")
  let optimized := steps.back?.map (·.ir) |>.getD ir
  let records := steps.map (·.event)
  if replay then Artifact.compareAt optimized (← Optimize.replay r ir records)
  return ⟨optimized,records,steps.map timing⟩

def rebuild (r : Runtime) (ir data row : Json) (o : SearchOptions) : Attempt Json := do
  let plan := field row "plan"
  let h ← prepare r ir plan false
  let mut keep := 0
  if o.phase == "projective" && !(row.getObjVal? "residualScalar").isOk then
    -- Historical records described a single scalar suffix of nine gates
    -- per wire. The checker still has to validate each omitted operation.
    let some block := (array h.optimized "blocks")[0]? | fail "missing projective block"
    keep := ((array block "ops").filter (opName · != "measure")).size
    if number (field (field row "equivalence") "residual") "zeta8Exponent" > 0 then
      keep := keep - 9 * number h.optimized "qubits"
  let result ← lower r ir data h.optimized plan o {} keep
  let program := field result "program"
  let measured := metrics (string data "device") (field program "flow") o.objective o.rules
  Artifact.compareAt measured (field row "metrics") "$.metrics"
  for key in ["allocation","phase","equivalence","theorem"] do
    Artifact.compareAt (field result key) (field row key) ("$." ++ key)
  let ancillas := if field program "ancilla" == .null then 0 else 1
  Artifact.compareAt (toJson ancillas) (field row "ancillas") "$.ancillas"
  return result.setObjVal! "trace" (.arr h.records)

structure Candidate where
  row : Json
  result : Json
  image : Image
  deriving Inhabited

def initialTrial (i : Nat) (plan : Json) : Json :=
  let checks := Json.mkObj [("proof",.str "pending"),("constraints",.str "pending"),("readback",.str "pending")]
  Json.mkObj [("id",toJson i),("baseline",.bool (i == 0)),("plan",plan),("checks",checks)]

def failure (row diag : Json) (stage : String) : Json :=
  let verdict := field diag "severity"
  let status := if verdict == .str "unverified" then 3 else 1
  let key := if stage == "readback" then stage else
    if stage == "optimization" || string diag "code" == "proof" then "proof" else "constraints"
  updateFields row [("status",toJson status),("verdict",verdict),("diagnostic",diag),
    ("reason",field diag "message"),("checks",(field row "checks").setObjVal! key verdict)]

private def native (r : Runtime) (ir data row : Json) (h : History) (lines : SourceMap)
    (o : SearchOptions) : Attempt (Json × Json) := do
  let result ← lower r ir data h.optimized (field row "plan") o lines
  let result := result.setObjVal! "trace" (.arr h.records)
  let program := field result "program"
  let measured := metrics (string data "device") (field program "flow") o.objective
  let checks := updateFields (field row "checks") [("proof",.str "checked"),("constraints",.str "checked")]
  let ancillas := if field program "ancilla" == .null then 0 else 1
  let mut updated := updateFields row [("checks",checks),("metrics",measured),("ancillas",toJson ancillas)]
  for key in ["theorem","allocation","phase","equivalence"] do
    updated := updated.setObjVal! key (field result key)
  if o.phase == "projective" then
    let witness := field (field result "equivalence") "residual"
    let stage ← getAs (α := Option Nat) (field result "realization") "stage"
    updated := updated.setObjVal! "residualScalar" (.str (← residualScalar witness stage))
  return (updated,result)

private def readback (r : Runtime) (ir data row result : Json) (o : SearchOptions) : Attempt Candidate := do
  let image ← stageImage r (field result "program") data
  let receipt := image.receipt
  let checks := updateFields (field row "checks") (Artifact.entries (field receipt "checks"))
  let record ← evidence r ir o.bindings data (field row "plan") result receipt o.phase
  let accepted := updateFields row [("checks",checks),("status",toJson 0),("verdict",.str "checked"),("evidence",record)]
  unless eligible accepted (← theoremFor o.phase) do unknown "incomplete file verification" "readback"
  return ⟨accepted,result,image⟩

def trial (r : Runtime) (ir data row : Json) (h : History) (lines : SourceMap) (o : SearchOptions) :
    IO (Except Json Candidate) := do
  match ← attempt "native" (native r ir data row h lines o) with
  | .error reason => return .error (failure row reason "native")
  | .ok (row,result) =>
    match ← attempt "readback" (readback r ir data row result o) with
    | .error reason => return .error (failure row reason "readback")
    | .ok c => return .ok c

end LLVQM.CLI.Device
