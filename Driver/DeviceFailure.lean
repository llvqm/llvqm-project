import Driver.Plans
import Driver.Optimize

/-! Preserve typed device failures before assigning a candidate verdict.
I/O errors are handled at the stage that attempted the operation. -/
namespace LLVQM.CLI.Device
open Lean

abbrev Attempt := ExceptT Json IO

def diagnostic (code message suggestion : String) (severity := "violation") : Json :=
  Json.mkObj [("code",.str code),("message",.str message),("suggestion",.str suggestion),("severity",.str severity)]

def explain (stage reason : String) (unknown := false) : Json := Id.run do
  if reason.startsWith "Forte requires a positive physical register" then
    return diagnostic "request" reason "Request at least one qubit or use the local simulator." "error"
  let angleLimit := reason.contains "exact circuit angle exceeds" || reason.contains "cannot establish binary64 rounding"
  let unavailable := unknown || angleLimit || reason.contains "phase synthesis" ||
    reason.contains "structured output exceeds" || reason.contains "unexpected profile identity" ||
    reason.contains "missing or invalid profile"
  let (code,tip) :=
    if reason.contains "state-vector capacity exceeded" then
      ("simulation-limit","Check --max-qubits and the local executor limits, or omit local simulation.")
    else if angleLimit then
      ("angle-limit","Use smaller exact angle coefficients or split the rotation into shorter terms.")
    else if reason.contains "projective export requires" then
      ("projective-scope","Use exact mode for reusable, dynamic or unmeasured circuits.")
    else if reason.contains "spare wire" then
      ("phase-capacity","Free one zero-initialized wire or select a larger target.")
    else if reason.contains "capacity" || reason.contains "qubit count" then
      ("capacity","Reduce circuit width or choose a target with more qubits.")
    else if reason.contains "native correction gates" then
      ("phase-limit","Reduce the phase correction cost or choose another target.")
    else if reason.contains "coupled path" then
      ("phase-placement","Try a different placement or another target.")
    else if reason.contains "phase synthesis" then
      ("phase-unverified","Use a supported exact phase or a different target.")
    else if ["parameter","binding","unbound angle","unknown angle"].any (fun s => reason.contains s) then
      ("bindings","Supply a value for each parameter with --bind NAME=ANGLE.")
    else if reason.contains "theorem" then
      ("proof","Rebuild the matching Lean kernel and run the proof audit.")
    else if unavailable then (stage,"Check the pinned device profile, adapters and toolchain.")
    else if stage == "readback" then
      (stage,"Inspect the decoded field and the tool versions before using this file.")
    else (stage,"Inspect the circuit and bindings, or select another device.")
  return diagnostic code reason tip <| if unavailable then "unverified"
    else if ["bindings","projective-scope"].contains code then "error" else "violation"

def unknown {α} (message : String) (stage := "native") : Attempt α :=
  throw (explain stage message true)

def attempt {α} (stage : String) (action : Attempt α) : IO (Except Json α) := do
  try action.run
  catch e => return .error (explain stage e.toString (e matches .noFileOrDirectory ..))

def passed {α} (action : Attempt α) : IO α := do
  match ← action.run with
  | .ok x => return x
  | .error info => fail (string info "message")

private def obstacleTip (code : String) : String :=
  match code with
  | "branch" => "Use Kingston or H2 for control flow or remove feedback."
  | "mid-measure" => "Move readout to the end only if this preserves the circuit, or use H2."
  | "repeat" => "Measure each Forte data wire once or use H2."
  | "conditional-op" => "Use H2 for measurement or reset inside a conditional."
  | "nested" => "Use H2 for nested control or simplify the condition."
  | _ => "Try another layout or target."

private def rejected (err : Obstacle) (lines : SourceMap) (index : Option Nat)
    (origins : Array Json := #[]) : Json := Id.run do
  let points := match index with
    | some k => lines.known err.block k
    | none => origins.flatMap (fun p => lines.known (number p "block") (number p "instruction"))
  let line := if index.isSome && points.size == 1 && !boolean points[0]! "candidate" then
    number points[0]! "line" else 0
  let place := if line > 0 then s!"line {line}" else
    (if index.isSome then "" else "expanded ") ++ s!"block {err.block}, instruction {index.getD err.index}"
  let mut result := diagnostic err.code (place ++ ": " ++ err.detail) (obstacleTip err.code)
  if let some j := index then result := indexed err.block j result
  else result := result.setObjVal! "transformed" (indexed err.block err.index (Json.mkObj [("stage",.str "expanded")]))
  if !points.isEmpty then result := result.setObjVal! "locations" (.arr points)
  if line > 0 then result := result.setObjVal! "line" (toJson line)
  return result

/-- Only replay provenance on rejection. Never present a transformed
instruction's index as a unique source position without evidence. -/
def locate (r : Runtime) (err : Obstacle) (ir optimized expanded plan : Json) (lines : SourceMap)
    (bindings : Json) (shortened : Bool) : IO Json := do
  let i := err.block
  let j := err.index
  let ops := fun doc => array (array doc "blocks")[i]! "ops"
  let orig := ops ir
  let expandedOps := ops expanded
  if j == expandedOps.size then return rejected err lines (some orig.size)
  let fallback := rejected err lines none
  let some op := expandedOps[j]? | return fallback
  if opName op == "measure" then
    if let some k := orig.findIdx? (fun x => opName x == "measure" && field x "slot" == field op "slot") then
      return rejected err lines (some k)
  if shortened then return fallback
  let mut k := j
  if ops optimized != expandedOps then
    let doc ← r.assist optimized "expandOrigins" [("bindings",bindings)]
    let some row := doc.getArr?.toOption.bind (·[i]?) | return fallback
    let .ok positions := fromJson? (α := Array Nat) row | return fallback
    if positions.size != expandedOps.size then return fallback
    k := positions[j]!
  if orig != ops optimized then
    let mut before := ir
    let mut positions := ({} : SourceMap)
    for step in ← Optimize.steps r ir (strings plan "passes") do
      positions ← positions.advance r before step.ir step.event
      before := step.ir
    if before != optimized then return fallback
    let points := positions.atIndex i k
    let #[point] := points | return rejected err lines none points
    k := number point "instruction"
  return rejected err lines (some k)

end LLVQM.CLI.Device
