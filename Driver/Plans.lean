import Driver.Placement
import Driver.Policy

namespace LLVQM.CLI.Device
open Lean

structure SearchOptions where
  budget : Nat := defaultBudget
  seed : Nat := 0
  objective : String := "two-qubit"
  phase : String := "exact"
  bindings : Json := .arr #[]
  rules : Option Nat := none
  physicalOnly : Bool := false
  calibrated : Bool := false
  legacy : Bool := false
  lookahead : Bool := true
  omitted : Array String := #[]
  deriving Inhabited

def SearchOptions.validate (o : SearchOptions) : IO Unit := do
  discard <| theoremFor o.phase
  discard <| order o.objective
  require (1 <= o.budget && o.budget <= maxBudget) s!"search budget must be between 1 and {maxBudget}"

def checkCapacity (ir data : Json) : IO Unit := do
  let n := number ir "qubits"
  let capacity := number data "qubits"
  require (string data "device" != "forte" || n != 0)
    "Forte requires a positive physical register width, got zero qubits"
  require (n <= capacity) s!"{n} data qubits exceed {string data "backend"} capacity {capacity}"

def planDoc (layout : Layout) (passes : Array String) (alternate retain reverse : Bool)
    (ahead := false) : Json :=
  let base := Json.mkObj [("placement",toJson layout),("passes",toJson passes),
    ("alternate",.bool alternate),("retain",.bool retain),("reverse",.bool reverse)]
  if ahead && retain then base.setObjVal! "lookahead" (.bool true) else base

private def physicalPlans (first : Layout) (o : SearchOptions) : Array Json := Id.run do
  let mut out := #[]
  let choices := if o.calibrated && !first.isEmpty then #[first,if first.size > 1 then first.reverse else #[1]]
    else #[first]
  for labels in choices do
    for alternate in [false,true] do
      if out.size < o.budget then out := out.push (planDoc labels #[] alternate false false)
  return out

/-- The deterministic prefix is part of the receipt format. The lookahead
refinement uses a separate generator to keep subsequent attempts stable. -/
private def layouts (ir : Json) (g : Topology) (passes : Array String)
    (o : SearchOptions) : Placement.Random (Array Json) := do
  let first := Array.range (number ir "qubits")
  if o.physicalOnly && g.full then return physicalPlans first o
  let baseline := planDoc first passes false false false
  if o.budget == 1 then return #[baseline]
  let graph := Placement.collect ir g
  let layout := if g.full then first.reverse
    else Placement.layout graph (Array.range g.capacity) (o.rules.getD 4 >= 4)
  let rz := passes.filter (· == "merge-rz")
  let orders := #[passes,rz ++ passes,passes ++ passes.filter (· != "merge-rz"),#[]]
  let ahead := o.lookahead && !o.legacy && !g.full
  let mut rows := #[baseline]
  let mut seen := ({} : Std.HashSet String).insert baseline.compress
  for attempt in [:6 + o.budget*8] do
    let candidate ← match attempt with
      | 0 =>
        if !ahead then continue
        let some refined := (Placement.refine ir g layout o.rules).run' (← get) | continue
        pure (planDoc refined passes true true false ahead)
      | 1 => pure (planDoc layout passes true false false)
      | 2 =>
        if !o.physicalOnly then continue
        pure (planDoc layout passes false false false)
      | 3 => pure (planDoc layout orders[1]! false true false ahead)
      | 4 => pure (planDoc (← Placement.seeded graph g.full) passes true true true ahead)
      | 5 => pure (planDoc layout orders[2]! false true true ahead)
      | _ =>
        let patch ← Placement.seeded graph g.full
        let choice ← Placement.draw orders.size
        let alternate := (← Placement.bits 1) == 1
        let retain := (← Placement.bits 1) == 1
        let reverse := (← Placement.bits 1) == 1
        pure (planDoc patch orders[choice]! alternate retain reverse ahead)
    let key := candidate.compress
    if seen.contains key then continue
    rows := rows.push candidate
    if rows.size == o.budget then break
    seen := seen.insert key
  return rows

private def phaseKind (r : Runtime) (ir data passes : Json) (o : SearchOptions) : IO String := do
  if o.phase != "exact" || !boolean data "initial_zero" || number ir "qubits" >= number data "qubits" then
    return ""
  try
    let doc ← r.assist ir "phasePlan" [("passes",passes),("bindings",o.bindings),
      ("device",field data "device"),("capacity",field data "qubits"),
      ("initialZero",field data "initial_zero"),("rules",toJson o.rules)]
    return if boolean doc "optionalWire" then "optional" else if boolean doc "mergedWire" then "merged" else ""
  catch _ =>
    -- The actual trial reports any binding or decomposition failures.
    return ""

def proposals (r : Runtime) (ir data : Json) (o : SearchOptions) : IO (Array Json) := do
  o.validate
  checkCapacity ir data
  let g ← topology data
  let passes ← if o.physicalOnly then pure #[] else defaultPasses r ir true
  let choices : Array Json := (layouts ir g (passes.filter (!o.omitted.contains ·)) o).run' (LegacyRng.init o.seed)
  if o.legacy then return choices
  let mut kinds : Std.HashMap String String := {}
  let mut out := #[]
  for doc in choices do
    let passes := field doc "passes"
    let key := passes.compress
    if !kinds.contains key && o.budget > 1 then
      kinds := kinds.insert key (← phaseKind r ir data passes o)
    let kind := kinds.getD key ""
    let merged := !out.isEmpty && kind == "merged"
    out := out.push (doc.setObjVal! "phaseSpare" (.bool merged))
    if out.size == o.budget then break
    if kind == "optional" then
      out := out.push (doc.setObjVal! "phaseSpare" (.bool true))
      if out.size == o.budget then break
  return out

def notTried (r : Runtime) (ir data : Json) (plans : Array Json) (o : SearchOptions) : IO (Array Json) := do
  if plans.isEmpty || plans.size < o.budget || o.budget == maxBudget ||
      plans.any (boolean · "phaseSpare") then return #[]
  let passes := field plans.back! "passes"
  if plans.pop.any (fun p => field p "passes" == passes) then return #[]
  let kind ← phaseKind r ir data passes o
  if kind == "" || kind == "merged" && o.rules.getD 4 < 4 then return #[]
  return #[Json.mkObj [("variant",.str "phaseSpare"),("reason",.str "budget"),("budget",toJson (o.budget+1))]]

end LLVQM.CLI.Device
