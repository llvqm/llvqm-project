import Driver.OptLog
import Driver.ControlPass

/-! An optimization history consists of replayable, individually checked
steps. Grouping is speculative until its follow-up simplifications produce
a strict improvement under the selected objective. -/
namespace LLVQM.CLI.Optimize
open Lean

structure Step where
  ir : Json
  event : Json
  elapsedNs : Nat := 0
  deriving Inhabited

private def makeStep (r : Runtime) (before after : Json) (name : Json)
    (fields : List (String × Json)) (elapsed := 0) : IO Step := do
  let old ← r.irDigest before
  let new ← if before == after then pure old else r.irDigest after
  let event := Json.mkObj ([("pass", name), ("before", .str old), ("after", .str new)] ++ fields)
  return {ir := after, event, elapsedNs := elapsed}

def bind (r : Runtime) (ir : Json) (bindings : IR.Bindings) : IO Step := do
  let after ← Gate.bind r ir bindings
  makeStep r ir after (.str "bind") [("bindings", toJson bindings)]

def group (r : Runtime) (ir : Json) : IO Step := do
  let grouped ← Gate.request r ir "group-wires"
  let after ← Gate.restore r ir (field grouped "flow")
  makeStep r ir after (.str "group-wires") [("order", field grouped "order")]

def stages (names : Array String) : Array (Array String) := Id.run do
  let mut result := #[]
  let mut run := #[]
  for name in names do
    if foldPasses.contains name || controlPasses.contains name || name == "merge-rz" then
      if !run.isEmpty then result := result.push run
      run := #[]
      result := result.push #[name]
    else run := run.push name
  if !run.isEmpty then result := result.push run
  return result

private def differences (before after : Json) (control : Bool) : Array Json := Id.run do
  let mut changes := #[]
  let left := array before "blocks"
  let right := array after "blocks"
  if control then
    let updated := right.foldl (fun m b => m.insert (number b "id") b) (∅ : Std.HashMap Nat Json)
    for b in left do
      let next := updated[number b "id"]?.getD .null
      if next == b then continue
      changes := changes.push (Json.mkObj [("block", field b "id"), ("start", toJson (0 : Nat)),
        ("original", field b "ops"), ("replacement", .arr (array next "ops")),
        ("terminator", field next "term"), ("params", field next "params")])
    return changes
  for old in left, new in right, i in [:left.size] do
    let a := array old "ops"
    let b := array new "ops"
    if a == b then continue
    let mut start := 0
    let mut last := 0
    let n := min a.size b.size
    while start < n && a[start]! == b[start]! do start := start+1
    while last < n-start && a[a.size-last-1]! == b[b.size-last-1]! do last := last+1
    changes := changes.push (Json.mkObj [("block", toJson (number old "id" i)), ("start", toJson start),
      ("original", .arr (a.extract start (a.size-last))), ("replacement", .arr (b.extract start (b.size-last)))])
  return changes

private def runStage (r : Runtime) (ir : Json) (rules : Array String) : IO Step := do
  require (!rules.isEmpty) "missing transformation"
  let control := controlPasses.contains rules[0]!
  let start ← IO.monoNanosNow
  let (after, origins) ← if control then ControlPass.rewrite r ir rules[0]! else do
    let doc ← Gate.request r ir "opt" [("passes", toJson rules)]
    pure (← Gate.restore r ir doc, Json.null)
  let elapsed := (← IO.monoNanosNow) - start
  let mut fields := [("changes", Json.arr (differences ir after control))]
  if control then fields := ("origins", origins) :: fields
  let name := if rules.size == 1 then Json.str rules[0]! else toJson rules
  makeStep r ir after name fields elapsed

private def exposed (ir : Json) (rules : Array String) : Bool := Id.run do
  for b in array ir "blocks" do
    let ops := array b "ops"
    for i in [1:ops.size] do
      if (inverseRule ops[i-1]! ops[i]!).any rules.contains then return true
  return false

def steps (r : Runtime) (initial : Json) (pipeline : Array String) (verbose := false) :
    IO (Array Step) := do
  let mut ir := initial
  let mut result := #[]
  let mut pending := #[]
  for stage in stages pipeline do
    if verbose then report ["kernel", "opt"]
    let step ← runStage r ir stage
    result := result.push step
    ir := step.ir
    if stage != #["merge-rz"] then
      pending := if (foldPasses ++ controlPasses).contains stage[0]! then #[] else stage
      continue
    while !pending.isEmpty && exposed ir pending do
      let cancelled ← runStage r ir pending
      require (staticSize cancelled.ir < staticSize ir) "unproductive inverse rewrite"
      let merged ← runStage r cancelled.ir stage
      result := (result.push cancelled).push merged
      ir := merged.ir
    pending := #[]
  return result

def replay (r : Runtime) (initial : Json) (rows : Array Json) : IO Json := do
  let mut ir := initial
  for row in rows do
    require ((← r.irDigest ir) == string row "before") "rewrite input mismatch"
    let generated ← match string row "pass" with
      | "group-wires" => do pure #[← group r ir]
      | "bind" => do pure #[← bind r ir (← getAs row "bindings")]
      | _ => steps r ir (passNames row)
    require (generated.size == 1 && generated[0]!.event == row) "rewrite result mismatch"
    ir := generated[0]!.ir
  return ir

def run (r : Runtime) (d : Diagnostics) (initial : Json) (policy : Policy)
    (info : SourceMap := {}) (bindings : IR.Bindings := []) : IO (Json × OptLog) := do
  let mut log ← OptLog.start r d policy initial info
  let mut ir := initial
  if !bindings.isEmpty then
    policy.report ["kernel", "bind"]
    let step ← bind r ir bindings
    log ← log.accept r ir step.ir step.event
    ir := step.ir
  let plan ← policy.resolve r ir
  log ← log.explain ir plan
  if policy.level == some "g" then return (ir, log)
  for step in ← steps r ir plan.passes policy.verbose do
    log ← log.accept r ir step.ir step.event
    ir := step.ir
  if plan.group then
    for _ in [:3] do
      policy.report ["kernel", "group-wires"]
      let proposed ← group r ir
      if proposed.ir == ir then
        log ← log.reject ir "No independent grouping changes the gate order."
        break
      let following ← steps r proposed.ir plan.passes policy.verbose
      let candidate := (following.back?.map Step.ir).getD proposed.ir
      if !policy.isBetter candidate ir then
        let objective := if policy.level.any (["s","z"].contains ·) then "static instruction count" else "selected cost"
        log ← log.reject ir s!"Grouping does not improve the {objective}. Keep the earlier result."
          (field proposed.event "order") (some candidate)
        break
      for step in #[proposed] ++ following do
        log ← log.accept r ir step.ir step.event
        ir := step.ir
  return (ir, log)

end LLVQM.CLI.Optimize
