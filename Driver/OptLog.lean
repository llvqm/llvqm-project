import Driver.Policy

namespace LLVQM.CLI
open Lean

structure OptLog where
  policy : Policy
  diagnostics : Diagnostics
  info : SourceMap
  initial : Json
  cost : Json
  hash : String
  events : Array Json := #[]
  decisions : Array Json := #[]

namespace OptLog

def measure (ir : Json) : Json :=
  let c := costOf ir
  Json.mkObj [("gates", toJson c.gates), ("depth", toJson (c.worst.map (·.depth))),
              ("staticInstructions", toJson (staticSize ir))]

def start (r : Runtime) (diagnostics : Diagnostics) (policy : Policy) (ir : Json)
    (info : SourceMap) : IO OptLog := do
  let cost := measure ir
  return {policy, diagnostics, info, initial := cost, cost, hash := ← r.irDigest ir}

def files (log : OptLog) (r : Runtime) (root : Option String := none) : IO Files := do
  let rows := {log.info with changes := log.decisions}
  let doc := Json.mkObj [("schema", .str "llvqm.opt-info/1"), ("before", log.initial), ("after", log.cost),
    ("decisions", .arr (← rows.storedChanges r root))]
  let data := fun j => (prettyJson j ++ "\n").toUTF8
  return (∅ : Files).insert "opt-info.json" (data doc) |>.insert "opt-trace.json" (data (.arr log.events))

private def emit (log : OptLog) (row : Json) : IO Unit := do
  let a := field row "before"
  let b := field row "after"
  let delta := fun k => (field a k).compress ++ " -> " ++ (field b k).compress
  let depth := if field a "depth" == .null then "unknown (cyclic control flow)" else delta "depth"
  let outcome := string row "outcome"
  let mut text := s!"{outcome} {string row "pass"}: {string row "reason"} Gates {delta "gates"}, " ++
    s!"depth {depth}, static instructions {delta "staticInstructions"}."
  let originals := array row "originals"
  let points := (originals.filter (number · "line" > 0)).map jsonPoint
  let mut context := Json.mkObj [("stage", .str "optimize"), ("pass", field row "pass"),
    ("outcome", .str outcome), ("before", a), ("after", b)]
  if let some first := originals[0]? then
    let instructions := originals.map (field · "instruction")
    context := updateFields context [("block", field first "block"), ("instruction", field first "instruction"),
      ("instructions", .arr instructions)]
    if points.isEmpty && originals.size > 1 then
      text := text ++ " Original instructions " ++ String.intercalate ", " (instructions.toList.map Json.compress) ++ "."
  log.diagnostics.emit {message := text, code := "llvqm.opt." ++ outcome, level := "note", points, context}

private def record (log : OptLog) (name reason : String) (points : Array Json)
    (applied : Option (Json × Json) := none) (candidate : Option Json := none) (stop := false) : IO OptLog := do
  let outcome := if applied.isSome then "applied" else "missed"
  let mut row := Json.mkObj [("pass", .str name), ("outcome", .str outcome), ("reason", .str reason),
    ("originals", .arr points), ("before", log.cost), ("after", (applied.map Prod.fst).getD log.cost),
    ("input", .str log.hash), ("output", (applied.map (fun (_, ev) => field ev "after")).getD (.str log.hash))]
  if applied.isSome then row := row.setObjVal! "step" (toJson log.events.size)
  if let some ir := candidate then row := row.setObjVal! "candidate" (measure ir)
  if stop || (if applied.isSome then log.policy.applied else log.policy.missed) then log.emit row
  return {log with decisions := log.decisions.push row}

private def opKind (op : Json) :=
  let name := string op "name"
  string op "op" (if ["measure","barrier","reset"].contains name then name else "gate")

private def pairRule (a b : Json) : Option String := do
  if let some rule := inverseRule a b then return rule
  guard (field a "wires" == field b "wires" && field a "name" == field b "name")
  let name := string a "name"
  if name == "rz" then return "merge-rz"
  if ["rx","ry","crx","cry","crz"].contains name then return "fold-rotations"
  guard (["p","cp","gphase","s","t"].contains name)
  return "fold-phase"

private structure Candidate where
  rule : String
  label : Nat
  first : Nat
  last : Nat
  fences : List String

private def pairs (ir : Json) : Array Candidate := Id.run do
  let mut result := #[]
  let blocks := array ir "blocks"
  for b in blocks, i in [:blocks.size] do
    let ops := array b "ops"
    let mut previous := none
    for op in ops, j in [:ops.size] do
      if opKind op != "gate" then continue
      if let some k := previous then
        if let some rule := pairRule ops[k]! op then
          let fences := ((ops.extract (k+1) j).toList.map opKind).eraseDups
          result := result.push {rule, label := number b "id" i, first := k, last := j, fences}
      previous := some j
  return result

private def Candidate.message (c : Candidate) :=
  "Cannot cross " ++ String.intercalate ", " c.fences ++ " between the two gates."

private def Candidate.points (c : Candidate) (m : SourceMap) : Array Json := Id.run do
  let mut result := #[]
  for j in [c.first:c.last+1] do result := result ++ m.atIndex c.label j
  return result

private def firstGate (ir : Json) (m : SourceMap) : Array Json := Id.run do
  let blocks := array ir "blocks"
  for b in blocks, i in [:blocks.size] do
    if let some j := (array b "ops").findIdx? (fun op => opKind op == "gate") then
      return m.atIndex (number b "id" i) j
  return (blocks[0]?.map fun b => m.atIndex (number b "id") 0).getD #[]

def reject (log : OptLog) (ir : Json) (reason : String) (order : Json := .null)
    (candidate : Option Json := none) (stop := false) : IO OptLog := do
  let mut points := #[]
  if let .ok rows := fromJson? (α := Array (Array Nat)) order then
    for b in array ir "blocks", row in rows, i in [:rows.size] do
      for start in row, j in [:row.size] do
        if j != start then points := points ++ log.info.atIndex (number b "id" i) start
  if points.isEmpty then points := firstGate ir log.info
  log.record "group-wires" reason points none candidate stop

def explain (initial : OptLog) (ir : Json) (plan : PassPlan) : IO OptLog := do
  let mut log := initial
  if !plan.deferred.isEmpty then
    for c in pairs ir do
      if let some reason := plan.deferred[c.rule]? then
        log ← log.record c.rule reason (c.points log.info)
    if let some reason := plan.deferred["group-wires"]? then log ← log.reject ir reason
  if log.policy.level != some "g" then return log
  let reason := "-Og preserves every checked IR stop and its execution order."
  let mut seen : Std.HashSet String := {}
  for c in pairs ir do
    if !plan.passes.contains c.rule then continue
    let text := if c.fences.isEmpty then reason else reason ++ " " ++ c.message
    let explicit := log.policy.flags.get? c.rule == some true
    log ← log.record c.rule text (c.points log.info) (stop := explicit)
    seen := seen.insert c.rule
  for (name, enabled) in log.policy.flags do
    if enabled && !seen.contains name && plan.passes.contains name then
      log ← log.record name reason #[] (stop := true)
  if plan.group then log ← log.reject ir reason (stop := true)
  return log

def accept (initial : OptLog) (r : Runtime) (before after event : Json) : IO OptLog := do
  require (initial.hash == string event "before") "optimization decision is out of order"
  let mut log := initial
  let rules := passNames event
  for c in pairs before do
    if !c.fences.isEmpty && rules.contains c.rule then log ← log.record c.rule c.message (c.points log.info)
  let info ← log.info.advance r before after event
  let cost := measure after
  for edit in info.changes.extract log.info.changes.size do
    log ← log.record (string edit "rule") (string edit "reason") (array edit "originals") (some (cost, event))
  return {log with info, cost, hash := string event "after", events := log.events.push event}

end OptLog
end LLVQM.CLI
