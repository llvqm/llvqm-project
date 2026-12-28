import Driver.Companion
import Driver.Executable

/-! Shared IR operations. A control-flow operation or classical callback
is a fence during a gate rewrite. Only the independent checker may accept
the transformed gates and the resulting portable program. -/
namespace LLVQM.CLI
open Lean System

def updateFields (j : Json) (fields : List (String × Json)) :=
  fields.foldl (fun acc (k,v) => acc.setObjVal! k v) j

def strings (j : Json) (key : String) : Array String :=
  (j.getObjValAs? (Array String) key).toOption.getD #[]

def nums (j : Json) (key : String) : Array Nat :=
  (j.getObjValAs? (Array Nat) key).toOption.getD #[]

def boolean (j : Json) (key : String) (d := false) : Bool :=
  (j.getObjValAs? Bool key).toOption.getD d

def legacyIR (ir : Json) := string ir "format" == "llvqm.ir/1"
def portableIR (ir : Json) := string ir "format" == "llvqm.ir/2"
def hostIR (ir : Json) := string ir "format" == "llvqm.host-layout/1"
def gateOp (op : Json) := string op "op" "gate" == "gate"
def opName (op : Json) := string op "name" (string op "op")
def opWires (op : Json) := if (op.getObjVal? "wire").isOk then #[number op "wire"] else nums op "wires"
def successors (block : Json) : Array Nat := Id.run do
  if let .ok term := block.getObjVal? "term" then
    let mut result := #[]
    for key in ["edge", "one", "zero"] do
      if let .ok dest := term.getObjVal? key then result := result.push (number dest "target")
    return result
  match (field block "test").compress with
  | "-1" => return #[]
  | "-2" => return #[number block "one"]
  | _ => return #[number block "one", number block "zero"]

def Runtime.assist (r : Runtime) (ir : Json) (action : String)
    (extra : List (String × Json) := []) : IO Json := do
  let request := Json.mkObj ([("flow", ir), ("action", .str action), ("samples", .arr #[]),
    ("bindings", .arr #[]), ("maxQubits", toJson (20 : Nat))] ++ extra)
  parse (← r.invoke #["--assist"] request.compress)

def instruction (name : String) (wires : Array Nat) (angles : Array String := #[]) (slot := 0) :=
  Json.mkObj [("name", .str name), ("wires", toJson wires), ("angles", toJson angles), ("slot", toJson slot)]

def circuitBlock (ops : Array Json) (output : Array Int := #[]) (test : Int := -1) (one onZero := 0) :=
  Json.mkObj [("ops", .arr ops), ("output", toJson output), ("test", toJson test),
    ("one", toJson one), ("zero", toJson onZero)]

def circuitFlow (qubits : Nat) (blocks : Array Json) (width : Nat) (params : Array String := #[]) :=
  Json.mkObj [("format", .str "llvqm.ir/1"), ("qubits", toJson qubits), ("blocks", .arr blocks),
    ("params", toJson params), ("registers", .arr #[Json.mkObj [("name", .str "out"), ("width", toJson width)]]),
    ("coefficients", Json.mkObj [("name", .null), ("features", .arr #[]), ("symbols", .arr #[]),
      ("equations", .arr #[]), ("hadamard", toJson ["h"])])]

namespace Gate

private def fence (op : Json) :=
  instruction "barrier" (if string op "op" == "barrier" then nums op "wires" else #[0])

def project (ir : Json) : Json :=
  let blocks := (array ir "blocks").mapIdx fun i b =>
    let ops := (array b "ops").map fun op =>
      if gateOp op then instruction (string op "name") (nums op "wires") (strings op "angles")
      else fence op
    if i == 0 then circuitBlock ops else circuitBlock ops #[] (-2) (i-1) (i-1)
  (circuitFlow (max 1 (number ir "qubits")) blocks 0 (strings ir "params")).setObjVal!
    "coefficients" (field ir "coefficients")

def restore (r : Runtime) (ir result : Json) : IO Json := do
  if legacyIR ir then return result
  let before := array ir "blocks"
  let after := array result "blocks"
  require (before.size == after.size) "unexpected number of control blocks"
  let mut blocks := #[]
  for old in before, new in after do
    let fences := (array old "ops").filter (!gateOp ·)
    let mut ops := #[]
    let mut i := 0
    for op in array new "ops" do
      if string op "name" == "barrier" then
        require ((fences[i]?.map fence) == some op) s!"unexpected optimization fence in block {number old "id"}"
        ops := ops.push fences[i]!
        i := i+1
      else ops := ops.push ((without op "slot").setObjVal! "op" (.str "gate"))
    require (i == fences.size) s!"lost optimization fence in block {number old "id"}"
    blocks := blocks.push (old.setObjVal! "ops" (.arr ops))
  let doc := updateFields ir [("blocks", .arr blocks), ("params", field result "params"),
    ("coefficients", field result "coefficients")]
  if portableIR doc then r.control doc.compress false else pure doc

def request (r : Runtime) (ir : Json) (action : String) (args : List (String × Json) := []) : IO Json := do
  let input := if legacyIR ir then ir else project ir
  try
    if ["passes", "availablePasses", "expand", "foldTrace", "erased"].contains action then r.assist input action args
    else r.kernel input action args
  catch e =>
    if !legacyIR ir && e.toString.startsWith "block " then
      let rest := e.toString.drop 6
      let digits := (rest.takeWhile Char.isDigit).copy
      if let some i := digits.toNat? then
        if let some block := (array ir "blocks")[i]? then
          fail s!"block {number block "id"}{rest.drop digits.length}"
    throw e

def bind (r : Runtime) (ir : Json) (bindings : IR.Bindings) : IO Json := do
  if bindings.isEmpty then return ir
  restore r ir (← request r ir "bind" [("bindings", toJson bindings)])

def edits (before after : Json) : IO Json := do
  let mut header := before.setObjVal! "blocks" (field after "blocks")
  if hostIR before && (array after "params").isEmpty then header := header.setObjVal! "params" (.arr #[])
  require ((array before "blocks").size == (array after "blocks").size && header == after)
    "unexpected control program change during gate optimization"
  let mut result := #[]
  for b in array before "blocks", new in array after "blocks" do
    let ops := array b "ops"
    let updated := array new "ops"
    let mut i := 0
    let mut j := 0
    while i < ops.size do
      if !gateOp ops[i]! then
        require (updated[j]? == some ops[i]!) "unexpected control change during gate optimization"
        i := i+1
        j := j+1
      else
        let start := i
        let offset := j
        while i < ops.size && gateOp ops[i]! do i := i+1
        while j < updated.size && gateOp updated[j]! do j := j+1
        let old := ops.extract start i
        let replacement := updated.extract offset j
        if old != replacement then
          result := result.push (Json.mkObj [("block", field b "id"), ("offset", toJson start),
            ("original", .arr old), ("replacement", .arr replacement)])
    require (j == updated.size && b.setObjVal! "ops" (.arr updated) == new)
      "unexpected block change during gate optimization"
  return .arr result

end Gate

/-- Per-block schedule and longest acyclic path. Unresolved cycles do
not imply a finite depth bound. Use only static costs for those graphs. -/
structure PathCost where
  depth : Nat := 0
  doubles : Nat := 0
  multi : Nat := 0
  deriving Inhabited

structure Cost where
  gates : Nat := 0
  rotations : Nat := 0
  doubles : Nat := 0
  multi : Nat := 0
  measurements : Nat := 0
  worst : Option PathCost := none
  deriving Inhabited

def costOf (ir : Json) : Cost := Id.run do
  let blocks := array ir "blocks"
  let mut costs : Std.HashMap Nat PathCost := {}
  let mut remaining : Std.HashMap Nat Nat := {}
  let mut parents : Std.HashMap Nat (Array Nat) := {}
  let mut pending := #[]
  let mut total : Cost := {}
  for b in blocks, i in [:blocks.size] do
    let id := number b "id" i
    let children := successors b
    for c in children do parents := parents.insert c ((parents[c]?.getD #[]).push id)
    if children.isEmpty then pending := pending.push id
    let mut times : Std.HashMap Nat Nat := {}
    let mut part : PathCost := {}
    for op in array b "ops" do
      let name := opName op
      let wires := opWires op
      let stop := (wires.foldl (fun t q => max t (times[q]?.getD 0)) 0) + if name == "barrier" then 0 else 1
      for q in wires do times := times.insert q stop
      if !wires.isEmpty then part := {part with depth := max part.depth stop}
      if name == "measure" then total := {total with measurements := total.measurements + 1}
      else if gateOp op && !["barrier", "reset"].contains name then
        total := {total with gates := total.gates+1, rotations := total.rotations + if name == "rz" then 1 else 0}
        part := {part with
          doubles := part.doubles + if wires.size == 2 then 1 else 0
          multi := part.multi + if wires.size >= 2 then 1 else 0}
    total := {total with doubles := total.doubles + part.doubles, multi := total.multi + part.multi}
    costs := costs.insert id part
    remaining := remaining.insert id children.size
  let mut tail : Std.HashMap Nat PathCost := {}
  let mut visited := 0
  while !pending.isEmpty do
    let i := pending.back!
    pending := pending.pop
    let edge := tail[i]?.getD {}
    let here := costs[i]!
    let cost : PathCost := {
      depth := here.depth + edge.depth, doubles := here.doubles + edge.doubles, multi := here.multi + edge.multi}
    costs := costs.insert i cost
    visited := visited + 1
    for parent in parents[i]?.getD #[] do
      let old := tail[parent]?.getD {}
      tail := tail.insert parent {depth := max cost.depth old.depth, doubles := max cost.doubles old.doubles,
                                  multi := max cost.multi old.multi}
      let n := remaining[parent]!-1
      remaining := remaining.insert parent n
      if n == 0 then pending := pending.push parent
  if visited == blocks.size then return {total with worst := costs[number ir "entry" (blocks.size-1)]?}
  return total

def Cost.metrics (c : Cost) (ir : Json) (tune := "generic") : Json := Id.run do
  let base := Json.mkObj [("gates", toJson c.gates), ("multi_qubit", toJson c.multi),
    ("path_multi_qubit_max", toJson (c.worst.map (·.multi))), ("path_depth_bound", toJson (c.worst.map (·.depth)))]
  let base := if !legacyIR ir || tune == "kingston" then
    base.setObjVal! "non_rz_gates" (toJson (c.gates-c.rotations)) else base
  if !legacyIR ir then return base
  let worst := c.worst.getD {}
  return updateFields base [("qubits", field ir "qubits"), ("blocks", toJson (array ir "blocks").size),
    ("two_qubit", toJson c.doubles), ("measurements", toJson c.measurements),
    ("path_two_qubit_max", toJson worst.doubles), ("cost", toJson (c.gates + 2*c.multi + worst.depth))]

def Cost.score (c : Cost) (tune : String) : Nat × Nat × Nat :=
  match c.worst with
  | none => (c.multi, if tune == "kingston" then c.gates-c.rotations else c.gates, 0)
  | some w => match tune with
    | "kingston" => (w.multi, c.gates-c.rotations, w.depth)
    | "forte" => (w.multi, c.gates, w.depth)
    | "h2" => (w.depth, w.multi, c.gates)
    | _ => (w.multi, w.depth, 0)

end LLVQM.CLI
