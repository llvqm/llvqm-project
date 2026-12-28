import Driver.Stages
import Driver.Tool

/-! A coherent prefix falls through exactly once. If the control entry
also has a back edge, give the prefix its own preheader so later visits
go directly to the original entry. -/
namespace LLVQM.CLI.LogicalLink
open Lean

private def invalid (d : Diagnostics) (info : SourceMap) (part label index : Nat)
    (reason : String) : IO Unit := do
  d.emit {message := s!"stage {part+1} {reason}", code := "llvqm.link.stage",
          points := (info.known label index).map jsonPoint}
  fail ""

def validate (d : Diagnostics) (programs : Array Json) (maps : Array SourceMap) (exact := true) : IO Unit := do
  let main := programs.back!
  for part in [:programs.size-1] do
    let ir := programs[part]!
    let legacy := legacyIR ir
    let blocks := array ir "blocks"
    let first := blocks[0]!
    let label := number first "id"
    let ops := array first "ops"
    let reject := invalid d maps[part]! part
    if !legacy && (legacyIR main || !portableIR ir) then
      if hostIR ir then
        for b in blocks do
          if let some i := (array b "ops").findIdx? (string · "op" == "host") then
            reject (number b "id") i "cannot contain a host call"
      reject label 0 "must have the same IR version as the entry"
    if field ir "qubits" != field main "qubits" then
      reject label 0 s!"qubit count {number ir "qubits"} differs from entry count {number main "qubits"}"
    if outputWidth ir != 0 || blocks.size != 1 then
      reject label ops.size "must have no output and a single straight-line block"
    if legacy then
      if (field first "test").compress != "-1" || !(array first "output").isEmpty then
        reject label ops.size "must have no output and return without a branch"
    else
      if !(array ir "inputs").isEmpty then
        reject label 0 "cannot require runtime input ports. Specialize the stage with constants."
      let term := field first "term"
      if term != Json.mkObj [("op", .str "return"), ("bits", .arr #[])] then
        reject label ops.size s!"must end in return [] (got {string term "op"})"
    for op in ops, j in [:ops.size] do
      let name := string op (if legacy then "name" else "op")
      if (if legacy then ["measure","reset"].contains name else !["gate","barrier"].contains name) then
        reject label j s!"must contain only gates and barriers, got {name}"
    if exact && field ir "coefficients" != field main "coefficients" then
      reject label 0 "coefficient model differs from the entry. Use the same exact model for all stages."

def liftStages (r : Runtime) (programs : Array Json) : IO (Array Json) := do
  if legacyIR programs.back! then return programs
  let mut lifted := #[]
  for p in programs do
    if !legacyIR p then lifted := lifted.push p
    else
      let ops := (array (array p "blocks")[0]! "ops").map fun op =>
        if string op "name" == "barrier" then Json.mkObj [("op", .str "barrier"), ("wires", field op "wires")]
        else (without op "slot").setObjVal! "op" (.str "gate")
      let term := Json.mkObj [("op", .str "return"), ("bits", .arr #[])]
      let block := Json.mkObj [("id", toJson (0 : Nat)), ("params", .arr #[]), ("ops", .arr ops), ("term", term)]
      let ir := updateFields p [("format", .str "llvqm.ir/2"), ("inputs", .arr #[]), ("registers", .arr #[]),
        ("entry", toJson (0 : Nat)), ("blocks", .arr #[block])]
      lifted := lifted.push (← r.control ir.compress false)
  return lifted

def join (r : Runtime) (programs : Array Json) (maps : Array SourceMap := #[]) : IO (Json × SourceMap) := do
  require (!programs.isEmpty) "missing link inputs"
  let body := programs.back!
  if programs.size == 1 then return (body, maps.back?.getD {})
  let required := if hostIR body then programs.pop else programs
  require (required.all fun p => (array p "params").isEmpty) "bind all angles before linking coherent stages"
  let blocks := array body "blocks"
  let entry := number body "entry" (blocks.size-1)
  let split := !legacyIR body && blocks.any (fun b => (successors b).contains entry)
  let start := if split then 1 + (blocks.foldl (fun n b => max n (number b "id")) 0) else entry
  let mut ops := #[]
  let mut origins : Origins := {}
  let mut changes := #[]
  for program in programs, part in [:programs.size] do
    let final := part+1 == programs.size
    let added := array (array program "blocks")[0]! "ops"
    if let some info := maps[part]? then
      let mark := fun (point : Json) => point.setObjVal! "part" (toJson part)
      let rows := array program "blocks"
      for b in rows, n in [:rows.size] do
        let id := number b "id" n
        for j in [:(array b "ops").size+1] do
          if !final && j == added.size && !(split && part+2 == programs.size) then continue
          let key := if final then (id, if split || id != entry then j else ops.size+j) else (start, ops.size+j)
          origins := origins.insert key ((info.atIndex id j).map mark)
      changes := changes ++ info.changes.map mark
    if !final then ops := ops ++ added
  let mut ir := body
  if split then
    let args := (array body "inputs").map fun p => Json.mkObj [("ref", field p "name")]
    let edge := Json.mkObj [("target", toJson entry), ("args", .arr args)]
    let term := Json.mkObj [("op", .str "jump"), ("edge", edge)]
    let head := Json.mkObj [("id", toJson start), ("params", field body "inputs"), ("ops", .arr ops), ("term", term)]
    ir := updateFields body [("entry", toJson start), ("blocks", .arr (blocks.push head))]
  else
    let rows := blocks.mapIdx fun i b => if number b "id" i != entry then b
      else b.setObjVal! "ops" (.arr (ops ++ array b "ops"))
    ir := body.setObjVal! "blocks" (.arr rows)
  if legacyIR body then ir ← r.kernel ir
  else if portableIR body then ir ← r.control ir.compress false
  return (ir, {origins,changes})

end LLVQM.CLI.LogicalLink
