import Driver.SourceMap

/-! Follow checked rewrites using the kernel's actual order, erasures
and exact folding decisions. Keep the original block labels for control. -/
namespace LLVQM.CLI
open Lean

def cancellations := ["x", "cx", "ccx", "h", "y", "z", "cy", "cz", "ch", "swap", "cswap", "s", "t"]
def foldPasses := ["fold-phase", "fold-rotations", "fold-nested"]
def controlPasses := ["control-const", "control-dead", "control-hoist"]
def allPasses := ["fold-phase", "fold-rotations"] ++ cancellations ++ ["merge-rz", "fold-nested"]

def inverseRule (a b : Json) : Option String := do
  guard (gateOp a && gateOp b)
  let left := string a "name"
  let right := string b "name"
  let same := field a "wires" == field b "wires"
  if ["s", "sdg", "t", "tdg"].contains left then
    guard (same && (left ++ "dg" == right || right ++ "dg" == left))
    return (left.take 1).copy
  guard (left == right && cancellations.contains left &&
    (same || (left == "swap" && nums a "wires" == (nums b "wires").reverse)))
  return left

def passNames (event : Json) :=
  if let .ok name := event.getObjValAs? String "pass" then #[name] else strings event "pass"

namespace SourceMap

private def change (rule : String) (block : Nat) (points : Array Json) (reason : String)
    (index : Option Nat := none) (isZero := false) : Json :=
  let doc := Json.mkObj [("rule", .str rule), ("block", toJson block), ("originals", .arr points),
                         ("reason", .str reason)]
  let doc := if let some i := index then doc.setObjVal! "instruction" (toJson i) else doc
  if isZero then doc.setObjVal! "zero" (.bool true) else doc

private def controlAdvance (m : SourceMap) (before after event : Json) : IO SourceMap := do
  let rule := string event "pass"
  let mut old : Std.HashMap Nat (Array Json) := {}
  let mut kept : Std.HashSet Address := {}
  let mut result : Origins := {}
  let mut edits := m.changes
  for b in array before "blocks" do old := old.insert (number b "id") ((array b "ops").push (field b "term"))
  let rows ← getAs (α := Array (Array Address)) event "origins"
  require (rows.size == (array after "blocks").size) "invalid control rewrite origins"
  for b in array after "blocks", row in rows do
    let id := number b "id"
    let ops := (array b "ops").push (field b "term")
    require (row.size == ops.size) "invalid control instruction origins"
    for op in ops, key in row, i in [:row.size] do
      let (label, start) := key
      let some original := (old[label]?.getD #[])[start]? | fail "invalid control instruction origin"
      kept := kept.insert key
      let points := m.atIndex label start
      result := result.insert (id,i) points
      if op != original || label != id then
        let text := if label != id then "Moved invariant computation." else "Rewrote operands or control transfer."
        edits := edits.push (change rule label points text (some start))
  for b in array before "blocks" do
    let id := number b "id"
    for j in [:old[id]!.size] do
      if !kept.contains (id,j) then
        edits := edits.push (change rule id (m.atIndex id j)
          "Removed dead computation or unreachable instruction." (some j))
  return {origins := result, changes := edits}

private structure Item where
  op : Json
  points : Array Json
  start : Nat
  deriving Inhabited

private def rotate (items : Array Item) (rounds : Array (Array Nat)) (id : Nat)
    (edits : Array Json) : IO (Array Item × Array Json) := do
  let mut current := items
  let mut changes := edits
  for positions in rounds.push #[] do
    let mut stack : Array Item := #[]
    for item in current do
      if let some last := stack.back? then
        if string last.op "name" == "rz" && string item.op "name" == "rz" &&
            field item.op "wires" == field last.op "wires" then
          stack := stack.pop.push {last with points := last.points ++ item.points}
          continue
      stack := stack.push item
    let removed := Std.HashSet.ofArray positions
    for j in positions do
      let some item := stack[j]? | fail "invalid erasure position"
      changes := changes.push (change "merge-rz" id item.points "An exact zero Z rotation is the identity." none true)
    current := #[]
    for item in stack, i in [:stack.size] do
      if !removed.contains i then current := current.push item
  return (current, changes)

def advance (m : SourceMap) (r : Runtime) (before after event : Json) : IO SourceMap := do
  let rules := passNames event
  if rules == #["bind"] then return m
  if (event.getObjVal? "origins").isOk then return ← controlAdvance m before after event
  let left := if legacyIR before then before else Gate.project before
  let right := if legacyIR after then after else Gate.project after
  let labels := (array before "blocks").mapIdx fun i row => number row "id" i
  let mut result : Origins := {}
  let mut edits := m.changes
  if rules == #["group-wires"] then
    result := m.origins
    let order ← getAs (α := Array (Array Nat)) event "order"
    for id in labels, row in order do
      for start in row, j in [:row.size] do
        let pts := m.atIndex id start
        result := result.insert (id,j) pts
        if j != start then
          edits := edits.push (change "group-wires" id pts
            "Independent gates on disjoint wires can exchange order." (some j))
    return {origins := result, changes := edits}
  let fold := rules.size == 1 && foldPasses.contains rules[0]! && left != right
  let rotations := rules == #["merge-rz"]
  let actions ← if fold then do
      let doc ← r.assist left "foldTrace" [("passes", toJson rules)]
      IO.ofExcept (fromJson? (α := Array (Array String)) doc)
    else pure #[]
  let rounds ← if rotations && left != right then do
      IO.ofExcept (fromJson? (α := Array (Array (Array Nat))) (← r.assist left "erased"))
    else pure #[]
  for b in array left "blocks", updated in array right "blocks", id in labels, i in [:labels.size] do
    let mut stack : Array Item := #[]
    let ops := array b "ops"
    let target := array updated "ops"
    for op in ops, j in [:ops.size] do
      let mut item : Item := {op, points := m.atIndex id j, start := j}
      if fold then
        let action := (actions[i]?.getD #[])[j]?.getD ""
        if ["merge", "cancel"].contains action then
          let some prev := stack.back? | fail "invalid folding stack"
          stack := stack.pop
          item := {op := .null, points := prev.points ++ item.points, start := prev.start}
        if ["drop", "cancel"].contains action then
          edits := edits.push (change rules[0]! id item.points
            "The exact operator is the identity, including its phase." none true)
        else if ["keep", "merge"].contains action then stack := stack.push item
        else fail "unknown folding decision"
        continue
      if !rotations then
        if let some prev := stack.back? then
          if let some rule := inverseRule prev.op op then
            if rules.contains rule then
              stack := stack.pop
              edits := edits.push (change rule id (prev.points ++ item.points) "Adjacent inverse gates cancel.")
              continue
      stack := stack.push item
    if !rounds.isEmpty then
      let (combined, changed) ← rotate stack (rounds[i]?.getD #[]) id edits
      stack := combined
      edits := changed
    require (stack.size == target.size) "rewrite location count does not match reconstructed instructions"
    for item in stack, op in target, j in [:target.size] do
      if item.op == .null then
        edits := edits.push (change rules[0]! id item.points
          "Adjacent gates on the same wires add their exact angles." (some j))
      else
        require (string item.op "name" == string op "name" && field item.op "wires" == field op "wires")
          "rewrite location does not match the reconstructed instruction"
        if rotations && string op "name" == "rz" && item.points.size > (m.atIndex id item.start).size then
          edits := edits.push (change "merge-rz" id item.points
            "Adjacent Z rotations on one wire add their exact angles." (some j))
      result := result.insert (id,j) item.points
    result := result.insert (id,target.size) (m.atIndex id ops.size)
  return {origins := result, changes := edits}

end SourceMap
end LLVQM.CLI
