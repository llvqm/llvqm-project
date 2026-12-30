import Driver.QasmExpand

/-! Turn assignments into immutable measurement slots. A work list
constructs successors before their parent. Equal classical states rejoin
without copying the rest of the circuit into both branches. -/
namespace LLVQM.CLI.OpenQasm
open Lean

-- Both arms keep their parent state alive. Share unchanged subtrees on a
-- split instead of copying a whole hash table on the first write.
private abbrev Values := Std.TreeMap Nat Int
private abbrev Facts := Std.TreeMap Nat Bool

private def resolve (values changes : Values) : Bit → IO Int
  | .lit b => pure (if b then -2 else -1)
  | .cell k => do
    let some v := changes[k]? <|> values[k]? | fail s!"read before write: bit {k}"
    return v

private def straight (arm : Array Step) (values : Values) : IO (Option (Array Json × Values)) := do
  -- A write that restores the incoming value has no effect on the join.
  let mut changes : Values := {}
  let mut ops := #[]
  for step in arm do
    match step with
    | .gate op => ops := ops.push op
    | .assign k src =>
      let v ← resolve values changes src
      changes := if values[k]? == some v then changes.erase k else changes.insert k v
    | _ => return none
  return some (ops,changes)

private inductive Work where
  | path (todo : List Step) (values : Values) (facts : Facts)
  | join (ops : Array Json) (slot : Int) (yes no : Array Json)
  | branch (ops : Array Json) (slot : Int)

private def add (room : Budget) (blocks ops : Array Json) (out : Array Int := #[])
    (test : Int := -1) (one onZero := 0) : IO (Array Json) := do
  let size := ops.foldl (fun n op => n + 1 + (opWires op).size +
    (strings op "angles").foldl (fun x a => x + a.length) 0) 0
  spend room size
  return blocks.push (circuitBlock ops out test one onZero)

private def build (steps : Array Step) (l : Layout) (room expansion : Budget) : IO (Array Json) := do
  let budget ← IO.mkRef limit
  let mut blocks : Array Json := #[]
  let mut fresh := 0
  let mut stack := [Work.path steps.toList {} {}]
  let mut answers : Array Nat := #[]
  repeat
    let task :: rest := stack | break
    stack := rest
    match task with
    | .branch ops slot =>
      let no := answers.back!
      let yes := answers.pop.back!
      answers := answers.pop.pop.push blocks.size
      blocks ← add room blocks ops #[] slot yes no
    | .join ops slot left right =>
      let join := answers.back!
      let yes := if left.isEmpty then join else blocks.size
      if !left.isEmpty then blocks ← add room blocks left #[] (-2) join join
      let no := if right.isEmpty then join else blocks.size
      if !right.isEmpty then blocks ← add room blocks right #[] (-2) join join
      answers := answers.pop.push blocks.size
      blocks ← add room blocks ops #[] slot yes no
    | .path todo state facts =>
      spend budget 1
      let mut cursor := todo
      let mut values := state
      let mut ops := #[]
      repeat
        let step :: tail := cursor | do
          spend budget l.bits.size
          let output ← l.bits.mapM fun k => do
            let some x := values[k]? | fail "public bit not defined on every path"
            pure x
          answers := answers.push blocks.size
          blocks ← add room blocks ops output
          break
        cursor := tail
        spend budget 1
        match step with
        | .gate op => ops := ops.push op
        | .assign dest src => values := values.insert dest (← resolve values {} src)
        | .measure wires cells =>
          spend expansion wires.size
          spend budget (wires.size - 1)
          for q in wires, i in [:wires.size] do
            ops := ops.push (instruction "measure" #[q] #[] fresh)
            if let some k := cells[i]? then values := values.insert k (Int.ofNat fresh)
            fresh := fresh+1
        | .branch test yes no =>
          let slot ← resolve values {} test
          if slot < 0 || facts.contains slot.toNat then
            let take := if slot < 0 then slot == -2 else facts[slot.toNat]!
            cursor := (if take then yes else no).toList ++ cursor
            continue
          if !cursor.isEmpty then
            let left ← straight yes values
            let right ← straight no values
            if let (some (lops, lv), some (rops, rv)) := (left,right) then
              if lv.size == rv.size && lv.toList == rv.toList then
                spend budget (yes.size + no.size + 2)
                let joined := lv.foldl (fun env k v => env.insert k v) values
                stack := .path cursor joined facts :: .join ops slot lops rops :: stack
                break
          stack := .path (yes.toList ++ cursor) values (facts.insert slot.toNat true) ::
                   .path (no.toList ++ cursor) values (facts.insert slot.toNat false) ::
                   .branch ops slot :: stack
          break
  require (answers == #[blocks.size - 1] && !blocks.isEmpty) "incomplete OpenQASM graph"
  return blocks

def readNodes (text : String) (nodes : Array Node) (fromQpy := false) : IO Json := do
  let l ← layout text nodes fromQpy
  let remaining ← IO.mkRef limit
  let steps ← expand l remaining l.defs.constants l.code
  let room ← IO.mkRef (4000000 + 2*text.length + 40*(limit - (← remaining.get)))
  let blocks ← build steps l room remaining
  return (circuitFlow l.qcount blocks l.bits.size l.params).setObjVal! "registers" l.registers

def read (text : String) (fromQpy := false) : IO Json := do
  readNodes text (← parse text) fromQpy

end LLVQM.CLI.OpenQasm
