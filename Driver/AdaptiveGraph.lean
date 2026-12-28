import Driver.ControlData
import Driver.QIRRead

/-! In adaptive QIR a phi argument is used at the end of its particular
predecessor. Propagate the other cross-block uses to a fixed point and
materialize them as explicit LLQIR 2 block parameters. -/
namespace LLVQM.CLI.Adaptive
open Lean ControlData

abbrev Names := Std.HashSet String
abbrev Incoming := Std.HashMap String Json

structure Region where
  label : String := ""
  phis : Array (String × Incoming) := #[]
  defined : Names := {}
  ops : Array Json := #[]
  last : Json := .null
  deriving Inhabited

structure Graph where
  qubits : Nat
  results : Nat
  layout : Option Json := none
  labels : Std.HashMap String Nat := {}
  blocks : Array Region := #[]
  types : Std.HashMap String String := {}
  values : Std.HashMap String String := {}
  defined : Names := {}
  width : Option Nat := none
  deriving Inhabited

private structure Demand where
  seen : Std.HashSet (Nat × String) := {}
  queue : Array (Nat × String) := #[]

private def Demand.use (d : Demand) (g : Graph) (i : Nat) (arg : Json) : Demand := Id.run do
  let .str x := field arg "ref" | return d
  if g.blocks[i]!.defined.contains x || d.seen.contains (i,x) then return d
  return {seen := d.seen.insert (i,x), queue := d.queue.push (i,x)}

private def predecessors (g : Graph) : IO (Array Names) := do
  let mut preds : Array Names := Array.replicate g.blocks.size {}
  for b in g.blocks do
    for (_,e) in ControlPass.edges b.last do
      let some j := g.labels[string e "target"]? | fail "unknown destination"
      preds := preds.modify j (·.insert b.label)
  return preds

private def extraUses (g : Graph) (preds : Array Names) : IO (Array (Array String)) := do
  let mut d : Demand := {}
  for b in g.blocks, i in [:g.blocks.size] do
    for (_,row) in b.phis do
      require (row.size == preds[i]!.size && preds[i]!.toList.all row.contains) "phi predecessor mismatch"
      for (pred,x) in row do d := d.use g g.labels[pred]! x
    for v in b.ops do
      for x in array v "args" do d := d.use g i x
    for x in array b.last "bits" do d := d.use g i x
    d := d.use g i (field b.last "cond")
  let mut remaining := 1000000
  let mut pos := 0
  let mut extra := Array.replicate g.blocks.size (#[] : Array String)
  while pos < d.queue.size do
    let (i,x) := d.queue[pos]!
    require (i != 0) "SSA definition does not dominate use"
    extra := extra.modify i (·.push x)
    pos := pos+1
    for pred in preds[i]! do
      require (remaining > 0) "too many SSA transfers"
      remaining := remaining-1
      d := d.use g g.labels[pred]! (ref x)
  return extra.map (·.qsort (· < ·))

def resolve (g : Graph) : IO Json := do
  let msg := "incomplete entry, entry back edge or undefined SSA value"
  require (!g.blocks.isEmpty && g.values.size == g.defined.size) msg
  let preds ← predecessors g
  require (preds[0]!.isEmpty && g.blocks[0]!.phis.isEmpty) msg
  let extra ← extraUses g preds
  let mut blocks := #[]
  for b in g.blocks, i in [:g.blocks.size] do
    let params := (b.phis.map Prod.fst ++ extra[i]!).map fun k => param k (g.types[k]! == "i64")
    let mut last := b.last
    for (key,e) in ControlPass.edges b.last do
      let j := g.labels[string e "target"]!
      let args := (g.blocks[j]!.phis.map fun (_,row) => row[b.label]!) ++ extra[j]!.map ref
      last := last.setObjVal! key (edge j args)
    blocks := blocks.push (block i params b.ops last)
  let width := g.width.getD 0
  let regs := if width == 0 then #[] else #[Json.mkObj [("name",.str "out"),("width",toJson width)]]
  return program g.qubits (g.layout.getD (.arr regs)) blocks

end LLVQM.CLI.Adaptive
