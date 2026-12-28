import Driver.LinkTarget

/-! Enforce each input's own numerical contract before composing or
optimizing it. In particular, inverse cancellation cannot make a missing
or illegal binding valid. -/
namespace LLVQM.CLI
open Lean

structure Lowered where
  circuits : Array Json
  ir : Json
  info : SourceMap
  main : Program
  hostBindings : IR.Bindings
  limit : Nat

private def Build.savePart (b : Build) (c : Circuit) (stage : String) (part : Option Nat) : IO Unit := do
  if !b.args.has "-save-temps" then return
  let key := (part.map fun i => s!"part{i}.").getD ""
  let root := if stage == "bound" then none else b.args.value? "--root"
  for (name, data) in ← c.snapshot b.runtime stage root do b.save (key ++ name) data

def Build.lowerPrograms (b : Build) (original : Array Program) (policy : Policy) : IO Lowered := do
  let a := b.args
  let r := b.runtime
  let lto := a.enabled "lto"
  let device := !a.arch.isEmpty
  let limit ← a.natural "--max-qubits" 20
  let mut main := original.back!
  let legacy := legacyIR main.ir
  let multiple := original.size > 1
  let track := a.debug || policy.reporting || policy.requested || device || multiple ||
    a.has "-save-temps" || !(← a.warningPolicy).isEmpty
  let mut maps ← if track then original.mapM (SourceMap.start r ·) else pure (Array.replicate original.size {})
  let raw := original.map Program.ir
  LogicalLink.validate b.diagnostics raw maps (lto || !legacy || device)
  warnPrograms r b.diagnostics a original true (some maps)
  let mut programs ← LogicalLink.liftStages r raw
  if legacy && !device then
    QIR.checkCapacity main.ir limit
    require (!a.has "--lean-sdk") "--lean-sdk requires a version 2 executable"
  let mut bindings ← distributeBindings programs (← a.bindings)
  let hostBindings := if main.hosted then bindings.back! else []
  let kind := if device then a.arch else if legacy then "qir" else "control/2"
  for ir in programs, args in bindings, i in [:programs.size] do
    b.traceCmd ["qlink",s!"part{i}",policy.label,"lower",kind]
    if device then
      if legacy || i+1 == programs.size then Device.validateInput b ir args maps[i]!
      else discard <| Gate.request r ir "expand" [("bindings", toJson args)]
    else validateOriginal r ir args limit
  if lto then b.traceCmd ["logical-lto", toString programs.size,"parts","check","bind","compose",policy.label]
  if multiple && (lto || !legacy) then
    let mut bound := #[]
    for ir in programs, m in maps, args in bindings, i in [:programs.size] do
      let c ← b.circuit ir m args policy #["bound"]
      bound := bound.push c.bound
      if lto then b.savePart c "bound" (some i)
    let (before, info) ← LogicalLink.join r bound maps
    if main.hosted then
      let prelude := bound.pop.flatMap (fun p => array (array p "blocks")[0]! "ops")
      let (layout, _) ← LogicalLink.join r (bound.pop.push main.ir)
      main := {main with details := updateFields main.details [("prelude", .arr prelude), ("layout", layout)]}
    if lto then
      programs := #[before]
      bindings := #[[]]
      maps := #[info]
  let mut circuits := #[]
  let mut selected := #[]
  let stop := if legacy && !device then "lowered" else "llqir"
  for ir in programs, args in bindings, m in maps, i in [:programs.size] do
    let c ← b.circuit ir m args policy #[stop]
    circuits := circuits.push (c.graph stop)
    selected := selected.push c.info
    b.savePart c stop (if programs.size == 1 then none else some i)
  let (ir, info) ← LogicalLink.join r circuits selected
  if !legacy then
    if !device && ir != main.ir then validateOriginal r ir [] limit
    circuits := #[ir]
  return {circuits, ir, info, main, hostBindings, limit}

end LLVQM.CLI
