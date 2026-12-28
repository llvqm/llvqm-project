import LLVQM.Target.Projective

/-! Reconstruct a measured artifact without allocating a phase carrier.
    Every pulse is still verified against its local template. The single
    residual belongs to the entire operator, including its routing. -/
namespace LLVQM.Target.Projective
open IR Native

def emit (b : Backend) (n : Nat) (merge : Bool) : Group → Result Segment
  | .event op => do
    unless Phase.fence op do throw "unexpected projective event"
    return ⟨.event op,⟨[op],[1],Phase.zero,none⟩,[]⟩
  | .run xs => do
    let plain ← raw b n xs
    -- The scalar is free here, so a merged run never costs more pulses.
    let d := (if merge then Native.shorten b n plain else none).getD plain
    unless d.ops.all (fun u => !Phase.fence u && (decide (b.family = .forte) || standardPulse u)) do
      throw "projective output contains an unreadable pulse"
    return ⟨.run xs,d,[]⟩

def lower (b : Backend) (g : Routing.Graph) (p : Program) (rules : Nat := Routing.currentRules) :
    Result Native.Output := do
  let s ← eligible p.flow
  let segments ← (groups s.block.ops).mapM (emit b p.flow.qubits (rules ≥ 3))
  unless segments.flatMap (·.group.inputs) = s.block.ops do
    throw "projective segmentation mismatch"
  let c : Context := ⟨b,p.flow.qubits,p.placement,none,g,false⟩
  return ⟨p,c,#[⟨s.block,segments⟩],⟨none,"standalone measured output with global phase witness"⟩⟩

def amount (ss : List Segment) : Angle :=
  ss.foldr (fun s acc => OpenQASM.addAngle s.data.amount acc) Phase.zero

def nativeAngle (o : Native.Output) : Angle :=
  amount ((o.traces[0]?).map Trace.segments |>.getD [])

structure Output where
  result : Check.Output
  exponent : Nat

def Output.angle (o : Output) := nativeAngle o.result.candidate.native

def rebuild (p : Checked) (s : Check.Proposal) (keep : Nat := 0) : Result Output := do
  let f ← Phase.family s.device
  Check.checkSource p s.bindings
  let _ ← eligible p.flow
  let q ← p.optimize s.passes
  let r ← reduce q keep
  let expanded ← OpenQASM.kingston r.reduced s.bindings false
  let routed ← Routing.route expanded s.device s.revision s.placement s.graph s.hints
  let out ← lower (Check.backend s.alternate f s.rules) s.graph routed.program s.rules
  unless Routing.Transport.check p.flow.qubits out.ctx.n s.placement expanded.flow
      routed.program.flow routed.parts do
    throw "failed to match logical and physical routing traces"
  let v ← Check.project out.program s.rules f
  unless (← parseAngle [] (nativeAngle out).render) = nativeAngle out do
    throw "projective angle serialization mismatch"
  return ⟨⟨q,⟨expanded,routed,out⟩,v⟩,r.exponent⟩

def theoremName := "LLVQM.Target.Projective.rebuild_sound"

def Output.json (o : Output) : Lean.Json :=
  let j := o.result.describe theoremName "LLVQM.Target.Projective.rebuild_segments"
  j.setObjVal! "residual" (Lean.Json.mkObj [
    ("zeta8Exponent",Lean.toJson o.exponent), ("nativeAngle",.str o.angle.render)])

end LLVQM.Target.Projective
