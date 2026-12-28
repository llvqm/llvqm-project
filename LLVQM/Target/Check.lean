import LLVQM.Target.Kingston
import LLVQM.Target.Forte
import LLVQM.Target.H2
import LLVQM.Target.Transport

/-! A proposal contains decisions only. Every operation is reconstructed
from the checked input, including the final device-specific projection. -/
namespace LLVQM.Target.Check
open IR

structure Proposal where
  passes : List String
  bindings : Bindings
  device : String
  revision : String
  placement : List Nat
  graph : Routing.Graph
  initialZero : Bool
  alternate : Bool
  hints : Array (List Routing.Hint)
  phaseSpare : Bool := false
  rules : Nat := Routing.currentRules

def backend (alt : Bool) (f : Phase.Family) (rules := Routing.currentRules) : Native.Backend :=
  let b := match f with
    | .kingston => Kingston.backend alt
    | .forte => Forte.backend alt
    | .h2 => H2.backend alt
  {b with legacyJoins := rules < 4}

/-- The residuals of the unrouted runs after merging their pulses. A failure
only loses the suggestion of an optional phase wire. -/
def mergedResiduals (rules : Nat) (f : Phase.Family) (c : Flow) : List Angle :=
  match c.blocks.mapM (Native.draftBlock (backend false f rules) c.qubits true) with
  | .ok drafts => Native.residuals drafts
  | .error _ => []

inductive View where
  | kingston
  | forte (tape : Forte.Tape)
  | h2 (image : H2.Image)

def project (p : Program) (rules : Nat := Routing.currentRules) : Phase.Family → Result View
  | .kingston => do
    let _ ← Routing.structuredFlow p.flow rules
    return .kingston
  | .forte => do return .forte (← Forte.terminal p)
  | .h2 => do return .h2 (← H2.pack p)

structure Output where
  optimized : Checked
  candidate : Native.Candidate
  view : View

def Output.program (r : Output) : Program :=
  match r.view with
  | .h2 image => image.program
  | _ => r.candidate.native.program

/-- Validate the original angle obligations even when optimization can
    eliminate the only occurrence of a bound parameter. -/
def checkSource (p : Checked) (bindings : Bindings) : Result Unit := do
  let env ← environment {params := p.flow.params} bindings
  p.flow.checkStage (some env)

def rebuild (p : Checked) (s : Proposal) : Result Output := do
  let f ← Phase.family s.device
  checkSource p s.bindings
  let q ← p.optimize s.passes
  let r ← Native.compile q s.bindings (backend s.alternate f s.rules) s.device s.revision
    s.placement s.graph s.initialZero s.hints s.phaseSpare s.rules
  unless Routing.Transport.check p.flow.qubits r.native.ctx.n s.placement r.expanded.flow
      r.routed.program.flow r.routed.parts do
    throw "failed to match logical and physical routing traces"
  let v ← project r.native.program s.rules f
  return ⟨q,r,v⟩

/-- Audit.lean checks this exported name against the actual composition theorem. -/
def theoremName := "LLVQM.Target.Check.rebuild_sound"

def Output.describe (r : Output) (contract segmentTheorem : String) : Lean.Json :=
  let base := (r.candidate.json.setObjVal! "program" (Lean.toJson r.program)).setObjVal!
    "optimized" (Lean.toJson r.optimized.flow)
  let base := base.setObjVal! "theorem" (Lean.toJson contract)
  let base := base.setObjVal! "realization" (Lean.Json.mkObj [
    ("coefficients",Lean.toJson r.optimized.flow.coefficients),
    ("target",.str "complex"),
    ("stage",Lean.toJson (r.optimized.flow.coefficients.stage?.toOption.join)),
    ("term",.str segmentTheorem)])
  match r.view with
  | .kingston => base
  | .forte t => base.setObjVal! "terminal" (Lean.toJson t)
  | .h2 image => base.setObjVal! "qir" (Lean.Json.mkObj [
      ("major",Lean.toJson image.major), ("minor",Lean.toJson image.minor),
      ("results",Lean.toJson image.results)])

def Output.json (r : Output) : Lean.Json :=
  r.describe theoremName "LLVQM.Target.Check.rebuild_segments"

end LLVQM.Target.Check
