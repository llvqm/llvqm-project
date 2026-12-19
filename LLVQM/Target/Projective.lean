import LLVQM.PhaseFamily
import LLVQM.Target.Check

/-! Standalone terminal readout only. This rule belongs at the final
    device boundary and is deliberately absent from Checked.optimize. -/
namespace LLVQM.Target.Projective

structure Slice where
  body : List Op
  reads : List Op
  output : List Int

def Slice.block (s : Slice) : Block :=
  { ops := s.body ++ s.reads, output := s.output }

def coherent (x : Op) : Bool := x.name != "measure" && x.name != "reset"

def eligible (g : Flow) : Result Slice :=
  let b := g.blocks[0]?.getD ({ ops := [] } : Block)
  let body := b.ops.takeWhile (·.name != "measure")
  let s : Slice := ⟨body,b.ops.drop body.length,b.output⟩
  if g.blocks = #[s.block] ∧ s.body.all coherent = true ∧
      s.reads.all (·.name == "measure") = true ∧ s.reads ≠ [] ∧
      s.output.any (· >= 0) = true then .ok s
  else .error "projective export requires a single static block with public terminal measurement and no reset"

/-- Only remove a complete tensor on all wires following an X preparation.
    Check the size first so a sparse, wide input never builds a large pattern. -/
def shorten (n : Nat) (body : List Op) : List Op × Nat :=
  let pre := body.take (body.length - 9*n)
  if 9*n ≤ body.length ∧ pre.all (fun u => u.name == "x" || u.name == "barrier") = true ∧
      body = pre ++ PhaseFamily.gates n then (pre,n)
  else (body,0)

structure Reduction where
  source : Slice
  retained : List Op
  exponent : Nat
  reduced : Checked

def replaceBody (g : Flow) (s : Slice) (xs : List Op) : Flow :=
  {g with blocks := #[{s with body := xs}.block]}

def reduce (p : Checked) : Result Reduction := do
  let s ← eligible p.flow
  let r := shorten p.flow.qubits s.body
  let q ← (replaceBody p.flow s r.1).validate
  return ⟨s,r.1,r.2,q⟩

/-- Internal routing preview. The final checker always reconstructs the
    reduction and the scalar from the original, exact checked input. -/
def preview (p : Checked) (bindings : IR.Bindings) : Result Lean.Json := do
  Check.checkSource p bindings
  let r ← reduce p
  let e ← OpenQASM.kingston r.reduced bindings false
  return Lean.Json.mkObj [("mode", Lean.toJson "projective"),
    ("zeta8Exponent", Lean.toJson r.exponent), ("expanded", Lean.toJson e.flow)]

end LLVQM.Target.Projective
