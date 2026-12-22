import LLVQM.Target.Verify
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

/-- Only fixed single-qubit gates are candidates. The certificate checks
    the full 2 × 2 product, including both off-diagonal entries. -/
def fixed (u : Op) : Bool :=
  u.angles.isEmpty && ["id","x","y","z","h","s","sdg","t","tdg","sx"].contains u.name

def certify (n a : Nat) (ops : List Op) : Option Nat :=
  if a < n ∧ ops.all fixed = true then
    match Exact.evalOne a ops with
    | .ok m => (List.range 8).find? fun k =>
        Exact.equal m (Exact.ident.scale (Exact.phase 0 ((k : Rat)/4)))
    | .error _ => none
  else none

/-- Search longest first, stopping at the first fence or change of support.
    The window bounds the work per instruction independently of flow width. -/
def window (a : Nat) (ops : List Op) :=
  ((ops.take 12).takeWhile fun x => x.wires == [a] && fixed x).length

def search (n a : Nat) (ops : List Op) : Nat → Option (Nat × Nat)
  | 0 => none
  | d + 1 =>
    match certify n a (ops.take (d+1)) with
    | some k => some (d+1,k)
    | none => search n a ops d

def shortenAux (n : Nat) : Nat → List Op → List Op × Nat
  | 0, xs => (xs,0)
  | _+1, [] => ([],0)
  | fuel+1, x :: xs =>
    let a := x.wires.headD 0
    match search n a (x :: xs) (window a (x :: xs)) with
    | some (size,k) =>
      let r := shortenAux n fuel ((x :: xs).drop size)
      (r.1,k+r.2)
    | none =>
      let r := shortenAux n fuel xs
      (x :: r.1,r.2)

/-- During replay a proposal can keep a longer prefix, including the
    whole original body. All removed words still require exact certificates. -/
def shorten (n : Nat) (body : List Op) (keep : Nat := 0) : List Op × Nat :=
  let tail := body.drop keep
  let r := shortenAux n tail.length tail
  (body.take keep ++ r.1, r.2)

structure Reduction where
  source : Slice
  retained : List Op
  exponent : Nat
  reduced : Checked

def replaceBody (g : Flow) (s : Slice) (xs : List Op) : Flow :=
  {g with blocks := #[{s with body := xs}.block]}

def reduce (p : Checked) (keep : Nat := 0) : Result Reduction := do
  let s ← eligible p.flow
  let r := shorten p.flow.qubits s.body keep
  let q ← (replaceBody p.flow s r.1).validate
  return ⟨s,r.1,r.2,q⟩

/-- Internal routing preview. The final checker always reconstructs the
    reduction and the scalar from the original, exact checked input. -/
def preview (p : Checked) (bindings : IR.Bindings) (keep : Nat := 0) : Result Lean.Json := do
  Check.checkSource p bindings
  let r ← reduce p keep
  let e ← OpenQASM.kingston r.reduced bindings false
  return Lean.Json.mkObj [("mode", Lean.toJson "projective"),
    ("zeta8Exponent", Lean.toJson r.exponent),
    ("shortened", Lean.toJson (decide (r.retained.length < r.source.body.length))), ("expanded", Lean.toJson e.flow)]

end LLVQM.Target.Projective
