import LLVQMProofs.Dynamic
import LLVQMProofs.Rules

noncomputable section
namespace LLVQM.Dynamic
open Quantum Matrix
variable {n : ℕ}

private theorem twice (u : Unitary (Basis n)) (hu : u.val * u.val = 1)
    (p : Positive (Basis n)) :
    (Channel.ofUnitary u).evolve ((Channel.ofUnitary u).evolve p) = p := by
  have adj := congrArg Matrix.conjTranspose hu
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at adj
  cases p
  simp only [Channel.evolve, Channel.outcome, Channel.ofUnitary, Fintype.sum_unique]
  congr 1
  simp only [Matrix.mul_assoc, adj, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hu, Matrix.one_mul]

private theorem flip_twice (qs : List Nat) (p : Positive (Basis n)) :
    let u := Gates.onWire n qs.dropLast (qs.getLast?.getD 0) Gates.x
    (Channel.ofUnitary u).evolve ((Channel.ofUnitary u).evolve p) = p := by
  apply twice
  rw [← IR.Exact.wire_spec, ← IR.Exact.x_spec]
  exact IR.Rule.wire_x_mul_x _ _ _

private theorem cancelled (θ : String → ℝ) (params : List String)
    (op : LLVQM.Op) (name : op.name = "x" ∨ op.name = "cx" ∨ op.name = "ccx")
    (p : Path n) :
    (step θ params op p).flatMap (step θ params op) = [p] := by
  have h1 : op.name ≠ "measure" := by rcases name with a|a|a <;> simp [a]
  have h2 : op.name ≠ "reset" := by rcases name with a|a|a <;> simp [a]
  cases h : op.asCall params with
  | error e => simp [step,h1,h2,h]
  | ok c =>
    have g : c.gate = .x ∨ c.gate = .cx ∨ c.gate = .ccx := by
      unfold LLVQM.Op.asCall at h
      rcases name with a|a|a <;> rw [a] at h
      all_goals
        first
        | rw [show findGate "x" = some .x by decide] at h
        | rw [show findGate "cx" = some .cx by decide] at h
        | rw [show findGate "ccx" = some .ccx by decide] at h
        simp only [bind, Except.bind, pure, Except.pure] at h
        split at h <;> simp_all
        split at h <;> cases h
        simp
    rcases g with a|a|a <;> simp [step,h1,h2,h,a,Quantum.gate,flip_twice]

theorem simplify_paths (θ : String → ℝ) (params passes : List String)
    (ops : List LLVQM.Op) (paths : List (Path n)) :
    code θ params (simplify passes ops) paths = code θ params ops paths := by
  apply simplify_preserves
  intro a b h ps
  simp [cancellable] at h
  obtain ⟨⟨rfl, name⟩,_⟩ := h
  simp only [List.flatMap_assoc, cancelled θ params _ name]
  simp

def cancelBlocks (passes : List String) (g : Flow) : Flow :=
  { g with blocks := g.blocks.map fun b => {b with ops := simplify passes b.ops} }

theorem cancel_preserves_walk (θ : String → ℝ) (passes : List String) (g : Flow)
    (fuel i : Nat) (p : Path n) :
    walk (cancelBlocks passes g) θ fuel i p = walk g θ fuel i p := by
  induction fuel generalizing i p with
  | zero => rfl
  | succ k ih =>
    rw [walk, walk]
    simp only [ih]
    cases h : g.blocks[i]? with
    | none => simp [cancelBlocks, h]
    | some b => simp [cancelBlocks, h, simplify_paths]
end LLVQM.Dynamic
