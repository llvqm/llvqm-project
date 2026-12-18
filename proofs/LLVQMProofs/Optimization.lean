import LLVQMProofs.Dynamic
import LLVQMProofs.Rules
import LLVQMProofs.Kingston.Realize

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

private theorem flip_tag (params : List String) (op : Op) (c : IR.Call)
    (name : op.name = "x" ∨ op.name = "cx" ∨ op.name = "ccx")
    (h : op.asCall params = .ok c) :
    c.gate = .x ∨ c.gate = .cx ∨ c.gate = .ccx := by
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
      exact flip_tag params op c name h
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

open LLVQM.Optimize LLVQM.OpenQASM.Kingston IR

/-- Lift the algebra of adjacent rewrites to every actual block of a checked result. -/
theorem optimized_block {σ : Type} (p q : Checked) (passes : List String)
    (ok : p.optimize passes = .ok q) (eval : σ → Op → σ)
    (undo : ∀ (names : List String) (x y : Op), cancellable names x y = true →
      ∀ s, eval (eval s x) y = s)
    (join : ∀ (x y z : Op), Joined p.flow.params x y z → ∀ s, eval (eval s x) y = eval s z)
    (i : ℕ) :
    let a := p.flow.blocks[i]?.getD {}
    let b := q.flow.blocks[i]?.getD {}
    b.test = a.test ∧ b.one = a.one ∧ b.zero = a.zero ∧ b.output = a.output ∧
      ∀ s, b.ops.foldl eval s = a.ops.foldl eval s := by
  have h := (successful p q passes ok).2.2.2.2.2 i
  dsimp only
  cases ha : p.flow.blocks[i]? with
  | none =>
    rw [ha] at h
    have hb : none = q.flow.blocks[i]? := Except.ok.inj h
    rw [← hb]
    exact ⟨rfl,rfl,rfl,rfl,fun _ => rfl⟩
  | some a =>
    rw [ha] at h
    simp only [Option.mapM, Optimize.block] at h
    cases hv : pipeline p.flow.params passes [] a.ops with
    | error e => rw [hv] at h; contradiction
    | ok ops =>
      rw [hv] at h
      have hb : some {a with ops} = q.flow.blocks[i]? := Except.ok.inj h
      rw [← hb]
      exact ⟨rfl,rfl,rfl,rfl, pipeline_preserves eval p.flow.params undo join passes [] a.ops ops hv⟩

private theorem rz_product {R : Type} [CommRing R] [StarRing R] (d : Scalars R)
    (width q : ℕ) (a b : Angle) :
    Exact.denote d width ⟨.rz, [b], [q]⟩ * Exact.denote d width ⟨.rz, [a], [q]⟩ =
      Exact.denote d width ⟨.rz, [OpenQASM.addAngle a b], [q]⟩ := by
  simpa only [Rule.RzPair.calls, circuit, one_mul] using Rule.collectedRz d width q a b

private theorem rz_acts {ps : List String} {op : Op} {w : ℕ} {a : Angle}
    (θ : String → ℝ) (h : IsRz ps op w a) :
    Acts (n := n) θ ps [op] (Exact.denote (standard θ) n ⟨.rz, [a], [w]⟩) :=
  call_acts _ _ _ _ (by simp [h.1]) (by simp [h.1]) h.2

private theorem joined_paths (θ : String → ℝ) (ps : List String) (x y z : Op)
    (joined : Joined ps x y z) (paths : List (Path n)) :
    (paths.flatMap (step θ ps x)).flatMap (step θ ps y) = paths.flatMap (step θ ps z) := by
  obtain ⟨w,a,b,hx,hy,hz⟩ := joined
  have h := (rz_acts (n := n) θ hx).append (rz_acts θ hy)
  rw [rz_product] at h
  have each (r : Path n) :
      (step θ ps x r).flatMap (step θ ps y) = step θ ps z r := by
    simpa [code] using h.same (rz_acts θ hz) r
  simp only [List.flatMap_assoc, each]

theorem optimize_preserves_walk (p q : Checked) (passes : List String)
    (ok : p.optimize passes = .ok q) (θ : String → ℝ)
    (fuel i : ℕ) (path : Path n) :
    walk q.flow θ fuel i path = walk p.flow θ fuel i path := by
  let eval := fun (ps : List (Path n)) op => ps.flatMap (step θ p.flow.params op)
  have undo (names : List String) (x y : Op) (h : cancellable names x y = true)
      (ps : List (Path n)) : eval (eval ps x) y = ps := by
    simp [cancellable] at h
    obtain ⟨⟨rfl, name⟩,_⟩ := h
    simp only [eval, List.flatMap_assoc, cancelled θ p.flow.params _ name]
    simp
  have params := (successful p q passes ok).2.2.2.1
  induction fuel generalizing i path with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨test,one,zero,out,eq⟩ := optimized_block p q passes ok eval undo
      (joined_paths θ p.flow.params) i
    rw [walk, walk]
    simp only [params, test, one, zero, out, ih, code]
    rw [eq]


section
variable {R : Type} [CommRing R] [StarRing R]

/-- Keep the exact product since the last fence and the products at all
    previous fences. This distinguishes different global phases. -/
abbrev Segments (R : Type) (n : ℕ) :=
  Matrix (Basis n) (Basis n) R × List (Op × Matrix (Basis n) (Basis n) R)

def segment (d : Scalars R) (ps : List String) (s : Segments R n) (x : Op) : Segments R n :=
  if x.name = "measure" ∨ x.name = "reset" ∨ x.name = "barrier" then
    (1, (x, s.1) :: s.2)
  else match x.asCall ps with
    | .ok c => (Exact.denote d n c * s.1, s.2)
    | .error _ => s

private theorem inverse_segment (d : Scalars R) (ps names : List String)
    (x y : Op) (ok : cancellable names x y = true) (s : Segments R n) :
    segment d ps (segment d ps s x) y = s := by
  simp [cancellable] at ok
  obtain ⟨⟨rfl, name⟩,_⟩ := ok
  have notFence : ¬(x.name = "measure" ∨ x.name = "reset" ∨ x.name = "barrier") := by
    rcases name with a|a|a <;> simp [a]
  cases h : x.asCall ps with
  | error e => simp only [segment, notFence, ↓reduceIte, h]
  | ok c =>
    have sq : Exact.denote d n c * Exact.denote d n c = 1 := by
      rcases flip_tag ps x c name h with a|a|a <;>
        simp only [Exact.denote, a, Exact.gate] <;> exact Rule.wire_x_mul_x _ _ _
    simp only [segment, notFence, ↓reduceIte, h, ← Matrix.mul_assoc, sq, Matrix.one_mul]

private theorem join_segment (d : Scalars R) (ps : List String)
    (x y z : Op) (ok : Joined ps x y z) (s : Segments R n) :
    segment d ps (segment d ps s x) y = segment d ps s z := by
  obtain ⟨w,a,b,hx,hy,hz⟩ := ok
  simp [segment, hx.1, hy.1, hz.1, hx.2, hy.2, hz.2, ← Matrix.mul_assoc, rz_product]

theorem optimize_preserves_segments (p q : Checked) (passes : List String)
    (ok : p.optimize passes = .ok q) (d : Scalars R) (i : ℕ) (s : Segments R n) :
    (q.flow.blocks[i]?.getD {}).ops.foldl (segment d q.flow.params) s =
      (p.flow.blocks[i]?.getD {}).ops.foldl (segment d p.flow.params) s := by
  rw [(successful p q passes ok).2.2.2.1]
  exact (optimized_block p q passes ok (segment d p.flow.params)
    (inverse_segment d p.flow.params) (join_segment d p.flow.params) i).2.2.2.2 s
end

end LLVQM.Dynamic
