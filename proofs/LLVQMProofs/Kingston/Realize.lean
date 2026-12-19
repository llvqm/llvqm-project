import LLVQMProofs.Kingston.Angles
import LLVQMProofs.Kingston.Decompose
import LLVQMProofs.Dynamic

/-! Connect exact products to the dynamic semantics of the emitted Op list. -/
noncomputable section
namespace LLVQM.OpenQASM
open IR IR.Exact.Kingston LLVQM.Dynamic Matrix
variable {n : ℕ}

namespace Kingston

/-- A unitary segment has a single successor with unchanged classical storage. -/
def Acts (θ : String → ℝ) (ps : List String) (ops : List Op) (U : Reg n) : Prop :=
  ∀ p : Path n, ∃ q : Path n, code θ ps ops [p] = [q] ∧ q.bits = p.bits ∧
    q.state.matrix = U * p.state.matrix * Uᴴ

theorem Acts.same {θ φ : String → ℝ} {ps qs : List String} {xs ys : List Op}
    {U : Reg n} (h : Acts θ ps xs U) (k : Acts φ qs ys U) (p : Path n) :
    code θ ps xs [p] = code φ qs ys [p] := by
  obtain ⟨⟨⟨a,_⟩,u⟩,ha,hu,ea⟩ := h p
  obtain ⟨⟨⟨b,_⟩,v⟩,hb,hv,eb⟩ := k p
  rw [ha, hb]
  change u = p.bits at hu
  change v = p.bits at hv
  have e : a = b := ea.trans eb.symm
  subst b u v
  rfl

theorem Acts.append {θ : String → ℝ} {ps : List String} {xs ys : List Op}
    {U V : Reg n} (a : Acts θ ps xs U) (b : Acts θ ps ys V) :
    Acts θ ps (xs ++ ys) (V * U) := by
  intro p
  obtain ⟨q,hq,bq,mq⟩ := a p
  obtain ⟨r,hr,br,mr⟩ := b q
  refine ⟨r, by rw [code_append, hq, hr], br.trans bq, ?_⟩
  rw [mr, mq, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem call_acts (θ : String → ℝ) (ps : List String) (op : Op) (c : Call)
    (hm : op.name ≠ "measure") (hr : op.name ≠ "reset") (h : op.asCall ps = .ok c) :
    Acts θ ps [op] (Exact.denote (standard θ) n c) := by
  intro p
  simp [Dynamic.code, step, hm, hr, h, Exact.call_eval_complex, Quantum.Channel.evolve,
    Quantum.Channel.outcome, Quantum.Channel.ofUnitary]

/-- Read back the concrete, serialized unitary segment, treating barriers
as identities. A malformed angle or unrecognized gate fails the read. -/
def decode (op : Op) : Result Inst := do
  if op.name = "barrier" then return .barrier op.wires
  return .gate (← op.asCall [])

theorem emit_acts (θ : String → ℝ) (u : Inst) (op : Op) (ok : u.emit = .ok op) :
    decode op = .ok u ∧ Acts θ [] [op] (matrix (standard θ) n u) := by
  cases u with
  | barrier wires =>
    cases ok
    refine ⟨rfl, ?_⟩
    intro p
    have h : (Op.mk "barrier" wires [] 0).asCall [] = .error "unknown gate barrier" := by rfl
    simp [Dynamic.code, step, h, matrix]
  | gate c =>
    let o : Op := ⟨c.gate.name, c.wires, c.args.map Angle.render, 0⟩
    change (do
      unless (← o.asCall []) = c do throw "target gate serialization mismatch"
      pure o : Result Op) = .ok op at ok
    cases h : o.asCall [] with
    | error e => rw [h] at ok; contradiction
    | ok d =>
      rw [h] at ok
      by_cases eq : d = c
      · subst d
        simp only [bind, Except.bind, ↓reduceIte] at ok
        have eo : o = op := Except.ok.inj ok
        rw [← eo]
        constructor
        · have hb : o.name ≠ "barrier" := by change c.gate.name ≠ _; cases c.gate <;> decide
          simp only [decode, hb, ↓reduceIte, h]
          rfl
        exact call_acts θ [] o c (by change c.gate.name ≠ _; cases c.gate <;> decide)
          (by change c.gate.name ≠ _; cases c.gate <;> decide) h
      · simp only [bind, Except.bind, eq, ↓reduceIte] at ok
        contradiction

theorem product_acts (θ : String → ℝ) (xs : List Inst) (ops : List Op)
    (h : xs.mapM Inst.emit = .ok ops) :
    ops.mapM decode = .ok xs ∧ Acts θ [] ops (product (standard θ) n xs) := by
  induction xs generalizing ops with
  | nil =>
    cases h
    refine ⟨rfl, ?_⟩
    intro p
    exact ⟨p, rfl, rfl, by simp [product]⟩
  | cons u us ih =>
    rw [List.mapM_cons] at h
    cases hu : u.emit with
    | error e => rw [hu] at h; contradiction
    | ok op =>
      cases hs : us.mapM Inst.emit with
      | error e => rw [hu, hs] at h; contradiction
      | ok rest =>
        rw [hu, hs] at h
        cases h
        obtain ⟨head, hhead⟩ := emit_acts (n := n) θ u op hu
        obtain ⟨tail, htail⟩ := ih rest hs
        refine ⟨?_, hhead.append htail⟩
        rw [List.mapM_cons, head, tail]
        rfl

end Kingston
open Kingston

private theorem generated_product (d : Scalars ℂ) (keep : Bool) (us : List Inst) :
    product d n (generated keep us) = product d n us := by
  cases keep
  · induction us with
    | nil => rfl
    | cons u us ih =>
      simp [generated] at ih
      cases u <;> simp [generated, product, matrix, ih]
  · rfl

variable {barriers : Bool}

/-- Reparse the actual output of realize and compare matrices before passing
to density matrices. The equality includes global phase. -/
theorem realize_matrix (env : Env) (ps : List String) (op : Op) (ops : List Op)
    (name : ¬["measure","barrier","reset"].contains op.name = true)
    (ok : realize n env ps op barriers = .ok ops) (θ : String → ℝ) :
    ∃ c us, op.asCall ps = .ok c ∧ ops.mapM decode = .ok us ∧
      product (standard θ) n us = Exact.denote (standard (assignment env)) n c ∧
      Acts θ [] ops (Exact.denote (standard (assignment env)) n c) := by
  unfold realize at ok
  rw [ite_eq_right name] at ok
  cases hc : op.asCall ps with
  | error e => rw [hc] at ok; contradiction
  | ok c =>
    simp only [hc, bind, Except.bind] at ok
    split at ok
    · rename_i hw
      simp at hw
      cases hx : c.args.mapM (coefficients env) with
      | error e => rw [hx] at ok; contradiction
      | ok xs =>
        rw [hx] at ok
        dsimp only at ok
        cases hs : decompose n c.gate (reduce c.gate xs) c.wires with
        | error e => rw [hs] at ok; contradiction
        | ok us =>
          rw [hs] at ok
          obtain ⟨parsed,he⟩ := product_acts (n := n) θ (generated barriers us) ops ok
          have eq := (generated_product (n := n) (standard θ) barriers us).trans
            ((decompose_sound θ _ _ _ _ hw hs).trans (reduce_sound n env c xs hx θ))
          rw [eq] at he
          exact ⟨c, generated barriers us, rfl, parsed, eq, he⟩
    · contradiction

/-- A successful realization preserves the path including its state and private
measurement bits. The target angles are closed, so θ can be arbitrary. -/
theorem realize_preserves (env : Env) (ps : List String) (op : Op) (ops : List Op)
    (ok : realize n env ps op barriers = .ok ops) (θ : String → ℝ) (p : Path n) :
    code θ [] ops [p] = code (assignment env) ps [op] [p] := by
  by_cases name : ["measure","barrier","reset"].contains op.name = true
  · unfold realize at ok
    rw [ite_eq_left name] at ok
    cases ok
    simp at name
    have bar (params : List String) (wires : List ℕ) (angles : List String) (slot : ℕ) :
        (Op.mk "barrier" wires angles slot).asCall params = .error "unknown gate barrier" := rfl
    rcases op with ⟨g,qs,as,s⟩
    rcases name with h|h|h <;> simp_all [Dynamic.code, step]
  obtain ⟨c, _, hc, _, _, he⟩ := realize_matrix env ps op ops name ok θ
  simp at name
  exact he.same (call_acts _ _ _ _ name.1 name.2.2 hc) p

end LLVQM.OpenQASM
