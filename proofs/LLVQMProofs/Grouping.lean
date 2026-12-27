import LLVQM.Grouping
import LLVQMProofs.Optimization

/-! Exact semantics of the wire grouping used by the -O3 driver. -/
noncomputable section
namespace LLVQM.IR.Exact
open LLVQM.Quantum Matrix Function
variable {n : ℕ} {R : Type} [CommRing R]

private def enabled (cs : List ℕ) (t : Fin n) (i : Basis n) : Bool :=
  cs.all fun q => if h : q < n ∧ q ≠ t.val then i ⟨q, h.1⟩ else false

private theorem enabled_update (cs : List ℕ) (t a : Fin n) (i : Basis n) (b : Bool)
    (absent : a.val ∉ cs) :
    enabled cs t (update i a b) = enabled cs t i := by
  induction cs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.mem_cons, not_or] at absent
    unfold enabled at *
    rw [List.all_cons, List.all_cons, ih absent.2]
    split
    · rw [update_of_ne (fun e => absent.1 (congrArg Fin.val e.symm))]
    · rfl

private theorem wire_row (cs : List ℕ) (t : Fin n) (v : Mat R)
    (M : Matrix (Basis n) (Basis n) R) (i j : Basis n) :
    (wire n cs t v * M) i j =
      ∑ b : Bool, (if enabled cs t i then v else 1) (i t) b * M (update i t b) j := by
  have h : Kingston.rows t i (wire n cs t v * M) =
      (if enabled cs t i then v else 1) * Kingston.rows t i M := by
    unfold wire
    rw [dite_eq_left t.isLt, Kingston.block_rows]
    rfl
  simpa only [Kingston.rows, submatrix_apply, id_eq, update_eq_self, Matrix.mul_apply] using
    congrFun (congrFun h (i t)) j

/-- Neither target occurs among the other gate's controls. The two
    column sums can therefore be exchanged without changing a coefficient. -/
private theorem separate_wires (cs ds : List ℕ) (t a : Fin n) (v w : Mat R)
    (ne : t ≠ a) (ht : t.val ∉ ds) (ha : a.val ∉ cs) :
    Commute (wire n cs t v) (wire n ds a w) := by
  suffices h : ∀ M : Matrix (Basis n) (Basis n) R,
      wire n cs t v * (wire n ds a w * M) = wire n ds a w * (wire n cs t v * M) by
    simpa only [Commute, SemiconjBy, Matrix.mul_one] using h 1
  intro M
  ext i j
  simp only [wire_row, enabled_update _ _ _ _ _ ht, enabled_update _ _ _ _ _ ha,
    update_of_ne ne, update_of_ne ne.symm, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [update_comm ne, mul_left_comm]

variable [StarRing R]

/-- Reduce commutation for a gate to the controlled single-wire matrices
    from which its denotation is built, including all three factors of SWAP. -/
private theorem commute_gate (d : Scalars R) (c : Call) (arity : c.wires.length = c.gate.arity)
    (M : Matrix (Basis n) (Basis n) R)
    (lift : ∀ cs t v, t ∈ c.wires → cs ⊆ c.wires → Commute (wire n cs t v) M) :
    Commute (denote d n c) M := by
  obtain ⟨g, args, qs⟩ := c
  simp only at arity lift
  have last (ws : List ℕ) (ne : ws ≠ []) : ws.getLast?.getD 0 ∈ ws := by
    rw [List.getLast?_eq_some_getLast ne]
    exact List.getLast_mem ne
  have sub := qs.dropLast_sublist.subset
  have exchange (len : 2 ≤ qs.length) :
      Commute (swap n qs.dropLast.dropLast (qs.dropLast.getLast?.getD 0) (qs.getLast?.getD 0)) M := by
    have ha := sub (last qs.dropLast (by
      intro h
      have := congrArg List.length h
      simp only [List.length_dropLast, List.length_nil] at this
      omega))
    have hb := last qs (by intro h; simp [h] at len)
    have hs : qs.dropLast.dropLast ⊆ qs := List.Subset.trans qs.dropLast.dropLast_sublist.subset sub
    have a := lift _ _ x hb (List.cons_subset.mpr ⟨ha, hs⟩)
    have b := lift _ _ x ha (List.cons_subset.mpr ⟨hb, hs⟩)
    exact (a.mul_left b).mul_left a
  cases g <;> simp only [denote, gate]
  case id => exact Commute.one_left _
  case gphase =>
    unfold Commute SemiconjBy
    ext i j
    simp [global, phases, diagonal_mul, mul_diagonal, mul_comm]
  case swap | cswap => exact exchange (by simp [arity, Gate.arity])
  all_goals
    exact lift _ _ _ (last qs (by intro h; simp [h, Gate.arity] at arity)) sub

/-- Equality of full matrices, with arbitrary angles and no phase quotient.
    All controls as well as targets participate in the disjointness check. -/
theorem disjoint_commute (d : Scalars R) (width : ℕ) (a b : Call)
    (ha : a.wires.length = a.gate.arity) (hb : b.wires.length = b.gate.arity)
    (disjoint : ∀ q ∈ a.wires, q ∉ b.wires) :
    Commute (denote d width a) (denote d width b) := by
  apply commute_gate d a ha
  intro cs t v ht hcs
  apply Commute.symm
  apply commute_gate d b hb
  intro ds u w hu hds
  by_cases ti : t < width
  · by_cases ui : u < width
    · exact separate_wires ds cs ⟨u, ui⟩ ⟨t, ti⟩ w v
        (fun eq => disjoint t ht ((show u = t from congrArg Fin.val eq) ▸ hu))
        (fun h => disjoint u (hcs h) hu) (fun h => disjoint t ht (hds h))
    · rw [show wire width ds u w = 1 by simp [wire, ui]]
      exact Commute.one_left _
  · rw [show wire width cs t v = 1 by simp [wire, ti]]
    exact Commute.one_right _

end LLVQM.IR.Exact

namespace LLVQM.Dynamic
open LLVQM.Quantum LLVQM.OpenQASM.Kingston IR
variable {n : ℕ} {R : Type} [CommRing R] [StarRing R]

private theorem operands (ps : List String) (x : Op) (c : Call) (ok : x.asCall ps = .ok c) :
    c.wires = x.wires ∧ c.wires.length = c.gate.arity := by
  unfold Op.asCall at ok
  split at ok
  · split at ok
    · rename_i arity
      cases args : x.angles.mapM (parseAngle ps) with
      | error e => rw [args] at ok; contradiction
      | ok as =>
        rw [args] at ok
        cases ok
        simp at arity
        exact ⟨rfl, arity.1⟩
    · contradiction
  · contradiction

private theorem ordinary {x : Op} (h : Grouping.movable x = true) :
    x.name ≠ "measure" ∧ x.name ≠ "reset" ∧ x.name ≠ "barrier" := by
  simpa [Grouping.movable] using (Bool.and_eq_true _ _ |>.mp h).2

private def action (d : Scalars R) (n : ℕ) (ps : List String) (x : Op) :
    Matrix (Basis n) (Basis n) R :=
  match x.asCall ps with
  | .ok c => Exact.denote d n c
  | .error _ => 1

private theorem action_commute (d : Scalars R) (n : ℕ) (ps : List String) (x y : Op)
    (h : Grouping.Independent x y) : Commute (action d n ps x) (action d n ps y) := by
  unfold action
  split
  · rename_i a ha
    split
    · rename_i b hb
      obtain ⟨ax, ar⟩ := operands ps x a ha
      obtain ⟨by', br⟩ := operands ps y b hb
      exact Exact.disjoint_commute d n a b ar br (by rw [ax, by']; exact h.2.2)
    · exact Commute.one_right _
  · exact Commute.one_left _

private theorem segment_action (d : Scalars R) (ps : List String) (x : Op)
    (h : Grouping.movable x = true) (s : Segments R n) :
    segment d ps s x = (action d n ps x * s.1, s.2) := by
  obtain ⟨hm, hr, hb⟩ := ordinary h
  cases hx : x.asCall ps <;> simp [segment, action, hm, hr, hb, hx]

private theorem swap_segments (d : Scalars R) (ps : List String) (x y : Op)
    (h : Grouping.Independent x y) (s : Segments R n) :
    segment d ps (segment d ps s x) y = segment d ps (segment d ps s y) x := by
  simp only [segment_action d ps x h.1, segment_action d ps y h.2.1, ← Matrix.mul_assoc,
    (action_commute d n ps x y h).eq]

private theorem single_acts (θ : String → ℝ) (ps : List String) (x : Op)
    (h : Grouping.movable x = true) : Acts θ ps [x] (action (standard θ) n ps x) := by
  obtain ⟨hm, hr, _⟩ := ordinary h
  unfold action
  split
  · exact call_acts θ ps x _ hm hr (by assumption)
  · rename_i _ err
    intro p
    exact ⟨p, by simp [code, step, hm, hr, err], rfl, by simp⟩

private theorem swap_paths (θ : String → ℝ) (ps : List String) (x y : Op)
    (h : Grouping.Independent x y) (paths : List (Path n)) :
    (paths.flatMap (step θ ps x)).flatMap (step θ ps y) =
      (paths.flatMap (step θ ps y)).flatMap (step θ ps x) := by
  have a := single_acts (n := n) θ ps x h.1
  have b := single_acts (n := n) θ ps y h.2.1
  have eq := b.append a
  rw [(action_commute (standard θ) n ps x y h).eq] at eq
  have each (p : Path n) : (step θ ps x p).flatMap (step θ ps y) =
      (step θ ps y p).flatMap (step θ ps x) := by
    simpa [code] using (a.append b).same eq p
  simp only [List.flatMap_assoc, each]

private theorem grouped_at (p q : Checked) (order : Array (Array ℕ))
    (ok : p.groupWires = .ok (q, order)) (i : ℕ) :
    q.flow.params = p.flow.params ∧
    (q.flow.blocks[i]?.getD {}) = (Grouping.block (p.flow.blocks[i]?.getD {})).1 := by
  rw [(Grouping.successful p q order ok).1]
  refine ⟨rfl, ?_⟩
  simp only [Array.getElem?_map]
  cases p.flow.blocks[i]? <;> rfl

/-- Exact equality between every pair of fences, including the scalar
    phase. Grouping itself needs no normalization law for the Hadamard. -/
theorem groupWires_preserves_segments (p q : Checked) (order : Array (Array ℕ))
    (ok : p.groupWires = .ok (q, order)) (d : Scalars R) (i : ℕ) (s : Segments R n) :
    (q.flow.blocks[i]?.getD {}).ops.foldl (segment d q.flow.params) s =
      (p.flow.blocks[i]?.getD {}).ops.foldl (segment d p.flow.params) s := by
  obtain ⟨params, b⟩ := grouped_at p q order ok i
  rw [params, b]
  exact Grouping.schedule_preserves (segment d p.flow.params) (swap_segments d p.flow.params) _ _

/-- All ordered paths, including their unnormalized states and every
    classical result, agree for every entry block and initial state. -/
theorem groupWires_preserves_walk (p q : Checked) (order : Array (Array ℕ))
    (ok : p.groupWires = .ok (q, order)) (θ : String → ℝ)
    (fuel i : ℕ) (path : Path n) :
    walk q.flow θ fuel i path = walk p.flow θ fuel i path := by
  induction fuel generalizing i path with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨params, b⟩ := grouped_at p q order ok i
    rw [walk, walk]
    simp only [ih, params, b, Grouping.block, code]
    rw [Grouping.schedule_preserves _ (swap_paths θ p.flow.params)]

/-- A trace of successful compiler transformations. The selection of a
    candidate by cost does not enter the semantic hypotheses. -/
inductive OptimizerStep (p q : Checked) : Prop where
  | group (order : Array (Array ℕ)) (ok : p.groupWires = .ok (q, order))
  | passes (names : List String) (ok : p.optimize names = .ok q)

theorem optimizerTrace_preserves_segments (p q : Checked)
    (trace : Relation.ReflTransGen OptimizerStep p q) (d : Scalars R) (law : ∀ f, d.supports f)
    (i : ℕ) (s : Segments R n) :
    (q.flow.blocks[i]?.getD {}).ops.foldl (segment d q.flow.params) s =
      (p.flow.blocks[i]?.getD {}).ops.foldl (segment d p.flow.params) s := by
  induction trace with
  | refl => rfl
  | tail _ step ih =>
    apply Eq.trans _ ih
    cases step with
    | group order ok => exact groupWires_preserves_segments _ _ order ok d i s
    | passes names ok => exact optimize_preserves_segments _ _ names ok d law i s

theorem optimizerTrace_preserves_walk (p q : Checked)
    (trace : Relation.ReflTransGen OptimizerStep p q) (θ : String → ℝ)
    (fuel i : ℕ) (path : Path n) :
    walk q.flow θ fuel i path = walk p.flow θ fuel i path := by
  induction trace with
  | refl => rfl
  | tail _ step ih =>
    apply Eq.trans _ ih
    cases step with
    | group order ok => exact groupWires_preserves_walk _ _ order ok θ fuel i path
    | passes names ok => exact optimize_preserves_walk _ _ names ok θ fuel i path

private theorem trace_shape (p q : Checked) (trace : Relation.ReflTransGen OptimizerStep p q) :
    q.flow.qubits = p.flow.qubits ∧ q.flow.registers = p.flow.registers ∧
      q.flow.blocks.size = p.flow.blocks.size := by
  induction trace with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | tail _ step ih =>
    cases step with
    | group order ok =>
      rw [(Grouping.successful _ _ order ok).1]
      simpa only [Array.size_map] using ih
    | passes names ok =>
      obtain ⟨w, regs, size, _⟩ := Optimize.successful _ _ names ok
      exact ⟨w.trans ih.1, regs.trans ih.2.1, size.trans ih.2.2⟩

/-- The two functions have dependent domains (register and qubit counts).
    After identifying those sizes they agree on every input density matrix,
    angle assignment and public output word. -/
theorem optimizerTrace_preserves_output (p q : Checked)
    (trace : Relation.ReflTransGen OptimizerStep p q) :
    HEq (execute q) (execute p) ∧ HEq (outputState q) (outputState p) := by
  obtain ⟨w, regs, size⟩ := trace_shape p q trace
  have h := optimizerTrace_preserves_walk (n := p.flow.qubits) p q trace
  rcases p with ⟨⟨fp, wp, bp, rp, pp, cp⟩, vp⟩
  rcases q with ⟨⟨fq, wq, bq, rq, pq, cq⟩, vq⟩
  dsimp only at w regs size
  subst wq rq
  constructor
  · apply heq_of_eq
    funext θ ρ
    simp only [execute, size, h]
  · apply heq_of_eq
    funext θ ρ word
    simp only [outputState, execute, size, h]
    rfl

theorem groupWires_preserves_output (p q : Checked) (order : Array (Array ℕ))
    (ok : p.groupWires = .ok (q, order)) :
    HEq (execute q) (execute p) ∧ HEq (outputState q) (outputState p) :=
  optimizerTrace_preserves_output p q (.single (.group order ok))

end LLVQM.Dynamic
