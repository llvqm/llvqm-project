import LLVQM.Target.Merge
import LLVQMProofs.Verify

/-! Operators on separate wires commute, so checked windows can be replaced
even if pulses on other wires were emitted between them. -/
noncomputable section
namespace LLVQM.Target.Merge
open IR IR.Exact.Kingston Matrix Quantum
open Phase (cis cis_add)
variable {n : ℕ}

/-- The operator changes and reads the wires in `S` only. -/
def Local (S : Set ℕ) (U : Reg n) : Prop :=
  (∀ i j : Basis n, ∀ k : Fin n, k.val ∉ S → i k ≠ j k → U i j = 0) ∧
  ∀ i j i' j' : Basis n, (∀ k : Fin n, k.val ∈ S → i k = i' k ∧ j k = j' k) →
    (∀ k : Fin n, k.val ∉ S → i k = j k ∧ i' k = j' k) → U i j = U i' j'

theorem Local.commute {S T : Set ℕ} {U V : Reg n} (hu : Local S U) (hv : Local T V)
    (free : ∀ k, k ∈ S → k ∉ T) : Commute U V := by
  classical
  ext i j
  let m : Basis n := fun k => if k.val ∈ S then j k else i k
  let m' : Basis n := fun k => if k.val ∈ S then i k else j k
  have left : (U * V) i j = U i m * V m j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single m (fun x _ ne => ?_) (by simp)
    obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
    by_cases hs : k.val ∈ S
    · rw [hv.1 x j k (free _ hs) (by simpa [m,hs] using hk), mul_zero]
    · rw [hu.1 i x k hs (by simpa [m,hs] using hk.symm), zero_mul]
  have right : (V * U) i j = V i m' * U m' j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single m' (fun x _ ne => ?_) (by simp)
    obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
    by_cases hs : k.val ∈ S
    · rw [hv.1 i x k (free _ hs) (by simpa [m',hs] using hk.symm), zero_mul]
    · rw [hu.1 x j k hs (by simpa [m',hs] using hk), mul_zero]
  have eu : U i m = U m' j := hu.2 _ _ _ _
    (fun k hs => by simp [m,m',hs]) (fun k hs => by simp [m,m',hs])
  rw [left,right,eu,mul_comm]
  by_cases rest : ∀ k : Fin n, k.val ∉ S → k.val ∉ T → i k = j k
  · congr 1
    refine hv.2 _ _ _ _ (fun k ht => ?_) (fun k ht => ?_)
    · have hs : k.val ∉ S := fun h => free _ h ht
      simp [m,m',hs]
    · by_cases hs : k.val ∈ S
      · simp [m,m',hs]
      · simp [m,m',hs,rest k hs ht]
  · push Not at rest
    obtain ⟨k,hs,ht,ne⟩ := rest
    rw [hv.1 m j k ht (by simpa [m,hs] using ne), hv.1 i m' k ht (by simpa [m',hs] using ne)]

theorem wire_local (cs : List ℕ) (t : ℕ) (v : IR.Exact.Mat ℂ) :
    Local {k | k = t ∨ k ∈ cs} (IR.Exact.wire n cs t v) := by
  unfold IR.Exact.wire
  split
  · rename_i ht
    constructor
    · intro i j k hk ne
      simp only [Set.mem_ofPred_eq, not_or] at hk
      rw [submatrix_apply, blockDiagonal_apply, ite_eq_right]
      intro eq
      exact ne (congrFun eq ⟨k, fun e => hk.1 (congrArg Fin.val e)⟩)
    · intro i j i' j' on off
      simp only [Set.mem_ofPred_eq] at on off
      have same : (Equiv.funSplitAt (⟨t,ht⟩ : Fin n) Bool i).2 =
          (Equiv.funSplitAt (⟨t,ht⟩ : Fin n) Bool j).2 ↔
          (Equiv.funSplitAt (⟨t,ht⟩ : Fin n) Bool i').2 =
          (Equiv.funSplitAt (⟨t,ht⟩ : Fin n) Bool j').2 := by
        constructor <;> intro eq <;> funext k <;> have h := congrFun eq k <;>
          change _ = _ at h ⊢ <;> by_cases hk : k.val.val = t ∨ k.val.val ∈ cs
        · exact (on _ hk).1.symm.trans (h.trans (on _ hk).2)
        · exact (off _ hk).2
        · exact (on _ hk).1.trans (h.trans (on _ hk).2.symm)
        · exact (off _ hk).1
      have control : (cs.all fun q => if hq : q < n ∧ q ≠ t then
            (Equiv.funSplitAt (⟨t,ht⟩ : Fin n) Bool i).2
              ⟨⟨q,hq.1⟩, fun e => hq.2 (congrArg Fin.val e)⟩ else false) =
          (cs.all fun q => if hq : q < n ∧ q ≠ t then
            (Equiv.funSplitAt (⟨t,ht⟩ : Fin n) Bool i').2
              ⟨⟨q,hq.1⟩, fun e => hq.2 (congrArg Fin.val e)⟩ else false) := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall₂_congr fun q hq => ?_
        rw [← Bool.eq_iff_iff]
        split
        · rename_i lt
          exact (on ⟨q,lt.1⟩ (Or.inr hq)).1
        · rfl
      have hi : i ⟨t,ht⟩ = i' ⟨t,ht⟩ := (on ⟨t,ht⟩ (Or.inl rfl)).1
      have hj : j ⟨t,ht⟩ = j' ⟨t,ht⟩ := (on ⟨t,ht⟩ (Or.inl rfl)).2
      simp only [submatrix_apply, blockDiagonal_apply, same, control]
      change (if _ then (if _ then v else 1) (i _) (j _) else 0) =
        if _ then (if _ then v else 1) (i' _) (j' _) else 0
      rw [hi, hj]
  · constructor
    · intro i j k _ ne
      exact Matrix.one_apply_ne fun eq => ne (congrFun eq k)
    · intro i j i' j' on off
      have : i = j ↔ i' = j' := by
        constructor <;> intro eq <;> funext k <;> by_cases hk : k.val ∈ {k | k = t ∨ k ∈ cs}
        · rw [← (on k hk).1, ← (on k hk).2, eq]
        · exact (off k hk).2
        · rw [(on k hk).1, (on k hk).2, eq]
        · exact (off k hk).1
      simp [Matrix.one_apply, this]

theorem wires_commute {cs ds : List ℕ} {s t : ℕ} (v w : IR.Exact.Mat ℂ)
    (free : ∀ k, (k = s ∨ k ∈ cs) → ¬(k = t ∨ k ∈ ds)) :
    Commute (IR.Exact.wire n cs s v) (IR.Exact.wire n ds t w) :=
  (wire_local cs s v).commute (wire_local ds t w) free

/-- An operator that commutes with every operator on other wires. -/
def Apart (S : List ℕ) (U : Reg n) : Prop :=
  ∀ (cs : List ℕ) (t : ℕ) (v : IR.Exact.Mat ℂ), (∀ k, k ∈ S → ¬(k = t ∨ k ∈ cs)) →
    Commute U (IR.Exact.wire n cs t v)

theorem duo_product (a b : ℕ) (v : Exact.Duo) (P : Reg n → Prop) (mul : ∀ U V, P U → P V → P (U * V))
    (h : ∀ cs t w, (∀ k, (k = t ∨ k ∈ cs) → k = a ∨ k = b) → P (IR.Exact.wire n cs t w)) :
    P (v.denote n a b) := by
  have cx (w) : P (IR.Exact.wire n [a] b w) := h _ _ _ (by simp)
  have rev (w) : P (IR.Exact.wire n [b] a w) := h _ _ _ (by simp)
  cases v with
  | cx => exact cx _
  | cz => exact cx _
  | swap => exact mul _ _ (mul _ _ (cx _) (rev _)) (cx _)
  | zz t => exact mul _ _ (mul _ _ (cx _) (h _ _ _ (by simp))) (cx _)

theorem action_apart (u : Op) : Apart u.wires (Exact.action n u) := by
  intro cs t v free
  unfold Exact.action
  split
  · rename_i a ws
    rw [ws] at free
    exact wires_commute _ _ (by simpa using free)
  · rename_i a b ws
    rw [ws] at free
    refine duo_product a b _ (Commute · _) (fun _ _ => Commute.mul_left) fun ds s w sub => ?_
    exact wires_commute _ _ fun k hk => free k (by simpa using sub k hk)
  · exact Commute.one_left _

/-- Pulses without a common wire commute. -/
theorem action_commute (u v : Op) (free : ∀ k ∈ u.wires, k ∉ v.wires) :
    Commute (Exact.action n u) (Exact.action n v) := by
  conv => arg 2; unfold Exact.action
  split
  · rename_i a ws
    rw [ws] at free
    exact action_apart u _ _ _ (by simpa using free)
  · rename_i a b ws
    rw [ws] at free
    refine duo_product a b _ (Commute _ ·) (fun _ _ => Commute.mul_right) fun ds s w sub => ?_
    exact action_apart u _ _ _ fun k hk on => free k hk (by simpa using sub k on)
  · exact Commute.one_right _

def ops (xs : List Entry) := xs.map Entry.op

/-- The operator of a tape, whose newest pulse comes first. -/
def product (n : ℕ) (xs : List Entry) : Reg n := Exact.matrix n (ops xs.reverse)

theorem product_append (xs ys : List Entry) :
    product n (xs ++ ys) = product n xs * product n ys := by
  simp only [product, ops, List.reverse_append, List.map_append, Exact.matrix_append]

theorem product_cons (u : Entry) (xs : List Entry) :
    product n (u :: xs) = Exact.action n u.op * product n xs := by
  rw [← List.singleton_append, product_append]
  simp [product, ops, Exact.matrix]

theorem product_commute (ws : List ℕ) (u : Entry) (xs : List Entry)
    (out : outside ws u) (mine : ∀ v ∈ xs, inside ws v) :
    Commute (Exact.action n u.op) (product n xs) := by
  induction xs with
  | nil => simp [product, ops, Exact.matrix]
  | cons v vs ih =>
    obtain ⟨hv,rest⟩ := List.forall_mem_cons.mp mine
    rw [product_cons]
    refine Commute.mul_right (action_commute _ _ fun k hk on => ?_) (ih rest)
    simp only [outside, inside, List.all_eq_true, List.contains_eq_mem, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at out hv
    exact out k hk (hv k on)

/-- Collect the pulses on the chosen wires at the front. -/
theorem gather (ws : List ℕ) (xs : List Entry)
    (free : (xs.filter fun v => !inside ws v).all (outside ws)) :
    product n xs = product n (xs.filter (inside ws)) * product n (xs.filter fun v => !inside ws v) := by
  induction xs with
  | nil => simp [product, ops, Exact.matrix]
  | cons u us ih =>
    cases hu : inside ws u with
    | true =>
      simp only [List.filter_cons, hu, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at free ⊢
      rw [product_cons, product_cons, ih free, Matrix.mul_assoc]
    | false =>
      simp only [List.filter_cons, hu, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
        List.all_cons, Bool.and_eq_true] at free ⊢
      have c := product_commute (n := n) ws u (us.filter (inside ws)) free.1
        fun v hv => (List.mem_filter.mp hv).2
      rw [product_cons, product_cons, ih free.2, ← Matrix.mul_assoc, c.eq, Matrix.mul_assoc]

theorem same_sound {ws : List ℕ} {old new : List Op} {a : Angle}
    (ok : same n ws old new a = .ok true) :
    Exact.matrix n old = cis (Exact.value a) • Exact.matrix n new := by
  unfold same at ok
  split at ok
  · rename_i p
    obtain ⟨u,hu,h⟩ := Exact.bind_ok ok
    obtain ⟨v,hv,h⟩ := Exact.bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Exact.one_eval n p _ hu, Exact.one_eval n p _ hv, Exact.equal_sound h.2, Exact.eval_scale,
      Exact.eval_wave]
    exact Exact.wire_scale ⟨p,h.1⟩ _ _
  · rename_i p q
    obtain ⟨u,hu,h⟩ := Exact.bind_ok ok
    obtain ⟨v,hv,h⟩ := Exact.bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne] at h
    obtain ⟨⟨⟨hp,hq⟩,ne⟩,eq⟩ := h
    have ne : (⟨p,hp⟩ : Fin n) ≠ ⟨q,hq⟩ := fun e => ne (congrArg Fin.val e)
    rw [← Exact.eval_wave]
    exact (Exact.pair_acts ne _ hu).same ((Exact.pair_acts ne _ hv).scale _) eq
  · cases ok

/-- The operator realized by a state, with its scalar. -/
def State.value (n : ℕ) (s : State) : Reg n :=
  cis (Exact.value s.amount) • (Exact.matrix n (ops s.input) * product n s.tape)

private theorem regroup {R A M F T W : Reg n} {z : ℂ} (h : A * M = z • W) :
    R * A * (M * F * T) = z • (R * W * (F * T)) := by
  rw [show R * A * (M * F * T) = R * (A * M) * (F * T) by simp only [Matrix.mul_assoc], h,
    Matrix.mul_smul, Matrix.smul_mul]

theorem replace_sound {s t : State} {u : Entry} {rest : List Entry} {step : Step}
    (ok : replace n s u rest step = .ok t) :
    State.value n ⟨s.tape,u :: rest,s.amount⟩ = State.value n t := by
  unfold replace at ok
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i free
  obtain ⟨b,hb,h⟩ := Exact.bind_ok ok
  split at h
  case isFalse => contradiction
  rename_i yes
  cases h
  subst yes
  have eq := same_sound hb
  have split := gather (n := n) step.wires (s.tape.take step.depth) free
  have tape := product_append (n := n) (s.tape.take step.depth) (s.tape.drop step.depth)
  rw [List.take_append_drop] at tape
  rw [List.map_append, Exact.matrix_append] at eq
  simp only [State.value, tape, split, product_append]
  have window : Exact.action n u.op * product n ((s.tape.take step.depth).filter (inside step.wires)) =
      cis (Exact.value step.phase) • Exact.matrix n step.new := by
    rw [← eq]
    simp [product, ops, Exact.matrix]
  have input : ops (step.new.map (replacement u ((s.tape.take step.depth).filter (inside step.wires))) ++ rest)
      = step.new ++ ops rest := by
    simp [ops, Function.comp_def, replacement]
  have head : ops (u :: rest) = u.op :: ops rest := rfl
  rw [input, head, Exact.matrix_append, Exact.matrix]
  unfold Exact.value at window ⊢
  rw [IR.normalize_addAngle, map_add, cis_add, mul_smul]
  exact congrArg _ (regroup window)

theorem run_sound {plan : Strategy} {fuel : ℕ} {s t : State} (ok : run n plan fuel s = .ok t) :
    t.input = [] ∧ State.value n s = State.value n t := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    rw [run] at ok
    split at ok
    · rename_i empty
      cases ok
      exact ⟨empty,rfl⟩
    · rename_i u rest input
      split at ok
      · obtain ⟨done,eq⟩ := ih ok
        refine ⟨done, Eq.trans ?_ eq⟩
        simp only [State.value, input, product_cons]
        rw [show ops (u :: rest) = u.op :: ops rest from rfl, Exact.matrix, Matrix.mul_assoc]
      · obtain ⟨next,hn,h⟩ := Exact.bind_ok ok
        obtain ⟨done,eq⟩ := ih h
        refine ⟨done, Eq.trans ?_ eq⟩
        rw [← replace_sound hn]
        simp only [State.value, input]

/-- The input pulses equal the final tape up to the recorded scalar. -/
theorem run_matrix {plan : Strategy} {fuel : ℕ} {xs : List Entry} {a : Angle} {t : State}
    (ok : run n plan fuel ⟨[],xs,a⟩ = .ok t) :
    cis (Exact.value a) • Exact.matrix n (ops xs) =
      cis (Exact.value t.amount) • Exact.matrix n (ops t.tape.reverse) := by
  obtain ⟨done,eq⟩ := run_sound ok
  simpa [State.value, done, product, ops, Exact.matrix] using eq

end LLVQM.Target.Merge
