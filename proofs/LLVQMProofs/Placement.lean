import LLVQM.Placement
import LLVQMProofs.Dynamic

/-! Sparse addresses. Embed the input in a larger register, keeping every
idle wire in |0⟩. All equalities below are before quotienting out phase. -/
noncomputable section
namespace LLVQM.Placement
open Quantum Quantum.Gates Matrix
variable {n m : ℕ} (f : Fin n ↪ Fin m)

def expand (i : Basis n) : Basis m := Function.extend f i (fun _ => false)

@[simp] theorem at_active (i : Basis n) (q : Fin n) : expand f i (f q) = i q :=
  f.injective.extend_apply _ _ _

theorem at_idle (i : Basis n) (q : Fin m) (h : ¬∃ p, f p = q) :
    expand f i q = false := Function.extend_apply' i _ q h

theorem injective : Function.Injective (expand f) := by
  intro i j h
  funext q
  simpa only [at_active] using congrFun h (f q)

def J : Matrix (Basis m) (Basis n) ℂ := of fun i j => if i = expand f j then 1 else 0

theorem lift_left (M : Quantum.Op (Basis n)) (i j : Basis n) :
    (J f * M) (expand f i) j = M i j := by
  simp [J, Matrix.mul_apply, (injective f).eq_iff]

theorem lift_right (M : Quantum.Op (Basis m)) (i : Basis m) (j : Basis n) :
    (M * J f) i j = M i (expand f j) := by
  simp [J, Matrix.mul_apply]

theorem isometry : (J f)ᴴ * J f = 1 := by
  ext i j
  simp [J, Matrix.mul_apply, Matrix.one_apply, (injective f).eq_iff, eq_comm]

private theorem wire_entry (cs : List (Fin n)) (t : Fin n) (v : Unitary Bool) (i j : Basis n) :
    (onWire n (cs.map Fin.val) t v).val i j =
      if ∀ k, k ≠ t → i k = j k then
        (if cs.all (fun q => decide (q ≠ t) && i q) then v else 1).val (i t) (j t)
      else 0 := by
  unfold onWire
  rw [dite_eq_left t.isLt]
  simp only [multiplex, submatrix_apply, blockDiagonal_apply]
  have h : (Equiv.funSplitAt t Bool i).2 = (Equiv.funSplitAt t Bool j).2 ↔
      ∀ k, k ≠ t → i k = j k :=
    ⟨fun a k hk => congrFun a ⟨k, hk⟩, fun a => funext fun k => a k.val k.property⟩
  have hq : (fun q : ℕ => if h : q < n ∧ q ≠ t.val then
        (Equiv.funSplitAt t Bool i).2 ⟨⟨q,h.1⟩, fun e => h.2 (congrArg Fin.val e)⟩
        else false) ∘ Fin.val = (fun q : Fin n => decide (q ≠ t) && i q) := by
    funext q
    by_cases hqt : q = t
    · subst q; simp
    · simp only [Function.comp_apply, dite_eq_left (And.intro q.isLt
        (show q.val ≠ t.val from fun e => hqt (Fin.ext e))), decide_eq_true hqt, Bool.true_and]
      rfl
  simp only [List.all_map, hq, h]
  rfl

private theorem active_iff (t : Fin n) (i j : Basis n) :
    (∀ k, k ≠ f t → expand f i k = expand f j k) ↔ (∀ k, k ≠ t → i k = j k) := by
  constructor
  · intro h k hkt
    simpa using h (f k) (fun e => hkt (f.injective e))
  · intro h k hkt
    by_cases hk : ∃ p, f p = k
    · obtain ⟨p,rfl⟩ := hk
      simpa using h p (fun e => hkt (congrArg f e))
    · rw [at_idle _ _ _ hk, at_idle _ _ _ hk]

private theorem active_of_agree (t : Fin n) (i : Basis m) (j : Basis n)
    (h : ∀ k, k ≠ f t → i k = expand f j k) : ∃ v, expand f v = i := by
  refine ⟨i ∘ f, ?_⟩
  funext k
  by_cases hk : ∃ p, f p = k
  · obtain ⟨p,rfl⟩ := hk
    rw [at_active]; rfl
  · rw [at_idle _ _ _ hk, h k (fun eq => hk ⟨t,eq.symm⟩), at_idle _ _ _ hk]

/-- Arbitrary controlled gates with any number of controls. Equality holds on
all input columns, including entangled logical inputs. -/
theorem wire (cs : List (Fin n)) (t : Fin n) (v : Unitary Bool) :
    (onWire m ((cs.map f).map Fin.val) (f t) v).val * J f =
      J f * (onWire n (cs.map Fin.val) t v).val := by
  ext i j
  rw [lift_right, wire_entry]
  by_cases hi : ∃ v, expand f v = i
  · obtain ⟨k,rfl⟩ := hi
    rw [lift_left, wire_entry]
    simp [active_iff, List.all_map, Function.comp_def, f.injective.eq_iff]
  · rw [ite_eq_right (fun h => hi (active_of_agree f t i j h))]
    have hz : ∀ k, J f i k = 0 := by
      intro k
      exact ite_eq_right (fun e => hi ⟨k,e.symm⟩)
    simp [Matrix.mul_apply, hz]

theorem compose {A B : Quantum.Op (Basis m)} {a b : Quantum.Op (Basis n)}
    (ha : A * J f = J f * a) (hb : B * J f = J f * b) :
    (A * B) * J f = J f * (a * b) := by
  rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]

theorem exchange (cs : List (Fin n)) (a b : Fin n) :
    (Gates.swap m ((cs.map f).map Fin.val) (f a) (f b)).val * J f =
      J f * (Gates.swap n (cs.map Fin.val) a b).val := by
  have ab := wire f (a :: cs) b Gates.x
  have ba := wire f (b :: cs) a Gates.x
  exact compose f (compose f ab ba) ab

theorem phase (angle : ℝ) :
    (globalPhase (α := Basis m) angle).val * J f =
    J f * (globalPhase (α := Basis n) angle).val := by
  ext i j
  simp only [globalPhase, phases, diagonal_mul, mul_diagonal]
  exact mul_comm _ _

/-- Equality separately for each measurement outcome preserves histories,
not just the sum over hidden outcomes. -/
theorem measurement (q : Fin n) (b : Bool) :
    (Quantum.measure (bitAt (n := m) (f q))).kraus b * J f =
      J f * (Quantum.measure (bitAt (n := n) q)).kraus b := by
  rw [measure_kraus, measure_kraus]
  ext i j
  rw [projector, projector, diagonal_mul, mul_diagonal]
  by_cases h : i = expand f j
  · subst i
    simp [J, bitAt, (f q).isLt, q.isLt]
  · simp [J, h]

theorem reset_outcome (q : Fin n) (b : Bool) :
    (Quantum.reset m (f q)).kraus b * J f = J f * (Quantum.reset n q).kraus b := by
  have h := measurement f q b
  rw [measure_kraus, measure_kraus] at h
  unfold Quantum.reset corrected
  cases b
  · simpa using h
  · have hw := wire f [] q Gates.x
    simp only [List.map_nil] at hw
    simp only [ite_true]
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hw, Matrix.mul_assoc]

variable {p : Checked} {device revision : String} {labels : List ℕ} {capacity : ℕ}
    {entries : Option (List (List ℕ))} {q : Target.Program}

/-- Obtain the physical embedding directly from an accepted table. -/
theorem embedding (ok : place p device revision labels capacity entries = .ok q) :
    ∃ e : Fin p.flow.qubits ↪ Fin capacity, ∀ i,
      (e i).val = address q.placement i.val := by
  obtain ⟨he,len,nd,cap,_⟩ := successful ok
  rw [he]
  have valid (i : Fin p.flow.qubits) : i.val < labels.length := len.symm ▸ i.isLt
  have small (i : Fin p.flow.qubits) : address labels i.val < capacity := by
    simp only [address, List.getElem?_eq_getElem (valid i), Option.getD_some]
    exact cap _ (List.getElem_mem (valid i))
  refine ⟨⟨fun i => ⟨_, small i⟩, ?_⟩, fun i => rfl⟩
  intro i j h
  have eq := congrArg (fun a : Fin capacity => labels.idxOf a.val) h
  simp only [address_inverse nd (valid i), address_inverse nd (valid j)] at eq
  exact Fin.ext eq

/-- At every block and for every partial execution, decoding the actual
addresses gives the same channel, branches, result store and public bits. -/
theorem preserves_walk (ok : place p device revision labels capacity entries = .ok q)
    (θ : String → ℝ) (fuel i : ℕ) (path : Dynamic.Path p.flow.qubits) :
    Dynamic.walk (logical q) θ fuel i path = Dynamic.walk p.flow θ fuel i path := by
  obtain ⟨_,_,_,_,_,_,_,same⟩ := successful ok
  rw [same]

end LLVQM.Placement
