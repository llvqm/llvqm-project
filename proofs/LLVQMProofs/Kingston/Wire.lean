import LLVQMProofs.Controlled
import LLVQMProofs.Toffoli

/-! Lift single-qubit identities to addressed matrices. Restricting two rows
fixes the other wires without restricting the input columns. -/
noncomputable section
namespace LLVQM.IR.Exact.Kingston
open LLVQM.Quantum Matrix Function
variable {n : ℕ}

abbrev Reg (n : ℕ) := Matrix (Basis n) (Basis n) ℂ

def rows {R : Type} (t : Fin n) (i : Basis n) (M : Matrix (Basis n) (Basis n) R) : Matrix Bool (Basis n) R :=
  M.submatrix (update i t) id

theorem rows_ext (t : Fin n) {M N : Reg n}
    (h : ∀ i, rows t i M = rows t i N) : M = N := by
  ext i j
  simpa [rows] using congrFun (congrFun (h i) (i t)) j

private theorem split_update (t : Fin n) (i : Basis n) (b : Bool) :
    Equiv.funSplitAt t Bool (update i t b) = (b, fun j => i j.val) := by
  apply Prod.ext
  · exact update_self t b i
  · funext j
    exact update_of_ne j.property _ _

private theorem block_rows {R : Type} [CommRing R] (t : Fin n) (i : Basis n)
    (f : ({j : Fin n // j ≠ t} → Bool) → Mat R) (M : Matrix (Basis n) (Basis n) R) :
    let e := Equiv.funSplitAt t Bool
    rows t i ((blockDiagonal f).submatrix e e * M) =
      f (fun j => i j.val) * rows t i M := by
  intro e
  ext b j
  simp only [rows, submatrix_apply, id_eq, Matrix.mul_apply]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have h (a : Bool) : e.symm (a, fun k => i k.val) = update i t a := by
    rw [← split_update t i a]
    exact e.symm_apply_apply _
  simp only [e.apply_symm_apply, show e (update i t b) = _ from split_update t i b,
    blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, h]

theorem rows_one (t : Fin n) (i : Basis n) (v : Mat ℂ) (M : Reg n) :
    rows t i (wire n [] t v * M) = v * rows t i M := by
  unfold wire
  rw [dite_eq_left t.isLt, block_rows]
  rfl

theorem rows_control {R : Type} [CommRing R] {a t : Fin n} (ha : a ≠ t) (i : Basis n)
    (v : Mat R) (M : Matrix (Basis n) (Basis n) R) :
    rows t i (wire n [a] t v * M) = (if i a then v else 1) * rows t i M := by
  unfold wire
  rw [dite_eq_left t.isLt, block_rows]
  simp [a.isLt, show a.val ≠ t.val from fun e => ha (Fin.ext e)]

theorem rows_two {a b t : Fin n} (ha : a ≠ t) (hb : b ≠ t) (i : Basis n)
    (v : Mat ℂ) (M : Reg n) :
    rows t i (wire n [a,b] t v * M) =
      (if i a && i b then v else 1) * rows t i M := by
  unfold wire
  rw [dite_eq_left t.isLt, block_rows]
  simp [a.isLt, b.isLt, show a.val ≠ t.val from fun e => ha (Fin.ext e),
    show b.val ≠ t.val from fun e => hb (Fin.ext e)]


theorem turn_mul (a : Fin n) (d : Scalars ℂ) (p : Affine) (M : Reg n) (i j : Basis n) :
    (wire n [] a (turn d p) * M) i j = turn d p (i a) (i a) * M i j := by
  have h := congrFun (congrFun (rows_one a i (turn d p) M) (i a)) j
  simpa [rows, turn, phases, diagonal_mul] using h

theorem rows_turn {a t : Fin n} (ha : a ≠ t) (i : Basis n) (d : Scalars ℂ) (p : Affine)
    (M : Reg n) : rows t i (wire n [] a (turn d p) * M) =
      turn d p (i a) (i a) • rows t i M := by
  ext b j
  simp [rows, turn_mul, update_of_ne ha]

private theorem flip_entry {R : Type} [CommRing R] (b : Fin n) (M : Matrix (Basis n) (Basis n) R)
    (i j : Basis n) (control : Bool) :
    ((if control then x else 1 : Mat R) * rows b i M) (i b) j =
      M (update i b (control != i b)) j := by
  cases control <;> cases h : i b <;> simp [x, twoByTwo, Matrix.mul_apply, rows]

theorem cx_mul {R : Type} [CommRing R] {a b : Fin n} (hab : a ≠ b)
    (M : Matrix (Basis n) (Basis n) R) (i j : Basis n) :
    (wire (R := R) n [a] b x * M) i j = M (update i b (i a != i b)) j := by
  have h := congrFun (congrFun (rows_control hab i x M) (i b)) j
  rw [flip_entry] at h
  simpa [rows] using h

private theorem triple (i : Basis n) (a b : Fin n) (ne : a ≠ b) :
    let j := update i b (i a != i b)
    let k := update j a (j b != j a)
    update k b (k a != k b) = i ∘ Equiv.swap a b := by
  dsimp only
  funext x
  by_cases ha : x = a
  · subst x
    cases h : i a <;> cases k : i b <;> simp [ne, h, k]
  by_cases hb : x = b
  · subst x
    cases h : i a <;> cases k : i b <;> simp [ne, Ne.symm ne, h]
  simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]

theorem swap_entry {R : Type} [CommRing R] (a b : Fin n) (ne : a ≠ b) (i j : Basis n) :
    (Exact.swap (R := R) n [] a b) i j = if i ∘ Equiv.swap a b = j then 1 else 0 := by
  rw [Exact.swap]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_one (wire n [a.val] b.val (x : Mat R))]
  simp only [Matrix.mul_assoc]
  rw [cx_mul ne, Matrix.one_mul, cx_mul ne.symm, cx_mul ne, triple _ _ _ ne, Matrix.one_apply]

theorem swap_comm {R : Type} [CommRing R] (width a b : ℕ) :
    Exact.swap (R := R) width [] a b = Exact.swap width [] b a := by
  by_cases eq : a = b
  · rw [eq]
  by_cases ha : a < width
  · by_cases hb : b < width
    · let i : Fin width := ⟨a,ha⟩
      let j : Fin width := ⟨b,hb⟩
      have ne : i ≠ j := fun h => eq (congrArg Fin.val h)
      ext u v
      rw [swap_entry i j ne, swap_entry j i ne.symm, Equiv.swap_comm]
    · have zero : wire (R := R) width [b] a x = 1 := by
        unfold wire
        simp [ha,hb]
        exact blockDiagonal_one
      simp [Exact.swap, zero, show wire (R := R) width [a] b x = 1 by simp [wire,hb]]
  · have zero : wire (R := R) width [a] b x = 1 := by
      unfold wire
      split
      · simp [ha]
        exact blockDiagonal_one
      · rfl
    simp [Exact.swap, zero, show wire (R := R) width [b] a x = 1 by simp [wire,ha]]

theorem ccx_mul {a b t : Fin n} (ha : a ≠ t) (hb : b ≠ t) (M : Reg n) (i j : Basis n) :
    (wire (R := ℂ) n [a,b] t x * M) i j = M (update i t ((i a && i b) != i t)) j := by
  have h := congrFun (congrFun (rows_two ha hb i x M) (i t)) j
  rw [flip_entry] at h
  simpa [rows] using h

theorem rows_cx {a b t : Fin n} (hab : a ≠ b) (ha : a ≠ t) (hb : b ≠ t)
    (i : Basis n) (M : Reg n) : rows t i (wire n [a] b x * M) =
      rows t (update i b (i a != i b)) M := by
  ext q j
  simp [rows, cx_mul hab, update_of_ne ha, update_of_ne hb, update_comm hb]

theorem global_wire (a : Fin n) (d : Scalars ℂ) (p : Affine) :
    wire n [] a (global d p) = (global d p : Reg n) := by
  apply rows_ext a
  intro i
  rw [← Matrix.mul_one (wire n [] a (global d p)), rows_one]
  ext b j
  simp [global, phases, diagonal_mul, rows, diagonal_apply, Matrix.one_apply, mul_ite]


/-- Compare a circuit on arbitrary input columns. The extra factor keeps the
rightmost gate in the same form as every other step. -/
theorem right_ext {A B : Reg n} (h : ∀ M : Reg n, A * M = B * M) : A = B := by
  simpa using h 1

theorem cswap_wire {a b c : Fin n} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    wire (R := ℂ) n [a] b x * wire n [c,b] a x * wire n [a] b x =
      Exact.swap n [c] a b := by
  apply right_ext
  intro M
  ext i j
  simp only [Exact.swap, Matrix.mul_assoc, cx_mul hab, ccx_mul hca hab.symm, ccx_mul hab hcb,
    ccx_mul hab.symm hca, update_of_ne hab, update_of_ne hab.symm, update_of_ne hca, update_of_ne hcb,
    update_self]
  cases hc : i c <;> simp [update_comm hab.symm]

theorem ccx_wire (d : Scalars ℂ) (h : HadamardLaw d.h) (hc : d.phase.Cyclotomic)
    {a b c : Fin n} (hab : a ≠ b) (ha : a ≠ c) (hb : b ≠ c) :
    let H := wire n [] c (Exact.h d.h)
    let T := fun q : Fin n => wire n [] q (turn d (piAngle (1/4)))
    let D := fun q : Fin n => wire n [] q (turn d (piAngle (-1/4)))
    let cx := fun q r : Fin n => wire (R := ℂ) n [q] r x
    cx a b * D b * T a * cx a b * H * T c * T b * cx a c * D c * cx b c * T c *
      cx a c * D c * cx b c * H = wire n [a,b] c x := by
  intro H T D cx
  apply right_ext
  intro M
  apply rows_ext c
  intro i
  have flips : (i a != (i a != i b)) = i b := by cases i a <;> cases i b <;> rfl
  simp only [H, T, D, cx, Matrix.mul_assoc, rows_cx hab ha hb, rows_turn ha, rows_turn hb,
    update_of_ne hab, update_self, update_idem, flips, update_eq_self, rows_one,
    rows_control ha, rows_control hb, rows_two ha hb, Matrix.mul_smul, smul_smul]
  have hccx := ccx_clifford_t d h hc (i a) (i b)
  dsimp only at hccx
  rw [← hccx, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  congr 1
  ring

end LLVQM.IR.Exact.Kingston
