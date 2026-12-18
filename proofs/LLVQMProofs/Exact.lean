import LLVQM.Target.Exact
import LLVQMProofs.Ancilla

/-! Soundness of executable equality for finite sums of exact phase terms. -/
noncomputable section
namespace LLVQM.Target.Exact
open IR Matrix
open scoped Real
open Phase (cis cis_add cis_zero)

def arg (r k : ℚ) : ℝ := ↑r + ↑k * π
def Term.eval (t : Term) : ℂ := ↑t.weight * cis (arg t.rad t.pi)

private theorem parity (z : ℤ) :
    cis (z * π) = if z % 2 = 0 then 1 else -1 := by
  have decomp : z = z % 2 + 2 * (z / 2) := (Int.emod_add_mul_ediv z 2).symm
  have hd : (z : ℝ) * π = (z % 2 : ℤ) * π + ↑(z / 2 : ℤ) * (2 * π) := by
    have h := congrArg (fun x : ℤ => (x : ℝ)) decomp
    push_cast at h
    linear_combination π * h
  have hz : cis (↑(z / 2 : ℤ) * (2 * π)) = 1 := by
    simpa only [cis, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat,
      mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (z / 2)
  rw [hd, cis_add, hz, mul_one]
  by_cases he : z % 2 = 0
  · simp [he]
  · have ho : z % 2 = 1 := by omega
    simp [ho, cis, Complex.exp_pi_mul_I]

theorem eval_normal (t : Term) : (normal t).eval = t.eval := by
  have h : arg t.rad t.pi =
      arg t.rad (t.pi - ↑t.pi.floor) + t.pi.floor * π := by
    simp [arg]; ring
  simp only [normal, Term.eval]
  rw [h, cis_add, parity]
  split <;> simp

def eval : Sum → ℂ
  | [] => 0
  | t :: ts => t.eval + eval ts

theorem eval_insert (t : Term) (xs : Sum) : eval (insert t xs) = t.eval + eval xs := by
  induction xs with
  | nil => unfold insert; split <;> simp_all [eval, Term.eval]
  | cons u xs ih =>
    rw [insert]
    split
    · rename_i he
      split
      · rename_i hz
        have h : t.weight = -u.weight := eq_neg_of_add_eq_zero_left hz
        simp only [eval, Term.eval, he.1, he.2, h, Rat.cast_neg]
        ring
      · simp only [eval, Term.eval, he.1, he.2, Rat.cast_add]
        ring
    · rw [eval, ih, eval]
      ring

@[simp] theorem eval_add (a b : Sum) : eval (add a b) = eval a + eval b := by
  induction a with
  | nil => simp [add, eval]
  | cons t ts ih =>
    change eval (insert t (add ts b)) = _
    rw [eval_insert, ih, eval, add_assoc]

@[simp] theorem eval_neg (a : Sum) : eval (neg a) = -eval a := by
  induction a with
  | nil => simp [neg, eval]
  | cons t ts ih =>
    change eval ({t with weight := -t.weight} :: neg ts) = _
    rw [eval, ih, eval]
    simp [Term.eval, add_comm]

@[simp] theorem eval_sub (a b : Sum) : eval (sub a b) = eval a - eval b := by
  simp [sub, sub_eq_add_neg]

theorem eval_times (t u : Term) : (times t u).eval = t.eval * u.eval := by
  rw [times, eval_normal]
  have h : arg (t.rad + u.rad) (t.pi + u.pi) = arg t.rad t.pi + arg u.rad u.pi := by
    simp [arg]; ring
  simp only [Term.eval, h, cis_add, Rat.cast_mul]
  ring

@[simp] theorem eval_mul (a b : Sum) : eval (mul a b) = eval a * eval b := by
  induction a with
  | nil => simp [mul, eval]
  | cons t ts ih =>
    change eval (add (b.map (times t)) (mul ts b)) = _
    have h : eval (b.map (times t)) = t.eval * eval b := by
      clear ih
      induction b with
      | nil => simp [eval]
      | cons u us ih => rw [List.map_cons, eval, eval_times, ih, eval, mul_add]
    rw [eval_add, h, ih, eval, add_mul]

@[simp] theorem eval_constant (r : ℚ) : eval (constant r) = r := by
  simp [constant, eval, Term.eval, arg]

@[simp] theorem eval_phase (r k : ℚ) : eval (phase r k) = cis (arg r k) := by
  rw [phase, eval, eval_normal]
  simp [eval, Term.eval]

abbrev θ := OpenQASM.Kingston.assignment []
def value (a : Angle) := angleValue θ (IR.normalize a)

theorem parts_spec (a : Angle) : arg (parts a).1 (parts a).2 = value a := by
  unfold value
  rw [normalize_eval]
  induction a with
  | nil => simp [parts, arg]
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ← ih, parts]
    split
    · rename_i he
      simp [arg]; ring
    · rename_i ne
      split
      · rename_i he
        simp [he, arg, values]; ring
      · rename_i hs
        simp [hs, arg, values, θ, OpenQASM.Kingston.assignment, OpenQASM.Kingston.value]

@[simp] theorem eval_wave (a : Angle) : eval (wave a) = cis (value a) := by
  rw [wave, eval_phase, parts_spec]

def Small.eval (A : Small) : IR.Exact.Mat ℂ :=
  of fun i j => Exact.eval (A.atBit i j)

theorem Small.at_tabulate (f : Bool → Bool → Sum) (i j : Bool) :
    (Small.tabulate f).atBit i j = f i j := by cases i <;> cases j <;> rfl

@[simp] theorem eval_prod (A B : Small) : (A.prod B).eval = A.eval * B.eval := by
  ext i j
  simp only [Small.eval, Small.prod, of_apply, Small.at_tabulate, eval_add, eval_mul,
    Matrix.mul_apply, Fintype.sum_bool]
  rw [add_comm]

@[simp] theorem eval_scale (k : Sum) (A : Small) :
    (A.scale k).eval = eval k • A.eval := by
  ext i j
  simp only [Small.scale, Small.eval, of_apply, Small.at_tabulate, eval_mul]
  rfl

theorem equal_sound {A B : Small} (h : equal A B) : A.eval = B.eval := by
  ext i j
  have mem (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  have he := List.all_eq_true.mp (List.all_eq_true.mp h i (mem i)) j (mem j)
  have hv := congrArg eval (List.isEmpty_iff.mp he)
  rw [eval_sub, eval] at hv
  exact sub_eq_zero.mp hv

@[simp] theorem eval_one : eval one = 1 := by simp [one]
@[simp] theorem eval_empty : eval [] = 0 := rfl
@[simp] theorem eval_ident : ident.eval = 1 := by
  ext i j
  cases i <;> cases j <;> simp [Small.eval, Small.atBit, ident]
@[simp] theorem eval_x : x.eval = IR.Exact.x := by
  ext i j
  cases i <;> cases j <;> simp [Small.eval, Small.atBit, x, IR.Exact.x, IR.Exact.twoByTwo]
@[simp] theorem eval_z : z.eval = IR.Exact.z := by
  ext i j
  cases i <;> cases j <;> simp [Small.eval, Small.atBit, z, IR.Exact.z, IR.Exact.twoByTwo]

theorem spin_pi (k : ℚ) : IR.Exact.spin (standard θ) (piAngle k) = cis ((k:ℝ)*π/2) := by
  rw [IR.Exact.spin_spec, piAngle_eval]
  rfl

theorem eval_halfRoot : eval halfRoot = (standard θ).h := by
  have hh := IR.Exact.standard_hadamardPhase θ
  unfold IR.Exact.HadamardPhase IR.Exact.cosine at hh
  rw [show -piAngle (1/2) = piAngle (-1/2) by simp [piAngle]; ring, spin_pi, spin_pi] at hh
  rw [← hh]
  simp only [halfRoot, eval_mul, eval_constant, eval_add, eval_phase, arg]
  norm_num [standard]
  ring_nf

@[simp] theorem eval_h : h.eval = IR.Exact.h (standard θ).h := by
  ext i j
  cases i <;> cases j <;>
    simp [Small.eval, Small.atBit, h, eval_halfRoot, IR.Exact.h, IR.Exact.twoByTwo]

theorem eval_pi (q : ℚ) : value (Phase.pi q) = (q : ℝ) * π := by
  rw [value, Phase.pi, OpenQASM.Kingston.closed_eval]
  simp [OpenQASM.Kingston.value]

theorem scaled (k : ℚ) (a : Angle) :
    value (OpenQASM.scaleAngle k a) = (k:ℝ) * value a := by
  simp [value, normalize_scaleAngle, Rat.smul_def]

theorem wave_half (a : Angle) : eval (wave (OpenQASM.scaleAngle (1/2) a)) =
    IR.Exact.spin (standard θ) (IR.normalize a) := by
  rw [eval_wave, scaled, IR.Exact.spin_spec]
  simp only [value, halfExp, Phase.cis]
  push_cast
  ring_nf

theorem wave_neg (a : Angle) : eval (wave (OpenQASM.scaleAngle (-1/2) a)) =
    IR.Exact.spin (standard θ) (-IR.normalize a) := by
  rw [eval_wave, scaled, IR.Exact.spin_spec]
  simp only [value, halfExp, Phase.cis, map_neg]
  push_cast
  ring_nf

theorem eval_p (a : Angle) : (p a).eval = IR.Exact.turn (standard θ) (IR.normalize a) := by
  rw [IR.Exact.turn_spec]
  ext i j
  cases i <;> cases j <;>
    simp [p, Small.eval, Small.atBit, Quantum.Gates.phase, Quantum.Gates.phases,
      value, Phase.cis]

theorem eval_rz (a : Angle) : (rz a).eval = IR.Exact.rz (standard θ) (IR.normalize a) := by
  ext i j
  cases i <;> cases j <;>
    simp only [rz, Small.eval, Small.atBit, Matrix.of_apply, IR.Exact.rz, IR.Exact.phases,
      Matrix.diagonal_apply, Bool.false_eq_true, ite_true, ite_false, wave_half, wave_neg, eval_empty]
  simp

theorem eval_rx (a : Angle) : (rx a).eval = IR.Exact.rx (standard θ) (IR.normalize a) := by
  simp only [rx, eval_prod, eval_h, eval_rz, IR.Exact.rx]

theorem eval_ry (a : Angle) : (ry a).eval = IR.Exact.ry (standard θ) (IR.normalize a) := by
  have h : eval (phase 0 (1/2)) = IR.Exact.spin (standard θ) (piAngle 1) := by
    rw [eval_phase, spin_pi]
    simp only [arg]
    push_cast
    ring_nf
  have half : eval (constant (1/2)) = (standard θ).half := by
    simp [standard]
  ext i j
  cases i <;> cases j <;>
    simp only [ry, Small.eval, Small.atBit, of_apply, IR.Exact.ry, IR.Exact.twoByTwo,
      IR.Exact.sine, IR.Exact.cosine, eval_neg, eval_mul, eval_add, eval_sub, h, half,
      Bool.false_eq_true, ite_true, ite_false, wave_half, wave_neg]

namespace Pair
def eval (A : Pair) : Matrix Bits Bits ℂ := of fun i j => Exact.eval (A.cell i j)

theorem cell_tabulate (f : Bits → Bits → Sum) (i j : Bits) : (tabulate f).cell i j = f i j := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  cases a <;> cases c <;> simp [tabulate, cell, Small.at_tabulate]

@[simp] theorem eval_prod (A B : Pair) : (A.prod B).eval = A.eval * B.eval := by
  ext i j
  simp only [eval, prod, of_apply, cell_tabulate, eval_add, eval_mul,
    Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]

@[simp] theorem eval_scale (k : Sum) (A : Pair) :
    (A.scale k).eval = Exact.eval k • A.eval := by
  ext i j
  simp only [scale, eval, of_apply, cell_tabulate, eval_mul]
  rfl

theorem same_sound {A B : Pair} (h : same A B) : A.eval = B.eval := by
  simp only [same, Bool.and_eq_true] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases k
  · exact congrFun (congrFun (equal_sound a) j) l
  · exact congrFun (congrFun (equal_sound b) j) l
  · exact congrFun (congrFun (equal_sound c) j) l
  · exact congrFun (congrFun (equal_sound d) j) l

end Pair

open IR.Exact.Kingston Quantum Function

namespace Pair

variable {n : ℕ} {a b : Fin n} {P Q : Pair} {U V : Reg n}

def slice (a b : Fin n) (i : Basis n) (M : Reg n) : Matrix Bits (Basis n) ℂ :=
  M.submatrix (fun p => update (update i a p.1) b p.2) id

def Acts (a b : Fin n) (P : Pair) (U : Reg n) : Prop :=
  ∀ (i : Basis n) (M : Reg n), slice a b i (U * M) = P.eval * slice a b i M

theorem Acts.same (hu : Acts a b P U) (hv : Acts a b Q V) (h : same P Q) : U = V := by
  ext i j
  have eq := (hu i 1).trans ((congrArg (· * slice a b i 1) (same_sound h)).trans (hv i 1).symm)
  simpa [slice] using congrFun (congrFun eq (i a, i b)) j

theorem Acts.prod (hu : Acts a b P U) (hv : Acts a b Q V) :
    Acts a b (P.prod Q) (U * V) := by
  intro i M
  rw [eval_prod, Matrix.mul_assoc, hu, hv, Matrix.mul_assoc]

theorem Acts.scale (hu : Acts a b P U) (k : Sum) :
    Acts a b (P.scale k) (Exact.eval k • U) := by
  intro i M
  rw [eval_scale, Matrix.smul_mul, Matrix.smul_mul, ← hu]
  rfl

theorem Acts.reverse (hu : Acts a b P U) (ne : a ≠ b) :
    Acts b a P.reverse U := by
  intro i M
  ext p j
  have eq := congrFun (congrFun (hu i M) p.swap) j
  simp only [slice, submatrix_apply, id_eq, update_comm ne, Matrix.mul_apply] at eq
  rw [← Equiv.sum_comp (Equiv.prodComm Bool Bool)] at eq
  simp only [slice, submatrix_apply, id_eq, Matrix.mul_apply, eval, Pair.reverse,
    of_apply, cell_tabulate]
  exact eq

theorem right_acts (a b : Fin n) (v : Small) :
    Acts a b (right v) (IR.Exact.wire n [] b v.eval) := by
  intro i M
  ext ⟨x,y⟩ j
  have eq := congrFun (congrFun (rows_one b (update i a x) v.eval M) y) j
  simp only [rows, submatrix_apply, id_eq, Matrix.mul_apply] at eq
  simp only [slice, submatrix_apply, id_eq, Matrix.mul_apply, Fintype.sum_prod_type, eval,
    right, of_apply, cell_tabulate, apply_ite Exact.eval, eval_empty, ite_mul, zero_mul]
  simpa [Small.eval] using eq

theorem left_acts (ne : a ≠ b) (v : Small) :
    Acts a b (left v) (IR.Exact.wire n [] a v.eval) := by
  have eq : (right v).reverse = left v := rfl
  rw [← eq]
  exact (right_acts b a v).reverse ne.symm

theorem control_acts (ne : a ≠ b) (v : Small) :
    Acts a b (control v) (IR.Exact.wire n [a] b v.eval) := by
  intro i M
  ext ⟨x,y⟩ j
  have eq := congrFun (congrFun (rows_control ne (update i a x) v.eval M) y) j
  simp only [rows, submatrix_apply, id_eq, update_self, Matrix.mul_apply] at eq
  simp only [slice, submatrix_apply, id_eq, Matrix.mul_apply, Fintype.sum_prod_type, eval,
    control, of_apply, cell_tabulate, apply_ite Exact.eval, eval_empty, ite_mul, zero_mul]
  cases x <;> cases y <;> simp [Small.eval, ident, Small.atBit, Matrix.one_apply] at eq ⊢ <;>
    exact eq

end Pair

end LLVQM.Target.Exact
