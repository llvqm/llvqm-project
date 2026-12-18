-- Adapted from LLVQM, Apache-2.0.
import LLVQMProofs.ControlledPhase

/-! Exact realizations of the remaining controlled gates and of a global phase
at the OpenQASM boundary. -/
noncomputable section
namespace LLVQM.IR
open Matrix LLVQM.Quantum

private theorem part_zero {p : Piece} (h : p.factor = 0) : part p = 0 := by
  by_cases s : p.symbol = "pi" <;> simp [part, s, h, piAngle]

private theorem normalize_cons (p : Piece) (a : Angle) :
    normalize (p :: a) = part p + normalize a := by
  simp [normalize]

private theorem normalize_addTerm (term : Piece) (a : Angle) :
    normalize (OpenQASM.addTerm term a) = normalize a + part term := by
  induction a with
  | nil => simp [OpenQASM.addTerm, normalize]
  | cons head rest ih =>
    by_cases same : head.symbol = term.symbol
    · have sum : part {head with factor := head.factor + term.factor} = part head + part term := by
        by_cases s : head.symbol = "pi"
        · simp [part, s, ← same, piAngle]
        · simp [part, s, ← same, Finsupp.single_add]
      rw [OpenQASM.addTerm, ite_eq_left same, normalize_cons, normalize_cons, sum]
      abel
    · rw [OpenQASM.addTerm, ite_eq_right same, normalize_cons, normalize_cons, ih]
      abel

/-- The collected sum denotes the sum of the two angles. -/
theorem normalize_addAngle (a b : Angle) :
    normalize (OpenQASM.addAngle a b) = normalize a + normalize b := by
  have terms : ∀ (b a : Angle), normalize (b.foldl (fun sum term => OpenQASM.addTerm term sum) a) =
      normalize a + normalize b := by
    intro b
    induction b with
    | nil => intro a; simp [normalize]
    | cons term rest ih =>
      intro a
      rw [List.foldl_cons, ih, normalize_addTerm, normalize_cons]
      abel
  have kept : ∀ a : Angle, normalize (a.filter (·.factor != 0)) = normalize a := by
    intro a
    induction a with
    | nil => rfl
    | cons p ps ih =>
      by_cases zero : p.factor = 0
      · simp [zero, normalize_cons, part_zero zero, ih]
      · simp [zero, normalize_cons, ih]
  rw [← terms b a, ← kept (b.foldl _ a)]
  unfold OpenQASM.addAngle
  split
  · next empty => rw [empty]; simp [normalize, part]
  · rfl

namespace Exact

variable {R : Type} [CommRing R] [StarRing R]

/-- H is tied to the phase character: its entry is cos(π/4). The standard
scalars satisfy this. A model with another character need not. -/
def HadamardPhase (d : Scalars R) : Prop := cosine d (piAngle (1/2)) = d.h

theorem standard_hadamardPhase (θ : String → ℝ) : HadamardPhase (standard θ) := by
  have zeta := standard_zeta θ Coeff.eighth
  rw [show (4 / Coeff.eighth.val : ℚ) = 1/2 by change (4 / (8:ℕ) : ℚ) = 1/2; norm_num] at zeta
  change ((standardPhase θ).u (piAngle (1/2)) + (standardPhase θ).u (-piAngle (1/2))) * (2:ℂ)⁻¹ = _
  rw [(standardPhase θ).neg, zeta]
  exact Coeff.hadamard_coeff

private theorem piAngle_add (p q : ℚ) : piAngle p + piAngle q = piAngle (p + q) := by
  simp [piAngle]

omit [StarRing R] in
private theorem x_mul_x : (x : Mat R) * x = 1 := by
  ext i j
  cases i <;> cases j <;> simp [x, twoByTwo, Matrix.mul_apply]

omit [StarRing R] in
private theorem x_cancel (m : Mat R) : x * (x * m) = m := by
  rw [← Matrix.mul_assoc, x_mul_x, Matrix.one_mul]

private theorem h_mul_h {r : R} (H : HadamardLaw r) : h r * h r = 1 := by
  ext i j
  cases i <;> cases j <;> simp [h, twoByTwo, Matrix.mul_apply] <;> linear_combination H.norm

private theorem rz_mul (d : Scalars R) (s t : Affine) : rz d s * rz d t = rz d (s + t) := by
  simp only [rz, phases, diagonal_mul_diagonal]
  congr 1
  funext b
  cases b
  · simp [spin, d.phase.add]
    ring
  · simp [spin, d.phase.add]

private theorem rz_zero (d : Scalars R) : rz d 0 = 1 := by
  simp [rz, phases, spin, d.phase.zero]

private theorem x_rz_x (d : Scalars R) (t : Affine) : x * rz d t * x = rz d (-t) := by
  ext i j
  cases i <;> cases j <;> simp [x, twoByTwo, rz, phases, Matrix.mul_apply, Matrix.diagonal_apply]

private theorem cosine_add (d : Scalars R) (hc : d.phase.Cyclotomic) (hk : d.supports .half)
    (s t : Affine) : cosine d (s + t) = cosine d s * cosine d t - sine d s * sine d t := by
  have hi := i_sq d hc
  simp only [cosine, sine, spin, neg_add, d.phase.add] at *
  linear_combination
    (d.phase.u (-s) - d.phase.u s) * (d.phase.u (-t) - d.phase.u t) * d.half ^ 2 * hi -
      (d.phase.u s * d.phase.u t + d.phase.u (-s) * d.phase.u (-t)) * d.half * hk.1

private theorem sine_add (d : Scalars R) (hk : d.supports .half) (s t : Affine) :
    sine d (s + t) = sine d s * cosine d t + cosine d s * sine d t := by
  simp only [cosine, sine, spin, neg_add, d.phase.add]
  linear_combination
    -(d.phase.u (-s) * d.phase.u (-t) - d.phase.u s * d.phase.u t) *
      d.phase.u (piAngle 1) * d.half * hk.1

private theorem ry_mul (d : Scalars R) (hc : d.phase.Cyclotomic) (hk : d.supports .half)
    (s t : Affine) : ry d s * ry d t = ry d (s + t) := by
  ext i j
  cases i <;> cases j <;>
    simp [ry, twoByTwo, Matrix.mul_apply, cosine_add d hc hk, sine_add d hk] <;> ring

private theorem ry_zero (d : Scalars R) (hk : d.supports .half) : ry d 0 = 1 := by
  have one : cosine d 0 = 1 := by
    simp only [cosine, spin, neg_zero, d.phase.zero]
    linear_combination hk.1
  have zero : sine d 0 = 0 := by simp [sine, spin]
  ext i j
  cases i <;> cases j <;> simp [ry, twoByTwo, one, zero]

private theorem x_ry_x (d : Scalars R) (t : Affine) : x * ry d t * x = ry d (-t) := by
  have even : cosine d (-t) = cosine d t := by simp only [cosine, neg_neg]; ring
  have odd : sine d (-t) = -sine d t := by simp only [sine, neg_neg]; ring
  ext i j
  cases i <;> cases j <;> simp [x, ry, twoByTwo, Matrix.mul_apply, even, odd]

private theorem halves (t : Affine) : (1/2 : ℚ) • t + (1/2 : ℚ) • t = t := by
  rw [← add_smul]
  norm_num

private theorem opposite_halves (t : Affine) : (-1/2 : ℚ) • t + (1/2 : ℚ) • t = 0 := by
  rw [← add_smul]
  norm_num

private theorem neg_minus_half (t : Affine) : -((-1/2 : ℚ) • t) = (1/2 : ℚ) • t := by
  rw [← neg_smul]
  norm_num

/-- Both control blocks of S†(b), CX(a,b), S(b). LLQ Y is S X S†, so the
control only selects the X. No assumption on the input state. -/
theorem cy_s_cx (d : Scalars R) (a : Bool) :
    let s := turn d (piAngle (1/2))
    let sdg := turn d (piAngle (-1/2))
    s * (if a then x else (1 : Mat R)) * sdg = if a then s * x * sdg else 1 := by
  intro s sdg
  cases a
  · have none : d.phase.u (piAngle 0) = 1 := d.phase.zero
    ext i j
    cases i <;> cases j <;>
      norm_num [s, sdg, turn, phases, spin, d.phase.zero, ← d.phase.add, piAngle_add, none]
  · rfl

/-- Both control blocks of Rz(t/2), CX, Rz(-t/2), CX on the target. X negates
the rotation angle, so the halves cancel without the control and add with it.
No assumption on the input state. -/
theorem crz_half_angles (d : Scalars R) (t : Affine) (a : Bool) :
    let cx := if a then x else (1 : Mat R)
    cx * rz d ((-1/2 : ℚ) • t) * cx * rz d ((1/2 : ℚ) • t) = if a then rz d t else 1 := by
  cases a
  · simp only [Bool.false_eq_true, ite_false, Matrix.one_mul, Matrix.mul_one, rz_mul,
      opposite_halves, rz_zero]
  · simp only [ite_true, x_rz_x, rz_mul, neg_minus_half, halves]

/-- Both control blocks of H, Rz(t/2), CX, Rz(-t/2), CX, H on the target.
LLQ Rx is Rz between Hadamards. No assumption on the input state. -/
theorem crx_half_angles (d : Scalars R) (H : HadamardLaw d.h) (t : Affine) (a : Bool) :
    let cx := if a then x else (1 : Mat R)
    h d.h * (cx * rz d ((-1/2 : ℚ) • t) * cx * rz d ((1/2 : ℚ) • t)) * h d.h =
      if a then rx d t else 1 := by
  intro cx
  rw [crz_half_angles d t a]
  cases a <;> simp [rx, h_mul_h H]

/-- Both control blocks of Ry(t/2), CX, Ry(-t/2), CX on the target, including
global phase. No assumption on the input state. -/
theorem cry_half_angles (d : Scalars R) (hc : d.phase.Cyclotomic) (hk : d.supports .half)
    (t : Affine) (a : Bool) :
    let cx := if a then x else (1 : Mat R)
    cx * ry d ((-1/2 : ℚ) • t) * cx * ry d ((1/2 : ℚ) • t) = if a then ry d t else 1 := by
  cases a
  · simp only [Bool.false_eq_true, ite_false, Matrix.one_mul, Matrix.mul_one, ry_mul d hc hk,
      opposite_halves, ry_zero d hk]
  · simp only [ite_true, x_ry_x, ry_mul d hc hk, neg_minus_half, halves]

/-- Both control blocks of Ry(π/4), CX, Ry(-π/4) on the target. With the X
the product is the complete H matrix, so no phase is left over. This is the
one realization that needs H tied to the phase character. -/
theorem ch_ry (d : Scalars R) (hc : d.phase.Cyclotomic) (hk : d.supports .half)
    (hh : HadamardPhase d) (a : Bool) :
    ry d (piAngle (-1/4)) * (if a then x else (1 : Mat R)) * ry d (piAngle (1/4)) =
      if a then h d.h else 1 := by
  have back : piAngle (-1/4) = -piAngle (1/4) := by simp [piAngle]; norm_num
  have quarter : piAngle (1/4) + piAngle (1/4) = piAngle (1/2) := by
    rw [piAngle_add]
    norm_num
  have cos : cosine d (piAngle (1/2)) = d.h := hh
  cases a
  · simp only [Bool.false_eq_true, ite_false, Matrix.mul_one, back, ry_mul d hc hk,
      neg_add_cancel, ry_zero d hk]
  · have flipped : ry d (piAngle (-1/4)) * x = x * ry d (piAngle (1/4)) := by
      rw [back, ← x_ry_x, Matrix.mul_assoc, Matrix.mul_assoc, x_mul_x, Matrix.mul_one]
    -- sin(π/4) = cos(π/4): with w = exp(iπ/8), w⁴ = -1 and i = w².
    have full : d.phase.u (piAngle 2) = -1 := by
      rw [show piAngle 2 = piAngle 1 + piAngle 1 by rw [piAngle_add]; norm_num, d.phase.add]
      exact i_sq d hc
    have fourth : d.phase.u (piAngle (1/2)) ^ 4 = -1 := by
      rw [← d.phase.nsmul, show (4 : ℕ) • piAngle (1/2) = piAngle 2 by simp [piAngle]; norm_num]
      exact full
    have unit : d.phase.u (piAngle (1/2)) * d.phase.u (-piAngle (1/2)) = 1 := by
      rw [← d.phase.add, add_neg_cancel, d.phase.zero]
    have i : d.phase.u (piAngle 1) = d.phase.u (piAngle (1/2)) * d.phase.u (piAngle (1/2)) := by
      rw [← d.phase.add, piAngle_add]
      norm_num
    have same : sine d (piAngle (1/2)) = cosine d (piAngle (1/2)) := by
      simp only [sine, cosine, spin, i]
      linear_combination
        d.half * (d.phase.u (piAngle (1/2)) + d.phase.u (piAngle (1/2)) ^ 3) * unit -
          d.half * d.phase.u (-piAngle (1/2)) * fourth
    change ry d (piAngle (-1/4)) * x * ry d (piAngle (1/4)) = h d.h
    rw [flipped, Matrix.mul_assoc, ry_mul d hc hk, quarter]
    generalize piAngle (1/2) = p at cos same ⊢
    ext i j
    cases i <;> cases j <;> simp [x, ry, h, twoByTwo, Matrix.mul_apply, same, cos]

/-- Both control blocks of P(γ + φ/2 + λ/2) on the control with Rz((λ-φ)/2),
CX, Rz(-(λ+φ)/2), Ry(-θ/2), CX, Ry(θ/2), Rz(φ) on the target. Without the X
the target sees the identity. With it the target sees Rz(φ) Ry(θ) Rz(λ), and
the control phase scales that block to exp(iγ) U(θ,φ,λ). This includes global
phase and all off-diagonal entries. No assumption on the input state. -/
theorem cu_abc (d : Scalars R) (hc : d.phase.Cyclotomic) (hk : d.supports .half)
    (theta phi lam gamma : Affine) (a : Bool) :
    let cx := if a then x else (1 : Mat R)
    turn d (gamma + (1/2 : ℚ) • phi + (1/2 : ℚ) • lam) a a •
        (rz d phi * ry d ((1/2 : ℚ) • theta) * cx * ry d ((-1/2 : ℚ) • theta) *
          rz d ((-1/2 : ℚ) • lam + (-1/2 : ℚ) • phi) * cx *
          rz d ((1/2 : ℚ) • lam + (-1/2 : ℚ) • phi)) =
      if a then global d gamma * u d theta phi lam else 1 := by
  have back : (1/2 : ℚ) • theta + (-1/2 : ℚ) • theta = 0 := by
    rw [← add_smul]
    norm_num
  cases a
  · have none : phi + ((-1/2 : ℚ) • lam + (-1/2 : ℚ) • phi +
        ((1/2 : ℚ) • lam + (-1/2 : ℚ) • phi)) = 0 := by module
    have one : turn d (gamma + (1/2 : ℚ) • phi + (1/2 : ℚ) • lam) false false = 1 := by
      simp [turn, phases, spin, d.phase.zero]
    simp only [Bool.false_eq_true, ite_false, Matrix.mul_one, one, one_smul]
    rw [Matrix.mul_assoc (rz d phi), ry_mul d hc hk, back, ry_zero d hk, Matrix.mul_one,
      Matrix.mul_assoc, rz_mul, rz_mul, none, rz_zero]
  · have middle : rz d phi * ry d ((1/2 : ℚ) • theta) * x * ry d ((-1/2 : ℚ) • theta) *
          rz d ((-1/2 : ℚ) • lam + (-1/2 : ℚ) • phi) * x *
          rz d ((1/2 : ℚ) • lam + (-1/2 : ℚ) • phi) =
        rz d phi * (ry d ((1/2 : ℚ) • theta) * (x * ry d ((-1/2 : ℚ) • theta) * x)) *
          ((x * rz d ((-1/2 : ℚ) • lam + (-1/2 : ℚ) • phi) * x) *
            rz d ((1/2 : ℚ) • lam + (-1/2 : ℚ) • phi)) := by
      simp only [Matrix.mul_assoc, x_cancel]
    have angle : -((-1/2 : ℚ) • lam + (-1/2 : ℚ) • phi) +
        ((1/2 : ℚ) • lam + (-1/2 : ℚ) • phi) = lam := by module
    have phase : turn d (gamma + (1/2 : ℚ) • phi + (1/2 : ℚ) • lam) true true =
        spin d (gamma + gamma) * (spin d phi * spin d lam) := by
      simp only [turn, phases, diagonal_apply_eq, ite_true, spin, ← d.phase.add]
      congr 1
      module
    have split : ∀ t : Affine, turn d t = spin d t • rz d t := by
      intro t
      simp only [turn, rz, phases, ← diagonal_smul]
      congr 1
      funext b
      cases b <;> simp [spin, ← d.phase.add, d.phase.zero]
    have scalar : (global d gamma : Mat R) = spin d (gamma + gamma) • 1 := by
      ext i j
      cases i <;> cases j <;> simp [global, phases]
    simp only [ite_true]
    rw [middle, x_ry_x, x_rz_x, ry_mul d hc hk, neg_minus_half, halves, Matrix.mul_assoc, rz_mul,
      angle, phase, u, split phi, split lam, scalar]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring

omit [StarRing R] in
/-- Applying the same gate twice on one wire multiplies its blocks. -/
theorem wire_mul (n : ℕ) (cs : List ℕ) (t : ℕ) (v w : Mat R) :
    wire n cs t v * wire n cs t w = wire n cs t (v * w) := by
  unfold wire
  split
  · rw [submatrix_mul_equiv, ← blockDiagonal_mul]
    congr 2
    funext rest
    split <;> simp
  · simp

omit [StarRing R] in
theorem wire_one (n : ℕ) (cs : List ℕ) (t : ℕ) : wire n cs t (1 : Mat R) = 1 := by
  unfold wire
  split
  · simp
    exact blockDiagonal_one
  · rfl

omit [StarRing R] in
/-- Both control blocks of CX(a,b), CCX(c,b,a), CX(a,b), for any register and
any distinct or equal wires a and b. The Toffoli is CX(b,a) when the control
c is set and the identity otherwise. Without it the outer CXs cancel. With it
the three flips are the LLQ swap. No assumption on the input state. -/
theorem cswap_block (n a b : ℕ) (c : Bool) :
    let ab : Matrix (Basis n) (Basis n) R := wire n [a] b x
    ab * (if c then wire n [b] a x else 1) * ab = if c then swap n [] a b else 1 := by
  cases c
  · simp [wire_mul, x_mul_x, wire_one]
  · rfl

/-- Rz(-2t) then P(2t) on one wire: both diagonal entries are the phase of
gphase(t), so the product is that scalar on the whole register. -/
theorem gphase_rz_p (d : Scalars R) (t : Affine) :
    turn d ((2 : ℚ) • t) * rz d ((-2 : ℚ) • t) = global d t := by
  simp only [turn, rz, global, phases, diagonal_mul_diagonal]
  congr 1
  funext b
  cases b <;> simp only [spin, ← d.phase.add] <;> congr 1 <;> simp <;> module

end Exact
end LLVQM.IR
