-- Adapted from LLVQM (Apache-2.0) for checked blocks, independent of the old syntax.
import LLVQMProofs.Gates

/-! Exact Clifford+T realization of the Toffoli gate at the OpenQASM boundary. -/
noncomputable section
namespace LLVQM.IR.Exact
open Matrix

variable {R : Type} [CommRing R] [StarRing R]

private theorem piAngle_add (p q : ℚ) : piAngle p + piAngle q = piAngle (p + q) := by
  simp [piAngle]

private theorem h_mul_h {r : R} (H : HadamardLaw r) : h r * h r = 1 := by
  ext i j
  cases i <;> cases j <;> simp [h, twoByTwo, Matrix.mul_apply] <;> linear_combination H.norm

private theorem h_z_h {r : R} (H : HadamardLaw r) : h r * z * h r = x := by
  ext i j
  cases i <;> cases j <;> simp [h, z, x, twoByTwo, Matrix.mul_apply] <;>
    linear_combination H.norm

/-- The diagonal part between the two Hadamards. The scalar collects the
T gates on the two controls. -/
private theorem toffoli_phases (d : Scalars R) (hc : d.phase.Cyclotomic) (a b : Bool) :
    let t := turn d (piAngle (1/4))
    let tdg := turn d (piAngle (-1/4))
    let cx := fun control : Bool => if control then x else (1 : Mat R)
    (t a a * t b b * tdg (a != b) (a != b)) •
        (t * cx a * tdg * cx b * t * cx a * tdg * cx b) =
      if a && b then z else 1 := by
  have full : d.phase.u (piAngle 2) = -1 := by
    rw [show piAngle 2 = piAngle 1 + piAngle 1 by rw [piAngle_add]; norm_num, d.phase.add]
    exact i_sq d hc
  have none : d.phase.u (piAngle 0) = 1 := d.phase.zero
  ext i j
  cases a <;> cases b <;> cases i <;> cases j <;>
    norm_num [turn, phases, spin, x, z, twoByTwo, Matrix.mul_apply, d.phase.zero,
      ← d.phase.add, piAngle_add, full, none]

/-- All four control blocks of H(c), CX(b,c), T†(c), CX(a,c), T(c), CX(b,c),
T†(c), CX(a,c), T(b), T(c), H(c), CX(a,b), T(a), T†(b), CX(a,b).
Both controls stay in the computational basis. T(b) reads b, T(a) reads a,
and T†(b) reads a XOR b between the final two CXs, which restore b. These
diagonal entries scale the whole target block, so this includes global phase
and all off-diagonal entries. No assumption on the input state. -/
theorem ccx_clifford_t (d : Scalars R) (H : HadamardLaw d.h) (hc : d.phase.Cyclotomic)
    (a b : Bool) :
    let t := turn d (piAngle (1/4))
    let tdg := turn d (piAngle (-1/4))
    let cx := fun control : Bool => if control then x else (1 : Mat R)
    (t a a * t b b * tdg (a != b) (a != b)) •
        (h d.h * t * cx a * tdg * cx b * t * cx a * tdg * cx b * h d.h) =
      if a && b then x else 1 := by
  intro t tdg cx
  have middle : (t a a * t b b * tdg (a != b) (a != b)) •
      (t * cx a * tdg * cx b * t * cx a * tdg * cx b) = if a && b then z else 1 :=
    toffoli_phases d hc a b
  have assoc : h d.h * t * cx a * tdg * cx b * t * cx a * tdg * cx b * h d.h =
      h d.h * (t * cx a * tdg * cx b * t * cx a * tdg * cx b) * h d.h := by
    simp only [Matrix.mul_assoc]
  rw [assoc, ← Matrix.smul_mul, ← Matrix.mul_smul, middle]
  cases a <;> cases b <;> simp [h_mul_h H, h_z_h H]

end LLVQM.IR.Exact
