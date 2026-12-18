-- Adapted from LLVQM, Apache-2.0.
import LLVQMProofs.Gates
import LLVQM.Numeric

/-! Exact controlled-phase realization at the OpenQASM boundary. -/
noncomputable section
namespace LLVQM.IR
open Matrix

theorem normalize_scaleAngle (k : ℚ) (a : Angle) :
    normalize (OpenQASM.scaleAngle k a) = k • normalize a := by
  induction a with
  | nil => simp [normalize, OpenQASM.scaleAngle]
  | cons p ps ih =>
    change part {p with factor := p.factor * k} + normalize (OpenQASM.scaleAngle k ps) =
      k • (part p + normalize ps)
    rw [ih, smul_add]
    by_cases h : p.symbol = "pi" <;>
      simp [part, h, piAngle, Finsupp.smul_single, mul_comm]

namespace Exact

/-- Both control blocks of P(a,t), P(b,t), CX(a,b), P(b,-t), CX(a,b).
The control phase scales the whole target block, so this includes global
phase and all off-diagonal entries. No assumption on the input state. -/
theorem cp_half_angles {R : Type} [CommRing R] [StarRing R] (d : Scalars R)
    (angle : Angle) (a : Bool) :
    let t := normalize (OpenQASM.scaleAngle (1/2) angle)
    let neg := normalize (OpenQASM.scaleAngle (-1/2) angle)
    let cx := if a then x else (1 : Mat R)
    turn d t a a • (cx * turn d neg * cx * turn d t) =
      if a then turn d (normalize angle) else 1 := by
  have half : (1/2 : ℚ) • normalize angle + (1/2 : ℚ) • normalize angle = normalize angle := by
    rw [← add_smul]
    norm_num
  have neg : (-1/2 : ℚ) • normalize angle + (-1/2 : ℚ) • normalize angle = -normalize angle := by
    rw [← add_smul]
    norm_num
  simp only [one_div] at half
  ext i j
  cases a <;> cases i <;> cases j <;>
    simp [normalize_scaleAngle, turn, phases, spin, x, twoByTwo, Matrix.mul_apply,
      half, neg, d.phase.zero, ← d.phase.add]

end Exact
end LLVQM.IR
