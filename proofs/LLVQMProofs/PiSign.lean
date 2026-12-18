-- Adapted from the LLVQM exact offline ISA checker (Apache-2.0).
import LLVQM.ISA
import LLVQMProofs.PiBounds

/-! Soundness of the exact angle comparison in the ISA check. -/
namespace LLVQM.OpenQASM
open scoped Real

/-- Every decided sign of `rad + pi·π` is the sign of that real number.
An undecided comparison claims nothing. -/
theorem piSign_sound (rad pi : ℚ) :
    match piSign rad pi with
    | some .lt => (rad : ℝ) + pi * π < 0
    | some .eq => (rad : ℝ) + pi * π = 0
    | some .gt => 0 < (rad : ℝ) + pi * π
    | none => True := by
  have below : (314159265358979323846 / 100000000000000000000 : ℝ) < π := by
    have h := Real.pi_gt_d20
    norm_num at h ⊢
    linarith
  have above : π < (314159265358979323847 / 100000000000000000000 : ℝ) := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    linarith
  unfold piSign
  simp only [beq_iff_eq]
  split_ifs with zero negative vanishes positive least most least' most'
  · subst zero
    change (rad : ℝ) + ((0 : ℚ) : ℝ) * π < 0
    have h : (rad : ℝ) < 0 := by exact_mod_cast negative
    simpa using h
  · subst zero vanishes
    change ((0 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * π = 0
    simp
  · subst zero
    change 0 < (rad : ℝ) + ((0 : ℚ) : ℝ) * π
    have h : (0 : ℝ) < rad := by
      exact_mod_cast lt_of_le_of_ne (not_lt.mp negative) (Ne.symm vanishes)
    simpa using h
  · change 0 < (rad : ℝ) + pi * π
    have h := (Rat.cast_nonneg (K := ℝ)).mpr least
    push_cast at h
    have hp : (0 : ℝ) < pi := by exact_mod_cast positive
    linarith [mul_lt_mul_of_pos_left below hp]
  · change (rad : ℝ) + pi * π < 0
    have h := (Rat.cast_nonpos (K := ℝ)).mpr most
    push_cast at h
    have hp : (0 : ℝ) < pi := by exact_mod_cast positive
    linarith [mul_lt_mul_of_pos_left above hp]
  · trivial
  · change 0 < (rad : ℝ) + pi * π
    have h := (Rat.cast_nonneg (K := ℝ)).mpr least'
    push_cast at h
    have hp : (pi : ℝ) < 0 := by
      exact_mod_cast lt_of_le_of_ne (not_lt.mp positive) zero
    linarith [mul_lt_mul_of_neg_left above hp]
  · change (rad : ℝ) + pi * π < 0
    have h := (Rat.cast_nonpos (K := ℝ)).mpr most'
    push_cast at h
    have hp : (pi : ℝ) < 0 := by
      exact_mod_cast lt_of_le_of_ne (not_lt.mp positive) zero
    linarith [mul_lt_mul_of_neg_left below hp]
  · trivial

end LLVQM.OpenQASM
