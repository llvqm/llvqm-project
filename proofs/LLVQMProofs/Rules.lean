-- Exact rule schema and operator lemmas adapted from LLVQM (Apache-2.0).
import LLVQM.IR.Rules
import LLVQMProofs.Controlled
import LLVQMProofs.Semantics

noncomputable section
namespace LLVQM.IR.Rule

/-- Equality of the full operator for every placement, exact substitution and
    coefficient model meeting the rule conditions. -/
def Sound (r : Rule) : Prop :=
  ∀ (R : Type) [CommRing R] [StarRing R] (d : Scalars R)
    (width : Nat) (wire : Nat → Nat) (angle : String → Angle),
    let lhs := r.instantiate wire angle r.lhs
    let rhs := r.instantiate wire angle r.rhs
    r.WiresFit width wire →
    (∀ f ∈ r.requires ++ (lhs ++ rhs).flatMap Call.needs, d.supports f) →
    (∀ e ∈ r.angleEqualities,
      normalize (r.substituteAngle angle e.lhs) = normalize (r.substituteAngle angle e.rhs)) →
    circuit d width lhs = circuit d width rhs

structure Certified where
  candidate : Checked
  preservesOperator : candidate.rule.Sound

def cancelX : Rule where
  name := "cancel-x"
  wires := ["q"]
  lhs := [⟨.x, [], [0]⟩, ⟨.x, [], [0]⟩]
  rhs := []

open Matrix LLVQM.Quantum

variable {R : Type} [CommRing R] [StarRing R]

omit [StarRing R] in
private theorem x_mul_x : (Exact.x : Exact.Mat R) * Exact.x = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [Exact.x, Exact.twoByTwo, Matrix.mul_apply]

omit [StarRing R] in
theorem wire_x_mul_x (n : Nat) (controls : List Nat) (q : Nat) :
    Exact.wire n controls q (Exact.x : Exact.Mat R) * Exact.wire n controls q Exact.x = 1 := by
  unfold Exact.wire
  split
  · rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
    rw [Matrix.submatrix_equiv_eq_one_iff, ← Matrix.blockDiagonal_one]
    congr 1
    funext rest
    dsimp
    split
    · exact x_mul_x
    · simp
  · simp

theorem cancelX_sound : cancelX.Sound := by
  intro R _ _ d width wire angle
  dsimp only
  intro _ _ _
  let call : Call := ⟨.x, [], [wire 0]⟩
  change circuit d width [call, call] = circuit d width []
  simp only [circuit, one_mul]
  exact wire_x_mul_x width [] (wire 0)

def certifiedCancelX : Certified :=
  ⟨⟨cancelX, by decide⟩, cancelX_sound⟩

private theorem rz_mul (d : Scalars R) (a b : Affine) :
    Exact.rz d b * Exact.rz d a = Exact.rz d (a + b) := by
  unfold Exact.rz Exact.phases Exact.spin
  rw [diagonal_mul_diagonal]
  congr 1
  funext bit
  rw [← d.phase.add]
  congr 1
  cases bit <;> simp [add_comm]

private theorem wire_rz_mul (d : Scalars R) (width wire : Nat) (a b : Affine) :
    Exact.wire width [] wire (Exact.rz d b) * Exact.wire width [] wire (Exact.rz d a) =
      Exact.wire width [] wire (Exact.rz d (a + b)) := by
  unfold Exact.wire
  split
  · rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
    simp only [List.all_nil, ite_true, rz_mul]
  · simp

theorem RzPair.preservesOperator (d : Scalars R) (width : Nat) (p : RzPair) :
    circuit d width p.calls = circuit d width [p.replacement] := by
  simp only [RzPair.calls, RzPair.replacement, circuit, one_mul]
  change Exact.wire width [] p.wire (Exact.rz d (normalize p.second)) *
      Exact.wire width [] p.wire (Exact.rz d (normalize p.first)) =
    Exact.wire width [] p.wire (Exact.rz d (normalize (p.first ++ p.second)))
  rw [wire_rz_mul]
  simp [normalize, List.map_append, List.sum_append]

private theorem scale_angle_one (a : Angle) :
    a.map (fun term => { term with factor := 1 * term.factor }) = a := by
  induction a with
  | nil => rfl
  | cons piece rest ih => rw [List.map_cons, ih, one_mul]

theorem mergeRz_sound : mergeRz.Sound := by
  intro R _ _ d width wire angle
  dsimp only
  intro _ _ _
  simpa [mergeRz, instantiate, substituteAngle, scale_angle_one, RzPair.calls, RzPair.replacement]
    using (RzPair.preservesOperator d width ⟨wire 0, angle "a", angle "b"⟩)

def certifiedMergeRz : Certified := ⟨⟨mergeRz, by decide⟩, mergeRz_sound⟩

theorem circuit_append (d : Scalars R) (width : Nat) (xs ys : List Call) :
    circuit d width (xs ++ ys) = circuit d width ys * circuit d width xs := by
  induction xs with
  | nil => simp [circuit]
  | cons x xs ih => simp [circuit, ih, mul_assoc]

theorem collectedRz (d : Scalars R) (width q : Nat) (a b : Angle) :
    circuit d width (RzPair.mk q a b).calls =
      circuit d width [⟨.rz, [OpenQASM.addAngle a b], [q]⟩] := by
  simp only [RzPair.calls, circuit, one_mul]
  change Exact.wire width [] q (Exact.rz d (normalize b)) *
      Exact.wire width [] q (Exact.rz d (normalize a)) =
    Exact.wire width [] q (Exact.rz d (normalize (OpenQASM.addAngle a b)))
  rw [wire_rz_mul, normalize_addAngle]

end LLVQM.IR.Rule
