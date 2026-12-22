import LLVQM.PhaseFamily
import LLVQMProofs.FiniteStage
import LLVQMProofs.Optimization
import LLVQMProofs.Verify

noncomputable section
namespace LLVQM

/-- This certificate compares the entire compiled graph, including the
    return slots and all classical edges, with the producer's specification.
    It holds for every payload and result interface and for any interpretation. -/
theorem QJIT.EntryV1.compile_spec {m : ℕ} (e : QJIT.EntryV1 m) (cfg : Config)
    (ref : Unit → Array Block) (declared : e.reference = some ref)
    (p : Checked) (ok : e.compile cfg = .ok p) :
    p.flow = e.specification cfg (ref ()) ∧ p.flow.width = m := by
  unfold compile at ok
  obtain ⟨⟨q,sites⟩,hq,hp⟩ := Target.Exact.bind_ok ok
  cases hp
  unfold compileWithSites at hq
  obtain ⟨_,_,h⟩ := Target.Exact.bind_ok hq
  obtain ⟨⟨z,src⟩,_,h⟩ := Target.Exact.bind_ok h
  dsimp only at h
  split at h
  case isFalse => contradiction
  split at h
  case isFalse => contradiction
  rename_i width
  split at h
  case isFalse => contradiction
  rename_i shape
  simp only [conforms, declared, decide_eq_true_eq] at shape
  split at h
  · split at h
    · cases h
      exact ⟨shape, of_decide_eq_true (by simpa using width)⟩
    · contradiction
  · cases h
    exact ⟨shape, by simpa using width⟩

namespace QJIT.FamilyV1

universe u v w
variable {sig : Signature.{u,v,w}}

/-- The declaration belongs to the producer, so callers need no entry override. -/
theorem measured_spec (e : FamilyV1 sig) (r : Request sig) (cfg : Config)
    (ref : Unit → Array Block) (declared : e.reference r = some ref)
    (p : Checked) (ok : (e.measured r).compile cfg = .ok p) :
    p.flow = (e.measured r).specification cfg (ref ()) ∧
      p.flow.width = sig.width r.T r.n r.args :=
  EntryV1.compile_spec (e.measured r) cfg ref declared p ok

theorem coherent_spec (e : FamilyV1 sig) (r : Request sig) (cfg : Config)
    (ref : Unit → Array Block) (declared : e.coherentReference r = some ref)
    (p : Checked) (ok : (e.coherent r).compile cfg = .ok p) :
    p.flow = (e.coherent r).specification cfg (ref ()) ∧ p.flow.width = 0 :=
  EntryV1.compile_spec (e.coherent r) cfg ref declared p ok

end QJIT.FamilyV1

namespace PhaseFamily
open IR IR.FiniteStage Matrix Quantum

abbrev Z := FiniteStage.A 3
def ζ : Z := root 3
def η : Z := had (k := 3) (by decide)

theorem t_phase (θ : String → ℝ) :
    (standardPhase θ).u (piAngle (1/4) + piAngle (1/4)) = embed 3 ζ := by
  have h := standard_zeta θ Coeff.eighth
  rw [show (4 / Coeff.eighth.val : ℚ) = 1/2 by change (4 / (8:ℕ) : ℚ) = 1/2; norm_num] at h
  rw [show piAngle (1/4) + piAngle (1/4) = piAngle (1/2) by norm_num [piAngle, Prod.mk_add_mk]]
  exact h

theorem fourth : ζ ^ 4 = -1 := by
  apply embed_injective 3
  rw [map_pow, map_neg, map_one, ← t_phase 0]
  let a := piAngle (1/4) + piAngle (1/4)
  have h : a+a = piAngle 1 := by norm_num [a, piAngle, Prod.mk_add_mk]
  rw [show (4:ℕ) = 2 + 2 from rfl, pow_add, pow_two, ← (standardPhase 0).add, h]
  exact IR.Exact.i_sq (standard 0) (standard_cyclotomic 0)

theorem ζ_norm : star ζ * ζ = 1 := by
  apply embed_injective 3
  rw [map_mul, map_one]
  change star (embed 3 ζ) * embed 3 ζ = 1
  rw [← t_phase 0, Phase.norm]

theorem ηζ : η * (1 + ζ * ζ) = ζ := by
  have h : 2 * η = ζ + star ζ := by
    apply embed_injective 3
    rw [map_mul, map_ofNat, map_add]
    change (2:ℂ) * ↑(Real.sqrt (1/2)) =
      Coeff.zeta Coeff.eighth + star (Coeff.zeta Coeff.eighth)
    rw [← Coeff.hadamard_coeff]
    ring
  have inv : star ζ = -(ζ^3) := by
    linear_combination (star ζ) * fourth - ζ^3 * ζ_norm
  have h2 : 2 * half 3 = 1 := (constants (k:=3) (by decide)).2.1
  have eq : 2 * (η * (1 + ζ * ζ) - ζ) = 0 := by
    rw [mul_sub, ← mul_assoc, h, inv]
    linear_combination -ζ * fourth
  calc
    η * (1 + ζ * ζ) = ζ + half 3 * (2 * (η * (1 + ζ * ζ) - ζ)) := by
      rw [← mul_assoc, mul_comm (half 3) 2, h2, one_mul, add_sub_cancel]
    _ = ζ := by rw [eq, mul_zero, add_zero]

variable {R : Type} [CommRing R]

def Tmat (z : R) : IR.Exact.Mat R := diagonal (fun b => if b then z else 1)

theorem T_square (z : R) : Tmat z * Tmat z = Tmat (z*z) := by
  rw [Tmat, diagonal_mul_diagonal]
  congr 1
  funext b
  cases b <;> simp

set_option maxHeartbeats 800000 in
theorem one_wire (h z : R) (norm : 2*h*h = 1) (rel : h*(1+z*z) = z)
    (four : z^4 = -1) :
    (IR.Exact.h h * (Tmat z * Tmat z)) ^ 3 = z • (1 : IR.Exact.Mat R) := by
  rw [T_square]
  have aux (u : R) (sq : u*u = -1) :
      (IR.Exact.h h * Tmat u)^3 = (h*(1+u)) • (1 : IR.Exact.Mat R) := by
    ext i j
    cases i <;> cases j <;>
      simp [IR.Exact.h, IR.Exact.twoByTwo, Tmat, pow_succ, Matrix.mul_apply] <;> grind
  rw [aux _ (by linear_combination four), rel]

theorem stage_one_wire :
    (IR.Exact.h η * (Tmat ζ * Tmat ζ)) ^ 3 = ζ • (1 : IR.Exact.Mat Z) :=
  one_wire η ζ (constants (k:=3) (by decide)).1.norm ηζ fourth

abbrev Operator (R : Type) (n : ℕ) := Matrix (Basis n) (Basis n) R

theorem scalar_wire {n i : ℕ} (hi : i < n) (z : R) :
    IR.Exact.wire n [] i (z • (1 : IR.Exact.Mat R)) = z • (1 : Operator R n) := by
  have step (v : IR.Exact.Mat R) :
      IR.Exact.wire n [] i (z • v) = z • IR.Exact.wire n [] i v := by
    unfold IR.Exact.wire
    simp only [hi, ↓reduceDIte, List.all_nil, ↓reduceIte]
    apply Matrix.ext
    intro a b
    simp only [submatrix_apply, blockDiagonal_apply, Matrix.smul_apply]
    split <;> simp
  rw [step, IR.Exact.wire_one]

def onWire (n : ℕ) (h z : R) (i : ℕ) :=
  IR.Exact.wire n [] i ((IR.Exact.h h * (Tmat z * Tmat z)) ^ 3)

def tensor (n : ℕ) (h z : R) (m : ℕ) : Operator R n :=
  (List.range m).foldl (fun a i => onWire n h z i * a) 1

/-- Tensor induction on the number of visited wires, including the
    empty product. R need not admit arbitrary roots. -/
theorem tensor_power (h z : R)
    (one : (IR.Exact.h h * (Tmat z * Tmat z)) ^ 3 = z • (1 : IR.Exact.Mat R))
    (n m : ℕ) (size : m ≤ n) :
    tensor n h z m = z^m • (1 : Operator R n) := by
  induction m with
  | zero => simp [tensor]
  | succ m ih =>
    unfold tensor at *
    rw [List.range_succ, List.foldl_append, ih (Nat.le_of_succ_le size)]
    simp only [List.foldl_cons, List.foldl_nil, onWire, one, scalar_wire size,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_succ']

theorem stage_family (n : ℕ) :
    tensor n η ζ n = ζ^n • (1 : Operator Z n) :=
  tensor_power η ζ stage_one_wire n n le_rfl

theorem special_sizes : ζ ^ 1 = ζ ∧ ζ ^ 4 = -1 ∧ ζ ^ 8 = 1 :=
  ⟨pow_one _, fourth, (root_primitive 3).pow_eq_one⟩

theorem complex_wire (θ : String → ℝ) :
    (IR.Exact.h (standard θ).h * (Tmat (embed 3 ζ) * Tmat (embed 3 ζ))) ^ 3 =
      embed 3 ζ • (1 : IR.Exact.Mat ℂ) := by
  apply one_wire
  · exact (show HadamardLaw (standard θ).h from standard_supports θ .hadamard).norm
  · change embed 3 η * (1 + embed 3 ζ * embed 3 ζ) = _
    rw [← map_mul, ← map_one (embed 3), ← map_add, ← map_mul, ηζ]
  · rw [← map_pow, fourth, map_neg, map_one]

theorem layer_step (θ : String → ℝ) (ps : List String) {n i : ℕ} (hi : i < n)
    (s : Dynamic.Segments ℂ n) :
    (layer i).foldl (Dynamic.segment (standard θ) ps) s =
      (embed 3 ζ • s.1, s.2) := by
  have turn : IR.Exact.turn (standard θ) (piAngle (1/4)) = Tmat (embed 3 ζ) := by
    unfold IR.Exact.turn IR.Exact.phases Tmat
    congr 1
    funext b
    cases b
    · exact (standardPhase θ).zero
    · exact t_phase θ
  have tStep (v : Dynamic.Segments ℂ n) :
      Dynamic.segment (standard θ) ps v ⟨"t",[i],[],0⟩ =
        (IR.Exact.wire n [] i (Tmat (embed 3 ζ)) * v.1, v.2) := by
    rw [← turn]; rfl
  have hStep (v : Dynamic.Segments ℂ n) :
      Dynamic.segment (standard θ) ps v ⟨"h",[i],[],0⟩ =
        (IR.Exact.wire n [] i (IR.Exact.h (standard θ).h) * v.1, v.2) := by rfl
  rw [show embed 3 ζ • s.1 = IR.Exact.wire n [] i
      ((IR.Exact.h (standard θ).h * (Tmat (embed 3 ζ) * Tmat (embed 3 ζ)))^3) * s.1
      by rw [complex_wire, scalar_wire hi, Matrix.smul_mul, Matrix.one_mul]]
  simp only [layer, triple, List.foldl_append, List.foldl_cons, List.foldl_nil,
    tStep, hStep, pow_succ, pow_zero, Matrix.one_mul, ← IR.Exact.wire_mul, Matrix.mul_assoc]

theorem gates_step (θ : String → ℝ) (ps : List String) {n : ℕ}
    (s : Dynamic.Segments ℂ n) (m : ℕ) (size : m ≤ n) :
    (gates m).foldl (Dynamic.segment (standard θ) ps) s =
      ((embed 3 ζ)^m • s.1, s.2) := by
  induction m with
  | zero => simp [gates]
  | succ m ih =>
    unfold gates at *
    rw [List.range_succ, List.flatMap_append, List.foldl_append, ih (Nat.le_of_succ_le size)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, layer_step θ ps size,
      smul_smul, pow_succ']

theorem specialization (n : ℕ) (bits : Vector Bool n) (cfg : Config)
    (p : Checked) (ok : (measured n bits).compile cfg = .ok p)
    (θ : String → ℝ) :
    p.flow.qubits = n ∧ p.flow.width = n ∧
    p.flow.registers = cfg.registers.getD [⟨"out",n⟩] ∧
    p.flow.coefficients = cfg.coefficients ∧
    ∃ body : List Op,
      p.flow.blocks = #[{
        ops := preparation bits ++ body ++ measurements n
        output := (List.range n).map Int.ofNat }] ∧
      ∀ s : Dynamic.Segments ℂ n,
        body.foldl (Dynamic.segment (standard θ) p.flow.params) s =
          ((embed 3 ζ)^n • s.1, s.2) := by
  obtain ⟨flow,width⟩ := generator.measured_spec (request n bits) cfg
    (fun _ => #[{
      ops := preparation bits ++ gates n ++ measurements n
      output := (List.range n).map Int.ofNat }]) rfl p ok
  refine ⟨?_, width, ?_, ?_, gates n, ?_, fun s => gates_step θ p.flow.params s n le_rfl⟩ <;>
    rw [flow] <;> rfl

theorem coherent_specialization (n : ℕ) (cfg : Config) (p : Checked)
    (ok : (coherent n).compile cfg = .ok p) (θ : String → ℝ) :
    p.flow.qubits = n ∧ p.flow.width = 0 ∧
      ∃ ops, p.flow.blocks = #[{ops := ops}] ∧
        (ops.foldl (Dynamic.segment (n:=n) (standard θ) p.flow.params) (1,[])).1 =
          (embed 3 ζ)^n • (1 : Operator ℂ n) := by
  obtain ⟨flow,width⟩ := generator.coherent_spec (request n (Vector.replicate n false)) cfg
    (fun _ => #[{ops := preparation (Vector.replicate n false) ++ gates n}]) rfl p ok
  have empty : preparation (Vector.replicate n false) = [] := by
    simp [preparation, Vector.get]
  simp only [empty, List.nil_append] at flow
  refine ⟨?_,width,gates n,?_,?_⟩
  · rw [flow]; rfl
  · rw [flow]; rfl
  · rw [gates_step θ p.flow.params _ n le_rfl]

end PhaseFamily
end LLVQM
