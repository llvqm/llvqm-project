import LLVQM.Target
import LLVQMProofs.Period
import LLVQMProofs.Agreement

noncomputable section
namespace LLVQM.OpenQASM.Kingston
open IR
open scoped Real
abbrev Env := List (String × (ℚ × ℚ))

def value (x : ℚ × ℚ) : ℝ := x.1 + (x.2 : ℝ) * π

def assignment (env : Env) (s : String) : ℝ := value ((env.lookup s).getD (0,0))

theorem closed_eval (θ : String → ℝ) (r k : ℚ) :
    angleValue θ (IR.normalize (Angle.closed r k)) = value (r,k) := by
  rw [normalize_eval]
  by_cases hk : k = 0
  · simp [Angle.closed, hk, values, value]
  by_cases hr : r = 0 <;> simp [Angle.closed, hk, hr, values, value]

theorem coefficients_eval (env : Env) (a : Angle) (x : ℚ × ℚ)
    (h : coefficients env a = .ok x) :
    angleValue (assignment env) (IR.normalize a) = value x := by
  rw [normalize_eval]
  unfold coefficients at h
  dsimp only at h
  have zero : value (0,0) = 0 := by simp [value]
  rw [← zero_add (List.sum _), ← zero]
  generalize ((0,0) : ℚ × ℚ) = start at h ⊢
  induction a generalizing start with
  | nil =>
    simp only [List.forIn_nil, pure_bind, Prod.mk.eta] at h
    cases h
    simp
  | cons p ps ih =>
    rw [List.forIn_cons] at h
    simp only [List.map_cons, List.sum_cons]
    split at h
    · rename_i hs
      simp only [pure_bind] at h
      rw [← ih _ h]
      simp [hs, values, value]
      ring
    · rename_i hs
      simp only [pure_bind] at h
      rw [← ih _ h]
      simp [hs, value]
      ring
    · rename_i he hp
      split at h
      · rename_i r k lookup
        simp only [pure_bind] at h
        rw [← ih _ h]
        simp [show p.symbol ≠ "pi" from hp, show p.symbol ≠ "" from he, values,
          assignment, lookup, value]
        ring
      · contradiction


private theorem args_eval (env : Env) (as : List Angle) (xs : List (ℚ × ℚ))
    (h : as.mapM (coefficients env) = .ok xs) :
    as.map (fun a => angleValue (assignment env) (IR.normalize a)) = xs.map value := by
  induction as generalizing xs with
  | nil => cases h; rfl
  | cons a as ih =>
    rw [List.mapM_cons] at h
    cases ha : coefficients env a with
    | error e => rw [ha] at h; contradiction
    | ok x =>
      cases hs : as.mapM (coefficients env) with
      | error e => rw [ha, hs] at h; contradiction
      | ok rest =>
        rw [ha, hs] at h
        cases h
        rw [List.map_cons, List.map_cons, coefficients_eval env a x ha, ih _ hs]

/-- Bind and reduce every angle, retaining the entire unitary including phase. -/
theorem reduce_sound (n : ℕ) (env : Env) (c : Call) (xs : List (ℚ × ℚ))
    (h : c.args.mapM (coefficients env) = .ok xs) (θ : String → ℝ) :
    Exact.gate (standard θ) n c.gate ((reduce c.gate xs).map IR.normalize) c.wires =
      Exact.denote (standard (assignment env)) n c := by
  rw [Exact.gate_eval_complex, Exact.call_eval_complex, args_eval env _ _ h]
  let rs : List (ℝ × ℚ) := xs.map fun p => (↑p.1, p.2)
  have angles : ((reduce c.gate xs).map IR.normalize).map (angleValue θ) =
      rs.mapIdx (fun i x => x.1 + (reducePi c.gate i x.2 : ℝ) * π) := by
    apply List.ext_getElem
    · simp [rs, reduce]
    · intro i hi hj
      simp [rs, reduce, closed_eval, value]
  rw [angles, gate_reducePi]
  simp only [rs, List.map_map, Function.comp_def]
  rfl

end LLVQM.OpenQASM.Kingston
