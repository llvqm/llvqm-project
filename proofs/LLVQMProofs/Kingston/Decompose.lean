import LLVQM.Target
import LLVQMProofs.Kingston.Wire

/-! The exact operator of the instructions produced by Kingston.decompose. -/
noncomputable section
namespace LLVQM.OpenQASM.Kingston
open LLVQM.Quantum IR IR.Exact IR.Exact.Kingston Matrix
variable {n : ℕ}

def matrix (d : Scalars ℂ) (n : ℕ) : Inst → Reg n
  | .barrier _ => 1
  | .gate c => denote d n c

def product (d : Scalars ℂ) (n : ℕ) : List Inst → Reg n
  | [] => 1
  | u :: us => product d n us * matrix d n u

theorem product_append (d : Scalars ℂ) (xs ys : List Inst) :
    product d n (xs ++ ys) = product d n ys * product d n xs := by
  induction xs <;> simp_all [product, Matrix.mul_assoc]

theorem product_cx (d : Scalars ℂ) (a b : ℕ) :
    product d n (cx a b) = wire n [a] b x := by
  simp [cx, product, matrix, denote, Exact.gate]

theorem product_ccx (d : Scalars ℂ) (hh : HadamardLaw d.h) (hc : d.phase.Cyclotomic)
    {a b c : Fin n} (hab : a ≠ b) (ha : a ≠ c) (hb : b ≠ c) :
    product d n (ccx a b c) = wire n [a,b] c x := by
  simp only [ccx, product_append, product_cx]
  have h := ccx_wire d hh hc hab ha hb
  simp [single, product, matrix, denote, Exact.gate, Matrix.mul_assoc] at h ⊢
  exact h

theorem product_phase (d : Scalars ℂ) (t : Angle) (a : Fin n) :
    product d n (phase t a) = global d (normalize t) := by
  simp only [phase, product, rotation, matrix, Matrix.one_mul]
  change wire n [] a (turn d (normalize (scaleAngle 2 t))) *
    wire n [] a (rz d (normalize (scaleAngle (-2) t))) = _
  rw [normalize_scaleAngle, normalize_scaleAngle, wire_mul, gphase_rz_p, global_wire]

private theorem pair_fins {a b : ℕ}
    (h : (∀ q ∈ [a,b], q < n) ∧ [a,b].Nodup) :
    ∃ i j : Fin n, a = i.val ∧ b = j.val ∧ i ≠ j := by
  simp at h
  exact ⟨⟨a,h.1.1⟩, ⟨b,h.1.2⟩, rfl, rfl, fun e => h.2 (congrArg Fin.val e)⟩

private theorem triple_fins {a b c : ℕ}
    (h : (∀ q ∈ [a,b,c], q < n) ∧ [a,b,c].Nodup) :
    ∃ i j k : Fin n, a = i.val ∧ b = j.val ∧ c = k.val ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  simp at h
  exact ⟨⟨a,h.1.1⟩, ⟨b,h.1.2.1⟩, ⟨c,h.1.2.2⟩, rfl, rfl, rfl,
    fun e => h.2.1.1 (congrArg Fin.val e), fun e => h.2.1.2 (congrArg Fin.val e),
    fun e => h.2.2 (congrArg Fin.val e)⟩

private theorem global_comm (d : Scalars ℂ) (t : Affine) (M : Reg n) :
    M * global d t = global d t * M := by
  ext i j
  simp [global, phases, diagonal_mul, mul_diagonal, mul_comm]

private theorem on_rows {A B : Mat ℂ} (h : A = B) (M : Matrix Bool (Basis n) ℂ) :
    A * M = B * M := by rw [h]

private theorem quarter (r : ℚ) :
    IR.normalize (Angle.closed 0 r) = piAngle r := by
  by_cases h : r = 0
  · simp [h, Angle.closed, IR.normalize, part, piAngle]
  · simp [h, Angle.closed, IR.normalize, part]

set_option maxHeartbeats 1200000 in
theorem decompose_sound (θ : String → ℝ) (g : Gate) (args : List Angle)
    (qs : List ℕ) (code : List Inst) (valid : (∀ q ∈ qs, q < n) ∧ qs.Nodup)
    (ok : decompose n g args qs = .ok code) :
    product (standard θ) n code = Exact.gate (standard θ) n g (args.map normalize) qs := by
  unfold decompose at ok
  split at ok
  · cases ok
    simp [product, matrix, denote]
  dsimp only at ok
  split at ok
  case h_2 =>
    obtain ⟨a,b,c,rfl,rfl,rfl,hab,ha,hb⟩ := triple_fins valid
    cases ok
    exact product_ccx _ (standard_supports θ .hadamard) (standard_supports θ .cyclotomic) hab ha hb
  case h_3 =>
    obtain ⟨c,a,b,rfl,rfl,rfl,hca,hcb,hab⟩ := triple_fins valid
    cases ok
    rw [product_append, product_append, product_cx,
      product_ccx _ (standard_supports θ .hadamard) (standard_supports θ .cyclotomic)
        hcb hca hab.symm, ← Matrix.mul_assoc]
    exact cswap_wire hab hca hcb
  case h_10 =>
    rename_i t _
    split at ok
    · contradiction
    · rename_i hn
      have h : n ≠ 0 := by simpa using hn
      cases ok
      exact product_phase _ t ⟨0, Nat.pos_of_ne_zero h⟩
  case h_11 =>
    cases ok
    simp [show (Gate.u == .u3) = false by decide, product, matrix, rotation, denote,
      Exact.gate, wire_mul, u]
  case h_12 =>
    rename_i t f l q _
    have hq := valid.1 q (by simp)
    cases ok
    rw [ite_eq_left (show (Gate.u3 == .u3) = true by decide), product_append,
      product_phase _ _ (⟨q,hq⟩ : Fin n)]
    simp [product, matrix, rotation, denote, Exact.gate, wire_mul, u,
      normalize_scaleAngle, normalize_addAngle]
    rw [global_comm, ← global_wire (⟨q,hq⟩ : Fin n), wire_mul]
  case h_13 => contradiction
  all_goals
    obtain ⟨a,b,rfl,rfl,hab⟩ := pair_fins valid
    cases ok
    simp only [product_append, product_cx]
    simp [product, matrix, rotation, single, denote, Exact.gate, quarter,
      show (Gate.crx == .crx) = true by decide, show (Gate.cry == .cry) = true by decide,
      show (Gate.crx == .cry) = false by decide, show (Gate.cry == .crx) = false by decide,
      show (Gate.crz == .crx) = false by decide, show (Gate.crz == .cry) = false by decide]
    apply right_ext
    intro M
    apply rows_ext b
    intro i
    simp only [Matrix.mul_assoc, rows_control hab, rows_one, rows_turn hab, Matrix.mul_smul]
  case h_1 =>
    rename_i t _
    simpa only [Matrix.mul_assoc, Matrix.smul_mul, one_div] using
      on_rows (cp_half_angles (standard θ) t (i a)) (rows b i M)
  case h_4 =>
    simpa only [Matrix.mul_assoc, one_div] using
      on_rows (cy_s_cx (standard θ) (i a)) (rows b i M)
  case h_5 =>
    simpa only [Matrix.mul_assoc, one_div] using
      on_rows (ch_ry (standard θ) (standard_supports θ .cyclotomic) (standard_supports θ .half)
        (standard_hadamardPhase θ) (i a)) (rows b i M)
  case h_6 =>
    rename_i t _
    simpa only [Matrix.mul_assoc, one_div, normalize_scaleAngle] using
      on_rows (crx_half_angles (standard θ) (standard_supports θ .hadamard) (IR.normalize t)
        (i a)) (rows b i M)
  case h_7 =>
    rename_i t _
    simpa only [Matrix.mul_assoc, one_div, normalize_scaleAngle] using
      on_rows (cry_half_angles (standard θ) (standard_supports θ .cyclotomic)
        (standard_supports θ .half) (IR.normalize t) (i a)) (rows b i M)
  case h_8 =>
    rename_i t _
    simpa only [Matrix.mul_assoc, one_div, normalize_scaleAngle] using
      on_rows (crz_half_angles (standard θ) (IR.normalize t) (i a)) (rows b i M)
  case h_9 =>
    rename_i t f l gamma _
    simpa only [Matrix.mul_assoc, Matrix.smul_mul, one_div, normalize_scaleAngle,
      normalize_addAngle] using
      on_rows (cu_abc (standard θ) (standard_supports θ .cyclotomic) (standard_supports θ .half)
        (IR.normalize t) (IR.normalize f) (IR.normalize l) (IR.normalize gamma) (i a)) (rows b i M)

end LLVQM.OpenQASM.Kingston
