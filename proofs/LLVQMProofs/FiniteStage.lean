import LLVQMProofs.Rules
import LLVQM.Numeric

/-! Finite phases are indexed by turns in the selected dyadic subgroup.
    No character on the entire rational vector space is assumed. -/
noncomputable section
namespace LLVQM.IR.FiniteStage
open scoped Real
open Complex

def index (k : ℕ) : Coeff.Index := ⟨2^k, pow_pos (by decide) _⟩

def A (k : ℕ) : StarSubalgebra ℤ ℂ where
  __ := Coeff.stage (index k)
  star_mem' := by
    intro x hx
    exact Coeff.star_mem_stage (index k) hx

variable {k : ℕ}

def embed (k : ℕ) : A k →+* ℂ := (A k).toSubalgebra.val.toRingHom

theorem embed_injective (k : ℕ) : Function.Injective (embed k) :=
  fun _ _ h => Subtype.ext h

theorem den_dvd {t : ℚ} (ok : inStage k t) : t.den ∣ 2^k := by
  simp only [inStage, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  exact ok.1.symm ▸ (pow_dvd_pow 2 ok.2)

def root (k : ℕ) : A k := ⟨Coeff.zeta (index k), Coeff.zeta_mem (index k)⟩

theorem root_primitive (k : ℕ) : IsPrimitiveRoot (root k) (2^k) := by
  refine ⟨Subtype.ext (Coeff.primitive (index k)).pow_eq_one, ?_⟩
  intro n hn
  apply (Coeff.primitive (index k)).dvd_of_pow_eq_one
  exact congrArg (embed k) hn

def half (k : ℕ) : A k := ⟨(2 : ℂ)⁻¹, Coeff.half_mem (index k)⟩

def had (hk : 3 ≤ k) : A k :=
  ⟨↑(Real.sqrt (1/2)), Coeff.stage_le (m := index k) (n := Coeff.eighth)
    (pow_dvd_pow 2 hk) Coeff.hadamard_mem⟩

theorem constants (hk : 3 ≤ k) :
    HadamardLaw (had hk) ∧ 2 * half k = 1 ∧ star (half k) = half k := by
  have h : HadamardLaw ((standard 0).h) := standard_supports 0 .hadamard
  have s : 2 * (standard 0).half = 1 ∧ star (standard 0).half = (standard 0).half :=
    standard_supports 0 .half
  exact ⟨⟨Subtype.ext h.fixed, Subtype.ext h.norm⟩, Subtype.ext s.1, Subtype.ext s.2⟩

def phase (k : ℕ) (t : ℚ) (ok : inStage k t) : A k := by
  refine ⟨exp (2 * π * I * (t : ℂ)), Coeff.root_mem (index k) ?_⟩
  change _ ^ (2^k) = 1
  obtain ⟨m,hm⟩ := den_dvd ok
  rw [hm, pow_mul, (isPrimitiveRoot_exp_rat t).pow_eq_one, one_pow]

theorem phase_embed (θ : String → ℝ) (t : ℚ) (ok : inStage k t) :
    embed k (phase k t ok) = (standardPhase θ).u (piAngle (4*t)) := by
  change exp _ = halfExp _
  rw [piAngle_eval]
  unfold halfExp
  push_cast
  congr 1
  ring

theorem phase_add (a b : ℚ) (ha : inStage k a) (hb : inStage k b)
    (hab : inStage k (a+b)) :
    phase k (a+b) hab = phase k a ha * phase k b hb := by
  apply embed_injective k
  rw [map_mul, phase_embed 0, phase_embed 0, phase_embed 0, ← (standardPhase 0).add,
    mul_add, show ∀ a b, piAngle a + piAngle b = piAngle (a+b) from
      fun a b => by simp [piAngle, Prod.mk_add_mk]]

theorem phase_star (a : ℚ) (ha : inStage k a) (hn : inStage k (-a)) :
    phase k (-a) hn = star (phase k a ha) := by
  apply embed_injective k
  change embed k (phase k (-a) hn) = star (embed k (phase k a ha))
  rw [phase_embed 0, phase_embed 0, ← (standardPhase 0).neg, mul_neg]
  simp [piAngle, Prod.neg_mk]

theorem phase_norm (a : ℚ) (ha : inStage k a) :
    star (phase k a ha) * phase k a ha = 1 := by
  apply embed_injective k
  rw [map_one, map_mul]
  change star (embed k (phase k a ha)) * embed k (phase k a ha) = 1
  rw [phase_embed 0, Phase.norm]

/-- A realization specifies exactly how selected constants and phases
    are interpreted. Involution preservation is a separate obligation. -/
structure Morphism (S R : Type) [CommRing S] [StarRing S] [CommRing R] [StarRing R] where
  map : S →+* R
  adjoint : ∀ x, map (star x) = star (map x)

abbrev Model (k : ℕ) (R : Type) [CommRing R] [StarRing R] := Morphism (A k) R

def complex (k : ℕ) : Model k ℂ := ⟨embed k, fun _ => rfl⟩

variable {R : Type} [CommRing R] [StarRing R]

theorem Model.laws (d : Model k R) (hk : 3 ≤ k) :
    HadamardLaw (d.map (had hk)) ∧ 2 * d.map (half k) = 1 ∧
      star (d.map (half k)) = d.map (half k) := by
  obtain ⟨h,a,b⟩ := constants hk
  refine ⟨⟨by rw [← d.adjoint, h.fixed], ?_⟩, ?_, by rw [← d.adjoint,b]⟩
  · simpa only [map_mul, map_ofNat, map_one] using congrArg d.map h.norm
  · simpa only [map_mul, map_ofNat, map_one] using congrArg d.map a

/-- A registered rewrite can be used in a finite realization if both
    concrete sides lift to the stage. Only the complex interpretation
    needs the unrestricted phase character in Rule.Sound. -/
theorem rule (m : Model k R) {r : Rule} (sound : r.Sound)
    (n : ℕ) (wire : ℕ → ℕ) (angle : String → Angle) (θ : String → ℝ)
    (fit : r.WiresFit n wire)
    (eqs : ∀ e ∈ r.angleEqualities,
      normalize (r.substituteAngle angle e.lhs) = normalize (r.substituteAngle angle e.rhs))
    (l u : Matrix (Quantum.Basis n) (Quantum.Basis n) (A k))
    (hl : (embed k).mapMatrix l = circuit (standard θ) n (r.instantiate wire angle r.lhs))
    (hu : (embed k).mapMatrix u = circuit (standard θ) n (r.instantiate wire angle r.rhs)) :
    m.map.mapMatrix l = m.map.mapMatrix u := by
  have eq := sound ℂ (standard θ) n wire angle fit (fun f _ => standard_supports θ f) eqs
  have h : l = u := by
    apply Matrix.ext
    intro i j
    apply embed_injective k
    exact congrArg (fun a : Matrix (Quantum.Basis n) (Quantum.Basis n) ℂ => a i j)
      (hl.trans (eq.trans hu.symm))
  rw [h]

end LLVQM.IR.FiniteStage
