import LLVQMProofs.PhaseFamily
import LLVQMProofs.FieldImports

/-! A genuine specialization of the concrete subring, including relations
    between its generators. No rational character on the target is used. -/
noncomputable section
namespace LLVQM.IR.FiniteStage
open Polynomial

section Specialization
variable {k : ℕ} {K : Type} [Field K]

/-- Clear only powers of two. Both evaluations use the same numerator. -/
private def Related (k : ℕ) (w : K) (x : ℂ) (y : K) : Prop :=
  ∃ (a : ℤ[X]) (n : ℕ), 2^n * x = aeval (Coeff.zeta (index k)) a ∧
    2^n * y = aeval w a

variable {w : K} {x x' : ℂ} {y y' : K}

private theorem Related.add (hx : Related k w x y) (hx' : Related k w x' y') :
    Related k w (x+x') (y+y') := by
  obtain ⟨a,m,h₁,h₂⟩ := hx
  obtain ⟨b,n,h₃,h₄⟩ := hx'
  refine ⟨2^n*a+2^m*b, m+n, ?_, ?_⟩ <;>
    simp only [map_add, map_mul, map_pow, map_ofNat, ← h₁, ← h₂, ← h₃, ← h₄, pow_add] <;> ring

private theorem Related.mul (hx : Related k w x y) (hx' : Related k w x' y') :
    Related k w (x*x') (y*y') := by
  obtain ⟨a,m,h₁,h₂⟩ := hx
  obtain ⟨b,n,h₃,h₄⟩ := hx'
  refine ⟨a*b, m+n, ?_, ?_⟩ <;>
    simp only [map_mul, ← h₁, ← h₂, ← h₃, ← h₄, pow_add] <;> ring

private theorem Related.unique (hw : IsPrimitiveRoot w (2^k)) (two : (2:K) ≠ 0)
    (hx : Related k w x y) (hx' : Related k w x y') : y = y' := by
  obtain ⟨a,m,h₁,h₂⟩ := hx
  obtain ⟨b,n,h₃,h₄⟩ := hx'
  have h : aeval (Coeff.zeta (index k)) (2^n*a-2^m*b) = 0 := by
    rw [map_sub, map_mul, map_mul, ← h₁, ← h₃, map_pow, map_pow, map_ofNat]
    ring
  have z := Coeff.primitive (index k)
  have dvd := minpoly.isIntegrallyClosed_dvd (z.isIntegral (index k).property) h
  rw [← cyclotomic_eq_minpoly z (index k).property] at dvd
  have hz : aeval w (cyclotomic (index k).val ℤ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hw.isRoot_cyclotomic (index k).property
  obtain ⟨q,hq⟩ := dvd
  have he := congrArg (aeval w) hq
  rw [map_sub, map_mul, map_mul, ← h₂, ← h₄, map_pow, map_pow, map_ofNat,
    map_mul, hz, zero_mul] at he
  apply mul_left_cancel₀ (pow_ne_zero (m+n) two)
  rw [pow_add]
  linear_combination he

private theorem related_root (k : ℕ) (w : K) : Related k w (Coeff.zeta (index k)) w :=
  ⟨X, 0, by simp, by simp⟩

private theorem related_half (k : ℕ) (two : (2:K) ≠ 0) (w : K) :
    Related k w 2⁻¹ 2⁻¹ :=
  ⟨1, 1, by norm_num, by simp [two]⟩

private theorem total (w : K) (two : (2:K) ≠ 0) (u : A k) :
    ∃ v, Related k w u.val v := by
  refine Algebra.adjoin_induction (R := ℤ) (s := {(2:ℂ)⁻¹, Coeff.zeta (index k)})
    (p := fun x _ => ∃ v, Related k w x v) ?_ ?_ ?_ ?_ u.property
  · intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact ⟨_, related_half k two w⟩
    · exact ⟨_, related_root k w⟩
  · intro r
    exact ⟨r, r, 0, by simp, by simp⟩
  · rintro _ _ _ _ ⟨v,h⟩ ⟨v',h'⟩
    exact ⟨_, h.add h'⟩
  · rintro _ _ _ _ ⟨v,h⟩ ⟨v',h'⟩
    exact ⟨_, h.mul h'⟩

def specialize (hw : IsPrimitiveRoot w (2^k)) (two : (2:K) ≠ 0) : A k →+* K where
  toFun x := (total w two x).choose
  map_zero' := (total w two 0).choose_spec.unique hw two ⟨0,0,by simp,by simp⟩
  map_one' := (total w two 1).choose_spec.unique hw two ⟨1,0,by simp,by simp⟩
  map_add' a b := (total w two (a+b)).choose_spec.unique hw two
    ((total w two a).choose_spec.add (total w two b).choose_spec)
  map_mul' a b := (total w two (a*b)).choose_spec.unique hw two
    ((total w two a).choose_spec.mul (total w two b).choose_spec)

theorem specialize_root (hw : IsPrimitiveRoot w (2^k)) (two : (2:K) ≠ 0) :
    specialize hw two (root k) = w :=
  (total w two (root k)).choose_spec.unique hw two (related_root k w)

theorem specialize_half (hw : IsPrimitiveRoot w (2^k)) (two : (2:K) ≠ 0) :
    specialize hw two (half k) = 2⁻¹ :=
  (total w two (half k)).choose_spec.unique hw two (related_half k two w)

theorem specialize_star [StarRing K] (hw : IsPrimitiveRoot w (2^k))
    (two : (2:K) ≠ 0) (norm : star w * w = 1) (x : A k) :
    specialize hw two (star x) = star (specialize hw two x) := by
  let f := specialize hw two
  have rt : f (root k) = w := specialize_root hw two
  have fixed : f (star (root k)) = star (f (root k)) := by
    have unit : star (root k) * root k = 1 := by
      apply embed_injective k
      rw [map_mul, map_one]
      change star (Coeff.zeta (index k)) * Coeff.zeta (index k) = 1
      rw [← standard_zeta 0, Phase.norm]
    apply mul_right_cancel₀ (show f (root k) ≠ 0 from rt.symm ▸
      (right_ne_zero_of_mul_eq_one norm))
    rw [← map_mul, unit, map_one, rt, norm]
  have self : f (star (half k)) = star (f (half k)) := by
    have h : star (half k) = half k := Subtype.ext (by change star ((2:ℂ)⁻¹) = _; simp [half])
    rw [h, show f (half k) = _ from specialize_half hw two, star_inv₀, star_ofNat]
  refine Algebra.adjoin_induction (R := ℤ) (s := {(2:ℂ)⁻¹, Coeff.zeta (index k)})
    (p := fun a ha => f (star (⟨a,ha⟩ : A k)) = star (f ⟨a,ha⟩)) ?_ ?_ ?_ ?_ x.property
  · intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact self
    · exact fixed
  · intro r
    change f (star (r : A k)) = star (f r)
    simp
  · intro a b ha hb h₁ h₂
    change f (star ((⟨a,ha⟩ : A k) + ⟨b,hb⟩)) = star (f (⟨a,ha⟩ + ⟨b,hb⟩))
    rw [star_add,map_add,map_add,star_add,h₁,h₂]
  · intro a b ha hb h₁ h₂
    change f (star ((⟨a,ha⟩ : A k) * ⟨b,hb⟩)) = star (f (⟨a,ha⟩ * ⟨b,hb⟩))
    rw [star_mul,map_mul,map_mul,star_mul,h₁,h₂]

end Specialization

namespace F49
open PhaseFamily

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (∀ a : ZMod 7, a^2 ≠ -1 + 0*a) := ⟨by decide⟩

abbrev K := QuadraticAlgebra (ZMod 7) (-1) 0

theorem field : IsField K := Field.toIsField K
theorem size : Nat.card K = 49 := by
  rw [Nat.card_congr (QuadraticAlgebra.equivProd (-1 : ZMod 7) 0),
    Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]

def i : K := ⟨0,1⟩
def w : K := 2 * (1 + i)

theorem frobenius (x : K) : star x = x^7 := by
  let : CharP K 7 := charP_of_injective_ringHom (algebraMap (ZMod 7) K).injective 7
  obtain ⟨a,b⟩ := x
  have h : (⟨a,b⟩ : K) = algebraMap (ZMod 7) K a + algebraMap (ZMod 7) K b * i := by
    ext <;> simp [i]
  rw [h, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card,
    show i^7 = -i by decide]
  ext <;> simp [i]

theorem primitive : IsPrimitiveRoot w 8 := by
  refine IsPrimitiveRoot.mk_of_lt w (by decide) (by decide) ?_
  intro j hj lt
  interval_cases j <;> decide

theorem norm : star w * w = 1 := by decide

theorem no_sixteenth (x : K) (u : star x * x = 1) : ¬ IsPrimitiveRoot x 16 := by
  rw [frobenius, ← pow_succ] at u
  intro p
  exact (by decide : ¬16 ∣ 8) (p.dvd_of_pow_eq_one 8 u)

def model : Model 3 K :=
  ⟨specialize (k:=3) primitive (by decide), specialize_star primitive (by decide) norm⟩

theorem images : model.map ζ = w ∧ model.map η = 2 ∧ model.map (ζ^2) = i ∧
    model.map (half 3) = 4 := by
  have r : model.map ζ = w := specialize_root (k:=3) primitive (by decide)
  have a : 2*η = ζ+star ζ := by
    apply embed_injective 3
    rw [map_mul, map_ofNat, map_add]
    change (2:ℂ) * ↑(Real.sqrt (1/2)) =
      Coeff.zeta Coeff.eighth + star (Coeff.zeta Coeff.eighth)
    rw [← Coeff.hadamard_coeff]
    ring
  have z := congrArg model.map a
  rw [map_mul, map_ofNat, map_add, model.adjoint, r] at z
  refine ⟨r, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (by decide : (2:K) ≠ 0)
    rw [z]; decide
  · rw [map_pow, r]; decide
  · rw [show model.map (half 3) = _ from specialize_half (k:=3) primitive (by decide)]
    apply mul_left_cancel₀ (by decide : (2:K) ≠ 0)
    rw [mul_inv_cancel₀ (by decide : (2:K) ≠ 0)]
    decide

/-- The identity involution on the same underlying field is incompatible
    with the chosen images. -/
theorem reject_trivial : ¬ (∀ x, model.map (star x) = model.map x) := by
  intro h
  have bad := h ζ
  rw [model.adjoint, images.1] at bad
  exact (by decide : star w ≠ w) bad

end F49

end LLVQM.IR.FiniteStage
