import LLVQMProofs.FiniteField
import LLVQMProofs.Map

/-! Gates need only lift their actual coefficients. The target receives
    no extension of the character to arbitrary angles. -/
noncomputable section
namespace LLVQM.IR.FiniteStage
open Matrix Quantum PhaseFamily

variable {k n : ℕ} {R S α : Type} [CommRing R] [StarRing R] [CommRing S] [StarRing S]
  [DecidableEq α] [Fintype α]

def Morphism.comp (g : Morphism R S) (f : Model k R) : Model k S :=
  ⟨g.map.comp f.map, fun x => by simp only [RingHom.comp_apply, f.adjoint, g.adjoint]⟩

theorem map_adjoint (m : Morphism R S) (U : Matrix α α R) :
    m.map.mapMatrix (Uᴴ) = (m.map.mapMatrix U)ᴴ := by
  ext i j
  exact m.adjoint (U j i)

omit [StarRing R] [StarRing S] in
theorem map_scalar (f : R →+* S) (z : R) (U : Matrix α α R) :
    f.mapMatrix (z • U) = f z • f.mapMatrix U := by
  ext i j
  exact map_mul f z (U i j)

theorem embed_matrix_injective (k : ℕ) :
    Function.Injective ((embed k).mapMatrix (m:=α)) := by
  intro U V h
  apply Matrix.ext
  intro i j
  exact embed_injective k (congrArg (fun M : Matrix α α ℂ => M i j) h)

def Admits (k : ℕ) (U : Matrix α α ℂ) : Prop :=
  ∃ V : Matrix α α (A k), (embed k).mapMatrix V = U

theorem entries (U : Matrix α α ℂ) :
    Admits k U ↔ ∀ i j, U i j ∈ A k := by
  constructor
  · rintro ⟨V,rfl⟩ i j
    exact (V i j).property
  · intro h
    exact ⟨Matrix.of fun i j => ⟨U i j, h i j⟩, rfl⟩

/-- An operator is admitted when each entry lies in the chosen stage.
    No arbitrary target value is assigned to inadmissible operators. -/
def Admits.lift {U : Matrix α α ℂ} (h : Admits k U) : Matrix α α (A k) := h.choose

theorem Admits.faithful {U : Matrix α α ℂ} (h : Admits k U) :
    (embed k).mapMatrix h.lift = U := h.choose_spec

theorem Admits.one (k : ℕ) : Admits k (1 : Matrix α α ℂ) := ⟨1,map_one _⟩

theorem Admits.mul {U V : Matrix α α ℂ} (h : Admits k U) (g : Admits k V) :
    Admits k (U*V) :=
  ⟨h.lift * g.lift, by rw [map_mul, h.faithful, g.faithful]⟩

theorem Admits.adjoint {U : Matrix α α ℂ} (h : Admits k U) : Admits k Uᴴ :=
  ⟨h.liftᴴ, by rw [show embed k = (complex k).map from rfl, map_adjoint]; exact congrArg _ h.faithful⟩

theorem Admits.lift_mul {U V : Matrix α α ℂ} (h : Admits k U) (g : Admits k V) :
    (h.mul g).lift = h.lift * g.lift := by
  apply embed_matrix_injective k
  rw [Admits.faithful,map_mul,h.faithful,g.faithful]

theorem Admits.wire {U : IR.Exact.Mat ℂ} (h : Admits k U) (cs : List ℕ) (t : ℕ) :
    Admits k (IR.Exact.wire n cs t U) :=
  ⟨IR.Exact.wire n cs t h.lift, by rw [IR.Exact.map_wire,h.faithful]⟩

theorem admit_H (hk : 3 ≤ k) (θ : String → ℝ) :
    Admits k (IR.Exact.h (standard θ).h) :=
  ⟨IR.Exact.h (had hk), by rw [IR.Exact.h, IR.Exact.map_two, map_neg]; rfl⟩

theorem admit_X (k : ℕ) : Admits k (IR.Exact.x : IR.Exact.Mat ℂ) :=
  ⟨IR.Exact.x, by rw [IR.Exact.x, IR.Exact.map_two, map_one, map_zero]; rfl⟩

theorem admit_turn (θ : String → ℝ) (a : ℚ) (ok : inStage k (a/2)) :
    Admits k (IR.Exact.turn (standard θ) (piAngle a)) := by
  refine ⟨Tmat (phase k (a/2) ok), ?_⟩
  have e : (standardPhase θ).u (piAngle a + piAngle a) = embed k (phase k (a/2) ok) := by
    rw [phase_embed θ]
    congr 1
    simp [piAngle]
    ring
  ext i j
  change embed k (Tmat _ i j) = _
  cases i <;> cases j <;> simp [IR.Exact.turn, IR.Exact.phases, IR.Exact.spin, Tmat, standard,
    (standardPhase θ).zero, e]

theorem admit_rz (θ : String → ℝ) (a : ℚ) (ok : inStage k (a/4)) :
    Admits k (IR.Exact.rz (standard θ) (piAngle a)) := by
  let z := phase k (a/4) ok
  refine ⟨diagonal fun b => if b then z else star z, ?_⟩
  have e : (standardPhase θ).u (piAngle a) = embed k z := by
    rw [show embed k z = _ from phase_embed θ (a/4) ok, show 4*(a/4) = a by ring]
  have ne : (standardPhase θ).u (-piAngle a) = embed k (star z) := by
    rw [(standardPhase θ).neg, e]; rfl
  ext i j
  change embed k (diagonal (fun b : Bool => if b then z else star z) i j) = _
  cases i <;> cases j <;> simp [IR.Exact.rz, IR.Exact.phases, IR.Exact.spin, standard, e, ne]

/-- The half-angle factors in Ry, including the imaginary unit, all
    have concrete lifts in the selected stage. -/
theorem admit_ry (hk : 3 ≤ k) (θ : String → ℝ) (a : ℚ) (ok : inStage k (a/4)) :
    Admits k (IR.Exact.ry (standard θ) (piAngle a)) := by
  have lift (s : ℚ) (hs : inStage k (s/4)) :
      IR.Exact.spin (standard θ) (piAngle s) = embed k (phase k (s/4) hs) := by
    rw [phase_embed θ, show 4 * (s/4) = s by ring]
    rfl
  have hi : inStage k (1/4) := by
    unfold inStage
    rw [show (1 / 4 : ℚ).den = 4 by cbv, show Nat.log2 4 = 2 by decide]
    simp [show 2 ≤ k by omega]
  let z := phase k (a/4) ok
  let i := phase k (1/4) hi
  let c := (z + star z) * half k
  let s := (star z - z) * i * half k
  have e : IR.Exact.spin (standard θ) (piAngle a) = embed k z := lift a ok
  have ne : IR.Exact.spin (standard θ) (-piAngle a) = embed k (star z) := by
    rw [IR.Exact.spin, (standard θ).phase.neg]
    exact congrArg star e
  have ei : IR.Exact.spin (standard θ) (piAngle 1) = embed k i := lift 1 hi
  refine ⟨IR.Exact.twoByTwo c (-s) s c, ?_⟩
  rw [IR.Exact.ry, IR.Exact.map_two]
  simp only [IR.Exact.cosine, IR.Exact.sine, e, ne, ei, c, s, map_mul, map_add, map_sub, map_neg]
  rfl

/-- The actual u3 lift needs the combined scalar. Neither of the two
    outer phase gates requires a separate half-angle witness. -/
theorem admit_u3 (hk : 3 ≤ k) (θ : String → ℝ) (a b c : ℚ)
    (ha : inStage k (turnsFor .u3 0 a)) (hb : inStage k (turnsFor .u3 1 b))
    (hc : inStage k (turnsFor .u3 2 c)) (hs : inStage k (-(a+b+c)/4)) :
    Admits k (IR.Exact.global (standard θ) ((-1/2 : ℚ) • (piAngle a + piAngle b + piAngle c)) *
      IR.Exact.u (standard θ) (piAngle a) (piAngle b) (piAngle c)) := by
  apply Admits.mul _ (((admit_turn θ b hb).mul (admit_ry hk θ a ha)).mul (admit_turn θ c hc))
  refine ⟨diagonal (fun _ => phase k (-(a+b+c)/4) hs), ?_⟩
  have eq : ((-1/2 : ℚ) • (piAngle a + piAngle b + piAngle c)) +
      ((-1/2 : ℚ) • (piAngle a + piAngle b + piAngle c)) = piAngle (4 * (-(a+b+c)/4)) := by
    rw [← add_smul]
    norm_num [piAngle, Prod.mk_add_mk]
    ring
  ext i j
  change embed k (diagonal _ i j) = _
  simp only [IR.Exact.global, IR.Exact.phases, IR.Exact.spin, eq, diagonal_apply]
  split
  · exact phase_embed θ _ hs
  · exact map_zero _

/-- The gate carries its checked call and a lift in the selected stage.
    The equality is with the existing addressed gate, including controls. -/
structure Instruction (k n : ℕ) (θ : String → ℝ) where
  call : Call
  ok : Admits k (IR.Exact.denote (standard θ) n call)

namespace Instruction
variable {θ : String → ℝ}

def gate (m : Model k R) (c : Instruction k n θ) : Operator R n :=
  m.map.mapMatrix c.ok.lift

def run (m : Model k R) : List (Instruction k n θ) → Operator R n
  | [] => 1
  | c :: cs => run m cs * gate m c

theorem standard_run (cs : List (Instruction k n θ)) :
    run (complex k) cs = circuit (standard θ) n (cs.map Instruction.call) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [run, ih, List.map_cons, circuit, gate]
    exact congrArg _ c.ok.faithful

theorem map_gate (g : Morphism R S) (m : Model k R) (c : Instruction k n θ) :
    g.map.mapMatrix (gate m c) = gate (g.comp m) c := rfl

theorem map_circuit (g : Morphism R S) (m : Model k R) (cs : List (Instruction k n θ)) :
    g.map.mapMatrix (run m cs) = run (g.comp m) cs := by
  induction cs with
  | nil => exact map_one _
  | cons c cs ih => rw [run,run,map_mul,ih,map_gate]

end Instruction

/-- Algebraic weight of an event on the measured outputs for basis input b.
    Sampling requires an additional probability interpretation. -/
def weightOf (U : Matrix α α R) (b : α) (event : α → Bool) : R :=
  ∑ i, if event i then star (U i b) * U i b else 0

theorem map_weight (g : Morphism R S) (U : Matrix α α R) (b : α) (event : α → Bool) :
    g.map (weightOf U b event) = weightOf (g.map.mapMatrix U) b event := by
  unfold weightOf
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [map_mul, g.adjoint]; rfl
  · exact map_zero _

theorem family (m : Model 3 R) (n : ℕ) :
    m.map.mapMatrix (tensor n η ζ n) =
      tensor n (m.map η) (m.map ζ) n ∧
    tensor n (m.map η) (m.map ζ) n = (m.map ζ)^n • (1 : Operator R n) := by
  have h : 2 * m.map η * m.map η = 1 := (Model.laws m (by decide)).1.norm
  have a := congrArg m.map ηζ
  have b := congrArg m.map fourth
  simp only [map_mul, map_add, map_one, map_pow, map_neg] at a b
  have eq := tensor_power _ _ (one_wire _ _ h a b) n n le_rfl
  exact ⟨by rw [stage_family, map_scalar, map_pow, map_one, eq], eq⟩

theorem realizations (n : ℕ) :
    tensor n (standard 0).h (embed 3 ζ) n = (embed 3 ζ)^n • (1 : Operator ℂ n) ∧
    tensor n (2 : F49.K) F49.w n = F49.w^n • (1 : Operator F49.K n) := by
  refine ⟨(family (complex 3) n).2, ?_⟩
  simpa only [F49.images.1, F49.images.2.1] using (family F49.model n).2

end LLVQM.IR.FiniteStage
