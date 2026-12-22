import LLVQM.RuntimeFamily
import LLVQMProofs.PhaseRoutes
import LLVQMProofs.Projective

/-! Generic specialization and exact change of coefficient domain. Nothing
    here assumes that binary64 execution is an exact complex evaluation. -/
noncomputable section
namespace LLVQM.QJIT
open IR IR.FiniteStage LLVQM.Dynamic PhaseFamily

universe u v w
variable {sig : Signature.{u,v,w}}

theorem Evidence.materialized {α : Type u} {P : α → Prop} (what : String)
    (a : Evidence P) (v : {x // P x}) (ok : a.require what = .ok v) :
    a = .supplied v.val v.property := by
  cases a with
  | existence => contradiction
  | supplied x h => cases ok; rfl

/-- The specialized program agrees as a whole, with the very same index
    and dependent arguments on both sides of the decoding equation. -/
theorem RuntimeFamily.success (f : RuntimeFamily sig) (r : Request sig)
    (p : Prepared (sig.Output r.T r.n r.args)) (ok : f.specialize r = .ok p) :
    ∃ ref, f.generator.reference r = some ref ∧
      p.program.flow = (f.generator.measured r).specification (f.realization r).config (ref ()) ∧
      p.program.flow.qubits = r.n + f.generator.workspace r ∧
      p.program.flow.coefficients = Coefficients.dyadic (f.realization r).k ∧
      p.program.flow.params = [] ∧ p.program.flow.width = sig.width r.T r.n r.args ∧
      ∀ bits : Vector Bool (sig.width r.T r.n r.args),
        p.complete bits.toArray.toList = sig.decode r.T r.n r.args bits := by
  unfold specialize at ok
  split at ok
  · contradiction
  rename_i ref hr
  unfold FamilyV1.prepare at ok
  split at ok
  · contradiction
  rename_i program hc
  cases ok
  obtain ⟨e,w⟩ := f.generator.measured_spec r _ ref hr program hc
  refine ⟨ref,hr,e,?_,?_,?_,w,?_⟩
  · change program.flow.qubits = _
    rw [e]; rfl
  · change program.flow.coefficients = _
    rw [e]; rfl
  · change program.flow.params = _
    rw [e]; rfl
  · intro bits
    simp [Prepared.complete, w]

private abbrev Levels := {k : ℕ // 3 ≤ k}
private def stages (k : Levels) := (A k.val).toSubalgebra

private theorem directed : Directed (· ≤ ·) stages := by
  intro k j
  refine ⟨⟨max k.val j.val, le_trans k.property (le_max_left _ _)⟩, ?_, ?_⟩
  · exact Coeff.stage_le (n:=index k.val) (m:=index (max k.val j.val))
      (pow_dvd_pow 2 (le_max_left _ _))
  · exact Coeff.stage_le (n:=index j.val) (m:=index (max k.val j.val))
      (pow_dvd_pow 2 (le_max_right _ _))

private theorem member {x : ℂ} :
    x ∈ (⨆ i, stages i : Subalgebra ℤ ℂ) ↔ ∃ k : Levels, x ∈ stages k := by
  change x ∈ (↑(iSup stages) : Set ℂ) ↔ _
  rw [Subalgebra.coe_iSup_of_directed directed, Set.mem_iUnion]
  rfl

/-- Only powers of two starting at A₃ occur in this union. -/
def Rinf : StarSubalgebra ℤ ℂ where
  __ := (⨆ i, stages i : Subalgebra ℤ ℂ)
  star_mem' := by
    intro x hx
    obtain ⟨k,h⟩ := member.mp hx
    exact member.mpr ⟨k, Coeff.star_mem_stage (index k.val) h⟩

theorem mem_Rinf (x : ℂ) : x ∈ Rinf ↔ ∃ k : ℕ, 3 ≤ k ∧ x ∈ A k := by
  change x ∈ (⨆ i, stages i : Subalgebra ℤ ℂ) ↔ _
  rw [member]
  exact ⟨fun ⟨k,h⟩ => ⟨k.val,k.property,h⟩, fun ⟨k,h,u⟩ => ⟨⟨k,h⟩,u⟩⟩

def Domain.carrier : Domain → StarSubalgebra ℤ ℂ
  | .finite k => A k
  | .limit => Rinf

theorem Stage.contained (s : Stage) : (A s.k).toSubalgebra ≤ s.model.carrier.toSubalgebra := by
  have h := s.within
  cases m : s.model with
  | finite k =>
    rw [m] at h
    exact Coeff.stage_le (n:=index s.k) (m:=index k) (pow_dvd_pow 2 h)
  | limit => exact fun x hx => (mem_Rinf x).mpr ⟨s.k,s.lower,hx⟩

def Stage.inclusion (s : Stage) : Model s.k s.model.carrier :=
  ⟨(Subalgebra.inclusion s.contained).toRingHom, fun _ => rfl⟩

def Domain.embedding (m : Domain) : Morphism m.carrier ℂ :=
  ⟨m.carrier.toSubalgebra.val.toRingHom, fun _ => rfl⟩

theorem Stage.faithful (s : Stage) (x : A s.k) :
    s.model.embedding.map (s.inclusion.map x) = embed s.k x := rfl

/-- All individually supported instructions, including controlled gates,
    lift without quotienting out a phase. -/
theorem Stage.exact (s : Stage) {n : ℕ} (θ : String → ℝ)
    (cs : List (Instruction s.k n θ)) :
    s.model.embedding.map.mapMatrix (Instruction.run s.inclusion cs) =
      circuit (standard θ) n (cs.map Instruction.call) := by
  rw [Instruction.map_circuit]
  exact Instruction.standard_run cs

/-- The producer reference fixes every block. On a covered graph the
    chosen stage and model give exactly that ordered interpretation,
    including all observation, reset and barrier boundaries. -/
theorem RuntimeFamily.ordered (f : RuntimeFamily sig) (r : Request sig)
    (p : Prepared (sig.Output r.T r.n r.args)) (ok : f.specialize r = .ok p)
    (θ : String → ℝ)
    (g : Gates (A (f.realization r).k) (r.n + f.generator.workspace r))
    (covered : Covered θ g p.program) :
    let s := f.realization r
    ∃ ref, f.generator.reference r = some ref ∧ p.program.flow.blocks = ref () ∧
      (D (realize s.inclusion g) p.program).map s.model.embedding.map =
        D (IR.Exact.denote (standard θ) (r.n + f.generator.workspace r)) p.program := by
  obtain ⟨ref,hr,he,_⟩ := f.success r p ok
  refine ⟨ref,hr,by rw [he]; rfl,?_⟩
  exact map_D _ _ _ _ (fun i x hx c hc => covered i x hx c hc)

/-- C₄ has sign −1 after stage inclusion as well as before inclusion.
    The relative sign on a control remains distinguishable. -/
theorem controlled_four :
    let m : Model 3 Rinf := Stage.inclusion ⟨.limit,3,by decide,trivial⟩
    firstFence (D (realize m (gateData 4)) after) =
      some (⟨"measure",[0],[],0⟩, -(1 : Operator Rinf 4)) ∧
    ¬ ∃ u : ℂ, Target.Projective.Rel u
      (Matrix.diagonal fun b : Bool => if b then Target.Projective.scalar 4 else 1) 1 :=
  ⟨(checked_routes _).2.2, Target.Projective.relative_minus⟩

end LLVQM.QJIT
