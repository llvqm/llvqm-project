import LLVQMProofs.Naturality

noncomputable section
namespace LLVQM.PhaseFamily
open IR IR.FiniteStage LLVQM.Dynamic

/-! A concrete checked rewrite. Both optimizer calls and their input checks
    are evaluated in the kernel with proof-producing reduction. -/

def pair : List Op := [⟨"x",[0],[],0⟩,⟨"x",[0],[],0⟩]

def fixture (n : ℕ) (extra : List Op) : Flow where
  qubits := n
  registers := [⟨"bits",n⟩]
  coefficients := .dyadic 3
  blocks := #[{ops := extra ++ gates n ++ measurements n, output := (List.range n).map Int.ofNat}]

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def before : Checked := ⟨fixture 4 pair, by cbv⟩
def after : Checked := ⟨fixture 4 [], by cbv⟩

private theorem revalidated (p : Checked) : p.flow.validate = .ok p := by
  unfold Flow.validate
  split
  · rfl
  · rename_i he
    rw [p.valid] at he
    contradiction

theorem rewrites : before.optimize ["x"] = .ok after := by
  rw [← revalidated after]
  cbv

theorem rewrites₂ : before.optimize ["t","x"] = .ok after := by
  rw [← revalidated after]
  cbv

/-- The only gates used by the fixture are X, H and T. Coverage below
    proves that no other call reaches the fallback. -/
def gateData (n : ℕ) (c : Call) : Operator Z n :=
  let lift := IR.Exact.wire (R := Z) n c.wires.dropLast (c.wires.getLast?.getD 0)
  match c.gate with
  | .t => lift (Tmat ζ)
  | .h => lift (IR.Exact.h η)
  | .x => lift IR.Exact.x
  | _ => 0

private theorem gates_match (n : ℕ) :
    Corresponds (embed 3) (gateData n) (IR.Exact.denote (standard 0) n) [] (gates n) := by
  intro u hu c hc
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hu
  have h : u = ⟨"t",[i],[],0⟩ ∨ u = ⟨"h",[i],[],0⟩ := by
    simp only [layer,triple,List.mem_append,List.mem_cons,List.not_mem_nil] at hi
    tauto
  rcases h with rfl|rfl
  · change (Except.ok ⟨.t,[],[i]⟩ : Result Call) = _ at hc
    cases hc
    change (embed 3).mapMatrix (IR.Exact.wire n [] i (Tmat ζ)) =
      IR.Exact.wire n [] i (IR.Exact.turn (standard 0) (piAngle (1/4)))
    rw [IR.Exact.map_wire]
    congr 1
    apply Matrix.ext
    intro a b
    change embed 3 (Tmat ζ a b) = _
    cases a <;> cases b <;>
      simp [Tmat,IR.Exact.turn,IR.Exact.phases,IR.Exact.spin,standard,(standardPhase 0).zero]
    simpa using (t_phase 0).symm
  · change (Except.ok ⟨.h,[],[i]⟩ : Result Call) = _ at hc
    cases hc
    change (embed 3).mapMatrix (IR.Exact.wire n [] i (IR.Exact.h η)) = _
    rw [IR.Exact.map_wire, IR.Exact.h, IR.Exact.map_two, map_neg]
    rfl

theorem stage_gates (n : ℕ) :
    (gates n).foldl (push (gateData n) []) (1,[]) =
      (ζ^n • (1 : Operator Z n),[]) := by
  apply mapSegments_injective 3
  rw [mapSegments_fold _ _ _ _ _ (gates_match n), push_exact, gates_step 0 [] _ n le_rfl]
  simp only [mapSegments, IR.FiniteStage.map_scalar, map_pow, map_one, List.map_nil]

variable {R : Type} [CommRing R] [StarRing R]

theorem all_routes (m : IR.FiniteStage.Model 3 R) (n : ℕ) :
    mapSegments m.map ((gates n).foldl (push (gateData n) []) (1,[])) =
      (gates n).foldl (push (realize m (gateData n)) []) (1,[]) ∧
    (gates n).foldl (push (realize m (gateData n)) []) (1,[]) =
      ((m.map ζ)^n • (1 : Operator R n),[]) := by
  have eq := mapSegments_fold m.map (gateData n) (realize m (gateData n)) [] (gates n)
    (fun _ _ _ _ => rfl) (1,[])
  rw [show mapSegments m.map (1, ([] : List (Op × Operator Z n))) = (1,[])
      by simp [mapSegments]] at eq
  refine ⟨eq, ?_⟩
  rw [← eq, stage_gates]
  simp only [mapSegments, IR.FiniteStage.map_scalar, map_pow, map_one, List.map_nil]

private theorem fixture_match (p : Checked) (extra : List Op)
    (shape : p.flow = fixture 4 extra) (usePair : extra = [] ∨ extra = pair) :
    Dynamic.Covered 0 (gateData 4) p := by
  intro j u hu c hc
  rw [shape] at hu hc
  cases j with
  | succ j => simp [fixture] at hu
  | zero =>
    change u ∈ extra ++ gates 4 ++ measurements 4 at hu
    simp only [List.mem_append] at hu
    rcases hu with (hx | h) | hm
    · have e : u = ⟨"x",[0],[],0⟩ := by
        rcases usePair with rfl|rfl <;> simp [pair] at hx
        exact hx
      subst u
      change (Except.ok ⟨.x,[],[0]⟩ : Result Call) = _ at hc
      cases hc
      change (embed 3).mapMatrix (IR.Exact.wire 4 [] 0 IR.Exact.x) = _
      rw [IR.Exact.map_wire, IR.Exact.x, IR.Exact.map_two, map_zero, map_one]
      rfl
    · exact gates_match 4 u h c hc
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
      cases hc

/-- Segment on entry to the first terminal observation. -/
def firstFence (d : Ordered R 4) :=
  (d.atBlock 0).2.2.2.2.2.getLast?

theorem checked_routes (m : IR.FiniteStage.Model 3 R) :
    (D (gateData 4) after).map m.map = D (realize m (gateData 4)) before ∧
    D (realize m (gateData 4)) before = D (realize m (gateData 4)) after ∧
    firstFence (D (realize m (gateData 4)) after) =
      some (⟨"measure",[0],[],0⟩, -(1 : Operator R 4)) := by
  have left := finite_optimize before after _ rewrites 0 (gateData 4)
    (fixture_match _ _ rfl (Or.inr rfl)) (fixture_match _ _ rfl (Or.inl rfl))
  have right := finite_optimize before after _ rewrites₂ 0 (gateData 4)
    (fixture_match _ _ rfl (Or.inr rfl)) (fixture_match _ _ rfl (Or.inl rfl))
  refine ⟨by rw [left, realize_D], by rw [← realize_D, ← realize_D, right], ?_⟩
  change ((gates 4 ++ measurements 4).foldl (push (realize m (gateData 4)) [])
    (1,[])).2.getLast? = _
  rw [List.foldl_append, (all_routes m 4).2, ← map_pow, fourth, map_neg, map_one, neg_one_smul]
  rfl

theorem both_signs :
    firstFence (D (realize (complex 3) (gateData 4)) after) =
      some (⟨"measure",[0],[],0⟩, -(1 : Operator ℂ 4)) ∧
    firstFence (D (realize F49.model (gateData 4)) after) =
      some (⟨"measure",[0],[],0⟩, -(1 : Operator F49.K 4)) :=
  ⟨(checked_routes (complex 3)).2.2, (checked_routes F49.model).2.2⟩

end LLVQM.PhaseFamily
