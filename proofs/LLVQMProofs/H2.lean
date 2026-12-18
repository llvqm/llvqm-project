import LLVQM.Target.H2
import LLVQMProofs.Native

/-! Reindex H2 results without altering any measurement, test or publication. -/
noncomputable section
namespace LLVQM.Target.H2
open LLVQM.Dynamic Function
variable {n : ℕ} {xs : Addresses}

def storage (xs : Addresses) (bits : ℕ → Bool) (q : ℕ) : Bool :=
  ((xs[q]?).map bits).getD false

def remap (xs : Addresses) (p : Path n) : Path n := {p with bits := storage xs p.bits}

theorem at_slot {s : ℕ} (mem : s ∈ xs) (bits : ℕ → Bool) :
    storage xs bits (xs.idxOf s) = bits s := by
  simp [storage,List.getElem?_idxOf mem]

theorem fresh (nd : xs.Nodup) {s : ℕ} (mem : s ∈ xs) (bits : ℕ → Bool) (v : Bool) :
    storage xs (update bits s v) = update (storage xs bits) (xs.idxOf s) v := by
  funext q
  by_cases he : q = xs.idxOf s
  · subst q; rw [update_self,at_slot mem,update_self]
  rw [update_of_ne he]
  unfold storage
  by_cases hq : q < xs.length
  · have ne : xs[q] ≠ s := by
      have hi := List.idxOf_lt_length_iff.mpr mem
      intro h
      exact he (nd.getElem_inj_iff.mp (h.trans (List.getElem_idxOf hi).symm))
    simp [hq,update_of_ne ne]
  · simp [hq]

theorem step_sound (nd : xs.Nodup) (θ : String → ℝ) (ps : List String)
    (u : Op) (valid : u.name = "measure" → u.slot ∈ xs) (p : Path n) :
    step θ ps (operation xs u) (remap xs p) = (step θ ps u p).map (remap xs) := by
  by_cases hm : u.name = "measure"
  · simp [operation,step,hm,remap,fresh nd (valid hm)]
  · simp only [operation,hm,↓reduceIte,step,remap]
    split
    · rfl
    split <;> rfl

theorem code_sound (nd : xs.Nodup) (θ : String → ℝ) (ps : List String)
    (ops : List Op) (valid : ∀ op ∈ ops, op.name = "measure" → op.slot ∈ xs)
    (paths : List (Path n)) :
    code θ ps (ops.map (operation xs)) (paths.map (remap xs)) =
      (code θ ps ops paths).map (remap xs) := by
  induction ops generalizing paths with
  | nil => rfl
  | cons op ops ih =>
    obtain ⟨h,ht⟩ := List.forall_mem_cons.mp valid
    simp only [Dynamic.code,List.map_cons,List.foldl_cons,List.flatMap_map,
      step_sound nd θ ps op h,← List.map_flatMap]
    exact ih ht _

theorem finish_sound (out : List Int) (valid : ∀ r ∈ out, r < 0 ∨ r.toNat ∈ xs)
    (p : Path n) : finish (out.map (ref xs)) (remap xs p) = finish out p := by
  unfold finish remap
  congr 1
  funext i
  rw [List.getElem?_map]
  cases h : out[i]? with
  | none => rfl
  | some r =>
    specialize valid r (List.mem_of_getElem? h)
    by_cases neg : r < 0
    · simp [ref,neg]
    · simp [ref,neg,at_slot (valid.resolve_left neg)]

private theorem target {b : Block}
    (valid : b.test = -1 ∨ b.test = -2 ∨ 0 ≤ b.test ∧ b.test.toNat ∈ xs)
    (p : Path n) :
    (ref xs b.test = -1 ↔ b.test = -1) ∧
    (b.test ≠ -1 → ((ref xs b.test = -2 ∨ (remap xs p).bits (ref xs b.test).toNat) ↔
      (b.test = -2 ∨ p.bits b.test.toNat))) := by
  rcases valid with h|h|⟨h,mem⟩
  · simp [ref,h]
  · simp [ref,h]
  · have h1 : b.test ≠ -1 := by omega
    have h2 : b.test ≠ -2 := by omega
    simp [ref,not_lt_of_ge h,h1,h2,remap,at_slot mem]

theorem walk_sound (g : Flow) (nd : xs.Nodup) (valid : g.blocks.all (covered xs))
    (θ : String → ℝ) (fuel i : ℕ) (p : Path n) :
    walk (graph xs g) θ fuel i (remap xs p) = walk g θ fuel i p := by
  induction fuel generalizing i p with
  | zero => rfl
  | succ fuel ih =>
    let b := g.blocks[i]?.getD {}
    have cov : covered xs b := by
      by_cases hi : i < g.blocks.size
      · simpa [b,hi] using Array.all_eq_true.mp valid i hi
      · simp [b,hi,covered]
    have get : (graph xs g).blocks[i]?.getD {} = region xs b := by
      simp only [b,graph,Array.getElem?_map]
      cases g.blocks[i]? <;> rfl
    simp [covered, List.all_eq_true] at cov
    obtain ⟨⟨ops,ctl⟩,out⟩ := cov
    have agree := code_sound nd θ g.params b.ops
      (fun op mem h => (ops op mem).resolve_left (not_not.mpr h)) [p]
    rw [walk,walk]
    rw [get]
    simp only [region,graph,List.map_singleton] at agree ⊢
    rw [agree,List.flatMap_map]
    apply congrArg (List.flatMap · _)
    funext q
    obtain ⟨term,edge⟩ := target (xs:=xs) (b:=b) (or_assoc.mp ctl) q
    change (if ref xs b.test = -1 then [finish (b.output.map (ref xs)) (remap xs q)]
        else walk (graph xs g) θ fuel (if ref xs b.test = -2 ∨
          (remap xs q).bits (ref xs b.test).toNat then b.one else b.zero) (remap xs q)) =
        (if b.test = -1 then [finish b.output q] else walk g θ fuel
          (if b.test = -2 ∨ q.bits b.test.toNat then b.one else b.zero) q)
    by_cases done : b.test = -1
    · simp only [term]
      simp only [done,↓reduceIte,finish_sound _ out]
    · simp only [term,done,↓reduceIte,edge done,ih]

theorem pack_sound {p : Target.Program} {image : Image} (ok : pack p = .ok image) :
    image.major = 2 ∧ image.minor = 0 ∧
    image.results = addresses p.flow ∧ image.results.Nodup ∧
    image.program.flow.check = .ok () ∧
    image.program.flow.blocks.size = p.flow.blocks.size ∧
    (∀ i (hi : i < p.flow.blocks.size), image.program.flow.blocks[i]? =
      some (region image.results p.flow.blocks[i])) ∧
    ∀ (θ : String → ℝ) (fuel i : ℕ) (path : Path p.flow.qubits),
      walk image.program.flow θ fuel i (remap image.results path) =
      walk p.flow θ fuel i path := by
  unfold pack at ok
  obtain ⟨_,_,h⟩ := Exact.bind_ok ok
  dsimp only at h
  split at h
  case isFalse => contradiction
  rename_i valid
  obtain ⟨⟨⟩,check,r⟩ := Exact.bind_ok h
  cases r
  refine ⟨rfl,rfl,rfl,valid.1,check,by simp [graph],?_,?_⟩
  · intro i hi
    simp [graph,hi]
  · exact walk_sound _ valid.1 valid.2

end LLVQM.Target.H2
