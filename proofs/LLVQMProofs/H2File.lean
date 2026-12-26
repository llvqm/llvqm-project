import LLVQM.Target.H2File
import LLVQMProofs.KingstonFile

/-! An accepted H2 module is the rendering of the checked branch graph. Running
    its blocks from the entry gives the paths and the recorded bits of the
    target. Each written decimal agrees with its exact angle up to the bound of
    the Kingston file. -/
noncomputable section
namespace LLVQM.Target.H2.File
open IR LLVQM.Dynamic
variable {n : ℕ}

/-! ## The meaning of the module -/

/-- A call acts as the operation that its name stands for, with the exact
    angles. A path stores the static result with address `a` in `bits a`. -/
def Call.run (θ : String → ℝ) (c : Call) (p : Path n) : List (Path n) :=
  match c.meaning with
  | some u => step θ [] u p
  | none => []

/-- Run from the block with the given label. There is no path if a call has no
    meaning, if a label is missing, or after `fuel` blocks without a return. -/
def Module.run (m : Module) (θ : String → ℝ) : ℕ → ℕ → Path n → List (Path n)
  | 0, _, _ => []
  | fuel+1, label, p =>
    match m.regions.find? (·.label == label) with
    | none => []
    | some r => (r.calls.foldl (fun ps c => ps.flatMap (c.run θ)) [p]).flatMap fun q =>
      match r.last with
      | .jump dest => m.run θ fuel dest q
      | .test s yes no => m.run θ fuel (if q.bits s then yes else no) q
      | .record bits => [finish bits q]

/-! ## The module of a target -/

/-- What the check establishes for the blocks of a target. -/
structure Supported (g : Flow) : Prop where
  /-- The last block is the entry. -/
  entry : 0 < g.blocks.size
  /-- The name of each call stands for the operation of the target. -/
  calls : ∀ b ∈ g.blocks, ∀ u ∈ b.ops, (call u).meaning = some u
  /-- A block returns, jumps or tests a result. -/
  ends : ∀ b ∈ g.blocks, b.test = -1 ∨ b.test = -2 ∨ 0 ≤ b.test
  /-- There is no backward branch. -/
  down : ∀ i (h : i < g.blocks.size), g.blocks[i].test = -1 ∨ g.blocks[i].one < i ∧ g.blocks[i].zero < i

theorem supported_sound {g : Flow} (ok : supported g = true) : Supported g := by
  simp only [supported, Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_eq_false_iff_exists_mem] at ok
  obtain ⟨entry,ok⟩ := ok
  have key : ∀ i (h : i < g.blocks.size), (∀ u ∈ g.blocks[i].ops, (call u).meaning = some u) ∧
      (g.blocks[i].test = -1 ∨ (g.blocks[i].test = -2 ∨ 0 ≤ g.blocks[i].test) ∧
        g.blocks[i].one < i ∧ g.blocks[i].zero < i) := by
    intro i h
    have := List.all_eq_true.mp ok (g.blocks[i],i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [h]))
    simpa [and_assoc] using this
  refine ⟨Array.size_pos_iff_exists_mem.mpr entry,?_,?_,fun i h => (key i h).2.imp_right And.right⟩
  · intro b hb
    obtain ⟨i,h,rfl⟩ := Array.mem_iff_getElem.mp hb
    exact (key i h).1
  · intro b hb
    obtain ⟨i,h,rfl⟩ := Array.mem_iff_getElem.mp hb
    exact (key i h).2.imp_right And.left

theorem calls_sound (θ : String → ℝ) (ops : List Op) (ok : ∀ u ∈ ops, (call u).meaning = some u)
    (ps : List (Path n)) :
    (ops.map call).foldl (fun ps c => ps.flatMap (c.run θ)) ps = code θ [] ops ps := by
  induction ops generalizing ps with
  | nil => rfl
  | cons u ops ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp ok
    have run : (call u).run (n := n) θ = step θ [] u := by
      funext p
      simp only [Call.run, h]
    simp only [List.map_cons, List.foldl_cons, run, Dynamic.code]
    exact ih t _

theorem find_region (g : Flow) {i : ℕ} (h : i < g.blocks.size) :
    (Module.of g).regions.find? (·.label == i) =
      some ⟨i, g.blocks[i].ops.map call, last g.blocks[i]⟩ := by
  have pick : ∀ xs : List ℕ, i ∈ xs → xs.find? (fun j => j == i) = some i := by
    intro xs mem
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      by_cases e : x = i
      · simp [e]
      · rw [List.find?_cons_of_neg (by simpa using e)]
        exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
  simp only [Module.of, List.find?_map, Function.comp_def]
  rw [pick _ (by simpa using h)]
  simp [h]

/-- The module and the target yield the same paths in the same order. -/
theorem run_sound {g : Flow} (closed : g.params = []) (ok : Supported g) (θ : String → ℝ) :
    ∀ i < g.blocks.size, ∀ fuel > i, ∀ p : Path n,
      (Module.of g).run θ fuel i p = walk g θ fuel i p := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi fuel hf p
    obtain ⟨k,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1, by omega⟩
    have mem : g.blocks[i] ∈ g.blocks := Array.getElem_mem hi
    rw [Module.run, walk, find_region g hi]
    simp only [hi, getElem?_pos, Option.getD_some, closed, calls_sound θ _ (ok.calls _ mem)]
    congr 1
    funext q
    rcases ok.down i hi with done | ⟨one,zero⟩
    · simp [last, done]
    · rcases ok.ends _ mem with t | t | t
      · simp [last, t]
      · simp only [last, t]
        simpa using ih _ one (by omega) k (by omega) q
      · have h1 : g.blocks[i].test ≠ -1 := by omega
        have h2 : g.blocks[i].test ≠ -2 := by omega
        simp only [last, h1, h2, ↓reduceIte, false_or]
        split
        · exact ih _ one (by omega) k (by omega) q
        · exact ih _ zero (by omega) k (by omega) q

/-! ## The complete text -/

/-- An accepted text is the rendering of the module of the target. Its calls
    stand for the operations of the target on the same wires, each angle is
    written within the stated bound, the r-th measurement of the text writes
    the static result r, and running the module from its entry gives the same
    paths, with the public bits in their order. -/
theorem check_sound {p : Target.Program} {angles : List (String × String)} {text : String} {m : Module}
    (ok : check p angles text = .ok m) :
    ∃ write : String → String,
      m = Module.of p.flow ∧ text = m.render write ∧
      p.flow.check = .ok () ∧ Supported p.flow ∧
      (∀ b ∈ p.flow.blocks, ∀ u ∈ b.ops, ∀ a ∈ u.angles, Kingston.File.Writes a (write a)) ∧
      addresses p.flow = List.range m.results ∧
      ∀ (θ : String → ℝ), ∀ fuel ≥ p.flow.blocks.size, ∀ path : Path p.flow.qubits,
        m.run θ fuel m.entry path = walk p.flow θ p.flow.blocks.size (p.flow.blocks.size-1) path := by
  unfold check at ok
  by_cases target : (p.device == "h2" && p.angleUnit == "radian" && p.flow.params.isEmpty) = true
  case neg => rw [ite_eq_right target] at ok; contradiction
  rw [ite_eq_left target] at ok
  obtain ⟨⟨⟩,valid,ok⟩ := Exact.bind_ok ok
  dsimp only at ok
  split at ok
  case isFalse => exact nomatch ok
  rename_i shape
  split at ok
  case isFalse => exact nomatch ok
  rename_i results
  split at ok
  · exact nomatch ok
  rename_i close
  split at ok
  case isFalse => exact nomatch ok
  rename_i known
  split at ok
  case isFalse => exact nomatch ok
  rename_i same
  cases ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at target
  have good := supported_sound shape
  refine ⟨_,rfl,(beq_iff_eq.mp same).symm,valid,good,?_,beq_iff_eq.mp results,?_⟩
  · intro b hb u hu a ha
    have h := Array.all_eq_true'.mp known b hb
    have h := List.all_eq_true.mp h u hu
    have mem := List.all_eq_true.mp h a ha
    obtain ⟨w,hw⟩ : ∃ w, (Std.HashMap.ofList angles)[a]? = some w :=
      Option.isSome_iff_exists.mp (by simpa using mem)
    rw [hw]
    have entry := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hw
    have := List.find?_eq_none.mp (Option.eq_none_iff_forall_ne_some.mpr fun x h => close x.1 x.2 h) _ entry
    exact Kingston.File.writes_sound (by simpa using this)
  · intro θ fuel hf path
    have size := good.entry
    change (Module.of p.flow).run θ fuel (p.flow.blocks.size-1) path = _
    rw [run_sound target.2 good θ _ (by omega) fuel (by omega),
      Kingston.File.walk_stable θ good.down _ fuel (by omega),
      Kingston.File.walk_stable θ good.down _ p.flow.blocks.size (by omega)]

end LLVQM.Target.H2.File
