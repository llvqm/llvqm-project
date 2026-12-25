import LLVQMProofs.SourceFlow
import LLVQMProofs.Standalone

/-! `compile` preserves the meaning of a source circuit. The statements range
    over all paths of outcomes, so they include feedback, shared blocks and
    mid-circuit measurement. They start at a `Circuit` value. Lean's own
    elaboration of the surface syntax is outside of them. -/
noncomputable section
namespace LLVQM.Source
open Quantum Compiler
variable {n : ℕ} {α β : Type}

/-- An execution of the flow and a result of the source program have the same
    unnormalized state, and the public word encodes the returned value. -/
def Represents [Readout α] (p : Dynamic.Path n) (o : Outcome n α) : Prop :=
  p.state = o.state ∧ (List.range (Readout.width α)).map p.bits = Readout.bits o.value

theorem forall₂_map_right {A B C : Type} {R : A → C → Prop} {f : B → C} {xs : List A} {ys : List B}
    (h : List.Forall₂ R xs (ys.map f)) : List.Forall₂ (fun a b => R a (f b)) xs ys :=
  List.forall₂_map_right_iff.mp h

theorem compile_flow [Readout α] {c : Circuit α} {cfg : Config} {p : Checked}
    (ok : compile c cfg = .ok p) : ∃ (plan : Plan) (s t : Build) (entry : ℕ),
      expand c 0 0 [] {remaining := cfg.maxBranches, visits := max 1048575 (16 * cfg.maxBranches)} = .ok (plan,s) ∧
      emit plan #[] s = .ok (entry,t) ∧ entry + 1 = t.blocks.size ∧ p.flow.blocks = t.blocks ∧
      p.flow.qubits = t.wires ∧ p.flow.params = cfg.params ∧ p.flow.width = Readout.width α := by
  unfold compile at ok
  obtain ⟨r,hr,h⟩ := Target.Exact.bind_ok ok
  cases h
  unfold compileWithSites at hr
  obtain ⟨⟨entry,t⟩,hb,h⟩ := Target.Exact.bind_ok hr
  simp only at h
  split at h
  case isFalse => contradiction
  rename_i last
  split at h
  · contradiction
  rename_i width
  split at h
  case h_2 => cases Target.Exact.bind_ok h with | intro _ h => cases h.2
  rename_i q hq
  cases h
  obtain ⟨plan,s,he,hm⟩ := bindM hb
  obtain ⟨hf,_⟩ := Flow.validate_sound hq
  exact ⟨plan,s,t,entry,he,hm,by simpa using last,by rw [hf],by rw [hf],by rw [hf],
    by rw [hf]; simpa [Flow.width] using width⟩

/-- Every path of the source corresponds, in order, to a path of the flow.
    The register may be larger than the allocation. -/
theorem compile_walk [Readout α] {c : Circuit α} {cfg : Config} {p : Checked} (direct : Direct c)
    (ok : compile c cfg = .ok p) (θ : String → ℝ) (start : Dynamic.Path n) :
    List.Forall₂ Represents (Dynamic.walk p.flow θ p.flow.blocks.size (p.flow.blocks.size-1) start)
      (denote θ cfg.params c 0 start.state) := by
  obtain ⟨plan,s,t,entry,he,hm,last,blocks,_,params,_⟩ := compile_flow ok
  obtain ⟨⟨w,v,rfl,_⟩,h⟩ := expand_sound (n := n) θ cfg.params c direct he
  obtain ⟨valid,meaning⟩ := h 0 rfl
  obtain ⟨_,_,_,run⟩ := emit_sound (n := n) θ cfg.params (Readout.width α) plan hm
    ⟨by simp, by simp⟩ valid (by simp)
  have paths := run p.flow params (fun j b hb => by rw [blocks]; exact hb) (entry+1) (Nat.lt_succ_self _)
    start (start.state,[]) ⟨rfl,rfl,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  rw [meaning _ rfl] at paths
  rw [blocks, ← last, Nat.add_sub_cancel]
  have paths : List.Forall₂ (Final (Readout.width α)) (Dynamic.walk p.flow θ (entry+1) entry start)
      ((denote θ cfg.params c 0 start.state).map fun o => (o.state, Readout.bits o.value)) := by
    simpa [Source.run, Code.ops] using paths
  exact (forall₂_map_right paths).imp fun _ _ h => h

/-- The checked flow allocates exactly the wires of the program, publishes
    the width of its result type and runs its paths from any input. -/
theorem compile_sound [Readout α] {c : Circuit α} {cfg : Config} {p : Checked} (direct : Direct c)
    (ok : compile c cfg = .ok p) :
    p.flow.qubits = allocation c 0 ∧ p.flow.width = Readout.width α ∧ p.flow.params = cfg.params ∧
    ∀ (θ : String → ℝ) (ρ : Density (Basis p.flow.qubits)),
      List.Forall₂ Represents (Dynamic.execute p θ ρ) (denote θ cfg.params c 0 ρ.toPositive) := by
  obtain ⟨plan,s,t,entry,he,hm,last,blocks,wires,params,width⟩ := compile_flow ok
  refine ⟨?_, width, params, fun θ ρ => compile_walk direct ok θ _⟩
  obtain ⟨⟨w,v,rfl,hw⟩,h⟩ := expand_sound (n := 0) (fun _ => 0) cfg.params c direct he
  obtain ⟨_,e,_⟩ := emit_sound (n := 0) (fun _ => 0) cfg.params (Readout.width α) plan hm
    ⟨by simp, by simp⟩ (h 0 rfl).1 (by simp)
  rw [wires, e.wires]
  simpa using hw (Nat.zero_le _)

/-- The unnormalized output state for each public word. Its trace is the
    probability of the word. -/
theorem compile_output [Readout α] {c : Circuit α} {cfg : Config} {p : Checked} (direct : Direct c)
    (ok : compile c cfg = .ok p) (θ : String → ℝ) (ρ : Density (Basis p.flow.qubits))
    (word : Vector Bool p.flow.width) :
    Dynamic.outputState p θ ρ word =
      (((denote θ cfg.params c 0 ρ.toPositive).filter fun o =>
        Readout.bits o.value == word.toList).map (·.state.matrix)).sum := by
  obtain ⟨_,width,_,paths⟩ := compile_sound direct ok
  unfold Dynamic.outputState
  have same : ∀ {xs : List (Dynamic.Path p.flow.qubits)} {ys : List (Outcome p.flow.qubits α)},
      List.Forall₂ Represents xs ys →
      (xs.filter fun q => (Vector.ofFn fun i : Fin p.flow.width => q.bits i) == word).map (·.state.matrix) =
      (ys.filter fun o => Readout.bits o.value == word.toList).map (·.state.matrix) := by
    intro xs ys h
    induction h with
    | nil => rfl
    | @cons q o xs ys h _ ih =>
      have test : ((Vector.ofFn fun i : Fin p.flow.width => q.bits i) == word) =
          (Readout.bits o.value == word.toList) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← h.2, ← width, ← Vector.toList_inj]
        have : (Vector.ofFn fun i : Fin p.flow.width => q.bits i).toList =
            (List.range p.flow.width).map q.bits := by
          apply List.ext_getElem <;> simp
        rw [this]
      rw [List.filter_cons, List.filter_cons, test]
      split
      · simp only [List.map_cons, ih, h.1]
      · exact ih
  rw [same (paths θ ρ)]

/-! ## Which programs publish their value directly -/

def vectorEquiv (m : ℕ) : Vector Bool m ≃ (Fin m → Bool) where
  toFun v i := v[i]
  invFun := Vector.ofFn
  left_inv v := by ext; simp
  right_inv f := by funext i; simp

/-- With the standard readout of bit vectors this holds for every program. -/
theorem direct_vector {m : ℕ} (c : Circuit (Vector Bool m)) : Direct c := by
  have identity {k : ℕ} (h : Vector Bool k = Vector Bool m) (v : Vector Bool k) :
      Readout.bits (cast h v) = v.toList := by
    have e : k = m := by
      have := Nat.card_congr ((vectorEquiv k).symm.trans ((Equiv.cast h).trans (vectorEquiv m)))
      simpa using this
    subst e
    rfl
  induction c with
  | done | fail => trivial
  | alloc _ ih => exact ih
  | step _ _ _ ih => exact ih
  | sample _ _ _ ih => exact ih
  | terminal _ _ direct => exact identity direct
  | recorded _ _ direct => exact identity direct

theorem direct_vectors [Readout β] : ∀ {k : ℕ} (site : Site) (qs : Vector ℕ k) {f : Vector Bool k → Circuit β},
    (∀ bs, Direct (f bs)) → Direct (Circuit.sampleVector site qs f)
  | 0, _, _, _, h => h _
  | _+1, site, qs, _, h => fun _ => direct_vectors site qs.tail fun _ => h _

theorem direct_log [Readout β] (code : List (Op × Site)) : ∀ (bits : Array Bool) {f : Array Bool → Circuit β},
    (∀ bs, Direct (f bs)) → Direct (Circuit.sampleLog bits f code) := by
  induction code with
  | nil => intro bits f h; exact h bits
  | cons a code ih =>
    intro bits f h
    unfold Circuit.sampleLog
    split
    · contradiction
    · rename_i e; cases e; exact fun b => ih _ h
    · rename_i e; cases e; exact ih _ h

/-- A continuation reads the bits one by one, so only its result matters. -/
theorem direct_bind [Readout β] (c : Circuit α) {k : α → Circuit β} (h : ∀ a, Direct (k a)) :
    Direct (c.bind k) := by
  induction c with
  | done v => exact h v
  | fail => trivial
  | alloc _ ih => exact ih
  | step _ _ _ ih => exact ih
  | sample _ _ _ ih => exact ih
  | terminal qs _ _ site => exact direct_vectors site qs fun _ => h _
  | recorded code _ _ => exact direct_log code _ fun _ => h _

/-! ## Sequential composition -/
section
variable (θ : String → ℝ) (params : List String)

theorem denote_vector : ∀ {k : ℕ} (site : Site) (qs : Vector ℕ k) (f : Vector Bool k → Circuit β) (w : ℕ)
    (ρ : Positive (Basis n)),
    denote θ params (Circuit.sampleVector site qs f) w ρ =
      (run θ params (qs.toList.map observation) (ρ,[])).flatMap fun r =>
        denote θ params (f (Vector.ofFn fun i => r.2.getD i.val false)) w r.1
  | 0, site, qs, f, w, ρ => by
    have : qs = #v[] := by ext i hi; omega
    subst this
    have empty (r : Trace n) : (Vector.ofFn fun i : Fin 0 => r.2.getD i.val false) = #v[] := by
      ext i hi; omega
    simp only [Circuit.sampleVector, run, empty, Vector.toList_mk, List.map_nil, List.flatMap_singleton]
  | k+1, site, qs, f, w, ρ => by
    have split : qs.toList = qs[0] :: qs.tail.toList := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        cases i <;> simp [Nat.add_comm]
    rw [split, List.map_cons, run, perform_measure θ params rfl]
    simp only [Circuit.sampleVector, denote, List.flatMap_map, List.flatMap_assoc]
    apply List.flatMap_congr
    intro b _
    rw [denote_vector site qs.tail, run_env θ params _ _ ([] ++ [b]), List.flatMap_map]
    apply List.flatMap_congr
    intro r _
    congr 2
    ext i hi
    cases i <;> simp

theorem denote_log (code : List (Op × Site))
    (single : ∀ a ∈ code, a.1.name = "measure" → ∃ q, a.1.wires = [q]) :
    ∀ (bits : Array Bool) (f : Array Bool → Circuit β) (w : ℕ) (ρ : Positive (Basis n)),
    denote θ params (Circuit.sampleLog bits f code) w ρ =
      (run θ params (code.map Prod.fst) (ρ,bits.toList)).flatMap fun r =>
        denote θ params (f r.2.toArray) w r.1 := by
  induction code with
  | nil => intro bits f w ρ; simp [Circuit.sampleLog, run]
  | cons a code ih =>
    have ih := ih fun b hb => single b (List.mem_cons_of_mem _ hb)
    intro bits f w ρ
    obtain ⟨op,site⟩ := a
    by_cases m : op.name = "measure"
    · obtain ⟨q,hq⟩ := single (op,site) (by simp) m
      obtain ⟨name,wires,angles,slot⟩ := op
      simp only at m hq
      subst m hq
      rw [List.map_cons, run, perform_measure θ params rfl]
      simp only [Circuit.sampleLog, denote, List.flatMap_map, List.flatMap_assoc, ih, Array.toList_push,
        List.headD_cons]
    · have quiet : Circuit.sampleLog bits f ((op,site) :: code) =
          .step op (Circuit.sampleLog bits f code) site := by
        rw [Circuit.sampleLog]
        rintro q _ _ rfl
        exact m rfl
      obtain ⟨g,hg⟩ := perform_quiet (n := n) θ params m
      simp only [quiet, denote, List.map_cons, run, hg, List.flatMap_singleton, ih]

/-- A `do` block means its first action followed by the continuation, also
    where `bind` replaces a terminal measurement by Boolean continuations. -/
theorem denote_bind (c : Circuit α) (single : Logged c) (k : α → Circuit β) (w : ℕ) (ρ : Positive (Basis n)) :
    denote θ params (c.bind k) w ρ =
      (denote θ params c w ρ).flatMap fun o => denote θ params (k o.value) o.wires o.state := by
  induction c generalizing w ρ with
  | done => simp [Circuit.bind, denote]
  | fail => simp [Circuit.bind, denote]
  | alloc f ih => exact ih ⟨w⟩ (single ⟨w⟩) (w+1) ρ
  | step op c site ih =>
    simp only [Circuit.bind, denote, List.flatMap_assoc]
    exact List.flatMap_congr fun r _ => ih single w r.1
  | sample q f site ih =>
    simp only [Circuit.bind, denote, List.flatMap_assoc]
    exact List.flatMap_congr fun b _ => ih b (single b) w _
  | terminal qs layout direct site =>
    rw [Circuit.bind, denote_vector, denote, List.flatMap_map]
    apply List.flatMap_congr
    intro r _
    congr 3
    ext i hi
    simp only [Vector.getElem_map]
    cases layout[i] <;> simp [Vector.get]
    rfl
  | recorded code padding direct =>
    rw [Circuit.bind, denote_log θ params code single, denote, List.flatMap_map]
    apply List.flatMap_congr
    intro r _
    congr 3
    ext i hi
    simp
end

/-! ## Results -/

/-- Decoding is a left inverse of encoding. -/
class LawfulReadout (α : Type) [Readout α] : Prop where
  decode_encode : ∀ a : α, Readout.decode (Readout.encode a) = some a

instance : LawfulReadout Bool := ⟨fun _ => rfl⟩
instance : LawfulReadout Unit := ⟨fun _ => rfl⟩
instance {m : ℕ} : LawfulReadout (Vector Bool m) := ⟨fun _ => rfl⟩

theorem ofBits_bits [Readout α] [LawfulReadout α] (a : α) :
    Readout.ofBits (Readout.bits a) = some a := by
  have h : (Readout.bits a).length = Readout.width α := bits_length a
  rw [Readout.ofBits, dite_eq_left h]
  exact LawfulReadout.decode_encode a

instance [Readout α] [Readout β] [LawfulReadout α] [LawfulReadout β] : LawfulReadout (α × β) where
  decode_encode p := by
    have la := bits_length p.1
    have both : (Readout.encode p).toArray.toList = Readout.bits p.1 ++ Readout.bits p.2 := by
      change (Readout.encode p.1 ++ Readout.encode p.2).toArray.toList = _
      simp [Readout.bits]
    change (do
      let xs := (Readout.encode p).toArray.toList
      return (← Readout.ofBits (xs.take (Readout.width α)), ← Readout.ofBits (xs.drop (Readout.width α)))) = _
    simp only [both, ← la, List.take_left, List.drop_left, ofBits_bits]
    rfl

instance [Readout α] [LawfulReadout α] : LawfulReadout (Option α) where
  decode_encode
    | none => by
      change (do
        let flag :: tail := (Vector.replicate (1 + Readout.width α) false).toArray.toList | none
        if flag then return some (← Readout.ofBits (α := α) tail)
        guard (tail.all (!·))
        return none) = _
      simp [Nat.add_comm 1, List.replicate_succ]
    | some a => by
      have bits : (#v[true] ++ Readout.encode a).toArray.toList = true :: Readout.bits a := by simp [Readout.bits]
      change (do
        let flag :: tail := (#v[true] ++ Readout.encode a).toArray.toList | none
        if flag then return some (← Readout.ofBits (α := α) tail)
        guard (tail.all (!·))
        return none) = _
      rw [bits]
      simp only [ofBits_bits]
      rfl

/-- The word of a path is decoded to the value of the source program. -/
theorem restore_value [Readout α] [LawfulReadout α] {p : Dynamic.Path n} {o : Outcome n α}
    (h : Represents p o) :
    Readout.restore α ((List.range (Readout.width α)).map p.bits) = .ok o.value := by
  rw [h.2]
  unfold Readout.restore
  simp [bits_length, ofBits_bits]
  rfl

/-! ## The emitted program -/

/-- A result of the source and a path of the device program. The state is
    embedded into the physical register, and the public bits agree. -/
def Emitted [Readout α] {m : ℕ} (o : Outcome n α) (q : Dynamic.Path m) : Prop :=
  ∃ logical : Dynamic.Path n, Represents logical o ∧ Routing.Transport.Matches logical q

theorem emitted_paths [Readout α] {c : Circuit α} {cfg : Config} {p : Checked} (direct : Direct c)
    (compiled : compile c cfg = .ok p) {θ : String → ℝ} {start : Dynamic.Path n} {m : ℕ}
    {device : List (Dynamic.Path m)} (h : List.Forall₂ Routing.Transport.Matches
      (Dynamic.walk p.flow θ p.flow.blocks.size (p.flow.blocks.size-1) start) device) :
    List.Forall₂ Emitted (denote θ cfg.params c 0 start.state) device := by
  have source := compile_walk direct compiled θ start
  revert h source
  generalize Dynamic.walk p.flow θ p.flow.blocks.size (p.flow.blocks.size-1) start = middle
  generalize denote θ cfg.params c 0 start.state = outcomes
  intro h source
  induction source generalizing device with
  | nil => cases h; exact .nil
  | cons r _ ih =>
    cases h with
    | cons m rest => exact .cons ⟨_,r,m⟩ (ih rest)

/-- From the source to the published device program with an exact scalar. -/
theorem rebuild_source [Readout α] {c : Circuit α} {cfg : Config} {p : Checked} (direct : Direct c)
    (compiled : compile c cfg = .ok p) {s : Target.Check.Proposal} {r : Target.Check.Output}
    (ok : Target.Check.rebuild p s = .ok r) :
    ∃ env, IR.environment {params := cfg.params} s.bindings = .ok env ∧
      ∃ entry : Fin p.flow.qubits ↪ Fin r.candidate.native.ctx.n,
        Routing.Transport.Frame s.placement entry ∧
        ∀ start : Dynamic.Path p.flow.qubits,
          List.Forall₂ Emitted (denote (OpenQASM.Kingston.assignment env) cfg.params c 0 start.state)
            (Target.Check.executeProgram r p.flow.blocks.size (p.flow.blocks.size-1)
              (Routing.Transport.embed entry start)) := by
  obtain ⟨_,_,params,_⟩ := compile_sound direct compiled
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,env,he,_,entry,frame,paths⟩ := Target.Check.rebuild_sound ok
  exact ⟨env, params ▸ he, entry, frame, fun start => emitted_paths direct compiled (paths _ _ start)⟩

/-- The same for standalone output with an unobservable global phase. -/
theorem rebuild_source_projective [Readout α] {c : Circuit α} {cfg : Config} {p : Checked}
    (direct : Direct c) (compiled : compile c cfg = .ok p) {s : Target.Check.Proposal} {keep : ℕ}
    {o : Target.Projective.Output} (ok : Target.Projective.rebuild p s keep = .ok o) :
    ∃ env, IR.environment {params := cfg.params} s.bindings = .ok env ∧
      ∃ entry : Fin p.flow.qubits ↪ Fin o.result.candidate.native.ctx.n,
        Routing.Transport.Frame s.placement entry ∧
        ∀ start : Dynamic.Path p.flow.qubits,
          List.Forall₂ Emitted (denote (OpenQASM.Kingston.assignment env) cfg.params c 0 start.state)
            (Target.Check.executeProgram o.result p.flow.blocks.size (p.flow.blocks.size-1)
              (Routing.Transport.embed entry start)) := by
  obtain ⟨_,_,params,_⟩ := compile_sound direct compiled
  obtain ⟨_,_,_,_,_,_,_,env,he,entry,_,frame,_,_,paths⟩ := Target.Projective.rebuild_sound ok
  exact ⟨env, params ▸ he, entry, frame, fun start => emitted_paths direct compiled (paths _ _ start).1⟩

end LLVQM.Source
