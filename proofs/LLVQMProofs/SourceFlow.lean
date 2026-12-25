import LLVQMProofs.SourcePlan

/-! From the compiler's tree to numbered blocks. Result slots in blocks are
    global. `Agree` relates them to the positions of bits on a path. -/
noncomputable section
namespace LLVQM.Compiler
open Quantum Source
variable {n : ℕ} {α : Type}
variable (θ : String → ℝ) (params : List String)

def Agree (ids : Array Nat) (p : Dynamic.Path n) (t : Trace n) : Prop :=
  p.state = t.1 ∧ t.2.length = ids.size ∧ ∀ i (h : i < ids.size), p.bits ids[i] = t.2.getD i false

/-- The final state and the public word coincide. -/
def Final (width : ℕ) (p : Dynamic.Path n) (t : Trace n) : Prop :=
  p.state = t.1 ∧ (List.range width).map p.bits = t.2

theorem forall₂_flatMap {A B C D : Type} {R : A → B → Prop} {S : C → D → Prop} {xs : List A} {ys : List B}
    {f : A → List C} {g : B → List D} (h : List.Forall₂ R xs ys)
    (hf : ∀ a b, R a b → List.Forall₂ S (f a) (g b)) : List.Forall₂ S (xs.flatMap f) (ys.flatMap g) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact List.rel_append (hf _ _ h) ih

theorem number_sound (ops : List Op) (a : Numbering) (fresh : ∀ x ∈ a.ids, x < a.slots) :
    let b := ops.foldl number a
    ∃ new, b.ops = new.reverse ++ a.ops ∧ a.slots ≤ b.slots ∧ (∀ x ∈ b.ids, x < b.slots) ∧
      b.ids.size = a.ids.size + results ops ∧
      ∀ (p : Dynamic.Path n) (t : Trace n), Agree a.ids p t →
        List.Forall₂ (Agree b.ids) (Dynamic.code θ params new [p]) (Source.run θ params ops t) := by
  induction ops generalizing a with
  | nil => exact ⟨[], by simp, le_refl _, fresh, rfl, fun p t h => .cons h .nil⟩
  | cons op ops ih =>
    have step : ∃ op', (number a op).ops = op' :: a.ops ∧ a.slots ≤ (number a op).slots ∧
        (∀ x ∈ (number a op).ids, x < (number a op).slots) ∧
        (number a op).ids.size = a.ids.size + results [op] ∧
        ∀ (p : Dynamic.Path n) (t : Trace n), Agree a.ids p t →
          List.Forall₂ (Agree (number a op).ids) (Dynamic.step θ params op' p) (perform θ params op t) := by
      by_cases m : op.name = "measure"
      · refine ⟨{op with slot := a.slots}, by simp [number, m], by simp [number, m], ?_,
          by simp [number, m, results], ?_⟩
        · intro x hx
          simp only [number, m, beq_self_eq_true, ↓reduceIte, Array.mem_push] at hx ⊢
          rcases hx with hx|rfl
          · exact (fresh x hx).trans (Nat.lt_succ_self _)
          · exact Nat.lt_succ_self _
        · intro p t ⟨h1,h2,h3⟩
          rw [perform_measure θ params m]
          have one (b : Bool) : Agree (number a op).ids
              ⟨(Quantum.measure (bitAt (op.wires.headD 0))).outcome p.state b, Function.update p.bits a.slots b⟩
              ((Quantum.measure (bitAt (op.wires.headD 0))).outcome t.1 b, t.2 ++ [b]) := by
            refine ⟨by rw [h1], by simp [number, m, h2], fun i hi => ?_⟩
            simp only [number, m, beq_self_eq_true, ↓reduceIte, Array.size_push] at hi ⊢
            by_cases last : i = a.ids.size
            · subst last
              rw [Array.getElem_push_eq, Function.update_self, ← h2]
              simp
            · have hi : i < a.ids.size := by omega
              have old : a.ids[i] ≠ a.slots := (fresh _ (Array.getElem_mem hi)).ne
              rw [Array.getElem_push_lt hi, Function.update_of_ne old, h3 i hi]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (h2 ▸ hi)]
          simpa [Dynamic.step, m] using List.Forall₂.cons (one true) (.cons (one false) .nil)
      · obtain ⟨f,hf⟩ := step_quiet (n := n) θ params m
        have hg : ∀ t : Trace n, perform θ params op t = [(f t.1,t.2)] := fun t => by
          simpa [perform, m] using congrArg (List.map _) (hf op.slot ⟨t.1, fun _ => false⟩)
        refine ⟨op, by simp [number, m], by simp [number, m], by simpa [number, m] using fresh,
          by simp [number, m, results], fun p t ⟨h1,h2,h3⟩ => ?_⟩
        rw [show Dynamic.step θ params op p = _ from hf op.slot p, hg]
        exact .cons ⟨by simp [h1], by simpa [number, m] using h2, by simpa [number, m] using h3⟩ .nil
    obtain ⟨op',s1,s2,s3,s4,s5⟩ := step
    obtain ⟨new,r1,r2,r3,r4,r5⟩ := ih (number a op) s3
    refine ⟨op' :: new, by rw [List.foldl_cons, r1, s1]; simp, s2.trans r2, r3, ?_, fun p t h => ?_⟩
    · rw [List.foldl_cons, r4, s4, Nat.add_assoc, ← results_append]
      rfl
    · rw [show op' :: new = [op'] ++ new from rfl, Dynamic.code_append]
      simp only [Dynamic.code, List.foldl_cons, List.foldl_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Source.run]
      have split (xs : List (Dynamic.Path n)) : new.foldl (fun ps u => ps.flatMap (Dynamic.step θ params u)) xs =
          xs.flatMap fun p => Dynamic.code θ params new [p] := by
        clear r1 r5
        induction new generalizing xs with
        | nil => simp [Dynamic.code]
        | cons u us ih =>
          rw [List.foldl_cons, ih, List.flatMap_assoc]
          apply List.flatMap_congr
          intro q _
          rw [Dynamic.code, List.foldl_cons, ih]
          simp
      rw [split]
      exact forall₂_flatMap (s5 p t h) r5

/-- Table entries name their block, and successors have smaller numbers. -/
structure Consistent (s : Build) : Prop where
  table : ∀ (b : Block) (j : ℕ), s.table[b]? = some j → s.blocks[j]? = some b
  down : ∀ (j : ℕ) (b : Block), s.blocks[j]? = some b → b.test ≠ -1 → b.one < j ∧ b.zero < j

/-- Blocks are only added. -/
structure Extends (s t : Build) : Prop where
  blocks : ∀ (j : Nat) b, s.blocks[j]? = some b → t.blocks[j]? = some b
  wires : t.wires = s.wires
  slots : s.slots ≤ t.slots

theorem Extends.refl (s : Build) : Extends s s := ⟨fun _ _ h => h, rfl, le_refl _⟩
theorem Extends.trans {s t u : Build} (a : Extends s t) (b : Extends t u) : Extends s u :=
  ⟨fun j x h => b.blocks j x (a.blocks j x h), b.wires.trans a.wires, a.slots.trans b.slots⟩
theorem Extends.size {s t : Build} (a : Extends s t) : s.blocks.size ≤ t.blocks.size := by
  by_contra h
  push Not at h
  have := a.blocks t.blocks.size _ (Array.getElem?_eq_getElem h)
  simp at this

deriving instance ReflBEq, LawfulBEq for Block

theorem intern_sound {b : Block} {sites : List Site} {s s' : Build} {i : ℕ}
    (ok : intern b sites s = .ok (i,s')) (h : Consistent s)
    (below : b.test ≠ -1 → b.one < s.blocks.size ∧ b.zero < s.blocks.size) :
    Consistent s' ∧ Extends s s' ∧ s'.blocks[i]? = some b := by
  unfold intern at ok
  obtain ⟨u,t,ht,ok⟩ := bindM ok
  cases ht
  cases found : s.table[b]? with
  | some j =>
    rw [found] at ok
    obtain ⟨_,t,ht,ok⟩ := bindM ok
    cases ht
    cases ok
    exact ⟨⟨h.table,h.down⟩, ⟨fun _ _ h => h, rfl, le_refl _⟩, h.table b _ found⟩
  | none =>
    rw [found] at ok
    simp only at ok
    generalize (if b.test ≥ 0 then 1 else 0) = cost at ok
    split at ok
    · cases ok
    obtain ⟨_,t,ht,ok⟩ := bindM ok
    cases ht
    cases ok
    have old {j : ℕ} {c : Block} (hc : s.blocks[j]? = some c) : (s.blocks.push b)[j]? = some c := by
      obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp hc
      rw [Array.getElem?_push_lt lt, ← Array.getElem?_eq_getElem lt, hc]
    refine ⟨⟨fun c j hc => ?_, fun j c hc ht => ?_⟩, ⟨fun j c => old, rfl, le_refl _⟩, by simp⟩
    · simp only [Std.HashMap.getElem?_insert] at hc
      split at hc
      · rename_i e
        cases hc
        simp [(beq_iff_eq.mp e).symm]
      · exact old (h.table c j hc)
    · simp only [Array.getElem?_push] at hc
      split at hc
      · rename_i e
        cases hc
        subst e
        exact below ht
      · exact h.down j c hc ht

/-- What a block number stands for in every flow that contains the blocks. -/
def Means (s : Build) (width i : ℕ) (ids : Array Nat) (f : Trace n → List (Trace n)) : Prop :=
  i < s.blocks.size ∧ ∀ g : Flow, g.params = params →
    (∀ (j : Nat) b, s.blocks[j]? = some b → g.blocks[j]? = some b) →
    ∀ fuel, i < fuel → ∀ (p : Dynamic.Path n) t, Agree ids p t →
      List.Forall₂ (Final width) (Dynamic.walk g θ fuel i p) (f t)

theorem Means.mono {s s' : Build} {width i : ℕ} {ids : Array Nat} {f : Trace n → List (Trace n)}
    (h : Means θ params s width i ids f) (e : Extends s s') : Means θ params s' width i ids f :=
  ⟨h.1.trans_le e.size, fun g hp hb => h.2 g hp fun j b hj => hb j b (e.blocks j b hj)⟩

theorem lt_size {xs : Array Block} {i : ℕ} {b : Block} (h : xs[i]? = some b) : i < xs.size :=
  (Array.getElem?_eq_some_iff.mp h).1

theorem quiet_code {ops : List Op} (quiet : results ops = 0) {ids : Array Nat} {p : Dynamic.Path n} {t : Trace n}
    (h : Agree ids p t) :
    List.Forall₂ (Agree ids) (Dynamic.code θ params ops [p]) (Source.run θ params ops t) := by
  induction ops generalizing p t with
  | nil => exact .cons h .nil
  | cons op ops ih =>
    rw [show op :: ops = [op] ++ ops from rfl, results_append, Nat.add_eq_zero_iff] at quiet
    have m : op.name ≠ "measure" := by
      intro m
      simp [results, m] at quiet
    obtain ⟨f,hf⟩ := step_quiet (n := n) θ params m
    have hg : perform θ params op t = [(f t.1,t.2)] := by
      simpa [perform, m] using congrArg (List.map _) (hf op.slot ⟨t.1, fun _ => false⟩)
    obtain ⟨h1,h2,h3⟩ := h
    have := ih quiet.2 (p := {p with state := f p.state}) (t := (f t.1,t.2)) ⟨by simp [h1],h2,h3⟩
    rw [Source.run, hg, List.flatMap_singleton]
    rw [Dynamic.code, List.foldl_cons, List.flatMap_singleton,
      show Dynamic.step θ params op p = _ from hf op.slot p]
    exact this

theorem arm_sound {ops : Code} {dst i width : ℕ} {s s' : Build} {ids : Array Nat}
    {f : Trace n → List (Trace n)} (ok : arm ops dst s = .ok (i,s')) (h : Consistent s)
    (quiet : results ops.ops = 0) (m : Means θ params s width dst ids f) :
    Consistent s' ∧ Extends s s' ∧
      Means θ params s' width i ids fun t => (Source.run θ params ops.ops t).flatMap f := by
  unfold arm at ok
  split at ok
  · rename_i e
    obtain rfl := List.isEmpty_iff.mp e
    cases ok
    refine ⟨h, .refl _, m.1, fun g hp hb fuel hf p t a => ?_⟩
    simpa [Source.run, Code.ops] using m.2 g hp hb fuel hf p t a
  · obtain ⟨h',e,hi⟩ := intern_sound ok h fun _ => ⟨m.1,m.1⟩
    refine ⟨h', e, lt_size hi, fun g hp hb fuel hf p t a => ?_⟩
    obtain ⟨fuel,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1, by omega⟩
    have down := (h'.down i _ hi (by simp)).1
    rw [Dynamic.walk, hb i _ hi, hp]
    refine forall₂_flatMap (quiet_code θ params quiet a) fun q u hu => ?_
    simp only [Option.getD_some]
    exact (m.mono θ params e).2 g hp hb fuel (by simp only at down; omega) q u hu

theorem emit_sound (width : ℕ) (plan : Plan) : ∀ {ids : Array Nat} {s s' : Build} {i : ℕ},
    emit plan ids s = .ok (i,s') → Consistent s → plan.Valid width ids.size → (∀ x ∈ ids, x < s.slots) →
    Consistent s' ∧ Extends s s' ∧ Means (n := n) θ params s' width i ids (plan.run θ params) := by
  induction plan with
  | ret ops output =>
    intro ids s s' i ok h valid fresh
    rw [emit] at ok
    obtain ⟨_,t,ht,ok⟩ := bindM ok
    cases ht
    obtain ⟨new,a1,a2,a3,a4,a5⟩ := number_sound (n := n) θ params ops.ops ⟨[],ids,s.slots⟩ fresh
    simp only [Plan.code] at ok
    generalize (List.map Prod.fst ops).foldl number ⟨[],ids,s.slots⟩ = a at *
    obtain ⟨_,t,ht,ok⟩ := bindM ok
    cases ht
    obtain ⟨h',e,hi⟩ := intern_sound ok ⟨h.table,h.down⟩ (by simp)
    refine ⟨h', ⟨e.blocks,e.wires,a2.trans e.slots⟩, lt_size hi, fun g hp hb fuel hf p t hpt => ?_⟩
    obtain ⟨fuel,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1, by omega⟩
    rw [Dynamic.walk, hb i _ hi, hp, Plan.run, List.map_eq_flatMap (l := Source.run θ params ops.ops t)]
    simp only [Option.getD_some, a1, List.append_nil, List.reverse_reverse, ↓reduceIte]
    refine forall₂_flatMap (a5 p t hpt) fun q u hu => .cons ?_ .nil
    obtain ⟨u1,u2,u3⟩ := hu
    refine ⟨u1, ?_⟩
    apply List.ext_getElem
    · simp [valid.1]
    · intro k h1 h2
      simp only [List.length_map, List.length_range] at h1 h2
      simp only [List.getElem_map, List.getElem_range, Dynamic.finish, List.getElem?_map,
        List.getElem?_eq_getElem h2, Option.map_some, Option.getD_some]
      have ref := valid.2 _ (List.getElem_mem h2)
      simp only at a4
      by_cases neg : output[k] < 0
      · simp [neg, readBit]
      · have lt : output[k].toNat < a.ids.size := by rw [a4]; omega
        simp only [neg, ↓reduceIte, readBit, Int.ofNat_eq_natCast, Int.toNat_natCast]
        rw [ite_eq_right (by omega), getElem!_pos a.ids _ lt, u3 _ lt]
  | fork ops slot yes no iy ino =>
    intro ids s s' i ok h valid fresh
    rw [emit] at ok
    obtain ⟨_,t,ht,ok⟩ := bindM ok
    cases ht
    obtain ⟨new,a1,a2,a3,a4,a5⟩ := number_sound (n := n) θ params ops.ops ⟨[],ids,s.slots⟩ fresh
    simp only [Plan.code] at ok
    generalize (List.map Prod.fst ops).foldl number ⟨[],ids,s.slots⟩ = a at *
    obtain ⟨_,t,ht,ok⟩ := bindM ok
    cases ht
    obtain ⟨one,s1,ho,ok⟩ := bindM ok
    obtain ⟨other,s2,hz,ok⟩ := bindM ok
    obtain ⟨v1,v2,v3⟩ := valid
    simp only at a4
    rw [← a4] at v1 v2 v3
    obtain ⟨c1,e1,m1⟩ := iy ho ⟨h.table,h.down⟩ v2 a3
    obtain ⟨c2,e2,m2⟩ := ino hz c1 v3 fun x hx => (a3 x hx).trans_le e1.slots
    have m1 := m1.mono θ params e2
    obtain ⟨h',e,hi⟩ := intern_sound ok c2 fun _ => ⟨m1.1,m2.1⟩
    have total := (e1.trans e2).trans e
    refine ⟨h', ⟨total.blocks,total.wires,a2.trans total.slots⟩, lt_size hi, fun g hp hb fuel hf p t hpt => ?_⟩
    obtain ⟨fuel,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1, by omega⟩
    have down := h'.down i _ hi (by simp)
    simp only at down
    rw [Dynamic.walk, hb i _ hi, hp, Plan.run]
    simp only [Option.getD_some, a1, List.append_nil, List.reverse_reverse]
    refine forall₂_flatMap (a5 p t hpt) fun q u hu => ?_
    have test : (a.ids[slot]! : Int) ≠ -1 ∧ (a.ids[slot]! : Int) ≠ -2 := by omega
    have bit : q.bits (a.ids[slot]! : Int).toNat = u.2.getD slot false := by
      rw [Int.toNat_natCast, getElem!_pos a.ids _ v1, hu.2.2 _ v1]
    simp only [test, bit, ↓reduceIte, false_or]
    split
    · exact (m1.mono θ params e).2 g hp hb fuel (by omega) q u hu
    · exact (m2.mono θ params e).2 g hp hb fuel (by omega) q u hu
  | join ops slot left right rest ih =>
    intro ids s s' i ok h valid fresh
    rw [emit] at ok
    obtain ⟨_,t,ht,ok⟩ := bindM ok
    cases ht
    obtain ⟨new,a1,a2,a3,a4,a5⟩ := number_sound (n := n) θ params ops.ops ⟨[],ids,s.slots⟩ fresh
    simp only [Plan.code] at ok
    generalize (List.map Prod.fst ops).foldl number ⟨[],ids,s.slots⟩ = a at *
    obtain ⟨_,t,ht,ok⟩ := bindM ok
    cases ht
    obtain ⟨tail,s1,ht,ok⟩ := bindM ok
    obtain ⟨one,s2,ho,ok⟩ := bindM ok
    obtain ⟨other,s3,hz,ok⟩ := bindM ok
    obtain ⟨v1,v2,v3,v4⟩ := valid
    simp only at a4
    rw [← a4] at v1 v4
    obtain ⟨c1,e1,m1⟩ := ih ht ⟨h.table,h.down⟩ v4 a3
    obtain ⟨c2,e2,m2⟩ := arm_sound (n := n) θ params ho c1 v2 m1
    obtain ⟨c3,e3,m3⟩ := arm_sound (n := n) θ params hz c2 v3 (m1.mono θ params e2)
    have m2 := m2.mono θ params e3
    obtain ⟨h',e,hi⟩ := intern_sound ok c3 fun _ => ⟨m2.1,m3.1⟩
    have total := ((e1.trans e2).trans e3).trans e
    refine ⟨h', ⟨total.blocks,total.wires,a2.trans total.slots⟩, lt_size hi, fun g hp hb fuel hf p t hpt => ?_⟩
    obtain ⟨fuel,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1, by omega⟩
    have down := h'.down i _ hi (by simp)
    simp only at down
    rw [Dynamic.walk, hb i _ hi, hp, Plan.run]
    simp only [Option.getD_some, a1, List.append_nil, List.reverse_reverse]
    refine forall₂_flatMap (a5 p t hpt) fun q u hu => ?_
    have test : (a.ids[slot]! : Int) ≠ -1 ∧ (a.ids[slot]! : Int) ≠ -2 := by omega
    have bit : q.bits (a.ids[slot]! : Int).toNat = u.2.getD slot false := by
      rw [Int.toNat_natCast, getElem!_pos a.ids _ v1, hu.2.2 _ v1]
    simp only [test, bit, ↓reduceIte, false_or]
    split
    · exact (m2.mono θ params e).2 g hp hb fuel (by omega) q u hu
    · exact (m3.mono θ params e).2 g hp hb fuel (by omega) q u hu

end LLVQM.Compiler
