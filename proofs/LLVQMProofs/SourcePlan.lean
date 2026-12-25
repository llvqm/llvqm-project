import LLVQMProofs.Source

/-! The compiler first builds a tree. Its result references are positions in
    the bits observed on the current path. -/
noncomputable section
namespace LLVQM.Compiler
open Quantum Source
variable {n : ℕ} {α : Type}

abbrev Code.ops (c : Code) : List Op := c.map Prod.fst

def readBit (bits : List Bool) (v : Int) : Bool :=
  if v < 0 then decide (v = -2) else bits.getD v.toNat false

def Plan.run (θ : String → ℝ) (params : List String) : Plan → Trace n → List (Trace n)
  | .ret ops output, r => (Source.run θ params ops.ops r).map fun t => (t.1, output.map (readBit t.2))
  | .fork ops slot yes no, r => (Source.run θ params ops.ops r).flatMap fun t =>
    if t.2.getD slot false then yes.run θ params t else no.run θ params t
  | .join ops slot yes no rest, r => (Source.run θ params ops.ops r).flatMap fun t =>
    (Source.run θ params (if t.2.getD slot false then yes.ops else no.ops) t).flatMap (rest.run θ params)

/-- Every reference is defined, and every output has the same width. -/
def Plan.Valid (width : ℕ) : ℕ → Plan → Prop
  | j, .ret ops output => output.length = width ∧
    ∀ v ∈ output, v < 0 ∨ v.toNat < j + results ops.ops
  | j, .fork ops slot yes no => slot < j + results ops.ops ∧
    yes.Valid width (j + results ops.ops) ∧ no.Valid width (j + results ops.ops)
  | j, .join ops slot yes no rest => slot < j + results ops.ops ∧
    results yes.ops = 0 ∧ results no.ops = 0 ∧ rest.Valid width (j + results ops.ops)

@[simp] theorem readBit_constant (bits : List Bool) (b : Bool) : readBit bits (constant b) = b := by
  cases b <;> simp [readBit, constant]

@[simp] theorem readBit_slot (bits : List Bool) (i : ℕ) :
    readBit bits (Int.ofNat i) = bits.getD i false := by
  simp [readBit]

theorem constant_neg (b : Bool) : constant b < 0 := by cases b <;> decide

theorem guard_some {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by
  by_cases h : p <;> simp [guard, h]

theorem sameCode_sound {xs ys rev zs : Code} (h : sameCode xs ys rev = some zs) :
    zs.ops = rev.ops.reverse ++ xs.ops ∧ ys.ops = xs.ops := by
  induction xs generalizing ys rev with
  | nil =>
    cases ys with
    | nil => cases h; simp [Code.ops]
    | cons => simp [sameCode] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [sameCode] at h
    | cons y ys =>
      obtain ⟨x,a⟩ := x
      obtain ⟨y,b⟩ := y
      rw [sameCode] at h
      split at h
      case isFalse => contradiction
      rename_i e
      obtain rfl := beq_iff_eq.mp e
      obtain ⟨u,v⟩ := ih h
      exact ⟨by simpa [Code.ops] using u, by simpa [Code.ops] using v⟩

theorem project_sound {slot : ℕ} {xs ys rev zs : List Int} (h : project slot xs ys rev = some zs) :
    zs.length = rev.length + xs.length ∧
    (∀ v ∈ zs, v ∈ rev ∨ v ∈ xs ∨ v = Int.ofNat slot) ∧
    ∀ bits : List Bool, zs.map (readBit bits) = rev.reverse.map (readBit bits) ++
      (if bits.getD slot false then xs else ys).map (readBit bits) := by
  induction xs generalizing ys rev with
  | nil =>
    cases ys with
    | nil => cases h; simp; tauto
    | cons => simp [project] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [project] at h
    | cons y ys =>
      rw [project] at h
      split at h
      · rename_i e
        obtain rfl := beq_iff_eq.mp e
        obtain ⟨l,m,r⟩ := ih h
        refine ⟨by simp at l ⊢; omega, fun v hv => ?_, fun bits => ?_⟩
        · have := m v hv
          simp only [List.mem_cons] at this ⊢
          tauto
        · rw [r]
          split <;> simp
      split at h
      · rename_i e
        simp only [Bool.and_eq_true, beq_iff_eq] at e
        obtain ⟨rfl,rfl⟩ := e
        obtain ⟨l,m,r⟩ := ih h
        refine ⟨by simp at l ⊢; omega, fun v hv => ?_, fun bits => ?_⟩
        · have := m v hv
          simp only [List.mem_cons] at this ⊢
          tauto
        · rw [r]
          have t : readBit bits (-2) = true := by simp [readBit]
          have f : readBit bits (-1) = false := by simp [readBit]
          rw [List.reverse_cons, List.map_append, List.map_singleton, readBit_slot]
          cases bits.getD slot false <;> simp [t, f]
      · contradiction

section
variable (θ : String → ℝ) (params : List String)

theorem Plan.run_withCode (p : Plan) (ops : Code) (r : Trace n) :
    (p.withCode ops).run θ params r =
      (Source.run θ params ops.ops r).flatMap ((p.withCode []).run θ params) := by
  cases p <;> simp [Plan.withCode, Plan.run, Source.run, Code.ops, List.map_eq_flatMap]

theorem Plan.withCode_code (p : Plan) : p.withCode p.code = p := by cases p <;> rfl

theorem Plan.withCode_twice (p : Plan) (a b : Code) : (p.withCode a).withCode b = p.withCode b := by
  cases p <;> rfl

theorem Plan.valid_withCode {width j : ℕ} {p : Plan} {ops : Code} :
    (p.withCode ops).Valid width j ↔ (p.withCode []).Valid width (j + results ops.ops) := by
  cases p <;> simp [Plan.withCode, Plan.Valid, Code.ops]

theorem merge_sound {slot width : ℕ} : ∀ {p q m : Plan} {j : ℕ}, merge slot p q = some m →
    slot < j → p.Valid width j → m.Valid width j ∧ ∀ r : Trace n, r.2.length = j →
      m.run θ params r = if r.2.getD slot false then p.run θ params r else q.run θ params r := by
  intro p
  induction p with
  | ret a xs =>
    intro q m j h hs v
    cases q with
    | ret b ys =>
      simp only [merge, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨c,hc,out,ho,rfl⟩ := h
      obtain ⟨c1,c2⟩ := sameCode_sound hc
      obtain ⟨o1,o2,o3⟩ := project_sound ho
      simp only [Code.ops, List.map_nil, List.reverse_nil, List.nil_append] at c1 c2
      refine ⟨⟨by simpa [v.1] using o1, fun w hw => ?_⟩, fun r hr => ?_⟩
      · rw [Code.ops, c1]
        rcases o2 w hw with h|h|rfl
        · simp at h
        · exact v.2 w h
        · right; simp; omega
      · simp only [Plan.run, Code.ops, c1, c2]
        split <;> rename_i b <;> apply List.map_congr_left <;> intro t ht <;>
          simp only [o3, run_getD θ params ht (hr ▸ hs), b, Bool.false_eq_true, ↓reduceIte, List.reverse_nil, List.map_nil,
            List.nil_append]
    | _ => simp [merge] at h
  | fork a i l r il ir =>
    intro q m j h hs v
    cases q with
    | fork b k u w =>
      simp only [merge, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        guard_some, beq_iff_eq, exists_const] at h
      obtain ⟨rfl,c,hc,x,hx,y,hy,rfl⟩ := h
      obtain ⟨c1,c2⟩ := sameCode_sound hc
      simp only [List.reverse_nil, Code.ops, List.map_nil, List.nil_append] at c1 c2
      obtain ⟨v1,v2,v3⟩ := v
      obtain ⟨x1,x2⟩ := il hx (by omega) v2
      obtain ⟨y1,y2⟩ := ir hy (by omega) v3
      refine ⟨by simpa only [Plan.Valid, Code.ops, c1] using ⟨v1,x1,y1⟩, fun t ht => ?_⟩
      simp only [Plan.run, Code.ops, c1, c2]
      split <;> rename_i d <;> apply List.flatMap_congr <;> intro z hz <;>
        have len := run_length θ params hz <;> have same := run_getD θ params hz (ht ▸ hs) false <;>
        rw [x2 z (by rw [len, ht]), y2 z (by rw [len, ht]), same] <;> simp only [d, Bool.false_eq_true, ↓reduceIte]
    | _ => simp [merge] at h
  | join a i l r rest ih =>
    intro q m j h hs v
    cases q with
    | join b k u w tail =>
      simp only [merge, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        guard_some, beq_iff_eq, exists_const] at h
      obtain ⟨rfl,c,hc,x,hx,y,hy,z,hz,rfl⟩ := h
      obtain ⟨c1,c2⟩ := sameCode_sound hc
      obtain ⟨x1,x2⟩ := sameCode_sound hx
      obtain ⟨y1,y2⟩ := sameCode_sound hy
      simp only [List.reverse_nil, Code.ops, List.map_nil, List.nil_append] at c1 c2 x1 x2 y1 y2
      obtain ⟨v1,v2,v3,v4⟩ := v
      obtain ⟨z1,z2⟩ := ih hz (by omega) v4
      refine ⟨by simpa only [Plan.Valid, Code.ops, c1, x1, y1] using ⟨v1,v2,v3,z1⟩, fun t ht => ?_⟩
      simp only [Plan.run, Code.ops, c1, c2, x1, x2, y1, y2]
      have main : ∀ s ∈ Source.run θ params (a.map Prod.fst) t, ∀ e ∈
          Source.run θ params (if s.2.getD i false then l.map Prod.fst else r.map Prod.fst) s,
          Plan.run θ params z e = if t.2.getD slot false then rest.run θ params e else tail.run θ params e := by
        intro s hs' e he
        have l1 := run_length θ params hs'
        have l2 := run_length θ params he
        have quiet : results (if s.2.getD i false then l.map Prod.fst else r.map Prod.fst) = 0 := by
          split
          · exact v2
          · exact v3
        rw [z2 e (by rw [l2, l1, quiet, ht]; rfl), run_getD θ params he (by omega),
          run_getD θ params hs' (by omega)]
      split <;> rename_i d <;> apply List.flatMap_congr <;> intro s hs' <;>
        apply List.flatMap_congr <;> intro e he <;> rw [main s hs' e he] <;> simp only [d, Bool.false_eq_true, ↓reduceIte]
    | _ => simp [merge] at h

theorem commonTail_sound (xs ys shared : Code) :
    ∃ k, k ≤ xs.length ∧ k ≤ ys.length ∧ (commonTail xs ys shared).length = k + shared.length ∧
      (commonTail xs ys shared).ops = (Code.ops (xs.take k)).reverse ++ shared.ops ∧
      Code.ops (ys.take k) = Code.ops (xs.take k) := by
  induction xs generalizing ys shared with
  | nil => exact ⟨0, by simp [commonTail]⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨0, by simp [commonTail]⟩
    | cons y ys =>
      obtain ⟨x,s⟩ := x
      obtain ⟨y,t⟩ := y
      rw [commonTail]
      split
      · rename_i e
        obtain rfl := beq_iff_eq.mp e
        obtain ⟨k,h1,h2,h3,h4,h5⟩ := ih ys ((x,sharedSite s t) :: shared)
        refine ⟨k+1, by simpa using h1, by simpa using h2, by rw [h3]; simp; omega, ?_, ?_⟩
        · rw [h4]; simp [Code.ops]
        · simpa [Code.ops] using h5
      · exact ⟨0, by simp⟩

theorem commonSuffix_sound {xs ys l r shared : Code} (h : commonSuffix xs ys = (l,r,shared)) :
    xs.ops = l.ops ++ shared.ops ∧ ys.ops = r.ops ++ shared.ops := by
  obtain ⟨k,h1,h2,h3,h4,h5⟩ := commonTail_sound xs.reverse ys.reverse []
  simp only [commonSuffix, Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  simp only [List.length_nil, add_zero, Code.ops, List.map_nil, List.append_nil, List.length_reverse] at *
  rw [h3, h4]
  constructor
  · rw [List.take_reverse, List.map_reverse, List.reverse_reverse, ← List.map_append, List.take_append_drop]
  · rw [← h5, List.take_reverse, List.map_reverse, List.reverse_reverse, ← List.map_append,
      List.take_append_drop]

theorem quiet_results {ops : Code}
    (h : ¬ops.any (fun (op,_) => op.name == "measure" || op.name == "reset") = true) :
    results ops.ops = 0 := by
  simp only [results, Code.ops, List.countP_eq_zero, List.mem_map, List.any_eq_true, not_exists, not_and] at h ⊢
  rintro op ⟨a,ha,rfl⟩ hm
  exact h a ha (by simp [hm])

theorem branch_sound {ops : Code} {slot width j : ℕ} {yes no : Plan} (hj : j + results ops.ops = slot+1)
    (hy : yes.Valid width (slot+1)) (hn : no.Valid width (slot+1)) :
    (branch ops slot yes no).Valid width j ∧ ∀ r : Trace n, r.2.length = j →
      (branch ops slot yes no).run θ params r = (Plan.fork ops slot yes no).run θ params r := by
  have plain : (Plan.fork ops slot yes no).Valid width j := ⟨by omega, hj ▸ hy, hj ▸ hn⟩
  unfold branch
  rcases e : commonSuffix yes.code no.code with ⟨l,r,shared⟩
  dsimp only
  split
  · exact ⟨plain, fun _ _ => rfl⟩
  rename_i quiet
  split
  · exact ⟨plain, fun _ _ => rfl⟩
  rename_i rest hm
  have quiet := quiet_results quiet
  simp only [Code.ops, List.map_append, results_append, Nat.add_eq_zero_iff] at quiet
  obtain ⟨ql,qr⟩ := quiet
  obtain ⟨sl,sr⟩ := commonSuffix_sound e
  have hy' : (yes.withCode []).Valid width (slot + 1 + results shared.ops) := by
    have := (Plan.valid_withCode (ops := yes.code)).mp (by rwa [Plan.withCode_code])
    rwa [sl, results_append, ql, Nat.zero_add] at this
  obtain ⟨vm,rm⟩ := merge_sound (n := n) θ params hm (by omega) hy'
  have rv : rest.withCode [] = rest := by
    cases yes <;> cases no <;>
      simp [Plan.withCode, merge, sameCode, Option.bind_eq_some_iff] at hm <;> grind [Plan.withCode]
  -- Both arms continue with the shared instructions and the merged plan.
  have arm (t : Trace n) (ht : t.2.length = slot+1) (c : Code) (qc : results c.ops = 0) :
      (Source.run θ params c.ops t).flatMap ((rest.withCode shared).run θ params) =
        if t.2.getD slot false then
          (Source.run θ params (c.ops ++ shared.ops) t).flatMap ((yes.withCode []).run θ params)
        else (Source.run θ params (c.ops ++ shared.ops) t).flatMap ((no.withCode []).run θ params) := by
    rw [run_append]
    have : ∀ u ∈ Source.run θ params c.ops t, (rest.withCode shared).run θ params u =
        (Source.run θ params shared.ops u).flatMap (if t.2.getD slot false then
          (yes.withCode []).run θ params else (no.withCode []).run θ params) := by
      intro u hu
      rw [Plan.run_withCode, rv]
      apply List.flatMap_congr
      intro v hv
      have lu := run_length θ params hu
      have lv := run_length θ params hv
      rw [rm v (by omega), run_getD θ params hv (by omega), run_getD θ params hu (by omega)]
      split <;> rfl
    rw [List.flatMap_congr this]
    split <;> simp only [List.flatMap_assoc]
  have whole (p : Plan) (c : Code) (h : p.code.ops = c.ops ++ shared.ops) (t : Trace n) :
      p.run θ params t = (Source.run θ params (c.ops ++ shared.ops) t).flatMap
        ((p.withCode []).run θ params) := by
    conv_lhs => rw [← Plan.withCode_code p, Plan.run_withCode, h]
  have join (t : Trace n) (ht : t.2.length = slot+1) :
      (Source.run θ params (if t.2.getD slot false then l.ops else r.ops) t).flatMap
        ((rest.withCode shared).run θ params) =
      if t.2.getD slot false then yes.run θ params t else no.run θ params t := by
    split <;> rename_i b
    · rw [arm t ht l ql, ite_eq_left b, whole yes l sl]
    · rw [arm t ht r qr, ite_eq_right b, whole no r sr]
  split
  · rename_i empty
    simp only [Bool.and_eq_true, List.isEmpty_iff] at empty
    obtain ⟨rfl,rfl⟩ := empty
    refine ⟨?_, fun t ht => ?_⟩
    · rw [Plan.valid_withCode, rv]
      simp only [Code.ops, List.map_append, results_append]
      rwa [← Nat.add_assoc, hj]
    · rw [Plan.run_withCode, rv]
      simp only [Code.ops, List.map_append]
      rw [run_append, List.flatMap_assoc, Plan.run]
      apply List.flatMap_congr
      intro u hu
      have := run_length θ params hu
      have same : (if u.2.getD slot false then Code.ops [] else Code.ops []) = [] := by split <;> rfl
      rw [← join u (by rw [this, ht]; exact hj), same, Source.run, List.flatMap_singleton,
        Plan.run_withCode, rv]
  · refine ⟨⟨by omega, ql, qr, ?_⟩, fun t ht => ?_⟩
    · rw [hj, Plan.valid_withCode, rv]
      exact vm
    · rw [Plan.run, Plan.run]
      apply List.flatMap_congr
      intro u hu
      have := run_length θ params hu
      exact join u (by omega)

theorem bindM {β γ : Type} {x : M β} {f : β → M γ} {s : Build} {y : γ × Build}
    (h : (x >>= f) s = .ok y) : ∃ a t, x s = .ok (a,t) ∧ f a t = .ok y := by
  change (x s >>= fun p => f p.1 p.2) = .ok y at h
  cases hx : x s with
  | error => rw [hx] at h; contradiction
  | ok p => rw [hx] at h; exact ⟨p.1,p.2,rfl,h⟩

theorem perform_slot (op : Op) (slot : ℕ) (r : Trace n) :
    perform θ params {op with slot} r = perform θ params op r := by
  by_cases h : op.name = "measure"
  · rw [perform_measure θ params h, perform_measure θ params (op := {op with slot}) h]
  · obtain ⟨f,hf⟩ := step_quiet (n := n) θ params h
    have := hf op.slot ⟨r.1, fun _ => false⟩
    simp only [perform, hf slot, h]
    exact congrArg (List.map _) this.symm

theorem run_single (op : Op) (r : Trace n) : Source.run θ params [op] r = perform θ params op r := by
  simp [Source.run]

theorem run_observations (qs : List ℕ) (id : ℕ) (site : Site) (r : Trace n) :
    Source.run θ params (Code.ops ((qs.zipIdx id).map fun (q,slot) => (Op.mk "measure" [q] [] slot, site))) r =
      Source.run θ params (qs.map observation) r := by
  induction qs generalizing id r with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.zipIdx_cons, List.map_cons, Code.ops, Source.run] at ih ⊢
    rw [← perform_slot θ params (observation q) id]
    exact List.flatMap_congr fun t _ => ih (id+1) t

theorem results_reverse (rev : Code) : results (Code.ops rev.reverse) = results rev.ops := by
  simp [results, Code.ops, List.map_reverse]

theorem bits_length [Readout α] (x : α) : (Readout.bits x).length = Readout.width α := by
  simp [Readout.bits]

theorem direct_width [Readout α] {m : ℕ} {direct : Vector Bool m = α}
    (h : ∀ v : Vector Bool m, Readout.bits (cast direct v) = v.toList) : m = Readout.width α := by
  simpa [bits_length] using (congrArg List.length (h (Vector.replicate m false))).symm

/-- Reading the plan of an accepted program gives the paths of the program,
    after the instructions already pending in `rev`. -/
theorem expand_sound [Readout α] (c : Circuit α) : ∀ {k id : ℕ} {rev : Code} {s s' : Build} {plan : Plan},
    Direct c → expand c k id rev s = .ok (plan,s') →
    (∃ w v, s' = {s with wires := w, visits := v} ∧ (k ≤ s.wires → w = max s.wires (allocation c k))) ∧
    ∀ j, j + results rev.ops = id → plan.Valid (Readout.width α) j ∧
      ∀ r : Trace n, r.2.length = j → plan.run θ params r =
        (Source.run θ params (Code.ops rev.reverse) r).flatMap fun t =>
          (denote θ params c k t.1).map fun o => (o.state, Readout.bits o.value) := by
  induction c with
  | done v =>
    intro k id rev s s' plan _ ok
    cases ok
    refine ⟨⟨s.wires,s.visits,rfl,by simp [allocation]⟩, fun j hj => ⟨⟨by simp [bits_length], ?_⟩, fun r hr => ?_⟩⟩
    · intro w hw
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hw
      exact Or.inl (constant_neg b)
    · have same : ∀ bits : List Bool, readBit bits ∘ constant = fun b => b := fun bits => funext fun b => by simp
      simp only [Plan.run, denote, List.map_cons, List.map_nil, List.map_map, same, List.map_id']
      exact List.map_eq_flatMap
  | fail => intro k id rev s s' plan _ ok; cases ok
  | alloc f ih =>
    intro k id rev s s' plan direct ok
    rw [expand] at ok
    obtain ⟨_,t,ht,ok⟩ := bindM ok
    cases ht
    obtain ⟨⟨w,v,rfl,hw⟩,h⟩ := ih ⟨k⟩ (direct ⟨k⟩) ok
    refine ⟨⟨w,v,rfl,fun hk => ?_⟩, h⟩
    rw [hw (by simp)]
    simp only [allocation]
    have := allocation_le (f ⟨k⟩) (k+1)
    omega
  | step op c site ih =>
    intro k id rev s s' plan direct ok
    simp only [expand] at ok
    split at ok
    · cases ok
    obtain ⟨hw,h⟩ := ih direct ok
    refine ⟨hw, fun j hj => ?_⟩
    have count : j + results (Code.ops ((op,site) :: rev)) = if op.name == "measure" then id+1 else id := by
      rw [← hj]
      simp only [Code.ops, List.map_cons, results, List.countP_cons]
      split <;> omega
    obtain ⟨hv,hr⟩ := h j count
    refine ⟨hv, fun r hl => ?_⟩
    rw [hr r hl]
    simp only [Code.ops, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, run_append,
      List.flatMap_assoc, run_single, denote, List.map_flatMap]
    apply List.flatMap_congr
    intro t _
    rw [show perform θ params op t = _ from perform_env θ params op t.1 t.2, List.flatMap_map]
  | sample q f site ih =>
    intro k id rev s s' plan direct ok
    simp only [expand] at ok
    split at ok
    · cases ok
    obtain ⟨u,t,ht,ok⟩ := bindM ok
    cases ht
    split at ok
    · cases ok
    obtain ⟨_,t,ht,ok⟩ := bindM ok
    cases ht
    obtain ⟨yes,s1,hy,ok⟩ := bindM ok
    obtain ⟨no,s2,hn,ok⟩ := bindM ok
    cases ok
    obtain ⟨⟨w1,v1,rfl,hw1⟩,y⟩ := ih true (direct true) hy
    obtain ⟨⟨w2,v2,rfl,hw2⟩,z⟩ := ih false (direct false) hn
    refine ⟨⟨w2,v2,rfl,fun hk => ?_⟩, fun j hj => ?_⟩
    · have a := hw1 hk
      simp only at a hw2
      have b := hw2 (by omega)
      simp only [allocation]
      omega
    obtain ⟨vy,ry⟩ := y (id+1) (by simp)
    obtain ⟨vn,rn⟩ := z (id+1) (by simp)
    have count : j + results (Code.ops ((Op.mk "measure" [q] [] id, site) :: rev).reverse) = id+1 := by
      rw [results_reverse, ← hj]
      simp only [Code.ops, List.map_cons, results, List.countP_cons]
      simp
      omega
    obtain ⟨v,h⟩ := branch_sound (n := n) θ params count vy vn
    refine ⟨v, fun r hl => ?_⟩
    rw [h r hl]
    simp only [Plan.run, Code.ops, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, run_append,
      List.flatMap_assoc, run_single, denote, List.map_flatMap]
    apply List.flatMap_congr
    intro t mem
    have len : t.2.length = id := by
      have := run_length θ params mem
      rw [this, hl, ← hj]
      exact congrArg _ (results_reverse rev)
    rw [perform_measure θ params rfl]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have bit (b : Bool) : (t.2 ++ [b]).getD id false = b := by
      rw [← len, List.getD_eq_getElem?_getD]; simp
    simp only [bit, Bool.false_eq_true, ↓reduceIte]
    rw [ry _ (by simp [len]), rn _ (by simp [len])]
    simp [Source.run, Code.ops]
  | @terminal n' m qs layout direct site =>
    intro k id rev s s' plan hd ok
    simp only [expand] at ok
    split at ok
    · cases ok
    cases ok
    change ∀ v : Vector Bool m, Readout.bits (cast direct v) = v.toList at hd
    have width := direct_width hd
    refine ⟨⟨s.wires,s.visits,rfl,by simp [allocation]⟩, fun j hj => ?_⟩
    have count : results (Code.ops ((qs.toList.zipIdx id).map fun (q,slot) => (Op.mk "measure" [q] [] slot, site))) = n' := by
      simp only [results, Code.ops, List.map_map]
      rw [List.countP_eq_length.mpr (by simp only [List.mem_map]; rintro _ ⟨_,_,rfl⟩; rfl)]
      simp
    refine ⟨⟨by simp [width], fun v hv => ?_⟩, fun r hl => ?_⟩
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
      cases b with
      | fixed b => exact Or.inl (constant_neg b)
      | measured i =>
        right
        simp only [Code.ops, List.map_append, results_append] at count ⊢
        rw [count, ← hj, ← results_reverse]
        simp only [Code.ops]
        have := i.isLt
        simp
        omega
    · simp only [Plan.run, Code.ops, List.map_append, run_append, denote, List.map_map, List.map_flatMap]
      apply List.flatMap_congr
      intro t mem
      have len : t.2.length = id := by
        have := run_length θ params mem
        rw [this, hl, ← hj]
        exact congrArg _ (results_reverse rev)
      have := run_observations θ params qs.toList id site t
      simp only [Code.ops, List.map_map] at this
      rw [this, show Source.run θ params (qs.toList.map observation) t = _ from
        run_env θ params _ t.1 t.2, List.map_map]
      apply List.map_congr_left
      intro u _
      simp only [Function.comp_apply, hd, Vector.toList_map, Prod.mk.injEq, true_and]
      apply List.map_congr_left
      intro b _
      cases b with
      | fixed b => simp
      | measured i =>
        simp only [Function.comp_apply, readBit_slot, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left]
  | @recorded m code padding direct =>
    intro k id rev s s' plan hd ok
    simp only [expand] at ok
    cases bad : code.find? (fun (op,_) => op.wires.any (· >= k)) with
    | some a => rw [bad] at ok; cases ok
    | none =>
    rw [bad] at ok
    cases ok
    change ∀ v : Vector Bool m, Readout.bits (cast direct v) = v.toList at hd
    have width := direct_width hd
    refine ⟨⟨s.wires,s.visits,rfl,by simp [allocation]⟩, fun j hj => ?_⟩
    have count : code.countP (fun (op,_) => op.name == "measure") = results (Code.ops code) := by
      simp [results, Code.ops, List.countP_map, Function.comp_def]
    rw [count]
    refine ⟨⟨by simp [width], fun v hv => ?_⟩, fun r hl => ?_⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      split
      · right
        simp only [Code.ops, List.map_append, results_append]
        rw [← hj, ← results_reverse]
        simp only [Code.ops] at *
        simp
        omega
      · exact Or.inl (constant_neg padding)
    · simp only [Plan.run, Code.ops, List.map_append, run_append, denote, List.map_map, List.map_flatMap]
      apply List.flatMap_congr
      intro t mem
      have len : t.2.length = id := by
        have := run_length θ params mem
        rw [this, hl, ← hj]
        exact congrArg _ (results_reverse rev)
      rw [show Source.run θ params (code.map Prod.fst) t = _ from
        run_env θ params _ t.1 t.2, List.map_map]
      apply List.map_congr_left
      intro u hu
      have lu : u.2.length = results (List.map Prod.fst code) := by simpa using run_length θ params hu
      simp only [Function.comp_apply, hd, Prod.mk.injEq, true_and]
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, Vector.getElem_toList, Vector.getElem_ofFn,
          Function.comp_apply, List.getD_eq_getElem?_getD]
        split
        · rw [readBit_slot, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), len,
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by omega)]
          rfl
        · rw [readBit_constant, List.getElem?_eq_none (by omega)]
          rfl

end
end LLVQM.Compiler
