import LLVQMProofs.Control

/-! The worklist proposes bounds. These results apply to *any* successful
    proposal, including after widening, independently of the iteration order. -/
namespace LLVQM.Control.Export
open Exact

theorem ranges_sound {p : Program} {xs : List Nat} {t : Table}
    (h : ranges p xs = .ok t) : certifies p xs t = true := by
  unfold ranges at h
  split at h
  · contradiction
  · split at h
    · cases h; assumption
    · contradiction

abbrev Fits (vs : List Value) (caps : List Nat) :=
  List.Forall₂ (fun v n => v.magnitude ≤ n) vs caps

theorem weaken {vs : List Value} {as bs : List Nat}
    (ha : Fits vs as) (hb : covers as bs = true) : Fits vs bs := by
  induction ha generalizing bs with
  | nil => cases bs <;> simp [covers] at hb; exact .nil
  | cons h _ ih =>
    cases bs with
    | nil => simp [covers] at hb
    | cons b bs =>
      simp [covers] at hb
      exact .cons (h.trans hb.2.1) (ih (by simpa [covers] using And.intro hb.1 hb.2.2))

def frame (ps : List Param) (vs : List Value) : Env :=
  fun x => ((ps.map Param.name).zip vs).lookup x

theorem frame_bound {vs : List Value} {cs : List Nat} (ps : List Param) (h : Fits vs cs) :
    Bounded (frame ps vs) (bind ps cs) := by
  induction h generalizing ps with
  | nil => simp [Bounded, frame]
  | cons h _ ih =>
    cases ps with
    | nil => simp [Bounded, frame]
    | cons p ps =>
      intro x v hx
      by_cases he : x = p.name
      · subst x
        simp [frame] at hx
        subst v
        simpa [bind] using h
      · simp [frame, List.lookup, show (x == p.name) = false by simp [he]] at hx
        simpa [bind, Std.HashMap.getD_insert, Ne.symm he] using ih ps x v hx

theorem instruction_bound {env dst : Env} {cs : Bounds} {i : Instruction} {b : Bool}
    (h : Bounded env cs) (exec : assign env b i = .ok dst) :
    Bounded dst (extend cs i) := by
  cases i with
  | compute x op args =>
    simp only [assign] at exec
    cases r : args.mapM (read env) with
    | error => rw [r] at exec; contradiction
    | ok vs =>
      rw [r] at exec
      simp only [Except.bind, Bind.bind] at exec
      cases ev : op.eval vs with
      | error => rw [ev] at exec; contradiction
      | ok v =>
        rw [ev] at exec
        cases exec
        exact h.extend (op.bound vs _ (h.args r) ev)
  | measure x q => cases exec; exact h.extend (v := .bool b) le_rfl
  | _ => cases exec; exact h

theorem block_closed {p : Program} {xs : List Nat} {t : Table} {b : Block}
    (cert : certifies p xs t = true) (mem : b ∈ p.blocks.toList) :
    invariant t b = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2 b mem

def mag (env : Env) : Operand → Nat
  | .ref x => ((env x).getD (.nat 0)).magnitude
  | .nat n => n
  | .bool _ => 0

def Holds (env : Env) (f : Fact) := mag env f.lhs + f.gap ≤ mag env f.rhs

def Facts (env : Env) (fs : List Fact) := ∀ f ∈ fs, Holds env f

structure Valid (env : Env) (s : Scope) : Prop where
  bounded : Bounded env s.caps
  facts : Facts env s.facts
  test : ∀ c, s.test = some c → ∀ b, bit env (.ref c.out) = .ok b → Holds env (c.assume b)

def Matches (vs : List Value) (r : Row) :=
  Fits vs r.caps ∧ Facts (frame r.params vs) r.facts

theorem mag_read {env : Env} {a : Operand} {v : Value} (r : read env a = .ok v) :
    mag env a = v.magnitude := by
  cases a with
  | ref x =>
    simp only [Exact.read] at r
    cases h : env x <;> rw [h] at r <;> cases r
    simp [mag,h]
  | _ => cases r; rfl

theorem mag_bound {env : Env} {caps : Bounds} (h : Bounded env caps) (a : Operand) :
    mag env a ≤ operand caps a := by
  cases a with
  | ref x =>
    cases e : env x with
    | none => simp [mag, e, Value.magnitude]
    | some v => simpa [mag,e,operand] using h x v e
  | _ => exact le_rfl

theorem tightened {env : Env} {caps : Bounds} {fs : List Fact}
    (h : Bounded env caps) (ok : Facts env fs) : Bounded env (fs.foldl tighten caps) := by
  induction fs generalizing caps with
  | nil => exact h
  | cons f fs ih =>
    refine ih ?_ (fun g mem => ok g (.tail _ mem))
    have rel := ok f (.head _)
    unfold Holds at rel
    unfold tighten
    split
    · rename_i x hx
      intro y v hv
      by_cases eq : y = x
      · subst y
        rw [hx] at rel
        rw [show mag env (.ref x) = v.magnitude by simp [mag,hv]] at rel
        rw [Std.HashMap.getD_insert_self]
        exact le_min (h x v hv) (by have := mag_bound h f.rhs; omega)
      · simpa [Std.HashMap.getD_insert, Ne.symm eq] using h y v hv
    · exact h

theorem enter_valid {vs : List Value} {r : Row} (h : Matches vs r) :
    Valid (frame r.params vs) (enter r) :=
  ⟨tightened (frame_bound r.params h.1) h.2, h.2, by simp [enter]⟩

theorem mag_write {env : Env} {x : String} {v : Value} {a : Operand} (ne : a ≠ .ref x) :
    mag (Function.update env x (some v)) a = mag env a := by
  cases a <;> simp_all [mag]

theorem kept {env : Env} {fs : List Fact} {v : Value} {x : String} (ok : Facts env fs) :
    Facts (Function.update env x (some v)) (fs.filter (independent x)) := by
  intro f mem
  simp only [List.mem_filter, independent, Bool.and_eq_true, bne_iff_ne] at mem
  unfold Holds
  rw [mag_write mem.2.1, mag_write mem.2.2]
  exact ok f mem.1

theorem read_two {env : Env} {a b : Operand} {vs : List Value}
    (r : [a,b].mapM (read env) = .ok vs) :
    ∃ u v, read env a = .ok u ∧ read env b = .ok v ∧ vs = [u,v] := by
  simp only [List.mapM_cons, List.mapM_nil] at r
  cases ea : read env a <;> cases eb : read env b <;>
    rw [ea,eb] at r <;> cases r; exact ⟨_,_,rfl,rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem advance_valid {env dst : Env} {s : Scope} {i : Instruction} {m : Bool}
    (h : Valid env s) (exec : assign env m i = .ok dst) : Valid dst (advance s i) := by
  have bd := instruction_bound h.bounded exec
  cases i with
  | measure x q =>
    cases exec
    exact ⟨bd, kept h.facts, by simp [advance]⟩
  | compute x op args =>
    simp only [assign] at exec
    cases r : args.mapM (read env) with
    | error => rw [r] at exec; contradiction
    | ok vs =>
      rw [r] at exec
      simp only [Except.bind, Bind.bind] at exec
      cases ev : op.eval vs with
      | error => rw [ev] at exec; contradiction
      | ok v =>
        rw [ev] at exec
        cases exec
        simp only [advance]
        split
        · rename_i a b
          refine ⟨bd, kept h.facts, ?_⟩
          intro c hc y test
          split at hc <;> try contradiction
          rename_i ne
          cases hc
          simp only [Bool.and_eq_true, bne_iff_ne] at ne
          obtain ⟨u,w,ha,hb,rfl⟩ := read_two r
          cases u <;> cases w <;> try contradiction
          cases ev
          simp [bit, Exact.read, Except.bind, Bind.bind, pure, Except.pure] at test
          unfold Holds
          cases y <;> simp [Comparison.assume, mag_write ne.1, mag_write ne.2,
            mag_read ha, mag_read hb, Value.magnitude] <;> simp_all
        · rename_i a
          refine ⟨bd, ?_, by simp⟩
          obtain ⟨u,w,ha,hb,rfl⟩ := read_two r
          cases hb
          cases u <;> try contradiction
          cases ev
          intro g mem
          rcases List.mem_append.mp (List.mem_of_mem_take mem) with fromOld | fromInc
          · exact kept h.facts g fromOld
          · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp fromInc
            simp only [List.mem_filter, independent, Bool.and_eq_true, bne_iff_ne,
              beq_iff_eq, decide_eq_true_eq] at hf
            have fact := h.facts f hf.1.1
            unfold Holds at fact ⊢
            rw [hf.2.1, mag_read ha] at fact
            rw [mag_write hf.1.2.2]
            refine Nat.le_trans ?_ fact
            simp [mag, Value.magnitude]
            exact hf.2.2
        · exact ⟨bd, kept h.facts, by simp⟩
  | _ => cases exec; exact h

theorem refined {env : Env} {s : Scope} {a : Operand} {b : Bool}
    (h : Valid env s) (test : bit env a = .ok b) : Valid env (refine s a b) := by
  unfold refine
  split
  · exact h
  · rename_i c hc
    split
    · rename_i eq
      rw [beq_iff_eq] at eq
      subst a
      have good : Facts env (c.assume b :: s.facts) := by
        intro f mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact h.test c hc b test
        · exact h.facts f mem
      exact ⟨tightened h.bounded good, good, by simp⟩
    · exact h

theorem mag_subst {env : Env} {args : List Operand} {vs : List Value}
    (r : args.mapM (read env) = .ok vs) (ps : List Param) (a : Operand) :
    mag (frame ps vs) a = mag env (substArg ps args a) := by
  cases a with
  | ref x =>
    induction args generalizing vs ps with
    | nil => cases r; simp [substArg, mag, frame, Value.magnitude]
    | cons a args ih =>
      rw [List.mapM_cons] at r
      cases ra : read env a with
      | error => rw [ra] at r; contradiction
      | ok v =>
        rw [ra] at r
        cases rs : args.mapM (read env) with
        | error => rw [rs] at r; contradiction
        | ok vals =>
          rw [rs] at r
          cases r
          cases ps with
          | nil => simp [substArg, mag, frame, Value.magnitude]
          | cons p ps =>
            by_cases h : x = p.name
            · subst x; simpa [mag,frame,substArg] using (mag_read ra).symm
            · simpa [mag, frame, substArg, List.lookup, show (x == p.name) = false by simp [h]] using ih rs ps
  | _ => rfl

theorem known_sound {env : Env} {s : Scope} {args : List Operand} {ps : List Param}
    {vs : List Value} {f : Fact} (h : Valid env s) (r : args.mapM (read env) = .ok vs)
    (ok : known s ps args f = true) : Holds (frame ps vs) f := by
  unfold Holds
  rw [mag_subst r, mag_subst r]
  simp only [known, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
    decide_eq_true_eq] at ok
  rcases ok with ⟨gap, eq | zero⟩ | ⟨g,mem,⟨left,right⟩,le⟩
  · simp [eq,gap]
  · have := mag_bound h.bounded (substArg ps args f.lhs)
    omega
  · have := h.facts g mem
    unfold Holds at this
    rw [← left, ← right]
    omega

/-- A concrete jump must select the arm justified by its Boolean value.
    Both values of every measurement remain possible. -/
inductive Takes (env : Env) : Terminator → Edge → Prop
  | jump (e : Edge) : Takes env (.jump e) e
  | one {c : Operand} {a b : Edge} (hc : bit env c = .ok true) : Takes env (.br c a b) a
  | zero {c : Operand} {a b : Edge} (hc : bit env c = .ok false) : Takes env (.br c a b) b

theorem edge_bound {env : Env} {s : Scope} {t : Table} {term : Terminator}
    {e : Edge} {vs : List Value} (h : Valid env s)
    (check : closed t term s [] = true) (edge : Takes env term e)
    (r : e.args.mapM (read env) = .ok vs) : Matches vs (t.getD e.target {}) := by
  have arm : ∃ dst, (e,dst) ∈ exits s term ∧ Valid env dst := by
    cases edge with
    | jump => exact ⟨_, by simp [exits], h⟩
    | one hc => exact ⟨_, by simp [exits], refined h hc⟩
    | zero hc => exact ⟨_, by simp [exits], refined h hc⟩
  obtain ⟨dst, mem, hv⟩ := arm
  rw [closed] at check
  have row := List.all_eq_true.mp check (e,dst) mem
  simp only [accepts, Bool.and_eq_true] at row
  exact ⟨weaken (hv.bounded.args r) row.1, fun _ hf =>
    known_sound hv r (List.all_eq_true.mp row.2 _ hf)⟩

theorem initial_matches {p : Program} {xs : List Nat} {t : Table} {vs : List Value}
    (cert : certifies p xs t = true) (inputs : Fits vs xs) : Matches vs (t.getD p.entry {}) := by
  simp only [certifies, Bool.and_eq_true, List.isEmpty_iff] at cert
  exact ⟨weaken inputs cert.1.1, by simp [Facts,cert.1.2]⟩

theorem block_valid {p : Program} {xs : List Nat} {t : Table} {vs : List Value} {b : Block}
    (cert : certifies p xs t = true) (mem : b ∈ p.blocks.toList)
    (matchesRow : Matches vs (t.getD b.id {})) :
    Valid (frame b.params vs) (enter (t.getD b.id {})) ∧
      closed t b.term (enter (t.getD b.id {})) b.ops = true := by
  have inv := block_closed cert mem
  simp only [invariant, Bool.and_eq_true, beq_iff_eq] at inv
  exact ⟨by rw [← inv.1.1.1]; exact enter_valid matchesRow, inv.2⟩

inductive Reaches (p : Program) (xs : List Nat) : Env → List Instruction → Terminator → Prop
  | start {b : Block} {vs : List Value} (entry : b.id = p.entry)
      (mem : b ∈ p.blocks.toList) (inputs : Fits vs xs) :
      Reaches p xs (frame b.params vs) b.ops b.term
  | step {env dst : Env} {op : Instruction} {ops : List Instruction} {term : Terminator}
      {bit : Bool} (here : Reaches p xs env (op :: ops) term)
      (exec : assign env bit op = .ok dst) : Reaches p xs dst ops term
  | jump {env : Env} {term : Terminator} {e : Edge} {vs : List Value} {b : Block}
      (here : Reaches p xs env [] term) (edge : Takes env term e)
      (r : e.args.mapM (read env) = .ok vs) (mem : b ∈ p.blocks.toList)
      (target : b.id = e.target) : Reaches p xs (frame b.params vs) b.ops b.term

theorem reachable_bound {p : Program} {xs : List Nat} {t : Table} {env : Env}
    {ops : List Instruction} {term : Terminator} (cert : certifies p xs t = true)
    (path : Reaches p xs env ops term) :
    ∃ s, Valid env s ∧ closed t term s ops = true := by
  induction path with
  | @start b vs entry mem inputs =>
    exact ⟨_, block_valid cert mem (by rw [entry]; exact initial_matches cert inputs)⟩
  | step _ exec ih =>
    obtain ⟨s, h, check⟩ := ih
    rw [closed, Bool.and_eq_true] at check
    exact ⟨_, advance_valid h exec, check.2⟩
  | @jump _ _ e vs b _ edge r mem target ih =>
    obtain ⟨s, h, check⟩ := ih
    exact ⟨_, block_valid cert mem (by rw [target]; exact edge_bound h check edge r)⟩

theorem fits_all {vs : List Value} {cs : List Nat} (h : Fits vs cs)
    (ok : cs.all (· ≤ maxNat) = true) : ∀ v ∈ vs, v.magnitude ≤ maxNat := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hm
    · exact h.trans ok.1
    · exact ih ok.2 v hm

/-- No reachable successful computation can consume or produce a Nat
    outside the uint64 domain, regardless of the number of back edges. -/
theorem no_overflow {p : Program} {xs : List Nat} {t : Table} {env : Env}
    {ops : List Instruction} {term : Terminator} {x : String} {op : Prim}
    {args : List Operand} {vs : List Value} {v : Value}
    (cert : certifies p xs t = true)
    (path : Reaches p xs env (.compute x op args :: ops) term)
    (readArgs : args.mapM (read env) = .ok vs) (eval : op.eval vs = .ok v) :
    (∀ u ∈ vs, u.magnitude ≤ maxNat) ∧ v.magnitude ≤ maxNat := by
  obtain ⟨cs, h, check⟩ := reachable_bound cert path
  simp only [closed, safe, Bool.and_eq_true, decide_eq_true_eq] at check
  exact ⟨fits_all (h.bounded.args readArgs) check.1.1, (op.bound vs _ (h.bounded.args readArgs) eval).trans check.1.2⟩

end LLVQM.Control.Export
