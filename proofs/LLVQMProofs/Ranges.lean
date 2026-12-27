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

theorem edge_bound {env : Env} {cs : Bounds} {t : Table} {term : Terminator}
    {e : Edge} {vs : List Value} (h : Bounded env cs)
    (check : closed t term cs [] = true) (edge : e ∈ term.edges)
    (r : e.args.mapM (read env) = .ok vs) : Fits vs (t.getD e.target []) :=
  weaken (h.args r) (List.all_eq_true.mp (by simpa only [closed] using check :
    term.edges.all (fun a => covers (a.args.map (operand cs)) (t.getD a.target [])) = true) e edge)

/-- All finite control paths. Measurements can return either bit, so the
    invariant also holds for correlated choices on an arbitrary quantum state.
    At a branch we allow either successor, even if the condition is constant. -/
inductive Reaches (p : Program) (xs : List Nat) : Env → List Instruction → Terminator → Prop
  | start {b : Block} {vs : List Value} (entry : b.id = p.entry)
      (mem : b ∈ p.blocks.toList) (inputs : Fits vs xs) :
      Reaches p xs (frame b.params vs) b.ops b.term
  | step {env dst : Env} {op : Instruction} {ops : List Instruction} {term : Terminator}
      {bit : Bool} (here : Reaches p xs env (op :: ops) term)
      (exec : assign env bit op = .ok dst) : Reaches p xs dst ops term
  | jump {env : Env} {term : Terminator} {e : Edge} {vs : List Value} {b : Block}
      (here : Reaches p xs env [] term) (edge : e ∈ term.edges)
      (r : e.args.mapM (read env) = .ok vs) (mem : b ∈ p.blocks.toList)
      (target : b.id = e.target) : Reaches p xs (frame b.params vs) b.ops b.term

theorem reachable_bound {p : Program} {xs : List Nat} {t : Table} {env : Env}
    {ops : List Instruction} {term : Terminator} (cert : certifies p xs t = true)
    (path : Reaches p xs env ops term) :
    ∃ cs, Bounded env cs ∧ closed t term cs ops = true := by
  induction path with
  | @start b vs entry mem inputs =>
    have inv := block_closed cert mem
    simp only [invariant, Bool.and_eq_true] at inv
    refine ⟨_, frame_bound b.params (weaken inputs ?_), inv.2⟩
    rw [entry]
    exact (Bool.and_eq_true_iff.mp cert).1
  | step _ exec ih =>
    obtain ⟨cs, h, check⟩ := ih
    rw [closed, Bool.and_eq_true] at check
    exact ⟨_, instruction_bound h exec, check.2⟩
  | @jump _ _ e vs b _ edge r mem target ih =>
    obtain ⟨cs, h, check⟩ := ih
    have hit := edge_bound h check edge r
    rw [← target] at hit
    have inv := block_closed cert mem
    simp only [invariant, Bool.and_eq_true] at inv
    exact ⟨_, frame_bound b.params hit, inv.2⟩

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
  exact ⟨fits_all (h.args readArgs) check.1.1, (op.bound vs _ (h.args readArgs) eval).trans check.1.2⟩

end LLVQM.Control.Export
