import LLVQM.Control.Export
import LLVQM.Control.Lower
import LLVQMProofs.Dynamic

/-! The source boundary is the elaborated, lowered control graph. The
    portability check removes only the runtime operation wrappers. -/
namespace LLVQM.Control

private theorem mapM_inverse {α β : Type} {f : α → Result β} {g : β → α}
    (inv : ∀ x y, f x = .ok y → g y = x)
    {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys) : ys.map g = xs := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases e : f x with
    | error => rw [e] at h; contradiction
    | ok y =>
      rw [e] at h
      cases t : xs.mapM f with
      | error => rw [t] at h; contradiction
      | ok zs =>
        rw [t] at h
        change Except.ok (y :: zs) = Except.ok ys at h
        cases h
        exact congrArg₂ List.cons (inv x y e) (ih t)

theorem Source.portable_runtime {r : Source.Lowered} {c : Checked}
    (ok : r.portable = .ok c) : c.runtime = r.program := by
  unfold Source.Lowered.portable at ok
  rw [Array.mapM_eq_mapM_toList] at ok
  cases h : r.program.blocks.toList.mapM Source.portableBlock with
  | error => rw [h] at ok; contradiction
  | ok blocks =>
    rw [h] at ok
    change Program.validate {r.program with blocks := blocks.toArray} = .ok c at ok
    have inverse : blocks.map (fun b => {b with ops := b.ops.map RuntimeOp.data : BlockF RuntimeOp})
        = r.program.blocks.toList := by
      refine mapM_inverse ?_ h
      intro x y hy
      unfold Source.portableBlock at hy
      cases e : x.ops.mapM Source.portableOp with
      | error => rw [e] at hy; contradiction
      | ok ops =>
        rw [e] at hy
        change Except.ok ({x with ops} : Block) = Except.ok y at hy
        cases hy
        have eq : ops.map RuntimeOp.data = x.ops :=
          mapM_inverse (by intro a b h; cases a <;> cases h; rfl) e
        simp [eq]
    unfold Checked.runtime
    rw [(Program.validate_sound ok).1]
    simp [inverse]

/-- Includes the cursor, live state, input frame, trace, and draw source at
    every observation depth. No termination or bounded-loop premise. -/
theorem Source.portable_prefix {r : Source.Lowered} {c : Checked}
    (ok : r.portable = .ok c) (bindings : IR.Bindings) (limit : Nat)
    {plan : Plan} (built : prepareHost r.program bindings limit = .ok plan)
    (xs : List (String × Value)) (sample : Nat → Float) (shot trace k : Nat) :
    (startShot c xs sample bindings limit shot trace).map (·.advance k) =
      (plan.start xs sample shot trace).map (·.advance k) := by
  rw [← Source.portable_runtime ok] at built
  unfold startShot
  rw [prepare_of_host c bindings limit built]
  rfl

set_option maxHeartbeats 2000000 in
/-- Typing of the actual portable primitives. In particular a successful
    inference rules out an argument error, including for polymorphic select. -/
theorem Prim.preservation (op : Prim) (args : List Value) (ty : Ty)
    (h : op.infer (args.map Value.type) = some ty) :
    ∃ v, op.eval args = .ok v ∧ v.type = ty := by
  cases args with
  | nil => cases op <;> contradiction
  | cons a rest =>
    cases rest with
    | nil => cases op <;> cases a <;> simp [infer, eval, Value.type] at h ⊢; simp_all
    | cons b rest =>
      cases rest with
      | nil =>
        cases op <;> cases a <;> cases b <;> simp [infer, eval, Value.type] at h ⊢ <;> simp_all
      | cons c rest =>
        cases rest with
        | cons => cases op <;> simp [infer] at h
        | nil =>
          cases op <;> simp [infer] at h
          cases a with
          | nat => contradiction
          | bool flag => cases flag <;> cases b <;> cases c <;>
              simp [Value.type, eval] at h ⊢ <;> simp_all

theorem Prim.bound (op : Prim) (args : List Value) (caps : List Nat)
    (limits : List.Forall₂ (fun v n => v.magnitude ≤ n) args caps)
    {v : Value} (ok : op.eval args = .ok v) :
    v.magnitude ≤ op.ceiling caps := by
  unfold eval at ok
  split at ok
  all_goals try contradiction
  all_goals try split at ok
  all_goals try contradiction
  all_goals cases ok
  all_goals try exact Nat.zero_le _
  all_goals
    cases limits
    rename_i a tail
    cases tail
    rename_i b rest
  · cases rest; exact Nat.add_le_add a b
  · cases rest; exact (Nat.sub_le _ _).trans a
  · cases rest; exact Nat.mul_le_mul a b
  · cases rest
    rename_i c last
    cases last
    rw [ceiling]
    split
    · exact le_max_of_le_left b
    · exact le_max_of_le_right c

/-- A checked result can be stored without changing its mathematical value. -/
theorem Prim.uint64_exact (op : Prim) (args : List Value) (caps : List Nat)
    (limits : List.Forall₂ (fun v n => v.magnitude ≤ n) args caps)
    {n : Nat} (ok : op.eval args = .ok (.nat n))
    (fits : op.ceiling caps ≤ Export.maxNat) :
    (UInt64.ofNat n).toNat = n := by
  have h : n ≤ Export.maxNat := (op.bound args caps limits ok).trans fits
  apply UInt64.toNat_ofNat_of_lt'
  unfold Export.maxNat at h
  change n < 2^64
  omega

/-- The unsigned comparisons, add, multiply and guarded subtraction used
    by the writers. The subtraction uses the smaller operand as subtrahend
    to avoid even a transient unsigned underflow. -/
theorem Export.arithmetic_exact {a b A B : Nat} (ha : a ≤ A) (hb : b ≤ B)
    (fa : A ≤ maxNat) (fb : B ≤ maxNat) :
    let x := UInt64.ofNat a
    let y := UInt64.ofNat b
    (x < y ↔ a < b) ∧ (x = y ↔ a = b) ∧
    (x - (if x < y then x else y)).toNat = a - b ∧
    (Prim.add.ceiling [A, B] ≤ maxNat → (x + y).toNat = a + b) ∧
    (Prim.mul.ceiling [A, B] ≤ maxNat → (x * y).toNat = a * b) := by
  unfold maxNat at *
  have ax : (UInt64.ofNat a).toNat = a :=
    UInt64.toNat_ofNat_of_lt' (by change a < 2^64; omega)
  have by' : (UInt64.ofNat b).toNat = b :=
    UInt64.toNat_ofNat_of_lt' (by change b < 2^64; omega)
  dsimp only
  have lt : UInt64.ofNat a < UInt64.ofNat b ↔ a < b := by
    rw [UInt64.lt_iff_toNat_lt, ax, by']
  refine ⟨lt, by rw [← UInt64.toNat_inj, ax, by'], ?_, ?_, ?_⟩
  · split
    · rename_i h
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le_rfl), ax]
      have := lt.mp h
      omega
    · rename_i h
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
        (Nat.le_of_not_gt (mt UInt64.lt_iff_toNat_lt.mpr h))), ax, by']
  · intro h
    change A + B ≤ 2^64 - 1 at h
    rw [UInt64.toNat_add, ax, by', Nat.mod_eq_of_lt (by omega)]
  · intro h
    change A * B ≤ 2^64 - 1 at h
    have := Nat.mul_le_mul ha hb
    rw [UInt64.toNat_mul, ax, by', Nat.mod_eq_of_lt (by omega)]

end LLVQM.Control

noncomputable section
namespace LLVQM.Control.Exact
open Quantum

abbrev Env := String → Option Value

def read (env : Env) : Operand → Result Value
  | .ref x => match env x with | some v => .ok v | none => .error "unknown local"
  | .bool b => .ok (.bool b)
  | .nat n => .ok (.nat n)


open LocalTypes

def Typed (env : Env) (Γ : Locals) : Prop :=
  ∀ x, (env x).map Value.type = Γ[x]?

def Bounded (env : Env) (caps : Export.Bounds) : Prop :=
  ∀ x v, env x = some v → v.magnitude ≤ caps.getD x 0

variable {env : Env} {Γ : Locals} {caps : Export.Bounds}

theorem Typed.read_ok (typed : Typed env Γ) {a : Operand} {t : Ty}
    (h : infer Γ a = .ok t) : ∃ v, read env a = .ok v ∧ v.type = t := by
  cases a with
  | bool b => cases h; exact ⟨.bool b, rfl, rfl⟩
  | nat n =>
    simp only [infer] at h
    split at h <;> try contradiction
    cases h
    exact ⟨.nat n, rfl, rfl⟩
  | ref x =>
    simp only [infer] at h
    rw [← typed x] at h
    cases e : env x with
    | none => rw [e] at h; contradiction
    | some v => rw [e] at h; cases h; exact ⟨v, by simp [read, e], rfl⟩

theorem Typed.args (typed : Typed env Γ) {as : List Operand} {ts : List Ty}
    (h : as.mapM (infer Γ) = .ok ts) :
    ∃ vs, as.mapM (read env) = .ok vs ∧ vs.map Value.type = ts := by
  induction as generalizing ts with
  | nil => cases h; exact ⟨[], rfl, rfl⟩
  | cons a as ih =>
    rw [List.mapM_cons] at h ⊢
    cases e : infer Γ a with
    | error => rw [e] at h; contradiction
    | ok t =>
      rw [e] at h
      cases l : as.mapM (infer Γ) with
      | error => rw [l] at h; contradiction
      | ok us =>
        rw [l] at h
        change Except.ok (t :: us) = Except.ok ts at h
        cases h
        obtain ⟨v, hv, ht⟩ := typed.read_ok e
        obtain ⟨vs, hvs, hu⟩ := ih l
        rw [hv, hvs]
        exact ⟨v :: vs, rfl, congrArg₂ List.cons ht hu⟩

theorem Bounded.args (bounded : Bounded env caps) {as : List Operand} {vs : List Value}
    (h : as.mapM (read env) = .ok vs) :
    List.Forall₂ (fun v n => v.magnitude ≤ n) vs (as.map (Export.operand caps)) := by
  induction as generalizing vs with
  | nil => cases h; exact .nil
  | cons a as ih =>
    rw [List.mapM_cons] at h
    cases e : read env a with
    | error => rw [e] at h; contradiction
    | ok v =>
      rw [e] at h
      cases l : as.mapM (read env) with
      | error => rw [l] at h; contradiction
      | ok ws =>
        rw [l] at h
        change Except.ok (v :: ws) = Except.ok vs at h
        cases h
        refine .cons ?_ (ih l)
        cases a with
        | ref x =>
          simp only [read] at e
          cases hx : env x with
          | none => rw [hx] at e; contradiction
          | some w => rw [hx] at e; cases e; exact bounded x _ hx
        | _ => cases e; exact le_rfl

theorem Typed.extend (typed : Typed env Γ) {x : String} {v : Value} {Δ : Locals}
    (h : define Γ x v.type = .ok Δ) :
    Typed (Function.update env x (some v)) Δ := by
  cases hx : IR.ident x <;> cases hc : Γ.contains x <;>
    simp only [define, hx, hc, Bool.false_eq_true, ↓reduceIte] at h <;> try contradiction
  cases h
  intro y
  by_cases hy : y = x
  · subst y; simp
  · simp [hy, Ne.symm hy, typed y, Std.HashMap.getElem?_insert]

theorem Bounded.extend (bounded : Bounded env caps) {x : String} {v : Value} {u : Nat}
    (h : v.magnitude ≤ u) :
    Bounded (Function.update env x (some v)) (caps.insert x u) := by
  intro y w hw
  by_cases hy : y = x
  · subst y; simp at hw; subst w; simpa using h
  · simp [hy] at hw
    simpa [Ne.symm hy, Std.HashMap.getD_insert] using bounded y w hw

/-- One portable instruction with a supplied measurement outcome. -/
def assign (env : Env) (bit : Bool) : Instruction → Result Env
  | .compute name op args => do
    let v ← op.eval (← args.mapM (read env))
    return Function.update env name (some v)
  | .measure name _ => .ok (Function.update env name (some (.bool bit)))
  | _ => .ok env

theorem instruction_preservation (typed : Typed env Γ) (bounded : Bounded env caps)
    {inst : Instruction} {Δ : Locals} (h : checkInstruction Γ inst = .ok Δ) (bit : Bool) :
    ∃ dst, assign env bit inst = .ok dst ∧ Typed dst Δ ∧ Bounded dst (Export.extend caps inst) := by
  cases inst with
  | measure name q =>
    exact ⟨_, rfl, typed.extend (v := .bool bit) h, bounded.extend (v := .bool bit) le_rfl⟩
  | compute name op args =>
    simp only [checkInstruction] at h
    split at h <;> try contradiction
    cases e : args.mapM (infer Γ) with
    | error => rw [e] at h; contradiction
    | ok ts =>
      rw [e] at h
      simp only [bind, Except.bind] at h
      cases i : op.infer ts with
      | none => rw [i] at h; contradiction
      | some t =>
        rw [i] at h
        obtain ⟨vs, hv, ht⟩ := typed.args e
        obtain ⟨v, ev, rfl⟩ := op.preservation vs t (ht.symm ▸ i)
        simp only [assign]
        rw [hv]
        simp only [bind, Except.bind, ev, pure, Except.pure]
        exact ⟨_, rfl, typed.extend h, bounded.extend (op.bound vs _ (bounded.args hv) ev)⟩
  | _ => cases h; exact ⟨env, rfl, typed, bounded⟩

def bit (env : Env) (x : Operand) : Result Bool := do
  let .bool b ← read env x | throw "expected Bool"
  return b

structure Cursor where
  env : Env
  ops : List Instruction
  term : Terminator

inductive Status where
  | running (cursor : Cursor)
  | returned (word : List Bool)
  | failed (reason : String)

inductive Transition where
  | classical (next : Status)
  | quantum (op : LLVQM.Op) (next : Bool → Status)

/-- Read all operands in the old frame. A self edge is a simultaneous
    substitution, as is a group of phi nodes. -/
def jump (p : Program) (env : Env) (e : Edge) : Result Transition := do
  let some dst := p.blocks.find? (·.id == e.target) | throw "missing block"
  let values ← e.args.mapM (read env)
  let locals := (dst.params.map Param.name).zip values
  return .classical (.running ⟨fun x => locals.lookup x, dst.ops, dst.term⟩)

private theorem zip_types (names : List String) (vs : List Value) (x : String) :
    ((names.zip vs).lookup x).map Value.type =
      (names.zip (vs.map Value.type)).lookup x := by
  induction names generalizing vs with
  | nil => simp
  | cons y names ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      cases h : x == y <;> simp [List.lookup, h, ih]

/-- The destination of a typed edge sees only the parameter frame, even
    when both endpoints are the same block. -/
theorem edge_preservation (typed : Typed env Γ) {p : Program} {e : Edge} {dst : Block}
    (target : p.blocks.find? (·.id == e.target) = some dst)
    (args : e.args.mapM (infer Γ) = .ok (dst.params.map Param.type)) :
    ∃ frame, jump p env e = .ok (.classical (.running ⟨frame, dst.ops, dst.term⟩)) ∧
      ∀ x, (frame x).map Value.type =
        ((dst.params.map Param.name).zip (dst.params.map Param.type)).lookup x := by
  obtain ⟨vs, hv, ht⟩ := typed.args args
  unfold jump
  rw [target]
  simp only [hv, bind, Except.bind, pure, Except.pure]
  refine ⟨_, rfl, fun x => ?_⟩
  rw [← ht]
  exact zip_types _ _ _

def next (p : Program) (s : Cursor) : Result Transition := do
  match s.ops with
  | [] =>
    match s.term with
    | .jump e => jump p s.env e
    | .br cond yes no => jump p s.env (if ← bit s.env cond then yes else no)
    | .ret xs => return .classical (.returned (← xs.mapM (bit s.env)))
    | .fail msg => return .classical (.failed msg)
  | inst :: ops =>
    let cont := fun env => Status.running ⟨env, ops, s.term⟩
    match inst with
    | .compute .. =>
      return .classical (cont (← assign s.env false inst))
    | .measure name q =>
      return .quantum ⟨"measure", [q], [], 0⟩ fun b =>
        cont (Function.update s.env name (some (.bool b)))
    | .reset q => return .quantum ⟨"reset", [q], [], 0⟩ fun _ => cont s.env
    | .barrier qs => return .quantum ⟨"barrier", qs, [], 0⟩ fun _ => cont s.env
    | .gate g qs angles => return .quantum ⟨g.name, qs, angles, 0⟩ fun _ => cont s.env

structure Path (n : ℕ) where
  status : Status
  state : Positive (Basis n)

variable {n : ℕ}

def initial (c : Checked) (env : Env) (ρ : Density (Basis n)) : Path n :=
  match c.program.blocks.find? (·.id == c.program.entry) with
  | some b => ⟨.running ⟨env, b.ops, b.term⟩, ρ.toPositive⟩
  | none => ⟨.failed "missing entry", ρ.toPositive⟩

def step (p : Program) (θ : String → ℝ) (r : Path n) : List (Path n) :=
  match r.status with
  | .running s =>
    match next p s with
    | .error msg => [⟨.failed msg, r.state⟩]
    | .ok (.classical t) => [⟨t, r.state⟩]
    | .ok (.quantum op f) =>
      (Dynamic.step θ p.params op ⟨r.state, fun _ => false⟩).map fun t =>
        ⟨f (t.bits op.slot), t.state⟩
  | _ => [r]

def observe (p : Program) (θ : String → ℝ) (r : Path n) : Nat → List (Path n)
  | 0 => [r]
  | k+1 => (observe p θ r k).flatMap (step p θ)

def mass (xs : List (Path n)) : ℝ := (xs.map (·.state.weight)).sum

def part (test : Status → Bool) (xs : List (Path n)) : ℝ :=
  mass (xs.filter fun r => test r.status)

def returned : Status → Bool | .returned _ => true | _ => false
def failed : Status → Bool | .failed _ => true | _ => false
def running : Status → Bool | .running _ => true | _ => false
def word (bits : List Bool) : Status → Bool
  | .returned xs => xs == bits
  | _ => false

theorem step_weight (p : Program) (θ : String → ℝ) (r : Path n) :
    mass (step p θ r) = r.state.weight := by
  unfold step
  split
  · split
    · simp [mass]
    · simp [mass]
    · rename_i op f _
      simpa [mass, Dynamic.mass, Function.comp_def] using
        Dynamic.step_weight θ p.params op (⟨r.state, fun _ => false⟩ : Dynamic.Path n)
  · simp [mass]

theorem weight (p : Program) (θ : String → ℝ) (r : Path n) (k : Nat) :
    mass (observe p θ r k) = r.state.weight := by
  induction k with
  | zero => simp [observe, mass]
  | succ k ih =>
    rw [observe, ← ih]
    generalize observe p θ r k = xs
    induction xs with
    | nil => rfl
    | cons x xs h =>
      simpa only [List.flatMap_cons, mass, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons] using congrArg₂ (· + ·) (step_weight p θ x) h

theorem partition (xs : List (Path n)) :
    part returned xs + part failed xs + part running xs = mass xs := by
  induction xs with
  | nil => simp [part, mass]
  | cons r xs ih =>
    cases h : r.status <;> simp [part, returned, failed, running, h, mass] at * <;> linarith

theorem normalized (c : Checked) (θ : String → ℝ) (env : Env)
    (ρ : Density (Basis c.program.qubits)) (k : Nat) :
    let xs := observe c.program θ (initial c env ρ) k
    part returned xs + part failed xs + part running xs = 1 := by
  dsimp only
  rw [partition, weight]
  unfold initial
  split <;> exact ρ.weight_one

theorem part_nonneg (test : Status → Bool) (xs : List (Path n)) : 0 ≤ part test xs :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact r.state.weight_nonneg

theorem part_append (test : Status → Bool) (xs ys : List (Path n)) :
    part test (xs ++ ys) = part test xs + part test ys := by
  simp [part, mass]

theorem part_le (test : Status → Bool) (xs : List (Path n)) :
    part test xs ≤ mass xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have one : part test [x] ≤ x.state.weight := by
      cases h : test x.status <;> simp [part, mass, h, x.state.weight_nonneg]
    rw [← List.singleton_append, part_append]
    exact add_le_add one ih

theorem word_mono (p : Program) (θ : String → ℝ) (r : Path n) (bits : List Bool) :
    Monotone (fun k => part (word bits) (observe p θ r k)) := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [observe]
  generalize observe p θ r k = xs
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have one : part (word bits) [x] ≤ part (word bits) (step p θ x) := by
      cases h : x.status with
      | running => simpa [part, h, word, mass] using part_nonneg (word bits) (step p θ x)
      | _ => simp [step, h]
    rw [List.flatMap_cons, part_append, ← List.singleton_append, part_append]
    exact add_le_add one ih

open Filter Topology

theorem word_limit (p : Program) (θ : String → ℝ) (r : Path n) (bits : List Bool) :
    Tendsto (fun k => part (word bits) (observe p θ r k)) atTop
      (𝓝 (⨆ k, part (word bits) (observe p θ r k))) := by
  apply tendsto_atTop_ciSup (word_mono p θ r bits)
  refine ⟨r.state.weight, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (part_le _ _).trans_eq (weight p θ r k)

end LLVQM.Control.Exact
