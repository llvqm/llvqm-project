import LLVQMProofs.Translation

/-! Semantics before pruning the lexical frames. Follow the resolved
    source with every local still present, including loop-carried locals.
    A simulation relates it to execution with only the live parameters. -/
namespace LLVQM.Control.Source
open Exact Backend
variable {σ : Type}

/-- All slices and simultaneous transfers use the same lane count. -/
theorem Shape.width_eq_types (s : Shape) : s.types.length = s.width := by
  induction s <;> simp_all [types, width, Nat.add_assoc, Nat.add_comm]

def TypedRow (s : Shape) (vs : List Value) : Prop := vs.map Value.type = s.types

theorem row_split {a b : Shape} {xs ys : List Value} (x : TypedRow a xs) (y : TypedRow b ys) :
    TypedRow (.pair a b) (xs ++ ys) ∧
    (xs ++ ys).take a.width = xs ∧ (xs ++ ys).drop a.width = ys := by
  have len : xs.length = a.width := by simpa [Shape.width_eq_types] using congrArg List.length x
  simp [TypedRow, Shape.types, show xs.map Value.type = a.types from x,
    show ys.map Value.type = b.types from y, ← len]

theorem variant_typed {a b : Shape} {xs ys : List Value} (x : TypedRow a xs) (y : TypedRow b ys)
    (tag : Bool) : TypedRow (.sum a b) (.bool tag :: (xs ++ ys)) := by
  exact congrArg (List.cons Ty.bool) (row_split x y).1

theorem select_row {s : Shape} {xs ys : List Value} (x : TypedRow s xs) (y : TypedRow s ys)
    (tag : Bool) :
    ((xs.zip ys).map fun p => if tag then p.1 else p.2) = (if tag then xs else ys) ∧
      TypedRow s (if tag then xs else ys) := by
  have len : xs.length = ys.length := by
    simpa using congrArg List.length (Eq.trans x (Eq.symm y))
  constructor
  · clear x y
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons a xs ih =>
      cases ys with
      | nil => simp at len
      | cons b ys =>
        simp at len
        specialize ih len
        cases tag <;> simp_all
  · cases tag <;> assumption

theorem signed_lanes (l r : Nat) :
    intLanes ((l : Int) - r) = (l - r, r - l) ∧
    (((l - r : Nat) : Int) - (r - l : Nat)) = (l : Int) - r := by
  simp [intLanes]
  omega

theorem signed_ops (p n q m : Nat) :
    let a := (p : Int) - n
    let b := (q : Int) - m
    ((↑(p+q : Nat) : Int) - ↑(n+m : Nat) = a+b) ∧
    ((↑(p+m : Nat) : Int) - ↑(n+q : Nat) = a-b) ∧
    (p+m < n+q ↔ a < b) ∧ (p+m = n+q ↔ a = b) ∧
    ((↑(p*q+n*m : Nat) : Int) - ↑(p*m+n*q : Nat) = a*b) := by
  dsimp
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  simp only [Int.sub_mul, Int.mul_sub]
  omega

theorem checked_narrow {k : String} {hi lo : Nat} (h : intLimits k = some (hi,lo)) (z : Int) :
    fitsInteger k (intLanes z).1 (intLanes z).2 = true ↔ -(lo : Int) ≤ z ∧ z ≤ hi := by
  simp [fitsInteger, intLanes, h]
  omega

namespace Projection

def Agree (l : Projection) (a b : Env) : Prop := ∀ x, l.live.contains x → a x = b x

def pc (l : Projection) : PC → PC
  | .next id vs => .next id (l.select (l.params.getD id []) vs)
  | p => p

variable {l : Projection} {a b : Env}

theorem select_all {ps : List Param} {xs : List α}
    (h : ps.all l.keep = true) (len : xs.length = ps.length) : l.select ps xs = xs := by
  induction ps generalizing xs with
  | nil => cases xs <;> simp_all [select]
  | cons p ps ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp at len
      simpa [select, h.1] using ih (xs := xs) h.2 len

theorem frames (l : Projection) (ps : List Param) (vs : List Value) :
    l.Agree (Export.frame ps vs) (Export.frame (ps.filter l.keep) (l.select ps vs)) := by
  intro x hx
  induction ps generalizing vs with
  | nil => simp [Export.frame]
  | cons p ps ih =>
    cases vs with
    | nil => simp [Export.frame, select]
    | cons v vs =>
      have tail := ih vs
      simp only [Export.frame, select] at tail ⊢
      cases k : l.keep p
      · have ne : (x == p.name) = false := by
          by_contra! h
          simp at h
          simp [keep, ← h, hx] at k
        simp [k, List.lookup, ne, tail]
      · cases e : x == p.name <;> simp [k, List.lookup, e, tail]

theorem Agree.read (h : l.Agree a b) {x : Operand} (use : l.kept x = true) :
    Exact.read a x = Exact.read b x := by
  cases x with
  | ref x => simp [Exact.read, h x use]
  | _ => rfl

theorem Agree.args (h : l.Agree a b) {xs : List Operand} (use : xs.all l.kept = true) :
    xs.mapM (Exact.read a) = xs.mapM (Exact.read b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at use
    rw [List.mapM_cons, List.mapM_cons, h.read use.1, ih use.2]

theorem Agree.bit (h : l.Agree a b) {x : Operand} (use : l.kept x = true) :
    Exact.bit a x = Exact.bit b x := by
  unfold Exact.bit
  rw [h.read use]

theorem Agree.bits (h : l.Agree a b) {xs : List Operand} (use : xs.all l.kept = true) :
    xs.mapM (Exact.bit a) = xs.mapM (Exact.bit b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at use
    rw [List.mapM_cons, List.mapM_cons, h.bit use.1, ih use.2]

theorem Agree.update (h : l.Agree a b) (x : String) (v : Value) :
    l.Agree (Function.update a x (some v)) (Function.update b x (some v)) := by
  intro y hy
  by_cases he : y = x
  · simp [he]
  · simp [he, h y hy]

theorem select_args (l : Projection) (ps : List Param) {xs : List Operand} {vs : List Value}
    (h : xs.mapM (read a) = .ok vs) :
    (l.select ps xs).mapM (read a) = .ok (l.select ps vs) := by
  induction ps generalizing xs vs with
  | nil => simp [select]; rfl
  | cons p ps ih =>
    cases xs with
    | nil => cases h; simp [select]; rfl
    | cons x xs =>
      rw [List.mapM_cons] at h
      cases e : read a x with
      | error => rw [e] at h; contradiction
      | ok v =>
        rw [e] at h
        cases r : xs.mapM (read a) with
        | error => rw [r] at h; contradiction
        | ok ws =>
          rw [r] at h
          change Except.ok (v :: ws) = Except.ok vs at h
          cases h
          have tail := ih r
          simp only [select] at tail ⊢
          cases k : l.keep p <;> simp [k, List.mapM_cons, e, tail]; rfl

theorem go_project {e : Edge} {out : PC} (h : l.Agree a b)
    (use : (l.edge e).args.all l.kept = true) (ok : go a e = .ok out) :
    go b (l.edge e) = .ok (l.pc out) := by
  unfold go at *
  rw [← h.args use]
  cases r : e.args.mapM (read a) with
  | error => rw [r] at ok; contradiction
  | ok vs =>
    rw [r] at ok
    cases ok
    simp only [edge, select_args l _ r]
    rfl

theorem finish_project {t : Terminator} {out : PC} (h : l.Agree a b)
    (use : l.reads t = true)
    (edges : t.edges.all (fun e => (l.edge e).args.all l.kept) = true)
    (ok : finish a t = .ok out) : finish b (l.term t) = .ok (l.pc out) := by
  cases t with
  | jump e => exact go_project h (by simpa [Terminator.edges] using edges) ok
  | br c y n =>
    simp only [Terminator.edges, List.all_cons, Bool.and_eq_true] at edges
    simp only [term, finish, ← h.bit (x := c) use] at ok ⊢
    cases hc : bit a c with
    | error => rw [hc] at ok; contradiction
    | ok v =>
      rw [hc] at ok
      cases v
      · exact go_project (e := n) h edges.2.1 ok
      · exact go_project (e := y) h edges.1 ok
  | ret bits =>
    simp only [term, finish, ← h.bits (xs := bits) use] at ok ⊢
    cases r : bits.mapM (bit a) <;> rw [r] at ok <;> cases ok
    rfl
  | fail => cases ok; rfl

end Projection
def applyOp (env : Env) (bit : Bool) : RuntimeOp → Result Env
  | .data inst => assign env bit inst
  | .call name fn xs => do
    let v ← fn.invoke (← xs.mapM (read env))
    return Function.update env name (some v)

def emit (q : QuantumStep σ) (s : σ) : RuntimeOp → Bool × σ
  | .data inst => event q s inst
  | .call .. => (false, s)

def runBlock (q : QuantumStep σ) (term : Terminator) :
    List RuntimeOp → Env → σ → Result (PC × σ)
  | [], env, s => (fun p => (p, s)) <$> finish env term
  | i :: rest, env, s => do
    let (v, s') := emit q s i
    runBlock q term rest (← applyOp env v i) s'

def runResolved (q : QuantumStep σ) (p : RuntimeProgram) : Engine σ := fun id vs s =>
  match p.blocks.toList.find? (·.id == id) with
  | none => .error "missing block"
  | some b => runBlock q b.term b.ops (Export.frame b.params vs) s

namespace Projection
variable {l : Projection} {a b : Env}

private theorem write_project {name : String} {val : Result Value} {dst : Env} (h : l.Agree a b)
    (ok : (do return Function.update a name (some (← val)) : Result Env) = .ok dst) :
    ∃ dst', (do return Function.update b name (some (← val)) : Result Env) = .ok dst' ∧
      l.Agree dst dst' := by
  cases val with
  | error => contradiction
  | ok v => cases ok; exact ⟨_, rfl, h.update name v⟩

theorem op_project {inst : RuntimeOp} {bit : Bool} {dst : Env} (h : l.Agree a b)
    (use : l.uses inst = true) (ok : applyOp a bit inst = .ok dst) :
    ∃ dst', applyOp b bit inst = .ok dst' ∧ l.Agree dst dst' := by
  cases inst with
  | call name fn args =>
    simp only [applyOp, ← h.args (xs := args) use] at ok ⊢
    cases r : args.mapM (read a) with
    | error => rw [r] at ok; contradiction
    | ok vs => rw [r] at ok; exact write_project (val := fn.invoke vs) (name := name) h ok
  | data i =>
    cases i with
    | compute name op args =>
      simp only [applyOp, assign, ← h.args (xs := args) use] at ok ⊢
      cases r : args.mapM (read a) with
      | error => rw [r] at ok; contradiction
      | ok vs => rw [r] at ok; exact write_project (val := op.eval vs) (name := name) h ok
    | measure name q => cases ok; exact ⟨_, rfl, h.update name (.bool bit)⟩
    | _ => cases ok; exact ⟨b, rfl, h⟩

theorem block_project {term : Terminator} {ops : List RuntimeOp} {out : PC}
    {q : QuantumStep σ} {s s' : σ} (h : l.Agree a b)
    (use : ops.all l.uses = true) (test : l.reads term = true)
    (edges : term.edges.all (fun e => (l.edge e).args.all l.kept) = true)
    (ok : runBlock q term ops a s = .ok (out, s')) :
    runBlock q (l.term term) ops b s = .ok (l.pc out, s') := by
  induction ops generalizing s a b with
  | nil =>
    simp only [runBlock] at ok ⊢
    cases r : finish a term with
    | error => rw [r] at ok; contradiction
    | ok p =>
      rw [r] at ok
      cases ok
      rw [finish_project h test edges r]
      rfl
  | cons i rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at use
    simp only [runBlock] at ok ⊢
    cases r : applyOp a (emit q s i).1 i with
    | error => rw [r] at ok; contradiction
    | ok dst =>
      rw [r] at ok
      obtain ⟨dst', hd, ha⟩ := op_project h use.1 r
      rw [hd]
      exact ih (s := (emit q s i).2) ha use.2 ok

theorem project_step {p : RuntimeProgram} (valid : l.valid p = true) {id : Nat}
    {vs : List Value} {out : PC} {q : QuantumStep σ} {s s' : σ}
    (ok : runResolved q p id vs s = .ok (out, s')) :
    runResolved q (l.project p) id (l.select (l.params.getD id []) vs) s =
      .ok (l.pc out, s') := by
  have lookup : (l.project p).blocks.toList.find? (·.id == id) =
      (p.blocks.toList.find? (·.id == id)).map l.block := by
    simp [project, block, List.find?_map, Function.comp_def]
  unfold runResolved at *
  rw [lookup]
  cases r : p.blocks.toList.find? (·.id == id) with
  | none => rw [r] at ok; contradiction
  | some dst =>
    rw [r] at ok
    have id_eq : dst.id = id := by simpa using List.find?_some r
    simp only [Projection.valid, Bool.and_eq_true] at valid
    have checked := List.all_eq_true.mp valid.2 dst (List.mem_of_find?_eq_some r)
    simp only [accepts, Bool.and_eq_true, beq_iff_eq, id_eq] at checked
    rw [checked.1.1.1]
    exact block_project (l.frames dst.params vs) checked.1.1.2 checked.1.2 checked.2 ok

theorem project_prefix {p : RuntimeProgram} (valid : l.valid p = true) {start out : PC}
    {q : QuantumStep σ} {s s' : σ} {k : Nat}
    (ok : Backend.observe (runResolved q p) k start s = .ok (out, s')) :
    Backend.observe (runResolved q (l.project p)) k (l.pc start) s = .ok (l.pc out, s') := by
  induction k generalizing s start with
  | zero => cases ok; rfl
  | succ k ih =>
    cases start with
    | next id vs =>
      rw [Backend.observe] at ok
      rw [pc, Backend.observe]
      cases r : runResolved q p id vs s with
      | error => rw [r] at ok; contradiction
      | ok pair =>
        rcases pair with ⟨next, state⟩
        rw [r] at ok
        rw [project_step valid r]
        exact ih (s := state) (start := next) ok
    | _ => cases ok; rfl

end Projection

theorem runtime_block (q : QuantumStep σ) (term : Terminator) (ops : List Instruction)
    (env : Env) (s : σ) :
    runBlock q term (ops.map RuntimeOp.data) env s = sourceBlock q term ops env s := by
  induction ops generalizing env s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, runBlock, sourceBlock, emit, applyOp, ih]

theorem runtime_source (q : QuantumStep σ) (c : Checked) :
    runResolved q c.runtime = source q c.program := by
  funext id vs s
  let f := fun b : Block => ({b with ops := b.ops.map RuntimeOp.data} : BlockF RuntimeOp)
  have lookup : c.runtime.blocks.toList.find? (·.id == id) =
      (c.program.blocks.toList.find? (·.id == id)).map f := by
    simp [Checked.runtime, List.find?_map, f]
  unfold runResolved source
  rw [lookup]
  cases c.program.blocks.toList.find? (·.id == id) with
  | none => rfl
  | some b => exact runtime_block q _ _ _ _

theorem lower_project {classical : Bool} {functions : List Fn} {entry : Entry}
    {raw lowered : Lowered}
    (resolved : resolveEntry classical functions entry = .ok raw)
    (compiled : lower classical functions entry = .ok lowered) :
    let l := liveness raw.program
    l.valid raw.program = true ∧ lowered.program = l.project raw.program := by
  unfold lower at compiled
  rw [resolved] at compiled
  simp only [bind, Except.bind] at compiled
  cases valid : (liveness raw.program).valid raw.program with
  | false => rw [valid] at compiled; contradiction
  | true =>
    rw [valid] at compiled
    simp only [↓reduceIte, pure, Except.pure] at compiled
    cases check : ((liveness raw.program).project raw.program).checkWith RuntimeOp.signature with
    | error => rw [check] at compiled; contradiction
    | ok u => rw [check] at compiled; cases compiled; exact ⟨valid, rfl⟩

/-- All source locals are present in the reference run. The destination
    sees only live frame entries. Public words, failure status and the
    entire quantum state and trace are preserved without projection. -/
theorem lower_sound {classical : Bool} {functions : List Fn} {entry : Entry}
    {raw lowered : Lowered} {c : Checked} (q : QuantumStep σ) (k : Nat)
    (resolved : resolveEntry classical functions entry = .ok raw)
    (compiled : lower classical functions entry = .ok lowered)
    (portable : lowered.portable = .ok c) (vs : List Value)
    (len : vs.length = raw.program.inputs.length) {s s' : σ} {out : PC}
    (run : Backend.observe (runResolved q raw.program) k (.next raw.program.entry vs) s =
      .ok (out, s')) :
    Backend.observe (source q c.program) k (.next c.program.entry vs) s =
      .ok ((liveness raw.program).pc out, s') := by
  obtain ⟨valid, eq⟩ := lower_project resolved compiled
  have keptRun := Projection.project_prefix valid run
  have runtime : c.runtime = (liveness raw.program).project raw.program :=
    (portable_runtime portable).trans eq
  have ent : c.program.entry = raw.program.entry :=
    congrArg ProgramF.entry runtime
  simp only [Projection.valid, Bool.and_eq_true, beq_iff_eq] at valid
  rw [← runtime, Projection.pc, valid.1.1, Projection.select_all valid.1.2 len,
    runtime_source, ← ent] at keptRun
  exact keptRun

end LLVQM.Control.Source

/-! Local conditions for graph rewrites. They concern observations in the
    old frame and are independent of the number of visits to a block. -/
namespace LLVQM.Control.Exact.Rewrite

def literal : Value → Operand
  | .bool b => .bool b
  | .nat n => .nat n

def replace (known : String → Option Value) : Operand → Operand
  | .ref x => ((known x).map literal).getD (.ref x)
  | x => x

def Sound (known env : Env) : Prop :=
  ∀ x v, known x = some v → env x = some v

theorem join {a b env : Env} (h : Sound a env ∨ Sound b env) :
    Sound (fun x => if a x = b x then a x else none) env := by
  intro x v hv
  change (if a x = b x then a x else none) = some v at hv
  split at hv
  · rcases h with ha | hb
    · exact ha x v hv
    · apply hb x v
      exact Eq.trans (Eq.symm (by assumption)) hv
  · contradiction

theorem substitute {known env : Env} (h : Sound known env) (args : List Operand) :
    (args.map (replace known)).mapM (read env) = args.mapM (read env) := by
  have one (x : Operand) : read env (replace known x) = read env x := by
    cases x with
    | ref x =>
      cases eq : known x with
      | none => simp [replace, eq]
      | some v =>
        have yes := h x v eq
        cases v <;> simp [read, replace, eq, yes, literal]
    | _ => rfl
  induction args with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, one, ih]

theorem constant_branch (p : Program) (env : Env) (c : Operand) (b : Bool) (yes no : Edge)
    (h : bit env c = .ok b) :
    next p ⟨env, [], .br c yes no⟩ = next p ⟨env, [], .jump (if b then yes else no)⟩ := by
  simp [next, h, bind, Except.bind]

theorem dead {env dst : Env} {name : String} {op : Prim} {args : List Operand}
    (h : assign env false (.compute name op args) = .ok dst)
    (x : String) (live : x ≠ name) : dst x = env x := by
  simp only [assign, bind, Except.bind, pure, Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  simp [live]

theorem invariant {pre loop : Env} {initial carried : List Operand} {op : Prim}
    {vs : List Value} {v : Value} (init : initial.mapM (read pre) = .ok vs)
    (stable : carried.mapM (read loop) = initial.mapM (read pre))
    (eval : op.eval vs = .ok v) (name : String) :
    assign loop false (.compute name op carried) = .ok (Function.update loop name (some v)) := by
  simp [assign, stable, init, eval, bind, Except.bind, pure, Except.pure]

end LLVQM.Control.Exact.Rewrite
