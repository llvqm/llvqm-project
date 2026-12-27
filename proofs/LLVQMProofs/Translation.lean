import LLVQMProofs.Ranges
import LLVQM.Control.Backend

/-! The semantics of the three control plans. A quantum implementation may
    keep a state, samples and a complete event log in σ. The same implementation
    is used at both ends, after gate angles have been realized. -/
namespace LLVQM.Control.Backend
open Exact
open Export (Fits)

def pack : Value → Value
  | .nat n => .nat (UInt64.ofNat n).toNat
  | .bool b => .bool b

theorem pack_exact {v : Value} (h : v.magnitude ≤ Export.maxNat) : pack v = v := by
  cases v with
  | bool => rfl
  | nat n =>
    change n ≤ 2^64 - 1 at h
    exact congrArg Value.nat (UInt64.toNat_ofNat_of_lt' (n := n) (by change n < 2^64; omega))

/-- A write is a word operation. The two code sequences for subtraction
    avoid even intermediate wraparound. -/
def ALU.apply : ALU → List Value → Result Value
  | .simple p, vs => p.eval vs
  | .xorTrue, [.bool a] => .ok (.bool (a ^^ true))
  | .different, [.bool a, .bool b] => .ok (.bool (a != b))
  | .guardSub, [.nat a, .nat b] => .ok (.nat (if a < b then 0 else a - b))
  | .minSub, [.nat a, .nat b] => .ok (.nat (a - (if a < b then a else b)))
  | .mux, vs | .choose, vs => Prim.select.eval vs
  | _, _ => .error "invalid primitive arguments"

def ALU.eval (op : ALU) (vs : List Value) : Result Value :=
  pack <$> op.apply (vs.map pack)

theorem apply_lower (fmt : Format) (op : Prim) (vs : List Value) :
    (lowerPrim fmt op).apply vs = op.eval vs := by
  cases fmt <;> cases op <;> try rfl
  all_goals
    cases vs with
    | nil => rfl
    | cons a vs =>
      cases vs with
      | nil => cases a <;> rfl
      | cons b vs =>
        cases vs with
        | cons => cases a <;> cases b <;> rfl
        | nil =>
          cases a <;> cases b <;> first
            | rfl
            | (simp [lowerPrim, ALU.apply, Prim.eval]; first | omega | split <;> omega)

theorem word_exact (fmt : Format) {op : Prim} {vs : List Value} {cs : List Nat}
    (h : Fits vs cs) (args : cs.all (· ≤ Export.maxNat) = true)
    (fit : op.ceiling cs ≤ Export.maxNat) :
    (lowerPrim fmt op).eval vs = op.eval vs := by
  have eq : vs.map pack = vs :=
    List.map_congr_left (g := id) (fun v hv => pack_exact (Export.fits_all h args v hv))
      |>.trans (List.map_id _)
  rw [ALU.eval, eq, apply_lower]
  cases e : op.eval vs with
  | error => rfl
  | ok v => exact congrArg Except.ok (pack_exact ((op.bound vs cs h e).trans fit))

def write (env : Env) (bit : Bool) : Action → Result Env
  | .store name op args => do
    let v ← op.eval (← args.mapM (read env))
    return Function.update env name (some v)
  | .quantum (.measure name _) => .ok (Function.update env name (some (.bool bit)))
  | .quantum _ => .ok env

theorem store_exact (fmt : Format) {env : Env} {cs : Export.Bounds} {i : Instruction}
    (h : Bounded env cs) (safe : Export.safe cs i = true) (bit : Bool) :
    write env bit (action fmt i) = assign env bit i := by
  cases i with
  | compute name op args =>
    simp only [Export.safe, Bool.and_eq_true, decide_eq_true_eq] at safe
    simp only [action, write, assign]
    cases r : args.mapM (read env) with
    | error => rfl
    | ok vs =>
      simp only [bind, Except.bind, word_exact fmt (op := op) (h.args r) safe.1 safe.2]
  | _ => rfl

inductive PC where
  | next (id : Nat) (values : List Value)
  | output (bits : List Bool)
  | failure

def go (env : Env) (e : Edge) : Result PC := do
  return .next e.target (← e.args.mapM (read env))

def finish (env : Env) : Terminator → Result PC
  | .jump e => go env e
  | .br c yes no => do go env (if ← bit env c then yes else no)
  | .ret bits => PC.output <$> bits.mapM (bit env)
  | .fail _ => .ok .failure

def move (env : Env) (arm : Arm) : Transfer → Result PC
  | .phi label dst columns => do
    if label != arm then throw "wrong predecessor"
    return .next dst (← columns.mapM (read env))
  | .scratch dst writes => do
    let temps ← writes.mapM (read env)
    return .next dst temps

def leave (env : Env) : Exit → Result PC
  | .jump e => move env .edge e
  | .test c yes no => do
    if ← bit env c then move env .one yes else move env .zero no
  | .output bits => PC.output <$> bits.mapM (bit env)
  | .abort _ => .ok .failure

theorem move_exact (fmt : Format) (env : Env) (a : Arm) (e : Edge) :
    move env a (transfer fmt a e) = go env e := by
  cases fmt <;> cases a <;> rfl

theorem exit_exact (fmt : Format) (env : Env) (t : Terminator) :
    leave env (exit fmt t) = finish env t := by
  cases t with
  | jump e => exact move_exact _ _ _ _
  | br c yes no =>
    simp only [exit, leave, finish]
    cases bit env c with
    | error => rfl
    | ok v => cases v <;> exact move_exact _ _ _ _
  | _ => rfl

def Good (t : Export.Table) : PC → Prop
  | .next id vs => Fits vs (t.getD id [])
  | _ => True

theorem finish_bound {env : Env} {cs : Export.Bounds} {t : Export.Table}
    {term : Terminator} {pc : PC} (h : Bounded env cs)
    (check : Export.closed t term cs [] = true) (ok : finish env term = .ok pc) :
    Good t pc := by
  have edge : ∀ e ∈ term.edges, go env e = .ok pc → Good t pc := by
    intro e mem step
    unfold go at step
    cases r : e.args.mapM (read env) with
    | error => rw [r] at step; contradiction
    | ok vs =>
      rw [r] at step
      cases step
      exact Export.edge_bound h check mem r
  cases term with
  | jump e => exact edge e (by simp [Terminator.edges]) ok
  | br c yes no =>
    simp only [finish] at ok
    cases hc : bit env c with
    | error => rw [hc] at ok; contradiction
    | ok val =>
      rw [hc] at ok
      cases val
      · exact edge no (by simp [Terminator.edges]) ok
      · exact edge yes (by simp [Terminator.edges]) ok
  | ret bits =>
    simp only [finish] at ok
    cases r : bits.mapM (bit env) <;> rw [r] at ok <;> cases ok
    trivial
  | fail => cases ok; trivial

variable {σ : Type}
abbrev QuantumStep (σ : Type) := Instruction → σ → Bool × σ

def event (q : QuantumStep σ) (s : σ) : Instruction → Bool × σ
  | .compute .. => (false, s)
  | i => q i s

def effect (q : QuantumStep σ) (s : σ) : Action → Bool × σ
  | .store .. => (false, s)
  | .quantum inst => q inst s

theorem effect_exact (fmt : Format) (q : QuantumStep σ) (s : σ) (i : Instruction) :
    effect q s (action fmt i) = event q s i := by cases i <;> rfl


def sourceBlock (q : QuantumStep σ) (term : Terminator) :
    List Instruction → Env → σ → Result (PC × σ)
  | [], env, s => (fun p => (p, s)) <$> finish env term
  | i :: rest, env, s => do
    let (v, s') := event q s i
    sourceBlock q term rest (← assign env v i) s'

def targetBlock (q : QuantumStep σ) (term : Exit) : List Action → Env → σ → Result (PC × σ)
  | [], env, s => (fun p => (p, s)) <$> leave env term
  | i :: rest, env, s => do
    let (v, s') := effect q s i
    targetBlock q term rest (← write env v i) s'

def Preserves (t : Export.Table) (a b : Result (PC × σ)) : Prop :=
  a = b ∧ ∀ pc s, b = .ok (pc, s) → Good t pc

theorem block_exact (fmt : Format) (q : QuantumStep σ) (s : σ) {env : Env}
    {cs : Export.Bounds} {t : Export.Table} {term : Terminator} {ops : List Instruction}
    (h : Bounded env cs) (ok : Export.closed t term cs ops = true) :
    Preserves t (targetBlock q (exit fmt term) (ops.map (action fmt)) env s)
      (sourceBlock q term ops env s) := by
  induction ops generalizing cs env s with
  | nil =>
    simp only [List.map_nil, targetBlock, sourceBlock, exit_exact]
    refine ⟨rfl, ?_⟩
    intro pc s' step
    cases r : finish env term with
    | error => rw [r] at step; contradiction
    | ok out =>
      rw [r] at step
      cases step
      exact finish_bound h ok r
  | cons i rest ih =>
    rw [Export.closed, Bool.and_eq_true] at ok
    simp only [List.map_cons, targetBlock, sourceBlock, effect_exact, store_exact fmt h ok.1]
    cases e : assign env (event q s i).1 i with
    | error => exact ⟨rfl, fun _ _ h => by contradiction⟩
    | ok dst => exact ih _ (Export.instruction_bound h e) ok.2

def dispatch (blocks : List Case) (id : Nat) : Option Case :=
  blocks.find? (·.id == id)

theorem dispatch_exact (fmt : Format) (p : Program) (id : Nat) :
    dispatch (compile fmt p).blocks id =
      (p.blocks.toList.find? (·.id == id)).map (lowerCase fmt) := by
  simp [dispatch, compile, List.find?_map, Function.comp_def, lowerCase]

def source (q : QuantumStep σ) (p : Program) (id : Nat) (vs : List Value) (s : σ) : Result (PC × σ) :=
  match p.blocks.toList.find? (·.id == id) with
  | none => .error "missing block"
  | some b => sourceBlock q b.term b.ops (Export.frame b.params vs) s

def target (q : QuantumStep σ) (code : Code) (id : Nat) (vs : List Value) (s : σ) : Result (PC × σ) :=
  match dispatch code.blocks id with
  | none => .error "missing block"
  | some b => targetBlock q b.term b.ops (Export.frame b.params vs) s

theorem dispatch_preserves (fmt : Format) (q : QuantumStep σ) (s : σ)
    {p : Program} {xs : List Nat} {t : Export.Table} {id : Nat} {vs : List Value}
    (cert : Export.certifies p xs t = true) (h : Fits vs (t.getD id [])) :
    Preserves t (target q (compile fmt p) id vs s) (source q p id vs s) := by
  unfold target source
  rw [dispatch_exact]
  cases e : p.blocks.toList.find? (·.id == id) with
  | none => exact ⟨rfl, fun _ _ h => by contradiction⟩
  | some b =>
    have mem := List.mem_of_find?_eq_some e
    have eq : b.id = id := by simpa using List.find?_some e
    have inv := Export.block_closed cert mem
    simp only [Export.invariant, Bool.and_eq_true, eq] at inv
    exact block_exact fmt q s (Export.frame_bound b.params h) inv.2

abbrev Engine (σ : Type) := Nat → List Value → σ → Result (PC × σ)

/-- One observation unit executes a complete basic block. A zero budget
    exposes the pending destination and its parallel arguments. -/
def observe (engine : Engine σ) : Nat → PC → σ → Result (PC × σ)
  | 0, pc, s => .ok (pc, s)
  | k+1, .next id vs, s => do
    let (pc, s') ← engine id vs s
    observe engine k pc s'
  | _+1, pc, s => .ok (pc, s)

theorem simulation (fmt : Format) (q : QuantumStep σ) (s : σ)
    {p : Program} {xs : List Nat} {t : Export.Table} (cert : Export.certifies p xs t = true)
    {pc : PC} (good : Good t pc) (k : Nat) :
    observe (target q (compile fmt p)) k pc s = observe (source q p) k pc s := by
  induction k generalizing pc s with
  | zero => rfl
  | succ k ih =>
    cases pc with
    | next id vs =>
      have sim := dispatch_preserves fmt q s (id := id) (vs := vs) cert good
      rw [observe, observe, sim.1]
      cases e : source q p id vs s with
      | error => rfl
      | ok dst => exact ih dst.2 (sim.2 dst.1 dst.2 e)
    | _ => rfl

/-- This is the same compile function and certificate carried by --plan2.
    The equality includes output order, failure, pending control and all
    observations kept by the chosen quantum implementation. -/
theorem compile_sound (fmt : Format) {p : Program} (r : Export.Ready p) (q : QuantumStep σ) (s : σ)
    {vs : List Value} (domain : Fits vs r.initial) (k : Nat) :
    let code := compile fmt r.program
    observe (target q code) k (.next code.entry vs) s =
      observe (source q r.program) k (.next r.program.entry vs) s := by
  exact simulation fmt q s r.valid (pc := .next r.program.entry vs)
    (Export.weaken domain (Bool.and_eq_true_iff.mp r.valid).1) k

end LLVQM.Control.Backend
