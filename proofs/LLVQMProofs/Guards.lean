import LLVQM.Control.Lower

/-! Source-level control laws. Expression and body execution can change
    the state, including through measurement. Each guarded iteration must
    use the post-test state, even when it leaves the loop. -/
namespace LLVQM.Control.Source
variable {σ α β : Type}

abbrev Test (σ : Type) := Expr → σ → Result (Bool × σ)

def evalCond (atom : Test σ) : Expr → σ → Result (Bool × σ)
  | .prim .not [x], s => do
    let (b, next) ← evalCond atom x s
    return (!b, next)
  | x, s => atom x s

def choose (atom : Test σ) (x : Expr) (yes no : α) (s : σ) : Result (α × σ) := do
  let (b, next) ← evalCond atom x s
  return (if b then yes else no, next)

def Guard.execute (atom : Test σ) (g : Guard α) (s : σ) : Result (α × σ) :=
  choose atom g.test g.yes g.no s

theorem guard_sound (atom : Test σ) (x : Expr) (yes no : α) (s : σ) :
    (guard x yes no).execute atom s = choose atom x yes no s := by
  unfold guard
  split
  · rename_i e
    simp only [Guard.execute, choose, evalCond]
    cases evalCond atom e s with
    | error => rfl
    | ok v => rcases v with ⟨b, t⟩; cases b <;> rfl
  · rfl

inductive Outcome (β : Type) where
  | running
  | done
  | returned (result : β)

inductive BodyResult (β : Type) where
  | transfer (how : LoopExit)
  | returned (result : β)

abbrev Body (σ β : Type) := List Stmt → σ → Result (BodyResult β × σ)

def bodyOutcome : BodyResult β → Outcome β
  | .transfer .exitLoop => .done
  | .transfer _ => .running
  | .returned v => .returned v

def iteration (atom : Test σ) (body : Body σ β) (x : Option Expr) (stmts : List Stmt)
    (s : σ) : Result (Outcome β × σ) := do
  let (b, t) ← match x with
    | some cond => evalCond atom cond s
    | none => pure (true, s)
  if b then
    let (how, next) ← body stmts t
    return (bodyOutcome how, next)
  else return (.done, t)

def Loop.resume [DecidableEq α] (l : Loop α) : BodyResult β → Outcome β
  | .transfer how => if loopEdge l.entry l.done how = l.done then .done else .running
  | .returned v => .returned v

def Loop.execute [DecidableEq α] (l : Loop α) (atom : Test σ) (body : Body σ β)
    (stmts : List Stmt) (s : σ) : Result (Outcome β × σ) := do
  let (dest, t) ← match l.test with
    | some g => g.execute atom s
    | none => pure (l.entry, s)
  if dest = l.first then
    let (how, next) ← body stmts t
    return (l.resume how, next)
  else return (.done, t)

theorem resume_sound [DecidableEq α] (l : Loop α) (h : l.entry ≠ l.done) (v : BodyResult β) :
    l.resume v = bodyOutcome v := by
  cases v with
  | transfer how => cases how <;> simp [Loop.resume, loopEdge, h, bodyOutcome]
  | returned => rfl

theorem iteration_sound [DecidableEq α] (atom : Test σ) (body : Body σ β)
    (x : Option Expr) (stmts : List Stmt) {head first done : α}
    (hh : head ≠ done) (hf : first ≠ done) (s : σ) :
    (loop x head first done).execute atom body stmts s = iteration atom body x stmts s := by
  have disj : (loop x head first done).entry ≠ (loop x head first done).done := by
    cases x <;> exact hh
  unfold Loop.execute iteration
  simp only [resume_sound _ disj]
  cases x with
  | none => simp [loop, pure, Except.pure, bind, Except.bind]
  | some e =>
    simp only [loop, guard_sound, choose]
    cases evalCond atom e s with
    | error => rfl
    | ok pair =>
      rcases pair with ⟨b, t⟩
      cases b <;> simp [hf.symm, pure, Except.pure, bind, Except.bind]

/-- Exhaustion reports a running loop. No unrolling bound is used by the
    compiler. The budget only indexes the observation in this theorem. -/
def iterations (step : σ → Result (Outcome β × σ)) : Nat → σ → Result (Outcome β × σ)
  | 0, s => .ok (.running, s)
  | k+1, s => do
    let (signal, t) ← step s
    match signal with
    | .running => iterations step k t
    | other => return (other, t)

theorem loop_sound [DecidableEq α] (atom : Test σ) (body : Body σ β)
    (x : Option Expr) (stmts : List Stmt) {head first done : α}
    (hh : head ≠ done) (hf : first ≠ done) (k : Nat) (s : σ) :
    iterations ((loop x head first done).execute atom body stmts) k s =
      iterations (iteration atom body x stmts) k s := by
  rw [funext (iteration_sound atom body x stmts hh hf)]

end LLVQM.Control.Source
