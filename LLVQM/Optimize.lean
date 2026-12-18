import LLVQM.Flow

namespace LLVQM

def cancellable (passes : List String) (a b : Op) : Bool :=
  a == b && ["x","cx","ccx"].contains a.name && passes.contains a.name

/-- Only adjacent same-block inverses may cancel. Keep every observation,
    reset and barrier in the stack as a fence. -/
def pushOp (passes : List String) (rev : List Op) (op : Op) : List Op :=
  match rev with
  | prev :: rest => if cancellable passes prev op then rest else op :: rev
  | [] => [op]

def simplify (passes : List String) (code : List Op) :=
  (code.foldl (pushOp passes) []).reverse

namespace IR
def Piece.render (t : Piece) : String :=
  let n := t.factor.num
  let num := if t.symbol.isEmpty then toString n
    else if n == 1 then t.symbol
    else if n == -1 then "-" ++ t.symbol
    else s!"{n}*{t.symbol}"
  if t.factor.den == 1 then num else s!"{num}/{t.factor.den}"

def Angle.render (a : Angle) : String := String.intercalate "+" (a.map Piece.render)

end IR

/-- Rz addition is exact, including the global phase. Both operands were
    checked against the same theory and declared parameter list. -/
private def mergeZ (params : List String) (stack : List Op) (op : Op) : Result (List Op) := do
  if let prev :: rest := stack then
    if prev.name == "rz" && op.name == "rz" && prev.wires == op.wires then
      let a ← parseAngle params prev.angles.head!
      let b ← parseAngle params op.angles.head!
      let sum := OpenQASM.addAngle a b
      let arg := IR.Angle.render sum
      unless (← parseAngle params arg) == sum do throw "angle serialization mismatch"
      return {op with angles := [arg]} :: rest
  return op :: stack

def Checked.optimize (p : Checked) (passes := ["x","cx","ccx","merge-rz"]) : Result Checked := do
  for x in passes do
    unless ["x","cx","ccx","merge-rz"].contains x do throw s!"unknown pass {x}"
  let blocks ← p.flow.blocks.mapM fun b => do
    let mut ops := b.ops
    -- A single stack sees pairs exposed by cancellations of other gate types.
    -- Flush at merge-rz so an explicit pipeline still controls when Rz runs.
    let mut pending := []
    for pass in passes do
      if pass == "merge-rz" then
        if !pending.isEmpty then
          ops := simplify pending ops
          pending := []
        ops := (← ops.foldlM (mergeZ p.flow.params) []).reverse
      else
        pending := pass :: pending
    if !pending.isEmpty then ops := simplify pending ops
    return {b with ops}
  Flow.validate {p.flow with blocks}

section
variable {σ : Type} (step : σ → Op → σ) (passes : List String)
variable (inv : ∀ (x y : Op), cancellable passes x y = true → ∀ s, step (step s x) y = s)

include inv in
theorem simplify_preserves (ops : List Op) (s : σ) :
    (simplify passes ops).foldl step s = ops.foldl step s := by
  suffices aux : ∀ (rest stack : List Op),
      (rest.foldl (pushOp passes) stack).reverse.foldl step s =
      rest.foldl step (stack.reverse.foldl step s) from aux ops []
  intro rest
  induction rest with
  | nil => intro stack; rfl
  | cons op xs ih =>
    intro stack
    rw [List.foldl_cons, ih, List.foldl_cons]
    cases stack with
    | nil => rfl
    | cons prev rest =>
      by_cases h : cancellable passes prev op = true
      · simp [pushOp, h, List.foldl_append, inv prev op h]
      · simp [pushOp, h, List.foldl_append]
end

end LLVQM
