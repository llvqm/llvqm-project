import LLVQM.Flow

namespace LLVQM

namespace Optimize

def SameInverse (g other : Gate) : Prop :=
  (g = other ∧ (g = .x ∨ g = .cx ∨ g = .ccx ∨ g = .y ∨ g = .cy ∨ g = .z ∨ g = .cz ∨
            g = .h ∨ g = .ch ∨ g = .swap ∨ g = .cswap)) ∨
  (g = .s ∧ other = .sdg) ∨ (g = .sdg ∧ other = .s) ∨
  (g = .t ∧ other = .tdg) ∨ (g = .tdg ∧ other = .t)

def Inverse (a b : IR.Call) : Prop :=
  (SameInverse a.gate b.gate ∧ a.wires = b.wires) ∨
  (a.gate = .swap ∧ b.gate = .swap ∧ a.wires.length = 2 ∧ b.wires = a.wires.reverse)

instance (a b : IR.Call) : Decidable (Inverse a b) := by
  unfold Inverse SameInverse
  infer_instance

def plain (op : Op) : Bool :=
  op.angles.isEmpty && op.name != "measure" && op.name != "reset" && op.name != "barrier"

end Optimize

def cancellable (passes : List String) (a b : Op) : Bool :=
  (passes.contains a.name || passes.contains b.name) && Optimize.plain a && Optimize.plain b &&
    match a.asCall [], b.asCall [] with
    | .ok x, .ok y => decide (Optimize.Inverse x y)
    | _, _ => false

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

/-- Substitute only the specified parameters, preserving exact radians and multiples of π. -/
def Checked.bindAngles (p : Checked) (bindings : IR.Bindings) : Result Checked := do
  let c := p.flow
  let env ← IR.environment { params := c.params } bindings
  let params := c.params.filter fun k => (env.lookup k).isNone
  let blocks ← c.blocks.mapM fun b => do
    let ops ← b.ops.mapM fun op => do
      let angles ← op.angles.mapM fun arg => do
        let terms ← parseAngle c.params arg
        let bound := terms.flatMap fun t =>
          match env.lookup t.symbol with
          | none => [t]
          | some (r,k) => IR.Angle.closed (t.factor*r) (t.factor*k)
        return IR.Angle.render bound
      return {op with angles}
    return {b with ops}
  Flow.validate { c with params, blocks }

/-- Reduce only complete, closed gate arguments. This uses the same periods
as numerical lowering but retains exact radians and multiples of π. -/
def Checked.reducePeriods (p : Checked) : Result Checked := do
  let c := p.flow
  let blocks ← c.blocks.mapM fun b => do
    let ops ← b.ops.mapM fun op => do
      if op.angles.isEmpty then return op
      let call ← op.asCall c.params
      let angles ← call.args.zipIdx.mapM fun (a, i) => do
        let (r,k) ← IR.coefficients [] a
        return (IR.Angle.closed r (IR.reducePi call.gate i k)).render
      return {op with angles}
    return {b with ops}
  Flow.validate { c with blocks }

namespace Optimize

/-- A call read from the actual IR, including its exact angle. -/
def IsRz (params : List String) (op : Op) (q : Nat) (a : IR.Angle) : Prop :=
  op.name = "rz" ∧ op.asCall params = .ok ⟨.rz, [a], [q]⟩

def readRz (params : List String) (op : Op) :
    Result { t : Nat × IR.Angle // IsRz params op t.1 t.2 } :=
  if h : op.name = "rz" then
    match e : op.asCall params with
    | .ok ⟨.rz, [a], [q]⟩ => .ok ⟨(q,a), h, e⟩
    | _ => .error "invalid Rz operands"
  else .error "expected Rz"

def Joined (ps : List String) (x y z : Op) : Prop :=
  ∃ q a b, IsRz ps x q a ∧ IsRz ps y q b ∧ IsRz ps z q (OpenQASM.addAngle a b)

/-- Check the wire and reparse the rendered sum before accepting a fusion. -/
def fuse (ps : List String) (x y : Op) : Result {z : Op // Joined ps x y z} := do
  let a ← readRz ps x
  let b ← readRz ps y
  let sum := OpenQASM.addAngle a.val.2 b.val.2
  let z : Op := ⟨"rz", [a.val.1], [IR.Angle.render sum], 0⟩
  let c ← readRz ps z
  if eq : a.val.1 = b.val.1 ∧ c.val = (a.val.1, sum) then
    return ⟨z, a.val.1, a.val.2, b.val.2, a.property,
      by rw [eq.1]; exact b.property, by
        have hc := c.property
        rw [eq.2] at hc
        exact hc⟩
  throw "angle serialization mismatch"

def mergeZ (ps : List String) (stack : List Op) (op : Op) : Result (List Op) :=
  match stack with
  | [] => .ok [op]
  | prev :: rest =>
    if prev.name == "rz" && op.name == "rz" && prev.wires == op.wires then do
      let z ← fuse ps prev op
      return z.val :: rest
    else .ok (op :: stack)

def flush (passes : List String) (ops : List Op) :=
  if passes.isEmpty then ops else simplify passes ops

/-- Detect the exact zero affine angle, including cancellation inside one
    literal. A 2π rotation is deliberately retained because it has phase −1. -/
def zeroRz (ps : List String) (op : Op) : Bool :=
  if op.name != "rz" then false else
    match readRz ps op with
    | .ok r => OpenQASM.addAngle [] r.val.2 == [⟨0, ""⟩]
    | .error _ => false

/-- On dropping a zero rotation, the preceding group of cancellations and
    the rotation pass may see new neighbors. Each retry removes at least one
    instruction. Explicitly subsequent passes retain their specified order. -/
def settle (ps pending : List String) : Nat → List Op → Result (List Op)
  | 0, ops => .ok ops
  | fuel+1, ops => do
    let stack ← (flush pending ops).foldlM (mergeZ ps) []
    let kept := stack.reverse.filter (!zeroRz ps ·)
    if kept.length < stack.length then settle ps pending fuel kept else return kept

/-- Report the exact positions removed from each merged stack to the debugger. -/
def erased (ps : List String) : Nat → List Op → Result (List (List Nat))
  | 0, _ => .ok []
  | fuel+1, ops => do
    let merged := (← ops.foldlM (mergeZ ps) []).reverse
    let dropped := merged.zipIdx.filterMap fun (op,i) => if zeroRz ps op then some i else none
    if dropped.isEmpty then return []
    return dropped :: (← erased ps fuel (merged.filter (!zeroRz ps ·)))

/-- Pending cancellations share a stack, flushed before each rotation pass. -/
def pipeline (ps : List String) : List String → List String → List Op → Result (List Op)
  | [], pending, ops => .ok (flush pending ops)
  | pass :: rest, pending, ops =>
    if pass == "merge-rz" then do
      let result ← settle ps pending (ops.length+1) ops
      pipeline ps rest [] result
    else pipeline ps rest (pass :: pending) ops

def block (ps passes : List String) (b : Block) : Result Block := do
  let ops ← pipeline ps passes [] b.ops
  return {b with ops}

def registered := ["x", "cx", "ccx", "h", "y", "z", "cy", "cz", "ch", "swap", "cswap", "s", "t", "merge-rz"]

/-- Rules for diagonal inverses and Rz fusion use the phase character.
    The normalized H witness is local to the H and CH rules. -/
def requirement (name : String) : Option IR.Feature :=
  if name = "h" ∨ name = "ch" then some .hadamard
  else if ["y","cy","s","t","merge-rz"].contains name then some .phase
  else none

def available (m : IR.Program) (name : String) : Bool :=
  match requirement name with
  | none => true
  | some f => m.theory.isNone || decide (m.provides f) ||
      (f == .phase && decide (m.provides .cyclotomic))

end Optimize

/-- Explicit requests are checked, including passes with no matching site.
    An omitted pipeline selects only the rules available in this model. -/
def Checked.defaultPasses (p : Checked) : List String :=
  match p.flow.coefficients.model with
  | .ok m => Optimize.registered.filter (Optimize.available m)
  | .error _ => []

def Checked.optimize (p : Checked) (passes := p.defaultPasses) : Result Checked :=
  match passes.find? (!p.defaultPasses.contains ·) with
  | some x => .error (if Optimize.registered.contains x then
      s!"pass {x}: missing coefficient law {((Optimize.requirement x).map IR.Feature.name).getD x}"
    else s!"unknown pass {x}")
  | none => do
    let blocks ← p.flow.blocks.mapM (Optimize.block p.flow.params passes)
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

namespace Optimize
variable {σ : Type} (eval : σ → Op → σ) (ps : List String)
def Cancels (names : List String) : Prop :=
  ∀ x y, cancellable names x y = true → ∀ s, eval (eval s x) y = s
variable (join : ∀ (x y z : Op), Joined ps x y z → ∀ s, eval (eval s x) y = eval s z)

include join in
theorem merge_preserves (ops stack result : List Op)
    (ok : ops.foldlM (mergeZ ps) stack = .ok result) (s : σ) :
    result.reverse.foldl eval s = ops.foldl eval (stack.reverse.foldl eval s) := by
  induction ops generalizing stack with
  | nil => cases ok; rfl
  | cons op ops ih =>
    rw [List.foldlM_cons] at ok
    cases h : mergeZ ps stack op with
    | error e => rw [h] at ok; contradiction
    | ok st =>
      rw [h] at ok
      rw [ih st ok, List.foldl_cons]
      congr 1
      cases stack with
      | nil => cases h; rfl
      | cons prev rest =>
        simp only [mergeZ] at h
        split at h
        · cases e : fuse ps prev op with
          | error msg => rw [e] at h; contradiction
          | ok z =>
            rw [e] at h
            cases h
            simp [List.foldl_append, join _ _ _ z.property]
        · cases h
          simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem flush_preserves (pending : List String) (undo : Cancels eval pending)
    (ops : List Op) (s : σ) :
    (flush pending ops).foldl eval s = ops.foldl eval s := by
  unfold flush
  split
  · rfl
  · exact simplify_preserves eval pending undo ops s

variable (identity : ∀ (x : Op), zeroRz ps x = true → ∀ s, eval s x = s)

include identity in
theorem drop_preserves (ops : List Op) (s : σ) :
    (ops.filter (!zeroRz ps ·)).foldl eval s = ops.foldl eval s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    by_cases h : zeroRz ps op = true
    · simp [h, identity op h, ih]
    · simp [h, ih]

include join identity in
theorem settle_preserves (pending : List String) (undo : Cancels eval pending)
    (fuel : Nat) (ops result : List Op)
    (ok : settle ps pending fuel ops = .ok result) (s : σ) :
    result.foldl eval s = ops.foldl eval s := by
  induction fuel generalizing ops with
  | zero => cases ok; rfl
  | succ fuel ih =>
    rw [settle] at ok
    cases h : (flush pending ops).foldlM (mergeZ ps) [] with
    | error e => rw [h] at ok; contradiction
    | ok st =>
      rw [h] at ok
      simp only [bind, Except.bind, pure, Except.pure] at ok
      have eq : (st.reverse.filter (!zeroRz ps ·)).foldl eval s = ops.foldl eval s := by
        rw [drop_preserves eval ps identity, merge_preserves eval ps join _ _ _ h,
            flush_preserves eval pending undo]
        rfl
      split at ok
      · exact (ih _ ok).trans eq
      · cases ok; exact eq

include join identity in
theorem pipeline_preserves (passes pending : List String) (ops result : List Op)
    (undo : ∀ names, names ⊆ passes ++ pending → Cancels eval names)
    (ok : pipeline ps passes pending ops = .ok result) (s : σ) :
    result.foldl eval s = ops.foldl eval s := by
  induction passes generalizing pending ops with
  | nil =>
    cases ok
    exact flush_preserves eval pending (undo pending (by simp)) ops s
  | cons pass rest ih =>
    have sub : pending ⊆ (pass :: rest) ++ pending :=
      fun _ hx => List.mem_append.mpr (.inr hx)
    rw [pipeline] at ok
    split at ok
    · cases h : settle ps pending (ops.length+1) ops with
      | error e => rw [h] at ok; contradiction
      | ok st =>
        rw [h] at ok
        have smaller : rest ++ [] ⊆ (pass :: rest) ++ pending := by
          simp only [List.append_nil]
          exact fun _ hx => List.mem_append.mpr (.inl (List.mem_cons_of_mem _ hx))
        rw [ih [] st (fun names hn => undo names (List.Subset.trans hn smaller)) ok]
        exact settle_preserves eval ps join identity pending (undo pending sub) _ _ _ h s
    · have same : rest ++ (pass :: pending) ⊆ (pass :: rest) ++ pending := by
        intro x hx
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        exact hx.elim (fun h => .inl (.inr h)) (fun h => h.elim
          (fun e => .inl (.inl e)) (fun e => .inr e))
      exact ih _ _ (fun names hn => undo names (List.Subset.trans hn same)) ok

/-- Reusable correspondence for computations over blocks, including empty flows. -/
theorem array_mapM_spec {α β : Type} (f : α → Result β) (xs : Array α) (ys : Array β)
    (ok : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ i : Nat, Option.mapM f xs[i]? = .ok ys[i]? := by
  have h : xs.toList.mapM f = .ok ys.toList := by rw [← Array.toList_mapM, ok]; rfl
  suffices aux : ∀ (a : List α) (b : List β), a.mapM f = .ok b →
      b.length = a.length ∧ ∀ i : Nat, Option.mapM f a[i]? = .ok b[i]? by
    simpa using aux _ _ h
  intro a
  induction a with
  | nil =>
    intro b hb
    cases hb
    exact ⟨rfl, fun i => by simp; rfl⟩
  | cons x xs ih =>
    intro b hb
    rw [List.mapM_cons] at hb
    cases hx : f x with
    | error e => rw [hx] at hb; contradiction
    | ok y =>
      cases ht : xs.mapM f with
      | error e => rw [hx, ht] at hb; contradiction
      | ok ys =>
        rw [hx, ht] at hb
        cases hb
        obtain ⟨length, pointwise⟩ := ih ys ht
        refine ⟨by simp [length], ?_⟩
        intro i
        cases i with
        | zero => simp only [List.getElem?_cons_zero, Option.mapM, hx]; rfl
        | succ i => exact pointwise i

theorem selected (p q : Checked) (passes : List String)
    (ok : p.optimize passes = .ok q) : passes ⊆ p.defaultPasses := by
  unfold Checked.optimize at ok
  split at ok
  · contradiction
  rename_i h
  intro x hx
  simpa using List.find?_eq_none.mp h x hx

theorem successful (p q : Checked) (passes : List String)
    (ok : p.optimize passes = .ok q) :
    q.flow.qubits = p.flow.qubits ∧ q.flow.registers = p.flow.registers ∧
    q.flow.blocks.size = p.flow.blocks.size ∧ q.flow.params = p.flow.params ∧
    q.flow.coefficients = p.flow.coefficients ∧
    ∀ i : Nat, Option.mapM (block p.flow.params passes) p.flow.blocks[i]? = .ok q.flow.blocks[i]? := by
  unfold Checked.optimize at ok
  split at ok
  · contradiction
  cases h : p.flow.blocks.mapM (block p.flow.params passes) with
  | error e => rw [h] at ok; contradiction
  | ok bs =>
    rw [h] at ok
    have eq := (Flow.validate_sound ok).1
    obtain ⟨len, rows⟩ := array_mapM_spec _ _ _ h
    rw [eq]
    exact ⟨rfl, rfl, len, rfl, rfl, rows⟩

end Optimize

end LLVQM
