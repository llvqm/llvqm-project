import LLVQM.Control.Source
import LLVQM.Control.Session

/-! Lower each runtime loop once. A label captures the ordered lexical
    environment at its declaration. Transfers read its prefix of the current
    bindings, dropping locals introduced by inner scopes. -/
namespace LLVQM.Control.Source

private structure Val where
  shape : Shape
  args : List Operand
  deriving Inhabited

private def Val.lit : Value → Val
  | .nat n => ⟨.scalar .nat, [.nat n]⟩
  | .bool b => ⟨.scalar .bool, [.bool b]⟩

private structure Local where
  name : String
  val : Val
  writable : Bool := false
  wire : Option Nat := none
  deriving Inhabited

private def Local.qubit (name : String) (q : Nat) : Local :=
  {name, val := ⟨.unit, []⟩, wire := some q}

private structure Label where
  id : Nat
  params : List Param
  locals : Array Local
  deriving Inhabited

private structure Context where
  functions : List Fn
  classical : Bool
  chain : List String
  result : Shape
  base : Nat := 0
  caller : Option Label := none
  loopTargets : Option (Label × Label) := none
  allowedWires : Option (Std.HashSet Nat) := none
  nested : Bool := false

private structure Builder where
  ports : Std.HashSet String
  current : Label
  locals : Array Local
  ops : Array RuntimeOp := #[]
  active : Bool := true
  blocks : Array (BlockF RuntimeOp) := #[]
  incoming : Std.HashSet Nat := {}
  nextId : Nat := 1
  counter : Nat := 0
  qubits : Nat := 0
  hosts : Array String := #[]
  angleParams : Array String := #[]
  declared : Std.HashSet String := {}
  budget : Nat := 100000
  parameterBudget : Nat := 1000000
  /-- Record positions as we emit, before sorting the blocks by label. -/
  site : String × String := ("", "")
  sites : Array (Nat × Nat × String × String) := #[]
  hostOutputs : Array String := #[]

private abbrev M := StateT Builder Result

private def tick : M Unit := do
  let n := (← get).budget
  if n == 0 then throw "control expansion exceeds the size budget"
  modify fun s => {s with budget := n - 1}

private def fresh : M String := do
  let mut i := (← get).counter
  while (← get).ports.contains s!"v{i}" do i := i + 1
  modify fun s => {s with counter := i + 1}
  return s!"v{i}"

private def mark (s : Builder) : Builder :=
  {s with sites := s.sites.push (s.current.id, s.ops.size, s.site)}

/-- The projection asks for a description only when reporting an error. -/
private def Builder.describe (s : Builder) (block instruction : Nat) : String := Id.run do
  let addr := instructionSite block instruction
  for (i, j, _, site) in s.sites do
    if i == block && j == instruction && !site.isEmpty then return s!"{site}: {addr}"
  return addr

private def emit (op : RuntimeOp) : M Unit :=
  modify fun s => {mark s with ops := s.ops.push op}

private def label (extra : Option Local := none) : M Label := do
  tick
  let s ← get
  let mut locals := #[]
  let mut params := #[]
  for x in (if let some a := extra then s.locals.push a else s.locals) do
    let mut args := #[]
    if params.size + x.val.shape.width > s.parameterBudget then
      throw "too many block parameters during control expansion"
    for ty in x.val.shape.types do
      let n ← fresh
      params := params.push (⟨n, ty⟩ : Param)
      args := args.push (Operand.ref n)
    locals := locals.push {x with val := {x.val with args := args.toList}}
  modify fun t => {t with nextId := s.nextId + 1, parameterBudget := s.parameterBudget - params.size}
  return ⟨s.nextId, params.toList, locals⟩

private def enter (dst : Label) : M Unit :=
  modify fun s => {s with current := dst, locals := dst.locals, ops := #[],
                          active := s.incoming.contains dst.id}

private def edge (dst : Label) (extra : Option Val := none) : M Edge := do
  let locals := (← get).locals
  let n := dst.locals.size - (if extra.isSome then 1 else 0)
  let args := (locals.extract 0 n).toList.flatMap (·.val.args)
  return ⟨dst.id, args ++ (extra.map Val.args).getD []⟩

private def finish (term : Terminator) : M Unit := do
  let s ← get
  let b := {id := s.current.id, params := s.current.params, ops := s.ops.toList,
            term : BlockF RuntimeOp}
  let incoming := term.edges.foldl (fun set e => set.insert e.target) s.incoming
  set {mark s with blocks := s.blocks.push b, active := false, incoming}

private def jump (dst : Label) : M Unit := do
  if (← get).active then finish (.jump (← edge dst))

private def lookup (ctx : Context) (name : String) : M (Nat × Local) := do
  let locals := (← get).locals
  for i in [ctx.base:locals.size] do
    let j := locals.size - 1 - (i - ctx.base)
    if locals[j]!.name == name then return (j, locals[j]!)
  throw s!"unknown or out-of-scope local '{name}'"

private def wire (ctx : Context) (name : String) : M Nat := do
  let some q := (← lookup ctx name).2.wire | throw s!"expected a static wire '{name}'"
  if let some allowed := ctx.allowedWires then
    unless allowed.contains q do throw s!"wire '{name}' is outside the loop's using list"
  return q

/-- Resolve the list in the enclosing scope. IDs survive renaming by
    inlined helpers and static iteration. An inner loop can only narrow it. -/
private def loopScope (ctx : Context) (wires : Option (List String)) : M Context := do
  let some names := wires | return ctx
  if ctx.classical then throw "LLC 2: qwhile and qrepeat require LLQ 2"
  let mut allowed : Std.HashSet Nat := {}
  for name in names do
    let q ← wire ctx name
    if allowed.contains q then throw s!"duplicate wire '{name}' in using list"
    allowed := allowed.insert q
  return {ctx with allowedWires := some allowed}

private def checkType (expected : Option Shape) (v : Val) : M Val := do
  if let some ty := expected then
    unless ty == v.shape do throw s!"type mismatch: expected {ty.describe}, got {v.shape.describe}"
  return v

private def scalar (v : Val) : M (Ty × Operand) := do
  let ⟨.scalar ty, [x]⟩ := v | throw "expected a Bool or Nat"
  return (ty, x)

private def zeroes (t : Shape) : Result (List Operand) := do
  if t.width > 100000 then throw "data layout exceeds 100000 lanes"
  return t.types.map fun ty => if ty == .bool then .bool false else .nat 0

private def number (digits : String) (expected : Option Shape) : Result Val := do
  if digits.length > maxDigits + 1 then throw "integer literal exceeds digit limit"
  let some z := digits.toInt? | throw "expected an integer literal"
  let (p,n) := intLanes z
  if z.natAbs ≥ 10^maxDigits then throw "integer literal exceeds digit limit"
  let some (.integer k) := expected | do
    if z < 0 then return ⟨.integer "Int", [.nat p,.nat n]⟩
    return Val.lit (.nat p)
  unless fitsInteger k p n do throw s!"{digits} is outside {k}"
  return ⟨.integer k, [.nat p,.nat n]⟩

private def compute (op : Prim) (args : List Operand) : M Operand := do
  tick
  let out ← fresh
  emit (.data (.compute out op args))
  return .ref out

private def boolArg (v : Val) : M Operand := do
  let ⟨.scalar .bool, [b]⟩ := v | throw "expected Bool"
  return b

private def choose (bit : Operand) (a b : Val) : M Val := do
  discard <| checkType (some a.shape) b
  let args ← (a.args.zip b.args).mapM fun (x,y) => compute .select [bit,x,y]
  return ⟨a.shape,args⟩

private def lanes : Val → M (Operand × Operand)
  | ⟨.integer _, [p,n]⟩ => pure (p,n)
  | ⟨.scalar .nat, [p]⟩ => pure (p,.nat 0)
  | v => throw s!"expected an integer, got {v.shape.describe}"

private def integerOp (op : Prim) (a b : Val) : M Val := do
  let (p,n) ← lanes a
  let (q,m) ← lanes b
  -- Cross sums compare the represented differences. Arithmetic widens
  -- before it normalizes, so a fixed-width operation never wraps.
  let (l,r) ← match op with
    | .add => pure (← compute .add [p,q], ← compute .add [n,m])
    | .sub | .eq | .lt => pure (← compute .add [p,m], ← compute .add [n,q])
    | .mul => do
      let pos ← compute .add [← compute .mul [p,q], ← compute .mul [n,m]]
      let neg ← compute .add [← compute .mul [p,m], ← compute .mul [n,q]]
      pure (pos,neg)
    | _ => throw s!"invalid integer operation {repr op}"
  if op == .lt || op == .eq then return ⟨.scalar .bool, [← compute op [l,r]]⟩
  return ⟨.integer "Int", [← compute .sub [l,r], ← compute .sub [r,l]]⟩

private def convertNumber (kind : String) (a : Val) : M Val := do
  let (p,n) ← lanes a
  if kind == "Int" then return ⟨.integer "Int", [p,n]⟩
  let some (hi,lo) := intLimits kind | throw s!"unknown fixed integer type {kind}"
  let big ← compute .lt [.nat hi,p]
  let small ← compute .lt [.nat lo,n]
  let ok ← compute .not [← compute .or [big,small]]
  return ⟨.optional (.integer kind), [ok, ← compute .select [ok,p,.nat 0],
    ← compute .select [ok,n,.nat 0]]⟩

private def project (v : Val) (label : String) : M Val := do
  let mut ty := v.shape
  let mut args := v.args
  while let .field k a rest := ty do
    if k == label then return ⟨a,args.take a.width⟩
    ty := rest
    args := args.drop a.width
  match v.shape, label with
  | .pair a _, "1" | .pair a _, "fst" => return ⟨a,v.args.take a.width⟩
  | .pair a b, "2" | .pair a b, "snd" => return ⟨b,v.args.drop a.width⟩
  | .array n _, "size" | .vector n, "size" => return Val.lit (.nat n)
  | _, _ => throw s!"unknown field '{label}' for {v.shape.describe}"

private def indexValue (v : Val) (i : Val) : M Val := do
  let ⟨.scalar .nat,[idx]⟩ := i | throw "array index must be a Nat"
  let (length, ty) ← match v.shape with
    | .vector n => pure (n, Shape.scalar .bool)
    | .array n t => pure (n,t)
    | _ => throw "indexing requires an array"
  let zeros ← ofExcept (zeroes ty)
  let w := ty.width
  if let .nat k := idx then
    if k < length then return ⟨.optional ty, .bool true :: (v.args.drop (k*w)).take w⟩
    return ⟨.optional ty, .bool false :: zeros⟩
  let mut found := Val.mk ty zeros
  let mut items := v.args
  for k in [:length] do
    let yes ← compute .eq [idx, .nat k]
    found ← choose yes ⟨ty, items.take w⟩ found
    items := items.drop w
  return ⟨.optional ty, (← compute .lt [idx,.nat length]) :: found.args⟩

private partial def eval (ctx : Context) (e : Expr) (expected : Option Shape := none) : M Val := do
  tick
  let value ← match e with
    | .lit v => pure (Val.lit v)
    | .numeral ds => ofExcept (number ds expected)
    | .typed ty x => eval ctx x (some ty)
    | .project x k => project (← eval ctx x) k
    | .convert k x => convertNumber k (← eval ctx x)
    | .index xs i => indexValue (← eval ctx xs) (← eval ctx i)
    | .array xs | .vector xs => do
      let mut item := match expected with
        | some (.array _ a) => some a
        | some (.vector _) => some (.scalar .bool)
        | _ => if e matches .vector [] then some (.scalar .bool) else none
      let mut values := #[]
      for x in xs do
        let v ← eval ctx x item
        item := some v.shape
        if values.size + v.args.length > 100000 then throw "array layout exceeds 100000 lanes"
        values := values ++ v.args.toArray
      let some ty := item | throw "empty array needs a type"
      let shape := if ty == .scalar .bool then Shape.vector xs.length else .array xs.length ty
      pure ⟨shape,values.toList⟩
    | .field k x rest => do
      let (item,tail) := match expected with
        | some (.field _ a b) => (some a,some b)
        | _ => (none,none)
      let a ← eval ctx x item
      let b ← eval ctx rest tail
      let mut t := b.shape
      while let .field name _ next := t do
        if k == name then throw s!"duplicate field '{k}'"
        t := next
      pure ⟨.field k a.shape b.shape,a.args ++ b.args⟩
    | .inject right x => do
      let some (.sum a b) := expected | throw "variant constructor requires a Sum type"
      let v ← eval ctx x (some (if right then b else a))
      let payload ← if right then pure ((← ofExcept (zeroes a)) ++ v.args)
        else pure (v.args ++ (← ofExcept (zeroes b)))
      pure ⟨.sum a b, .bool right :: payload⟩
    | .cases subject opt lx left rx right => do
      let v ← eval ctx subject
      let tag :: payload := v.args | throw "expected a variant"
      let (a,b) ← match v.shape, opt with
        | .optional item, true => pure (Shape.unit, item)
        | .sum a b, false => pure (a,b)
        | _, _ => throw "patterns do not match the variant type"
      let arm (name : String) (val : Val) (body : Expr) (ty : Option Shape) : M Val := do
        let base := (← get).locals.size
        modify fun s => {s with locals := s.locals.push {name, val}}
        let result ← eval ctx body ty
        modify fun s => {s with locals := s.locals.shrink base}
        pure result
      let l ← arm lx ⟨a,payload.take a.width⟩ left expected
      let r ← arm rx ⟨b,payload.drop a.width⟩ right (some l.shape)
      choose tag r l
    | .localVar name => do
      let (_, x) ← lookup ctx name
      if x.wire.isSome then throw "a wire is not a classical value"
      pure x.val
    | .unit => pure ⟨.unit, []⟩
    | .pair a b => do
      let (left, right) := match expected with
        | some (.pair l r) => (some l, some r)
        | _ => (none, none)
      let x ← eval ctx a left
      let y ← eval ctx b right
      pure ⟨.pair x.shape y.shape, x.args ++ y.args⟩
    | .present x => do
      let ty := match expected with | some (.optional t) => some t | _ => none
      let v ← eval ctx x ty
      pure ⟨.optional v.shape, .bool true :: v.args⟩
    | .absent => do
      let some (.optional ty) := expected | throw "none requires an Option type"
      if ty.width >= 100000 then throw "option width exceeds 100000"
      let zeros := ty.types.map fun t => if t == .bool then Operand.bool false else .nat 0
      pure ⟨.optional ty, .bool false :: zeros⟩
    | .measure name => do
      let out ← fresh
      emit (.data (.measure out (← wire ctx name)))
      pure ⟨.scalar .bool, [.ref out]⟩
    | .prim .select [cond,x,y] => do
      let b ← boolArg (← eval ctx cond)
      let a ← eval ctx x expected
      choose b a (← eval ctx y (some a.shape))
    | .prim op args => do
      let vs ← args.mapM fun x => eval ctx x
      if let [a,b] := vs then
        if (a.shape matches .integer _) || (b.shape matches .integer _) then
          return ← checkType expected (← integerOp op a b)
      let (types, xs) := (← vs.mapM scalar).unzip
      let some ty := op.infer types | throw s!"invalid arguments to {repr op}"
      let out ← fresh
      emit (.data (.compute out op xs))
      pure ⟨.scalar ty, [.ref out]⟩
    | .host name fn args => do
      let (types, xs) := (← args.mapM fun x => eval ctx x >>= scalar).unzip
      unless types == fn.args do throw s!"host '{name}': argument type or count mismatch"
      let out ← fresh
      emit (.call out fn xs)
      let chain := String.intercalate " → " (ctx.chain ++ [name])
      modify fun s => {s with hosts := s.hosts.push chain, hostOutputs := s.hostOutputs.push out}
      pure ⟨.scalar fn.result, [.ref out]⟩
  checkType expected value

/-- A source condition is evaluated once. The two continuations carry
    the polarity, so a negation needs no extra classical instruction. -/
structure Guard (α : Type) where
  test : Expr
  yes : α
  no : α

def guard (x : Expr) (yes no : α) : Guard α :=
  match x with
  | .prim .not [e] => ⟨e, no, yes⟩
  | e => ⟨e, yes, no⟩

inductive LoopExit where
  | fallthrough | next | exitLoop

def loopEdge (again done : α) : LoopExit → α
  | .fallthrough | .next => again
  | .exitLoop => done

structure Loop (α : Type) where
  entry : α
  first : α
  done : α
  test : Option (Guard α)

/-- A repeat loop enters the body directly. A while loop reevaluates
    its header on both fallthrough and continue. -/
def loop (cond : Option Expr) (header body done : α) : Loop α :=
  match cond with
  | none => ⟨header, header, done, none⟩
  | some x => ⟨header, body, done, some (guard x body done)⟩

private def branch (ctx : Context) (g : Guard Label) : M Unit := do
  let (_, test) ← scalar (← eval ctx g.test (some (.scalar .bool)))
  finish (.br test (← edge g.yes) (← edge g.no))

private def declare (x : Local) : M Unit :=
  modify fun s => {s with locals := s.locals.push x}

private def returnValue (ctx : Context) (v : Val) : M Unit := do
  match ctx.caller with
  | some dst => finish (.jump (← edge dst (some v)))
  | none =>
    -- Check non-entry helpers with an empty public layout if they return Nat.
    finish (.ret (if ctx.result.types.contains .nat then [] else v.args))

private def resolve (functions : List Fn) (name : String) (arity : Nat) : Result Fn := do
  let some f := functions.find? (·.name == name) | throw s!"unknown control helper '{name}'"
  unless f.args.length == arity do throw s!"'{name}' expects {f.args.length} arguments"
  return f

/-- Resolve all actuals in the caller before introducing any formal, including
    when a formal shadows a later actual. Check aliases by wire ID. -/
private def bindArgs (ctx : Context) (f : Fn) (args : List Expr) : M Unit := do
  let mut bound := #[]
  let mut used : Std.HashSet Nat := {}
  for formal in f.args, arg in args do
    match formal with
    | .scalar p =>
      bound := bound.push ({name := p.name, val := ← eval ctx arg (some (.scalar p.type))} : Local)
    | .data name ty =>
      bound := bound.push ({name, val := ← eval ctx arg (some ty)} : Local)
    | .wire name =>
      let .localVar id := arg | throw s!"expected a static wire for '{name}' in '{f.name}'"
      let q ← wire ctx id
      if used.contains q then throw s!"duplicate wire '{id}' in call to '{f.name}'"
      used := used.insert q
      bound := bound.push (.qubit name q)
  for x in bound do declare x

mutual
private partial def sequence (ctx : Context) (body : List Stmt) (dest : Option Label) : M Unit := do
  let size := body.length
  for stmt in body, i in [:size] do
    let last := if i + 1 == size then dest else none
    statement ctx stmt last
  if let some dst := dest then jump dst

private partial def statement (ctx : Context) (stmt : Stmt) (tail : Option Label) : M Unit := do
  if let .site loc body := stmt then
    let previous := (← get).site
    modify fun s => {s with site := (ctx.chain.getLast?.getD "", loc)}
    try statement ctx body tail
    catch msg => throw s!"{loc}: {msg}"
    modify fun s => {s with site := previous}
    return
  tick
  unless (← get).active do throw "unreachable statement"
  match stmt with
  | .site .. => unreachable!
  | .bind name writable ty e =>
    declare {name, writable, val := ← eval ctx e ty}
  | .assign name e =>
    let (i, x) ← lookup ctx name
    unless x.writable do throw s!"'{name}' is immutable"
    let val ← eval ctx e (some x.val.shape)
    modify fun s => {s with locals := s.locals.set! i {x with val}}
  | .call name writable ty callee args =>
    let f ← resolve ctx.functions callee args.length
    if ctx.chain.contains callee then throw s!"recursive call to '{callee}', use a loop"
    let caller ← match name with
      | some id => do
        let v ← checkType ty ⟨f.result, []⟩
        some <$> label (some {name := id, writable, val := v})
      | none => do
        discard <| checkType (some ctx.result) ⟨f.result, []⟩
        pure ctx.caller
    let base := (← get).locals.size
    bindArgs ctx f args
    let child := {ctx with
      chain := ctx.chain ++ [callee], base, loopTargets := none,
      caller, result := f.result, nested := true}
    sequence child f.body none
    if (← get).active then throw s!"missing return in '{callee}'"
    if name.isSome then
      if let some dst := caller then enter dst
  | .branch cond yes no =>
    let one ← label
    let join ← match tail with | some dst => pure dst | none => label
    let zero ← if no.isEmpty then pure join else label
    branch ctx (guard cond one zero)
    let inner := {ctx with nested := true}
    enter one
    sequence inner yes (some join)
    unless no.isEmpty do
      enter zero
      sequence inner no (some join)
    if tail.isNone then enter join
  | .loop cond body wires =>
    let ctx ← loopScope ctx wires
    let header ← label
    let first ← if cond.isSome then label else pure header
    let done ← label
    let plan := loop cond header first done
    jump plan.entry
    if let some test := plan.test then
      enter plan.entry
      branch ctx test
    enter plan.first
    sequence {ctx with loopTargets := some (plan.entry, plan.done), nested := true}
      body (some (loopEdge plan.entry plan.done .fallthrough))
    enter plan.done
  | .angleParam name =>
    if ctx.classical then throw "LLC 2: qparam requires LLQ 2"
    -- A helper may be inlined repeatedly. Equal names in the expanded
    -- program denote a single parameter in first-declaration order.
    let s ← get
    unless s.declared.contains name do
      if s.angleParams.size >= 4096 then throw "too many angle parameters"
      set {s with angleParams := s.angleParams.push name, declared := s.declared.insert name}
  | .staticFor binder domain body =>
    if ctx.classical then throw "LLC 2: qfor static requires LLQ 2"
    let count := domain.size
    if count > (← get).budget then throw "qfor static exceeds the control expansion size budget"
    -- The witness for an empty wire list exists only during validation.
    let witness := (← get).qubits
    let allowedWires := if domain matches .wires [] then
        ctx.allowedWires.map (·.insert witness)
      else ctx.allowedWires
    let inner := {ctx with nested := true, loopTargets := none, allowedWires}
    let base := (← get).locals.size
    let wires ← match domain with
      | .wires names => (·.toArray) <$> names.mapM (wire ctx)
      | .range .. => pure #[]
    -- An empty expansion still checks the body once using a witness. Keep
    -- its validation cost, but discard all instructions, sites and effects.
    let saved ← if count == 0 then do
        let s ← get
        set {s with blocks := #[], ops := #[], sites := #[],
                    qubits := s.qubits + (if domain matches .wires _ then 1 else 0)}
        pure (some s)
      else pure none
    for i in [:max 1 count] do
      tick
      match domain with
      | .range start _ => declare {name := binder, val := .lit (.nat (start + i))}
      | .wires _ => declare (.qubit binder (wires[i]?.getD witness))
      sequence inner body none
      -- Only carry updates to outer variables into the next copy.
      modify fun s => {s with locals := s.locals.shrink base}
    if let some s := saved then
      if (← get).active then finish (.fail "empty qfor")
      let checked ← get
      let p : RuntimeProgram := {
        entry := 0, qubits := checked.qubits,
        params := checked.angleParams.toList, blocks := checked.blocks}
      let (flow, location) := p.quantumProjection RuntimeOp.signature checked.describe
      ofExcept (flow.checkWith location)
      set {s with budget := checked.budget, parameterBudget := checked.parameterBudget}
  | .exitLoop | .next =>
    let some (again, done) := ctx.loopTargets | throw "break or continue outside a loop"
    jump (loopEdge again done (if stmt matches .next then .next else .exitLoop))
  | .ret e => returnValue ctx (← eval ctx e (some ctx.result))
  | .fail reason => finish (.fail reason)
  | .alloc name =>
    if ctx.nested || (← get).current.id != 0 then
      throw "qubit allocation must be static in the entry block"
    let n := (← get).qubits
    declare (.qubit name n)
    modify fun s => {s with qubits := n + 1}
  | .quantum name names angles =>
    let qs ← names.mapM (wire ctx)
    match name, qs with
    | "reset", [q] => emit (.data (.reset q))
    | "barrier", _ => emit (.data (.barrier qs))
    | _, _ =>
      let some g := findGate name | throw s!"unknown gate '{name}'"
      emit (.data (.gate g qs angles))
end

structure Lowered where
  program : RuntimeProgram
  hosts : Array String
  sites : Array (Nat × Nat × String × String) := #[]
  hostOutputs : Array String := #[]

structure Projection where
  params : Std.HashMap Nat (List Param)
  live : Std.HashSet String

namespace Projection

def keep (l : Projection) (p : Param) := l.live.contains p.name

def select (l : Projection) (ps : List Param) (xs : List α) : List α :=
  (ps.zip xs).filterMap fun (p, x) => if l.keep p then some x else none

def edge (l : Projection) (e : Edge) : Edge :=
  {e with args := l.select (l.params.getD e.target []) e.args}

def term (l : Projection) : Terminator → Terminator
  | .jump e => .jump (l.edge e)
  | .br c y n => .br c (l.edge y) (l.edge n)
  | t => t

def block (l : Projection) (b : BlockF RuntimeOp) : BlockF RuntimeOp :=
  {b with params := b.params.filter l.keep, term := l.term b.term}

def project (l : Projection) (p : RuntimeProgram) : RuntimeProgram :=
  {p with blocks := p.blocks.map l.block}

def kept (l : Projection) : Operand → Bool
  | .ref x => l.live.contains x
  | _ => true

def uses (l : Projection) : RuntimeOp → Bool
  | .call _ _ args | .data (.compute _ _ args) => args.all l.kept
  | _ => true

def reads (l : Projection) : Terminator → Bool
  | .br c .. => l.kept c
  | .ret bits => bits.all l.kept
  | _ => true

/-- Check the dataflow solution independently. Operands used only for
    discarded parameters need not be kept, including cyclic dependencies. -/
def accepts (l : Projection) (b : BlockF RuntimeOp) : Bool :=
  l.params.getD b.id [] == b.params && b.ops.all l.uses && l.reads b.term &&
    b.term.edges.all (fun e => (l.edge e).args.all l.kept)

def valid (l : Projection) (p : RuntimeProgram) : Bool :=
  l.params.getD p.entry [] == p.inputs && p.inputs.all l.keep &&
    p.blocks.toList.all l.accepts

end Projection

/-- Generated names are fresh across the whole function. Mark the operands
    actually read by operations and terminators, then follow each live block
    parameter back to all of its incoming operands. This discards even a
    cycle of parameters that do nothing but pass each other around. -/
def liveness (p : RuntimeProgram) : Projection := Id.run do
  let params := p.blocks.foldl (fun m b => m.insert b.id b.params)
    ({} : Std.HashMap Nat (List Param))
  let mut incoming : Std.HashMap String (List String) := {}
  let mut pending := p.inputs.map Param.name
  let refs := fun (args : List Operand) => args.filterMap fun
    | .ref x => some x
    | _ => none
  for b in p.blocks do
    for op in b.ops do
      match op with
      | .call _ _ args | .data (.compute _ _ args) => pending := refs args ++ pending
      | _ => pure ()
    match b.term with
    | .br test .. => pending := refs [test] ++ pending
    | .ret bits => pending := refs bits ++ pending
    | _ => pure ()
    for e in b.term.edges do
      for dst in params[e.target]!, x in e.args do
        if let .ref src := x then
          incoming := incoming.insert dst.name (src :: incoming.getD dst.name [])
  let mut live : Std.HashSet String := {}
  while let n :: rest := pending do
    pending := rest
    if live.contains n then continue
    live := live.insert n
    pending := incoming.getD n [] ++ pending
  return ⟨params, live⟩

private def lowerOne (classical : Bool) (functions : List Fn) (f : Fn) (selection : Option Entry) :
    Result Lowered := do
  if let some entry := selection then
    unless entry.args.length == f.args.length do throw s!"'{f.name}' expects {f.args.length} arguments"
  if f.result.width > 100000 then throw "output width exceeds 100000"
  let hasNat := f.result.types.contains .nat
  if selection.isSome && hasNat then throw "a Nat result needs an explicit bit encoding"
  let mut inputs := #[]
  let mut locals := #[]
  let mut names : Std.HashSet String := {}
  let actuals := (selection.map (·.args.toArray)).getD #[]
  let mut qubits := 0
  for formal in f.args, i in [:f.args.length] do
    if names.contains formal.name then throw s!"duplicate parameter '{formal.name}'"
    names := names.insert formal.name
    if let .data name shape := formal then
      if shape.width > 100000 then throw s!"'{name}' exceeds data layout limit"
      if let some arg := actuals[i]? then
        let v ← match arg with
          | .number d => number d (some shape)
          | .constant (.nat n) => number (toString n) (some shape)
          | _ => throw s!"'{name}' requires an integer literal or a structured helper argument"
        unless v.shape == shape do throw s!"expected {shape.describe} for '{name}'"
        locals := locals.push {name, val := v}
      else
        let mut vs := #[]
        for ty in shape.types, j in [:shape.width] do
          let key := s!"arg{i}_{j}"
          inputs := inputs.push ⟨key,ty⟩
          vs := vs.push (Operand.ref key)
        locals := locals.push {name, val := ⟨shape,vs.toList⟩}
      continue
    let .scalar p := formal | do
      if classical then throw "LLC 2: a Qubit parameter requires LLQ 2"
      if selection.isSome then throw s!"'{f.name}' takes a Qubit and cannot be an entry point"
      locals := locals.push (Local.qubit formal.name qubits)
      qubits := qubits + 1
      continue
    let arg := actuals[i]?.getD (.port ⟨s!"arg{i}", p.type⟩)
    let val ← match arg with
      | .port param => do
        inputs := inputs.push param
        pure (Val.mk (.scalar param.type) [.ref param.name])
      | .constant x => pure (Val.lit x)
      | .number d => number d (some (.scalar p.type))
    unless val.shape == .scalar p.type do throw s!"expected {p.type} for '{p.name}'"
    locals := locals.push ({name := p.name, val} : Local)
  let site : Label := ⟨0, inputs.toList, locals⟩
  let init := {ports := .ofList (site.params.map Param.name), current := site, locals, qubits : Builder}
  let ctx := {functions, classical, chain := [f.name], result := f.result, nested := qubits > 0 : Context}
  let (_, s) ← (sequence ctx f.body none).run init
  if s.active then throw s!"missing return in '{f.name}'"
  let width := if hasNat then 0 else f.result.width
  let p : RuntimeProgram := {
    inputs := site.params, qubits := s.qubits, params := s.angleParams.toList, entry := 0,
    blocks := s.blocks.qsort (·.id < ·.id), registers := [⟨"out", width⟩]}
  p.checkWith RuntimeOp.signature s.describe
  return {program := p, hosts := s.hosts, sites := s.sites, hostOutputs := s.hostOutputs}

/-- Reuse the static graph and layout checks on type witnesses. No shot,
    callback, input value, or loop iteration is needed. -/
def checkDefinition (classical : Bool) (functions : List Fn) (f : Fn)
    (selection : Option Entry := none) : Result Unit := do
  let r ← lowerOne classical functions f selection
  if classical && !r.program.isClassical then throw s!"LLC 2: quantum operation in '{f.name}'"

/-- Check all definitions, including unused helpers. Only calls reachable
    syntactically from the selected entry determine its execution mode. -/
def resolveEntry (classical : Bool) (functions : List Fn) (entry : Entry) : Result Lowered := do
  let mut names : Std.HashSet String := {}
  for f in functions do
    if names.contains f.name then throw s!"duplicate control definition '{f.name}'"
    names := names.insert f.name
    if f.name == entry.name then continue
    checkDefinition classical functions f
  let f ← resolve functions entry.name entry.args.length
  let r ← lowerOne classical functions f (some entry)
  if classical && !r.program.isClassical then
    throw s!"LLC 2: quantum operation in '{entry.name}'"
  return r

def lower (classical : Bool) (functions : List Fn) (entry : Entry) : Result Lowered := do
  let r ← resolveEntry classical functions entry
  let l := liveness r.program
  unless l.valid r.program do throw "inconsistent control parameter projection"
  let p := l.project r.program
  p.checkWith RuntimeOp.signature
  return {r with program := p}

def portableOp : RuntimeOp → Result Instruction
  | .data inst => .ok inst
  | .call .. => .error "host-only entry has no portable representation"

def portableBlock (b : BlockF RuntimeOp) : Result Block := do
  let ops ← b.ops.mapM portableOp
  return {b with ops}

/-- Refuse any host operation on conversion, independently of the summary. -/
def Lowered.portable (r : Lowered) : Result Checked := do
  let blocks ← r.program.blocks.mapM portableBlock
  Program.validate {r.program with blocks}

open Lean (Json toJson)

private def marker := "llvqm.control/2 "

/-- A build-time view of a trusted program. Host calls are opaque fences.
    There is deliberately no decoder from this view to a callback. -/
def Lowered.layout (r : Lowered) : Json :=
  let p := r.program
  let view : RuntimeOp → Json
    | .data op => toJson op
    | .call out fn args => Json.mkObj [
        ("op", .str "host"), ("out", .str out), ("args", toJson args),
        ("types", toJson fn.args), ("result", toJson fn.result)]
  let blocks := p.blocks.map fun b => {b with ops := b.ops.map view : BlockF Json}
  Json.mkObj [
    ("format", .str "llvqm.host-layout/1"), ("inputs", toJson p.inputs), ("qubits", toJson p.qubits),
    ("params", toJson p.params), ("coefficients", toJson p.coefficients),
    ("registers", toJson p.registers), ("entry", toJson p.entry), ("blocks", toJson blocks)]

private def selectedArg : Argument → Json
  | .port p => toJson p
  | .constant (.bool b) => toJson b
  | .constant (.nat n) => .str (toString n)
  | .number d => .str d

private structure GateEdit where
  block : Nat
  offset : Nat
  original : List Instruction
  replacement : List Instruction
  deriving Lean.FromJson

/-- Only the gate runs may change. Reuse each original call with its actual
    closure and reject a stale offset, a moved fence or an extra edit. -/
private def replaceGates (p : RuntimeProgram) (text : String) : Result RuntimeProgram := do
  let mut edits : List GateEdit ← Json.parse text >>= Lean.fromJson?
  let mut blocks := #[]
  for b in p.blocks do
    let mut pos := 0
    let mut ops := #[]
    let mut rest := b.ops
    while let current :: tail := rest do
      if let edit :: more := edits then
        if edit.block == b.id && edit.offset == pos then
          if edit.original.isEmpty then throw "empty gate edit"
          for expected in edit.original do
            let .data (.gate g qs angles) :: next := rest
              | throw s!"block {b.id}, instruction {pos}: expected a gate"
            unless expected == .gate g qs angles do
              throw s!"block {b.id}, instruction {pos}: stale gate edit"
            rest := next
            pos := pos + 1
          for op in edit.replacement do
            unless op matches .gate .. do throw "only gates may replace a gate run"
            ops := ops.push (RuntimeOp.data op)
          edits := more
          continue
      ops := ops.push current
      rest := tail
      pos := pos + 1
    blocks := blocks.push {b with ops := ops.toList}
  unless edits.isEmpty do throw "unapplied gate edits"
  return {p with blocks}

def prepareLinked (p : RuntimeProgram) (edits : String) (bindings : IR.Bindings) (limit : Nat) :
    Result Plan := do
  let initial ← prepareHost p bindings limit
  if edits.isEmpty then return initial
  prepareHost (← replaceGates p edits) bindings limit

/-- `lean --run` calls this after the entire file has elaborated. The only
    data crossing the process boundary are IR, metadata, inputs and observations. -/
def serve (classical : Bool) (functions : List Fn) (entry : Entry) (site := "")
    (indexed := false) : IO Unit := do
  -- Input and result-layout errors attach to the selection. Nested statement
  -- errors retain their more specific location inside this outer range.
  let r ← IO.ofExcept <| (lower classical functions entry).mapError fun message =>
    if site.isEmpty then message else s!"{site}: {message}"
  let p := r.program
  let info := [("inputs", toJson p.inputs), ("qubits", toJson p.qubits),
    ("blocks", toJson p.blocks.size), ("width", toJson p.width),
    ("classical", toJson p.isClassical), ("hosts", toJson r.hosts)]
  let build ← IO.getEnv "LLVQM_CONTROL_BUILD"
  let info := if indexed || build == some "1" then ("entry", toJson entry.name) :: info else info
  let info := if build == some "1" then
      let extra := if r.hosts.isEmpty then [] else
        [("layout", r.layout), ("hostOutputs", toJson r.hostOutputs),
         ("arguments", toJson (entry.args.map selectedArg))]
      ("sites", toJson r.sites) :: (extra ++ info)
    else info
  let output ← IO.getStdout
  if r.hosts.isEmpty then
    let c ← IO.ofExcept r.portable
    output.putStrLn (marker ++ (Json.mkObj (("ir", toJson c.program) :: info)).compress)
  else
    output.putStrLn (marker ++ (Json.mkObj info).compress)
    output.flush
    if (← IO.getEnv "LLVQM_CONTROL_RUN") == some "1" then
      -- Allow the driver to choose gate runs after seeing this exact layout.
      -- Keep the loaded callbacks and initialized modules alive for the shot.
      let edits ← if build == some "1" then do
          let input ← IO.getStdin
          pure (← input.getLine).trimAscii.toString
        else pure ""
      serveShots (prepareLinked p edits) marker

end LLVQM.Control.Source
