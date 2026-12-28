import LLVQM.DSL
import Lean.Elab.Do.Switch

/-! Compile a block that only collects measurements without trying their values.

    The elaborated block is translated into a function that is generic in the
    type β of a measured bit and in the monad. Lean checks its type. Nothing in
    the generic code can turn a β into a Boolean, so a gate, an index, an angle
    or a condition that reads a measured bit makes the translation ill-typed
    and the block stays as it was. At β = `Bool` the kernel compares the
    function with the original block. The compiler then runs it once with
    references to measurements, and the original block is the fallback. -/
namespace LLVQM.ReadoutLoop

/-- An observation whose result is not used. -/
def observe (q : Qubit) (site : Site) : Circuit Unit :=
  .step ⟨"measure", [q.index], [], 0⟩ (.done ()) site

/-- All that generic code can do with a bit β and a monad M. -/
structure Interface (β : Type) (M : Type → Type) where
  known : Bool → β
  run {α : Type} : Circuit α → M α
  bit : Circuit Bool → M β
  bits {n : Nat} : Circuit (Vector Bool n) → M (Vector β n)

@[reducible] def original : Interface Bool Circuit := ⟨fun b => b, fun c => c, fun c => c, fun c => c⟩

abbrev Generic (F : Type → Type) :=
  ∀ (β : Type) (M : Type → Type) [Monad M], Interface β M → M (F β)

/-- A measurement of this block, by its ordinal, or a bit known before. -/
inductive Bit where
  | measured (index : Nat)
  | known (value : Bool)
  deriving BEq

structure Log where
  code : Array (Op × Site) := #[]
  results : Nat := 0
  /-- Wires that the block allocated before its first measurement. -/
  wires : List Qubit
  /-- The next wire after those, unless the block did not allocate any. -/
  next : Option Nat
  fresh : Nat := 0
  deriving BEq

/-- Failure means that the original block has to be used. -/
abbrev Record := StateT Log Option

def push (op : Op) (site : Site) : Record Unit := fun s => do
  let limit := (s.wires.head?.map Qubit.index) <|> s.next
  guard (limit.all fun n => op.wires.all (· < n))
  let results := if op.name == "measure" then s.results+1 else s.results
  return ((), {s with code := s.code.push (op,site), results})

def allocate : Record Qubit := fun s =>
  match s.wires, s.next with
  | q :: wires, _ => some (q, {s with wires})
  | [], some n => some (⟨n⟩, {s with next := some (n+1), fresh := s.fresh+1})
  | [], none => none

/-- A helper called for its effect cannot wait for a measurement. -/
def run {α} : Circuit α → Record α
  | .done a => pure a
  | .alloc f => do run (f (← allocate))
  | .step op next site => do push op site; run next
  | _ => failure

/-- Results for the outcomes one and zero may differ in the measured bit only. -/
def merge (index : Nat) : List Bit → List Bit → Option (List Bit)
  | [], [] => some []
  | a :: as, b :: bs => do
    let bit ← if a == b then some a
      else if a == .known true && b == .known false then some (.measured index)
      else none
    return bit :: (← merge index as bs)
  | _, _ => none

/-- A helper that returns bits. Both outcomes of its own measurements are run,
    up to a fixed number, and have to give the same instructions. A vector that
    is already published as slots needs no outcomes. -/
def outcomes {α} (read : α → List Bool) (slots : Nat → Bool) : Nat → Circuit α → Record (List Bit)
  | _, .done a => return (read a).map .known
  | k, .alloc f => do outcomes read slots k (f (← allocate))
  | k, .step op next site => do push op site; outcomes read slots k next
  | k+1, .sample q f site => do
    let index := (← get).results
    push ⟨"measure", [q], [], 0⟩ site
    let code ← modifyGet fun s => (s.code, {s with code := #[]})
    let start ← get
    let (yes,a) ← outcomes read slots k (f true) start
    let (no,b) ← outcomes read slots k (f false) start
    guard (a == b)
    set {a with code := code ++ a.code}
    merge index yes no
  | _, .terminal (m := m) wires layout _ site => do
    guard (slots m)
    let start := (← get).results
    for q in wires.toList do push ⟨"measure", [q], [], 0⟩ site
    return layout.toList.map fun
      | .measured i => .measured (start+i.val)
      | .fixed b => .known b
  | _, .recorded (m := m) code padding _ => do
    guard (slots m)
    let start := (← get).results
    for (op,site) in code do push op site
    let count := (← get).results - start
    return (List.range m).map fun i => if i < count then .measured (start+i) else .known padding
  | _, _ => failure

def recorder : Interface Bit Record where
  known := .known
  run := run
  bit c := do
    let [b] ← outcomes (fun b => [b]) (fun _ => false) 8 c | failure
    return b
  bits {n} c := do
    let bs ← outcomes Vector.toList (· == n) 8 c
    if h : bs.length = n then return ⟨bs.toArray, by simpa using h⟩ else failure

/-- Turn a log into a circuit. The instructions before `first` are already emitted. -/
abbrev Finish (α β : Type) := (log : Log) → (first : Nat) → α → Option (Circuit β)

def steps {α} (code : Array (Op × Site)) (c : Circuit α) : Circuit α :=
  code.foldr (fun (op,site) next => .step op next site) c

/-- The position of a measurement in the code. -/
def locate (code : Array (Op × Site)) (ordinal : Nat) : Nat := Id.run do
  let mut left := ordinal
  for h : i in [:code.size] do
    if code[i].1.name == "measure" then
      if left == 0 then return i
      left := left-1
  return code.size

/-- `Circuit.recorded` publishes consecutive measurements, then a constant. -/
def finishVector {m} : Finish (Vector Bit m) (Vector Bool m) := fun log first bits => do
  if let some values := bits.mapM fun | .known b => some b | _ => none then
    return steps (log.code.extract first) (.done values)
  let bits := bits.toList
  let start := match bits with
    | .measured i :: _ => i
    | _ => log.results
  let count := (bits.takeWhile (· matches .measured _)).length
  let padding := bits.getLast? == some (.known true)
  guard (bits == (List.range m).map fun i => if i < count then .measured (start+i) else .known padding)
  guard (count == m || start+count == log.results)
  let split := locate log.code start
  return steps (log.code.extract first split) (.recorded (log.code.extract split).toList padding rfl)

def finishBit : Finish Bit Bool := fun log first bit =>
  match bit with
  | .known b => return steps (log.code.extract first) (.done b)
  | .measured i => do
    let split := locate log.code i
    let ({wires := [q], ..},site) ← log.code[split]? | none
    let rest := log.code.extract (split+1)
    return steps (log.code.extract first split) (.sample q (fun b => steps rest (.done b)) site)

def finishValue {α} : Finish α α := fun log first a =>
  return steps (log.code.extract first) (.done a)

/-- The wires allocated later are consecutive, so they can come first. -/
def reserve {α} (first : Nat) : Nat → Circuit α → Circuit α
  | 0, c => c
  | k+1, c => .alloc fun q =>
    if q.index == first then reserve (first+1) k c else .fail "unexpected wire in a readout loop"

/-- Follow the original block to its first measurement, then try the log. -/
def enter {α} (replay : List Qubit → Array (Op × Site) → Option (Circuit α)) :
    Circuit α → List Qubit → Array (Op × Site) → Circuit α
  | .alloc f, wires, code => .alloc fun q => enter replay (f q) (q :: wires) code
  | .step op next site, wires, code => .step op (enter replay next wires (code.push (op,site))) site
  | c@(.sample ..), wires, code => (replay wires.reverse code).getD c
  | c, _, _ => c

def record {F : Type → Type} (finish : Finish (F Bit) (F Bool)) (block : Unit → Circuit (F Bool))
    (generic : Generic F) (_ : generic Bool Circuit original = block ()) : Circuit (F Bool) :=
  let replay (wires : List Qubit) (code : Array (Op × Site)) : Option (Circuit (F Bool)) := do
    let next := wires.getLast?.map (·.index+1)
    let (a,log) ← generic Bit Record recorder {wires, next}
    guard (log.wires.isEmpty && log.code.extract 0 code.size == code)
    return reserve (next.getD 0) log.fresh (← finish log code.size a)
  -- Without an allocation there is no need to run the original block at all.
  (replay [] #[]).getD (enter replay (block ()) [] #[])

open Lean Meta Elab Term

private structure Context where
  bit : Expr
  monad : Expr
  inst : Expr
  interface : Expr
  lctx : LocalContext
  insts : LocalInstances

private structure State where
  types : Array Expr := #[]
  literals : Array (Expr × Expr) := #[]
  /-- Variables bound in circuit code, and those with a translated type. -/
  bound : FVarIdSet := {}
  moved : FVarIdSet := {}
  /-- Calls that can return a measured bit. -/
  readouts : Nat := 0

private abbrev TranslateM := ReaderT Context <| StateRefT State MetaM

/-- Normalize type abbreviations throughout the elaborated term, including
    implicit bind arguments and accumulator types. Leave values opaque. -/
private def readoutTypes (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun x => do
    if let .const n _ := x.getAppFn then
      if (← isReducible n) && (← getConstInfo n).type.getForallBody.isSort &&
          (← inferType x).isSort then
        let t ← whnfR x
        if t.isConstOf ``Bool || t.isAppOf ``Vector || t.isAppOf ``Array then
          return .continue (some t)
    return .continue)

private def vector? (α : Expr) : Option Expr := do
  guard (α.isAppOfArity ``Vector 2 && α.appFn!.appArg!.isConstOf ``Bool)
  return α.appArg!

private def circuit? (type : Expr) : MetaM (Option Expr) := do
  let type ← whnfR type
  return if type.isAppOfArity ``Circuit 1 then some type.appArg! else none

private def mentions (name : Name) (e : Expr) : Bool :=
  (e.find? (·.isConstOf name)).isSome

private def unknownType : TranslateM Expr := do
  let ctx ← read
  let t ← mkFreshExprMVarAt ctx.lctx ctx.insts (mkSort 1)
  modify fun s => {s with types := s.types.push t}
  return t

private def literal (value type : Expr) : TranslateM Expr := do
  let ctx ← read
  let e ← mkFreshExprMVarAt ctx.lctx ctx.insts type
  modify fun s => {s with literals := s.literals.push (e,value)}
  return e

/-- Lean may abstract a bound proof over the entire tuple of mutable
    variables, even if only the loop counter occurs in the proposition.
    Reapply such a lemma to the same counters and empty readout buffers.
    This is used only inside proofs with the original, definitionally equal
    proposition. The generic term and its specialization are checked below. -/
private partial def proofState (x t : Expr) : Expr := Id.run do
  let bool := Lean.mkConst ``Bool
  if t.isAppOfArity ``Array 1 && t.appArg!.isConstOf ``Bool then
    return mkApp (.const ``Array.empty [0]) bool
  if let some n := vector? t then
    return mkApp3 (.const ``Vector.replicate [0]) bool n (Lean.mkConst ``Bool.false)
  if t.isAppOfArity ``Prod 2 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    let left := proofState (.proj ``Prod 0 x) a
    let right := proofState (.proj ``Prod 1 x) b
    return mkApp4 (.const ``Prod.mk t.getAppFn.constLevels!) a b left right
  return x

private def proofArgument? (a : Expr) : TranslateM (Option Expr) := do
  unless ← isProof a do return none
  let moved := (← get).moved
  unless a.hasAnyFVar moved.contains do return some a
  let lctx ← getLCtx
  let candidate := a.replace fun e => do
    let .fvar id := e | none
    guard (moved.contains id)
    let t := (← lctx.find? id).type
    guard (t.isAppOf ``Prod)
    return proofState e t
  if candidate != a && (← isDefEq (← inferType candidate) (← inferType a)) then
    return some candidate
  return none

mutual

/-- Each `Bool` becomes an unknown type, for the type checker to choose between
    `Bool` and β. In circuit code the monad becomes M. -/
private partial def translate (circuit : Bool) (e : Expr) : TranslateM Expr := do
  match e with
  | .mdata d b => return .mdata d (← translate circuit b)
  | .proj s i b => return .proj s i (← translate circuit b)
  | .lam n t b i =>
    let t' ← translate circuit t
    withLocalDecl n i t fun x => return .lam n t' (← scope t t' b x) i
  | .forallE n t b i =>
    let t' ← translate circuit t
    withLocalDecl n i t fun x => return .forallE n t' (← scope t t' b x) i
  | .letE n t v b nondep =>
    let t' ← translate circuit t
    let v' ← translate circuit v
    withLetDecl n t v fun x => return .letE n t' v' (← scope t t' b x) nondep
  | .const .. | .app .. | .fvar .. => e.withApp (application circuit)
  | _ => return e
where
  scope (t t' b x : Expr) : TranslateM Expr := do
    if circuit then modify fun s => {s with bound := s.bound.insert x.fvarId!}
    if t != t' then modify fun s => {s with moved := s.moved.insert x.fvarId!}
    return (← translate circuit (b.instantiate1 x)).abstract #[x]

private partial def application (circuit : Bool) (f : Expr) (args : Array Expr) : TranslateM Expr := do
  let ctx ← read
  let call (head : Expr) := return mkAppN head (← args.mapM argument)
  match f with
  | .const ``Bool _ => unknownType
  | .const ``Bool.false _ | .const ``Bool.true _ => literal f (← unknownType)
  | .const ``instInhabitedBool _ =>
    let t ← unknownType
    return mkApp2 (.const ``Inhabited.mk [1]) t (← literal (.const ``Bool.false []) t)
  | .const name levels =>
    unless circuit do return ← call f
    if name == ``Circuit then return ← call ctx.monad
    if name == ``Circuit.instMonad then return ctx.inst
    let info ← getConstInfo name
    if ← mentionsCircuit info.type then return ← helper f args
    if mentions ``Bool info.type && (← isMatcher name) then
      -- An auxiliary match is stated for `Bool`. Its definition is not.
      return ← translate circuit ((← instantiateValueLevelParams info levels).beta args)
    call f
  | .fvar id => if circuit && !(← get).bound.contains id then helper f args else call f
  | _ => call (← translate circuit f)
where
  argument (a : Expr) : TranslateM Expr := do
    if let some proof ← proofArgument? a then return proof
    translate circuit a
  mentionsCircuit (type : Expr) : MetaM Bool :=
    return mentions ``Circuit type ||
      (← forallTelescopeReducing type fun _ r => return mentions ``Circuit (← whnfR r))

/-- A call to a function with circuits in its type goes through the interface. -/
private partial def helper (f : Expr) (args : Array Expr) : TranslateM Expr := do
  let type ← inferType (mkAppN f args)
  let e := mkAppN f (← args.mapM (translate false))
  if let some α ← circuit? type then return ← through e α
  forallTelescopeReducing type fun xs r => do
    let some α ← circuit? r | return e
    mkLambdaFVars xs (← through (mkAppN e xs) α)
where
  through (e α : Expr) : TranslateM Expr := do
    let ctx ← read
    let α ← whnfR α
    let readout := α.isConstOf ``Bool || (vector? α).isSome
    if readout then modify fun s => {s with readouts := s.readouts+1}
    let (field, args) ←
      if α.isConstOf ``Bool then pure (``Interface.bit, #[e])
      else if let some n := vector? α then pure (``Interface.bits, #[n,e])
      else pure (``Interface.run, #[← translate false α, e])
    return mkAppN (.const field []) (#[ctx.bit, ctx.monad, ctx.interface] ++ args)

end

/-- Record a block of type `Circuit α`. Fail unless it is generic in its measured bits. -/
private def recordBlock (self : Option Name) (e α : Expr) : MetaM Expr := do
  guard !e.hasExprMVar
  -- A recursive call would need its termination proof in every copy.
  -- Functions in a `where` clause are local as well.
  let lctx ← getLCtx
  let recursive (x : FVarId) := (lctx.auxDeclToFullName.get? x).any fun name =>
    !self.any fun self => self != name && self.isPrefixOf name
  guard !(e.hasAnyFVar recursive)
  let type := mkSort 1
  let bool : Expr := .const ``Bool []
  let β := mkBVar 0
  let (result, finish) :=
    if let some m := vector? α then (mkApp2 (.const ``Vector [0]) β (m.liftLooseBVars 0 1), mkApp (.const ``finishVector []) m)
    else if α.isConstOf ``Bool then (β, .const ``finishBit [])
    else (α.liftLooseBVars 0 1, mkApp (.const ``finishValue []) α)
  let result := .lam `β type result .default
  withNewMCtxDepth <| withLocalDeclD `β type fun β =>
    withLocalDeclD `M (.forallE `α type type .default) fun M =>
    withLocalDecl `inst .instImplicit (mkApp (.const ``Monad [0,0]) M) fun inst =>
    withLocalDeclD `interface (mkApp2 (.const ``Interface []) β M) fun interface => do
      let ctx := {bit := β, monad := M, inst, interface, lctx := ← getLCtx, insts := ← getLocalInstances}
      let (body,s) ← (translate true e).run ctx |>.run {}
      guard (s.readouts > 0)
      guard (← isDefEq (← inferType body) (mkApp M (result.beta #[β])))
      check body
      for (l,value) in s.literals do
        unless ← l.mvarId!.isAssigned do
          let known := mkApp4 (.const ``Interface.known []) β M interface value
          l.mvarId!.assign (if (← instantiateMVars (← inferType l)) == β then known else value)
      for t in s.types do
        unless ← t.mvarId!.isAssigned do t.mvarId!.assign bool
      let generic ← mkLambdaFVars #[β,M,inst,interface] (← instantiateMVars body)
      let ordinary := generic.beta #[bool, .const ``Circuit [], .const ``Circuit.instMonad [], .const ``original []]
      guard (← isDefEq ordinary e)
      -- As a lemma, the proof costs the later passes over the definition no recursion depth.
      let same ← abstractProof (← mkEqRefl e)
      return mkAppN (.const ``record []) #[result,finish,.lam `x (.const ``Unit []) e .default,generic,same]

/-- These checks recurse deeper than the elaborator did for the same block. -/
private def attempt {α} (x : MetaM α) : MetaM (Option α) := do
  let start ← saveState
  tryCatchRuntimeEx (some <$> withAtLeastMaxRecDepth 4000 x) fun _ => do
    start.restore
    return none

/-- The two outcomes of a measurement that is not used have the same continuation. -/
private partial def discards (e : Expr) : Expr :=
  e.replace fun e => do
    guard (e.isAppOfArity ``Bind.bind 6)
    let args := e.getAppArgs
    guard (args[0]!.isConstOf ``Circuit && args[4]!.isAppOfArity ``measure 2)
    let .lam name _ body info := args[5]! | none
    guard (!body.hasLooseBVar 0)
    let unit : Expr := .const ``Unit []
    let first := mkAppN (.const ``observe []) args[4]!.getAppArgs
    return mkApp6 e.getAppFn args[0]! args[1]! unit args[3]! first (.lam name unit (discards body) info)

/-- An operation such as `forIn` or `mapM`, at the monad of circuits. -/
private def isLoop (e : Expr) : Bool :=
  e.isApp && e.getAppFn.isConst && e.getAppArgs.any (·.isConstOf ``Circuit) &&
    ![``Bind.bind, ``Pure.pure, ``Monad.toBind, ``Monad.toApplicative, ``Applicative.toPure].any (e.isAppOf ·)

private def isBits (type : Expr) : Bool :=
  type.isConstOf ``Bool || (vector? type).isSome

/-- A loop with a call that returns bits. -/
private def collects (e : Expr) : Bool :=
  isLoop e && (e.find? fun e => e.isApp && e.getAppArgs.any (·.isConstOf ``Circuit) &&
    e.getAppArgs.any isBits).isSome

/-- Measured bits bound one after the other. A vector has an unknown number. -/
private partial def boundBits : Expr → Nat
  | .letE _ _ _ b _ | .lam _ _ b _ | .mdata _ b => boundBits b
  | e =>
    if e.isAppOfArity ``Bind.bind 6 then
      let args := e.getAppArgs
      let bits := if args[2]!.isConstOf ``Bool then 1 else if (vector? args[2]!).isSome then 8 else 0
      bits + boundBits args[5]!
    else 0

/-- Accumulators, then a loop, then the rest of the block. -/
private def startsWithLoop : Expr → Bool
  | .letE _ _ _ b _ => startsWithLoop b
  | e => e.isAppOfArity ``Bind.bind 6 && collects e.getAppArgs[4]!

private def optimize (self : Option Name) (e α : Expr) : MetaM Expr := do
  let e := discards e
  let original := e
  let some (e, α) ← attempt (do return (← readoutTypes e, ← readoutTypes α)) | return original
  let loops := (e.find? collects).isSome
  unless loops || boundBits e ≥ 8 do return original
  if let some r ← attempt (recordBlock self e α) then return r
  unless loops do return original
  -- The end of a block can still be a loop that only collects.
  let rest ← attempt <| Meta.transform e (pre := fun e => do
    if startsWithLoop e then
      if let some α ← circuit? (← inferType e) then
        if let some r ← attempt (recordBlock self e α) then return .done r
    return .continue)
  return rest.getD original

/-- Set while a block is elaborated. Blocks inside it are rewritten with it,
    and no block is elaborated more than twice. -/
def inside : Name := `llvqm.insideCircuit

@[term_elab Lean.Parser.Term.«do»] def elabCircuit : TermElab := fun stx expected? => do
  if (← getOptions).getBool inside then throwUnsupportedSyntax
  let some expected := expected? | throwUnsupportedSyntax
  let some α ← circuit? (← instantiateMVars expected) | throwUnsupportedSyntax
  if α.hasExprMVar && (stx.find? (·.isOfKind ``Lean.Parser.Term.doFor)).isNone then throwUnsupportedSyntax
  let elaborate := withOptions (·.setBool inside true) (Term.elabDo stx expected?)
  let start ← saveState
  try
    -- Resolve auto-parameters (notably the source sites) before testing for
    -- dependencies.
    let e ← instantiateMVars (← withoutErrToSorry <| Term.withSynthesize elaborate)
    optimize (← read).declName? e (← instantiateMVars α)
  catch _ =>
    -- Lean's normal elaborator reports errors, or postpones the block.
    start.restore (restoreInfo := true)
    elaborate

end LLVQM.ReadoutLoop
