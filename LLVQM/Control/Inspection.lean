import LLVQM.Control.Lower
import LLVQM.Object
import Lean.Meta.LitValues
import Lean.Elab.Command

/-! Inspect the constructor terms produced by the control frontend. Keep
    literal types and callback signatures, never their implementations.
    The resulting graph is used only for the existing static checks. -/
namespace LLVQM.Control.Source.Inspect
open Lean Meta Elab Command

def descriptor (n : Name) := n ++ `_llvqmControlType

private def string (e : Lean.Expr) : MetaM String := do
  let some s := getStringValue? e.consumeMData | throwError "expected a control name"
  return s

private def flag (e : Lean.Expr) : MetaM Bool := do
  match_expr e with
  | Bool.true => return true
  | Bool.false => return false
  | _ => throwError "expected a control flag"

/-- Long list literals share their tails through lets. Eliminate only those
    lets as we walk the spine, leaving the elements and callbacks intact. -/
def listTerms (e : Lean.Expr) : Option (List Lean.Expr) := do
  let mut tail := e
  let mut items := []
  repeat
    tail := tail.consumeMData
    if let .letE _ _ value body _ := tail then
      tail := body.instantiate1 value
      continue
    match_expr (meta := false) tail with
    | List.nil _ => return items.reverse
    | List.cons _ x xs =>
      items := x :: items
      tail := xs
    | _ => failure
  failure

private def many (e : Lean.Expr) (read : Lean.Expr → MetaM α) : MetaM (List α) := do
  let some xs := listTerms e | throwError "expected a list of control terms"
  xs.mapM read

private def optional (e : Lean.Expr) (read : Lean.Expr → MetaM α) : MetaM (Option α) := do
  match_expr e with
  | Option.none _ => return none
  | Option.some _ x => return some (← read x)
  | _ => throwError "expected an optional control term"

private def scalar (α : Lean.Expr) : MetaM Ty := do
  let α ← whnf α
  if α.isConstOf ``Bool then return .bool
  if α.isConstOf ``Nat then return .nat
  throwError "expected Bool or Nat, got {α}"

private def witness (α : Lean.Expr) : MetaM Value := do
  return if (← scalar α) == .bool then .bool false else .nat 0

private def param (e : Lean.Expr) : MetaM Param := do
  let_expr Param.mk name ty := e | throwError "expected a control parameter"
  let_expr Scalar.ty α _ := ty | throwError "expected a scalar parameter"
  return ⟨← string name, ← scalar α⟩

/-- Resolve fixed data layouts without evaluating constructors or projections.
    Recursive, dependent and open-ended layouts cannot be scalarized. -/
def dataType (α : Lean.Expr) (fuel : Nat := 32) : MetaM Shape := do
  let fuel+1 := fuel | throwError "recursive or deeply nested control type"
  let α ← whnf α
  if α.isConstOf ``Bool then return .scalar .bool
  if α.isConstOf ``Nat then return .scalar .nat
  if let some k := α.constName? then
    if k == ``Int || (intLimits k.toString).isSome then return .integer k.toString
  match_expr α with
  | PUnit => return .unit
  | Prod a b => return .pair (← dataType a fuel) (← dataType b fuel)
  | Option a => return .optional (← dataType a fuel)
  | Sum a b => return .sum (← dataType a fuel) (← dataType b fuel)
  | Vector t n =>
    let some size ← getNatValue? (← whnf n) | throwError "expected a static vector size"
    if size > 100000 then throwError "vector exceeds size limit"
    let item ← dataType t fuel
    if item == .scalar .bool then return .vector size
    return .array size item
  | _ =>
    let some name := α.constName? | throwError "unsupported control layout {α}"
    let env ← getEnv
    unless isStructure env name do throwError "unsupported control type {α}"
    let mut result := Shape.unit
    for field in (getStructureFields env name).reverse do
      let some proj := getProjFnForField? env name field | throwError "unknown field {field}"
      let type := (← getConstInfo proj).type
      unless type.isForall && !type.bindingBody!.hasLooseBVars do
        throwError "expected a nondependent structure field {field}"
      result := .field field.toString (← dataType type.bindingBody! fuel) result
    return result
termination_by fuel

/-- Read only explicit layout constructors in compiled objects. -/
partial def concreteShape (e : Lean.Expr) : Option Shape := do
  let size (n : Lean.Expr) : Option Nat := do
    if let some k := n.rawNatLit? then return k
    let_expr OfNat.ofNat _ k inst := n | failure
    let_expr instOfNatNat j := inst | failure
    unless j == k do failure
    k.rawNatLit?
  let text (q : Lean.Expr) := match q with | .lit (.strVal s) => some s | _ => none
  match_expr (meta := false) e with
  | Shape.integer k => return .integer (← text k)
  | Shape.unit => return .unit
  | Shape.scalar ty =>
    if ty.isConstOf ``Ty.bool then return .scalar .bool
    if ty.isConstOf ``Ty.nat then return .scalar .nat
    failure
  | Shape.pair a b => return .pair (← concreteShape a) (← concreteShape b)
  | Shape.optional a => return .optional (← concreteShape a)
  | Shape.field k a b => return .field (← text k) (← concreteShape a) (← concreteShape b)
  | Shape.sum a b => return .sum (← concreteShape a) (← concreteShape b)
  | Shape.array n a => return .array (← size n) (← concreteShape a)
  | Shape.vector n => return .vector (← size n)
  | _ => failure

private def formal (e : Lean.Expr) : MetaM Formal := do
  match_expr e with
  | Formal.scalar p => return .scalar (← param p)
  | Formal.data n ty => do
    let some t := concreteShape ty | throwError "expected a data shape"
    return .data (← string n) t
  | Formal.wire n => return .wire (← string n)
  | _ => throwError "expected a control formal"

private def domain (e : Lean.Expr) : MetaM StaticDomain := do
  match_expr e with
  | StaticDomain.range lo hi =>
    let some start ← getNatValue? lo | throwError "expected a static lower bound"
    let some stop ← getNatValue? hi | throwError "expected a static upper bound"
    return .range start stop
  | StaticDomain.wires ns => return .wires (← many ns string)
  | _ => throwError "expected a qfor static domain"

private partial def shape (α : Lean.Expr) : MetaM Shape := do
  let α ← whnf α
  match_expr α with
  | PUnit => return .unit
  | Prod a b => return .pair (← shape a) (← shape b)
  | Option t => return .optional (← shape t)
  | Vector t n =>
    let some size ← getNatValue? (← whnf n) | throwError "expected a static vector size"
    unless (← scalar t) == .bool do throwError "expected a vector of Bool"
    return .vector size
  | _ => return .scalar (← scalar α)

private def layout (e : Lean.Expr) : MetaM Shape := do
  if let some t := concreteShape e then return t
  let_expr Layout.shape α _ := e | throwError "expected a control layout"
  shape α

private def signature (e : Lean.Expr) : MetaM Callback := do
  let_expr callback α _ _ := e | throwError "expected an explicit host function"
  forallTelescopeReducing α fun args result => do
    let inputs ← args.toList.mapM fun x => inferType x >>= scalar
    return ⟨inputs, ← scalar result, fun _ => .error "no callback in a type check"⟩

private partial def expression (e : Lean.Expr) : MetaM Source.Expr := do
  match_expr e with
  | literal α _ _ => return .lit (← witness α)
  | Source.Expr.numeral s => return .numeral (← string s)
  | Source.Expr.typed ty x => return .typed (← layout ty) (← expression x)
  | Source.Expr.array xs => return .array (← many xs expression)
  | Source.Expr.field k a b => return .field (← string k) (← expression a) (← expression b)
  | Source.Expr.project v k => return .project (← expression v) (← string k)
  | Source.Expr.index a i => return .index (← expression a) (← expression i)
  | Source.Expr.convert k x => return .convert (← string k) (← expression x)
  | Source.Expr.inject b x => return .inject (← flag b) (← expression x)
  | Source.Expr.cases x opt l a r b =>
    return .cases (← expression x) (← flag opt) (← string l) (← expression a)
      (← string r) (← expression b)
  | Source.Expr.localVar n => return .localVar (← string n)
  | Source.Expr.prim op xs =>
    let some (.str _ opName) := op.constName? | throwError "expected a primitive operation"
    let .ok prim := fromJson? (α := Prim) (.str opName)
      | throwError "unknown control operation"
    return .prim prim (← many xs expression)
  | Source.Expr.host n fn xs => return .host (← string n) (← signature fn) (← many xs expression)
  | Source.Expr.unit => return .unit
  | Source.Expr.pair a b => return .pair (← expression a) (← expression b)
  | Source.Expr.vector xs => return .vector (← many xs expression)
  | Source.Expr.present x => return .present (← expression x)
  | Source.Expr.absent => return .absent
  | Source.Expr.measure q => return .measure (← string q)
  | _ => throwError "expected a control expression"

private partial def statement (e : Lean.Expr) : MetaM Stmt := do
  match_expr e with
  | Stmt.site loc st => return .site (← string loc) (← statement st)
  | Stmt.bind n writable ty x =>
    return .bind (← string n) (← flag writable) (← optional ty layout) (← expression x)
  | Stmt.assign n x => return .assign (← string n) (← expression x)
  | Stmt.call n writable ty callee args =>
    return .call (← optional n string) (← flag writable) (← optional ty layout)
      (← string callee) (← many args expression)
  | Stmt.branch c yes no => return .branch (← expression c) (← many yes statement) (← many no statement)
  | Stmt.loop c body qs =>
    return .loop (← optional c expression) (← many body statement) (← optional qs (many · string))
  | Stmt.angleParam n => return .angleParam (← string n)
  | Stmt.staticFor n d body => return .staticFor (← string n) (← domain d) (← many body statement)
  | Stmt.exitLoop => return .exitLoop
  | Stmt.next => return .next
  | Stmt.ret x => return .ret (← expression x)
  | Stmt.fail s => return .fail (← string s)
  | Stmt.alloc n => return .alloc (← string n)
  | Stmt.quantum n qs angles => return .quantum (← string n) (← many qs string) (← many angles string)
  | _ => throwError "expected a control statement"

private def definition (name : Name) : MetaM Fn := do
  let info ← getConstInfo (descriptor name)
  let some e := info.value? | throwError "missing definition of '{name}'"
  let_expr Fn.mk n args ty body := e | throwError "expected a control definition"
  let n ← string n
  unless n == name.toString do throwError "incorrect control definition '{n}'"
  return ⟨n, ← many args formal, ← layout ty, ← many body statement⟩

private def argument (e : Lean.Expr) : MetaM Argument := do
  match_expr e with
  | Argument.number d => return .number (← string d)
  | Argument.port p => return .port (← param p)
  | constant α _ _ => return .constant (← witness α)
  | _ => throwError "expected a control argument"

private def selection (name : Name) : MetaM Entry := do
  let some e := (← getConstInfo name).value? | throwError "missing control entry"
  let_expr Entry.mk n args := e | throwError "expected a control entry"
  return ⟨← string n, ← many args argument⟩

partial def dependencies (body : List Stmt) : List String :=
  body.flatMap fun
    | .site _ st => dependencies [st]
    | .call _ _ _ name _ => [name]
    | .loop _ b _ | .staticFor _ _ b => dependencies b
    | .branch _ a b => dependencies a ++ dependencies b
    | _ => []

def closure (name : Name) : MetaM (List Fn) := do
  let f ← definition name
  let mut functions := [f]
  let mut pending := dependencies f.body
  let mut seen : Std.HashSet String := {f.name}
  while let n :: rest := pending do
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    let .ok id := fromJson? (α := Name) (.str n) | throwError "invalid control name '{n}'"
    let helper ← definition id
    functions := helper :: functions
    pending := dependencies helper.body ++ pending
  return functions.reverse

private structure Sites where
  calls : Array String := #[]
  hosts : Array Json := #[]
  nextHost : Nat := 0

-- Keep the syntactic call graph for checking empty ranges. The object index
-- separately records the expanded sites in order, after budget validation.
private partial def sites (refs : Array Json) (body : List Stmt) : StateM Sites Unit := do
  for st in body do
    match st with
    | .site _ x => sites refs [x]
    | .branch _ a b => sites refs a; sites refs b
    | .loop _ b _ => sites refs b
    | .staticFor _ d b =>
      let outer ← get
      set ({nextHost := outer.nextHost} : Sites)
      sites refs b
      let inner ← get
      set {outer with nextHost := inner.nextHost}
      for _ in [:d.size] do
        modify fun s => {s with calls := s.calls ++ inner.calls, hosts := s.hosts ++ inner.hosts}
    | .call _ _ _ name _ => modify fun s => {s with calls := s.calls.push name}
    | .bind _ _ _ (.host ..) =>
      modify fun s => {s with hosts := s.hosts.push refs[s.nextHost]!, nextHost := s.nextHost + 1}
    | _ => pure ()

def record (ref : Syntax) (name : Name) (hosts : Array Json) : CommandElabM Unit := do
  let f ← liftTermElabM (definition name)
  let types := f.args.map fun
    | .scalar p => toString p.type
    | .data _ t => t.describe
    | .wire _ => "Qubit"
  let ty := String.intercalate " → " (types ++ [f.result.describe])
  let calls := dependencies f.body
  let (_, expanded) := (sites hosts f.body).run {}
  unless expanded.nextHost == hosts.size do throwErrorAt ref "inconsistent host site count"
  let extra := if expanded.calls.toList == calls then [] else [("expandedCalls", toJson expanded.calls)]
  LLVQM.Object.record `control <| Json.mkObj (extra ++ [
    ("name", toJson f.name), ("symbol", toJson (descriptor name).toString), ("hosts", .arr expanded.hosts),
    ("type", toJson ty), ("calls", toJson calls), ("range", ← LLVQM.Object.site ref)])

def symbols (name : Name) : CommandElabM (Array Ident) := do
  let functions ← liftTermElabM (closure name)
  functions.toArray.mapM fun f => do
    let .ok id := fromJson? (α := Name) (.str f.name) | throwError "invalid control name '{f.name}'"
    return mkIdent (`_root_ ++ descriptor id)

private def check (classical : Bool) (name : Name) (entry : Option Name) : MetaM (Result Unit) := do
  let functions ← closure name
  let f :: _ := functions | throwError "empty control closure"
  return checkDefinition classical functions f (← entry.mapM selection)

/-- A lowerer error includes a stack of enclosing statement ranges.
    Point at the innermost statement, or at the selected entry for port errors. -/
def validate (ref : Syntax) (classical : Bool) (name : Name) (entry : Option Name := none) :
    CommandElabM Unit := withRef ref do
  let .error message ← liftTermElabM (check classical name entry) | return
  let map ← getFileMap
  let mut site := ref
  let mut parts := message.splitOn ": "
  while let loc :: rest := parts do
    let [some l, some c, some r, some d] := (loc.splitOn ":").map String.toNat? | break
    let start := map.ofPosition ⟨l, c - 1⟩
    let stop := map.ofPosition ⟨r, d - 1⟩
    site := .atom (.synthetic start stop true) ""
    parts := rest
  throwErrorAt site "{String.intercalate ": " parts}"

end LLVQM.Control.Source.Inspect
