import LLVQM.Control.Frontend

/-! Read the closed constructor language emitted by the control frontend.
    Like Inspect, match the original terms. For linking we also need exact
    literals and instance dictionaries. Keep this reader in the driver so
    existing objects keep their original frontend and ABI dependencies.
    Unrecognized terms and extensions go through the usual elaborator. -/
namespace LLVQM.Control.Source.ObjectEntry
open Lean

private def string : Lean.Expr → Option String
  | .lit (.strVal s) => some s
  | _ => none

private def flag (e : Lean.Expr) : Option Bool := do
  match_expr (meta := false) e with
  | Bool.true => return true
  | Bool.false => return false
  | _ => failure

private def natural (e : Lean.Expr) : Option Nat := do
  if let some n := e.rawNatLit? then return n
  let_expr OfNat.ofNat α n inst := e | failure
  let_expr instOfNatNat k := inst | failure
  _root_.guard (α.isConstOf ``Nat && n == k)
  n.rawNatLit?

private def many (xs : Lean.Expr) (read : Lean.Expr → Option α) : Option (List α) := do
  let mut tail := xs
  let mut items := []
  repeat
    match_expr (meta := false) tail with
    | List.nil _ => return items.reverse
    | List.cons _ x xs =>
      items := (← read x) :: items
      tail := xs
    | _ => failure
  failure

private def optional (e : Lean.Expr) (read : Lean.Expr → Option α) : Option (Option α) := do
  match_expr (meta := false) e with
  | Option.none _ => return none
  | Option.some _ x => return some (← read x)
  | _ => failure

-- Check the actual dictionaries, not just the types. Local instances may
-- compute different values even for a Nat, Bool or product type.
private def scalar (inst : Lean.Expr) : Option Ty := do
  match_expr (meta := false) inst with
  | instScalarNat => return .nat
  | instScalarBool => return .bool
  | _ => failure

private def value (inst x : Lean.Expr) : Option Value := do
  match ← scalar inst with
  | .nat => return .nat (← natural x)
  | .bool => return .bool (← flag x)

private def param (e : Lean.Expr) : Option Param := do
  let_expr Param.mk name ty := e | failure
  let_expr Scalar.ty _ inst := ty | failure
  return ⟨← string name, ← scalar inst⟩

private def formal (e : Lean.Expr) : Option Formal := do
  match_expr (meta := false) e with
  | Formal.scalar p => return .scalar (← param p)
  | Formal.data n ty => return .data (← string n) (← Inspect.concreteShape ty)
  | Formal.wire n => return .wire (← string n)
  | _ => failure

private def domain (e : Lean.Expr) : Option StaticDomain := do
  match_expr (meta := false) e with
  | StaticDomain.range lo hi => return .range (← natural lo) (← natural hi)
  | StaticDomain.wires ns => return .wires (← many ns string)
  | _ => failure

private partial def shape (inst : Lean.Expr) : Option Shape := do
  match_expr (meta := false) inst with
  | instLayoutOfScalar _ s => return .scalar (← scalar s)
  | instLayoutUnit => return .unit
  | instLayoutProd _ _ a b => return .pair (← shape a) (← shape b)
  | instLayoutOption _ a => return .optional (← shape a)
  | instLayoutVectorBool n => return .vector (← natural n)
  | _ => failure

private def layout (e : Lean.Expr) : Option Shape := do
  if let some t := Inspect.concreteShape e then return t
  let_expr Layout.shape _ inst := e | failure
  shape inst

-- Only signatures are needed to lower a host layout. The native driver
-- still imports the selected modules and uses their real callbacks.
private def signature (e : Lean.Expr) : Option Callback := do
  let_expr callback _ inst f := e | failure
  _root_.guard f.isConst
  let mut ty := inst
  let mut args := []
  repeat
    match_expr (meta := false) ty with
    | instCallableOfScalar _ s =>
      return ⟨args.reverse, ← scalar s, fun _ => .error "link-time signature"⟩
    | instCallableForallOfScalar _ _ s rest =>
      args := (← scalar s) :: args
      ty := rest
    | _ => failure
  failure

private partial def expression (e : Lean.Expr) : Option Source.Expr := do
  match_expr (meta := false) e with
  | literal _ inst x => return .lit (← value inst x)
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
    let some (.str ns name) := op.constName? | failure
    _root_.guard (ns == ``Prim)
    let .ok prim := fromJson? (α := Prim) (.str name) | failure
    return .prim prim (← many xs expression)
  | Source.Expr.host n fn xs => return .host (← string n) (← signature fn) (← many xs expression)
  | Source.Expr.unit => return .unit
  | Source.Expr.pair a b => return .pair (← expression a) (← expression b)
  | Source.Expr.vector xs => return .vector (← many xs expression)
  | Source.Expr.present x => return .present (← expression x)
  | Source.Expr.absent => return .absent
  | Source.Expr.measure q => return .measure (← string q)
  | _ => failure

private partial def statement (e : Lean.Expr) : Option Stmt := do
  match_expr (meta := false) e with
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
  | Stmt.staticFor n d body => return .staticFor (← string n) (← domain d) (← many body statement)
  | Stmt.exitLoop => return .exitLoop
  | Stmt.next => return .next
  | Stmt.ret x => return .ret (← expression x)
  | Stmt.fail s => return .fail (← string s)
  | Stmt.alloc n => return .alloc (← string n)
  | Stmt.quantum n qs angles => return .quantum (← string n) (← many qs string) (← many angles string)
  | _ => failure

private def argument (e : Lean.Expr) : Option Argument := do
  match_expr (meta := false) e with
  | Argument.number d => return .number (← string d)
  | Argument.port p => return .port (← param p)
  | constant _ inst x => return .constant (← value inst x)
  | _ => failure

private abbrev Decls := NameMap ConstantInfo

private def body (decls : Decls) (name : Name) : Option Lean.Expr := do
  let .defnInfo d ← decls.find? name | failure
  _root_.guard (d.safety == .safe && d.levelParams.isEmpty)
  return d.value

private def definition (decls : Decls) (name : Name) : Option Fn := do
  _root_.guard ((← decls.find? name).type.isConstOf ``Fn)
  _root_.guard (name == Inspect.descriptor name.getPrefix)
  let_expr Fn.mk n args ty stmts := (← body decls name) | failure
  let n ← string n
  _root_.guard (n == name.getPrefix.toString)
  return ⟨n, ← many args formal, ← layout ty, ← many stmts statement⟩

private abbrev Selection := List Fn × Entry × String

private def select (decls : Decls) (symbol : Name) (classical : Bool) : Option Selection := do
  _root_.guard ((`LLVQM.ABI.Entries).isPrefixOf symbol)
  let .forallE _ input output _ := (← decls.find? symbol).type | failure
  _root_.guard (input.isConstOf ``Unit && output == mkApp (mkConst ``IO) input)
  let .lam _ domain call _ ← body decls symbol | failure
  _root_.guard (domain.isConstOf ``Unit)
  let_expr serve mode refs sel site indexed := call | failure
  _root_.guard ((← flag mode) == classical && (← flag indexed))
  let id ← sel.constName?
  _root_.guard (id.getPrefix == symbol.getPrefix && (← decls.find? id).type.isConstOf ``Entry)
  let_expr Entry.mk name args := (← body decls id) | failure
  let functions ← many refs fun ref => ref.constName? >>= definition decls
  let name ← string name
  _root_.guard ((← functions.head?).name == name)
  return (functions, ⟨name, ← many args argument⟩, ← string site)

-- Use Lean's parser for simple --entry and --stage applications. Anything
-- requiring name resolution beyond a direct descriptor or term elaboration
-- (including user constants) is left to #llvqm_control_entry.
private partial def unparen (e : Syntax) : Syntax :=
  if e.isOfKind ``Parser.Term.paren then unparen e[1] else e

private def simpleArg (raw : Syntax) : Option Argument := do
  let e := unparen raw
  if let some n := e.isNatLit? then return .constant (.nat n)
  if e[0].getAtomVal == "-" then return .number ("-" ++ toString (← e[1].isNatLit?))
  if e.isIdent && e.getId == `true then return .constant (.bool true)
  if e.isIdent && e.getId == `false then return .constant (.bool false)
  _root_.guard (e.isOfKind ``Parser.Term.app && e[0].isIdent && e[0].getId == `input)
  let #[ty, name] := e[1].getArgs | failure
  _root_.guard (ty.isIdent && (ty.getId == ``Bool || ty.getId == ``Nat))
  return .port ⟨← name.isStrLit?, if ty.getId == ``Bool then .bool else .nat⟩

private def explicit (decls : Decls) (env : Environment) (text : String) : Option Selection := do
  let .ok e := Parser.runParserCategory env `term text | failure
  let e := unparen e
  let (id, args) := if e.isOfKind ``Parser.Term.app then (e[0], e[1].getArgs) else (e, #[])
  _root_.guard id.isIdent
  let name := id.getId
  let entry := Entry.mk name.toString (← args.toList.mapM simpleArg)
  let mut pending := [entry.name]
  let mut seen : Std.HashSet String := {}
  let mut functions := []
  while let n :: rest := pending do
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    let .ok key := fromJson? (α := Name) (.str n) | failure
    let f ← definition decls (Inspect.descriptor key)
    functions := f :: functions
    pending := Inspect.dependencies f.body ++ pending
  return (functions.reverse, entry, "")

-- Do not skip module initialization, custom attributes or import conflicts.
-- An unfamiliar Lean compiler extension conservatively disables this path.
private def inert (key : Name) : Bool :=
  #[`Lean.namespacesExt, `Lean.declRangeExt, `Lean.exportedAxiomsExt, `Lean.modPkgExt,
    `Lean.IR.declMapExt, `Lean.extraModUses, `Lean.Compiler.LCNF.baseExt, `Lean.Compiler.LCNF.monoExt,
    `Lean.Compiler.LCNF.impureSigExt, `Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt,
    `Lean.Compiler.LCNF.Specialize.specCacheExt, `Lean.Compiler.inlineAttrs,
    `Lean.deprecatedModuleExt, `LLVQM.ABI.ObjectData].contains ((privateToUserName? key).getD key)

def plain (data : ModuleData) : Bool :=
  !data.isModule && data.entries.all (fun (k, xs) => xs.isEmpty || inert k)

structure Request where
  symbol : Option Name
  expression : Option String
  classical : Bool
  files : Array System.FilePath
  deriving FromJson

def run (req : Request) : IO Unit := do
  let fallback := IO.println "fallback"
  if (← IO.getEnv "LLVQM_CONTROL_BUILD") != some "1" ||
      (← IO.getEnv "LLVQM_CONTROL_RUN") == some "1" then return ← fallback
  let mut decls : Decls := {}
  for file in req.files do
    let (data, _) ← readModuleData file
    unless plain data do return ← fallback
    for c in data.constants do
      if [`main, `true, `false, ``Nat, ``Bool].contains c.name || decls.contains c.name then
        return ← fallback
      decls := decls.insert c.name c
  let selected ← match req.symbol, req.expression with
    | some symbol, none => pure (select decls symbol req.classical)
    | none, some expr => pure (explicit decls (← mkEmptyEnvironment) expr)
    | _, _ => pure none
  let some (functions, entry, site) := selected | return ← fallback
  try
    serve req.classical functions entry site true
  catch _ =>
    -- Let the frontend attach the original selection and source ranges.
    return ← fallback
  -- Use this compiler's symbol mangling, including for Unicode identifiers.
  let symbols ← functions.mapM fun f => do
    let id ← IO.ofExcept (fromJson? (α := Name) (.str f.name))
    let key := Inspect.descriptor id
    return (key.toString, key.mangle)
  IO.println (toJson symbols).compress

end LLVQM.Control.Source.ObjectEntry
