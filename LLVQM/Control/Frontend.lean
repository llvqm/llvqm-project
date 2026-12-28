import LLVQM.ClassicalFrontend
import LLVQM.Control.Inspection

/-! Parse control declarations with Lean's own do notation and indentation.
    Ordinary declarations, static terms and host functions elaborate in their
    original scope. Never elaborate a runtime local as a Lean expression. -/
namespace LLVQM.Control.Source
open Lean Elab Command

syntax (name := controlDef) "control " "def " ident ("(" ident+ " : " term ")")*
  " : " term " := " term : command

-- Keep both words available as identifiers in ordinary Lean code.
open Lean.Parser Lean.Parser.Term in
@[doElem_parser high] def qforStatic := leading_parser
  atomic (nonReservedSymbol "qfor " (includeIdent := true) >> nonReservedSymbol "static ") >>
    (Parser.ident <|> "_") >> " in " >> withForbidden "do" termParser >> " do " >> doSeq

open Lean.Parser Lean.Parser.Term in
@[doElem_parser high] def qwhileLoop := leading_parser
  atomic (nonReservedSymbol "qwhile " (includeIdent := true) >>
    withForbidden "using" termParser >> " using ") >>
    "[" >> sepBy Parser.ident ", " >> "]" >> " do " >> doSeq

open Lean.Parser Lean.Parser.Term in
@[doElem_parser high] def qrepeatLoop := leading_parser
  atomic (nonReservedSymbol "qrepeat " (includeIdent := true) >> " using ") >>
    "[" >> sepBy Parser.ident ", " >> "]" >> optional " do " >> doSeq

private structure Scope where
  current : Name := .anonymous
  locals : NameSet := {}
  /-- Only for the current definition of an object build, including nested branches. -/
  hosts : Option (IO.Ref (Array Json)) := none

private def Scope.dynamic (s : Scope) (e : Syntax) : Bool :=
  (e.find? fun x => x.isIdent && s.locals.contains x.getId.getRoot).isSome

private def Scope.helper (s : Scope) (n : Name) : CommandElabM (Option String) := do
  if n.isAnonymous || s.locals.contains n.getRoot then return none
  -- The definition under construction has no descriptor yet. Keep the
  -- lowerer's explicit recursion diagnostic for a call to itself.
  if (← getCurrNamespace) ++ n == s.current || n == s.current then
    return some s.current.toString
  let env ← getEnv
  let typed := fun id => (env.find? id).any fun info => info.type.isConstOf ``Fn
  let descriptor := Inspect.descriptor n
  let mut matches' := (← resolveGlobalName descriptor false).filterMap fun (id, fields) =>
    if fields.isEmpty && typed id then some id else none
  -- Appending the descriptor suffix makes even a bare identifier
  -- qualified. For a root match Lean would then skip the open namespaces
  -- that it considers alongside an unqualified root declaration.
  if n.isAtomic && matches'.contains descriptor then
    for decl in ← getOpenDecls do
      let candidate ← match decl with
        | .simple ns hidden => if hidden.contains n then continue else pure (ns ++ descriptor)
        | .explicit alias target => if alias == n then pure (Inspect.descriptor target) else continue
      if typed candidate && !matches'.contains candidate then
        matches' := candidate :: matches'
  match matches' with
  | [id] => return some id.getPrefix.toString
  | [] => return none
  | _ => throwError "ambiguous control declaration '{n}', use its qualified name"

private partial def unparen (e : Syntax) : Syntax :=
  if e.isOfKind ``Parser.Term.paren then unparen e[1] else e

private def application (e : Syntax) : Name × Array Syntax :=
  let e := unparen e
  if e.isOfKind ``Parser.Term.app then (e[0].getId, e[1].getArgs) else (e.getId, #[])

private def named (e : Syntax) : CommandElabM String := do
  unless e.isIdent do throwErrorAt e "expected a name"
  return e.getId.toString

private def shapeTerm : Shape → CommandElabM Term
  | .integer k => `(LLVQM.Control.Source.Shape.integer $(quote k))
  | .scalar .nat => `(LLVQM.Control.Source.Shape.scalar .nat)
  | .scalar .bool => `(LLVQM.Control.Source.Shape.scalar .bool)
  | .unit => `(LLVQM.Control.Source.Shape.unit)
  | .pair a b => do `(LLVQM.Control.Source.Shape.pair $(← shapeTerm a) $(← shapeTerm b))
  | .optional a => do `(LLVQM.Control.Source.Shape.optional $(← shapeTerm a))
  | .sum a b => do `(LLVQM.Control.Source.Shape.sum $(← shapeTerm a) $(← shapeTerm b))
  | .field k a b => do `(LLVQM.Control.Source.Shape.field $(quote k) $(← shapeTerm a) $(← shapeTerm b))
  | .array n a => do `(LLVQM.Control.Source.Shape.array $(quote n) $(← shapeTerm a))
  | .vector n => `(LLVQM.Control.Source.Shape.vector $(quote n))

private def dataShape (ty : Syntax) (value : Syntax := .missing) : CommandElabM Shape := withRef ty do
  let (fn,args) := application ty
  let array := fn == `Array && args.size == 1
  if array && (unparen value)[0].getAtomVal != "#[" then
    throwErrorAt ty "expected an array literal here, use Vector T n for a fixed layout"
  let t : Term := ⟨if array then args[0]! else ty⟩
  let shape ← liftTermElabM <| do Inspect.dataType (← Term.elabType t)
  let n := (unparen value)[1].getSepArgs.size
  let shape := if !array then shape else if shape == .scalar .bool then Shape.vector n else .array n shape
  if shape.width > 100000 then throwErrorAt ty "data layout exceeds 100000 lanes"
  return shape

private def layout (ty : Syntax) (value : Syntax := .missing) : CommandElabM Term := withRef ty do
  let shape ← dataShape ty value
  match shape with
  | .scalar _ => `(LLVQM.Control.Source.Layout.shape $(⟨ty⟩):term)
  | _ => shapeTerm shape

private def annotation (s value : Syntax) : CommandElabM Term := do
  if s.getNumArgs == 0 then `(none)
  else `(some $(← layout s[0][1] value))

private def digits? (e : Syntax) : Option String := do
  if let some n := e.isNatLit? then return toString n
  if e[0].getAtomVal == "-" then return "-" ++ toString (← e[1].isNatLit?)
  none

private def pattern (p : Syntax) : CommandElabM (Name × Name) := do
  let app := p.isOfKind ``Parser.Term.app
  let head := if app then p[0] else p
  let name := if head.isOfKind ``Parser.Term.dotIdent then head[1].getId else head.getId
  if name == `none && !app then return (name,`_)
  unless app && p[1].getNumArgs == 1 && (p[1][0].isIdent || p[1][0][0].getAtomVal == "_") do
    throwErrorAt p "expected a constructor with one pattern variable"
  return (name, if p[1][0].isIdent then p[1][0].getId else `_)

private abbrev ReadExpr := Scope → Syntax → CommandElabM Term

private def recordExpr (expression : ReadExpr) (s : Scope) (e : Syntax) : CommandElabM Term := do
  unless e[1].getNumArgs == 0 && e[3][0].getNumArgs == 0 && e[4].getNumArgs == 0 do
    throwErrorAt e "use explicit field assignments in declaration order"
  let mut v ← `(.unit)
  for f in e[2][0].getSepArgs.reverse do
    let k ← named f[0][0]
    unless f[0][1].getNumArgs == 0 && f[1][2][0].getAtomVal == ":=" do
      throwErrorAt f "expected field := value"
    v ← `(.field $(quote k) $(← expression s f[1][2][2]) $v)
  return v

private def matchExpr (expression : ReadExpr) (s : Scope) (e : Syntax) : CommandElabM Term := do
  let alts := e[5][0].getArgs
  unless alts.size == 2 && e[3].getNumArgs == 1 && e[3][0][0].getNumArgs == 0 &&
      e[1].getNumArgs == 0 && e[2].getNumArgs == 0 do
    throwErrorAt e "expected a two-arm match on one Sum or Option"
  let subject ← expression s e[3][0][1]
  let arms : Array (Name × String × Term) ← alts.mapM fun arm => do
    unless arm[1].getNumArgs == 1 && arm[1][0].getNumArgs == 1 do
      throwErrorAt arm "expected a single pattern"
    let (k,x) ← pattern arm[1][0][0]
    let rhs ← expression {s with locals := s.locals.insert x} arm[3]
    pure (k,x.toString,rhs)
  let first : Nat := if arms[0]!.1 == `inl || arms[0]!.1 == `none then 0 else 1
  let (kl,l,a) := arms[first]!
  let (kr,r,b) := arms[1-first]!
  let opt := kl == `none && kr == `some
  unless opt || (kl == `inl && kr == `inr) do
    throwErrorAt e "expected both inl/inr or none/some patterns"
  return ← `(.cases $subject $(quote opt) $(quote l) $a $(quote r) $b)

private def dataExpr (expression : ReadExpr) (s : Scope) (e : Syntax) : CommandElabM (Option Term) := do
  if let some ds := digits? e then return some (← `(.numeral $(quote ds)))
  if e[0].getAtomVal == "-" && e.getNumArgs == 2 then
    return some (← `(.prim .sub [.convert "Int" (.numeral "0"), $(← expression s e[1])]))
  if let first :: rest := e.getId.components then
    if s.locals.contains first then
      let mut v : Term ← `(.localVar $(quote first.toString))
      for k in rest do v ← `(.project $v $(quote k.toString))
      return some v
  if e.isOfKind ``Parser.Term.proj then
    let key := if e[2].isIdent then e[2].getId.toString else e[2][0].getAtomVal
    return some (← `(.project $(← expression s e[0]) $(quote key)))
  if e.isOfKind ``Parser.Term.typeAscription && e[3].getNumArgs == 1 then
    let ty ← layout e[3][0] e[1]
    return some (← `(.typed $ty $(← expression s e[1])))
  if e[0].getAtomVal == "#[" then
    let items ← e[1].getSepArgs.mapM (expression s)
    return some (← `(.array [$items,*]))
  if e[2].getAtomVal == "[" && e[6].getAtomVal == "?" then
    return some (← `(.index $(← expression s e[0]) $(← expression s e[3])))
  if e.isOfKind ``Parser.Term.structInst then return some (← recordExpr expression s e)
  if e.isOfKind ``Parser.Term.«match» then return some (← matchExpr expression s e)
  if e.isOfKind ``Parser.Term.app && e[0].isOfKind ``Parser.Term.dotIdent then
    let tag := e[0][1].getId
    unless (tag == `inl || tag == `inr) && e[1].getNumArgs == 1 do
      throwErrorAt e "expected .inl or .inr with one value"
    return some (← `(.inject $(quote (tag == `inr)) $(← expression s e[1][0])))
  return none

private partial def expression (s : Scope) (raw : Syntax) : CommandElabM Term := withRef raw do
  let e := unparen raw
  let t : Term := ⟨e⟩
  if let some x ← dataExpr expression s e then return x
  if e.isIdent && e.getId == `none then return ← `(.absent)
  if e.isOfKind ``Parser.Term.tuple then
    if e[1].getNumArgs == 0 then return ← `(.unit)
    let xs := #[e[1][0]] ++ e[1][2].getSepArgs
    let mut result ← expression s xs.back!
    for x in xs.pop.reverse do result ← `(.pair $(← expression s x) $result)
    return result
  if e[0].getAtomVal == "#v[" then
    let xs ← e[1].getSepArgs.mapM (expression s)
    return ← `(.vector [$xs,*])
  if e[0].getAtomVal == "!" && e.getNumArgs == 2 then
    return ← `(.prim .not [$(← expression s e[1])])
  if e.getNumArgs == 3 && e[1].isAtom then
    let token := e[1].getAtomVal
    let prim := match token with
      | "&&" => some "and" | "||" => some "or" | "^^" => some "xor"
      | "+" => some "add" | "-" => some "sub" | "*" => some "mul"
      | "<" | ">" | "<=" | "≤" | ">=" | "≥" => some "lt"
      | "==" | "!=" | "=" | "≠" => some "eq"
      | _ => none
    if let some op := prim then
      let a ← expression s e[0]
      let b ← expression s e[2]
      let op := mkIdent (`LLVQM.Control.Prim ++ Name.mkSimple op)
      let test ← if [">", "<=", "≤"].contains token then `(.prim $op [$b, $a])
        else `(.prim $op [$a, $b])
      if ["!=", "≠", "<=", "≤", ">=", "≥"].contains token then
        return ← `(.prim .not [$test])
      return test
  let (name, args) := application e
  if name == `widen && args.size == 1 then return ← `(.convert "Int" $(← expression s args[0]!))
  if name == `narrow && args.size == 2 then
    let k ← named args[0]!
    unless (intLimits k).isSome do throwErrorAt args[0]! "expected a fixed-width integer type"
    return ← `(.convert $(quote k) $(← expression s args[1]!))
  if name == `some && args.size == 1 then return ← `(.present $(← expression s args[0]!))
  if name == `select && args.size == 3 then
    let xs ← args.mapM (expression s)
    return ← `(.prim .select [$xs,*])
  if name == `host || name == `measure || (← s.helper name).isSome then
    throwErrorAt e "use 'let x ← ...' for a control, measurement or host call"
  if s.dynamic e then
    throwErrorAt e "unsupported runtime expression, use 'let x ← host f ...' for a Lean function"
  `(LLVQM.Control.Source.literal $t)

private def listItems (e : Syntax) : CommandElabM (Array Syntax) := do
  unless e[0].getAtomVal == "[" do throwErrorAt e "expected a static list"
  return e[1].getSepArgs

private def staticDomain (e : Syntax) : CommandElabM Term := do
  let bound (x : Syntax) : CommandElabM Nat := do
    let some n := x.isNatLit?
      | throwErrorAt x "qfor static requires a literal bound, use while for runtime bounds"
    return n
  match e with
  | `([ : $stop ]) => `(.range 0 $(quote (← bound stop)))
  | `([ $start : $stop ]) =>
    let lo ← bound start
    let hi ← bound stop
    if hi < lo then throwErrorAt e "qfor static upper bound must be at least the lower bound"
    `(.range $(quote lo) $(quote hi))
  | `([$xs,*]) =>
    let names ← xs.getElems.mapM (fun x => named x)
    `(.wires $(quote names.toList))
  | _ => throwErrorAt e "qfor static expects [:stop], [start:stop] or a list of wires"

private def checkHost (s : Scope) (f : Syntax) : CommandElabM Ident := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  let info ← getConstInfo name
  liftTermElabM do
    let check (ty : Lean.Expr) := do
      let ty ← Lean.Meta.whnf ty
      unless ty.isConstOf ``Bool || ty.isConstOf ``Nat do
        throwErrorAt f "host arguments and result must be Bool or Nat, got {ty}"
    Lean.Meta.forallTelescopeReducing info.type fun args result => do
      if args.isEmpty then throwErrorAt f "expected a Lean host function"
      for x in args do check (← Lean.Meta.inferType x)
      check result
  if let some records := s.hosts then
    let host ← LLVQM.Object.hostRef f info
    records.modify (·.push host)
  return mkCIdentFrom f name

private def action (s : Scope) (name : String) (mutFlag : Bool) (ty : Term)
    (e : Syntax) : CommandElabM Term := do
  let (fn, args) := application e
  if let some target ← withRef e (s.helper fn) then
    let xs ← args.mapM (expression s)
    return ← `(.call (some $(quote name)) $(quote mutFlag) $ty $(quote target) [$xs,*])
  if fn == `qubit && args.isEmpty && !mutFlag then
    return ← `(.alloc $(quote name))
  if fn == `measure && args.size == 1 then
    let wire ← named args[0]!
    return ← `(.bind $(quote name) $(quote mutFlag) $ty (.measure $(quote wire)))
  if fn == `host && !args.isEmpty then
    let f := args[0]!
    let label ← named f
    if s.dynamic f then throwErrorAt f "expected a Lean function"
    let resolved ← checkHost s f
    let xs ← (args.extract 1 args.size).mapM (expression s)
    let call ← `(LLVQM.Control.Source.callback $resolved)
    return ← `(.bind $(quote name) $(quote mutFlag) $ty (.host $(quote label) $call [$xs,*]))
  throwErrorAt e "expected a control helper, qubit, measure or explicit 'host f ...'"

private def effect (s : Scope) (e : Syntax) : CommandElabM Term := do
  let (fn, args) := application e
  if (← s.helper fn).isSome then
    return ← action s "_" false (← `(some (LLVQM.Control.Source.Layout.shape Unit))) e
  if fn == `fail && args.size == 1 then
    let some msg := args[0]!.isStrLit? | throwErrorAt e "expected a literal diagnostic"
    return ← `(.fail $(quote msg))
  if fn == `reset && args.size == 1 || fn == `cx && args.size == 2 then
    let wires ← args.mapM named
    return ← `(.quantum $(quote fn.toString) $(quote wires.toList) [])
  if fn == `barrier && args.size == 1 then
    let wires ← (← listItems args[0]!).mapM named
    return ← `(.quantum "barrier" $(quote wires.toList) [])
  if fn == `gate && args.size == 2 || fn == `applyGate && (args.size == 2 || args.size == 3) then
    let g := args[0]!
    let gateName ← named (if g.isOfKind ``Parser.Term.dotIdent then g[1] else g)
    if (findGate gateName).isNone then throwErrorAt g "unknown gate '{gateName}'"
    let qs ← if fn == `gate then pure #[args[1]!] else listItems args[1]!
    let wires ← qs.mapM named
    let mut angles := #[]
    if args.size == 3 then
      for arg in ← listItems args[2]! do
        let some angle := arg.isStrLit? | throwErrorAt arg "expected a static angle string"
        angles := angles.push angle
    return ← `(.quantum $(quote gateName) $(quote wires.toList) $(quote angles.toList))
  throwErrorAt e "unsupported control statement"

private def condition (s : Scope) (stx : Syntax) : CommandElabM Term := do
  unless stx.isOfKind ``Parser.Term.doIfProp && stx[0].getNumArgs == 0 do
    throwErrorAt stx "expected a Boolean condition"
  expression s stx[1]

private def location (ref : Syntax) : CommandElabM String := do
  let map ← getFileMap
  let pos := map.toPosition (ref.getPos?.getD 0)
  let stop := map.toPosition (ref.getTailPos?.getD 0)
  return s!"{pos.line}:{pos.column + 1}:{stop.line}:{stop.column + 1}"

private def located (ref : Syntax) (x : Term) : CommandElabM Term := do
  `(.site $(quote (← location ref)) $x)

private partial def statements (initial : Scope) (seq : Syntax) (outer := false) :
    CommandElabM (Array Term) := do
  let items ← if seq.isOfKind ``Parser.Term.doSeqIndent then pure seq[0].getArgs
    else if seq.isOfKind ``Parser.Term.doSeqBracketed then pure seq[1].getArgs
    else throwErrorAt seq "expected a do block"
  let mut s := initial
  let mut angles : Std.HashSet String := {}
  let mut body := #[]
  for item in items do
    let st := item[0]
    let kind := st.getKind
    let mut result ← `(.next)
    if kind == ``Parser.Term.doLet || kind == ``Parser.Term.doLetArrow then
      let arrow := kind == ``Parser.Term.doLetArrow
      let decl := if arrow then st[3] else st[3][0]
      let writable : Bool := st[1].getNumArgs > 0
      unless st[2][0].getNumArgs == 0 do throwErrorAt st "unsupported let configuration"
      let (id, ty, val) ← if arrow && decl.isOfKind ``Parser.Term.doIdDecl &&
          decl[3].isOfKind ``Parser.Term.doExpr then pure (decl[0], decl[1], decl[3][0])
        else if !arrow && decl.isOfKind ``Parser.Term.letIdDecl && decl[1].getNumArgs == 0 then
          pure (decl[0][0], decl[2], decl[4])
        else throwErrorAt st "expected a simple local binding"
      let name ← named id
      let ann ← annotation ty val
      if arrow then
        if (application val).1 == `qubit && ty.getNumArgs > 0 then
          throwErrorAt ty "use an unannotated static qubit binding"
        result ← action s name writable ann val
      else
        result ← `(.bind $(quote name) $(quote writable) $ann $(← expression s val))
      s := {s with locals := s.locals.insert id.getId}
    else if kind == ``Parser.Term.doReassign then
      let d := st[0]
      unless d.isOfKind ``Parser.Term.letIdDeclNoBinders && d[2].getNumArgs == 0 do
        throwErrorAt st "expected a simple assignment"
      result ← `(.assign $(quote (← named d[0][0])) $(← expression s d[4]))
    else if kind == ``Parser.Term.doIf then
      let yes ← statements s st[3]
      -- Collect callback metadata in the same order as the resulting body.
      let alts ← st[4].getArgs.mapM fun arm => statements s arm[3]
      let mut no ← if st[5].getNumArgs == 0 then pure #[] else statements s st[5][1]
      for arm in st[4].getArgs.reverse, alt in alts.reverse do
        no := #[← located arm (← `(.branch $(← condition s arm[1]) [$alt,*] [$no,*]))]
      result ← `(.branch $(← condition s st[1]) [$yes,*] [$no,*])
    else if kind == ``qforStatic then
      let id := st[2]
      let binder := if id.isIdent then id.getId.toString else "_"
      let domain ← staticDomain st[4]
      let scope := if id.isIdent then {s with locals := s.locals.insert id.getId} else s
      let inner ← statements scope st[6]
      result ← `(.staticFor $(quote binder) $domain [$inner,*])
    else if kind == ``Parser.Term.doFor then
      throwErrorAt st "use 'qfor static' for finite expansion or 'while' for runtime iteration"
    else if kind == ``qwhileLoop || kind == ``qrepeatLoop then
      let test := kind == ``qwhileLoop
      let wires ← st[if test then 4 else 3].getSepArgs.mapM named
      let cond ← if test then `(some $(← expression s st[1])) else `(none)
      let inner ← statements s st[if test then 7 else 6]
      result ← `(.loop $cond [$inner,*] (some $(quote wires.toList)))
    else if kind == ``Parser.Term.doWhile || kind == ``Parser.Term.doRepeat then
      let test := kind == ``Parser.Term.doWhile
      let i := if test then 2 else 1
      unless st[i].getNumArgs == 0 && st[i+1].getNumArgs == 0 do
        throwErrorAt st "unsupported loop clause"
      let inner ← statements s st[if test then 5 else 3]
      let cond ← if test then `(some $(← condition s st[1])) else `(none)
      result ← `(.loop $cond [$inner,*] none)
    else if kind == ``Parser.Term.doBreak then result ← `(.exitLoop)
    else if kind == ``Parser.Term.doContinue then result ← `(.next)
    else if kind == ``Parser.Term.doReturn then
      if st[1].getNumArgs == 0 then result ← `(.ret .unit)
      else
        let e := st[1][0]
        let (fn, args) := application e
        if let some target ← withRef e (s.helper fn) then
          let xs ← args.mapM (expression s)
          result ← `(.call none false none $(quote target) [$xs,*])
        else result ← `(.ret $(← expression s e))
    else if kind == ``Parser.Term.doExpr then
      let (fn, args) := application st[0]
      if fn == `qparam then
        unless outer && body.size == angles.size do
          throwErrorAt st "qparam declarations must precede the body of a control definition"
        unless args.size == 1 do throwErrorAt st "expected qparam NAME"
        let name ← named args[0]!
        unless IR.ident name && name != "pi" && name != "π" do
          throwErrorAt args[0]! "invalid angle parameter '{name}'"
        if angles.contains name then throwErrorAt st "duplicate angle parameter '{name}'"
        angles := angles.insert name
        result ← `(.angleParam $(quote name))
      else result ← effect s st[0]
    else throwErrorAt st "unsupported control statement"
    body := body.push (← located st result)
  return body

private def isWireType (ty : Term) : CommandElabM Bool := do
  let id := unparen ty
  unless id.isIdent do return false
  -- A bare Qubit also works without opening LLVQM. Respect a shadowing
  -- declaration and recognize abbreviations of LLVQM.Qubit.
  if id.getId == `Qubit && (← resolveGlobalName id.getId).isEmpty then return true
  liftTermElabM do
    let type ← Term.elabType ty
    return (← Lean.Meta.whnf type).isConstOf ``LLVQM.Qubit

private def definition (name : Name) (cmd : Syntax)
    (hosts : Option (IO.Ref (Array Json))) :
    CommandElabM Term := do
  let mut params := #[]
  let mut locals : NameSet := {}
  for group in cmd[3].getArgs do
    let ty : Term := ⟨group[3]⟩
    let isWire ← isWireType ty
    let shape ← if isWire then pure Shape.unit else dataShape ty
    for id in group[1].getArgs do
      let n ← named id
      let param ← withRef ty do
        if isWire then `(LLVQM.Control.Source.Formal.wire $(quote n))
        else if !(shape matches .scalar _) then
          `(LLVQM.Control.Source.Formal.data $(quote n) $(← shapeTerm shape))
        else `(LLVQM.Control.Source.Formal.scalar
          (LLVQM.Control.Param.mk $(quote n) (LLVQM.Control.Source.Scalar.ty $ty)))
      params := params.push param
      locals := locals.insert id.getId
  let ret ← layout cmd[5]
  let doTerm := cmd[7]
  unless doTerm.isOfKind ``Parser.Term.«do» do throwErrorAt doTerm "expected a control do block"
  let body ← statements ⟨name, locals, hosts⟩ doTerm[1] true
  `(LLVQM.Control.Source.Fn.mk $(quote name.toString) [$params,*] $ret [$body,*])

private def argument (arg : Syntax) : CommandElabM Term := withRef arg do
  if let some ds := digits? (unparen arg) then return ← `(.number $(quote ds))
  let (fn, args) := application arg
  if fn == `input then
    unless args.size == 2 do throwErrorAt arg "expected input TYPE \"name\""
    let some name := args[1]!.isStrLit? | throwErrorAt arg "expected a literal input name"
    let ty : Term := ⟨args[0]!⟩
    return ← `(.port ⟨$(quote name), LLVQM.Control.Source.Scalar.ty $ty⟩)
  `(LLVQM.Control.Source.constant $(⟨arg⟩):term)

private def capture (ref : Syntax) (value : Term) (persist := false) : CommandElabM Ident := do
  if persist then
    let name ← LLVQM.Object.nextName "selection"
    let id := mkIdentFrom ref (`_root_ ++ name)
    withRef ref do LLC.checkedCommand (← `(def $id := $value)) true
    return mkIdentFrom ref name
  let id := mkIdentFrom ref (← liftCoreM <| mkFreshUserName `controlDecl)
  withRef ref do LLC.checkedCommand (← `(def $id := $value)) true
  return mkIdentFrom ref ((← getCurrNamespace) ++ id.getId)

private def select (ref value : Syntax) (scope : Scope) (persist : Bool) :
    CommandElabM (Name × Ident) := do
  let (fn, args) := application value
  let some target ← withRef value (scope.helper fn)
    | throwErrorAt value "expected #run of a control def"
  let .ok name := fromJson? (α := Name) (.str target)
    | throwErrorAt value "invalid control name '{target}'"
  let xs ← args.mapM argument
  let id ← capture ref (← `(LLVQM.Control.Source.Entry.mk $(quote target) [$xs,*])) persist
  return (name, id)

/-- Resolve references using the same typed descriptors used for checking.
    Capture only definitions in the selected syntactic call graph. -/
private def linkedCall (name : Name) (id : Ident) (classical : Bool) (site : String) :
    CommandElabM Term := do
  let defs ← Inspect.symbols name
  let sel := mkIdent (`_root_ ++ id.getId)
  `(LLVQM.Control.Source.serve $(quote classical) [$defs,*] $sel $(quote site) true)

elab "#llvqm_control_entry " mode:str value:term : command => do
  let classical := mode.getString == "llc"
  let (name, id) ← select value value {} false
  if (← get).messages.hasErrors then return
  Inspect.validate value classical name (some id.getId)
  let call ← linkedCall name id classical ""
  let main := mkIdent `main
  elabCommand (← `(def $main : IO Unit := $call))

/-- The generated descriptor elaborates as a single definition, independent
    of the number of statements. Scale its local budget with the source. -/
private def withControlBudget (cmd : Syntax) (act : CommandElabM α) : CommandElabM α := do
  let bytes := (cmd.getTailPos?.getD 0).byteIdx - (cmd.getPos?.getD 0).byteIdx
  let limit := maxHeartbeats.get (← getOptions)
  let budget := if limit == 0 then 0 else limit + min 12000000 (160 * bytes)
  let depth := (← get).maxRecDepth
  try
    modify fun s => { s with maxRecDepth := max depth 4096 }
    withScope (fun s => { s with opts := maxHeartbeats.set s.opts budget }) act
  finally
    modify fun s => { s with maxRecDepth := depth }

private def processFile (input : Parser.InputContext) (classical asModule : Bool)
    (checkOnly := false) : CommandElabM Unit := do
  let (_, initial, errors) ← Parser.parseHeader input
  if errors.hasErrors then throwError "invalid imports"
  let mut state := initial
  let mut defs := #[]
  let mut entry : Option (Ident × String) := none
  let persist := checkOnly && (← LLVQM.Object.emitting)
  while let some (cmd, next) ← LLVQM.Inspection.nextCommand input state do
    state := next
    if cmd.isOfKind ``controlDef then
      let name := (← getCurrNamespace) ++ cmd[2].getId
      if (← getEnv).contains (Inspect.descriptor name) then
        throwErrorAt cmd[2] "duplicate control definition '{name}'"
      withRef cmd <| withControlBudget cmd do
        let hosts ← if persist then pure (some (← IO.mkRef #[])) else pure none
        let value ← definition name cmd hosts
        -- Every path registers the same typed descriptor. Lean resolves
        -- namespace prefixes, opened namespaces and ambiguities for us.
        let id := mkIdentFrom cmd[2] (Inspect.descriptor cmd[2].getId)
        LLC.checkedCommand (← `(def $id := $value)) true
        if checkOnly && !(← get).messages.hasErrors then
          Inspect.validate cmd classical name
          unless (← get).messages.hasErrors do
            if let some records := hosts then Inspect.record cmd name (← records.get)
      unless checkOnly do
        defs := defs.push (mkIdentFrom cmd[2] (`_root_ ++ Inspect.descriptor name))
    else if let `(#run $value:term) := cmd then
      if entry.isSome && !persist then throwErrorAt cmd "multiple entry points"
      let (name, id) ← select cmd value {} persist
      let site ← location cmd
      entry := some (id, site)
      if checkOnly && !(← get).messages.hasErrors then
        Inspect.validate cmd classical name (some id.getId)
        if persist then
          let call ← linkedCall name id classical site
          LLVQM.Object.deferEntry cmd "#run" call (some name.toString) (some id.getId.toString)
    else if LLC.declarationAllowed cmd then
      if classical then LLC.checkedCommand cmd true else elabCommand cmd
    else throwErrorAt cmd "expected a Lean declaration, control def or #run"
    if (← get).messages.hasErrors then return
  if checkOnly || (← get).messages.hasErrors then return
  let some (id, site) := entry | throwErrorAt (Inspection.eof input) "missing #run"
  if asModule then
    -- A linked program has one driver. Each translation unit keeps its own
    -- closed Lean values, including any host callbacks, out of portable IR.
    let program := mkIdent ((← getMainModule) ++ `controlProgram)
    elabCommand (← `(def $program (_ : Unit) :=
      LLVQM.Control.Source.lower $(quote classical) [$defs,*] $id))
  else
    let main := mkIdent `main
    elabCommand (← `(def $main : IO Unit :=
      LLVQM.Control.Source.serve $(quote classical) [$defs,*] $id $(quote site)))

private def elaborateFile (mode source : String) (asModule : Bool) : CommandElabM Unit := do
  let input := Parser.mkInputContext source (← read).fileName
  withReader (fun ctx => { ctx with fileMap := input.fileMap, snap? := none }) do
    try processFile input (mode == "llc") asModule
    catch e => logException e

elab "#control_file " mode:str source:str : command =>
  elaborateFile mode.getString source.getString false

elab "#control_module " mode:str source:str : command =>
  elaborateFile mode.getString source.getString true

elab "#control_check " mode:str source:str : command =>
  LLVQM.Inspection.withSource source.getString (processFile · (mode.getString == "llc") false true)

end LLVQM.Control.Source
