import LLVQM.Control.Values
import LLVQM.Optimize

/-! Export keeps the cyclic graph. Finite-width consumers require an
    inductive upper bound at each block parameter, including on back edges. -/
namespace LLVQM.Control

def Value.magnitude : Value → Nat
  | .nat n => n
  | .bool _ => 0

/-- Upper endpoints for intervals starting at zero. Bool needs no Nat bits. -/
def Prim.ceiling : Prim → List Nat → Nat
  | .add, [x,y] => x + y
  | .mul, [x,y] => x * y
  | .sub, [x,_] => x
  | .select, [_,x,y] => max x y
  | _, _ => 0

namespace Export
abbrev Table := Std.HashMap Nat (List Nat)
abbrev Bounds := Std.HashMap String Nat
def maxNat := 2^64 - 1

def operand (env : Bounds) : Operand → Nat
  | .bool _ => 0
  | .nat n => n
  | .ref x => env.getD x 0

def extend (env : Bounds) : Instruction → Bounds
  | .compute name op args => env.insert name (op.ceiling (args.map (operand env)))
  | .measure name _ => env.insert name 0
  | _ => env

def bind (params : List Param) (caps : List Nat) : Bounds :=
  ((params.map Param.name).zip caps).reverse.foldl (fun m p => m.insert p.1 p.2) ({} : Bounds)

/-- Position-wise inclusion. The length check rules out a truncated zip. -/
def covers (xs ys : List Nat) : Bool :=
  xs.length == ys.length && (xs.zip ys).all (fun (x,y) => x ≤ y)

def safe (env : Bounds) : Instruction → Bool
  | .compute _ op args =>
    let xs := args.map (operand env)
    xs.all (· ≤ maxNat) && op.ceiling xs ≤ maxNat
  | _ => true

/-- Tail-recursive check independent of the worklist and widening heuristic. -/
def closed (table : Table) (term : Terminator) (env : Bounds) : List Instruction → Bool
  | [] => term.edges.all fun e =>
    covers (e.args.map (operand env)) (table.getD e.target [])
  | op :: rest => safe env op && closed table term (extend env op) rest

def invariant (table : Table) (b : Block) : Bool :=
  let caps := table.getD b.id []
  caps.length == b.params.length && caps.all (· ≤ maxNat) &&
    closed table b.term (bind b.params caps) b.ops

def certifies (p : Program) (initial : List Nat) (table : Table) : Bool :=
  covers initial (table.getD p.entry []) && p.blocks.toList.all (invariant table)

private def within (n : Nat) (site : String) : Result Unit := do
  if n > maxNat then throw s!"{site}: cannot prove Nat fits uint[64]"

private def transfer (b : Block) (caps : List Nat) : Result (List (Nat × List Nat)) := do
  let mut env := bind b.params caps
  for op in b.ops, i in [:b.ops.length] do
    if let .compute name prim args := op then
      let site := s!"block {b.id}, instruction {i} ({name}, {repr prim})"
      for x in args do within (operand env x) site
      within (prim.ceiling (args.map (operand env))) site
    env := extend env op
  b.term.edges.mapM fun e => do
    let args := e.args.map (operand env)
    for x in args do within x s!"block {b.id}, edge to {e.target}"
    return (e.target, args)

/-- Widen increasing endpoints to the machine maximum after repeated
    updates. No widening can make an overflowing operation acceptable.
    The last pass checks all edges regardless of worklist order. -/
private def propose (p : Program) (initial : List Nat) : Result Table := do
  let index := p.blocks.foldl (fun m b => m.insert b.id b) ({} : Std.HashMap Nat Block)
  let mut limits : Table := ({} : Table).insert p.entry initial
  let mut visits : Std.HashMap Nat Nat := {}
  let mut work := [p.entry]
  let mut budget := 8000000
  while let id :: rest := work do
    work := rest
    let some b := index[id]? | throw "missing block"
    let cost := 1 + b.ops.length + b.params.length + (b.term.edges.map (·.args.length)).sum
    if cost > budget then throw s!"block {id}: Nat range analysis work limit exceeded"
    budget := budget - cost
    for (target, args) in ← transfer b (limits.getD id []) do
      let n := visits.getD target 0
      let joint := match limits[target]? with
        | none => args
        | some old => old.zipWith (fun a b => if b ≤ a then a else if n < 8 then b else maxNat) args
      if limits[target]? != some joint then
        limits := limits.insert target joint
        visits := visits.insert target (n+1)
        work := target :: work
  return limits

/-- Only independently checked tables can cross the export boundary. -/
def ranges (p : Program) (initial : List Nat) : Result Table :=
  match propose p initial with
  | .error msg => .error msg
  | .ok table =>
    if certifies p initial table then .ok table
    else .error s!"block {p.entry}: inconsistent Nat range certificate"

open Lean (Json fromJson? toJson)

/-- A named closed entry requires a concrete value for every runtime port. -/
def inputBounds (p : Program) (values : Json) (bits : Option Nat) (closedEntry : Option String) :
    Result (List Nat) := do
  if let some n := bits then
    unless 1 ≤ n && n ≤ 64 do throw "input bits must be between 1 and 64"
  let mut actual := Std.HashMap.ofList (← parseInputs values.compress)
  let mut caps := #[]
  for param in p.inputs do
    if let some v := actual[param.name]? then
      unless v.type == param.type do throw s!"input '{param.name}': expected {param.type}"
      within v.magnitude s!"input '{param.name}'"
      caps := caps.push v.magnitude
      actual := actual.erase param.name
    else
      if let some target := closedEntry then
        throw s!"input '{param.name}': {target} entry requires --inputs"
      match param.type, bits with
      | .bool, _ => caps := caps.push 0
      | .nat, some n => caps := caps.push (2^n - 1)
      | .nat, none => throw s!"input '{param.name}': unbounded Nat, supply --inputs or --input-bits"
  for (name, _) in actual do throw s!"unknown input '{name}'"
  return caps.toList

structure Angles where
  params : List String
  symbolic : Bool
  env : List (String × (Rat × Rat))

def Angles.convert (a : Angles) (g : Gate) (qs : List Nat) (args : List String) :
    Result (List String) := do
  if a.symbolic then
    return ← args.mapM fun x => IR.Angle.render <$> parseAngle a.params x
  return (← (Op.mk g.name qs args 0).numeric a.params a.env).angles

def Angles.instruction (a : Angles) (id : Nat) (item : Instruction × Nat) :
    Result Instruction :=
  match item.1 with
  | .gate g qs args =>
    match a.convert g qs args with
    | .ok angles => .ok (.gate g qs angles)
    | .error msg => .error s!"block {id}, instruction {item.2}: {msg}"
  | inst => .ok inst

def Angles.block (a : Angles) (b : Block) : Result Block :=
  match b.ops.zipIdx.mapM (a.instruction b.id) with
  | .ok ops => .ok {b with ops}
  | .error msg => .error msg

def realized (p : Program) (a : Angles) (blocks : Array Block) : Program :=
  {p with blocks, params := if a.symbolic then p.params else [], coefficients := {}}

/-- Keep the successful transformation and the final induction certificate
    indexed by the original graph. Both witnesses erase at run time. -/
structure Ready (p : Program) where
  angles : Angles
  blocks : Array Block
  converted : p.blocks.mapM angles.block = .ok blocks
  initial : List Nat
  table : Table
  valid : certifies (realized p angles blocks) initial table = true

def Ready.program {p : Program} (r : Ready p) := realized p r.angles r.blocks

/-- Only gate operands are realized. Branches, measurement sites, registers
    and the classical computation remain in the original graph. -/
def checked (c : Checked) (values : Json) (bits : Option Nat) (bindings : IR.Bindings)
    (target : String) : Result (Ready c.program) := do
  let p := c.program
  unless ["qasm", "qpy", "qir", "cudaq"].contains target do throw "unknown control export format"
  let initial ← inputBounds p values bits (if target == "qir" then some "QIR" else none)
  let table ← ranges p initial
  let env ← p.coefficients.numericEnv p.params bindings
  let symbolic := target == "qasm" && bindings.isEmpty && p.coefficients.name.isNone
  if (← p.coefficients.stage?).isSome then
    let (flow, location) := p.quantumProjection Signature.data
    flow.checkStage (some env) location
  if target != "qir" then
    for b in p.blocks do
      if let .fail reason := b.term then
        throw s!"block {b.id}, terminator: {target} cannot encode fail ({reason})"
  let a : Angles := ⟨p.params, symbolic, env⟩
  match h : p.blocks.mapM a.block with
  | .error msg => throw msg
  | .ok blocks =>
    if cert : certifies (realized p a blocks) initial table then
      return ⟨a, blocks, h, initial, table, cert⟩
    throw "gate realization did not preserve the range certificate"

def prepare (c : Checked) (values : Json) (bits : Option Nat) (bindings : IR.Bindings)
    (target : String) : Result Program :=
  Ready.program <$> checked c values bits bindings target

def readRequest (obj : Json) : Result ((c : Checked) × Ready c.program) := do
  let c ← readIR (← obj.getObjVal? "program").compress
  let r ← checked c (← obj.getObjVal? "inputs") (← obj.getObjValAs? (Option Nat) "inputBits")
    (← obj.getObjValAs? IR.Bindings "bindings") (← obj.getObjValAs? String "target")
  return ⟨c, r⟩

def request (text : String) : Result String := do
  return (toJson (← readRequest (← Json.parse text)).2.program).compress

end Export
end LLVQM.Control
