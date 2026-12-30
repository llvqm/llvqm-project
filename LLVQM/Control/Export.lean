import LLVQM.Control.Values
import LLVQM.Optimize
import Std.Data.TreeMap.Basic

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

/-- An order fact means lhs + gap ≤ rhs in the current frame. Keeping
    both gaps 0 and 1 makes intersection at joins a weakening operation. -/
structure Fact where
  lhs : Operand
  gap : Nat
  rhs : Operand
  deriving DecidableEq, Repr

structure Row where
  params : List Param := []
  caps : List Nat := []
  facts : List Fact := []
  deriving DecidableEq, Repr, Inhabited

abbrev Table := Std.HashMap Nat Row

structure Comparison where
  out : String
  lhs : Operand
  rhs : Operand

structure Scope where
  caps : Bounds
  facts : List Fact := []
  test : Option Comparison := none

def tighten (caps : Bounds) (f : Fact) : Bounds :=
  match f.lhs with
  | .ref x => caps.insert x (min (caps.getD x 0) (operand caps f.rhs - f.gap))
  | _ => caps

def enter (r : Row) : Scope :=
  ⟨r.facts.foldl tighten (bind r.params r.caps), r.facts, none⟩

def independent (x : String) (f : Fact) : Bool :=
  f.lhs != .ref x && f.rhs != .ref x

/-- If i < n, the successor of i still satisfies i + 1 ≤ n.
    Facts about a replaced name never survive the write. -/
def increment (x : String) (a : Operand) (fs : List Fact) : List Fact :=
  (fs.filter fun f => f.lhs == a && f.gap > 0).map fun f => ⟨.ref x, 0, f.rhs⟩

def advance (s : Scope) (i : Instruction) : Scope :=
  let caps := extend s.caps i
  match i with
  | .compute x op args =>
    let fs := s.facts.filter (independent x)
    match op, args with
    | .lt, [a,b] =>
      ⟨caps, fs, if a != .ref x && b != .ref x then some ⟨x,a,b⟩ else none⟩
    | .add, [a, .nat 1] => ⟨caps, (fs ++ increment x a fs).take 320, none⟩
    | _, _ => ⟨caps, fs, none⟩
  | .measure x _ => ⟨caps, s.facts.filter (independent x), none⟩
  | _ => s

def Comparison.assume (c : Comparison) (yes : Bool) : Fact :=
  if yes then ⟨c.lhs, 1, c.rhs⟩ else ⟨c.rhs, 0, c.lhs⟩

def refine (s : Scope) (cond : Operand) (yes : Bool) : Scope :=
  match s.test with
  | none => s
  | some c =>
    if cond == .ref c.out then
      let f := c.assume yes
      let fs := f :: s.facts
      ⟨fs.foldl tighten s.caps, fs, none⟩
    else s

/-- Both arms are checked separately, even when their labels agree. -/
def exits (s : Scope) : Terminator → List (Edge × Scope)
  | .jump e => [(e,s)]
  | .br c a b => [(a, refine s c true), (b, refine s c false)]
  | _ => []

/-- Substitute the entire old argument vector simultaneously. -/
def substArg (ps : List Param) (args : List Operand) : Operand → Operand
  | .ref x => (((ps.map Param.name).zip args).lookup x).getD (.nat 0)
  | a => a

def known (s : Scope) (ps : List Param) (args : List Operand) (f : Fact) : Bool :=
  let a := substArg ps args f.lhs
  let b := substArg ps args f.rhs
  (f.gap == 0 && (a == b || operand s.caps a == 0)) ||
    s.facts.any (fun g => g.lhs == a && g.rhs == b && f.gap ≤ g.gap)

def accepts (r : Row) (s : Scope) (e : Edge) : Bool :=
  covers (e.args.map (operand s.caps)) r.caps &&
    r.facts.all (known s r.params e.args)

/-- Tail-recursive certificate checking, independent of the proposal order. -/
def closed (table : Table) (term : Terminator) (s : Scope) : List Instruction → Bool
  | [] => (exits s term).all fun (e, dst) => accepts (table.getD e.target {}) dst e
  | op :: rest => safe s.caps op && closed table term (advance s op) rest

def invariant (table : Table) (b : Block) : Bool :=
  let r := table.getD b.id {}
  r.params == b.params && r.caps.length == b.params.length &&
    r.caps.all (· ≤ maxNat) && closed table b.term (enter r) b.ops

def certifies (p : Program) (initial : List Nat) (table : Table) : Bool :=
  let entry := table.getD p.entry {}
  (covers initial entry.caps && entry.facts.isEmpty) && p.blocks.toList.all (invariant table)

private def within (n : Nat) (site : String) : Result Unit := do
  if n > maxNat then throw s!"{site}: cannot prove Nat fits uint[64] (upper bound {n})"

/-- Propose a bounded number of relations. Width safety never relies on
    finding one. Wide blocks still have the linear interval analysis. -/
private def candidates (ps : List Param) : List Fact := Id.run do
  if ps.length > 12 then return []
  let mut fs := []
  for a in ps do
    if a.type != .nat then continue
    for b in ps do
      if b.type != .nat || a.name == b.name then continue
      fs := ⟨.ref a.name, 0, .ref b.name⟩ :: ⟨.ref a.name, 1, .ref b.name⟩ :: fs
  return fs

private def transfer (b : Block) (r : Row) : Result (List (Edge × Scope)) := do
  let mut s := enter r
  for op in b.ops, i in [:b.ops.length] do
    if let .compute name prim args := op then
      let site := s!"block {b.id}, instruction {i} ({name}, {repr prim})"
      for x in args do within (operand s.caps x) s!"{site}, operand {repr x}"
      within (prim.ceiling (args.map (operand s.caps))) site
    s := advance s op
  return exits s b.term

/-- Use the strict predecessor of the machine maximum as a widening
    threshold so that a guarded increment can keep its last bit of slack. -/
private def widen (visits old value : Nat) : Nat :=
  if value ≤ old then old
  else if visits < 8 then value
  else if value < maxNat then maxNat - 1
  else maxNat

/-- Reverse postorder is topological on an acyclic graph. Use an explicit
    stack so that long paths and sparse labels need no recursion limit. -/
private def priorities (index : Std.HashMap Nat Block) (entry : Nat) :
    Result (Std.HashMap Nat Nat) := do
  let mut stack := [(entry, false)]
  let mut seen : Std.HashSet Nat := {}
  let mut rank : Std.HashMap Nat Nat := {}
  while let (id, finish) :: rest := stack do
    stack := rest
    if finish then
      rank := rank.insert id (index.size - rank.size - 1)
    else if !seen.contains id then
      let some b := index[id]? | throw "missing block"
      seen := seen.insert id
      stack := (id, true) :: stack
      for edge in b.term.edges do
        stack := (edge.target, false) :: stack
  return rank

private def propose (p : Program) (initial : List Nat) : Result Table := do
  let index := p.blocks.foldl (fun m b => m.insert b.id b) ({} : Std.HashMap Nat Block)
  let rank ← priorities index p.entry
  let mut limits : Table := ({} : Table).insert p.entry ⟨p.inputs, initial, []⟩
  let mut visits : Std.HashMap Nat Nat := {}
  let mut work := ({} : Std.TreeMap Nat Nat compare).insert rank[p.entry]! p.entry
  let mut budget := 8000000
  while let some (priority, id) := work.minEntry? do
    work := work.erase priority
    let some b := index[id]? | throw "missing block"
    let row := limits.getD id {}
    let cost := (1 + b.ops.length) * (1 + row.facts.length) + b.params.length +
      (b.term.edges.map (·.args.length)).sum
    if cost > budget then throw s!"block {id}: Nat range analysis work limit exceeded"
    budget := budget - cost
    for (e,s) in ← transfer b row do
      let some target := index[e.target]? | throw "missing block"
      let args := e.args.map (operand s.caps)
      for x in args, i in [:args.length] do within x s!"block {id}, edge to {e.target}, argument {i}"
      -- A large join is not a loop. Only feedback can force widening.
      let next := rank[e.target]!
      let back := next ≤ priority
      let n := if back then visits.getD e.target 0 else 0
      let old := limits[e.target]?
      let caps := match old with
        | none => args
        | some prev => prev.caps.zipWith (widen n) args
      let possible := match old with
        | none => candidates target.params
        | some prev => prev.facts
      let cost := possible.length * (1 + s.facts.length + args.length)
      if cost > budget then throw s!"block {id}: Nat range analysis work limit exceeded"
      budget := budget - cost
      let facts := possible.filter (known s target.params e.args)
      let joint : Row := ⟨target.params, caps, facts⟩
      if old != some joint then
        limits := limits.insert e.target joint
        if back then visits := visits.insert e.target (n+1)
        work := work.insert next e.target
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
  return (toJson (← readRequest (← parseDataJson text)).2.program).compress

end Export
end LLVQM.Control
