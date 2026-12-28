import Driver.QasmRead

/-! Read physical OpenQASM instructions for the independent ISA checker.
A branch intersects both sets of initialized bits. The stricter Kingston
file profile also records ordered output stores and exact binary operands. -/
namespace LLVQM.CLI.Physical
open Lean OpenQasm

def mem := "llvqm_mem"
def out := "llvqm_out"
abbrev Sizes := Std.HashMap String Nat
abbrev Known := Std.HashSet (String × Nat)

structure Document where
  sizes : Sizes := {}
  body : Array Json := #[]
  rows : Array Json := #[]
  findings : Array Json := #[]
  known : Known := {}
  deriving Inhabited

def row (line depth : Nat) (op : Json) :=
  Json.mkObj [("line",toJson line),("depth",toJson depth),("op",op)]

def unverified (line : Nat) (ins message : String) :=
  Json.mkObj [("line",toJson line),("instruction",.str ins),("severity",.str "unverified"),("message",.str message)]

private def wire (line : Nat) (w : Words) : IO Nat := do
  let msg := s!"line {line}: expected a physical wire like $0"
  let #[s] := w | fail msg
  require (s.startsWith "$") msg
  let some n := (s.drop 1).copy.toNat? | fail msg
  return n

private def addr (sizes : Sizes) (line : Nat) (w : Words) (strict : Bool) : IO (String × Nat) := do
  let (name,index) ← OpenQasm.address w
  let width := sizes.getD name 0
  if index.isEmpty then
    require (!strict && width == 1) s!"line {line}: expected a declared single bit"
    return (name,0)
  let k ← literalNat index s!"line {line}: expected a literal bit index"
  require (k < width) s!"line {line}: undeclared or out-of-bounds bit {name}[{k}]"
  return (name,k)

private def offset (sizes : Sizes) (k : String × Nat) :=
  if k.1 == out then sizes.getD mem 0 + k.2 else k.2

private def condition (s : Node) (d : Document) (strict : Bool) : IO (Nat × Array Json) := do
  let line := s.line
  let expr ← term s.condition
  if !strict then
    if let .binary op lhs (.atom #[v]) := expr then
      let reg := match lhs with
        | .atom #[name] | .unary "!" (.atom #[name]) => name
        | _ => ""
      let width := d.sizes.getD reg 0
      if width > 1 && ["==","!="].contains op then
        let n ← literalNat #[v] s!"line {line}: expected a register comparison"
        require (n == 0 || n.log2 < width) s!"line {line}: comparison value exceeds register width"
        require ((d.known.toList.filter (·.1 == reg)).length == width) s!"line {line}: uninitialized condition bit"
        return (0, d.findings.push (unverified line "if_else" "multi-bit register comparison is unverified"))
  let (w,_) ← oneBit expr line
  if strict then require (w == s.condition) "invalid or uninitialized condition bit"
  let k ← addr d.sizes line w strict
  require (d.known.contains k) s!"line {line}: uninitialized condition bit"
  return (offset d.sizes k,d.findings)

private def operand (w : Words) : IO Float := do
  let neg := get w 0 == "-"
  let atom := if neg then w.extract 1 w.size else w
  let msg := "expected a finite binary64 radian literal"
  let #[token] := atom | fail msg
  require (token.contains '.' || token.contains 'e' || token.contains 'E') msg
  let v ← doubleValue (token.replace "_" "")
  return if neg then -v else v

private def emitStore (s : Node) (d : Document) : IO Json := do
  let (lhs,rhs) ← assignment s.head
  let (name,i) ← addr d.sizes s.line lhs true
  require (name == out) "expected a classical output bit"
  let value ← if let #[raw] := rhs then do
      let n ← literalNat #[raw] "invalid constant output bit"
      require (n <= 1) "invalid constant output bit"
      pure (-1 - Int.ofNat n)
    else do
      let k ← addr d.sizes s.line rhs true
      require (k.1 == mem && d.known.contains k) "uninitialized output bit"
      pure (Int.ofNat k.2)
  return Json.mkObj [("store",toJson i),("value",toJson value)]

private def addDeclaration (d : Document) (s : Node) (strict : Bool) : IO Document := do
  let decl ← declaration s.head
  let name := decl.name
  let msg := s!"line {s.line}: invalid bit declaration {name}"
  require (decl.init.isEmpty && !d.sizes.contains name) msg
  if strict then
    require ([mem,out].contains name && !decl.width.isEmpty && d.rows.isEmpty) "unsupported bit declaration"
    require (name != mem || !d.sizes.contains out) s!"expected {mem} before {out} in bit declaration order"
  let n ← if decl.width.isEmpty then pure 1 else literalNat decl.width msg
  require (n != 0) msg
  return {d with sizes := d.sizes.insert name n}

private partial def visit (nodes : Array Node) (initial : Document) (depth : Nat) (strict : Bool) :
    IO Document := do
  let mut d := initial
  for s in nodes do
    let h := s.head
    let line := s.line
    if !strict && depth == 0 && (← includeStd h) then continue
    if s.kind == "bit" && depth == 0 then
      d ← addDeclaration d s strict
      continue
    if s.kind == "if" then
      require (!strict || depth == 0) "nested conditional on Kingston"
      let (slot,findings) ← condition s d strict
      let head := d.rows.push (row line depth (instruction "if_else" #[]))
      let left ← visit s.body {d with body := #[], rows := #[], findings := #[]} (depth+1) strict
      let right ← visit s.alt {d with body := #[], rows := #[], findings := #[]} (depth+1) strict
      let branch := Json.mkObj [("slot",toJson slot),("equals",toJson 1),
        ("one", .arr left.body),("zero", .arr right.body)]
      d := {d with
        rows := head ++ left.rows ++ right.rows, body := d.body.push branch,
        findings := findings ++ left.findings ++ right.findings, known := left.known.filter right.known.contains}
      continue
    if s.kind == "gate" then fail s!"line {line}: gate definitions are not physical ISA instructions"
    let mut op := Json.null
    let mut entry := Json.null
    if h.contains "measure" then
      let (src,dst) ← measurement h
      let mut slot := 0
      if !dst.isEmpty || strict then
        let cell ← addr d.sizes line dst strict
        d := {d with known := d.known.insert cell}
        if strict then slot := offset d.sizes cell
      op := instruction "measure" #[← wire line src] #[] slot
    else if s.kind == "barrier" then
      let group ← split (h.extract 1 h.size)
      op := instruction "barrier" (← group.mapM (wire line))
    else if s.kind == "reset" then
      op := instruction "reset" #[← wire line (h.extract 1 h.size)]
    else if strict && h.contains "=" then
      op := instruction "store" #[]
      entry ← emitStore s d
    else
      let msg := s!"line {line}: unsupported physical statement"
      require (!h.contains "@" && !["gate","while","for","input","output","include","if_else"].contains s.kind) msg
      let app ← call h
      require (!app.wires.isEmpty && (!strict || ["sx","x","rz","cz"].contains app.name)) msg
      let wires ← app.wires.mapM (wire line)
      if strict then
        let xs ← app.args.mapM operand
        op := instruction app.name wires (xs.map fun x => toString (IR.dyadic x))
        entry := op.setObjVal! "angles" (.arr (← xs.mapM floatJson))
      else
        let args ← app.args.mapM fun w => do pure (← OpenQasm.eval {} w).render
        op := instruction app.name wires args
    d := {d with rows := d.rows.push (row line depth op), body := d.body.push (if entry == .null then op else entry)}
  return d

partial def hasStore (nodes : Array Node) : Bool := nodes.any fun s =>
  (s.head.contains "=" && !s.head.contains "measure" && s.kind != "bit") ||
    (s.kind == "if" && (hasStore s.body || hasStore s.alt))

def decode (text : String) (nodes : Array Node) (strict := false) : IO Document := do
  if strict then
    let stream ← lex text
    require (stream.words.extract 0 3 == #["OPENQASM","3.0",";"] &&
      nodes[0]?.any (·.head == #["include","\"stdgates.inc\""]))
      "expected OpenQASM 3.0 with stdgates.inc"
    return ← visit (nodes.extract 1 nodes.size) {} 0 true
  visit nodes {} 0 false

end LLVQM.CLI.Physical
