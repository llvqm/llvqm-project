import Driver.ControlCells

/-! Lower mutable structured control to block-local SSA. Each transfer
captures a complete frame. Remove dead cells only after validation so
dead code cannot hide a type violation or unsigned overflow. -/
namespace LLVQM.CLI.ControlCells
open Lean OpenQasm ControlData

private structure State where
  blocks : Array Json := #[]
  current : Nat := 0
  values : Array Json := #[]
  operations : Array Json := #[]
  count : Nat := 0
  cost : Nat := 0
  deriving Inhabited

private abbrev Emit := StateT State IO

private def fresh (b : Bindings) : Emit String := do
  let mut i := (← getThe State).count + 1
  while b.names.contains s!"r{i}" do i := i+1
  modify fun st => {st with count := i}
  return s!"r{i}"

private def allocate (b : Bindings) : Emit Nat := do
  let cost := (← getThe State).cost + b.sizes.size + 1
  require (cost <= 400000) "structured control graph exceeds import limit"
  let params ← b.sizes.mapM fun bits => do pure (param (← fresh b) (bits != 0))
  let id := (← getThe State).blocks.size
  modify fun st => {st with blocks := st.blocks.push (block id params #[] .null), cost}
  return id

private def start (dst : Nat) : Emit Unit := do
  let params := array (← getThe State).blocks[dst]! "params"
  let values := params.map fun p => ref (string p "name")
  modify fun st => {st with current := dst, values, operations := #[]}

private def appendOp (v : Json) : Emit Unit := do
  modify fun st => {st with operations := st.operations.push v}

private def finish (last : Json) : Emit Unit := do
  modify fun st =>
    let i := st.current
    let completed := updateFields st.blocks[i]! [("ops",.arr st.operations),("term",last)]
    {st with blocks := st.blocks.set! i completed, operations := #[]}

private def transfer (dst : Nat) : Emit Unit := do
  finish (jump (edge dst (← getThe State).values))

private def choose (test : Json) (yes no : Nat) : Emit Unit := do
  let args := (← getThe State).values
  finish (branch test (edge yes args) (edge no args))

private def primitive (b : Bindings) (kind : String) (args : Array Json) : Emit Json := do
  let name ← fresh b
  appendOp (compute kind name args)
  return ref name

private def setCell (k : Nat) (value : Json) : Emit Unit := do
  modify fun st => {st with values := st.values.set! k value}

private abbrev Guard := Option (Json × Json)

private def expr (b : Bindings) (e : OpenQasm.Term) (safe : Guard := none) : Emit (Json × Nat) := do
  match e with
  | .atom w =>
    if let #[v] := w then
      if let some pair ← literal v then return pair
    let k ← b.cell w
    return ((← getThe State).values[k]!, b.sizes[k]!)
  | .cast ty inner =>
    let (v,n) ← expr b inner
    return (v,← cast ty n)
  | .unary "!" inner =>
    let (v,n) ← expr b inner
    require (n == 0) "expected boolean test"
    return (← primitive b "not" #[v],0)
  | .binary kind lhs rhs =>
    let (left,n) ← expr b lhs
    let (right,m) ← expr b rhs
    let args := #[left,right]
    if (kind == "==" || kind == "!=") && (n == 0) == (m == 0) then
      let result ← primitive b "eq" args
      if kind == "==" then return (result,0)
      return (← primitive b "not" #[result],0)
    if kind == "<" && n != 0 && m != 0 then return (← primitive b "lt" args,0)
    if (kind == "&&" || kind == "||") && n == 0 && m == 0 then
      return (← primitive b (if kind == "&&" then "and" else "or") args,0)
    if ["+","-","*"].contains kind && n == 64 && m == 64 then
      require (kind != "-" || safe == some (left,right)) "unsigned subtraction needs an explicit underflow guard"
      let name := if kind == "+" then "add" else if kind == "-" then "sub" else "mul"
      return (← primitive b name args,64)
    fail "unsupported expression BinaryExpression"
  | _ => fail "unsupported expression"

private def condition (b : Bindings) (e : OpenQasm.Term) : Emit Json := do
  let (v,n) ← expr b e
  require (n == 0) "expected boolean test"
  return v

private def simple (b : Bindings) (h : Words) (qpy : Bool) (safe : Guard) : Emit Unit := do
  if h.contains "measure" then
    let (src,dst) ← measurement h
    let k ← b.cell dst
    require (!b.readonly.contains k && b.sizes[k]! == 0) "expected writable measurement bit"
    let name ← fresh b
    appendOp (op "measure" [("wire",toJson (← b.cell src true)),("out",.str name)])
    setCell k (ref name)
  else if h.contains "=" then
    let (lhs,rhs) ← assignment h
    let k ← b.cell lhs
    require (!b.readonly.contains k) "cannot assign to an input"
    let (v,n) ← expr b (← term rhs) safe
    require ((n == 0) == (b.sizes[k]! == 0)) "assignment type mismatch"
    setCell k v
  else if OpenQasm.get h 0 == "reset" then
    let q ← b.cell (h.extract 1 h.size) true
    appendOp (op "reset" [("wire",toJson q)])
  else if OpenQasm.get h 0 == "barrier" then
    let wires ← (← split (h.extract 1 h.size)).mapM fun w => b.cell w true
    appendOp (op "barrier" [("wires",toJson wires)])
  else
    require (!h.contains "@") "unsupported gate modifier"
    let app ← call h
    let args ← app.args.mapM fun w => do pure (← OpenQasm.eval {} w)
    let wires ← app.wires.mapM fun w => b.cell w true
    for gate in ← normalize app.name wires args qpy do
      appendOp (op "gate" [("name", .str gate.name),("wires",toJson gate.q),
        ("angles",toJson (gate.args.map (·.render b.aliases)))])

private partial def sequence (b : Bindings) (nodes : Array Node) (qpy : Bool)
    (safe : Guard := none) : Emit Unit := do
  let mut guard := safe
  for s in nodes do
    try
      if s.kind == "if" then
        let test ← term s.condition
        let value ← condition b test
        let yes ← allocate b
        let no ← allocate b
        let join ← allocate b
        choose value yes no
        start yes
        sequence b s.body qpy
        transfer join
        start no
        let mut underflow := none
        if let .binary "<" x y := test then underflow := some ((← expr b x).1,(← expr b y).1)
        sequence b s.alt qpy underflow
        transfer join
        start join
      else if s.kind == "while" then
        let head ← allocate b
        let body ← allocate b
        let exit ← allocate b
        transfer head
        start head
        choose (← condition b (← term s.condition)) body exit
        start body
        sequence b s.body qpy
        transfer head
        start exit
      else simple b s.head qpy guard
      guard := none
    catch e => fail s!"line {s.line}: {e}"

private def emit (b : Bindings) (nodes : Array Node) (qpy : Bool) : Emit Unit := do
  sequence b nodes qpy
  let values := (← getThe State).values
  let bits := b.outputs.flatMap fun name => b.bits[name]!.map (values[·]!)
  finish (done bits)

def read (r : Runtime) (text : String) (qpy := false) (registers : Option Json := none) : IO Json := do
  require (text.utf8ByteSize <= 16*1024*1024) "input exceeds 16 MiB"
  let nodes ← OpenQasm.parse text
  require (OpenQasm.get (← lex text).words 0 == "OPENQASM") "expected OPENQASM 3"
  let (b,code) ← declarations text nodes qpy
  let regs := ((← metadata text "registers").orElse fun _ => registers).getD (.arr (b.outputs.map fun name =>
    Json.mkObj [("name",.str name),("width",toJson b.bits[name]!.size)]))
  let init : State := {blocks := #[block 0 b.inputs #[] .null], values := b.initial}
  let (_,state) ← (emit b code qpy).run init
  let raw := program b.qubits regs state.blocks b.inputs b.angles
  let ir ← r.control raw.compress false
  checkWidths r ir (if b.ports.isEmpty then 64 else b.ports.foldl (fun n p => max n p.2) 0)
  let (clean,_) ← ControlPass.rewrite r ir "control-dead"
  guardPorts r clean b.ports

end LLVQM.CLI.ControlCells
