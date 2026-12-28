import Driver.QasmGate
import Driver.ControlData

namespace LLVQM.CLI.ControlCells
open Lean OpenQasm ControlData

structure Bindings where
  sizes : Array Nat := #[]
  initial : Array Json := #[]
  scalar : Std.HashMap String Nat := {}
  bits : Bank := {}
  wires : Bank := {}
  qubits : Nat := 0
  regs : Array String := #[]
  outputs : Array String := #[]
  angles : Array String := #[]
  aliases : Json := Json.mkObj []
  inputs : Array Json := #[]
  names : Std.HashSet String := {}
  readonly : Std.HashSet Nat := {}
  ports : Array (String × Nat) := #[]
  labels : Std.HashSet String := {}
  deriving Inhabited

def size (w : Words) : IO Nat := do
  let msg := "expected a static size or index up to 100000"
  let k ← literalNat w msg
  require (k <= limit) msg
  return k

def Bindings.cell (b : Bindings) (w : Words) (quantum := false) : IO Nat := do
  let (name,index) ← address w
  if !quantum && index.isEmpty then
    if let some k := b.scalar[name]? then return k
  let cells := (if quantum then b.wires else b.bits).getD name #[]
  let msg := s!"unknown or out-of-range operand {name}"
  let i ← if !index.isEmpty then size index else if cells.size == 1 then pure 0 else fail msg
  let some k := cells[i]? | fail msg
  return k

def Bindings.add (b : Bindings) (name : String) (width : Nat) (v : Json) : IO Bindings := do
  require (b.sizes.size < limit) "too many classical variables"
  return {b with sizes := b.sizes.push width, initial := b.initial.push v, scalar := b.scalar.insert name b.sizes.size}

def cast (ty : Words) (bits : Nat) : IO Nat := do
  if bits > 0 && ty == #["uint","[","64","]"] then return 64
  if bits == 0 && (ty == #["bool"] || ty == #["bit"]) then return 0
  fail "unsupported narrowing or bit cast"

def literal (s : String) : IO (Option (Json × Nat)) := do
  if s == "true" || s == "false" then return some (ControlData.bit (s == "true"),0)
  if let some n := whole? s then return some (← nat n,64)
  return none

private def initializer : OpenQasm.Term → IO (Json × Nat)
  | .atom #[s] => do
    let some v ← literal s | fail "expected literal initializer"
    return v
  | .cast ty x => do
    let (v,bits) ← initializer x
    return (v,← cast ty bits)
  | _ => fail "expected literal initializer"

private def originalName (line fallback : String) : IO String := do
  let some tail := (line.splitOn "//")[1]? | return fallback
  let comment := tail.trimAscii.copy
  if !comment.startsWith "\"" then return fallback
  IO.ofExcept (← ABI.parseStrict comment).getStr?

def Bindings.declare (b : Bindings) (s : Node) (line : String) (aliases : Json) (qpy : Bool) :
    IO Bindings := do
  if ← includeStd s.head then return b
  let d ← declaration s.head
  let name := d.name
  require (!b.labels.contains name) s!"duplicate declaration {name}"
  let b := {b with labels := b.labels.insert name}
  if d.kind == "qubit" then
    let count ← if d.width.isEmpty then pure 1 else size d.width
    require (count > 0 && b.qubits+count <= limit && d.mode.isEmpty && d.init.isEmpty) "invalid qubit count"
    let ws := (Array.range count).map (b.qubits + ·)
    return {b with qubits := b.qubits+count, wires := b.wires.insert name ws}
  require (d.mode.isEmpty || d.init.isEmpty) invalid
  if d.mode == "input" then
    let original ← originalName line name
    if d.kind == "float" then
      require ((← size d.width) == 64) "expected a binary64 input angle"
      let label := string aliases name original
      return {b with angles := b.angles.push label, aliases := b.aliases.setObjVal! name (.str label)}
    let mut width := 0
    let mut ports := b.ports
    if d.kind == "uint" then
      width ← size d.width
      require (1 <= width && width <= 64) "expected 1 to 64 input bits"
      ports := ports.push (original,width)
    else require (d.kind == "bool" && d.width.isEmpty) "expected a bool or unsigned input"
    let b' ← b.add name width (ref original)
    return {b' with
      inputs := b.inputs.push (param original (width != 0)), ports
      names := b.names.insert original, readonly := b.readonly.insert b.sizes.size}
  let mut next := b
  if d.kind == "bit" then
    let n ← if d.width.isEmpty then pure 1 else size d.width
    require (n > 0) "empty bit register"
    require (b.sizes.size + n <= limit) "too many classical variables"
    let cells := (Array.range n).map (b.sizes.size + ·)
    let output := d.mode == "output" || (qpy && name == Qasm.output)
    next := {b with
      sizes := b.sizes ++ Array.replicate n 0
      initial := b.initial ++ Array.replicate n (ControlData.bit false)
      regs := b.regs.push name
      bits := b.bits.insert name cells
      outputs := if output then b.outputs.push name else b.outputs}
  else if d.mode.isEmpty && d.kind == "bool" && d.width.isEmpty then
    next ← b.add name 0 (ControlData.bit false)
  else if d.mode.isEmpty && d.kind == "uint" then
    require ((← size d.width) == 64) "expected bit output, bool or uint[64] local"
    next ← b.add name 64 (← nat 0)
  else fail "expected bit output, bool or uint[64] local"
  if !d.init.isEmpty then
    let k ← next.cell #[name]
    let (value,bits) ← initializer (← term d.init)
    require ((bits == 0) == (next.sizes[k]! == 0)) "initializer type mismatch"
    next := {next with initial := next.initial.set! k value}
  return next

def declarations (text : String) (nodes : Array Node) (qpy : Bool) : IO (Bindings × Array Node) := do
  let aliases := (← metadata text "params").getD (Json.mkObj [])
  require aliases.getObj?.isOk "invalid parameter metadata"
  let lines := (text.splitOn "\n").toArray
  let mut b : Bindings := {}
  let mut pos := 0
  for s in nodes do
    if !["include","qubit","input","output","bit","bool","uint"].contains s.kind then break
    try b ← b.declare s lines[s.line-1]! aliases qpy
    catch e => fail s!"line {s.line}: {e}"
    pos := pos+1
  if b.outputs.isEmpty && !qpy then b := {b with outputs := b.regs.filter (· != Qasm.temporary)}
  return (b, nodes.extract pos nodes.size)

end LLVQM.CLI.ControlCells
