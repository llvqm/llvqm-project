import Driver.QpyBytes
import Driver.QpyRead

namespace LLVQM.CLI.Qpy
open Lean

private def emitBlock (cfg : Config) (mapping : Std.HashMap Nat Nat)
    (b : Json) (p : Packet) : IO Packet := do
  let mut packet := p
  for op in array b "ops" do
    let wires := opWires op
    if opName op == "measure" then
      packet := packet.add "Measure" wires #[mapping[number op "slot"]!]
    else
      packet ← packet.gate (opName op) wires (← (strings op "angles").mapM doubleValue)
  if (field b "test").compress == "-1" then
    let bits := array b "output"
    for bit in bits, i in [:bits.size] do
      let dest := cfg.privateCount+i
      if let .ok slot := bit.getNat? then
        let k := mapping[slot]!
        if dest != k then packet := packet.store (clbit dest) (clbit k)
      else packet := packet.store (clbit dest) (boolean (bit.compress == "-2"))
  return packet

def legacy (r : Runtime) (ir : Json) (bindings : IR.Bindings) : IO ByteArray := do
  let ir ← r.kernel ir "lower" [("bindings",toJson bindings)]
  let blocks := array ir "blocks"
  let direct := Qasm.direct ir
  let mut mapping := direct.getD {}
  if direct.isNone then
    for b in blocks do
      for op in array b "ops" do
        if opName op == "measure" then mapping := mapping.insert (number op "slot") mapping.size
  let cfg : Config := {
    n := number ir "qubits", privateCount := if direct.isSome then 0 else mapping.size
    outputs := outputWidth ir, metadata := Json.mkObj [("llvqm_registers",field ir "registers")] }
  require (cfg.n+cfg.m <= OpenQasm.limit) "QPY circuit width limit exceeded"
  let mut packet : Packet := {}
  let mut stack : List (Packet × Nat × Option Packet) := []
  let mut budget := 65536
  for action in Structured.actions (← Structured.schedule r ir) do
    match action with
    | .block i =>
      require (budget > 0) "QPY expansion limit exceeded"
      budget := budget-1
      packet ← emitBlock cfg mapping blocks[i]! packet
    | .branch slot =>
      require (stack.length < 128) "QPY control nesting limit exceeded"
      stack := (packet,mapping[slot]!,none) :: stack
      packet := {}
    | .otherwise =>
      let (parent,k,none) :: tail := stack | fail "malformed QPY branch"
      stack := (parent,k,some packet) :: tail
      packet := {}
    | .finish =>
      let (parent,k,some yes) :: tail := stack | fail "malformed QPY branch"
      stack := tail
      packet ← parent.nested cfg (.bit k) yes (some packet)
  require stack.isEmpty "unterminated QPY branch"
  return packFile (cfg.circuit packet)

end LLVQM.CLI.Qpy
