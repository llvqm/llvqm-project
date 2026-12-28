import Driver.QpyWrite
import Driver.ControlText

/-! Use the same checked parallel transfers and pc dispatch for both
structured formats. QPY keeps typed stores and captures in each nested
circuit and records the original names of external input ports. -/
namespace LLVQM.CLI.Qpy
open Lean OpenQasm

private structure Frame where
  cfg : Config
  variables : Std.HashMap String (Nat × Nat)
  bindings : ControlCells.Bindings
  deriving Inhabited

private def frame (b : ControlCells.Bindings) (ir : Json) : IO (Frame × Packet) := do
  let n := number ir "qubits"
  let outputs := outputWidth ir
  require (n+outputs+1 <= limit) "QPY circuit width limit exceeded"
  let memory := if n > 0 then 1 else 0
  let names := b.scalar.toArray.qsort (fun x y => x.2 < y.2)
  require (names.size <= 65536) "too many QPY classical variables"
  let mut variables := {}
  let mut initial : Packet := {}
  let mut ports := Json.mkObj []
  let mut declarations := ByteArray.empty
  let mut captures := ByteArray.empty
  let salt ← IO.getRandomBytes 12
  for (name,k) in names, i in [:names.size] do
    let width := b.sizes[k]!
    let input := b.readonly.contains k
    let uid := salt ++ pack 4 i
    let bytes := name.toUTF8
    let defn := pack 2 bytes.size ++ typeBytes width ++ bytes
    declarations := declarations ++ uid ++ (if input then "I" else "L").toUTF8 ++ defn
    captures := captures ++ uid ++ "C".toUTF8 ++ defn
    variables := variables.insert name (i,width)
    if input then ports := ports.setObjVal! name (field b.initial[k]! "ref")
    else initial := initial.store (vref i width) (if width == 0 then boolean false else natural 0)
  let info := Json.mkObj [("llvqm_registers",field ir "registers"),("llvqm_inputs",ports)]
  let cfg : Config := {n,outputs,privateCount := memory, metadata := info, variables := names.size,
                       declarations,captures}
  return (⟨cfg,variables,b⟩,initial)

private def Frame.bitIndex (f : Frame) (w : Words) : IO Nat := do
  let (name,index) ← address w
  if name == Qasm.temporary && index.isEmpty && f.cfg.privateCount == 1 then return 0
  require (name == Qasm.output) "unknown QPY output register"
  let k ← literalNat index
  require (k < f.cfg.outputs) "invalid QPY output address"
  return f.cfg.privateCount+k

private def Frame.lookup (f : Frame) (w : Words) : IO (ByteArray × Nat) := do
  if let #[name] := w then
    if let some (i,width) := f.variables[name]? then return (vref i width,width)
  return (clbit (← f.bitIndex w),0)

private def encodeExpr (f : Frame) : OpenQasm.Term → IO (ByteArray × Nat)
  | .atom w => do
    if let #[s] := w then
      if s == "true" || s == "false" then return (boolean (s == "true"),0)
      if let some n := s.toNat? then
        require (n < 2^64) "invalid QPY literal"
        return (natural n,64)
    f.lookup w
  | .cast ty x => do
    let (v,n) ← encodeExpr f x
    let bits ← ControlCells.cast ty n
    if bits == n then return (v,n)
    return ("c".toUTF8 ++ typeBytes bits ++ byte 0 ++ v,bits)
  | .unary "!" x => do
    let (v,n) ← encodeExpr f x
    require (n == 0) "expected a QPY boolean"
    return ("ub".toUTF8 ++ byte 2 ++ v,0)
  | .binary kind lhs rhs => do
    let some (_,key) := binaryOps.find? (·.1 == kind) | fail "unsupported QPY operation"
    let (a,x) ← encodeExpr f lhs
    let (b,y) ← encodeExpr f rhs
    require (x == y) "inconsistent QPY arithmetic type"
    let width := if key < 14 then 0 else 64
    return ("b".toUTF8 ++ typeBytes width ++ byte key ++ a ++ b,width)
  | _ => fail "unsupported QPY expression"

private partial def emit (f : Frame) (nodes : Array Node) (start : Packet) : IO Packet := do
  let mut packet := start
  for s in nodes do
    let h := s.head
    if s.kind == "while" || s.kind == "if" then
      let (test,n) ← encodeExpr f (← term s.condition)
      require (n == 0) "expected a QPY boolean"
      let yes ← emit f s.body {}
      let no ← if s.alt.isEmpty then pure none else do pure (some (← emit f s.alt {}))
      packet ← packet.nested f.cfg (.predicate test) yes no (s.kind == "while")
    else if h.contains "measure" then
      let (src,dst) ← measurement h
      packet := packet.add "Measure" #[← f.bindings.cell src true] #[← f.bitIndex dst]
    else if h.contains "=" then
      let (lhs,rhs) ← assignment h
      let (dest,n) ← f.lookup lhs
      let (v,m) ← encodeExpr f (← term rhs)
      require (n == m) "QPY store type mismatch"
      packet := packet.store dest v
    else
      let app ← if s.kind == "reset" || s.kind == "barrier" then do
          pure ({name := s.kind, args := #[], wires := ← split (h.extract 1 h.size)} : Invocation)
        else call h
      let qs ← app.wires.mapM fun w => f.bindings.cell w true
      let xs ← app.args.mapM fun w => doubleValue (String.join w.toList)
      packet ← packet.gate app.name qs xs
  return packet

def control (plan inputs : Json) (bits : Option Nat) : IO ByteArray := do
  let text ← ControlText.render plan inputs bits "3.0"
  let (b,nodes) ← ControlCells.declarations text (← OpenQasm.parse text) false
  let (f,initial) ← frame b plan
  let data := packFile (f.cfg.circuit (← emit f nodes initial))
  let decoded ← decode data true
  require ((← metadata decoded "registers") == some (field plan "registers"))
    "QPY readback differs from the control circuit"
  return data

end LLVQM.CLI.Qpy
