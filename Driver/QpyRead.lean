import Driver.QpyOperation
import Driver.ControlRead
import Driver.QasmRead

/-! Translate the accepted QPY subset to the same finite and structured
readers as OpenQASM. Only generated identifiers enter the text. Output
layouts and original port names travel in JSON metadata. -/
namespace LLVQM.CLI.Qpy
open Lean

private partial def visit (c : Cursor) (h : Header) (scope : Scope) (depth : Nat)
    (remaining : IO.Ref Nat) : IO (Array String) := do
  require (depth <= 128) "QPY control nesting limit exceeded"
  require (h.n == scope.wires.size && h.m == scope.cells.size) "QPY nested capture width mismatch"
  require (h.count <= (← remaining.get)) "QPY instruction limit exceeded"
  remaining.modify (· - h.count)
  let (s,decls) ← c.variables h scope (depth != 0)
  let mut lines := decls
  if h.phase != 0 then lines := lines.push s!"gphase({exactDouble h.phase});"
  for _ in [:h.count] do
    let op ← c.operation s
    if let some cond := op.condition then
      lines := lines.push (op.kind ++ " (" ++ cond ++ ") {")
      for child in op.bodies, i in [:op.bodies.size] do
        if i != 0 then lines := lines.push "} else {"
        let frame := {s with wires := op.wires, cells := op.cells}
        let header ← child.header
        lines := lines ++ (← visit child header frame (depth+1) remaining)
      lines := lines.push "}"
    else if op.kind == "store" then
      lines := lines.push s!"{op.params[0]!} = {op.params[1]!};"
    else if op.kind == "measure" then
      lines := lines.push s!"{op.cells[0]!} = measure {op.wires[0]!};"
    else
      let params := if op.params.isEmpty then "" else "(" ++ String.intercalate ", " op.params.toList ++ ")"
      let operands := if op.wires.isEmpty then "" else " " ++ String.intercalate ", " op.wires.toList
      lines := lines.push (op.kind ++ params ++ operands ++ ";")
  c.trailer
  return lines

def decode (data : ByteArray) (control : Bool) : IO String := do
  let c ← file data
  let h ← c.header
  let (s,lines,_) ← root h control
  let body ← visit c h s 0 (← IO.mkRef 1000000)
  return String.intercalate "\n" (lines ++ body).toList ++ "\n"

def read (r : Runtime) (data : ByteArray) (control := false) : IO Json := do
  let text ← decode data control
  if control then ControlCells.read r text true else r.kernel (← OpenQasm.read text true)

end LLVQM.CLI.Qpy
