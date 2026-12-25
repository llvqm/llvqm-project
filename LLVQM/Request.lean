import LLVQM.Flow

/-! JSON requests to the checker and the driver. Each executable declares
    only the arguments its own operations read. -/
namespace LLVQM
open Lean

/-- Only walk the failing JSON path when the derived decoder has rejected a request. -/
private def explainRequest (raw : Json) : String := Id.run do
  let .ok c := raw.getObjVal? "flow" | return "missing circuit"
  let .ok blocks := c.getObjValAs? (Array Json) "blocks" | return "expected blocks array"
  for b in blocks, i in [:blocks.size] do
    if let .error _ := fromJson? (α := Block) b then
      let .ok ops := b.getObjValAs? (Array Json) "ops" | return s!"block {i}: expected ops array"
      for op in ops, j in [:ops.size] do
        let pos := s!"block {i}, instruction {j}"
        unless (op.getObjValAs? String "name").isOk do return s!"{pos}: expected name string"
        unless (op.getObjValAs? (List Nat) "wires").isOk do
          return s!"{pos}: expected wires array of nonnegative integers"
        unless (op.getObjValAs? (List String) "angles").isOk do
          return s!"{pos}: expected angles array of strings"
        unless (op.getObjValAs? Nat "slot").isOk do
          return s!"{pos}: expected nonnegative integer slot"
      return s!"block {i}: expected integer test, nonnegative one and zero, and integer output array"
  if let .error _ := fromJson? (α := Flow) c then
    return "invalid circuit fields (check format, qubits, params, registers and coefficients)"
  return "invalid kernel arguments"

def readRequest {α : Type} [FromJson α] (input : String) : Result α := do
  let raw ← Json.parse input
  let .ok r := fromJson? raw | throw (explainRequest raw)
  return r

end LLVQM
