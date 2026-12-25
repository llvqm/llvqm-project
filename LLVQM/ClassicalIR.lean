import LLVQM.Flow

/-! The constant-only subset of LLQIR 1, independent of the source language. -/
namespace LLVQM.LLC

/-- LLCIR 1 is a refinement of an already validated LLQIR 1 value. -/
def checkIR (p : Checked) : Result Checked := do
  let f := p.flow
  unless f.qubits == 0 do throw "LLCIR 1: expected zero qubits"
  unless f.params.isEmpty && f.coefficients == ({} : Coefficients) do
    throw "LLCIR 1: expected no parameters and default coefficients"
  let [b] := f.blocks.toList | throw "LLCIR 1: expected one return block"
  unless b.ops.isEmpty do throw "LLCIR 1: instructions are forbidden"
  -- Flow.validate already checks targets, widths and register names.
  unless b.test == -1 && b.output.all (fun v => v == -1 || v == -2) do
    throw "LLCIR 1: expected constant output"
  return p

def readIR (text : String) : Result Checked := do
  checkIR (← LLVQM.readIR text)

end LLVQM.LLC
