import LLVQM.Optimize

/-! Diagnostics on the checked circuit, before binding or optimization.
    The diagnostic data never enters the serialized Flow or object ABI. -/
namespace LLVQM

structure CircuitWarning where
  code : String
  message : String
  site : Option (Nat × Nat) := none
  deriving Lean.ToJson

/-- Result IDs are globally unique, and validation ensures that every read
    is dominated by its definition. A read in any successor counts as a use. -/
private def resultUses (flow : Flow) : Slots := Id.run do
  let mut used : Slots := {}
  for b in flow.blocks do
    if b.test >= 0 then used := used.insert b.test.toNat
    for bit in b.output do
      if bit >= 0 then used := used.insert bit.toNat
  return used

def Checked.warnings (p : Checked) (priorWires : List Nat := []) : Result (Array CircuitWarning) := do
  let c := p.flow
  let reads := resultUses c
  let passes := p.defaultPasses
  let mut wires : Std.HashSet Nat := {}
  for q in priorWires do
    if q < c.qubits then wires := wires.insert q
  let mut symbols : Std.HashSet String := {}
  let mut issues := #[]
  for k in [:c.blocks.size] do
    let i := c.blocks.size - 1 - k
    let mut previous : Option Op := none
    for op in c.blocks[i]!.ops, j in [:c.blocks[i]!.ops.length] do
      let site := some (i, j)
      if op.name != "barrier" then
        for q in op.wires do wires := wires.insert q
      if !c.params.isEmpty then
        for arg in op.angles do
          for term in ← parseAngle c.params arg do symbols := symbols.insert term.symbol
      if op.name == "measure" && !reads.contains op.slot then
        issues := issues.push ⟨"unused-measurement",
          s!"measurement result {op.slot} on qubit {op.wires.headD 0} is never tested or returned", site⟩
      if passes.contains "merge-rz" && Optimize.zeroRz c.params op then
        issues := issues.push ⟨"zero-rotation", "rz has an exactly zero angle", site⟩
      if let some prev := previous then
        if cancellable passes prev op then
          issues := issues.push ⟨"inverse-pair",
            s!"adjacent {prev.name} and {op.name} gates on qubits {op.wires} cancel", site⟩
        else if op.name == prev.name && op.wires == prev.wires then
          if op.name == "reset" then
            issues := issues.push ⟨"redundant-reset",
              s!"qubit {op.wires.headD 0} was just reset", site⟩
          else if op.name == "measure" then
            issues := issues.push ⟨"repeated-measurement",
              s!"qubit {op.wires.headD 0} was just measured in the same basis", site⟩
      previous := some op
  if wires.size < c.qubits then
    -- A saved IR can declare a huge width. Bound the search by the number
    -- of actual operands and issue one diagnostic for all missing wires.
    for q in [:wires.size + 1] do
      if !wires.contains q then
        let count := c.qubits - wires.size
        let more := if count == 1 then "" else s!" ({count} unused qubits in total)"
        issues := issues.push ⟨"unused-qubit",
          s!"qubit {q} is never acted on, measured or reset{more}", none⟩
        break
  for name in c.params do
    if !symbols.contains name then
      issues := issues.push ⟨"unused-parameter", s!"parameter '{name}' is never used in an angle", none⟩
  return issues

end LLVQM
