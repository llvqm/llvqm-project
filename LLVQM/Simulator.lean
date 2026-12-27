import LLVQM.DSL
import LLVQM.Control.Interpreter

namespace LLVQM

structure Execution where
  state : StateVector.State
  bits : List Bool
  measurements : Array (Nat × Bool)
  path : Array Nat

private def shotJson (bits : List Bool) (draws : Nat) (measurements : Array (Nat × Bool))
    (path : Array Nat) : Lean.Json := Lean.Json.mkObj [
  ("bits", Lean.toJson bits), ("draws", Lean.toJson draws),
  ("measurements", Lean.toJson measurements), ("path", Lean.toJson path)]

def Execution.json (r : Execution) : Lean.Json :=
  shotJson r.bits r.state.draws r.measurements r.path

private def execution (r : Control.Shot) : Result Execution := do
  match r.status with
  | .failed reason _ => throw reason
  | .running _ => throw "invalid control flow"
  | .returned bits _ =>
    let some state := r.state? | throw "missing state vector"
    return ⟨state, bits, r.measurements, r.path⟩

/-- Preserve the legacy debug schema. The snapshot and the rest of the
    trace come from successive observations of the very same shot. -/
def Checked.observe (p : Checked) (samples : Array Float) (bindings : IR.Bindings)
    (maxQubits cursor limit offset : Nat) : Result Lean.Json := do
  let plan ← Control.prepareLegacy p bindings maxQubits
  let initial ← plan.start [] (Control.replay samples) 0 plan.size
  let paused := initial.advance cursor
  let done := paused.advance plan.size
  let result ← execution done
  if cursor >= done.steps then throw "step outside execution path"
  return Lean.Json.mkObj [("result", result.json), ("events", .arr done.events),
    ("state", ← paused.snapshot offset limit)]

def Checked.simulate (p : Checked) (sample : Nat → Float)
    (bindings : IR.Bindings := []) (maxQubits : Nat := 20) : Result Execution := do
  let plan ← Control.prepareLegacy p bindings maxQubits
  execution ((← plan.start [] sample).advance plan.size)

private structure Group where
  basis : Array Nat
  rows : Array Nat

/-- Terminal measurements partition the remaining basis states into disjoint
    sets. Keep the original index order for floating-point sums and apply the
    same normalization after every draw as the scalar machine. All groups
    can share a single amplitude array, including for repeated measurements. -/
private def terminalBatch (b : Block) (start : Nat) (shots : Array (Array Float))
    (initial : StateVector.State) : Result (Array Lean.Json) := do
  let mut amplitudes := initial.amplitudes
  let mut active := #[]
  if start < b.ops.length then
    for z in amplitudes, i in [:amplitudes.size] do
      if z.re != 0 || z.im != 0 then active := active.push i
  let mut groups : Array Group := #[⟨active, Array.range shots.size⟩]
  let mut history : Array (Array (Nat × Bool)) := Array.replicate shots.size #[]
  let mut indices : Std.HashMap Nat Nat := {}
  let mut draw := 0
  let mut j := start
  for op in b.ops.drop start do
    if op.name == "measure" then
      let q := op.wires.head!
      let mut next := #[]
      for group in groups do
        let mut lo := #[]
        let mut hi := #[]
        let mut p0 := 0.0
        let mut p1 := 0.0
        for i in group.basis do
          if i.testBit q then
            p1 := p1 + amplitudes[i]!.normSq
            hi := hi.push i
          else
            p0 := p0 + amplitudes[i]!.normSq
            lo := lo.push i
        let mut zeros := #[]
        let mut ones := #[]
        for row in group.rows do
          let u := shots[row]![draw]?.getD (0.0 / 0.0)
          Control.checkDraw u 0 j draw fun _ => (b.ops.drop j).countP (·.name == "measure")
          let bit := StateVector.outcome u p0 p1
          history := history.modify row (·.push (op.slot, bit))
          if bit then ones := ones.push row else zeros := zeros.push row
        for (basis, rows, weight) in [(lo,zeros,p0), (hi,ones,p1)] do
          unless rows.isEmpty do
            let norm := 1 / Float.sqrt weight
            for i in basis do
              amplitudes := amplitudes.modify i (StateVector.scale norm)
            next := next.push (Group.mk basis rows)
      indices := indices.insert op.slot draw
      groups := next
      draw := draw+1
    j := j+1
  return history.map fun row =>
    let bits := b.output.map fun x => if x < 0 then x == -2 else row[indices[x.toNat]!]!.2
    shotJson bits draw row #[0]

/-- All batches start at the common shot cursor. A measurement-only tail
    with no further control can still use the shared basis partition. -/
def Checked.simulateMany (p : Checked) (shots : Array (Array Float))
    (bindings : IR.Bindings := []) (maxQubits : Nat := 20) : Result (Array Lean.Json) := do
  let plan ← Control.prepareLegacy p bindings maxQubits
  if shots.isEmpty then return #[]
  let (base, run) ← plan.legacyRows
  let entry := p.flow.blocks.back!
  if entry.test == -1 && (entry.ops.drop base.steps).all (fun op =>
      op.name == "measure" || op.name == "barrier") then
    let some state := base.state? | throw "missing state vector"
    return ← terminalBatch entry base.steps shots state
  shots.mapM fun row => do return (← execution (run row)).json

def runTyped {α} [Readout α] (c : Circuit α) (sample : Nat → Float)
    (config : Config := {}) : Result α := do
  let result ← (← compile c config).simulate sample
  Readout.restore α result.bits

end LLVQM
