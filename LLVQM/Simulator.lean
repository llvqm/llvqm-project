import LLVQM.DSL
import LLVQM.Amplitude

namespace LLVQM

structure Execution where
  state : StateVector.State
  bits : List Bool
  measurements : Array (Nat × Bool)
  path : Array Nat

def Execution.json (r : Execution) : Lean.Json := Lean.Json.mkObj [
  ("bits", Lean.toJson r.bits), ("draws", Lean.toJson r.state.draws),
  ("measurements", Lean.toJson r.measurements), ("path", Lean.toJson r.path)]

private def simulateNumeric (c : Flow) (sample : Nat → Float) (maxQubits : Nat) :
    Result Execution := do
  if c.qubits > maxQubits || c.qubits + 5 >= System.Platform.numBits then
    throw s!"state-vector capacity exceeded: {c.qubits} qubits"
  let mut state := StateVector.initial c.qubits
  let mut results : Std.HashMap Nat Bool := {}
  let mut history := #[]
  let mut path := #[]
  let mut i := c.blocks.size - 1
  for _ in [:c.blocks.size] do
    let block := c.blocks[i]!
    path := path.push i
    for op in block.ops do
      match op.name with
      | "barrier" => pure ()
      | "measure" | "reset" =>
        let u := sample state.draws
        unless u.isFinite && u >= 0 && u < 1 do throw s!"invalid draw {state.draws}"
        let (post, bit) := StateVector.measure (fun _ => u) state op.wires.head!
        state := post
        if op.name == "reset" then
          if bit then
            state := { post with amplitudes := StateVector.gate post.amplitudes .x [] op.wires }
        else
          results := results.insert op.slot bit
          history := history.push (op.slot, bit)
      | _ =>
        let call ← op.asCall c.params
        let args := call.args.map fun a => IR.binary64 (a.head?.map (·.factor) |>.getD 0)
        state := { state with amplitudes := StateVector.gate state.amplitudes call.gate args call.wires }
    if block.test == -1 then
      let bits := block.output.map fun x => if x < 0 then x == -2 else results[x.toNat]!
      return ⟨state, bits, history, path⟩
    i := if block.test == -2 || results[block.test.toNat]! then block.one else block.zero
  throw "invalid control flow"

def Checked.simulate (p : Checked) (sample : Nat → Float)
    (bindings : IR.Bindings := []) (maxQubits : Nat := 20) : Result Execution := do
  simulateNumeric (← p.numeric bindings).flow sample maxQubits

/-- Lower once and release each state vector before starting the next shot. -/
def Checked.simulateMany (p : Checked) (shots : Array (Array Float))
    (bindings : IR.Bindings := []) (maxQubits : Nat := 20) : Result (Array Lean.Json) := do
  let c := (← p.numeric bindings).flow
  shots.mapM fun samples => do
    let result ← simulateNumeric c (fun i => samples[i]?.getD (0.0 / 0.0)) maxQubits
    return result.json

def runTyped {α} [Readout α] (c : Circuit α) (sample : Nat → Float)
    (config : Config := {}) : Result α := do
  let result ← (← compile c config).simulate sample
  Readout.restore α result.bits

end LLVQM
