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

private structure Observation where
  events : Array Lean.Json := #[]
  state : Lean.Json := .null

-- Float.toString would round away small amplitudes and near-threshold draws.
private def number (x : Float) : Lean.Json :=
  (Lean.Json.parse (Number.render x)).toOption.getD .null

open Lean (Json toJson) in
private def snapshot (s : StateVector.State) (offset limit : Nat) : Json :=
  let n := s.amplitudes.size
  let entries := (s.amplitudes.extract (min n offset) (min n (offset+limit))).map fun z => (number z.re, number z.im)
  Json.mkObj [("offset", toJson offset), ("amplitudeCount", toJson n),
              ("truncated", toJson (n > entries.size : Bool)),
              ("amplitudes", toJson entries), ("draws", toJson s.draws)]

open Lean (Json toJson) in
private def Observation.add (o : Observation) (block instruction draws : Nat)
    (kind : String) (details : List (String × Json)) : Observation :=
  {o with events := o.events.push (Json.mkObj ([
    ("index", toJson o.events.size), ("draws", toJson draws),
    ("block", toJson block), ("instruction", toJson instruction),
    ("kind", toJson kind)] ++ details))}

open Lean (toJson) in
private def simulateNumeric (c : Flow) (sample : Nat → Float) (maxQubits : Nat)
    (cursor : Option Nat := none) (limit offset : Nat := 0) : Result (Execution × Observation) := do
  if c.qubits > maxQubits || c.qubits + 5 >= System.Platform.numBits then
    throw s!"state-vector capacity exceeded: {c.qubits} qubits (--max-qubits {maxQubits}, platform limit {System.Platform.numBits-6})"
  let mut state := StateVector.initial c.qubits
  let mut results : Std.HashMap Nat Bool := {}
  let mut history := #[]
  let mut path := #[]
  let mut log : Observation := {}
  let mut i := c.blocks.size - 1
  for _ in [:c.blocks.size] do
    let block := c.blocks[i]!
    path := path.push i
    let mut j := 0
    for op in block.ops do
      if cursor == some log.events.size then
        log := {log with state := snapshot state offset limit}
      if cursor.isSome && op.name != "measure" && op.name != "reset" then
        log := log.add i j state.draws (if op.name == "barrier" then "barrier" else "gate")
          [("name", toJson op.name), ("wires", toJson op.wires), ("angles", toJson op.angles)]
      match op.name with
      | "barrier" => pure ()
      | "measure" | "reset" =>
        let u := sample state.draws
        unless u.isFinite && u >= 0 && u < 1 do
          let rest := (block.ops.drop j).countP fun o => o.name == "measure" || o.name == "reset"
          throw s!"invalid draw {state.draws} in block {i}, instruction {j}: need at least {state.draws+rest} draws on this path, got {state.draws} valid draws"
        let q := op.wires.head!
        let (post, bit, p0, p1) := StateVector.measureWithWeights (fun _ => u) state q
        if cursor.isSome then
          let slot := if op.name == "measure" then some op.slot else none
          log := log.add i j state.draws op.name [
            ("wires", toJson op.wires), ("wire", toJson q), ("slot", toJson slot),
            ("p1", number (p1 / (p0+p1))), ("sample", number u), ("bit", toJson bit)]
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
      j := j+1
    if cursor == some log.events.size then
      log := {log with state := snapshot state offset limit}
    if block.test == -1 then
      let bits := block.output.map fun x => if x < 0 then x == -2 else results[x.toNat]!
      if cursor.isSome then
        log := log.add i j state.draws "return" [("bits", toJson bits), ("output", toJson block.output)]
      return (⟨state, bits, history, path⟩, log)
    let takeOne := block.test == -2 || results[block.test.toNat]!
    let next := if takeOne then block.one else block.zero
    if cursor.isSome then
      if block.test == -2 then
        log := log.add i j state.draws "jump" [("next", toJson next)]
      else
        log := log.add i j state.draws "branch" [
          ("slot", toJson block.test), ("bit", toJson takeOne), ("next", toJson next),
          ("one", toJson block.one), ("zero", toJson block.zero)]
    i := next
  throw "invalid control flow"

/-- Recompute one pre-instruction snapshot, retaining only scalar data for other steps. -/
def Checked.observe (p : Checked) (samples : Array Float) (bindings : IR.Bindings)
    (maxQubits cursor limit offset : Nat) : Result Lean.Json := do
  let (shot, log) ← simulateNumeric (← p.numeric bindings).flow
    (fun i => samples[i]?.getD (0.0 / 0.0)) maxQubits (some cursor) limit offset
  if cursor >= log.events.size then throw "step outside execution path"
  if offset >= shot.state.amplitudes.size then throw "amplitude offset outside state"
  return Lean.Json.mkObj [
    ("result", shot.json), ("events", .arr log.events), ("state", log.state)]

def Checked.simulate (p : Checked) (sample : Nat → Float)
    (bindings : IR.Bindings := []) (maxQubits : Nat := 20) : Result Execution := do
  return (← simulateNumeric (← p.numeric bindings).flow sample maxQubits).1

/-- Lower once and release each state vector before starting the next shot. -/
def Checked.simulateMany (p : Checked) (shots : Array (Array Float))
    (bindings : IR.Bindings := []) (maxQubits : Nat := 20) : Result (Array Lean.Json) := do
  let c := (← p.numeric bindings).flow
  shots.mapM fun samples => do
    let (result, _) ← simulateNumeric c (fun i => samples[i]?.getD (0.0 / 0.0)) maxQubits
    return result.json

def runTyped {α} [Readout α] (c : Circuit α) (sample : Nat → Float)
    (config : Config := {}) : Result α := do
  let result ← (← compile c config).simulate sample
  Readout.restore α result.bits

end LLVQM
