import LLVQM.Control.Values

/-! Prepare the two checked graph formats for a single instruction cursor.
    Resolve every gate before the first step, including gates in untaken arms. -/
namespace LLVQM.Control

/-- A callback is an actual Lean function. There is no symbol lookup or codec. -/
structure Callback where
  args : List Ty
  result : Ty
  invoke : List Value → Result Value

inductive RuntimeOp where
  | data (inst : Instruction)
  | call (out : String) (fn : Callback) (args : List Operand)

def RuntimeOp.signature : RuntimeOp → Signature
  | .data inst => .data inst
  | .call out fn args => .localOp out args fn.args fn.result

abbrev RuntimeProgram := ProgramF RuntimeOp

def RuntimeProgram.isClassical (p : RuntimeProgram) : Bool :=
  p.qubits == 0 && p.params.isEmpty && p.coefficients == ({} : Coefficients) &&
    p.blocks.all fun b => b.ops.all fun op => op matches .data (.compute ..) | .call ..

def Checked.runtime (c : Checked) : RuntimeProgram :=
  let p := c.program
  let blocks := p.blocks.map fun b => { b with ops := b.ops.map RuntimeOp.data : BlockF RuntimeOp }
  { p with blocks }

/-- Only the execution plan contains binary64 gate arguments. -/
inductive Action where
  | compute (out : String) (op : Prim) (args : List Operand)
  | call (out : String) (fn : Callback) (args : List Operand)
  | gate (name : Gate) (wires : List Nat) (args : List Float) (angles : List String)
  | measure (out : String) (wire : Nat)
  | reset (wire : Nat)
  | barrier (wires : List Nat)

structure Plan where
  private mk ::
  private index : Std.HashMap Nat (BlockF Action)
  inputs : List Param
  entry : Nat
  qubits : Option Nat
  legacy : Bool
  size : Nat

def Plan.block? (p : Plan) (id : Nat) := p.index[id]?

private def plan (blocks : Array (BlockF Action)) (inputs : List Param) (entry : Nat)
    (qubits : Option Nat) (legacy := false) : Plan :=
  let index := blocks.foldl (fun m b => m.insert b.id b) ({} : Std.HashMap Nat (BlockF Action))
  ⟨index, inputs, entry, qubits, legacy, blocks.foldl (fun n b => n + b.ops.length + 1) 0⟩

def checkCapacity (n limit : Nat) : Result Unit := do
  if n > limit || n + 5 >= System.Platform.numBits then
    throw s!"state-vector capacity exceeded: {n} qubits (--max-qubits {limit}, platform limit {System.Platform.numBits-6})"

/-- The legacy number of a result is its name in a persistent frame.
    Version 2 instead binds a fresh frame on each edge. -/
private def legacyBit (i : Int) : Operand :=
  if i < 0 then .bool (i == -2) else .ref (toString i.toNat)

private def numericGate (op : Op) : Result Action := do
  let call ← op.asCall []
  let args := call.args.map fun a => IR.binary64 (a.head?.map (·.factor) |>.getD 0)
  return .gate call.gate op.wires args op.angles

def prepareLegacy (c : LLVQM.Checked) (bindings : IR.Bindings := []) (maxQubits := 20) :
    Result Plan := do
  let f := (← c.numeric bindings).flow
  checkCapacity f.qubits maxQubits
  let mut blocks := #[]
  for b in f.blocks, id in [:f.blocks.size] do
    let ops ← b.ops.mapM fun op => match op.name with
      | "measure" => pure (Action.measure (toString op.slot) op.wires.head!)
      | "reset" => pure (.reset op.wires.head!)
      | "barrier" => pure (.barrier op.wires)
      | _ => numericGate op
    let term : Terminator :=
      if b.test == -1 then .ret (b.output.map legacyBit)
      else if b.test == -2 then .jump ⟨b.one, []⟩
      else .br (legacyBit b.test) ⟨b.one, []⟩ ⟨b.zero, []⟩
    blocks := blocks.push ({id, ops, term} : BlockF Action)
  return plan blocks [] (f.blocks.size - 1) (some f.qubits) true

-- Bind every gate once using the same exact stage checks and rounding as
-- Checked.numeric. Diagnostics retain the original cyclic graph location.
private def prepareRuntime (p : RuntimeProgram) (bindings : IR.Bindings) (maxQubits : Nat) :
    Result Plan := do
  let classical := p.isClassical
  checkCapacity p.qubits maxQubits
  let env ← p.coefficients.numericEnv p.params bindings
  if (← p.coefficients.stage?).isSome then
    let (flow, location) := p.quantumProjection RuntimeOp.signature
    flow.checkStage (some env) location
  let mut blocks := #[]
  for b in p.blocks do
    let mut ops := #[]
    for inst in b.ops, j in [:b.ops.length] do
      let action ← match inst with
        | .data (.compute out op xs) => pure (Action.compute out op xs)
        | .call out fn xs => pure (.call out fn xs)
        | .data (.measure out q) => pure (.measure out q)
        | .data (.reset q) => pure (.reset q)
        | .data (.barrier qs) => pure (.barrier qs)
        | .data (.gate g qs angles) => do
          let op : Op := ⟨g.name, qs, angles, 0⟩
          let bound ← (op.numeric p.params env).mapError (s!"block {b.id}, instruction {j}: {·}")
          numericGate bound
      ops := ops.push action
    blocks := blocks.push ({b with ops := ops.toList} : BlockF Action)
  return plan blocks p.inputs p.entry (if classical then none else some p.qubits)

def prepare (c : Checked) (bindings : IR.Bindings := []) (maxQubits := 20) : Result Plan :=
  prepareRuntime c.runtime bindings maxQubits

def prepareHost (p : RuntimeProgram) (bindings : IR.Bindings := []) (maxQubits := 20) :
    Result Plan := do
  p.checkWith RuntimeOp.signature
  prepareRuntime p bindings maxQubits

theorem prepare_of_host (c : Checked) (bindings : IR.Bindings) (maxQubits : Nat)
    {plan : Plan} (h : prepareHost c.runtime bindings maxQubits = .ok plan) :
    prepare c bindings maxQubits = .ok plan := by
  unfold prepareHost at h
  cases h' : c.runtime.checkWith RuntimeOp.signature with
  | error e => rw [h'] at h; contradiction
  | ok u => cases u; rw [h'] at h; exact h

end LLVQM.Control
