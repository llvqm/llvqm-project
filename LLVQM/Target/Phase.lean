import LLVQM.Target
import LLVQM.Placement

/-! Exact phase accounting shared by device backends. A debt a means
the intended matrix is exp(i·a) times the matrix of the selected pulses. -/
namespace LLVQM.Target.Phase
open IR OpenQASM

inductive Family where
  | kingston | forte | h2
  deriving DecidableEq, BEq, Repr

def family : String → Result Family
  | "kingston" => .ok .kingston
  | "forte" => .ok .forte
  | "h2" => .ok .h2
  | name => .error s!"unknown device {name}"

/-- A determinant obstruction. A local gate's determinant on n wires
is raised to 2^(n-1). An entangler's is raised to 2^(n-2).
On Forte the primitive determinants are ±1 and 1, on Kingston the
one-wire roots have order 4, and on H2 they have order 8. -/
def exponent (device : Family) (n : Nat) : Nat :=
  max (n - 1) (match device with | .forte => 1 | .kingston => 2 | .h2 => 3)

/-- Test a necessary condition for a data-only scalar. Never infer that an
extra wire is necessary from the absence of a synthesis or a search timeout. -/
def possible (device : Family) (n : Nat) (r k : Rat) : Bool :=
  let ratio := k * 2 ^ exponent device n
  r == 0 && ratio == (ratio.floor : Rat)

def zero : Angle := Angle.closed 0 0
def pi (k : Rat) : Angle := Angle.closed 0 k

/-- Residual phase of each template in the common exact gate vocabulary.
The native backends check the associated matrix identity before accepting it. -/
def debt (device : Family) (op : Op) : Result Angle := do
  match op.name with
  | "p" =>
    let [a] := op.angles | throw "expected phase angle"
    return scaleAngle (1/2) (← parseAngle [] a)
  | "s" => return if device == .h2 then zero else pi (1/4)
  | "sdg" => return if device == .h2 then zero else pi (-1/4)
  | "t" => return if device == .h2 then zero else pi (1/8)
  | "tdg" => return if device == .h2 then zero else pi (-1/8)
  | "sx" => return if device == .forte then pi (1/4) else zero
  | "h" => return zero
  | "cz" | "cx" => return if device == .forte then pi (-1/4) else zero
  | "swap" => return if device == .forte then pi (-3/4) else zero
  | "id" | "x" | "y" | "z" | "rx" | "ry" | "rz" | "barrier" | "measure" | "reset" =>
    return zero
  | _ => throw s!"unknown phase contribution for {op.name}"

/-- Accumulate exactly before testing for cancellation. -/
def total (device : Family) (ops : List Op) : Result Angle := do
  let pieces ← ops.mapM (debt device)
  return pieces.foldr addAngle zero

def obstructed (device : Family) (n : Nat) (a : Angle) : Result Bool := do
  let (r,k) ← coefficients [] a
  return !(possible device n r k)

structure Allocation where
  wire : Option Nat
  reason : String
  deriving Repr, Lean.ToJson

/-- Stop at the first unoccupied address. The remaining capacity is a
counter, so even a sparse, very large address space needs no range list. -/
def firstFree (labels : List Nat) (start : Nat) : Nat → Option Nat
  | 0 => none
  | remaining + 1 =>
    if labels.contains start then firstFree labels (start + 1) remaining else some start

def free (labels : List Nat) (capacity : Nat) := firstFree labels 0 capacity

def reserve (labels : List Nat) (capacity : Nat) (initialZero restored : Bool)
    (reason : String) : Result Allocation := do
  unless initialZero do throw "phase correction requires known zero initialization"
  unless restored do throw "phase correction has no zero-restoration proof"
  let some q := free labels capacity | throw "no spare wire for required phase correction"
  return ⟨some q, reason⟩

/-- The baseline uses a wire only for a determinant obstruction. The second
proposal is legal only for a nonzero debt with no such obstruction. Neither
decision depends on the success or resource limits of a synthesizer. -/
def allocate (device : Family) (labels : List Nat) (capacity : Nat) (initialZero restored : Bool)
    (amounts : List Angle) (spare : Bool := false) : Result Allocation := do
  let needs ← amounts.mapM (obstructed device labels.length)
  if needs.contains true then
    if spare then throw "phase wire already required by determinant"
    reserve labels capacity initialZero restored "determinant excludes a data-only phase correction"
  else if spare then
    unless amounts.any (fun a => decide (a ≠ zero)) do throw "no phase debt for optional wire"
    reserve labels capacity initialZero restored "optional phase wire for cost comparison"
  else
    return ⟨none, "data-only phase"⟩

/-- Separate coherent runs. The auxiliary wire is clean at every measurement,
reset, block transfer and barrier. -/
def fence (op : Op) : Bool := ["measure","reset","barrier"].contains op.name

def amounts (device : Family) (c : Flow) : Result (List Angle) := do
  let runs := c.blocks.toList.flatMap fun b => (b.ops.splitOnP fence).filter (!·.isEmpty)
  runs.mapM (total device)

/-- Angles on these pulses are exact *radian* expressions. The Forte adapter
converts the axes to turns once at the external file boundary. -/
inductive Pulse where
  | gpi (phase : Angle)
  | rz (angle : Angle)

def Pulse.arg : Pulse → Angle
  | .gpi a | .rz a => a

def Pulse.name : Pulse → String
  | .gpi _ => "gpi"
  | .rz _ => "rz"

def Pulse.emit (q : Nat) (pulse : Pulse) : Result Op := do
  let text := pulse.arg.render
  unless (← parseAngle [] text) = pulse.arg do throw "phase pulse serialization mismatch"
  return ⟨pulse.name,[q],[text],0⟩

/-- A zero debt needs no pulse. Builds of v0.1.1 emitted one anyway, which
`explicit` reproduces. -/
def pulses (device : Family) (a : Angle) (explicit : Bool := false) : List Pulse :=
  if a = zero ∧ explicit = false then [] else
  match device with
  | .forte => [.gpi zero, .gpi (scaleAngle (-1) a)]
  | .kingston | .h2 => [.rz (scaleAngle (-2) a)]

def correction (device : Family) (q : Nat) (a : Angle) (explicit : Bool := false) : Result (List Op) :=
  (pulses device a explicit).mapM (Pulse.emit q)

/-- Preview the allocation on the same expanded instructions as the emitter.
A possible data-only correction is not a promise that synthesis will succeed.
`merged` gives the residuals after merging pulses, which can leave a debt that
the separate templates do not have. It only suggests a plan with that wire. -/
def preview (p : Checked) (bindings : Bindings) (name : String) (capacity : Nat)
    (initialZero : Bool) (layout : Option (List Nat))
    (merged : Family → Flow → List Angle := fun _ _ => []) : Result Lean.Json := do
  let device ← family name
  let labels := layout.getD (List.range p.flow.qubits)
  Placement.check p.flow labels capacity none
  let source ← OpenQASM.kingston p bindings false
  let debts ← amounts device source.flow
  let plan ← allocate device labels capacity initialZero true debts
  let optional := fun debts => (allocate device labels capacity initialZero true debts true).isOk
  let witnesses ← debts.mapM (obstructed device labels.length)
  let corrections ← match plan.wire with
    | none => pure []
    | some q => debts.mapM (correction device q)
  return Lean.Json.mkObj [("allocation", Lean.toJson plan), ("residuals", Lean.toJson (debts.map Angle.render)),
    ("optionalWire", Lean.toJson (optional debts)),
    ("mergedWire", Lean.toJson (debts.all (fun a => decide (a = zero)) && optional (merged device source.flow))),
    ("requiresAuxiliary", Lean.toJson witnesses), ("corrections", Lean.toJson corrections)]

end LLVQM.Target.Phase
