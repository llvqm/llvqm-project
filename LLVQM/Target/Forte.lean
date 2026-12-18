import LLVQM.Target.Native

/-! IonQ Forte. Pulse angles here are exact *radians*. The external
representation divides by 2π once, at the serialization boundary. -/
namespace LLVQM.Target.Forte
open IR Phase Native

def pulse (name : String) (q : Nat) (a : Angle) : Op := ⟨name,[q],[a.render],0⟩
def flip (q : Nat) (k : Rat) := pulse "gpi" q (pi k)
def half (q : Nat) (k : Rat) := pulse "gpi2" q (pi k)
def x (q : Nat) := flip q 0
def h (q : Nat) : List Op := [x q,half q (-1/2)]

def rz (q : Nat) (a : Angle) : List Op :=
  [x q,pulse "gpi" q (OpenQASM.scaleAngle (1/2) a)]

def r (q : Nat) (k : Rat) := rz q (pi k)

def rx (alt : Bool) (q : Nat) (a : Angle) :=
  if alt then h q ++ rz q a ++ h q
  else [half q (-1/2)] ++ rz q a ++ [half q (1/2)]

def ry (q : Nat) (a : Angle) :=
  [half q 0] ++ rz q a ++ [half q 1]

def zz (a b : Nat) : Op := ⟨"zz",[a,b],["pi/2"],0⟩

/-- One quarter turn of ZZ together with local negative Z rotations gives
exp(iπ/4) CZ. The residual is −π/4 for each entangler. -/
def cz (a b : Nat) := [zz a b] ++ r a (-1/2) ++ r b (-1/2)
def cx (a b : Nat) := h b ++ cz a b ++ h b

def expand (alt : Bool) (op : Op) : Result (List Op) := do
  match op.name, op.wires with
  | "id", [_] => return []
  | "x", [q] => return [x q]
  | "y", [q] => return [flip q (1/2)]
  | "z", [q] => return [x q,half q (-1/2),half q (-1/2)]
  | "h", [q] => return h q
  | "sx", [q] => return [half q 0]
  | "s", [q] => return r q (1/2)
  | "sdg", [q] => return r q (-1/2)
  | "t", [q] => return r q (1/4)
  | "tdg", [q] => return r q (-1/4)
  | "p", [q] | "rz", [q] => return rz q (← Exact.parameter op)
  | "rx", [q] => return rx alt q (← Exact.parameter op)
  | "ry", [q] => return ry q (← Exact.parameter op)
  | "cz", [a,b] => return cz a b
  | "cx", [a,b] => return cx a b
  | "swap", [a,b] => return cx a b ++ cx b a ++ cx a b
  | _, _ => throw s!"Forte cannot lower {op.name}"

def scalar (q : Nat) (a : Angle) : Result (List Op) := do
  return match ← units 2 a with
    | 0 => []
    | 1 => [x q,half q 1,half q 1]
    | 2 => [x q,flip q 1]
    | _ => [x q,half q 0,half q 0]

def backend (alternate : Bool) : Backend := ⟨.forte, expand alternate, scalar⟩


structure Tape where
  pulses : List Op
  measurements : List Op
  output : List Int
  deriving Lean.ToJson

def straight (g : Flow) : Bool :=
  !g.blocks.isEmpty && (List.range g.blocks.size).all fun i =>
    let b := g.blocks[i]?.getD ({} : Block)
    if i == 0 then b.test == -1 else b.test == -2 && b.one == i-1 && b.zero == i-1

/-- For a validated DAG with no conditionals the only possible trace
visits all its blocks in descending order. A barrier is a compile-time
fence and cannot permute pulses. -/
def sequence (g : Flow) :=
  (g.blocks.toList.reverse.flatMap Block.ops).filter (fun op => op.name != "barrier")

def outputs (g : Flow) := (g.blocks[0]?.getD ({} : Block)).output

def address (measurements : List Op) (slot : Nat) : Option Nat :=
  (measurements.find? (fun op => op.slot == slot)).bind (·.wires.head?)

def project (measurements : List Op) (r : Int) : Result Int := do
  if r < 0 then return r
  let some q := address measurements r.toNat | throw "missing Forte result address"
  return Int.ofNat q

def terminal (p : Target.Program) : Result Tape := do
  unless straight p.flow do throw "Forte requires straight-line control"
  let ops := sequence p.flow
  let pulses := ops.filter (fun op => op.name != "measure")
  let measures := ops.filter (fun op => op.name == "measure")
  unless pulses ++ measures = ops do throw "Forte requires terminal measurement"
  unless pulses.all (fun op => ["gpi","gpi2","zz"].contains op.name) do
    throw "unsupported Forte pulse"
  unless measures.all (fun op => op.wires.length == 1 && op.wires.all (fun q =>
    q < p.flow.qubits && p.placement.contains q && p.ancilla != some q)) do
    throw "invalid Forte readout"
  unless (measures.map Op.wires).Nodup ∧ (measures.map Op.slot).Nodup do
    throw "repeated Forte readout"
  return ⟨pulses, measures, ← (outputs p.flow).mapM (project measures)⟩

end LLVQM.Target.Forte
