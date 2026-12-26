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

/-! Between two entanglers a wire keeps GPi2 pulses only. The rest is one
frame, a Z rotation or a GPi, which moves to the end of the wire. A frame
rotation is written as rz here and becomes two GPi pulses at the end. -/
section
open Merge

def gpi := turnOp "gpi"
def gpi2 := turnOp "gpi2"

def zzTurn (a b : Nat) (t : Turn) : Op := ⟨"zz",[a,b],[t.angle.render],0⟩
def quarter := Turn.pi (1/2)
def turnZ (qs : List Nat) := qs.map (Merge.rz · (Turn.pi 1))

/-- ZZ commutes with rz. GPi turns the angle of ZZ around, which only the
maximal gate can undo with local rotations. -/
def cross (tape : List Entry) (g : Op) (t : Turn) (w : Nat) : Option Step := do
  let (v,d) ← (recent w 1 tape).head?
  guard (v.wires = [w])
  if v.name = "rz" then some ⟨[w],d,[g,v],zero⟩
  else if v.name = "gpi" && t = quarter then some ⟨[w],d,[g] ++ turnZ g.wires ++ [v],pi (-1/2)⟩
  else none

/-- One ZZ of angle s and pulses at angle p around it. Reach the range
0 to π/2 of the native gate with a flip or a half turn. -/
def interaction (a b c : Nat) (s p : Turn) : List Op × Angle :=
  let half := Turn.pi 1
  let (one,opposite) := (gpi2 c p, gpi2 c (p.add half))
  if 0 ≤ s.size then
    if s.size ≤ 1/2 then ([one, zzTurn a b s, one],zero)
    else ([opposite, zzTurn a b (half.sub s), one] ++ turnZ [a,b],pi (1/2))
  else if -1/2 ≤ s.size then ([opposite, zzTurn a b s.neg, opposite],pi 1)
  else ([one, zzTurn a b (half.add s), opposite] ++ turnZ [a,b],pi (-1/2))

/-- Two entanglers on one pair with pulses on one wire between them need a
single entangler. -/
def fuse (tape : List Entry) (a b : Nat) (t : Turn) : Option Step := do
  let near := fun (q : Nat) => (recent q 3 tape).span (·.1.wires = [q])
  let (xs,(v,d) :: _) := near a | none
  let (ys,(_,e) :: _) := near b | none
  guard (d = e && v.name = "zz")
  let s ← Turn.read v
  let (c,between) ← match xs, ys with
    | us, [] => some (a,us)
    | [], us => some (b,us)
    | _, _ => none
  let step := fun (new : List Op) (phase : Angle) => some (Step.mk [a,b] d new phase)
  match between with
  | [] =>
    let total := s.add t
    if total = Turn.pi 1 then step (turnZ [a,b]) (pi (1/2))
    else if total.size ≤ 1/2 then step [zzTurn a b total] zero
    else
      let flip := gpi c (Turn.pi 0)
      step ([flip, zzTurn a b ((Turn.pi 1).sub total), flip] ++ turnZ [a,b]) (pi (1/2))
  | [(u,_)] =>
    guard (s = quarter && t = quarter && u.name = "gpi2")
    step [u,v,u] zero
  | [(u,_),(u₀,_)] =>
    guard (s = quarter && t = quarter && u.name = "gpi2" && u₀.name = "gpi2")
    let α ← Turn.read u₀
    let β ← Turn.read u
    let δ := (β.sub α).wrap.1
    let (new,phase) := interaction a b c δ (α.add quarter)
    step (new ++ [Merge.rz c (δ.sub (Turn.pi 1))]) phase
  | _ => none

def shorten (tape : List Entry) (u : Op) : Option Step :=
  match u.wires with
  | [q] => do
    let a ← Turn.read u
    let before := (recent q 1 tape).head?.filter (·.1.wires = [q])
    let join := do
      let (v,d) ← before
      let b ← Turn.read v
      let step := fun (new : List Op) (phase : Angle) => some (Step.mk [q] d new phase)
      match v.name, u.name with
      | "rz", "rz" => step [Merge.rz q (a.add b)] zero
      | "gpi", "rz" => step [gpi q (b.add a.half)] zero
      | "rz", "gpi" => step [gpi q (a.sub b.half)] zero
      | "gpi", "gpi" => step [Merge.rz q ((a.sub b).add (a.sub b))] zero
      | "rz", "gpi2" => step [gpi2 q (a.sub b), v] zero
      | "gpi", "gpi2" => step [gpi2 q ((b.add b).sub a), v] zero
      | "gpi2", "gpi2" =>
        let δ := (a.sub b).wrap.1
        if δ = Turn.pi 0 then step [gpi q a] (pi (-1/2))
        else if δ = Turn.pi 1 then step [] zero
        else if δ = quarter then step [u, Merge.rz q (Turn.pi (-1/2))] zero
        else if δ = quarter.neg then step [u, Merge.rz q quarter] zero
        else none
      | _, _ => none
    (if u.name = "rz" then reduced q a else none) <|> join
  | [a,b] => do
    let t ← Turn.read u
    cross tape u t a <|> cross tape u t b <|> fuse tape a b t
  | _ => none

/-- Write the frames that reach the end of the run as native pulses. -/
def finish (_ : List Entry) (u : Op) : Option Step := do
  let [q] := u.wires | none
  guard (u.name = "rz")
  let a ← Turn.read u
  return ⟨[],0,[gpi q (Turn.pi 0), gpi q a.half],zero⟩

end

def backend (alternate : Bool) : Backend :=
  { family := .forte, expand := expand alternate, scalar, shorten := some shorten, finish }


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
