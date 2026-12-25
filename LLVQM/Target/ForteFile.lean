import LLVQM.Target.Forte

/-! The IonQ JSON file. The checker writes the expected text itself, from the
    exact target, and compares it with the text of the file. Only the angles
    are taken from the file. Each one is read as an exact decimal and compared
    with the target angle. No JSON parser is involved. -/
namespace LLVQM.Target.Forte.File
open IR

structure Pulse where
  name : String
  wires : List Nat
  angle : String

private def natural (digits : List Char) : Nat :=
  digits.foldl (fun n c => 10*n + (c.toNat - '0'.toNat)) 0

/-- The exact value of a nonnegative JSON number, as it is written. -/
def value? (text : String) : Option Rat := do
  let (whole, rest) := text.toList.span Char.isDigit
  guard (!whole.isEmpty && (whole.length == 1 || whole.head? != some '0'))
  let (fraction, rest) ← match rest with
    | '.' :: tail =>
      let (digits, rest) := tail.span Char.isDigit
      guard (!digits.isEmpty)
      some (digits, rest)
    | _ => some ([], rest)
  let exponent : Int ← match rest with
    | [] => some 0
    | mark :: tail =>
      guard (mark == 'e' || mark == 'E')
      let (negative, digits) := match tail with
        | '-' :: digits => (true, digits)
        | '+' :: digits => (false, digits)
        | digits => (false, digits)
      guard (!digits.isEmpty && digits.length ≤ 4 && digits.all Char.isDigit)
      some (if negative then -(natural digits : Int) else natural digits)
  return natural (whole ++ fraction) * (10 : Rat) ^ (exponent - fraction.length)

/-- One gate object with the indentation of the writer. -/
def Pulse.render (u : Pulse) : String :=
  let gate := "    {\n      \"gate\": \"" ++ u.name ++ "\",\n"
  match u.wires with
  | [q] => gate ++ s!"      \"target\": {q},\n      \"phase\": {u.angle}\n    }"
  | qs => gate ++ "      \"targets\": [\n        " ++ String.intercalate ",\n        " (qs.map toString) ++
    s!"\n      ],\n      \"angle\": {u.angle}\n    }"

def render (qubits : Nat) (pulses : List Pulse) : String :=
  let body := if pulses.isEmpty then "" else
    "\n" ++ String.intercalate ",\n" (pulses.map Pulse.render) ++ "\n  "
  s!"\{\n  \"qubits\": {qubits},\n  \"gateset\": \"native\",\n  \"circuit\": [{body}]\n}\n"

def piLow : Rat := 314159265358979323846 / 10^20
def piHigh : Rat := 314159265358979323847 / 10^20

/-- Two roundings to binary64 below one turn, plus the enclosure of π for an
    angle with a rational number `r` of radians. -/
def tolerance (r : Rat) : Rat := 1/2^52 + (if r < 0 then -r else r)/2^70

/-- The number of turns of `r + kπ` radians lies between these numbers. -/
def enclosure (r k : Rat) : Rat × Rat :=
  let (a, b) := (r/(2*piLow), r/(2*piHigh))
  if a ≤ b then (a + k/2, b + k/2) else (b + k/2, a + k/2)

/-- Compare both ends, after whole turns are removed from a periodic angle. -/
def near (bounded : Bool) (r k v : Rat) : Bool :=
  let (low, high) := enclosure r k
  let turns : Int := if bounded then 0 else ((low+high)/2 - v + 1/2).floor
  v + turns - low ≤ tolerance r && high - (v + turns) ≤ tolerance r

/-- The largest angle, in turns, of the native gate. -/
def limit (name : String) : Rat := if name = "zz" then 1/4 else 1

def shaped (op : Op) : Bool :=
  match op.name, op.wires with
  | "gpi", [_] | "gpi2", [_] => true
  | "zz", [a,b] => a != b
  | _, _ => false

/-- Match one pulse and the angle written for it. The axis of a GPi pulse has
    period one turn. The angle of ZZ has no period. -/
def pulse (qubits : Nat) (op : Op) (written : String) : Result Pulse := do
  unless shaped op && op.wires.all (· < qubits) do throw s!"invalid Forte operands of {op.name}"
  let [text] := op.angles | throw s!"expected one angle of {op.name}"
  let (r, k) ← coefficients [] (← parseAngle [] text)
  let some v := value? written | throw s!"invalid number '{written}' in the IonQ file"
  unless 0 ≤ v && v ≤ limit op.name do
    throw s!"angle {written} of {op.name} is out of range"
  unless near (op.name == "zz") r k v do
    throw s!"angle {written} of {op.name} differs from the target angle {text}"
  return ⟨op.name, op.wires, written⟩

/-- `angles` lists the numbers in the file, in order. They are untrusted: the
    comparison of the complete text fails if they are not those of the file. -/
def check (p : Target.Program) (angles : List String) (text : String) : Result Tape := do
  unless p.device == "forte" && p.angleUnit == "radian" do throw "expected a Forte target in radians"
  let t ← terminal p
  unless t.pulses.length == angles.length do throw "wrong number of pulses in the IonQ file"
  let pulses ← (t.pulses.zip angles).mapM fun (op,written) => pulse p.flow.qubits op written
  unless render p.flow.qubits pulses == text do
    throw "the IonQ file differs from the text of the exact target"
  return t

end LLVQM.Target.Forte.File
