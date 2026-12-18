import LLVQM.Target.Native

/-! Physical IBM circuit layer. The existing Composer target remains public.
These proposals are all independently verified on their actual Op lists. -/
namespace LLVQM.Target.Kingston
open IR Phase Native

def x (q : Nat) := Op.mk "x" [q] [] 0
def sx (q : Nat) := Op.mk "sx" [q] [] 0
def rz (q : Nat) (a : Angle) := Op.mk "rz" [q] [a.render] 0
def r (q : Nat) (k : Rat) := rz q (pi k)
def cz (a b : Nat) := Op.mk "cz" [a,b] [] 0

/-- Both SX phases cancel the phase of the X-Z-X Euler angles. -/
def exactH (q : Nat) : List Op := [sx q, r q (1/2), sx q]

/-- Rz(π/2) SX Rz(π/2) = exp(-iπ/4) H. -/
def h (q : Nat) : List Op := [r q (1/2), sx q, r q (1/2)]
def inv (q : Nat) : List Op := [r q (-1/2), sx q, x q, r q (-1/2)]

def sandwich (alt : Bool) (q : Nat) (us : List Op) :=
  if alt then inv q ++ us ++ h q else exactH q ++ us ++ exactH q

def cx (alt : Bool) (a b : Nat) := sandwich alt b [cz a b]

def expand (alt : Bool) (op : Op) : Result (List Op) := do
  match op.name, op.wires with
  | "id", [_] => return []
  | "x", [_] | "sx", [_] | "rz", [_] | "cz", [_,_] => return [op]
  | "h", [q] => return exactH q
  | "y", [q] => return [r q (-1/2), x q, r q (1/2)]
  | "z", [q] => return sandwich alt q [x q]
  | "s", [q] => return [r q (1/2)]
  | "sdg", [q] => return [r q (-1/2)]
  | "t", [q] => return [r q (1/4)]
  | "tdg", [q] => return [r q (-1/4)]
  | "p", [q] => return [rz q (← Exact.parameter op)]
  | "rx", [q] => return sandwich alt q [rz q (← Exact.parameter op)]
  | "ry", [q] =>
    return [r q (-1/2)] ++ sandwich alt q [rz q (← Exact.parameter op)] ++ [r q (1/2)]
  | "cx", [a,b] => return cx alt a b
  | "swap", [a,b] => return cx alt a b ++ cx alt b a ++ cx alt a b
  | _, _ => throw s!"Kingston cannot lower {op.name}"

def scalar (q : Nat) (a : Angle) : Result (List Op) := do
  let k ← units 4 a
  let positive := inv q ++ exactH q
  let negative := h q ++ exactH q
  return match k with
    | 0 => []
    | 1 => positive
    | 2 => [r q 1, sx q, r q (-1), sx q]
    | 3 => negative ++ [r q 2]
    | 4 => [r q 2]
    | 5 => positive ++ [r q 2]
    | 6 => [r q 1, sx q, r q 1, sx q]
    | _ => negative

def backend (alt : Bool) : Backend := ⟨.kingston, expand alt, scalar⟩

end LLVQM.Target.Kingston
