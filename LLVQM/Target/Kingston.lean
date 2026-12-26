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

/-! A run of one-wire gates becomes rz and sx in turn, with at most one x
at its end. Rotations are changes of frame, so sx and x are the cost. -/
section
open Merge

/-- Pass a rotation or a flip through a CZ. -/
def cross (tape : List Entry) (g : Op) (w other : Nat) : Option Step := do
  let (v,d) ← (recent w 1 tape).head?
  guard (v.wires = [w])
  match v.name with
  | "rz" => some ⟨[w],d,[g,v],zero⟩
  | "x" => some ⟨[w],d,[g, r other 1, v],pi (1/2)⟩
  | _ => none

def shorten (tape : List Entry) (u : Op) : Option Step :=
  match u.wires with
  | [q] =>
    let run := (recent q 2 tape).takeWhile (·.1.wires = [q])
    let flipped (d : Nat) (b : Turn) : Step := ⟨[q],d,[r q 1, sx q, Merge.rz q ((Turn.pi 1).sub b)],pi (1/2)⟩
    match u.name, run.map (·.1.name), run with
    | "rz", names, _ => do
      let a ← Turn.read u
      reduced q a <|> match names, run with
        | "rz" :: _, (v,d) :: _ => do return ⟨[q],d,[Merge.rz q (a.add (← Turn.read v))],zero⟩
        | "x" :: _, (v,d) :: _ => some ⟨[q],d,[Merge.rz q a.neg, v],zero⟩
        | _, _ => none
    | "x", "x" :: _, (_,d) :: _ => some ⟨[q],d,[],zero⟩
    | "x", "sx" :: _, (_,d) :: _ | "sx", "x" :: _, (_,d) :: _ => some (flipped d (Turn.pi 0))
    | "x", ["rz","sx"], [(v,_),(_,d)] => do return flipped d (← Turn.read v)
    | "sx", "sx" :: _, (_,d) :: _ => some ⟨[q],d,[x q],zero⟩
    | "sx", ["rz","sx"], [(v,_),(_,d)] => do
      let b ← Turn.read v
      if b = Turn.pi 1 then some ⟨[q],d,[v],pi (1/2)⟩
      else if b = Turn.pi (1/2) || b = Turn.pi (-1/2) then some ⟨[q],d,[v, sx q, v],pi (1/4)⟩
      else none
    | _, _, _ => none
  | [a,b] =>
    cross tape u a b <|> cross tape u b a <|> do
      let (v,d) ← (recent a 1 tape).head?
      let (_,e) ← (recent b 1 tape).head?
      if d = e && v.name = "cz" then some ⟨[a,b],d,[],zero⟩ else none
  | _ => none

end

def backend (alt : Bool) : Backend :=
  { family := .kingston, expand := expand alt, scalar, shorten := some shorten }

end LLVQM.Target.Kingston
