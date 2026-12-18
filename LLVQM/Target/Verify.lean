import LLVQM.Target.Exact

/-! The physical instruction streams are checked by exact re-evaluation of
the emitted operations. Only supported local actions enter a certificate. -/
namespace LLVQM.Target.Exact
open IR Phase

def basis (g : Gate) (a : Angle) : Result Small :=
  match g with
  | .id => .ok ident
  | .x => .ok x
  | .y => .ok (((p (pi (1/2))).prod x).prod (p (pi (-1/2))))
  | .z => .ok z
  | .h => .ok h
  | .s => .ok (p (pi (1/2)))
  | .sdg => .ok (p (pi (-1/2)))
  | .t => .ok (p (pi (1/4)))
  | .tdg => .ok (p (pi (-1/4)))
  | .sx => .ok ((h.prod (p (pi (1/2)))).prod h)
  | .rx => .ok (rx a)
  | .ry => .ok (ry a)
  | .rz => .ok (rz a)
  | .p => .ok (p a)
  | _ => .error s!"unsupported single-wire template {g.name}"

def parameter (op : Op) : Result Angle := do
  let [s] := op.angles | throw "expected one pulse argument"
  parseAngle [] s

def gpi (a : Angle) : Small :=
  ⟨[], wave (OpenQASM.scaleAngle (-1) a), wave a, []⟩

def gpi2 (a : Angle) : Small :=
  (Small.mk one (mul (phase 0 (-1/2)) (wave (OpenQASM.scaleAngle (-1) a)))
    (mul (phase 0 (-1/2)) (wave a)) one).scale halfRoot

def readOne (op : Op) : Result Small := do
  if op.name = "gpi" then return gpi (← parameter op)
  if op.name = "gpi2" then return gpi2 (← parameter op)
  let c ← op.asCall []
  basis c.gate (c.args.headD zero)

inductive Duo where
  | cx | cz | swap | zz (a : Angle)

def Duo.local : Duo → Pair
  | .cx => Pair.cx
  | .cz => Pair.cz
  | .swap => Pair.swap
  | .zz a => Pair.zz a

def duoBasis : Gate → Result Duo
  | .cx => .ok .cx
  | .cz => .ok .cz
  | .swap => .ok .swap
  | g => .error s!"unsupported two-wire template {g.name}"

def readTwo (op : Op) : Result Duo := do
  if op.name = "zz" then return .zz (← parameter op)
  duoBasis (← op.asCall []).gate

def localOne (a : Nat) (op : Op) : Result Small :=
  if op.wires = [a] then readOne op else .error "gate leaves its one-wire support"

def localPair (a b : Nat) (op : Op) : Result Pair := do
  if op.wires = [a] then return Pair.left (← readOne op)
  if op.wires = [b] then return Pair.right (← readOne op)
  if op.wires = [a,b] then return (← readTwo op).local
  if op.wires = [b,a] then return (← readTwo op).local.reverse
  throw "gate leaves its two-wire support"

def evalOne (a : Nat) : List Op → Result Small
  | [] => .ok ident
  | u :: us => do
    let p ← localOne a u
    return (← evalOne a us).prod p

def evalPair (a b : Nat) : List Op → Result Pair
  | [] => .ok (Pair.right ident)
  | u :: us => do
    let p ← localPair a b u
    return (← evalPair a b us).prod p

def verifyCall (n : Nat) (c : Call) (ops : List Op) (offset : Angle) : Result Unit := do
  let invalid := "invalid source operands"
  let mismatch := s!"inexact {c.gate.name} template or phase"
  match c.wires with
  | [a] =>
    unless a < n do throw invalid
    let ideal ← basis c.gate (c.args.headD zero)
    let actual ← evalOne a ops
    unless equal ideal (actual.scale (wave offset)) do throw mismatch
  | [a,b] =>
    unless a < n ∧ b < n ∧ a ≠ b do throw invalid
    let ideal ← duoBasis c.gate
    let actual ← evalPair a b ops
    unless Pair.same ideal.local (actual.scale (wave offset)) do throw mismatch
  | _ => throw "expected a one- or two-wire template"

def verify (n : Nat) (source : Op) (ops : List Op) (offset : Angle) : Result Unit := do
  verifyCall n (← source.asCall []) ops offset

end LLVQM.Target.Exact
