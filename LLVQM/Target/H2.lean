import LLVQM.Target.Native

/-! H2 QIR 2.0 subset. Keep the control graph and use one static Result
address per defining measurement. No assignment can kill a live read. -/
namespace LLVQM.Target.H2
open IR Phase Native

def single (name : String) (q : Nat) := Op.mk name [q] [] 0
def cx (a b : Nat) := Op.mk "cx" [a,b] [] 0

def expand (alt : Bool) (op : Op) : Result (List Op) := do
  match op.name, op.wires with
  | "id", [_] => return []
  | "sx", [q] => return [single "h" q, single "s" q, single "h" q]
  | "p", [_] => return [{op with name := "rz"}]
  | "swap", [a,b] =>
    return if alt then [cx b a, cx a b, cx b a] else [cx a b, cx b a, cx a b]
  | _, _ =>
    unless ["x","y","z","h","s","sdg","t","tdg","rx","ry","rz","cx","cz"].contains op.name do
      throw s!"H2 cannot lower {op.name}"
    return [op]

def scalar (q : Nat) (a : Angle) : Result (List Op) := do
  let k ← units 8 a
  if k == 0 then return []
  let t := pi (-(k : Rat)/4)
  let gates := match k % 8 with
    | 0 => []
    | 1 => ["t"]
    | 2 => ["s"]
    | 3 => ["s","t"]
    | 4 => ["z"]
    | 5 => ["sdg","tdg"]
    | 6 => ["sdg"]
    | _ => ["tdg"]
  return ⟨"rz",[q],[t.render],0⟩ :: gates.map (single · q)

def backend (alternate : Bool) : Backend := { family := .h2, expand := expand alternate, scalar }

abbrev Addresses := List Nat

def addresses (g : Flow) : Addresses :=
  g.blocks.toList.reverse.flatMap fun b =>
    b.ops.filterMap fun u => if u.name = "measure" then some u.slot else none

def ref (xs : Addresses) (i : Int) :=
  if i < 0 then i else Int.ofNat (xs.idxOf i.toNat)

def operation (xs : Addresses) (u : Op) :=
  if u.name = "measure" then {u with slot := xs.idxOf u.slot} else u

def region (xs : Addresses) (b : Block) : Block :=
  {b with ops := b.ops.map (operation xs), test := ref xs b.test, output := b.output.map (ref xs)}

def graph (xs : Addresses) (g : Flow) := {g with blocks := g.blocks.map (region xs)}

def covered (xs : Addresses) (b : Block) :=
  b.ops.all (fun u => u.name != "measure" || xs.contains u.slot) &&
  (b.test = -1 || b.test = -2 || (0 ≤ b.test && xs.contains b.test.toNat)) &&
  b.output.all (fun i => i < 0 || xs.contains i.toNat)

structure Image where
  program : Target.Program
  results : Addresses
  major : Nat := 2
  minor : Nat := 0
  deriving Lean.ToJson

def pack (p : Target.Program) : Result Image := do
  p.flow.check
  let xs := addresses p.flow
  unless xs.Nodup ∧ p.flow.blocks.all (covered xs) do throw "invalid H2 result allocation"
  let g := graph xs p.flow
  g.check
  return {program := {p with flow := g}, results := xs}

end LLVQM.Target.H2
