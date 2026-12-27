import LLVQM.Flow

/-! Data shared by LLQIR 2 and its classical subset. A value name belongs
to one block, even when a back edge enters the same block again. -/
namespace LLVQM.Control

def format := "llvqm.ir/2"

inductive Ty where
  | bool | nat
  deriving Repr, DecidableEq

instance : ToString Ty where
  toString
    | .bool => "Bool"
    | .nat => "Nat"

structure Param where
  name : String
  type : Ty
  deriving Repr, DecidableEq

inductive Operand where
  | ref (name : String)
  | bool (value : Bool)
  | nat (value : Nat)
  deriving Repr, DecidableEq

inductive Prim where
  | not | and | or | xor
  | add | sub | mul | lt
  | eq | select
  deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

/-- The result type is determined by the operation and its operands. -/
def Prim.infer : Prim → List Ty → Option Ty
  | .not, [.bool] => some .bool
  | .and, [.bool, .bool] | .or, [.bool, .bool] | .xor, [.bool, .bool] => some .bool
  | .add, [.nat, .nat] | .sub, [.nat, .nat] | .mul, [.nat, .nat] => some .nat
  | .lt, [.nat, .nat] => some .bool
  | .eq, [a, b] => if a == b then some .bool else none
  | .select, [.bool, a, b] => if a == b then some a else none
  | _, _ => none

inductive Instruction where
  | compute (out : String) (op : Prim) (args : List Operand)
  | gate (name : Gate) (wires : List Nat) (angles : List String)
  | measure (out : String) (wire : Nat)
  | reset (wire : Nat)
  | barrier (wires : List Nat)
  deriving Repr, DecidableEq

structure Edge where
  target : Nat
  args : List Operand := []
  deriving Repr, DecidableEq

inductive Terminator where
  | jump (edge : Edge)
  | br (cond : Operand) (one zero : Edge)
  | ret (bits : List Operand)
  | fail (message : String)
  deriving Repr, DecidableEq

def Terminator.edges : Terminator → List Edge
  | .jump e => [e]
  | .br _ a b => [a, b]
  | .ret _ | .fail _ => []

structure BlockF (ι : Type) where
  id : Nat
  params : List Param := []
  ops : List ι := []
  term : Terminator
  deriving Repr, DecidableEq

abbrev Block := BlockF Instruction

/-- Block IDs are labels, independent of storage order. The initial
    arguments are supplied by the named ports in their declared order. -/
structure ProgramF (ι : Type) where
  inputs : List Param := []
  qubits : Nat := 0
  params : List String := []
  coefficients : Coefficients := {}
  registers : List Register := []
  entry : Nat
  blocks : Array (BlockF ι)
  deriving Repr, DecidableEq

abbrev Program := ProgramF Instruction

def ProgramF.width (p : ProgramF ι) := (p.registers.map Register.width).sum

def Program.isClassical (p : Program) : Bool :=
  p.qubits == 0 && p.params.isEmpty && p.coefficients == ({} : Coefficients) &&
    p.blocks.all fun b => b.ops.all fun op => op matches .compute ..

end LLVQM.Control
