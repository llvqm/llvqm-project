-- Adapted from the LLVQM mathematical kernel (Apache-2.0).
import LLVQM.IR.Angle
import LLVQM.IR.Postfix
namespace LLVQM.IR

structure Equation where
  vars : Nat
  lhs : List String
  rhs : List String
  deriving Repr, DecidableEq

inductive Feature where
  | hadamard | phase | cyclotomic | half
  deriving Repr, DecidableEq, Inhabited

def Feature.name : Feature → String
  | .hadamard => "hadamard"
  | .phase => "phase"
  | .cyclotomic => "cyclotomic"
  | .half => "half"

structure Call where
  gate : Gate
  args : List Angle
  wires : List Nat
  deriving Repr, DecidableEq

structure OutputRegister where
  name : String
  width : Option Nat
  slots : List Nat
  deriving Repr, DecidableEq

def OutputRegister.shape (r : OutputRegister) : String :=
  r.width.elim "bit" (fun n => s!"bit[{n}]")

structure Program where
  theory : Option String := none
  ops : List (String × Nat) := []
  laws : List Equation := []
  imports : List Feature := []
  hTerm : List String := ["h"]
  params : List String := []
  qubits : List String := []
  code : List Call := []
  /-- Wires measured at the end of the circuit, in measurement slot order. -/
  outputs : List Nat := []
  /-- Named registers, or positional readout when absent. -/
  readout : Option (List OutputRegister) := none
  deriving Repr, DecidableEq

def Program.outputRegisters (p : Program) : List OutputRegister := p.readout.toList.flatten.reverse

def Program.publicSlots (p : Program) : List Nat :=
  if p.readout.isNone then List.range p.outputs.length else p.outputRegisters.flatMap (·.slots)

def Program.publicWires (p : Program) : List Nat :=
  if p.readout.isNone then p.outputs else
    let measured := p.outputs.toArray
    p.publicSlots.filterMap (measured[·]?)

def feature? : String → Option Feature
  | "hadamard" => some .hadamard
  | "phase" => some .phase
  | "cyclotomic" => some .cyclotomic
  | "half" => some .half
  | _ => none

def Call.needs (c : Call) : List Feature :=
  let angles : List Feature :=
    if c.args.isEmpty then [] else
      if c.args.any (fun a => a.any (·.symbol == "pi")) then [.phase, .cyclotomic] else [.phase]
  let fixed : List Feature := match c.gate with
    | .h | .ch | .rx | .crx => [.hadamard]
    | .sx => [.hadamard, .cyclotomic]
    | .y | .cy | .s | .sdg | .t | .tdg => [.cyclotomic]
    | .ry | .cry | .u | .u3 | .cu => [.half, .cyclotomic]
    | _ => []
  fixed ++ angles

def Program.needs (p : Program) : List Feature := (p.code.flatMap Call.needs).eraseDups

def Program.assumptions (p : Program) : List Feature :=
  if p.theory.isSome then p.imports else p.needs

def Program.declared (p : Program) : Theory where
  law {n} t u := ∃ e ∈ p.laws, e.vars = n ∧ readTerm p.ops n e.lhs = some t ∧
      readTerm p.ops n e.rhs = some u

theorem Program.declared_sound {p : Program} {n} {a b : Term n} (h : p.declared.law a b) :
    ∃ e ∈ p.laws, e.vars = n ∧ ParsesTerm p.ops n e.lhs a ∧ ParsesTerm p.ops n e.rhs b := by
  obtain ⟨e,he,hn,l,r⟩ := h
  exact ⟨e,he,hn,readTerm_sound l,readTerm_sound r⟩

def Program.coeffH (p : Program) : Term 0 :=
  (readTerm p.ops 0 p.hTerm).getD (.const "h")

instance (p : Program) {n} (a b : Term n) : Decidable (p.declared.law a b) := by
  unfold Program.declared
  dsimp
  infer_instance

def adj {n} (a : Term n) : Term n := .app .adj fun _ => a

def Program.explicitH (p : Program) : Prop :=
  p.declared.law (adj p.coeffH) p.coeffH ∧
  p.declared.law ((1 + 1) * p.coeffH * p.coeffH) 1

instance (p : Program) : Decidable p.explicitH := by unfold Program.explicitH; infer_instance

/-- A checked derivation of the H laws from a self-adjoint root and its inverse. -/
def Program.inverseH (p : Program) : Prop :=
  p.declared.law (adj (Term.const "s" : Term 0)) (.const "s") ∧
  p.declared.law ((Term.const "s" : Term 0) * .const "s") (1 + 1) ∧
  p.declared.law (.const "s" * p.coeffH) 1

instance (p : Program) : Decidable p.inverseH := by unfold Program.inverseH; infer_instance

def Program.provides (p : Program) (r : Feature) : Prop :=
  r ∈ p.assumptions ∨ (r = .hadamard ∧ (p.explicitH ∨ p.inverseH))

instance (p : Program) (r : Feature) : Decidable (p.provides r) := by
  unfold Program.provides Program.explicitH Program.inverseH; infer_instance


end LLVQM.IR
