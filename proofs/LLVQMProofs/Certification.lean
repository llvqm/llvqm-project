-- Adapted from LLVQM (Apache-2.0) for checked blocks, independent of the old syntax.
import LLVQMProofs.Semantics

/-! A Lean proof can discharge pending requirements for exactly the elaborated
    presentation and circuit. A proof of existence remains a separate witness. -/
noncomputable section
namespace LLVQM.IR
open LLVQM.Quantum Matrix

variable {p : Program} {s : String} {R : Type} [CommRing R] [StarRing R]

/-- Equational theory of the coefficient assignments of a program. This adds
    the ambient ring laws and the consequences of all chosen feature imports
    to the explicitly presented equations. -/
def Program.coefficientTheory (p : Program) : Theory where
  law {n} a b := ∀ (S : Type) [CommRing S] [StarRing S] (m : Assignment p S),
    ∀ ρ : Fin n → S, a.eval m.interp ρ = b.eval m.interp ρ

theorem Program.includes_declared {n} {a b : Term n} (law : p.declared.law a b) :
    p.coefficientTheory.law a b := fun _ _ _ m => m.laws law

def Assignment.coefficientModel (m : Assignment p R) : Model p.coefficientTheory R :=
  ⟨m.interp, fun law => law R m⟩

theorem Assignment.coefficient_preserves (m : Assignment p R) :
    CategoryTheory.Limits.PreservesFiniteProducts (evalFunctor m.coefficientModel) :=
  eval_preservesFiniteProducts _


end LLVQM.IR
