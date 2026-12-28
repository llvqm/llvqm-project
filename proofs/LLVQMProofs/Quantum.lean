-- Adapted from LLVQM (Apache-2.0) for checked blocks, independent of the old syntax.
import LLVQM.Flow
import LLVQMProofs.Quantum.Bell

/-! Exact, noncomputable denotation of LLVQM programs. A program starts at
|0…0⟩, forks at measurements, and returns a distribution on classical lists.
Visible measurement outcomes are retained even when later bits overwrite them. -/
noncomputable section
namespace LLVQM.Quantum

open scoped Real
open Gates

/-- Interpret the stored binary64 parameter as a dyadic real. Program
validation rules out infinities and NaNs. Symbolic angles use `gate` directly. -/
def angle (x : Float) : ℝ :=
  match x.toModel.unpack with
  | .finite sign mantissa exponent _ =>
    let value := (mantissa : ℝ) * (2 : ℝ) ^ exponent
    if sign = .negative then -value else value
  | _ => 0

/-- Gate denotation with exact real parameters. The last wire is the target
of a controlled single-qubit gate. Arity is checked by Flow.check. -/
def gate (n : ℕ) (g : Gate) (args : List ℝ) (qs : List ℕ) : Unitary (Basis n) :=
  let θ := args[0]?.getD 0
  let φ := args[1]?.getD 0
  let lam := args[2]?.getD 0
  let target := qs.getLast?.getD 0
  let lift := onWire n qs.dropLast target
  match g with
  | .id => 1
  | .x | .cx | .ccx => lift x
  | .y | .cy => lift (phase (π/2) * x * phase (-π/2))
  | .z | .cz => lift (phase π)
  | .h | .ch => lift hadamard
  | .s => lift (phase (π/2))
  | .sdg => lift (phase (-π/2))
  | .t => lift (phase (π/4))
  | .tdg => lift (phase (-π/4))
  | .sx => lift (hadamard * phase (π/2) * hadamard)
  | .rx | .crx => lift (rx θ)
  | .ry | .cry => lift (ry θ)
  | .rz | .crz => lift (rz θ)
  | .p | .cp => lift (phase θ)
  | .u => lift (u θ φ lam)
  | .u3 => lift (globalPhase (-(θ + φ + lam)/2) * u θ φ lam)
  | .cu => lift (globalPhase (args[3]?.getD 0) * u θ φ lam)
  | .gphase => globalPhase θ
  | .swap | .cswap => Gates.swap n qs.dropLast.dropLast (qs.dropLast.getLast?.getD 0) target

end LLVQM.Quantum

-- Realize shared equations here so downstream modules import a single declaration.
run_cmd Lean.Elab.Command.liftTermElabM do
  for n in [``LLVQM.Quantum.gate, ``LLVQM.Quantum.Gates.globalPhase, ``LLVQM.Quantum.Gates.phase,
            ``LLVQM.Quantum.Gates.phases, ``LLVQM.Quantum.Gates.ry, ``LLVQM.Quantum.Gates.rz,
            ``LLVQM.Gate.arity, ``LLVQM.Op.asCall, ``LLVQM.IR.Angle.closed] do
    discard <| Lean.Meta.getEqnsFor? n
  discard <| Lean.Meta.getSparseCasesOnEq `LLVQM.Gate.arity._sparseCasesOn_1
