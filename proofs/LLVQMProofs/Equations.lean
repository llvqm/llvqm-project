import LLVQM.DSL
import Lean.Elab.Command
import Lean.Meta.Eqns
import Lean.Meta.Constructions.SparseCasesOnEq

/-! Lean realizes equation theorems on first use. Share one copy between the
    source and family proofs so each name has exactly one replay input. -/
run_cmd Lean.Elab.Command.liftTermElabM do
  for n in [``LLVQM.Circuit.bind, ``LLVQM.Compiler.Plan.code, ``LLVQM.Compiler.emit,
            ``LLVQM.Compiler.expand, ``LLVQM.Compiler.number] do
    discard <| Lean.Meta.getEqnsFor? n
  discard <| Lean.Meta.getUnfoldEqnFor? ``LLVQM.Compiler.emit (nonRec := true)
  discard <| Lean.Meta.getSparseCasesOnEq `LLVQM.Readout.restore._sparseCasesOn_1
