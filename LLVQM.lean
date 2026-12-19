import LLVQM.QJIT
import LLVQM.Optimize
import Lean.Elab.BuiltinCommand

namespace LLVQM

def saveEntry (value : Result Checked) : IO Unit := do
  let checked ← IO.ofExcept value
  if let some dst ← IO.getEnv "LLVQM_OUTPUT" then
    if ← System.FilePath.pathExists dst then throw (IO.userError "multiple entry points")
    IO.FS.writeFile dst checked.render
  else
    IO.println checked.render

def emitEntry {α} [Readout α] (c : Circuit α) (config : Config := {}) : IO Unit := do
  let (p, sites) ← IO.ofExcept (compileWithSites c config)
  saveEntry (.ok p)
  if let some dst ← IO.getEnv "LLVQM_SOURCE_MAP" then
    IO.FS.writeFile dst (Lean.toJson sites).compress

end LLVQM

export LLVQM (Circuit Qubit Readout qubit reset barrier measure measureAll measureWith applyGate gate cx)

open Lean Elab Command in
elab "#run " value:term : command => do
  if (← IO.getEnv "LLVQM_OVERRIDE").isNone then
    elabCommand (← `(#eval LLVQM.emitEntry $value))

open Lean Elab Command in
elab "#circuit " value:term " with " cfg:term : command => do
  if (← IO.getEnv "LLVQM_OVERRIDE").isNone then
    elabCommand (← `(#eval LLVQM.emitEntry $value $cfg))

syntax "#llvqm_entry " term (" with " term)? : command
macro_rules
  | `(#llvqm_entry $value with $cfg) => `(#eval LLVQM.emitEntry $value $cfg)
  | `(#llvqm_entry $value) => `(#eval LLVQM.emitEntry $value)

export LLVQM.Gate (h x y z s t sx sdg tdg)
