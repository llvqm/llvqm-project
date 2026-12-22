import LLVQM.PhaseFamily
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

class SourceEntry (α : Type) where
  lower : α → Config → Result (Checked × Array (List Site))

instance {α} [Readout α] : SourceEntry (Circuit α) := ⟨fun c cfg => compileWithSites c cfg⟩
instance {m} : SourceEntry (QJIT.EntryV1 m) := ⟨fun e cfg => e.compileWithSites cfg⟩

def emitEntry {α} [SourceEntry α] (c : α) (config : Config := {}) : IO Unit := do
  let (p, sites) ← IO.ofExcept (SourceEntry.lower c config)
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

-- Preserve the original term abbreviations without turning pattern
-- variables such as (s, t) into constructor patterns.
namespace LLVQM.GateNames
abbrev h := LLVQM.Gate.h
abbrev x := LLVQM.Gate.x
abbrev y := LLVQM.Gate.y
abbrev z := LLVQM.Gate.z
abbrev s := LLVQM.Gate.s
abbrev t := LLVQM.Gate.t
abbrev sx := LLVQM.Gate.sx
abbrev sdg := LLVQM.Gate.sdg
abbrev tdg := LLVQM.Gate.tdg
end LLVQM.GateNames

export LLVQM.GateNames (h x y z s t sx sdg tdg)
