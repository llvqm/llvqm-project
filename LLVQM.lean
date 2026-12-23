import LLVQM.Classical
import LLVQM.Interference
import LLVQM.Readout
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

universe u

class SourceEntry (α : Type u) where
  lower : α → Config → Result (Checked × Array (List Site))
  familyInfo : α → Option Lean.Json := fun _ => none

instance {α} [Readout α] : SourceEntry (Circuit α) where
  lower c cfg := compileWithSites c cfg
instance {m} : SourceEntry (QJIT.EntryV1 m) where
  lower e cfg := do
    if e.coherent && (cfg.registers.getD []).any (·.width != 0) then
      throw "coherent entries have no public bits. Omit registers or use .measured for readout"
    e.compileWithSites cfg
  familyInfo e := some <| Lean.Json.mkObj [
    ("entry", if e.coherent then "coherent" else "measured"),
    ("status", if e.reference.isSome then "reference-checked" else "unproved")]

instance {sig : QJIT.Signature} : SourceEntry (QJIT.FamilyV1 sig) where
  lower _ _ := .error "expected a Circuit or EntryV1. For a FamilyV1 use family.measured request or family.coherent request"

def emitEntry {α : Type u} [SourceEntry α] (c : α) (config : Config := {}) : IO Unit := do
  let (p, sites) ← IO.ofExcept (SourceEntry.lower c config)
  saveEntry (.ok p)
  if let some dst ← IO.getEnv "LLVQM_FAMILY_INFO" then
    match SourceEntry.familyInfo c with
    | some info => IO.FS.writeFile dst info.compress
    | none =>
      -- A caller can reuse the metadata path for a different output.
      if ← System.FilePath.pathExists dst then IO.FS.removeFile dst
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

open Lean Elab Command in
elab "#circuit " value:term : command =>
  throwErrorAt value "#circuit needs a configuration. Use #run <entry> or #circuit <entry> with <config>"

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
