import LLVQM.Classical
import LLVQM.Control.Interpreter
import LLVQM.Interference
import LLVQM.Readout
import LLVQM.Optimize
import LLVQM.Object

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
private def defaultEntry (call : Term) (kind := "#run") : CommandElabM Unit := do
  if (← IO.getEnv "LLVQM_OBJECT").isSome then
    -- Inspection stops after type checking. Object builds also keep a thunk.
    withoutModifyingEnv <| runTermElabM fun _ => do
      let e ← Term.elabTermEnsuringType call (mkApp (mkConst ``IO) (mkConst ``Unit))
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if ← Term.logUnassignedUsingErrorInfos (← Meta.getMVars e) then throwAbortTerm
      if e.hasFVar then throwErrorAt call "entry point contains free variables"
      -- The FamilyV1 instance exists only to explain a bad runtime selection.
      -- Reject the same mistake here without evaluating the selected value.
      if e.isAppOf ``LLVQM.emitEntry then
        let α ← Meta.whnf e.getAppArgs[0]!
        if α.isAppOf ``LLVQM.QJIT.FamilyV1 then
          throwErrorAt call "expected a Circuit or EntryV1. For a FamilyV1 use family.measured request or family.coherent request"
    if ← LLVQM.Object.emitting then
      LLVQM.Object.deferEntry (← getRef) kind call
  else if (← IO.getEnv "LLVQM_OVERRIDE").isNone then
    elabCommand (← `(#eval $call))

elab "#run " value:term : command => do
  defaultEntry (← `(LLVQM.emitEntry $value))

elab "#circuit " value:term " with " cfg:term : command => do
  defaultEntry (← `(LLVQM.emitEntry $value $cfg)) "#circuit"

open Lean Elab Command in
elab "#circuit " value:term : command =>
  throwErrorAt value "#circuit needs a configuration. Use #run {value} or #circuit {value} with <config>"

open Lean Elab Command in
private def selectedEntry (call : Term) : CommandElabM Unit := do
  if (← IO.getEnv "LLVQM_OBJECT").isSome then defaultEntry call
  else elabCommand (← `(#eval $call))

elab "#llvqm_entry " value:term " with " cfg:term : command => do
  selectedEntry (← `(LLVQM.emitEntry $value $cfg))

elab "#llvqm_entry " value:term : command => do
  selectedEntry (← `(LLVQM.emitEntry $value))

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
