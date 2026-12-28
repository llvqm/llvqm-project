import Driver.Tool
import Driver.QasmRead
import Driver.ControlRead
import Driver.AdaptiveRead
import Driver.QpyRead

/-! A single checked-input path shared by tools, build records and
debugging. Loading a data artifact never makes it a Lean command. -/
namespace LLVQM.CLI
open Lean System

def mergeObject (base extra : Json) : Json :=
  match extra.getObj? with
  | .ok data => updateFields base data.toList
  | .error _ => base

def selectFields (j : Json) (keys : List String) := Json.mkObj (keys.filterMap fun key =>
  (j.getObjVal? key).toOption.map fun v => (key, v))

def withInput {α} (r : Runtime) (d : Diagnostics) (a : Arguments) (fmt : String)
    (consume : Consumer α) : IO α := do
  if fmt == "oq" then
    let inputs ← ABI.objectInputs a.files (a.value? "--root")
    let b ← Build.create r d a
    return ← b.withObjects inputs (a.value? "--entry") (a.command == "run" && !a.has "--jit") consume
  if ["llc", "llq"].contains fmt then return ← withSource r d a fmt consume
  if a.has "--entry" then fail "--entry requires Lean DSL input"
  if fmt == "qpy" || fmt == "qpy-ir2" then
    let control := fmt == "qpy-ir2"
    let bytes ← Qpy.readBytes a.input control
    let ir ← try Qpy.read r bytes control catch e => fail s!"{a.input}: invalid QPY: {e}"
    return ← consume {ir, owner := a.input} none
  if fmt == "qasm-ir2" || fmt == "qir-ir2" then
    let text ← readText a.input
    let kind := (fmt.dropEnd 4).copy
    let ir ← try
        if kind == "qasm" then ControlCells.read r text else Adaptive.read r text
      catch e => fail s!"{a.input}: {kind} control import: {e}"
    return ← consume {ir, owner := a.input} none
  if fmt == "qasm" then
    let raw ← OpenQasm.read (← readText a.input)
    return ← consume {ir := ← r.kernel raw, owner := a.input} none
  if ["qir","ll"].contains fmt then
    let (ir, sites) ← QIR.readIR (← readText a.input) a.input true
    return ← consume {ir := ← r.kernel ir, sites := .arr sites, owner := a.input} none
  if !["llqir", "llcir", "ir", "json"].contains fmt then fail s!"unknown input format '{fmt}'"
  let text ← readText a.input
  discard <| ABI.parseStrict text
  let program ← readData r text (fmt == "llcir" || extension a.input == "llcir")
  consume {program with owner := a.input} none

def checkedProgram (r : Runtime) (d : Diagnostics) (a : Arguments) : IO Program := do
  withInput r d a (← a.source) fun p _ => pure p

def familyInfo (src : Json) : IO Json := do
  let family := field src "family"
  if !(src.getObjVal? "family").isOk && !(src.getObjVal? "familyHash").isOk then return .null
  require (family == selectFields family ["entry","status"] &&
    ["coherent","measured"].contains (string family "entry") &&
    ["unproved","reference-checked"].contains (string family "status")) "inconsistent family reference status"
  return family

def Runtime.checkFamily (r : Runtime) (src : Json) : IO Unit := do
  let family ← familyInfo src
  if family != .null then
    require (string src "familyHash" == (← r.irDigest (.arr #[field src "hash", family])))
      "inconsistent family reference status"

def inputRecord (r : Runtime) (a : Arguments) (p : Program) (allowLayout := false) : IO Json := do
  let ir ← if allowLayout && p.hosted then pure p.ir else p.portable
  let hash ← r.irDigest ir
  let mut args := #[]
  for key in ["--entry","--from","-L","-l","-I"] do
    for v in a.all key do args := args ++ #[key,v]
  let info ← SourceMap.start r p
  let locations := info.locations ir false
  let mut src := Json.mkObj [("name", .str a.input), ("ir", ir), ("hash", .str hash),
    ("arguments", toJson args), ("locations", .arr locations)]
  if p.family != .null then
    let id ← r.irDigest (.arr #[.str hash, p.family])
    src := updateFields src [("family", p.family), ("familyHash", .str id)]
    r.checkFamily src
  return src

end LLVQM.CLI
