import LLVQM.Expansion

/-! The driver imports the original modules, then passes the source as data.
    Parse one command at a time with Lean's current namespace and open declarations.
    Only run the selected expression once all declarations have been checked. -/
namespace LLVQM.LLC
open Lean Elab Command

def declarationAllowed (cmd : Syntax) : Bool :=
  if cmd.isOfKind ``Parser.Command.declaration then
    [``Parser.Command.definition, ``Parser.Command.«abbrev», ``Parser.Command.«inductive»,
     ``Parser.Command.«structure», ``Parser.Command.«instance», ``Parser.Command.«theorem»].contains
      cmd[1].getKind
  else
    [``Parser.Command.«open», ``Parser.Command.«namespace», ``Parser.Command.«end»,
     ``Parser.Command.«section», ``Parser.Command.«variable», ``Parser.Command.«deriving»,
     ``Parser.Command.moduleDoc].contains cmd.getKind

def checkedCommand (cmd : Syntax) (control := false) : CommandElabM Unit := do
  let before ← getEnv
  elabCommand cmd
  if (← get).messages.hasErrors then return
  let env ← getEnv
  let added := env.constants.foldStage2 (fun ns n _ =>
    if before.contains n then ns else n :: ns) []
  if let .error msg := checkConstants env added control then
    let reason := if control then msg.replace "LLC 1:" "LLC 2:" else msg
    throwErrorAt cmd "{reason}"

private def processFile (input : Parser.InputContext) (checkOnly := false) : CommandElabM Unit := do
  let (_, initial, errors) ← Parser.parseHeader input
  if errors.hasErrors then throwError "LLC 1: invalid imports"
  let mut state := initial
  let mut entry : Option Ident := none
  let persist := checkOnly && (← Object.emitting)
  while let some (cmd, next) ← Inspection.nextCommand input state do
    state := next
    if let `(#run $value:term) := cmd then
      if entry.isSome && !persist then throwErrorAt cmd "LLC 1: multiple entry points"
      -- Like LLQ's polymorphic #run, infer the entry without an expected
      -- Circuit type. Otherwise LLC alone would accept e.g. #run (pure true).
      let fresh (n : Name) : CommandElabM Ident := do
        if persist then return mkIdentFrom value (`_root_ ++ (← Object.nextName n.toString))
        return mkIdentFrom value (← liftCoreM <| mkFreshUserName n)
      let term ← fresh `llcTerm
      let id ← fresh `llcEntry
      withRef cmd do
        checkedCommand (← `(def $term (_ : Unit) := $value))
        unless (← get).messages.hasErrors do
          -- Capture Readout in the same scope. Invoke the thunk only at EOF.
          checkedCommand (← `(def $id (_ : Unit) := LLVQM.LLC.compile ($term ())))
          if persist then
            Object.deferEntry cmd "#run" (← `(LLVQM.saveEntry ($id ())))
      entry := some (mkIdentFrom cmd ((← getCurrNamespace) ++ id.getId))
    else if declarationAllowed cmd then
      checkedCommand cmd
    else
      throwErrorAt cmd "LLC 1: unsupported command, expected a classical declaration or #run"
    if (← get).messages.hasErrors then return
  if checkOnly || (← get).messages.hasErrors then return
  let some id := entry | throwErrorAt (Inspection.eof input) "LLC 1: missing #run"
  elabCommand (← `(#eval LLVQM.saveEntry ($id ())))

elab "#llc_file " source:str : command =>
  Inspection.withSource source.getString (processFile ·)

elab "#llc_check " source:str : command =>
  Inspection.withSource source.getString (processFile · true)

/-- Rewrite evaluation commands before elaborating a command, including
    the body of a scoped `open ... in` or `set_option ... in`. -/
private partial def inspectionCommand (cmd : Syntax) : CommandElabM (Syntax × Bool) := withRef cmd do
  if cmd.isOfKind ``Parser.Command.«in» then
    unless [``Parser.Command.«open», ``Parser.Command.«set_option»,
        ``Parser.Command.«attribute»].contains cmd[0].getKind do
      throwErrorAt cmd[0] "unsupported local command during source inspection"
    let (body, entry) ← inspectionCommand cmd[2]
    return (cmd.setArg 2 body, entry)
  if cmd.isOfKind ``Parser.Command.eval || cmd.isOfKind ``Parser.Command.evalBang then
    let t : Term := ⟨cmd[1]⟩
    return ((← `(example := $t)).raw, false)
  if let `(run_cmd $body:doSeq) := cmd then
    return ((← `(example : Lean.Elab.Command.CommandElabM Unit := do $body)).raw, false)
  if ["#run", "#circuit"].contains cmd[0].getAtomVal then return (cmd, true)
  if cmd.isOfKind ``Parser.Command.declaration || declarationAllowed cmd ||
      Inspection.grammarCommand cmd || ["#llvqm_entry", "universe", "universes", "export",
        "attribute", "set_option", "#check", "#print"].contains cmd[0].getAtomVal then
    return (cmd, false)
  throwErrorAt cmd "unsupported command during source inspection"

/-- Use the same entry elaborators as object creation. A selection supplied
    on the command line can disambiguate multiple defaults in one file. -/
private def checkQuantum (input : Parser.InputContext) : CommandElabM Unit := do
  unless (← IO.getEnv "LLVQM_OBJECT").isSome do throwError "expected object checking mode"
  let (_, initial, errors) ← Parser.parseHeader input
  if errors.hasErrors then throwError "invalid imports"
  let mut state := initial
  let mut hasEntry := false
  let override := (← IO.getEnv "LLVQM_OVERRIDE").isSome
  while let some (cmd, next) ← Inspection.nextCommand input state do
    state := next
    let (checked, isEntry) ← inspectionCommand cmd
    if isEntry && hasEntry && !override then throwErrorAt cmd "multiple entry points"
    hasEntry := hasEntry || isEntry
    elabCommand checked
    if (← get).messages.hasErrors then return

elab "#llq_check " source:str : command =>
  Inspection.withSource source.getString checkQuantum

end LLVQM.LLC
