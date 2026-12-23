import LLVQM
import Lean.Parser.Module

/-! The driver imports the original modules, then passes the source as data.
    Parse one command at a time with Lean's current namespace and open declarations.
    Only run the selected expression once all declarations have been checked. -/
namespace LLVQM.LLC
open Lean Elab Command

private def declarationAllowed (cmd : Syntax) : Bool :=
  if cmd.isOfKind ``Parser.Command.declaration then
    [``Parser.Command.definition, ``Parser.Command.«abbrev», ``Parser.Command.«inductive»,
     ``Parser.Command.«structure», ``Parser.Command.«instance», ``Parser.Command.«theorem»].contains
      cmd[1].getKind
  else
    [``Parser.Command.«open», ``Parser.Command.«namespace», ``Parser.Command.«end»,
     ``Parser.Command.«section», ``Parser.Command.«variable», ``Parser.Command.«deriving»,
     ``Parser.Command.moduleDoc].contains cmd.getKind

private def checkedCommand (cmd : Syntax) : CommandElabM Unit := do
  let before ← getEnv
  elabCommand cmd
  if (← get).messages.hasErrors then return
  let env ← getEnv
  let added := env.constants.foldStage2 (fun ns n _ =>
    if before.contains n then ns else n :: ns) []
  if let .error msg := checkConstants env added then
    throwErrorAt cmd "{msg}"

private def processFile (input : Parser.InputContext) : CommandElabM Unit := do
  let (_, initial, errors) ← Parser.parseHeader input
  if errors.hasErrors then throwError "LLC 1: invalid imports"
  let mut state := initial
  let mut entry : Option Ident := none
  repeat
    let scope ← getScope
    let ctx := { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace,
                 openDecls := scope.openDecls : Parser.ParserModuleContext }
    let (cmd, next, messages) := Parser.parseCommand input ctx state {}
    if messages.hasErrors then
      modify fun s => {s with messages := s.messages ++ messages}
      return
    if cmd.isOfKind ``Parser.Command.eoi then break
    state := next
    if let `(#run $value:term) := cmd then
      if entry.isSome then throwErrorAt cmd "LLC 1: multiple entry points"
      -- Like LLQ's polymorphic #run, infer the entry without an expected
      -- Circuit type. Otherwise LLC alone would accept e.g. #run (pure true).
      let term := mkIdentFrom value (← liftCoreM <| mkFreshUserName `llcTerm)
      let id := mkIdentFrom value (← liftCoreM <| mkFreshUserName `llcEntry)
      withRef cmd do
        checkedCommand (← `(def $term (_ : Unit) := $value))
        unless (← get).messages.hasErrors do
          -- Capture Readout in the same scope. Invoke the thunk only at EOF.
          checkedCommand (← `(def $id (_ : Unit) := LLVQM.LLC.compile ($term ())))
      entry := some (mkIdentFrom cmd ((← getCurrNamespace) ++ id.getId))
    else if declarationAllowed cmd then
      checkedCommand cmd
    else
      throwErrorAt cmd "LLC 1: unsupported command, expected a classical declaration or #run"
    if (← get).messages.hasErrors then return
  let some id := entry | throwError "LLC 1: missing #run"
  elabCommand (← `(#eval LLVQM.saveEntry ($id ())))

elab "#llc_file " source:str : command => do
  let input := Parser.mkInputContext source.getString (← read).fileName
  withReader (fun ctx => { ctx with fileMap := input.fileMap, snap? := none }) do
    try processFile input catch e => logException e

end LLVQM.LLC
