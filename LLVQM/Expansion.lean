import LLVQM
import Lean.Parser.Module

/-! Source inspection before specialization. Parse with the active Lean grammar,
    preserve ordinary Lean subterms and show the surface rules of the DSL. -/
namespace LLVQM.Inspection
open Lean Elab Command

def eof (input : Parser.InputContext) : Syntax :=
  let pos := input.fileMap.source.rawEndPos
  .atom (.synthetic pos pos true) ""

def nextCommand (input : Parser.InputContext) (state : Parser.ModuleParserState) :
    CommandElabM (Option (Syntax × Parser.ModuleParserState)) := do
  let scope ← getScope
  let ctx := { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace,
               openDecls := scope.openDecls : Parser.ParserModuleContext }
  let (cmd, next, messages) := Parser.parseCommand input ctx state {}
  if messages.hasErrors then
    modify fun s => {s with messages := s.messages ++ messages}
    return none
  if cmd.isOfKind ``Parser.Command.eoi then return none
  return some (cmd, next)

private def slice (source : String) (stx : Syntax) : String :=
  String.Pos.Raw.extract source (stx.getPos?.getD 0) (stx.getTailPos?.getD 0)

/-- Substitute only the comparison nodes of control expressions. Reuse the
    parser's byte offsets for the untouched text, including quoted literals. -/
private partial def controlText (source : String) (stx : Syntax) : String := Id.run do
  let some start := stx.getPos? | return ""
  let some stop := stx.getTailPos? | return ""
  if stx.getNumArgs == 3 && stx[1].isAtom then
    let op := stx[1].getAtomVal
    if ["!=", "≠", "=", ">", "<=", "≤", ">=", "≥"].contains op then
      let a := controlText source stx[0]
      let b := controlText source stx[2]
      return match op with
        | "!=" | "≠" => s!"!({a} == {b})"
        | "=" => s!"{a} == {b}"
        | ">" => s!"{b} < {a}"
        | ">=" | "≥" => s!"!({a} < {b})"
        | _ => s!"!({b} < {a})"
  let mut text := ""
  let mut pos := start
  for child in stx.getArgs do
    if let some p := child.getPos? then
      if let some q := child.getTailPos? then
        if pos ≤ p && q ≤ stop then
          text := text ++ String.Pos.Raw.extract source pos p ++ controlText source child
          pos := q
  return text ++ String.Pos.Raw.extract source pos stop

def grammarCommand (cmd : Syntax) : Bool :=
  [``Parser.Command.«syntax», ``Parser.Command.syntaxAbbrev, ``Parser.Command.syntaxCat,
   ``Parser.Command.«mixfix», ``Parser.Command.«notation», ``Parser.Command.«macro»,
   ``Parser.Command.«macro_rules»].contains cmd.getKind

private def argument (source : String) (value : Syntax) : String :=
  let text := slice source value
  if value.isIdent || value.isOfKind ``Parser.Term.paren then text else s!"({text})"

private partial def innerCommand (cmd : Syntax) : Syntax :=
  if cmd.isOfKind ``Parser.Command.«in» then innerCommand cmd[2] else cmd

/-- Activate scoped syntax without resolving members of ordinary declarations
    that the expansion pass intentionally skips, e.g. `open MyInductive`. -/
private def openSyntax (decl : TSyntax ``Parser.Command.openDecl) : CommandElabM Unit := do
  let activate (id : Ident) (onlyScoped : Bool) (hidden : List Name := []) : CommandElabM Unit := do
    let s ← getScope
    for ns in ResolveName.resolveNamespace (← getEnv) s.currNamespace s.openDecls id.getId do
      unless onlyScoped do
        modifyScope fun scope => { scope with openDecls := .simple ns hidden :: scope.openDecls }
      activateScoped ns
  match decl with
  | `(Parser.Command.openDecl| $nss*) => for ns in nss do activate ns false
  | `(Parser.Command.openDecl| scoped $nss*) => for ns in nss do activate ns true
  | `(Parser.Command.openDecl| $ns hiding $ids*) => activate ns false (ids.map (·.getId)).toList
  | _ => pure ()

private def expansion (input : Parser.InputContext) (mode : String) : CommandElabM Unit := do
  let (_, initial, errors) ← Parser.parseHeader input
  if errors.hasErrors then throwError "invalid imports"
  let mut state := initial
  let source := (← getFileMap).source
  let mut out := String.Pos.Raw.extract source 0 initial.pos
  let mut prev := initial.pos
  while let some (outer, next) ← nextCommand input state do
    state := next
    let cmd := innerCommand outer
    let text := slice source cmd
    let mut rendered := text
    if let `(#run $value:term) := cmd then
      let term := argument source value
      rendered := match mode with
        | "llq1" => s!"LLVQM.emitEntry {term}"
        | "llc1" => s!"LLVQM.LLC.compile {term}"
        | _ => s!"entry {slice source value}"
    else if let `(#circuit $value:term with $cfg:term) := cmd then
      unless mode == "llq1" do throwErrorAt cmd "#circuit is only available in LLQ 1"
      rendered := s!"LLVQM.emitEntry {argument source value} {argument source cfg}"
    else if let `(#circuit $value:term) := cmd then
      throwErrorAt value "#circuit needs a configuration. Use #run {value} or #circuit {value} with <config>"
    else if cmd[0].getAtomVal == "control" && mode.endsWith "2" then
      let body := cmd[7]
      let head := String.Pos.Raw.extract source (cmd[1].getPos?.getD 0) (body.getPos?.getD 0)
      rendered := head ++ controlText source body
    else if let `(open $decl:openDecl) := cmd then
      openSyntax decl
    else if grammarCommand cmd || [``Parser.Command.«namespace», ``Parser.Command.«section»,
        ``Parser.Command.«end»].contains cmd.getKind then
      -- Only syntax and scope affect subsequent parsing. Never elaborate
      -- ordinary terms, select an entry, or execute a top-level command.
      elabCommand outer
    let start := cmd.getPos?.getD prev
    out := out ++ String.Pos.Raw.extract source prev start ++ rendered
    prev := cmd.getTailPos?.getD start
  if (← get).messages.hasErrors then return
  let some file ← IO.getEnv "LLVQM_EXPANSION" | throwError "missing expansion destination"
  IO.FS.writeFile file (out ++ String.Pos.Raw.extract source prev source.rawEndPos)

def withSource (source : String) (act : Parser.InputContext → CommandElabM Unit) :
    CommandElabM Unit := do
  let input := Parser.mkInputContext source (← read).fileName
  withReader (fun ctx => {ctx with fileMap := input.fileMap, snap? := none}) do
    try act input catch e => logException e

elab "#llvqm_expand " mode:str source:str : command =>
  withSource source.getString (expansion · mode.getString)

end LLVQM.Inspection
