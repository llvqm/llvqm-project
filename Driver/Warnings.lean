import Driver.SourceMap
import Driver.Inputs

namespace LLVQM.CLI
open Lean

abbrev WarningPolicy := Std.HashMap String Bool

private def allWarnings := ["unused-measurement","unused-qubit","unused-parameter"]
private def extraWarnings := ["inverse-pair","zero-rotation","redundant-reset","repeated-measurement"]

def Arguments.warningPolicy (a : Arguments) : IO WarningPolicy := do
  let mut groups : WarningPolicy := {}
  let mut overrides : WarningPolicy := {}
  let mut severity : WarningPolicy := {}
  let mut fatal := false
  let names := allWarnings ++ extraWarnings
  for (key, value) in a.options do
    if !key.startsWith "-W" then continue
    let flag := if key == "-W" then value else
      (key.drop 2).copy ++ if value.isEmpty then "" else "=" ++ value
    let enabled := !flag.startsWith "no-"
    let name := (flag.dropPrefix "no-").copy
    if name == "error" then fatal := enabled
    else if name == "all" || name == "extra" then
      for code in (if name == "all" then allWarnings else extraWarnings) do groups := groups.insert code enabled
    else if names.contains name then overrides := overrides.insert name enabled
    else if name.startsWith "error=" && names.contains (name.drop 6).copy then
      let code := (name.drop 6).copy
      severity := severity.insert code enabled
      if enabled then overrides := overrides.insert code true
    else usage s!"unknown warning option -W{flag}, see llvqm -S --help"
  let mut result : WarningPolicy := {}
  for name in names do
    if (overrides[name]? <|> groups[name]?).getD false then result := result.insert name (severity[name]?.getD fatal)
  return result

def warnPrograms (r : Runtime) (d : Diagnostics) (a : Arguments) (programs : Array Program)
    (linked := false) (provided : Option (Array SourceMap) := none) : IO Unit := do
  let policy ← a.warningPolicy
  if policy.isEmpty then return
  let mut errors := 0
  let mut seen : Std.TreeSet Nat := {}
  let stages := a.all "--stage"
  let direct := String.intercalate ", " a.files.toList
  for p in programs, i in [:programs.size] do
    if p.control then
      if toolCommands.contains a.command then usage "circuit warnings require version 1"
      fail "circuit warnings require version 1"
    let pre := linked && i+1 < programs.size
    let mut label := if p.owner.isEmpty || toolCommands.contains a.command then a.input else p.owner
    if !pre && !a.savedInput && !toolCommands.contains a.command && (linked || programs.size == 1) then
      label := direct ++ ((a.value? "--entry").map fun expr => s!" (--entry '{expr}')").getD ""
    if pre && !a.savedInput then label := direct ++ s!" (--stage '{stages[i]!}')"
    let info ← if let some maps := provided then pure maps[i]! else SourceMap.start r p false
    let issues ← r.assist p.ir "warnings" [("priorWires", toJson seen.toList)]
    for issue in ← IO.ofExcept issues.getArr? do
      let code := string issue "code"
      let some fatal := policy[code]? | continue
      if pre && code == "unused-qubit" then continue
      let mut context := Json.mkObj [("input", .str label)]
      let mut points := #[]
      if let .ok (block, index) := issue.getObjValAs? Address "site" then
        context := indexed block index context
        points := (info.known block index).map jsonPoint
      if fatal then errors := errors+1
      let flag := if fatal then "-Werror=" else "-W"
      d.emit {message := s!"{string issue "message"} [{flag}{code}]", code := "-W" ++ code,
              level := if fatal then "error" else "warning", points, context}
    if pre then
      for b in array p.ir "blocks" do
        for op in array b "ops" do
          if string op "name" != "barrier" then
            for q in nums op "wires" do seen := seen.insert q
  if errors == 1 then fail "1 circuit warning treated as an error"
  if errors > 1 then fail s!"{errors} circuit warnings treated as errors"

end LLVQM.CLI
