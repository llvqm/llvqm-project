import Driver.Compile

/-! Only direct objects offer defaults. Imported declarations remain
available for explicit expressions and ABI checking. -/
namespace LLVQM.CLI
open Lean System

structure Selection where
  mode : String
  file : String
  owner : String
  entry : Option Json := none
  deriving Inhabited

def Selection.output (s : Selection) : String :=
  if s.mode.startsWith "llc" then withSuffix s.owner "llc" else s.owner

def pointFrom (file : String) (row : Json) (source := "") : Point :=
  position file (number row "line") (number row "column")
    (number row "endLine") (number row "endColumn") source

def Selection.point (s : Selection) : Option Point :=
  s.entry.map (fun e => pointFrom s.file (field e "range"))

def chooseEntry (d : Diagnostics) (direct : Array (String × Json))
    (expression : Option String) (others : Array Json := #[]) : IO Selection := do
  if let some text := expression then
    require (!text.trimAscii.isEmpty) "--entry requires a nonempty Lean expression"
    let mut modes := (direct.map (fun (_, i) => string i "dialect")).filter (· != "lean")
    if modes.isEmpty then modes := others.map (string · "dialect")
    let mode := (["llq2", "llc2", "llq1", "llc1"].find? modes.contains).getD "llq1"
    return {mode, file := "--entry", owner := if direct.size == 1 then direct[0]!.1 else "a"}
  let mut choices : Array Selection := #[]
  let mut modules := #[]
  let mut labels := #[]
  for (path, index) in direct do
    let mod := ABI.name (← getAs index "module")
    modules := modules.push mod
    for entry in array index "entries" do
      choices := choices.push {mode := string index "dialect", file := string index "source",
                               owner := path, entry := some entry}
      labels := labels.push s!"{mod} ({string entry "kind"})"
  if choices.isEmpty then
    fail ("missing #run or #circuit in explicit inputs " ++ String.intercalate ", " modules.toList ++
          ". An entryless .oq input requires --entry EXPR")
  if choices.size != 1 then
    d.emit {message := "multiple entry points in explicit inputs: " ++ String.intercalate ", " labels.toList,
            code := "llvqm.entry", points := choices.filterMap Selection.point,
            hint := "Select one with --entry EXPR or supply dependencies via -I or -L/-l."}
    fail ""
  return choices[0]!

private def Build.select (b : Build) (inputs : ABI.Inputs) (expression : Option String)
    (abi : Json) : IO Selection := do
  let objects := array abi "objects"
  ABI.checkDialect objects
  let mut indices : Std.HashMap String Json := {}
  for item in objects do
    let index := field item "index"
    if index == .null then continue
    let key ← getAs (α := ABI.Module) index "module"
    indices := indices.insert (ABI.quoted key) index
  let mut direct := #[]
  for (name, path) in inputs do
    if let some index := indices[name]? then
      let key ← getAs (α := ABI.Module) index "module"
      let id ← OQ.sourceId b.runtime (toJson key)
      let src := (← b.session.sources.get)[key]?
      let source := (src <|> (← b.session.debugFiles.get)[id]?).getD (string index "source")
      direct := direct.push (src.getD path.toString, index.setObjVal! "source" (.str source))
    else
      direct := direct.push (path.toString, Json.mkObj [("module", toJson [name]), ("dialect", .str "llq1")])
  chooseEntry b.diagnostics direct expression indices.values.toArray

def plainObjects (graph : Json) (control := false) : IO (Array Json) := do
  let objects := (array graph "modules").filter (fun row => string row "kind" != "sdk")
  let mut allowed : Std.HashSet ABI.Module := .ofList [["Init"], ["LLVQM"]]
  if control then allowed := allowed.insert ["LLVQM", "Control", "Frontend"]
  for row in objects do
    if string row "kind" != "oq" || field row "plain" != .bool true || field row "index" == .null then
      return #[]
    allowed := allowed.insert (← getAs row "module")
  for row in objects do
    let imports ← getAs (α := Array ABI.Module) row "imports"
    if !imports.all allowed.contains then return #[]
  return objects

private def Build.compiledEntry (b : Build) (f : Frontend) (s : Source) (graph : Json)
    (selected : Selection) : IO (Option (Json × Json)) := do
  let objects ← plainObjects graph true
  if objects.isEmpty then return none
  let files ← objects.mapM fun row => do return (← ABI.parts row)[0]!.2
  let symbol := selected.entry.map (string · "symbol")
  let request := Json.mkObj [("symbol", toJson symbol), ("expression", toJson s.entry),
    ("classical", .bool s.classical), ("files", toJson files)]
  let env := f.env.push ("LLVQM_CONTROL_BUILD", some "1")
  let reply ← b.runtime.invoke #["--select-control"] request.compress env
  if reply.trimAscii == "fallback" then
    b.traceCmd ["qlink", "using Lean frontend for", (symbol <|> s.entry).getD ""]
    return none
  let line :: rest := reply.splitOn "\n" | fail "missing compiled control selection reply"
  require (line.startsWith "llvqm.control/2 ") "invalid compiled control selection reply"
  let info ← parse (line.dropPrefix "llvqm.control/2 ").copy
  let symbols ← if (array info "hosts").isEmpty then pure (.arr #[]) else parse (String.intercalate "\n" rest)
  b.traceCmd ["qlink", "selected compiled entry", symbol.getD (string info "entry")]
  return some (info, symbols)

/-- Check the calls actually lowered, including repetitions of inlined
functions. Do not count a host call removed by an empty static loop. -/
private def hostReferences (info : Json) (target : Option String)
    (controls : Std.HashMap String Json) : IO Json := do
  let entry := string info "entry"
  require (!entry.isEmpty && target.all (· == entry)) "control entry disagrees with the checked .oq index"
  let mut refs : Std.HashMap String (Array Json) := {}
  let mut pending := #[[entry]]
  while !pending.isEmpty do
    let chain := pending.back!
    pending := pending.pop
    let name := chain.head!
    let path := String.intercalate " → " chain.reverse
    require (!chain.tail.contains name && controls.contains name) s!"invalid control reference in .oq: {path}"
    let ctl := controls[name]!
    for host in array ctl "hosts" do
      let label := path ++ " → " ++ string host "label"
      refs := refs.insert label ((refs[label]?.getD #[]).push (host.setObjVal! "path" (.str label)))
    let calls ← getAs (α := Array String) ctl (if (ctl.getObjVal? "expandedCalls").isOk then "expandedCalls" else "calls")
    for callee in calls.reverse do pending := pending.push (callee :: chain)
  let mut ordered := #[]
  for path in ← getAs (α := Array String) info "hosts" do
    let group := refs[path]?.getD #[]
    require (!group.isEmpty) s!"missing indexed host reference for {path}"
    ordered := ordered.push group[0]!
    refs := refs.insert path (group.extract 1)
  require (refs.values.all (·.isEmpty)) "control host references disagree with the checked .oq index"
  return info.setObjVal! "hostReferences" (.arr ordered)

private def Build.freeze (b : Build) (imports : Imports) (abi symbols : Json) (body : String)
    (selected : Selection) (p : Program) : IO Program := do
  let mut files : Std.HashMap String String := {}
  let mut lines : Std.HashMap String String := {}
  let mut controls : Std.HashMap String Json := {}
  for item in array abi "objects" do
    let index := field item "index"
    if index == .null then continue
    let mod ← getAs (α := ABI.Module) index "module"
    let id ← OQ.sourceId b.runtime (toJson mod)
    let file := ((← b.session.sources.get)[mod]? <|> (← b.session.debugFiles.get)[id]?).getD (string index "source")
    for ctl in array index "controls" do
      let name := string ctl "name"
      controls := controls.insert name (ctl.setObjVal! "module" (toJson mod))
      files := files.insert name file
      lines := lines.insert name ((← b.session.sourceLines.get)[id]?.getD "")
  let details ← hostReferences p.details (selected.entry.map (string · "target")) controls
  let mut frozen : Std.HashMap String ByteArray := {}
  if p.hosted then
    for row in array imports.graph "modules" do
      if string row "kind" == "sdk" then continue
      for (_, file) in ← ABI.parts row do frozen := frozen.insert file.toString (← IO.FS.readBinFile file)
  let setup ← parse (← IO.FS.readFile imports.setup)
  return {p with
    details, owner := selected.output,
    linked := some {setup, graph := imports.graph, abi, frozen, symbols, body, files, lines}}

end LLVQM.CLI

namespace LLVQM.CLI
open Lean System

def Build.withObjects {α} (b : Build) (inputs : ABI.Inputs) (expression : Option String)
    (execute : Bool) (act : Consumer α) (available : ABI.Inputs := #[]) : IO α := do
  require (!inputs.isEmpty) "expected at least one input"
  let r := b.runtime
  let f ← r.frontend b.args.includes
  let file := inputs[0]!.2.toString
  let original : Source := {file, text := "llq 1\n", mode := "llq1", body := "import LLVQM\n"}
  b.traceCmd ["specialize", file]
  IO.FS.withTempDir fun work => do
    let options := [("inputs", toJson inputs), ("available", toJson available)]
    let imports ← f.preflight original work options
    let graph := imports.graph
    let abi ← b.session.check graph
    b.record file graph
    let selected ← b.select inputs expression abi
    let initial ← b.session.describe original graph
    let dialect := selected.mode
    let s := {initial with file := selected.file, mode := dialect, entry := expression, selected := selected.point}
    if !s.control then
      let s := if s.classical && selected.entry.isNone then
          {s with body := "", entryToken := "#run "}
        else s
      let body := match selected.entry with
        | some e => imports.header ++ "\n#eval _root_." ++ string e "symbol" ++ " ()\n"
        | none => if s.classical then imports.header ++ "\n#llc_file " ++ (toJson s.input).compress ++ "\n"
          else s.input
      b.saveEntry body
      b.traceCmd ["lean", "--stdin", s!"--setup={imports.setup}"]
      let p ← f.legacy s b.diagnostics work imports (some body)
      let name := selected.entry.map fun e => if (string e "target").isEmpty then string e "symbol" else string e "target"
      let details := Json.mkObj [("entry", toJson name)]
      return ← act {p with owner := selected.output, details} none
    let s := {s with body := imports.header, entryToken := s!"#llvqm_control_entry {repr s.language} "}
    let body := match selected.entry with
      | some e => imports.header ++ "\ndef main : IO Unit := _root_." ++ string e "symbol" ++ " ()\n"
      | none => s.input
    b.saveEntry body
    if !execute then
      if let some (details, symbols) ← b.compiledEntry f s graph selected then
        let hosted := !(array details "hosts").isEmpty
        if !hosted then b.traceCmd ["llvqm-checker", if s.classical then "--llcir2" else "--llqir2"]
        let ir ← if hosted then pure (field details "layout") else
          r.control (field details "ir").compress s.classical
        let p : Program := {ir, classical := s.classical, source := some s, details, sites := field details "sites"}
        return ← act (← b.freeze imports abi symbols body selected p) none
    b.traceCmd ["lean", s!"--setup={imports.setup}", "--run", (work / "Control.lean").toString]
    let consume : Consumer α := fun p c => do
      act (← b.freeze imports abi (.arr #[]) body selected p) c
    f.control s b.diagnostics work imports execute consume (some body)

def withSource {α} (r : Runtime) (d : Diagnostics) (a : Arguments) (src : String)
    (act : Consumer α) : IO α := do
  let original ← Source.read d a.input src (a.value? "--entry")
  let f ← r.frontend a.includes
  IO.FS.withTempDir fun dir => do
    -- A client with control imports needs the complete descriptor graph
    -- and the same verified callbacks for inspection and execution.
    if original.control && a.any ["--entry","-I","-L","-l"] then
      let b ← Build.create r d a
      let name := if a.input == "-" then "Input.oq" else withSuffix (baseName a.input) "oq"
      let obj := dir / name
      let mod ← moduleName name
      let inputs := #[(mod,obj)]
      b.compileUnit f {original with entry := none} (mod,obj) name inputs
      return ← b.withObjects inputs original.entry (a.command == "run" && !a.has "--jit") act
    let imports ← f.preflight original dir
    let session ← ABI.Session.create r a
    discard <| session.check imports.graph original.mode
    let s ← session.describe original imports.graph
    if s.control then f.control s d dir imports (a.command == "run" && !a.has "--jit") act
    else act (← f.legacy s d dir imports) none

def compileToolObject (r : Runtime) (d : Diagnostics) (a : Arguments) (fmt : String) : IO UInt32 := do
  checkOption (extension a.output == "oq") "object output requires -o FILE.oq"
  checkOption (["llq", "llc", "lean"].contains fmt) "object output requires .llq, .llc or .lean input"
  checkOption (!a.any ["--entry", "--bind", "--target", "--consumer"] && a.value "--qasm-version" "3.0" == "3.0")
    ".oq output does not accept --entry, --bind or OpenQASM options"
  if a.input != "-" then checkOption (!(← aliases a.input a.output)) "object output would overwrite an input"
  let b ← Build.create r d a
  let src ← Source.read d a.input fmt
  let f ← r.frontend a.includes
  ensureParent a.output
  let mod ← moduleName a.output (a.value? "--root")
  adjacentTemp a.output fun work => do
    let path := work / baseName a.output
    b.compileUnit f src (mod, path) (baseName a.output) #[(mod, path)]
    IO.FS.rename path a.output
    return 0

end LLVQM.CLI
