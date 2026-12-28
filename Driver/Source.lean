import Driver.Diagnostics

/-! Source is elaborated only after import preflight. Saved IR is never a
Lean command. Keep a source-backed controller alive until its shot is done. -/
namespace LLVQM.CLI
open Lean System

structure Source where
  file : String
  text : String
  mode : String
  body : String
  entry : Option String := none
  entryToken : String := "#llvqm_entry "
  objectFiles : Std.HashMap String String := {}
  objectLines : Std.HashMap String String := {}
  sharedStdin : Bool := false
  selected : Option Point := none
  deriving Inhabited

def Source.control (s : Source) := s.mode.endsWith "2"
def Source.classical (s : Source) := s.mode.startsWith "llc"
def Source.language (s : Source) := (s.mode.take 3).copy
def Source.input (s : Source) :=
  s.body ++ (s.entry.map fun e => "\n" ++ s.entryToken ++ e ++ "\n").getD ""

def Source.read (d : Diagnostics) (file language : String) (entry : Option String := none)
    (inspection := false) : IO Source := do
  let text ← readText file
  let header := (text.splitOn "\n").headD ""
  let first := header.trimAscii.copy
  if language == "lean" then
    let sdk := if inspection then "LLVQM.ClassicalFrontend" else "LLVQM"
    return {file, text, mode := "lean", body := "import " ++ sdk ++ "\n" ++ text, entry}
  unless ["llq 1", "llq 2", "llc 1", "llc 2"].contains first &&
      (language.isEmpty || first.startsWith language) do
    let msg := if inspection then "expected a matching llc 1, llq 1, llc 2 or llq 2 header"
      else s!"expected '{language} 1' (Lean DSL)" ++
        (if file == "-" then s!" (for IR on stdin use --from {language}ir)" else "")
    d.emit {message := msg, code := "llvqm.header", points := #[position file 1 1 1 (header.length+1) text]}
    fail ""
  let mode := first.replace " " ""
  if mode == "llc1" && entry.isSome && !inspection then
    fail "LLC 1 uses the file's #run, --entry is unsupported"
  let sdk := if mode.endsWith "2" then "LLVQM.Control.Frontend"
    else if inspection || mode == "llc1" then "LLVQM.ClassicalFrontend" else "LLVQM"
  let body := "import " ++ sdk ++ "\n" ++ (text.drop (header.length+1)).copy
  return {file, text, mode, body, entry}

def Source.point (s : Source) (line col stop last : Nat) : Point := Id.run do
  if let some term := s.entry then
    let first := (s.body.splitOn "\n").length + 1
    if line >= first then
      let rows := term.splitOn "\n"
      let offset := fun (n k : Nat) =>
        if n-first >= rows.length then (rows.length, (rows.getLast?.getD "").length+1)
        else (n-first+1, if n == first then max 1 (k-s.entryToken.length) else k)
      let (l, c) := offset line col
      let (e, t) := offset stop last
      return position "--entry" l c e t term
  let skip := if s.mode == "lean" then 1 else 0
  return position s.file (max 1 (line-skip)) col (max 1 (stop-skip)) last s.text

private def explain (message : String) : String × String := Id.run do
  if message.contains "llcTerm" && message.toLower.contains "type mismatch" then
    return ("type mismatch: expected a Circuit for #run", "Return a Circuit with a Readout instance.")
  let m := ((message.replace "LLVQM.emitEntry" "#run").replace "emitEntry" "#run").replace "#llvqm_entry" "#run"
  if m.contains "SourceEntry" || m.contains "Readout" then
    return ((m.splitOn "\n\nHint:").headD m, "Select a Circuit with a Readout instance or a measured or coherent entry.")
  if m.contains ". For a FamilyV1 use " then
    return ("expected a Circuit or EntryV1, got a FamilyV1", "Select family.measured request or family.coherent request.")
  if m == "multiple entry points" then return (m, "select one with --entry")
  if m.contains "argument type or count mismatch" then
    return (m, "Match the number and types of the arguments to the function declaration.")
  if m.contains "LLVQM.Control.Source.Scalar" then
    return ((m.splitOn "\n\nHint:").headD m, "Use Bool or Nat for a control parameter or argument.")
  if m.contains "LLVQM.Control.Source.Callable" then
    return ((m.splitOn "\n\nHint:").headD m, "Use a pure host function on Bool or Nat values.")
  if m.contains "#circuit needs" then
    if let [cause, tip] := m.splitOn ". Use " then return (cause, "Use " ++ tip)
  if m.toLower.contains "unknown identifier" || m.toLower.contains "unknown constant" then
    return (m, "Check the spelling, namespace and imports of this name.")
  if m.toLower.contains "type mismatch" then return (m, "Check the argument and return types at this expression.")
  return (m, "")

def parseSite (parts : List String) : Option (Nat × Nat × Nat × Nat × String) := do
  let l :: c :: e :: t :: rest := parts | none
  guard (!rest.isEmpty)
  return (← l.toNat?, ← c.toNat?, ← e.toNat?, ← t.toNat?, (String.intercalate ":" rest).trimAsciiStart.copy)

def Source.issue (s : Source) (msg : String) (atPoint : Point) (level := "error") : Issue := Id.run do
  let mut point := s.selected.getD atPoint
  let mut reason := msg
  if let file :: rest := msg.splitOn ":" then
    if let some (l, c, e, t, text) := parseSite rest then
      if (s.sharedStdin && ["<stdin>", "stdin"].contains file) ||
          (file.startsWith "llvqm-object-" && !s.objectFiles.contains file) then
        return {message := text, code := "llvqm.source", level,
                hint := "Rebuild the imported object with -g to retain its source path."}
      let name := s.objectFiles[file]?.getD file
      point := if ["<stdin>", "stdin", s.file].contains name then s.point l c e t
        else position name l c e t (s.objectLines[file]?.getD "")
      reason := text
  let (message, hint) := explain reason
  return {message, hint, level, points := #[point],
          code := if point.file == "--entry" then "llvqm.entry" else "llvqm.source"}

def Source.messages (s : Source) (d : Diagnostics) (text : String) (warnings := false) : IO Unit := do
  let mut errors := false
  for line in text.splitOn "\n" do
    let .ok data := Json.parse line | continue
    let level := string data "severity"
    if level != "error" && !(warnings && level == "warning" && field data "isSilent" != .bool true) then continue
    let msg := string data "data"
    if errors && msg.startsWith "Aborting evaluation since " then continue
    let pos := field data "pos"
    let stop := (data.getObjVal? "endPos").toOption.getD pos
    let p := s.point (number pos "line" 1) (number pos "column" + 1)
      (number stop "line" 1) (number stop "column" + 1)
    d.emit (s.issue msg p level)
    if level == "error" then errors := true
  if errors then fail ""

def Source.runLean (s : Source) (d : Diagnostics) (cmd : IO.Process.SpawnArgs) (body : String)
    (warnings := false) : IO Unit := do
  let result ← IO.Process.output cmd (some body)
  s.messages d result.stdout warnings
  if result.exitCode != 0 then
    let report := ((result.stderr ++ result.stdout).trimAscii.copy).replace "<stdin>" s.file
    fail (if report.isEmpty then s!"{s.file}: Lean inspection failed" else report)

structure Imports where
  setup : FilePath
  graph : Json
  header : String

def Frontend.preflight (f : Frontend) (s : Source) (dir : FilePath)
    (options : List (String × Json) := []) : IO Imports := do
  let opts := Json.mkObj ([("inputs", .arr #[]), ("roots", toJson f.includes), ("snapshot", toJson (dir / "imports"))] ++ options)
  let plan ← f.runtime.importPlan #["--abi-imports", s.file, opts.compress] s.input f.env
  let graph := field plan "graph"
  let setup := dir / "setup.json"
  IO.FS.writeFile setup (field plan "setup").compress
  return {setup, graph, header := string graph "header"}

/-- A selected control entry may outlive the archive extraction directory.
Keep the ABI-checked Lean and generated C bytes together until linking. -/
structure Linked where
  setup : Json
  graph : Json
  abi : Json
  frozen : Std.HashMap String ByteArray
  symbols : Json := .arr #[]
  body : String := ""
  files : Std.HashMap String String := {}
  lines : Std.HashMap String String := {}
  deriving Inhabited

structure Program where
  ir : Json
  family : Json := .null
  classical : Bool := false
  source : Option Source := none
  details : Json := .null
  sites : Json := .null
  linked : Option Linked := none
  owner : String := ""
  deriving Inhabited

def Program.control (p : Program) := string p.ir "format" == "llvqm.ir/2" || p.source.any (·.control)
def Program.hosted (p : Program) := !(array p.details "hosts").isEmpty

def Program.portable (p : Program) : IO Json := do
  if p.hosted then
    let names ← getAs (α := List String) p.details "hosts"
    fail ("host-only control has no portable output: " ++ String.intercalate ", " names)
  return p.ir

def readData (r : Runtime) (text : String) (classical : Bool) : IO Program := do
  let raw ← parse text
  let ir ← if string raw "format" == "llvqm.ir/2" then r.control text classical
    else r.kernel raw (if classical then "checkClassical" else "check")
  return {ir, classical}

def Frontend.legacy (f : Frontend) (s : Source) (d : Diagnostics) (dir : FilePath)
    (imports : Imports) (prepared : Option String := none) (extra : Env := #[]) : IO Program := do
  let target := dir / "circuit.json"
  let mapFile := dir / "sites.json"
  let familyFile := dir / "family.json"
  let mut env := #[("LLVQM_OUTPUT", some target.toString), ("LLVQM_DEBUG_SOURCE", some s.file),
    ("LLVQM_SOURCE_MAP", some mapFile.toString), ("LLVQM_FAMILY_INFO", some familyFile.toString)] ++ extra
  if s.entry.isSome then env := env.push ("LLVQM_OVERRIDE", some "1")
  let body := prepared.getD (if s.classical then imports.header ++ "\n#llc_file " ++ (repr s.input).pretty ++ "\n"
    else s.input)
  s.runLean d (f.lean #["--stdin", s!"--setup={imports.setup}"] env) body
  require (← target.pathExists) s!"{s.file}: missing #run or #circuit, select a circuit with --entry"
  let p ← readData f.runtime (← IO.FS.readFile target) s.classical
  let sites ← if ← mapFile.pathExists then parse (← IO.FS.readFile mapFile) else pure .null
  let family ← if ← familyFile.pathExists then parse (← IO.FS.readFile familyFile) else pure .null
  return {p with source := some s, sites, family}

end LLVQM.CLI

namespace LLVQM.CLI
open Lean System

/-- The child keeps the actual host functions and its live shot. Only the
published session messages cross this channel. -/
structure Channel where
  input : IO.FS.Handle
  output : IO.FS.Handle
  errors : Task (Except IO.Error String)
  marker : String := ""

def Channel.send (c : Channel) (text : String) : IO Unit := do
  c.input.putStrLn text
  c.input.flush

def Channel.receive (c : Channel) (source : Option (Source × Diagnostics) := none) : IO Json := do
  let mut messages := ""
  repeat
    let line ← c.output.getLine
    if line.isEmpty then break
    if line.startsWith c.marker then
      if let some (s, d) := source then s.messages d messages
      return ← parse (line.dropPrefix c.marker).copy
    messages := messages ++ line
  let text := (messages ++ (← IO.ofExcept c.errors.get)).trimAscii.copy
  let mut reason := (text.dropPrefix "uncaught exception: ").copy
  if let some (s, d) := source then
    s.messages d text
    let mut atPoint := none
    repeat
      let some (l, col, e, t, rest) := parseSite (reason.splitOn ":") | break
      atPoint := some (s.point l col e t)
      reason := rest
    if let some p := atPoint then
      d.emit {s.issue reason p with code := "llvqm.control"}
      fail ""
    fail s!"{s.file}: {if reason.isEmpty then "control frontend stopped without a reply" else reason}"
  fail (if reason.isEmpty then "session stopped without a reply" else reason)

def withChannel {α} (cmd : IO.Process.SpawnArgs) (marker : String)
    (act : Channel → IO α) : IO α := do
  let child ← IO.Process.spawn {cmd with stdin := .piped, stdout := .piped, stderr := .piped}
  let (input, reader) ← child.takeStdin
  let errors ← IO.asTask reader.stderr.readToEnd Task.Priority.dedicated
  try
    let value ← act {input, output := reader.stdout, errors, marker}
    -- No input references are retained across the wait for EOF.
    let tail ← reader.stdout.readToEnd
    let code ← reader.wait
    if code != 0 then fail ((tail ++ (← IO.ofExcept errors.get)).trimAscii.copy)
    return value
  catch e =>
    -- Diagnostics after a nonzero exit already reaped the child. Cleanup
    -- must never replace them with a second wait error.
    try
      if (← reader.tryWait).isNone then
        try reader.kill catch _ => pure ()
        discard reader.wait
    catch _ => pure ()
    throw e

abbrev Consumer (α : Type) := Program → Option Channel → IO α

def Frontend.control {α} (f : Frontend) (s : Source) (d : Diagnostics) (dir : FilePath)
    (imports : Imports) (execute : Bool) (act : Consumer α) (prepared : Option String := none) :
    IO α := do
  let driver := dir / "Control.lean"
  let src := prepared.getD (imports.header ++ s!"\n#control_file {repr s.language} {repr s.input}\n")
  IO.FS.writeFile driver src
  let mut args := #[s!"--setup={imports.setup}"]
  let mut env : Env := #[("LLVQM_CONTROL_BUILD", some "1")]
  if execute then
    env := env.push ("LLVQM_CONTROL_RUN", some "1")
    let suffix := if System.Platform.isOSX then "dylib" else "so"
    let lib := f.runtime.root / "lib" / ("libllvqm_LLVQM." ++ suffix)
    if ← lib.pathExists then args := args.push s!"--load-dynlib={lib}"
  let proc := f.lean (args ++ #["--run", driver.toString]) env
  withChannel proc "llvqm.control/2 " fun channel => do
    let details ← channel.receive (some (s, d))
    let hosted := !(array details "hosts").isEmpty
    let ir ← if hosted then pure (field details "layout")
      else f.runtime.control (field details "ir").compress s.classical
    let p : Program := {ir, classical := s.classical, source := some s, details, sites := field details "sites"}
    act p (if hosted && execute then some channel else none)

end LLVQM.CLI
