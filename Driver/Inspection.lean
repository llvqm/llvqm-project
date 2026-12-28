import Driver.ABI

/-! Editing operations use the frontend's restricted commands. No default
entry, host function, or static control argument is evaluated. -/
namespace LLVQM.CLI
open Lean System

def inspectionCommand (s : Source) (expand : Bool) : String :=
  let cmd := if expand then s!"#llvqm_expand {repr s.mode}"
    else if s.control then s!"#control_check {repr s.language}"
    else if s.classical then "#llc_check" else "#llq_check"
  cmd ++ " " ++ (toJson s.input).compress ++ "\n"

private def headerIssue (s : Source) (msg : Json) : Issue :=
  let a := field msg "pos"
  let b := (msg.getObjVal? "endPos").toOption.getD a
  let p := s.point (number a "line") (number a "column"+1) (number b "line") (number b "column"+1)
  {message := "invalid import header, " ++ string msg "data", level := string msg "severity" "error",
   code := "llvqm.import", points := #[p],
   hint := "Use import followed by a module name before the first declaration."}

private def importIssue (s : Source) (header : Json) (message : String) : Issue := Id.run do
  let path := (message.splitOn " → ").getD 1 ""
  let mod := (((path.splitOn "\n").headD "").splitOn ": ").headD ""
  let span := (array header "ranges").find? (fun r => string r "module" == mod)
  return {message, code := "llvqm.import", points := (span.map s.range).toArray,
          hint := "Check the module name and supply its source, -I directory or library."}

private def inspectOne (session : ABI.Session) (f : Frontend) (d : Diagnostics) (a : Arguments) (s : Source)
    (mod : String) (header : Json) (available : Array (String × FilePath))
    (work : FilePath) (output : Option FilePath) : IO String := do
  let expand := a.has "-E"
  let opts := [("output", toJson mod), ("localSources", toJson available)]
  let imports ← try
    let imports ← f.preflight s work opts
    discard <| session.check imports.graph s.mode
    pure imports
  catch e =>
    d.emit (importIssue s header e.toString)
    fail ""
  let mut args := #["--stdin", s!"--setup={imports.setup}"]
  if let some file := output then args := args ++ #["-o", file.toString]
  let mut env : Env := #[("LLVQM_OBJECT", some "1")]
  if a.has "--entry" then env := env.push ("LLVQM_OVERRIDE", some "1")
  let result := work / "expanded"
  if expand then env := env.push ("LLVQM_EXPANSION", some result.toString)
  if a.verbose then report ("lean" :: args.toList ++ ["--json", "-DElab.async=false"])
  s.runLean d (f.lean args env) (string header "header" ++ "\n" ++ inspectionCommand s expand) true
  if !expand then return ""
  let text ← IO.FS.readFile result
  let text := if s.mode == "llq1" then
      "import LLVQM\n" ++ (text.dropPrefix "import LLVQM.ClassicalFrontend\n").copy
    else if s.mode == "lean" then (text.dropWhile (· != '\n') |>.drop 1).copy
    else text
  return s!"-- {s.file}\n{text.trimAsciiEnd}\n"

def inspectSources (r : Runtime) (d : Diagnostics) (a : Arguments) : IO UInt32 := do
  let expand := a.has "-E"
  checkOption (!a.any ["-MD", "-MMD", "-M", "-MM", "-MF", "-MT", "-MQ", "-MP", "-save-temps",
    "--check-abi", "--allow-legacy", "--stage", "--bind", "--max-qubits"] &&
    (!a.has "-o" || expand && a.output == "-"))
    "-E and -fsyntax-only do not produce build, ABI or dependency outputs"
  if a.has "-###" then return 0
  require ((a.files.filter (· == "-")).size <= 1) "stdin can supply only one source"
  let mut modules ← a.files.mapM (moduleName · (a.value? "--root"))
  let mut sources : Array Source := #[]
  let mut failed : Std.HashSet Nat := {}
  for file in a.files, i in [:a.files.size] do
    if extension file == "oq" then
      fail s!"{file}: supply source modules, use -I for compiled imports or --check-abi for objects"
    try
      let s ← Source.read d file (sourceLanguage file) none true
      sources := sources.push s
    catch e =>
      if !e.toString.isEmpty then d.emit {message := e.toString, code := "llvqm.input", points := #[{file}]}
      -- Even a failed source shadows any stale compiled namesake.
      sources := sources.push {file, text := "", mode := "invalid", body := ""}
      failed := failed.insert i
  if let some term := a.value? "--entry" then
    require (!expand && (!failed.isEmpty || sources.any (·.mode == "llq1")))
      "--entry requires -fsyntax-only with LLQ 1 input"
    if sources.size == 1 then sources := sources.modify 0 fun s => {s with entry := some term}
    else
      let header := modules.foldl (fun body mod => body ++ "import " ++ mod ++ "\n")
        "import LLVQM.ClassicalFrontend\n"
      sources := sources.push {file := "--entry", text := "", mode := "llq1", body := header, entry := some term}
      modules := modules.push "_llvqmInspectionEntry"
  let headers ← IO.ofExcept ((← parse (← r.invoke #["--inspection-plan"] (sourceHeaders modules sources).compress)).getArr?)
  let deps ← headers.mapM (getAs (α := Array Nat) · "deps")
  let order ← sourceOrder sources deps (some (d, headers))
  let needed := Std.HashSet.ofArray deps.flatten
  let session ← ABI.Session.create r a false
  let frontend ← r.frontend a.includes
  IO.FS.withTempDir fun tmp => do
    let mut available := #[]
    let mut sections := #[]
    let mut broken := failed
    for i in order do
      if broken.contains i then continue
      let s := sources[i]!
      let header := headers[i]!
      let errors := array header "errors"
      for msg in errors do d.emit (headerIssue s msg)
      if !errors.isEmpty || deps[i]!.any broken.contains then
        broken := broken.insert i
        continue
      let work := tmp / toString i
      IO.FS.createDir work
      let output := if needed.contains i then some (work / "source.olean") else none
      let mod := modules[i]!
      try
        let text ← inspectOne session frontend d a s mod header available work output
        if let some file := output then available := available.push (mod, file)
        if expand then sections := sections.push text
      catch e =>
        if !e.toString.isEmpty then d.emit {message := e.toString, code := "llvqm.source", points := #[{file := s.file}]}
        broken := broken.insert i
    if !broken.isEmpty then return 1
    if expand then IO.print (String.intercalate "\n" sections.toList)
    return 0

end LLVQM.CLI
