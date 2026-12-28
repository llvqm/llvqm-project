import Driver.Temps

/-! Make dependency rules refer to original sources, resolved imports
and archives. Never publish temporary paths from a frozen ABI snapshot. -/
namespace LLVQM.CLI
open Lean System

def Arguments.scan (a : Arguments) := a.any ["-M", "-MM"]
def Arguments.deps (a : Arguments) := a.scan || a.any ["-MD", "-MMD"]

namespace Make

def escape (path : String) (target := false) : IO String := do
  require (!path.isEmpty && !path.toList.any (fun c => "\r\n\u0000=;|".contains c)) s!"invalid Make path: {repr path}"
  let mut result := ""
  let mut slashes := 0
  for c in path.toList do
    if " \t#:".contains c || (target && c == '%') then
      result := result ++ String.ofList (List.replicate (slashes+1) '\\')
    if c == '$' then result := result.push '$'
    result := result.push c
    slashes := if c == '\\' then slashes + 1 else 0
  return result

def targets (a : Arguments) : IO (Array String) := do
  let mut result := #[]
  for (k, v) in a.options do
    if !["-MT", "-MQ"].contains k then continue
    checkOption (!v.trimAscii.isEmpty && !v.contains '\n' && !v.contains '\r')
      "expected a nonempty single-line Make target"
    let value ← if k == "-MT" then pure v else escape v true
    result := result.push value
  return result

def validate (a : Arguments) : IO Unit := do
  checkOption ((["-M", "-MM", "-MD", "-MMD"].filter a.has).length <= 1)
    "combining dependency modes is not allowed"
  if !a.deps then
    checkOption (!a.any ["-MF","-MT","-MQ","-MP"]) "-MF, -MT, -MQ and -MP require -M, -MM, -MD or -MMD"
    return
  checkOption (!a.any ["--check-abi", "--abi-profile"]) "dependency output is incompatible with ABI inspection"
  discard <| targets a
  if a.scan then
    checkOption (a.files.all (fun f => !(sourceLanguage f).isEmpty))
      "-M and -MM require .llq, .llc or .lean inputs, use -I for compiled dependencies"
    checkOption (!a.any ["-S","--entry","--stage","--bind","--max-qubits","--allow-legacy"])
      "-M and -MM scan imports only, use -MD or -MMD while building"
    checkOption (!(a.has "-o" && a.has "-MF")) "choose either -MF or -o for dependency-only output"

def destination (a : Arguments) : Option String := do
  if a.scan then return a.value "-MF" a.output
  if let some name := a.value? "-MF" then return name
  guard (!a.any ["-c", "-S", "-o"] && a.files.size == 1)
  return withSuffix (baseName a.input) "d"

def pathFor (a : Arguments) (output : String) (multi := false) : String :=
  (destination a).getD (if multi then output ++ ".d" else withSuffix output "d")

def validateFiles (files protectedFiles : Array String) : IO Unit := do
  let paths ← protectedFiles.mapM (fun path => futurePath (FilePath.mk path))
  for file in files do
    if file == "-" then continue
    let path ← futurePath file
    let reason := s!"dependency file would overwrite an input or output: {file}"
    require (!(← path.isDir)) reason
    for protectedPath in paths do
      require (path != protectedPath && !(path.toString.startsWith (protectedPath.toString ++ "/")) &&
               !(protectedPath.toString.startsWith (path.toString ++ "/"))) reason
      if ← path.pathExists then require (!(← aliases path protectedPath)) reason
    if let some parent := path.parent then
      if ← parent.pathExists then
        require (← parent.isDir) s!"dependency output directory is a file: {parent}"

def checkOutputs (a : Arguments) (outputs : Array String) (multi := false)
    (extra : Array String := #[]) : IO Unit := do
  if !a.deps then return
  if a.any ["-MT", "-MQ"] then require (outputs.size == 1) "-MT and -MQ require a single dependency rule"
  let companions := if a.debug && !a.has "-c" then outputs.map (· ++ ".debug.json") else #[]
  validateFiles (outputs.map (pathFor a · multi)) (a.files ++ extra ++ outputs ++ companions)

def importedFiles (b : Build) (graph : Json) : IO (Array String) := do
  let a := b.args
  let mut roots := #[]
  for dir in a.includes do roots := roots.push (dir, ← futurePath dir)
  let mut mapped ← b.aliases.get
  for file in a.files do
    if extension file == "oq" then mapped := mapped.insert (← futurePath file).toString file
  let mut result := #[]
  for row in array graph "modules" do
    let kind := string row "kind"
    if kind == "sdk" then continue
    if let .ok files := row.getObjValAs? (Array String) "archives" then
      result := result ++ files
      continue
    let mut file := string row "file"
    let real ← futurePath file
    if let some aliasName := mapped[real.toString]? then
      result := result.push aliasName
      continue
    let mut found := false
    for (directory, root) in roots do
      if let some part := OQ.relative? real root then
        file := if directory.toString == "." then part else (directory / part).toString
        found := true
        break
    if !found && kind == "olean" && a.any ["-MM", "-MMD"] then continue
    result := result.push file
    if kind == "olean" then
      for (ext, _) in (← ABI.parts row).extract 1 do result := result.push (withSuffix file ext)
  return result

structure Rule where
  output : String
  paths : Array String
  deriving Inhabited

def unique (paths : Array String) : Array String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut result := #[]
  for path in paths do
    if !seen.contains path then
      seen := seen.insert path
      result := result.push path
  return result

private def render (a : Arguments) (rules : Array Rule) : IO String := do
  let forced ← targets a
  let mut dummy := #[]
  let mut text := ""
  for row in rules do
    let lhs ← if forced.isEmpty then escape row.output true else pure (String.intercalate " " forced.toList)
    let rhs ← row.paths.mapM (escape ·)
    text := text ++ lhs ++ ": " ++ String.intercalate " " rhs.toList ++ "\n"
    if a.has "-MP" then dummy := dummy ++ row.paths.extract 1
  for name in unique dummy do
    if !rules.any (·.output == name) then text := text ++ (← escape name true) ++ ":\n"
  return text

/-- Stage all dependency files before the transaction and install them last. -/
private partial def stage (b : Build) (rows : List (String × String))
    (publish : IO Unit) : IO Unit := do
  match rows with
  | [] => publish
  | (name, bytes) :: rest =>
    if name == "-" then
      stage b rest publish
      b.traceCmd ["dependencies", name]
      IO.print bytes
    else
      ensureParent name
      adjacentTemp name fun tmp => do
        let file := tmp / "deps"
        IO.FS.writeFile file bytes
        stage b rest publish
        b.traceCmd ["dependencies", name]
        IO.FS.rename file name

def applyRules (b : Build) (rules : Array Rule) (multi : Bool)
    (publish : Array String → IO Unit) : IO Unit := do
  let a := b.args
  if a.any ["-MT", "-MQ"] then require (rules.size == 1) "-MT and -MQ require a single dependency rule"
  let mut groups : Std.HashMap String (Array Rule) := {}
  let mut files := #[]
  let mut all := a.files
  for rule in rules do
    require (rule.output != "-") "dependency generation needs a named output"
    let row := {rule with paths := unique rule.paths}
    all := (all.push row.output) ++ row.paths
    let file := pathFor a row.output multi
    if !groups.contains file then files := files.push file
    else require (destination a).isSome s!"duplicate dependency output {file}"
    groups := groups.insert file ((groups[file]?.getD #[]).push row)
  validateFiles files (unique all)
  let mut rendered := []
  for file in files do rendered := (file, ← render a groups[file]!) :: rendered
  stage b rendered (publish files)

def scan (b : Build) : IO UInt32 := do
  let a := b.args
  if a.has "-###" then
    report (["llvqm", "--make-deps"] ++ a.files.toList ++ ["-MF", a.value "-MF" a.output])
    return 0
  let base := a.value? "--root"
  let modules ← a.files.mapM (moduleName · base)
  let outputs ← a.files.mapM fun file : String => do
    return ((← modulePath file base).withExtension "oq").toString
  let sources ← a.files.mapM fun file => Source.read b.diagnostics file (sourceLanguage file)
  let headers := (sourceHeaders modules sources).compress
  let f ← b.runtime.frontend a.includes
  let result ← try b.runtime.invoke #["--make-deps", (toJson f.includes).compress] headers f.env catch e =>
    if !e.toString.contains "unresolved module:" then throw e
    fail (e.toString ++ "\nPass the imported .llq explicitly, use -I DIR for .oq or .olean modules " ++
          "or -L DIR -lNAME for a library.")
  let rows ← IO.ofExcept (← parse result).getArr?
  let required ← rows.mapM (getAs (α := Array Nat) · "required")
  let order ← sourceOrder sources required
  let mut rules := #[]
  for i in order do
    let paths := #[a.files[i]!] ++ (required[i]!.map fun j => outputs[j]!) ++ (← importedFiles b rows[i]!)
    rules := rules.push {output := outputs[i]!, paths}
  applyRules b rules false fun _ => pure ()
  return 0

end Make

def Build.withDeps (b : Build) (outputs : Array String) (publish : IO Unit)
    (owners : Option (Array String) := none) (multi := false) (extra : Array String := #[]) : IO Unit := do
  let a := b.args
  let install := fun files => do
    b.publish outputs (extra ++ files)
    publish
  if !a.deps then return ← install #[]
  Make.checkOutputs a outputs multi extra
  let mut rows : Std.HashMap String (Array String) := {}
  let mut all := a.files
  for (src, graph) in ← b.graphs.get do
    let files ← Make.importedFiles b graph
    rows := rows.insert src files
    all := all ++ files
  let mut rules := #[]
  for output in outputs, i in [:outputs.size] do
    let paths := if let some names := owners then
        let name := names[i]!
        #[name] ++ (rows[name]?.getD #[])
      else all
    rules := rules.push {output, paths := paths ++ extra}
  Make.applyRules b rules multi install

end LLVQM.CLI
