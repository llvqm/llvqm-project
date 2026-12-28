import Driver.Selection

/-! Link inputs are compiled under their original module names in a private
directory. Keep independent entries separate from the ordered link stages. -/
namespace LLVQM.CLI
open Lean System

def Arguments.savedInput (a : Arguments) := a.files.any fun s => ["llqir", "llcir"].contains (extension s)

def Arguments.savedFiles (a : Arguments) (stages : Array String := #[]) : IO (Array String) := do
  let ext := extension ((a.files.find? fun f => ["llqir", "llcir"].contains (extension f)).getD a.input)
  require (a.files.size == 1) s!"a .{ext} must be the only input"
  if !stages.isEmpty then
    require (ext == "llqir") "--stage prefixes require .llqir inputs or source modules"
    require (stages.all fun s => extension s == "llqir")
      "with a saved .llqir main program each --stage must be a saved .llqir file"
  require (!a.any ["--entry", "-I", "--root", "--allow-legacy"])
    s!".{ext} input does not accept --entry, -I, --root or --allow-legacy"
  return stages.push a.input

def Arguments.leanFiles (a : Arguments) : IO (Array String × ABI.Inputs) := do
  let sources := a.files.filter fun path => !(sourceLanguage path).isEmpty
  let objects := a.files.filter fun path => extension path == "oq"
  require (a.files.size == sources.size + objects.size && !a.files.isEmpty)
    "expected .llq or .oq inputs, .llc or .lean"
  if let some expr := a.value? "--entry" then
    require (!expr.trimAscii.isEmpty) "--entry requires a nonempty Lean expression"
  let root := a.value? "--root"
  require (root.isNone || !objects.isEmpty || sources.size >= 2)
    "--root requires .oq inputs or multiple .llq files"
  let mut seen : Std.HashMap String String := {}
  for (mod, file) in ← ABI.objectInputs a.files root do
    if let some first := seen[mod]? then fail s!"duplicate input module {mod}: {first} and {file}"
    seen := seen.insert mod file.toString
  return (sources, ← ABI.objectInputs objects root)

def Build.sourceObjects (b : Build) (sources : Array String) (dir : FilePath) : IO ABI.Inputs := do
  let root := b.args.value? "--root"
  sources.mapM fun path : String => do
    let relative := (← modulePath path root).withExtension "oq"
    return (← moduleName path root, dir / relative)

def Build.previewOwners (b : Build) (emit : Bool) : IO (Array String × Bool) := do
  let a := b.args
  let entry := a.value? "--entry"
  let mut control := false
  if a.savedInput then
    for file in ← a.savedFiles (if emit then #[] else a.all "--stage") do report ["kernel", "check", file]
    if ← (FilePath.mk a.input).pathExists then
      control := string (← parse (← readText a.input)) "format" == "llvqm.ir/2"
    return (a.files, control)
  let (sources, objects) ← a.leanFiles
  if !objects.isEmpty then report ("check-abi" :: objects.toList.map (·.2.toString))
  if !sources.isEmpty then
    let targets ← b.sourceObjects sources "<tmp>"
    let order ← if sources.size == 1 then pure #[0] else do
      pure (← planSources b.runtime (← readSources b.diagnostics sources) targets).1
    previewModules b sources targets order false
  let mut unknown := #[]
  let mut direct := #[]
  for path in a.files do
    let file := FilePath.mk path
    let ext := extension path
    if ← file.pathExists then
      if ext == "oq" then
        let data ← IO.FS.readBinFile file
        if (OQ.findMagic? data).isSome then
          let obj ← OQ.readBytes b.runtime data
          control := control || (string obj.index "dialect").endsWith "2"
          direct := direct.push (path, obj.index)
          continue
      if ["llc", "llq"].contains ext then
        let line ← IO.FS.withFile file .read fun f => f.getLine
        control := control || ["llc 2", "llq 2"].contains line.trimAscii.copy
    unknown := unknown.push path
    let mode := if ext == "llc" then "llc1" else if ext == "lean" then "lean" else "llq1"
    direct := direct.push (path, Json.mkObj [("dialect", .str mode), ("module", toJson [path])])
  let conditional := emit && sources.size == a.files.size && sources.size > 1 && entry.isNone
  if !conditional then
    let stages := if emit then #[] else a.all "--stage"
    if !control && !stages.isEmpty && entry.isSome then
      report (["qlink", "shared Lean import if eligible"] ++ stages.toList ++ entry.toList)
    for name in stages.push (entry.getD "<default entry>") do
      report ["specialize", name]
      if control then report ["llvqm", "--select-control", "or", "lean", "--run", "<tmp>/Control.lean"]
      else report ["lean", "--stdin", "--setup=<tmp>/setup.json"]
  if !emit then return (#[], control)
  if entry.isNone && !unknown.isEmpty && !direct.any (fun (_, i) => !(array i "entries").isEmpty) then
    return (unknown, control)
  return (#[(← chooseEntry b.diagnostics direct entry).output], control)

private def Build.generate (b : Build) (dir : FilePath) (files : Array String) (inputs : ABI.Inputs)
    (staged : Bool) : IO (ABI.Inputs × Array Nat) := do
  if files.isEmpty then return (#[], #[])
  let r := b.runtime
  let modules ← b.sourceObjects files dir
  let sources ← readSources b.diagnostics files
  let f ← r.frontend b.args.includes
  let (order, required) ← planSources r sources modules (some f) inputs
  let mut modes : Std.HashMap String String := {}
  if staged then
    for (name, path) in inputs do modes := modes.insert name (← OQ.dialect r path)
  for i in order do
    let src := sources[i]!
    let (mod, path) := modules[i]!
    require (!(← path.pathExists)) s!"duplicate input module {mod}"
    let relative := (OQ.relative? path dir).get!
    let other := if src.mode == "llq1" then "llq2" else if src.mode == "llq2" then "llq1" else ""
    let implicitInputs := if required.contains i then #[] else
      inputs.filter fun (name, _) => !staged || other.isEmpty || modes[name]? != some other
    b.compileUnit f src (mod, path) relative (modules ++ inputs) implicitInputs
    if b.args.has "-save-temps" then b.save ("objects/" ++ relative) (← IO.FS.readBinFile path)
  return (modules, order)

/-- A coherent LLQ 1 prefix can feed an LLQ 2 entry, but the two dialects
may not share a Lean environment. Classify only direct modules, then check
the complete ABI of each selected group in `withObjects`. -/
private def stageGroups (r : Runtime) (inputs : ABI.Inputs) (stages : Array String) :
    IO (Array ABI.Inputs) := do
  let common := Array.replicate (stages.size+1) inputs
  if stages.isEmpty || inputs.size < 2 then return common
  let mut legacy := #[]
  let mut main := #[]
  let mut controls : Std.HashSet String := {}
  let mut defs : Std.HashSet String := {}
  for pair in inputs do
    let data ← IO.FS.readBinFile pair.2
    let idx ← if (OQ.findMagic? data).isSome then do pure (← OQ.readBytes r data).index else pure .null
    match string idx "dialect" "llq1" with
    | "llq1" =>
      legacy := legacy.push pair
      for decl in array idx "declarations" do defs := defs.insert (string decl "name")
    | "llq2" =>
      main := main.push pair
      for decl in array idx "controls" do controls := controls.insert (string decl "name")
    | "lean" => legacy := legacy.push pair; main := main.push pair
    | _ => return common
  if legacy.size == inputs.size || main.size == inputs.size then return common
  let mut groups := #[]
  let mut selected := false
  for expr in stages do
    let head := (expr.toList.dropWhile fun c => "( \t\n".contains c).takeWhile fun c => !") \t\n".contains c
    let target := ((String.ofList head).dropPrefix "_root_.").copy
    require (!(controls.contains target && defs.contains target)) s!"ambiguous stage '{target}' in LLQ 1 and LLQ 2"
    if controls.contains target then groups := groups.push main
    else
      groups := groups.push legacy
      selected := true
  require selected "a mixed link must select an LLQ 1 stage before the LLQ 2 entry"
  return groups.push main

private def simpleEntry (name : String) : Bool :=
  (name.splitOn ".").all fun part =>
    !part.isEmpty && part.front.isAlpha && part.toList.all (fun c => c.isAlphanum || c == '_')

/-- Batch named LLQ 1 circuits only if the checked import graph has no
initializers or ordinary module dependencies. A failed batch is never
retried. Its first incomplete output identifies the failing expression. -/
def Build.sharedEntries (b : Build) (inputs : ABI.Inputs) (names : Array String) :
    IO (Option (Array Program)) := do
  if !names.all simpleEntry then return none
  let f ← b.runtime.frontend b.args.includes
  let file := inputs[0]!.2.toString
  let original : Source := {file, text := "llq 1\n", mode := "llq1", body := "import LLVQM\n"}
  IO.FS.withTempDir fun dir => do
    let imports ← f.preflight original dir [("inputs", toJson inputs)]
    if (← plainObjects imports.graph).isEmpty then return none
    let abi ← b.session.check imports.graph
    let objects := array abi "objects"
    let mut circuits : Std.HashSet String := {}
    for item in objects do
      let index := field item "index"
      if string index "dialect" != "llq1" then continue
      for decl in array index "declarations" do
        if (string decl "type").startsWith "LLVQM.Circuit " then circuits := circuits.insert (string decl "name")
    if !names.all circuits.contains then return none
    ABI.checkDialect objects
    b.record file imports.graph
    let src ← b.session.describe original imports.graph
    let mut body := imports.header ++ "\n#eval show IO Unit from do\n" ++
      "  let __move : String → IO Unit := fun suffix => do\n" ++
      "    for key in [\"LLVQM_OUTPUT\", \"LLVQM_SOURCE_MAP\"] do\n" ++
      "      if let some path ← IO.getEnv key then IO.FS.rename path (path ++ suffix)\n"
    for name in names, i in [:names.size] do
      body := body ++ s!"  LLVQM.emitEntry ({name})\n  __move \".{i}\"\n"
    b.saveEntry body
    b.traceCmd (["qlink","shared Lean import"] ++ names.toList)
    b.traceCmd ["lean", "--stdin", s!"--setup={imports.setup}"]
    let target := (dir / "circuit.json").toString
    let sites := (dir / "sites.json").toString
    let env := #[("LLVQM_OUTPUT", some target), ("LLVQM_SOURCE_MAP", some sites),
      ("LLVQM_OVERRIDE", some "1"), ("LLVQM_DEBUG_SOURCE", some "--entry")]
    let cmd := f.lean #["--stdin", s!"--setup={imports.setup}"] env
    let result ← IO.Process.output cmd (some body)
    let mut next := 0
    for i in [:names.size] do
      if !(← (FilePath.mk s!"{target}.{i}").pathExists) then
        next := i
        break
    let name := names[next]!
    let s := {src with selected := some (position "--entry" 1 1 1 (name.length+1) name)}
    s.messages b.diagnostics result.stdout
    require (result.exitCode == 0) (result.stderr ++ result.stdout).trimAscii.copy
    let mut programs := #[]
    for expr in names, i in [:names.size] do
      let p ← readData b.runtime (← IO.FS.readFile s!"{target}.{i}") false
      let map ← parse (← IO.FS.readFile s!"{sites}.{i}")
      programs := programs.push {p with owner := file, sites := map, source := some {src with entry := some expr}}
    return some programs

def Build.programs (b : Build) (stages : Array String := #[]) (collect := false) : IO (Array Program) := do
  let a := b.args
  if a.savedInput then
    let paths ← a.savedFiles stages
    return ← paths.mapM fun file => do
      try
        let text ← readText file
        discard <| ABI.parseStrict text
        let p ← readData b.runtime text (extension file == "llcir")
        return {p with owner := file}
      catch e => fail s!"{file}: {e}"
  let (files, inputs) ← a.leanFiles
  let entry := a.value? "--entry"
  IO.FS.withTempDir fun tmp => do
    let (modules, order) ← b.generate (← IO.FS.realPath tmp) files inputs (!stages.isEmpty)
    let mut result := #[]
    if collect && files.size > 1 && inputs.isEmpty && entry.isNone then
      for i in order do
        let pair := modules[i]!
        let obj ← OQ.read b.runtime pair.2
        if (array obj.index "entries").isEmpty then continue
        let p ← b.withObjects #[pair] none false (fun p _ => pure p) modules
        result := result.push {p with owner := files[i]!}
      require (!result.isEmpty) (String.intercalate ", " files.toList ++
        ": missing #run or #circuit, select a circuit with --entry")
      return result
    let groups ← stageGroups b.runtime (inputs ++ modules) stages
    if let some main := entry then
      if !stages.isEmpty && groups.all (· == groups[0]!) then
        if let some programs ← b.sharedEntries groups[0]! (stages.push main) then return programs
    for group in groups, name in (stages.map some).push entry do
      result := result.push (← b.withObjects group name false fun p _ => pure p)
    return result

end LLVQM.CLI
