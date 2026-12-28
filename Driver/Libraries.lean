import Driver.Archive

namespace LLVQM.CLI.AQ
open Lean System

structure Provider where
  file : FilePath
  archives : Array Archive
  deriving Inhabited

structure Libraries where
  index : FilePath
  providers : Std.TreeMap ABI.Module Provider
  paths : Array String
  verbose : Bool

private def findLibrary (name : String) (dirs : Array String) : IO String := do
  require (!name.isEmpty && !name.contains '/' && !name.contains '\\')
    s!"expected a library name after -l, got {repr name}"
  let file := "lib" ++ name ++ ".aq"
  for dir in dirs do
    let path := if dir == "." then file else (FilePath.mk dir / file).toString
    if (← (FilePath.mk path).metadata.toBaseIO).toOption.any (·.type == .file) then return path
  let searched := String.intercalate ", " dirs.toList
  fail (s!"cannot find -l{name} ({file}) in {searched}. Use -L DIR to search the directory containing " ++
    s!"{file}, or build it with qar rcs.")

def Libraries.create (r : Runtime) (a : Arguments) (work : FilePath) : IO Libraries := do
  let dirs := a.all "-L"
  let dirs := if dirs.isEmpty then #["."] else dirs
  let mut paths := #[]
  let mut sources : Std.TreeMap ABI.Module (Array Archive) := {}
  for name in a.all "-l" do
    let path ← findLibrary name dirs
    if paths.contains path then continue
    for key in ["-o", "-MF"] do
      if let some dst := a.value? key then
        require (!(← aliases dst path)) s!"cannot overwrite a library input: {dst}"
    paths := paths.push path
    let archive ← readArchive r path
    for (mod, _) in archive.index do
      sources := sources.insert mod (((sources.get? mod).getD #[]).push archive)
  let mut providers : Std.TreeMap ABI.Module Provider := {}
  let mut rows := #[]
  for (mod, archives) in sources do
    let file := work / s!"{rows.size}.oq"
    let version := fun (a : Archive) => a.index.get! mod
    let rank := fun a => (if (version a).digest == (version a).linkDigest then "1" else "0") ++ (version a).digest
    let sorted := if archives.all (fun a => (version a).linkDigest == (version archives[0]!).linkDigest) then
        (archives.toList.mergeSort fun x y => rank x <= rank y).toArray
      else archives
    providers := providers.insert mod {file, archives := sorted}
    rows := rows.push (mod, file)
  let index := work / "index.json"
  IO.FS.writeFile index (toJson rows).compress
  return {index, providers, paths, verbose := a.verbose}

private def Libraries.supply (libs : Libraries) (r : Runtime) (mod : ABI.Module) (chain : String) : IO Unit := do
  let some source := libs.providers.get? mod | fail s!"unexpected library request: {chain}"
  require (!(← source.file.pathExists)) s!"repeated library request: {chain}"
  let first := source.archives[0]!
  let id := first.index.get! mod
  let member := memberName mod
  let mut data := none
  for a in source.archives do
    if libs.verbose then report ["import", ABI.name mod, "from", a.path]
    let bytes ← try a.read r mod catch e => fail s!"{chain}: {e}"
    let candidate := a.index.get! mod
    if candidate.linkDigest != id.linkDigest then
      fail (s!"conflicting library module: {chain}\n  {first.path}!{member} {id.digest}\n" ++
            s!"  {a.path}!{member} {candidate.digest}")
    if data.isNone then data := some bytes
  newFile source.file data.get!

private def Libraries.annotate (libs : Libraries) (graph : Json) : IO Json := do
  require ((array graph "requests").isEmpty) "incomplete archive header scan"
  let mut rows := #[]
  for row in array graph "modules" do
    let key ← getAs (α := ABI.Module) row "module"
    if let some provider := libs.providers.get? key then
      if provider.file.toString == string row "file" then
        let paths := provider.archives.map (·.path)
        let label := paths[0]! ++ "!" ++ memberName key
        rows := rows.push ((row.setObjVal! "archives" (toJson paths)).setObjVal! "file" (.str label))
        continue
    rows := rows.push row
  return graph.setObjVal! "modules" (.arr rows)

/-- One header walk for arbitrarily many transitive members. Handle the
member protocol separately from stderr and the final JSON document. -/
def Libraries.resolve (libs : Libraries) (r : Runtime) (args : Array String)
    (text : String) (env : Env) : IO Json := do
  let args := args ++ #[libs.index.toString, "--fetch-members"]
  if libs.verbose then report ("llvqm" :: args.toList)
  let raw ← try
    withChannel (isolated r.exe args env) "" fun channel => do
      channel.send (toJson text).compress
      let mut output := ""
      repeat
        let line ← channel.output.getLine
        if line.isEmpty then break
        if line.startsWith "llvqm.member/1 " then
          let req ← parse (line.dropPrefix "llvqm.member/1 ").copy
          let (key, chain) ← IO.ofExcept (fromJson? (α := ABI.Module × String) req)
          libs.supply r key chain
          channel.send "ok"
        else output := output ++ line
      return output
  catch e =>
    let mut msg := e.toString
    for (key, provider) in libs.providers do
      if !msg.contains provider.file.toString then continue
      let origins := provider.archives.toList.map fun a => a.path ++ "!" ++ memberName key
      msg := msg.replace provider.file.toString (String.intercalate ", " origins)
    fail msg
  let plan ← parse raw
  if let .arr rows := plan then return .arr (← rows.mapM libs.annotate)
  return plan.setObjVal! "graph" (← libs.annotate (field plan "graph"))

def withLibraries {α} (r : Runtime) (a : Arguments) (act : Runtime → IO α) : IO α := do
  if a.files.isEmpty && a.has "-l" then
    usage "-l requires a .llq or .oq input that imports the desired modules"
  if a.any ["-L","-l"] then
    if toolCommands.contains a.command then
      require (["llq","llc","lean","oq"].contains (← a.source))
        "-L and -l require .llq or .oq input, .llc or .lean"
    if a.files.any (fun path => ["llqir", "llcir"].contains (extension path)) then
      usage ".llqir input does not accept -L or -l"
  if !a.has "-l" || a.has "-###" then return ← act r
  if r.bundle.any (string · "layout" == "embedded") then
    fail "embedded LLVQM accepts only the qualified module inventory"
  IO.FS.withTempDir fun dir => do
    let libs ← Libraries.create r a (← IO.FS.realPath dir)
    act {r with resolveImports := some (libs.resolve r), libraries := libs.paths}

end LLVQM.CLI.AQ
