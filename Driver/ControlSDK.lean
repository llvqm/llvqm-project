import Driver.HostLTO

/-! Optional native compiler support. A foreign SDK supplies only headers
and static archives. No target executable may run during a cross-link. -/
namespace LLVQM.CLI.ControlSDK
open Lean System

def library := "libllvqm_LLVQM.a"
def minimal := "libinitialize_minimal.a"

structure Tools where
  cmd : String
  args : Array String := #[]
  runtime : String
  archives : Array String := #[]
  flags : Array String := #[]
  sdk : Option FilePath := none
  env : Env := #[]
  deriving Inhabited

def Tools.description (tools : Tools) : Json := Id.run do
  let doc := Json.mkObj [("runtime", .str tools.runtime)]
  if let some sdk := tools.sdk then
    return updateFields doc [("xcrun", .str tools.cmd), ("sdk", toJson sdk), ("archives", toJson tools.archives)]
  let doc := doc.setObjVal! "leanc" (.str tools.cmd)
  if let some path := tools.archives[0]? then return doc.setObjVal! "minimalInit" (.str path)
  return doc

def findTool (name : String) : IO (Option FilePath) := do
  for dir in ((← IO.getEnv "PATH").getD "").splitOn ":" do
    if dir.isEmpty then continue
    let path := FilePath.mk dir / name
    if ← executableFile path then return some (← absolutePath path)
  return none

def run (b : Build) (cmd : String) (args : Array String) (env : Env := #[]) (input := "") :
    IO String := do
  b.traceCmd (cmd :: args.toList)
  if b.args.has "-###" then return ""
  checkedOutput {cmd,args,env} (some input)

/-- Bound concurrent compiler processes and wait for all the children of
a batch before releasing its temporary directory, including on failure. -/
def parallel (b : Build) (cmd : String) (jobs : Array (Array String × String)) (env : Env := #[]) :
    IO (Array String) := do
  let mut outputs := #[]
  for i in [:jobs.size:6] do
    let mut tasks := #[]
    for (args,input) in jobs.extract i (i+6) do
      b.traceCmd (cmd :: args.toList)
      if !b.args.has "-###" then
        tasks := tasks.push (← IO.asTask (checkedOutput {cmd,args,env} (some input)) Task.Priority.dedicated)
    let results := tasks.map (·.get)
    for result in results do outputs := outputs.push (← IO.ofExcept result)
  return outputs

def archivePaths (sdk : FilePath) (small : Bool) : Array String := Id.run do
  let dir := sdk / "lib/lean"
  let mut paths := if small then #[(dir / minimal).toString] else #[]
  for s in ["leancpp","Init","Std","Lean","leanrt","cadical","Lake","LeanExport"] do
    paths := paths.push (dir / s!"lib{s}.a").toString
  for s in ["gmp","uv","ssl","crypto"] do paths := paths.push (sdk / "lib" / s!"lib{s}.a").toString
  return paths

def macTools (sdk : FilePath) (t : LinkTarget) (small : Bool) : Tools :=
  {cmd := "xcrun", args := #["--sdk","macosx","clang"] ++ t.flags ++
    #["-ffp-contract=off","-fvisibility=hidden","-I",(sdk / "include").toString],
   flags := #["-lc++","-Wl,-dead_strip","-Wl,-fatal_warnings"], runtime := library,
   archives := archivePaths sdk small, sdk := some sdk}

def preview (t : LinkTarget) (portable : Bool) : IO Tools := do
  if let some sdk := t.sdk then return macTools sdk t portable
  require t.native s!"missing target Lean SDK for {t.cpu}. Pass --lean-sdk DIR."
  return {
    cmd := "leanc", runtime := library, archives := if portable then #[minimal] else #[],
    flags := if Platform.isOSX then #["-Wl,-fatal_warnings"] else #[]}

private def targetSources (r : Runtime) (portable : Bool) : IO (Array (Nat × FilePath)) := do
  let response := r.root / "lib" / (library ++ ".rsp")
  require (← response.pathExists) "missing LLVQM archive inputs, run lake build LLVQM:static"
  let members := (← splitArgs (← IO.FS.readFile response) response.toString).toArray
  let reason := s!"unexpected LLVQM archive member list: {response}"
  require (!members.isEmpty && members.all (·.endsWith ".c.o.export")) reason
  let root ← IO.FS.realPath (r.root / "ir")
  let mut all := #[]
  for name in members, i in [:members.size] do
    -- The packaged response uses inventory-relative names. Lake's
    -- development response may instead contain absolute paths.
    let path := FilePath.mk (name.dropSuffix ".o.export").copy
    if r.bundle.isSome then
      require (!path.isAbsolute && !path.components.contains "..") reason
    let path := if path.isAbsolute then path else r.project / path
    require (root.components.isPrefixOf (← IO.FS.realPath path).components) reason
    all := all.push (i,path)
  if !portable then return all
  try
    let setup ← parse (← IO.FS.readFile (r.root / "ir/LLVQM/Control/PortableMain.setup.json"))
    let arts ← IO.ofExcept (field setup "importArts").getObj?
    if string setup "name" != "LLVQM.Control.PortableMain" || !arts.contains "LLVQM.Control.Standalone" then return all
    let wanted := arts.toList.map fun (name,_) => r.root / "ir" / (name.replace "." "/" ++ ".c")
    let filtered := all.filter fun (_,path) => wanted.contains path
    if filtered.size == arts.size then return filtered
  catch _ => pure ()
  return all

private def fingerprint (r : Runtime) (tools : Tools) (cache : FilePath) : IO (Option ByteArray) := do
  if r.bundle.isSome || (← IO.getEnv "LLVQM_MACOS_CACHE") == some "0" then return none
  if (← cache.symlinkMetadata.toBaseIO).toOption.any (·.type != .dir) then return none
  try
    let ask := fun args => checkedOutput {cmd := tools.cmd, args}
    let compiler := (← ask #["--sdk","macosx","--find","clang"]).trimAscii.copy
    let sha := (← r.hashFiles #[compiler])[0]!
    let version ← ask (tools.args ++ #["-O2","--version"])
    let sdk ← ask #["--sdk","macosx","--show-sdk-path"]
    let data := #["llvqm.macos-object/1",compiler,sha,version,sdk,leanPin,tools.cmd] ++ tools.args ++ #["-O2"]
    return some (← unhex (← r.sha (toJson data).compress.toUTF8))
  catch _ => return none

private def restore (r : Runtime) (slot file : FilePath) (key : ByteArray) : IO Bool := do
  try
    if (← slot.symlinkMetadata).type != .file then return false
    let record ← IO.FS.readBinFile slot
    if record.size <= 64 || record.extract 0 32 != key then return false
    let data := record.extract 64 record.size
    if hexString (record.extract 32 64) != (← r.sha data) then return false
    IO.FS.writeBinFile file data
    return true
  catch _ => return false

private def remember (r : Runtime) (slot file : FilePath) (key : ByteArray) : IO Unit := do
  try
    let data ← IO.FS.readBinFile file
    ensureParent slot
    writeBytes slot.toString (key ++ (← unhex (← r.sha data)) ++ data)
  catch _ => pure ()

private def runtimeArchive (b : Build) (tools : Tools) (work : FilePath) (cpu : String) (portable : Bool) :
    IO String := do
  let r := b.runtime
  let files ← targetSources r portable
  let cc := tools.args.push "-O2"
  let cache := r.root / s!"llvqm-macos-{cpu}-lean"
  let identity ← fingerprint r tools cache
  let paths := files.map fun (i,_) => work / s!"sdk{i}.o"
  if identity.isSome then
    let jobs := (files.zip paths).map fun ((_,src),obj) =>
      (cc ++ #["-E",src.toString,"-o",(obj.withExtension "i").toString],"")
    discard <| parallel b tools.cmd jobs
  let mut pending := #[]
  for (_,src) in files, obj in paths do
    let slot := cache / (obj.fileName.get! ++ ".cache")
    let mut key := ByteArray.empty
    let mut input := src
    if let some id := identity then
      input := obj.withExtension "i"
      key ← unhex (← r.sha (id ++ (← IO.FS.readBinFile input)))
      if ← restore r slot obj key then continue
    let size := (← input.metadata).byteSize
    pending := pending.push (size,input,obj,key,slot)
  pending := pending.qsort (·.1 > ·.1)
  let jobs := pending.map fun (_,src,obj,_,_) => (cc ++ #["-c",src.toString,"-o",obj.toString],"")
  discard <| parallel b tools.cmd jobs
  if identity.isSome then
    for (_,_,obj,key,slot) in pending do remember r slot obj key
  b.traceCmd ["qlink","runtime",cpu,"reused",toString (paths.size-pending.size),"compiled",toString pending.size]
  let lib := (work / library).toString
  discard <| run b tools.cmd (#["ar","rcs",lib] ++ paths.map FilePath.toString)
  return lib

def forMac (b : Build) (t : LinkTarget) (work sdk : FilePath) (portable : Bool) : IO Tools := do
  let cpu := t.cpu
  for tool in ["xcrun","lipo"] do
    require (← findTool tool).isSome
      s!"missing {tool} on PATH for macOS {cpu}. Install the Xcode command line tools or check PATH."
  let header := sdk / "include/lean/version.h"
  require (← header.pathExists) s!"missing {cpu} Lean headers at {header}"
  let text ← IO.FS.readFile header
  let version := (leanPin.splitOn ":v").getLast?.getD Lean.versionString
  require (text.contains s!"#define LEAN_VERSION_STRING \"{version}\"") s!"{header}: expected Lean {version}"
  require (text.contains s!"#define LEAN_PLATFORM_TARGET \"{cpu}-apple-darwin") s!"{header}: expected macOS SDK for {cpu}"
  let tools := macTools sdk t (portable && (← (sdk / "lib/lean" / minimal).pathExists))
  for path in tools.archives do
    require (← (FilePath.mk path).pathExists) s!"missing {cpu} static library {path}"
  let slices ← parallel b "lipo" (tools.archives.map fun lib => (#["-archs",lib],""))
  for path in tools.archives, list in slices do
    require ((list.trimAscii.copy.splitOn " ").contains cpu) s!"{path}: missing {cpu} slice"
  let tools := {tools with cmd := (← findTool "xcrun").get!.toString}
  let runtime ← runtimeArchive b tools work cpu portable
  return {tools with runtime}

def select (b : Build) (t : LinkTarget) (work : FilePath) (portable : Bool) : IO Tools := do
  if let some sdk := t.sdk then return ← forMac b t work (← futurePath sdk) portable
  let tools ← preview t false
  let runtime := b.runtime.root / "lib" / library
  require (← runtime.pathExists) s!"missing LLVQM static library {runtime}, run lake build LLVQM:static"
  let some leanc ← findTool "leanc" | fail s!"linking generated Lean C requires leanc on PATH. Install {leanPin} and add its bin directory to PATH."
  let mut env : Env := #[("ELAN_TOOLCHAIN",some leanPin), ("LEAN_PATH",none)]
  if t.minimum.isSome then env := env.push ("MACOSX_DEPLOYMENT_TARGET",t.minimum)
  let mut archives := #[]
  if portable then
    try
      let root ← checkedOutput {cmd := "lean",args := #["--print-prefix"], env}
      let path := FilePath.mk root.trimAscii.copy / "lib/lean" / minimal
      if path.isAbsolute && (← path.pathExists) then archives := #[(← IO.FS.realPath path).toString]
    catch _ => pure ()
  return {tools with cmd := leanc.toString, runtime := runtime.toString, archives, env}

end LLVQM.CLI.ControlSDK
