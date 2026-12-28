import Driver.RustLink

/-! Full host LTO sends the individual bitcode inputs to the target
linker. Keep the combined module for verification and inspection only. -/
namespace LLVQM.CLI.HostLTO
open Lean System

def linkArgs (dir : FilePath) (t : LinkTarget) (modules tail : Array String) : IO (Array String) := do
  let path := (dir / "host-lto.o").toString
  let mut args := #["-O2", "-flto=full"]
  let mut extra := #["-object_path_lto",path]
  if t.os == "linux" then
    args := args.push "-fuse-ld=lld"
    extra := #["--lto-obj-path=" ++ path]
  if let some ld ← IO.getEnv "LLVQM_LTO_LINKER" then
    if !ld.isEmpty then args := args.push ("--ld-path=" ++ ld)
  for arg in modules ++ extra do args := args ++ #["-Xlinker",arg]
  return args ++ tail ++ #["-o",(dir / "program").toString]

private def nativeObject (dir : FilePath) (t : LinkTarget) : IO ByteArray := do
  let mut path := dir / "host-lto.o"
  if ← path.isDir then
    let files := (← path.readDir).filter fun f => f.fileName.endsWith ".lto.o"
    require (files.size == 1) "expected one full LTO object from the target linker"
    let some item := files[0]? | fail "missing full LTO object"
    path := item.path
  require ((← path.symlinkMetadata.toBaseIO).toOption.any (·.type == .file))
    "target linker did not produce a full LTO object"
  let data ← IO.FS.readBinFile path
  let valid := if t.os == "macos" then
      data.size >= 32 && data.extract 0 4 == Executable.mac && decodeNat data 12 4 == 1 &&
      decodeNat data 4 4 == (if t.cpu == "arm64" then 0x100000c else 0x1000007)
    else
      data.size >= 64 && data.extract 0 6 == Executable.elf ++ ByteArray.mk #[2,1] &&
      decodeNat data 16 2 == 1 && decodeNat data 18 2 == (if t.cpu == "arm64" then 183 else 62)
  require valid s!"expected a {t.os} {t.cpu} native object after full LTO"
  return data

def record (b : Build) (t : LinkTarget) (dir : FilePath) (names modules : Array String) : IO Unit := do
  let data ← nativeObject dir t
  let mut rows := #[]
  for name in names, file in modules do
    let bytes ← IO.FS.readBinFile file
    require ([ByteArray.mk #[66,67,192,222],ByteArray.mk #[222,192,23,11]].contains (bytes.extract 0 4))
      s!"expected LLVM bitcode for {name}"
    if b.args.has "-save-temps" then
      b.save (baseName file) bytes
      rows := rows.push <| Json.mkObj [("module", .str name), ("file", .str (baseName file)),
        ("sha256", .str (← b.runtime.sha bytes))]
  b.traceCmd ["host-lto","verified",t.os,t.cpu,"host-lto.o"]
  if b.args.has "-save-temps" then
    let out := Json.mkObj [("file", .str "host-lto.o"), ("sha256", .str (← b.runtime.sha data))]
    let doc := Json.mkObj [("schema", .str "llvqm.host-lto/1"), ("mode", .str "full"), ("os", .str t.os),
      ("cpu", .str t.cpu), ("inputs", .arr rows), ("output", out)]
    b.save "host-lto.o" data
    b.save "host-lto.json" (prettyJson doc ++ "\n").toUTF8

def qirPlan (b : Build) (t : LinkTarget) (dir : FilePath) (count : Nat) (stages : Array String)
    (preview : Bool) : IO (Array LLVM.Command × Array String) := do
  let full := b.args.enabled "host-lto"
  let commands ← LLVM.commands dir count stages (!full) t.flags preview
  if !full then return (commands, #[])
  let names := RustLink.qirNames count
  b.traceCmd (["host-lto","full",t.os,t.cpu] ++ names.toList)
  let clang := commands[0]!.cmd
  let mut steps := #[]
  let mut modules := #[]
  for step in commands do
    if let some name := step.input then
      let lang := if name == "host.c" then #["-std=c11","-x","c"] else #["-x","ir"]
      let file := (dir / withSuffix name "bc").toString
      let args := t.flags ++ #["-O2","-flto=full"] ++ lang ++ #["-emit-llvm","-c","-","-o",file]
      steps := steps.push {step with args}
      modules := modules.push file
    else steps := steps.push step
  let args := t.flags ++ (← linkArgs dir t modules #["-lm"])
  return (steps.push {cmd := clang, args}, modules)

def qir (b : Build) (helper : Option FilePath) (t : LinkTarget) (count : Nat)
    (dir : FilePath := "<tmp>") (circuits : Array Json := #[]) (doc : Json := .null) : IO Unit := do
  require t.sdk.isNone "--lean-sdk requires a version 2 executable"
  let keep := b.args.has "-save-temps"
  let preview := doc == .null
  let stages := if keep then LLVM.hostStages.toArray else #[]
  let sources ← if preview then pure {} else LLVM.sources b.runtime circuits (some doc)
  if let some path := helper then
    let tools ← RustLink.llvmTools preview
    let input := RustLink.qirInput count
    if preview then return ← discard <| RustLink.invoke b path t input tools
    let artifacts := (RustLink.qirNames count).map (withSuffix · "bc") ++ #["linked.bc","linked.ll","program.s"]
    return ← RustLink.build b path dir t doc input tools sources (← LLVM.environment) artifacts
  let full := b.args.enabled "host-lto"
  try
    let (steps, modules) ← qirPlan b t dir count stages preview
    if preview then
      for step in steps do
        if let some name := step.input then report ["generate", name]
        report (step.cmd :: step.args.toList)
      return
    LLVM.execute steps sources b.args.verbose
    if full then record b t dir (RustLink.qirNames count) modules
    if keep then
      let (_, files) ← LLVM.collect dir stages sources true
      for (name, data) in files do b.save name data
  catch e => if full then t.failure (toString e) else throw e

end LLVQM.CLI.HostLTO
