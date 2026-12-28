import Driver.LinkTarget

/-! Private `llvqm.link/1` adapter. The helper runs in an adjacent empty
directory. Only names computed by the parent can reach publication. -/
namespace LLVQM.CLI
open Lean System

def absolutePath (path : FilePath) : IO FilePath := do
  if path.isAbsolute then return path
  return (← IO.currentDir) / path

def executableFile (path : FilePath) : IO Bool := do
  if !(← path.metadata.toBaseIO).toOption.any (·.type == .file) then return false
  let test := if Platform.isOSX then "/bin/test" else "/usr/bin/test"
  return (← IO.Process.output {cmd := test, args := #["-x",path.toString]}).exitCode == 0

namespace RustLink

def select (b : Build) : IO (Option FilePath) := do
  let root := b.runtime.root
  let dev := b.runtime.bundle.isNone
  let linker := b.args.value "--linker" (if dev then "lean" else "rust")
  -- The old selector names the direct compiler plan. It never runs Python.
  if ["python","lean"].contains linker then return none
  checkOption (linker == "rust") s!"unknown linker: {linker}"
  let mut paths := #[root / "bin/llvqm-link"]
  if dev then
    paths := paths.push (root.parent.get!.parent.get! / "native/qlink/target/debug/llvqm-link")
    if let some override ← IO.getEnv "LLVQM_RUST_LINKER" then paths := #[← absolutePath override]
  for path in paths do
    if ← executableFile path then return some path
  let names := String.intercalate ", " (paths.toList.map FilePath.toString)
  fail (s!"Rust linker unavailable: {names}. " ++ if dev then
    "Build with cargo build --locked --manifest-path native/qlink/Cargo.toml or set LLVQM_RUST_LINKER."
    else "Reinstall the complete LLVQM bundle.")

def hasFields (j : Json) (names : List String) : Bool :=
  j.getObj?.toOption.any fun o => o.size == names.length && names.all o.contains

private def jobs (b : Build) (doc : Json) : IO Unit := do
  require (ABI.isArray (field doc "jobs")) "llvqm-link: missing job list"
  for job in array doc "jobs" do
    let args := (job.getObjValAs? (List String) "argv").toOption.getD []
    require (hasFields job ["phase","argv","stdin","output"] && (field job "phase").getStr?.isOk &&
      !args.isEmpty && ["stdin","output"].all (fun s => field job s == .null || (field job s).getStr?.isOk))
      "llvqm-link: invalid job"
    if !(string job "stdin").isEmpty then b.traceCmd ["generate", string job "stdin"]
    b.traceCmd args

def qirNames (count : Nat) : Array String :=
  #["host.c"] ++ (Array.range count).map (fun i => s!"part{i}.qir")

def qirInput (count : Nat) := Json.mkObj [("kind", .str "qir/1"), ("parts", toJson count)]

def controlInput (names : Array String) :=
  Json.mkObj [("kind", .str "control/2"), ("units", toJson names), ("portable", toJson (names.size == 1))]

def llvmTools (preview : Bool) : IO Json := do
  let path := fun s => do
    let name ← LLVM.tool s preview
    if preview then return Json.str name
    return Json.str (← absolutePath name).toString
  return Json.mkObj [("clang", ← path "clang"), ("llvmLink", ← path "llvm-link"), ("opt", ← path "opt")]

def invoke (b : Build) (helper : FilePath) (t : LinkTarget) (input tools : Json)
    (work : Option FilePath := none) (env : Env := #[]) : IO Json := do
  let action := if work.isSome then "build" else "preview"
  let full := b.args.enabled "host-lto"
  let mut request := Json.mkObj [
    ("schema", .str "llvqm.link/1"), ("action", .str action), ("target", t.doc),
    ("input", input), ("tools", tools), ("hostLto", toJson full),
    ("saveTemps", toJson (b.args.has "-save-temps")), ("verbose", toJson b.args.verbose)]
  if full then
    if let some ld ← IO.getEnv "LLVQM_LTO_LINKER" then
      if !ld.isEmpty then request := request.setObjVal! "ltoLinker" (.str (← absolutePath ld).toString)
    let units := if string input "kind" == "control/2" then strings input "units" else qirNames (number input "parts")
    b.traceCmd (["host-lto","full",t.os,t.cpu] ++ units.toList)
  b.traceCmd [helper.toString,action,string input "kind"]
  let result ← IO.Process.output {cmd := helper.toString, cwd := work, env} (some request.compress)
  let doc ← try ABI.parseStrict result.stdout catch e =>
    let err := result.stderr.trimAscii.copy
    fail s!"llvqm-link exited with {result.exitCode}: {if err.isEmpty then toString e else err}"
  require (string doc "schema" == "llvqm.link-result/1") "llvqm-link: expected llvqm.link-result/1"
  if (doc.getObjVal? "jobs").isOk then jobs b doc
  if result.exitCode != 0 || string doc "status" == "error" then
    let error := field doc "error"
    if !(string error "diagnostic").isEmpty then
      fail s!"llvqm-link {string error "phase"}: {string error "diagnostic"}"
    fail s!"llvqm-link failed (exit {result.exitCode})"
  let listJobs := work.isNone || b.args.verbose
  let fields := ["schema","status"] ++ (if work.isSome then ["program","artifacts"] else []) ++
    (if listJobs then ["jobs"] else [])
  require (hasFields doc fields && string doc "status" == (if work.isNone then "preview" else "ok") &&
           (!listJobs || !(array doc "jobs").isEmpty)) s!"llvqm-link: invalid {action} result"
  return doc

def build (b : Build) (helper work : FilePath) (t : LinkTarget) (index input tools : Json)
    (sources : Files) (env : Env) (artifacts : Array String) : IO Unit := do
  let keep := b.args.has "-save-temps"
  let full := b.args.enabled "host-lto"
  let incoming := work / "in"
  let out := work / "out"
  IO.FS.createDir incoming
  IO.FS.writeFile (incoming / "index.json") index.compress
  for (name, data) in sources do
    newFile (incoming / name) data
    b.save name data
  let artifacts := if !keep then #[] else if full then artifacts ++ #["host-lto.o","host-lto.json"] else artifacts
  let doc ← try invoke b helper t input tools (some work) env catch e =>
    if full then t.failure (toString e) else throw e
  let names := artifacts.push "program"
  let invalid := "llvqm-link: unexpected output files"
  require (string doc "program" == "program" && field doc "artifacts" == toJson artifacts &&
    (← out.symlinkMetadata.toBaseIO).toOption.any (·.type == .dir)) invalid
  let files ← out.readDir
  require (names.size == files.size && files.all (fun f => names.contains f.fileName)) invalid
  for name in names do
    let path := out / name
    let attr ← path.symlinkMetadata
    require (attr.type == .file && attr.byteSize > 0) s!"llvqm-link: invalid output {name}"
    if name != "program" then b.save name (← IO.FS.readBinFile path)
  require (← executableFile (out / "program")) "llvqm-link: program is not executable"
  if full then b.traceCmd ["host-lto","verified",t.os,t.cpu,"host-lto.o"]
  IO.FS.rename (out / "program") (work / "program")

end RustLink
end LLVQM.CLI
