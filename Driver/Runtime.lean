import Lean
import LLVQM.Request

/-! Native driver boundaries. The checker is always a separate data-only
process. A source frontend only sees the selected toolchain and modules. -/

namespace LLVQM.CLI
open Lean System

def version : String :=
  let lake := include_str "../lakefile.toml"
  (((lake.splitOn "\n").find? (·.startsWith "version = ")).getD "").splitOn "\""
    |>.getD 1 "unknown"

def leanPin : String := (include_str "../lean-toolchain").trimAscii.copy

abbrev Env := Array (String × Option String)

def fail {α} (message : String) : IO α := throw (IO.userError message)

def usage {α} (message : String) : IO α :=
  throw (IO.userError ("llvqm: error: " ++ message))

def require (b : Bool) (message : String) : IO Unit :=
  unless b do fail message

def checkOption (b : Bool) (message : String) : IO Unit :=
  unless b do usage message

def parse (s : String) : IO Json := IO.ofExcept (Json.parse s)

def getAs {α} [FromJson α] (j : Json) (field : String) : IO α :=
  IO.ofExcept (j.getObjValAs? α field)

def field (j : Json) (key : String) : Json := j.getObjValD key

def string (j : Json) (key : String) (fallback := "") : String :=
  (j.getObjValAs? String key).toOption.getD fallback

def number (j : Json) (key : String) (fallback := 0) : Nat :=
  (j.getObjValAs? Nat key).toOption.getD fallback

def array (j : Json) (key : String) : Array Json :=
  (j.getObjValAs? (Array Json) key).toOption.getD #[]

def readText (path : String) : IO String := do
  if path == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile path

def adjacentTemp {α} (dest : FilePath) (f : FilePath → IO α) : IO α := do
  let parent := dest.parent.getD "."
  let dir := parent / s!".llvqm-{← IO.getRandomBytes 16 |>.map (·.toList.foldl (fun v n => v*256+n.toNat) 0)}"
  IO.FS.createDir dir
  try f dir finally IO.FS.removeDirAll dir

def writeBytes (path : String) (data : ByteArray) : IO Unit := do
  if path == "-" then
    let out ← IO.getStdout
    out.write data
    out.flush
    return
  adjacentTemp path fun dir => do
    let staged := dir / "output"
    IO.FS.writeBinFile staged data
    IO.FS.rename staged path

def writeText (path text : String) : IO Unit := writeBytes path text.toUTF8

partial def prettyJson (j : Json) (indent := "") : String :=
  let next := indent ++ "  "
  let rows := fun (l r : String) (items : List String) =>
    if items.isEmpty then l ++ r else
      l ++ "\n" ++ next ++ String.intercalate (",\n" ++ next) items ++ "\n" ++ indent ++ r
  match j with
  | .obj obj => rows "{" "}" (obj.toList.map fun (k, v) => (toJson k).compress ++ ": " ++ prettyJson v next)
  | .arr xs => rows "[" "]" (xs.toList.map (prettyJson · next))
  | _ => j.compress

def irText (ir : Json) : String :=
  (if string ir "format" == "llvqm.ir/2" then ir.compress else prettyJson ir) ++ "\n"

def checkedOutput (proc : IO.Process.SpawnArgs) (input : Option String := none) :
    IO String := do
  let out ← IO.Process.output proc input
  if out.exitCode != 0 then
    let msg := (out.stderr ++ out.stdout).trimAscii.copy
    fail (if msg.isEmpty then s!"{proc.cmd} exited with status {out.exitCode}" else msg)
  return out.stdout

structure Runtime where
  exe : FilePath
  root : FilePath
  modules : FilePath
  bundle : Option Json := none
  shared : Option FilePath := none
  resolveImports : Option (Array String → String → Env → IO Json) := none
  libraries : Array String := #[]

def Runtime.development (root : FilePath) : IO Bool := do
  if ← (root / "BUNDLE.json").pathExists then return false
  return root.fileName == some "build" && root.parent.bind (·.fileName) == some ".lake" &&
    (← (root.parent.get!.parent.get! / "lakefile.toml").pathExists)

private def inventoryText (table : Json) : IO String := do
  let files ← IO.ofExcept (field table "files").getObj?
  let mut text := ""
  for (path, row) in files do
    require (!path.toList.any (fun c => c.toNat < 32)) "invalid path in installed inventory"
    text := text ++ s!"{path}\t{number row "mode"}\t{number row "bytes"}\t{string row "sha256"}\n"
  return text

private def verifyInstallation (root : FilePath) (bundle : Json) : IO FilePath := do
  let layout := string bundle "layout"
  let embedded := layout == "embedded"
  require (layout == "standalone" || embedded) "invalid installation layout"
  if embedded then
    require (root.fileName == some "llvqm" && root.parent.bind (·.fileName) == some "libexec")
      "invalid embedded LLVQM location"
  let common := field bundle "common"
  let component := field bundle "component"
  let id := field bundle "identity"
  let rel := if embedded then "../../lean" else "lean"
  require (string common "path" == rel && string component "path" == "." &&
      string id "version" == version && string id "leanCommit" == Lean.githash &&
      string id "leanPin" == leanPin && string id "leanTarget" == System.Platform.target &&
      string id "sharedSha256" == string common "sha256")
    "wrong backend, host or shared Lean identity"
  let helper := (root / "bin" / "llvqm-inventory").toString
  let digest ← checkedOutput {cmd := helper, args := #["sha256"], inheritEnv := false} id.compress
  let build := digest.trimAscii.copy
  require (build == string bundle "buildId") "changed build identity"
  let expected := (← inventoryText common) ++ (← inventoryText component)
  let actual ← checkedOutput {
    cmd := helper, args := #["verify", root.toString, layout, build], inheritEnv := false
  } expected
  require (actual == string common "sha256" ++ "\n" ++ string component "sha256" ++ "\n" ++ build ++ "\n")
    "installed files differ from the selected bundle"
  return if embedded then root.parent.get!.parent.get! / "lean" else root / "lean"

def Runtime.locate : IO Runtime := do
  let exe ← IO.FS.realPath (← IO.appPath)
  let root := exe.parent.get!.parent.get!
  let modules := root / "lib" / "lean"
  if ← development root then
    return {exe, root, modules}
  let manifest := root / "BUNDLE.json"
  require (← manifest.pathExists) "missing LLVQM installation manifest, reinstall the complete bundle"
  let bundle ← parse (← IO.FS.readFile manifest)
  require (string bundle "schema" == "llvqm.native-bundle/1" && string bundle "version" == version)
    "incompatible native LLVQM bundle"
  let shared ← verifyInstallation root bundle
  return {exe, root, modules, bundle := some bundle, shared := some shared}

def Runtime.checker (r : Runtime) (args : Array String) (input : String) : IO Json := do
  let cmd := (r.exe.parent.get! / "llvqm-checker").toString
  let result ← checkedOutput {cmd, args, inheritEnv := false} (some input)
  parse result

def Runtime.kernel (r : Runtime) (flow : Json) (action := "check")
    (extra : List (String × Json) := []) : IO Json :=
  r.checker #[] (Json.mkObj ([("flow", flow), ("action", .str action), ("bindings", .arr #[])] ++ extra)).compress

def Runtime.control (r : Runtime) (text : String) (classical : Bool) : IO Json :=
  r.checker #[if classical then "--llcir2" else "--llqir2"] text

/-- Lean 4.36 on macOS cannot reliably spawn with both inheritEnv=false
and nonempty env overrides. Pass literal assignments to the platform's
env utility with no ambient PATH, shell expansion or lookup of the target. -/
def isolated (cmd : FilePath) (args : Array String) (env : Env) : IO.Process.SpawnArgs :=
  let assignments := env.filterMap fun (k, v) => v.map (k ++ "=" ++ ·)
  {cmd := "/usr/bin/env", args := #["-i"] ++ assignments ++ #[cmd.toString] ++ args, inheritEnv := false}

def Runtime.invoke (r : Runtime) (args : Array String) (text : String) (env : Env := #[]) :
    IO String :=
  checkedOutput (isolated r.exe args env) (some text)

def Runtime.importPlan (r : Runtime) (args : Array String) (text : String) (env : Env) : IO Json := do
  if let some resolve := r.resolveImports then resolve args text env
  else parse (← r.invoke args text env)

structure Frontend where
  runtime : Runtime
  sysroot : FilePath
  env : Env
  includes : Array FilePath

def Runtime.frontend (r : Runtime) (includes : Array FilePath := #[]) : IO Frontend := do
  let sysroot ← if let some shared := r.shared then pure shared else do
    let result ← checkedOutput {
      cmd := "lean", args := #["--print-prefix"],
      env := #[("ELAN_TOOLCHAIN", some leanPin), ("LEAN_SYSROOT", none), ("LEAN_PATH", none)]}
    pure (FilePath.mk result.trimAscii.copy)
  let roots ← includes.mapM IO.FS.realPath
  if let some bundle := r.bundle then
    if string bundle "layout" == "embedded" && !roots.isEmpty then
      fail "embedded LLVQM accepts only the qualified module inventory"
  let mut modules := #[r.modules, sysroot / "lib" / "lean"] ++ roots
  -- Only a source checkout may opt into additional developer modules.
  if r.bundle.isNone then
    if let some dirs ← IO.getEnv "LEAN_PATH" then
      for path in dirs.splitOn ":" do
        if !path.isEmpty then modules := modules.push path
  for dir in modules do
    require (!dir.toString.contains ':') s!"module path contains a search path separator: {dir}"
  let path := String.intercalate ":" (modules.toList.map (·.toString))
  let env := #[("LEAN_SYSROOT", some sysroot.toString), ("LEAN_PATH", some path),
    ("PATH", some ""), ("LANG", some "en_US.UTF-8")]
  return {runtime := r, sysroot, env, includes := roots}

def Frontend.lean (f : Frontend) (args : Array String) (extra : Env := #[]) :
    IO.Process.SpawnArgs :=
  isolated (f.sysroot / "bin" / "lean") (#["--json", "-DElab.async=false"] ++ args) (f.env ++ extra)

end LLVQM.CLI
