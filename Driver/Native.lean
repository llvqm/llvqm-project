import Driver.Reduction
import Driver.CommandOptions
import Driver.CheckIsa
import Driver.PlacementCost
import Driver.HostLink
import Driver.Libraries
import Driver.Binutils
import Driver.QJIT
import Driver.VerifyBuild
import Driver.BuildCommand

namespace LLVQM.CLI
open Lean System

def metadata (r : Runtime) : IO Json := do
  let id := (r.bundle.map (field · "identity")).getD .null
  let digest ← if r.bundle.isSome then pure (string id "executableSha256") else do
    let #[value] ← r.hashFiles #[r.exe] | fail "cannot identify this build"
    pure value
  let jit := ["run --jit","qjit","debug --jit","build --jit"]
  let stages := ["llvm", "bitcode", "asm"]
  let kits := Json.mkObj [
    ("llvm",toJson (jit ++ stages ++ ["reduce","reproduce","h2","LLQ 1 host link"])),
    ("hostCompiler",toJson (jit ++ stages ++ ["reduce --mode jit","reproduce (jit)","host link"])),
    ("leanc",toJson ["LLC 2 host link","LLQ 2 host link"]),
    ("targetLeanSdk",toJson ["macOS LLC 2 or LLQ 2 host link with --lean-sdk"])]
  return Json.mkObj [
  ("schema", .str "llvqm.capabilities/1"), ("version", .str version),
  ("driver", .str "lean"), ("python", .bool false),
  ("lean", Json.mkObj [("pin", .str leanPin), ("version", .str Lean.versionString),
    ("commit", .str Lean.githash), ("target", .str System.Platform.target)]),
  ("installation", (r.bundle.map (field · "identity")).getD (.str "development")),
  ("layout", .str ((r.bundle.map (string · "layout")).getD "development")),
  ("componentSha256", (r.bundle.map (fun b => field (field b "component") "sha256")).getD .null),
  ("formats", toJson ["llc 1","llc 2","llq 1","llq 2","llvqm.ir/1","llvqm.ir/2",
    "llcir","llqir","oq","aq","qir","qir-ir2","qasm","qasm-ir2","qpy","qpy-ir2","cudaq"]),
  ("hostABI",.str (string id "abi" System.Platform.target)),
  ("executableSha256",.str digest),
  ("buildId",.str ((r.bundle.map (string · "buildId")).getD digest)),
  ("defaultLinker", .str (if r.bundle.isSome then "rust" else "lean")),
  ("integrations",kits),("commands",toJson ("driver" :: commands))]

private def help (name : String) : IO Unit := do
  let marker := "[" ++ name ++ "]\n"
  let rows := (include_str "Commands.txt").splitOn marker
  let [_,rest] := rows | fail s!"missing help for {name}"
  IO.println ((rest.splitOn "\n\n[").head!.trimAscii.copy)

def tool (r : Runtime) (d : Diagnostics) (a : Arguments) : IO UInt32 := do
  a.validateTool
  d.input.set a.input
  let fmt ← a.source
  let classicalObject ← if fmt == "oq" && a.input != "-" then do
      pure ((← OQ.dialect r a.input).startsWith "llc")
    else pure false
  if ["llc", "llcir"].contains fmt || classicalObject then
    checkOption (!a.any ["--isa", "--target"] && a.command != "check-isa")
      "LLC requires a classical command without a quantum target"
    checkOption (!a.has "--bind") "LLC does not take angle bindings"
    if a.command == "run" then
      checkOption (!a.any ["--samples", "--samples-file", "--seed", "--shots", "--counts", "--max-qubits"])
        "LLC has no sampling or quantum JIT options"
  if a.command == "check-isa" || (a.command == "verify" && a.any ["--isa","--target"]) then
    return ← Physical.run r d a
  if a.command == "run" then validateRun a
  if a.command == "compile" then
    if (← a.destination) == "oq" then return ← compileToolObject r d a fmt
  let policy ← a.policy
  if a.debug then checkToolDebug r a
  let consume : Consumer UInt32 := operate r d a policy
  withInput r d a fmt consume

def dispatch (d : Diagnostics) (args : List String) : IO UInt32 := do
  let r ← Runtime.locate
  match args with
  | ["--version"] => IO.println ("llvqm " ++ version); return 0
  | ["--version", "--json"] | ["--capabilities"] | ["--capabilities", "--json"] =>
    IO.println (← metadata r).compress
    return 0
  | ["--help"] | ["-h"] =>
    IO.print ("LLVQM " ++ version ++ " · " ++ (include_str "Help.txt"))
    return 0
  | _ => pure ()
  let a ← Arguments.read args
  if a.any ["-h", "--help"] then
    help a.command
    return 0
  d.input.set a.input
  a.commonOptions
  discard <| a.warningPolicy
  a.banner
  if Binutils.commands.contains a.command then return ← Binutils.run r d a
  if a.command == "qjit" then return ← QJIT.run r d a
  if a.command == "qar" then return ← AQ.qar r a
  if a.command == "report" then return ← Offline.Report.run r a
  if a.command == "verify-build" then return ← Offline.verifyBuild r a
  if ["driver","qlink"].contains a.command then a.checkDriver
  AQ.withLibraries r a fun r => do
    if a.command == "build" then return ← Offline.build r d a
    if a.command == "profile" then return ← PlacementCost.run r d a
    if a.command == "reduce" then return ← Reduction.reduce r d a
    if a.command == "reproduce" then return ← Reduction.reproduce r d a
    if a.command == "debug" then return ← Debug.run r d a
    if ["driver", "qlink"].contains a.command && a.has "--abi-profile" then return ← ABI.inventoryReport r a
    if ["driver", "qlink"].contains a.command then
      if a.files.isEmpty && a.verbose && a.options.all (fun p => ["-v", "-###"].contains p.1) then return 0
      checkOption (!a.files.isEmpty) "expected at least one input"
      let modes := ["-E", "-fsyntax-only", "-S", "-c"].filter a.has
      checkOption (modes.length <= 1) s!"conflicting driver modes {String.intercalate " and " modes}"
      if a.any ["-E", "-fsyntax-only"] then return ← inspectSources r d a
      Make.validate a
      if a.scan then return ← Make.scan (← Build.create r d a)
      if a.has "-S" then return ← (← Build.create r d a).emitStages
      if a.has "-c" then return ← compileObjects (← Build.create r d a)
      if a.has "--check-abi" then return ← ABI.checkObjects r a
      return ← (← Build.create r d a).link
    if toolCommands.contains a.command then return ← tool r d a
    usage s!"unknown command or option, see llvqm --help"

def main (args : List String) : IO UInt32 := do
  try
    let expanded ← (responseArgs args).toBaseIO
    let argv := expanded.toOption.getD args
    let (d, rest) ← Diagnostics.create argv
    let status ← try
        if let .error e := expanded then throw e
        dispatch d rest
      catch e =>
        if d.format == "text" && e.toString.startsWith "llvqm: error: " then
          IO.eprintln "usage: llvqm COMMAND [options] INPUT"
        d.error e
    d.finish rest
    return status
  catch e =>
    let msg := e.toString
    if msg.startsWith "llvqm: error: " then
      IO.eprintln msg
      return 2
    IO.eprintln s!"llvqm: {msg}"
    return 1

end LLVQM.CLI
