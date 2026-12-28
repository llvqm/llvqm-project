import Driver.HostLink
import Driver.Libraries
import Driver.Binutils
import Driver.QJIT

namespace LLVQM.CLI
open Lean System

def metadata (r : Runtime) : Json := Json.mkObj [
  ("schema", .str "llvqm.capabilities/1"), ("version", .str version),
  ("driver", .str "lean"), ("python", .bool false),
  ("lean", Json.mkObj [("pin", .str leanPin), ("version", .str Lean.versionString),
    ("commit", .str Lean.githash), ("target", .str System.Platform.target)]),
  ("installation", (r.bundle.map (field · "identity")).getD (.str "development")),
  ("layout", .str ((r.bundle.map (string · "layout")).getD "development")),
  ("componentSha256", (r.bundle.map (fun b => field (field b "component") "sha256")).getD .null),
  ("formats", toJson ["llc 1", "llc 2", "llq 1", "llq 2", "llvqm.ir/1", "llvqm.ir/2"]),
  ("commands", toJson ["compile", "verify", "run", "export"])]

def tool (r : Runtime) (d : Diagnostics) (a : Arguments) : IO UInt32 := do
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
  if a.command == "run" then validateRun a
  if a.command == "compile" then
    if (← a.destination) == "oq" then return ← compileToolObject r d a fmt
  let policy ← a.policy
  if a.debug then checkToolDebug r a
  let consume : Consumer UInt32 := operate r d a policy
  if fmt == "oq" then
    let inputs ← ABI.objectInputs a.files (a.value? "--root")
    let b ← Build.create r d a
    return ← b.withObjects inputs (a.value? "--entry") (a.command == "run" && !a.has "--jit") consume
  if ["llc", "llq"].contains fmt then return ← withSource r d a fmt consume
  if a.has "--entry" then fail "--entry requires Lean DSL input"
  if ["qir","ll"].contains fmt then
    let (ir, sites) ← QIR.readIR (← readText a.input) a.input true
    return ← consume {ir := ← r.kernel ir, sites := .arr sites, owner := a.input} none
  if !["llqir", "llcir", "ir", "json"].contains fmt then fail s!"unknown input format '{fmt}'"
  let text ← readText a.input
  discard <| ABI.parseStrict text
  let program ← readData r text (fmt == "llcir")
  consume {program with owner := a.input} none

def dispatch (d : Diagnostics) (args : List String) : IO UInt32 := do
  let r ← Runtime.locate
  match args with
  | ["--version"] => IO.println ("llvqm " ++ version); return 0
  | ["--version", "--json"] | ["--capabilities"] | ["--capabilities", "--json"] =>
    IO.println (metadata r).compress
    return 0
  | ["--help"] | ["-h"] =>
    IO.print ("LLVQM " ++ version ++ " · " ++ (include_str "Help.txt"))
    return 0
  | _ => pure ()
  let a ← Arguments.read args
  if a.any ["-h", "--help"] then
    IO.println s!"usage: llvqm {a.command} INPUT [options]"
    return 0
  d.input.set a.input
  discard <| a.warningPolicy
  a.banner
  if Binutils.commands.contains a.command then return ← Binutils.run r d a
  if a.command == "qjit" then return ← QJIT.run r d a
  if a.command == "qar" then return ← AQ.qar r a
  if ["driver","qlink"].contains a.command then a.checkDriver
  AQ.withLibraries r a fun r => do
    if ["driver", "qlink"].contains a.command && a.has "--abi-profile" then return ← ABI.inventoryReport r a
    if ["driver", "qlink"].contains a.command then
      if a.files.isEmpty && a.verbose && a.options.all (fun p => ["-v", "-###"].contains p.1) then return 0
      checkOption (!a.files.isEmpty) "expected at least one input"
      checkOption ((["-E", "-fsyntax-only", "-S", "-c"].filter a.has).length <= 1) "conflicting driver modes"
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
      catch e => d.error e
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
