import Driver.Run
import Driver.Inspection
import Driver.Profile

namespace LLVQM.CLI
open Lean System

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

def coordinate (j : Json) : String :=
  let q := number j "qubits"
  let b := (array j "blocks").size
  s!"valid: {q} qubit{if q == 1 then "" else "s"}, {b} block{if b == 1 then "" else "s"}"

def verify (p : Program) : IO UInt32 := do
  if p.control && p.source.isSome then
    let mode := if p.hosted then "host-only" else "portable"
    IO.println s!"valid: {mode}, {number p.details "qubits"} qubits, {number p.details "blocks"} blocks"
  else IO.println (coordinate p.ir)
  return 0

def exportIR (r : Runtime) (a : Arguments) (p : Program) : IO UInt32 := do
  let fmt ← a.destination
  let mut ir ← p.portable
  if !p.control && p.classical && (p.source.isNone || a.command != "compile" ||
      !["llcir", "llqir", "json", "ir"].contains fmt) then
    usage "use verify for LLCIR 1 or compile LLC 1 to classical IR"
  let bindings ← a.bindings
  if !["llqir", "llcir", "ir", "json"].contains fmt then fail s!"unsupported export to '{fmt}'"
  if a.any ["--inputs", "--input-bits"] then
    fail "--inputs and --input-bits require version 2 OpenQASM, QIR, QPY or CUDA-Q output"
  if p.control then
    require bindings.isEmpty "control binding requires a checked bound program"
    ir ← r.control ir.compress (fmt == "llcir")
  else if fmt == "llcir" then
    require bindings.isEmpty "LLCIR 1 has no parameter bindings"
    ir ← r.kernel ir "checkClassical"
  else if !bindings.isEmpty then ir ← r.kernel ir "bind" [("bindings", toJson bindings)]
  writeText a.output (irText ir)
  return 0

def tool (r : Runtime) (d : Diagnostics) (a : Arguments) : IO UInt32 := do
  d.input.set a.input
  let fmt ← a.source
  if ["llc", "llcir"].contains fmt then
    checkOption (!a.any ["--isa", "--target"] && a.command != "check-isa")
      "LLC requires a classical command without a quantum target"
    checkOption (!a.has "--bind") "LLC does not take angle bindings"
    if a.command == "run" then
      checkOption (!a.any ["--samples", "--samples-file", "--seed", "--shots", "--counts", "--max-qubits"])
        "LLC has no sampling or quantum JIT options"
  if a.command == "run" then validateRun a
  let consume : Consumer UInt32 := fun p c => do
    match a.command with
    | "verify" => verify p
    | "run" => run r a p c
    | "compile" | "export" => exportIR r a p
    | _ => fail s!"unsupported command: {a.command}"
  if ["llc", "llq"].contains fmt then return ← withSource r d a fmt consume
  if a.has "--entry" then fail "--entry requires Lean DSL input"
  if !["llqir", "llcir", "ir", "json"].contains fmt then fail s!"unknown input format '{fmt}'"
  let program ← readData r (← readText a.input) (fmt == "llcir")
  consume program none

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
  a.banner
  if ["driver", "qlink"].contains a.command && a.has "--abi-profile" then return ← ABI.inventoryReport r a
  if a.command == "driver" && a.any ["-E", "-fsyntax-only"] then
    checkOption (!a.files.isEmpty) "expected at least one input"
    checkOption ((["-E", "-fsyntax-only", "-S", "-c"].filter a.has).length == 1) "conflicting driver modes"
    return ← inspectSources r d a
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
