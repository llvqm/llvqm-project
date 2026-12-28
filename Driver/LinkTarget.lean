import Driver.LogicalLink

/-! Describe a host artifact before invoking a linker. The embedded index
is checked independently against its loadable section after linking. -/
namespace LLVQM.CLI
open Lean System

structure LinkTarget where
  os : String
  cpu : String
  minimum : Option String := none
  sdk : Option FilePath := none
  deriving Inhabited

namespace LinkTarget

def hostCPU : String :=
  match (Platform.target.splitOn "-").headD "" with
  | "aarch64" => "arm64" | "AMD64" => "x86_64" | name => name

def native (t : LinkTarget) := t.cpu == hostCPU

def select (a : Arguments) : IO LinkTarget := do
  let cpu := a.value "-arch" hostCPU
  let sdk := (a.value? "--lean-sdk").map FilePath.mk
  if !Platform.isOSX then
    require (!a.any ["--lean-sdk","-mmacosx-version-min"] && cpu == hostCPU)
      "selecting a different CPU, macOS version or target Lean SDK requires macOS"
    return {os := "linux", cpu}
  require (["arm64", "x86_64"].contains cpu) "expected -arch arm64 or -arch x86_64"
  let mut minimum := a.value "-mmacosx-version-min" ((← IO.getEnv "MACOSX_DEPLOYMENT_TARGET").getD "")
  if minimum.isEmpty then
    let product ← checkedOutput {cmd := "/usr/bin/sw_vers", args := #["-productVersion"]}
    minimum := String.intercalate "." ((product.trimAscii.copy.splitOn ".").take 2)
  let parts := minimum.splitOn "."
  require (parts.length == 2 && parts.head? != some "0" &&
           parts.all (fun p => p.length <= 2 && p.toNat?.map toString == some p))
    "expected -mmacosx-version-min=MAJOR.MINOR"
  return {os := "macos", cpu, sdk, minimum := some minimum}

def doc (t : LinkTarget) := Json.mkObj [
  ("os", .str t.os), ("cpu", .str t.cpu), ("minimum", toJson t.minimum)]

def flags (t : LinkTarget) : Array String :=
  if let some v := t.minimum then #["-arch", t.cpu, "-mmacosx-version-min=" ++ v] else #[]

def failure {α} (t : LinkTarget) (reason : String) : IO α := do
  let defaultLd := if t.os == "macos" then "ld or ld64.lld" else "ld.lld"
  let linker := (← IO.getEnv "LLVQM_LTO_LINKER").getD defaultLd
  fail (s!"-fhost-lto for {t.os} {t.cpu} requires Clang and a compatible target linker ({linker}): {reason}\n" ++
    "Install the matching linker or set LLVQM_LTO_LINKER to its path. Use -fno-host-lto to link without LLVM LTO.")

end LinkTarget

def Program.entryName (p : Program) (r : Runtime) (expression : Option String) : IO String := do
  let entry := string p.details "entry"
  if !entry.isEmpty then return entry
  let some expr := expression | return "block" ++ toString (number p.ir "entry" ((array p.ir "blocks").size-1))
  let text := expr.trimAscii.copy
  let word := (text.takeWhile fun (c : Char) => c.isAlphanum || "_'.".contains c || c.toNat >= 128).copy
  if word == text then return word
  let base := if !word.isEmpty && ((text.drop word.length).front.isWhitespace) then word else "entry"
  return base ++ "@" ++ ((← r.sha expr.toUTF8).take 16).copy

def Program.references (p : Program) : IO (Array Json) := do
  let refs := array p.details "hostReferences"
  let outputs := array p.details "hostOutputs"
  require (refs.size == outputs.size) "callback output count disagrees with the checked host index"
  return refs.mapIdx fun i h => Json.mkObj [
    ("module", field h "module"), ("name", field h "name"), ("out", outputs[i]!)]

def Executable.index (b : Build) (t : LinkTarget) (ir : Json) (p : Program) (policy : Policy) : IO Json := do
  let runtime := if legacyIR ir then "qir/1" else "control/2"
  let mut abi := Json.mkObj [("schema", .str ABI.schema), ("llvqm", .str version), ("runtime", .str runtime)]
  if !legacyIR ir then abi := abi.setObjVal! "lean" (.str leanPin)
  let mut options := Json.mkObj [("level", toJson (policy.level.map ("-O" ++ ·))), ("tune", .str policy.tune),
    ("lto", toJson (b.args.enabled "lto")), ("hostLto", toJson (b.args.enabled "host-lto"))]
  if let some passes := policy.pipeline then options := options.setObjVal! "passes" (toJson passes)
  if !policy.flags.isEmpty then
    options := options.setObjVal! "overrides" (Json.mkObj (policy.flags.toList.map fun (k,v) => (k, .bool v)))
  let entry ← p.entryName b.runtime (b.args.value? "--entry")
  return Json.mkObj [("schema", .str schema), ("target", t.doc), ("abi", abi), ("entry", .str entry),
    ("hosts", .arr (← p.references)), ("optimization", options), ("staticInstructions", toJson (staticSize ir))]

end LLVQM.CLI
