import Driver.H2Read
import Driver.Readback

namespace LLVQM.CLI.Device.H2
open Lean

private def llvmVersion (tool : String) : IO String := do
  let info ← LLVM.invoke (← LLVM.tool tool) #["--version"]
  for line in info.splitOn "\n" do
    if let [_,rest] := line.splitOn "LLVM version " then
      let value := (rest.takeWhile (fun c : Char => !c.isWhitespace)).copy
      if !value.isEmpty then return value
  fail s!"cannot determine {tool} version"

/-- A native receipt names the actual verifier and the profile it
implements. Old receipts bind the upstream Python validator instead.
The LLVM identifiers must match before decoding either kind of file. -/
def versions (data : Json) (recorded : Option Json := none) : Attempt Json := do
  unless string data "format" == "QIR 2.0/quantinuum-qircheck 0.9.0" do
    unknown "unrecognized H2 validator profile" "readback"
  let legacy := recorded.any (fun doc => (doc.getObjVal? "quantinuum-qircheck").isOk)
  let mut versions := if legacy then Json.mkObj [("quantinuum-qircheck",.str "0.9.0")]
    else Json.mkObj [("llvqm-h2-readback",.str "1"),("quantinuum-qircheck-profile",.str "0.9.0")]
  for name in ["llvm-as","opt","llvm-dis"] do
    let version ← (llvmVersion name).toBaseIO
    match version with
    | .ok value => versions := versions.setObjVal! name (.str value)
    | .error e => unknown e.toString "readback"
  if let some doc := recorded then
    require (Artifact.keys doc ((Artifact.entries versions).map Prod.fst) &&
      (Artifact.entries doc).all (fun (_,v) => v.getStr?.toOption.any (!·.isEmpty)))
      "invalid tool versions in artifact receipt"
    for (k,v) in Artifact.entries versions do
      if field doc k != v then
        unknown s!"{k} version differs: recorded {string doc k}, installed {string versions k}" "readback"
  return versions

private def source (program data : Json) : IO String := do
  require (string program "device" == "h2" && field program "revision" == field data "revision" &&
    string program "angleUnit" == "radian") "expected an H2 target with exact radian angles"
  QIR.render (field program "flow") (h2 := true)

def write (_ : Runtime) (program data : Json) : Attempt ByteArray := do
  if let .error e ← (LLVM.tool "llvm-as").toBaseIO then unknown e.toString "readback"
  LLVM.assemble (← source program data)

private def expected (ir : Json) : IO (Json × Array Json) := do
  let mut blocks := #[]
  let mut entries := #[]
  let mut results := 0
  for b in array ir "blocks" do
    let mut ops := #[]
    for op in array b "ops" do
      let (actual,items) ← rounded op
      ops := ops.push actual
      entries := entries ++ items
      if opName op == "measure" then results := results+1
    blocks := blocks.push (b.setObjVal! "ops" (.arr ops))
  return (Json.mkObj [("blocks",.arr blocks),("qubits",field ir "qubits"),
    ("results",toJson results),("width",toJson (outputWidth ir))],entries)

private def check (r : Runtime) (data observed : Json) : Attempt Unit := do
  let qubits := number observed "qubits"
  require (qubits <= number data "qubits") "H2 qubit capacity exceeded"
  let mut blocks := #[]
  for b in array observed "blocks" do
    let mut ops := #[]
    for op in array b "ops" do
      let mut args := #[]
      for arg in array op "angles" do args := args.push (toString (IR.dyadic (← decimal arg)))
      if opName op == "measure" then
        require (number op "slot" < number observed "results") "H2 result address out of range"
      ops := ops.push (op.setObjVal! "angles" (toJson args))
    blocks := blocks.push (b.setObjVal! "ops" (.arr ops))
  let graph := circuitFlow qubits blocks (number observed "width")
  discard <| r.kernel graph
  discard <| inspect r data (nativeRows graph .null) "radian" "readback"

def verify (r : Runtime) (program data : Json) (bytes : ByteArray) (_ : Option Nat)
    (recorded : Option Json := none) : Attempt Projection := do
  let tools ← versions data recorded
  let ir := field program "flow"
  let (ideal,rounding) ← expected ir
  let observed ← read (← LLVM.disassemble bytes)
  Artifact.compareAt ideal observed
  let text ← source program data
  let angles ← angleProposals ir (fun x => pure (scientific x))
  let request := Json.mkObj [("program",program),("angles",angles),("text",.str text)]
  Artifact.compareAt (field observed "results") (← r.checker #["--h2"] request.compress)
  if (← LLVM.assemble text) != bytes then
    unknown "the H2 bitcode differs from what this llvm-as writes for the checked text" "readback"
  check r data observed
  return {observed,rounding,tools,checks := ["llvm","qirVersion","h2","isa"]}

end LLVQM.CLI.Device.H2
