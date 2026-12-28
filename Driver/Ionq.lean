import Driver.Readback
import LLVQM.Target.ForteFile

/-! Encode the terminal pulse projection, then decode the proposed
bytes independently and compare with the ordered physical blocks. -/
namespace LLVQM.CLI.Device.Ionq
open Lean

def write (_ : Runtime) (program data : Json) : Attempt ByteArray := do
  let tape ← Forte.terminal program data
  let mut pulses : Array Target.Forte.File.Pulse := #[]
  for op in array tape "pulses" do
    let name := opName op
    let #[angle] := strings op "angles" | fail "invalid Forte pulse"
    let (x,_) ← quantize angle "turn" (name != "zz")
    pulses := pulses.push ⟨name,(opWires op).toList,← floatText x⟩
  return (Target.Forte.File.render (number (field program "flow") "qubits") pulses.toList).toUTF8

private def expected (program : Json) : IO (Json × Array Json) := do
  let ir := field program "flow"
  require (string program "angleUnit" == "radian") "expected exact radians inside the Forte target"
  let mut pulses := #[]
  let mut rounding := #[]
  for block in (array ir "blocks").reverse do
    for op in array block "ops" do
      let name := opName op
      if ["measure","barrier"].contains name then continue
      let #[angle] := strings op "angles" | fail "invalid Forte pulse"
      let msg := "unsupported exact Forte ZZ angle"
      if name == "zz" then
        let (rad,k) ← coefficients angle
        require (rad != 0 || 0 <= k && k <= 1/2) msg
      let (x,entry) ← quantize angle "turn" (["gpi","gpi2"].contains name)
      if name == "zz" then require (0 <= x && x <= 0.25) msg
      rounding := rounding.push entry
      pulses := pulses.push <| Json.mkObj [("name",.str name),("wires",field op "wires"),("turns",field entry "value")]
  return (Json.mkObj [("qubits",field ir "qubits"),("pulses",.arr pulses)],rounding)

private def fields (doc : Json) (names : List String) : IO Unit :=
  require (Artifact.keys doc names) s!"expected only the native IonQ fields {String.intercalate ", " names}"

def read (text : String) (data : Json) : IO Json := do
  let doc ← ABI.parseStrict text
  fields doc ["qubits","gateset","circuit"]
  require (string doc "gateset" == "native" && (field doc "circuit").getArr?.isOk) "expected a native IonQ circuit"
  let n := number doc "qubits"
  require (1 <= n && n <= number data "qubits") "invalid Forte qubit count"
  let mut pulses := #[]
  for gate in array doc "circuit" do
    let i := pulses.size
    let name := string gate "gate"
    let (wires,raw,limit) ← if name == "zz" then do
        fields gate ["gate","targets","angle"]
        let targets := nums gate "targets"
        require (targets.size == 2) s!"expected two ZZ targets at pulse {i}"
        pure (targets,field gate "angle",0.25)
      else do
        require (name == "gpi" || name == "gpi2") s!"unknown native gate at pulse {i}"
        fields gate ["gate","target","phase"]
        pure (#[number gate "target" n],field gate "phase",1.0)
    require (wires.all (· < n) && (Std.HashSet.ofArray wires).size == wires.size) s!"invalid Forte operand at pulse {i}"
    let x ← decimal raw
    require (0 <= x && x <= limit) s!"invalid angle in turns at pulse {i}"
    pulses := pulses.push <| Json.mkObj [("name",.str name),("wires",toJson wires),("turns",← floatJson x)]
  return Json.mkObj [("qubits",toJson n),("pulses",.arr pulses)]

def verify (r : Runtime) (program data : Json) (bytes : ByteArray) (_ : Option Nat) :
    Attempt Projection := do
  let (ideal,rounding) ← expected program
  let text ← utf8 bytes "IonQ"
  let observed ← read text data
  Artifact.compareAt ideal observed
  let mut angles := #[]
  let mut rows := #[]
  for pulse in array observed "pulses" do
    let x ← decimal (field pulse "turns")
    angles := angles.push (← floatText x)
    let op := instruction (opName pulse) (opWires pulse) #[toString (IR.dyadic x)]
    rows := rows.push (Physical.row (rows.size+1) 0 op)
  let tape ← Forte.terminal program data
  let request := Json.mkObj [("program",program),("angles",toJson angles),("text",.str text)]
  Artifact.compareAt tape (← r.checker #["--ionq"] request.compress)
  discard <| inspect r data rows "turn" "readback"
  require (string data "readout" == "wire-order") "unknown Forte result order"
  require ((array tape "output").size == outputWidth (field program "flow")) "wrong Forte public result width"
  let measurements := (array tape "measurements").map fun op =>
    Json.mkObj [("slot",field op "slot"),("wire",toJson (opWires op)[0]!)]
  let readout := Json.mkObj [("encoding",field data "readout"),("output",field tape "output"),
    ("measurements",.arr measurements)]
  return {observed,rounding,readout,checks := ["native","isa","units"]}

end LLVQM.CLI.Device.Ionq
