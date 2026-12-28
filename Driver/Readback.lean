import Driver.DeviceIsa

namespace LLVQM.CLI.Device
open Lean

structure Projection where
  observed : Json
  rounding : Array Json
  checks : List String
  readout : Json := .null
  tools : Json := .null
  deriving Inhabited

def utf8 (data : ByteArray) (kind : String) : IO String := do
  let some text := String.fromUTF8? data | fail s!"invalid {kind} text"
  return text

def decimal (value : Json) : IO Float := do
  let .num n := value | fail "expected a numeric angle"
  Artifact.numeric n

def rounded (op : Json) : IO (Json × Array Json) := do
  let mut angles := #[]
  let mut entries := #[]
  for angle in strings op "angles" do
    let (_,entry) ← quantize angle "radian"
    angles := angles.push (field entry "value")
    entries := entries.push entry
  return (op.setObjVal! "angles" (.arr angles),entries)

/-- Supply each distinct decimal once in graph order. The checker
reconstructs the entire file against the target and these proposals. -/
def angleProposals (ir : Json) (format : Float → IO String) : IO Json := do
  let mut seen : Std.HashSet String := {}
  let mut result := #[]
  for block in array ir "blocks" do
    for op in array block "ops" do
      for angle in strings op "angles" do
        if seen.contains angle then continue
        seen := seen.insert angle
        result := result.push (angle,← format (← quantize angle "radian").1)
  return toJson result

def Projection.receipt (p : Projection) (r : Runtime) (program : Json) (bytes : ByteArray) : IO Json := do
  require (p.checks.contains "isa" && !p.checks.isEmpty) "missing device checks"
  let checks := Json.mkObj (("readback" :: p.checks).map (fun k => (k,.str "checked")))
  let doc := Json.mkObj [("device",field program "device"),("revision",field program "revision"),
    ("readout",p.readout),("targetHash",.str (← Artifact.digest r program)),
    ("readbackHash",.str (← Artifact.digest r p.observed)),("sha256",.str (← r.sha bytes)),
    ("size",toJson bytes.size),("rounding",.arr p.rounding),("checks",checks)]
  return if p.tools == .null then doc else doc.setObjVal! "tools" p.tools

end LLVQM.CLI.Device
