import Driver.DeviceLower
import Driver.Kingston
import Driver.Ionq
import Driver.H2

/-! Keep immutable bytes together with their receipts. Only the selected
and independently reconstructed image can reach the output transaction. -/
namespace LLVQM.CLI.Device
open Lean System

def suffix (name : String) := match name with
  | "kingston" => ".qasm"
  | "forte" => ".json"
  | "h2" => ".bc"
  | _ => ""

def fileName (name phase : String) := name ++ (if phase == "projective" then ".projective" else "") ++ suffix name

def units (name : String) := match name with
  | "kingston" => "physical OpenQASM gates"
  | "forte" => "native IonQ pulses"
  | "h2" => "H2 QIR calls before vendor optimization"
  | _ => ""

structure Image where
  bytes : ByteArray
  receipt : Json
  deriving Inhabited

def verifyImage (r : Runtime) (program data : Json) (bytes : ByteArray) (rules : Option Nat := none)
    (tools : Option Json := none) : Attempt Json := do
  unless field program "device" == field data "device" && field program "revision" == field data "revision" do
    unknown "missing or mismatched target identity" "readback"
  let projection ← match string data "device" with
    | "kingston" => Kingston.verify r program data bytes rules
    | "forte" => Ionq.verify r program data bytes rules
    | "h2" => H2.verify r program data bytes rules tools
    | _ => unknown "unknown device codec" "readback"
  projection.receipt r program bytes

def stageImage (r : Runtime) (program data : Json) : Attempt Image := do
  let bytes ← match string data "device" with
    | "kingston" => Kingston.write r program data
    | "forte" => Ionq.write r program data
    | "h2" => H2.write r program data
    | _ => unknown "unknown device codec" "readback"
  return ⟨bytes,← verifyImage r program data bytes⟩

def recheckImage (r : Runtime) (program data receipt : Json) (path : FilePath) (rules : Option Nat) :
    Attempt Json := do
  let info ← path.symlinkMetadata.toBaseIO
  require (info.toOption.any (·.type == .file) && path.fileName == some (string receipt "file"))
    "missing or unexpected artifact path"
  let bytes ← IO.FS.readBinFile path
  require ((← r.sha bytes) == string receipt "sha256" &&
    (← Artifact.digest r program) == string receipt "targetHash") "stale artifact or target representation"
  let doc ← verifyImage r program data bytes rules (some (field receipt "tools"))
  Artifact.compareAt doc (without receipt "file")
  return doc

def metrics (name : String) (ir : Json) (objective : String) (rules : Option Nat := none) : Json := Id.run do
  let base := (costOf ir).metrics ir objective
  if oldRouting rules || name == "h2" then return base
  let counted := if name == "forte" then ["gpi","gpi2"] else ["sx","x"]
  let mut pulses := 0
  for b in array ir "blocks" do
    for op in array b "ops" do if counted.contains (opName op) then pulses := pulses+1
  return base.setObjVal! "pulses" (toJson pulses)

def transformation (r : Runtime) (ir bindings data plan result : Json) : IO Json := do
  let mut fields := Json.mkObj []
  for (key,doc) in [("source",ir),("bindings",bindings),("profile",data),("proposal",plan),
      ("transformation",result),("target",field result "program"),("equivalence",field result "equivalence")] do
    fields := fields.setObjVal! key (.str (← Artifact.digest r doc))
  return fields

def evidence (r : Runtime) (ir bindings data plan result receipt : Json) (phase : String) : Attempt Json := do
  coverage result data plan (field result "optimized") phase
  let mut fields := updateFields (← transformation r ir bindings data plan result)
    [("artifact",field receipt "sha256"),("readback",field receipt "readbackHash")]
  if field receipt "tools" != .null then
    fields := fields.setObjVal! "tools" (.str (← Artifact.digest r (field receipt "tools")))
  require (field fields "target" == field receipt "targetHash" && field receipt "device" == field data "device" &&
    field receipt "revision" == field data "revision") "file does not belong to the checked target"
  return Json.mkObj [("fields",fields),("sha256",.str (← Artifact.digest r fields))]

end LLVQM.CLI.Device
