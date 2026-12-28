import Driver.DeviceSearch
import Driver.CommandOptions

namespace LLVQM.CLI
open Lean System

def Arguments.arch (a : Arguments) :=
  let name := a.value "-march" "generic"
  if name == "generic" then "" else name

def Arguments.deviceInputs (a : Arguments) : IO Json := do
  let some raw := a.value? "--inputs" | return .null
  let values ← ABI.parseStrict raw
  checkOption values.getObj?.isOk "--inputs requires a JSON object"
  return values

namespace Device

def budget (policy : Policy) := match policy.level.getD "" with
  | "1" => 4
  | "2" | "s" => 6
  | "3" | "z" => 10
  | _ => 3

def estimate (cost : Json) : String :=
  let score := field (field cost "scores") (toString (number cost "selected"))
  s!"Estimated cost {string score "estimatedCost"}  priority {string cost "priority"}  " ++
    s!"structural order {(nums cost "structuralOrder").toList}  estimated order {(nums cost "estimatedOrder").toList}"

def asIssue (doc : Json) (arch : String) : Issue := Id.run do
  let mut message := string doc "message"
  let code := string doc "code" "llvqm.device"
  let mut context := if field doc "transformed" != .null then field doc "transformed" else Json.mkObj []
  if (field doc "block").getNat?.isOk then
    context := indexed (number doc "block") (number doc "instruction") (Json.mkObj [("stage",.str "input")])
  if !code.startsWith "llvqm.device." && ((context.getObjVal? "block").isOk || number doc "line" > 0) then
    if message.startsWith "block " || message.startsWith "line " || message.startsWith "expanded block " then
      message := String.intercalate ": " ((message.splitOn ": ").drop 1)
  if !arch.isEmpty then
    context := context.setObjVal! "device" (.str arch)
    if !message.startsWith (arch ++ ": ") then message := arch ++ ": " ++ message
  let level := if string doc "severity" == "unverified" then "unverified" else "error"
  return {message,code,level,context,points := (array doc "locations").map jsonPoint,hint := string doc "suggestion"}

def driverOutput {α} (b : Build) (stage : String) (action : Attempt α) : IO α := do
  match ← attempt stage action with
  | .ok out => return out
  | .error issue =>
    b.diagnostics.emit (asIssue issue b.args.arch)
    fail ""

def checkOutput (b : Build) (path : String) : IO Unit := do
  require (path != "-" && !["llq","llc","lean","oq","aq","olean","llqir","llcir"].contains (extension path).toLower)
    "expected a named device output, use -S for intermediate representations"
  for name in names do
    let file := b.runtime.project / "profiles" / (name ++ ".json")
    require (!(← aliases file.toString path)) "cannot overwrite a pinned device profile"
  for file in ← PlacementCost.paths b.args do
    require (!(← aliases file path)) s!"device output conflicts with a directory or input: {path}"

def reportSelection (b : Build) (policy : Policy) : IO Unit := do
  let a := b.args
  b.traceCmd ["device","-march=" ++ a.arch,"-mtune=" ++ policy.tune,policy.label,"--budget",toString (budget policy)]
  if a.has "--inputs" then b.traceCmd ["device","--inputs",(← a.deviceInputs).compress]
  let paths ← PlacementCost.paths a
  if !paths.isEmpty then
    b.traceCmd (["placement","--calibration",paths[0]!,"--noise-model",paths[1]!,"--profile-use",paths[2]!] ++
      (if a.has "--prefer-estimated" then ["--prefer-estimated"] else []))
  if a.has "-###" then b.traceCmd ["verify",a.arch,"readback","isa"]

def validateInput (b : Build) (ir : Json) (bindings : IR.Bindings) (info : SourceMap) : IO Unit := do
  let inputs ← b.args.deviceInputs
  if legacyIR ir then
    require (inputs == .null) "--inputs requires a version 2 device program"
    discard <| b.runtime.assist ir "expand" [("bindings",toJson bindings)]
  else
    discard <| driverOutput b "input" (schedule b.runtime ir (toJson bindings) inputs info none b.args.arch)

private def selected (b : Build) (item : Json) : IO Unit := do
  let search := field item "search"
  let i := number search "selected"
  let row := (array search "candidates")[i]!
  let costs := field row "metrics"
  let scores := (strings search "order").toList.filterMap fun k =>
    if (costs.getObjVal? k).isOk then some s!"{k}={number costs k}" else none
  b.traceCmd (["selected",toString i,"of",toString (number search "tried"),string item "revision"] ++
    scores ++ ["placement"] ++ (nums (field row "plan") "placement").toList.map toString)
  if field search "cost" != .null then b.traceCmd ["placement",estimate (field search "cost")]
  let readout := field (field item "artifact") "readout"
  if readout != .null then b.traceCmd ["readout",readout.compress]

def emit (b : Build) (ir : Json) (info : SourceMap) (policy : Policy)
    (source : Json) (bindings : IR.Bindings) : IO (ByteArray × Files) := do
  let r := b.runtime
  let a := b.args
  reportSelection b policy
  let inputs ← a.deviceInputs
  let control ← if legacyIR ir then pure none else
    some <$> driverOutput b "input" (schedule r ir (.arr #[]) inputs info none a.arch)
  let ctx : Context := {
    model := ← PlacementCost.snapshot a, schedule := control, source := some source,
    costBindings := some bindings, origins := info}
  let opts : SearchOptions := {
    budget := budget policy, objective := if policy.tune == "generic" then "two-qubit" else policy.tune,
    physicalOnly := true}
  let product ← driverOutput b "device" (do device r ir (← profile r a.arch) opts info ctx)
  let item := product.record
  let some image := product.image | do
    let mut issued : Array Json := #[]
    for row in array (field item "search") "candidates" do
      let diag := field row "diagnostic"
      if field row "status" != field item "status" || issued.contains diag then continue
      issued := issued.push diag
      b.diagnostics.emit (asIssue diag a.arch)
    require (!issued.isEmpty) "missing device diagnostic"
    fail ""
  selected b item
  let mut files : Files := {}
  if a.has "-save-temps" then
    let record := updateFields item [("level",policy.numeric),("tune",.str policy.tune)]
    files := files.insert "device.json" ((← Artifact.serialize record true) ++ "\n").toUTF8
    files := files.insert (string (field item "artifact") "file") image.bytes
  return (image.bytes,files)

end Device
end LLVQM.CLI
