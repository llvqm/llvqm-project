import Driver.DeviceFailure
import Driver.Structured

/-! A version 2 schedule is constructed by the separate checker, including
the unsampled arms. Keep terminator sites as well as operation sites. -/
namespace LLVQM.CLI.Device
open Lean

structure Schedule where
  ir : Json
  inputs : Json
  labels : Array Nat
  sites : Array (Array Nat)
  returns : Std.HashSet Nat
  graph : Json
  record : Json
  deriving Inhabited

def inputIssue (ir : Json) (lines : SourceMap) (reason arch : String) (kind := "control")
    (site : Option Address := none) : Json := Id.run do
  let site := site <|> controlPosition ir reason
  let cycle := reason.contains "cycle on edge"
  let code := if reason.contains "uint[64]" then "range" else if cycle then "cycle" else kind
  let message := if cycle then reason ++ s!" (entry block {number ir "entry"})" else reason
  let message := if arch == "" then message else arch ++ ": " ++ message
  let doc := diagnostic ("llvqm.device." ++ code) message "" "error"
  let some (i,j) := site | return doc.setObjVal! "locations" (.arr #[])
  return (indexed i j doc).setObjVal! "locations" (.arr (lines.known i j))

-- Only build a shared schedule if some requested target can use it.
-- The later search still checks each pinned profile independently.
private def requireCapacity (r : Runtime) (ir : Json) (targets : Array String) : Attempt Unit := do
  require (!targets.isEmpty) "expected a device target"
  let mut errors := #[]
  for name in targets do
    let check : IO Unit := do checkCapacity ir (← profile r name)
    match ← check.toBaseIO with
    | .ok _ => return
    | .error e => errors := errors.push e.toString
  throw (explain "input" (String.intercalate " / " errors.toList))

def schedule (r : Runtime) (ir bindings inputs : Json) (lines : SourceMap)
    (targets : Array String) (source : Option Json := none) : Attempt Schedule := do
  let arch := String.intercalate ", " targets.toList
  if hostIR ir then
    for block in array ir "blocks" do
      if let some j := (array block "ops").findIdx? (string · "op" == "host") then
        let i := number block "id"
        let msg := s!"block {i}, instruction {j}: host-only control cannot run on a device. " ++
          "Use a local executable for Lean host calls."
        throw (inputIssue ir lines msg arch "host" (some (i,j)))
    fail "expected portable control for device output"
  requireCapacity r ir targets
  let inputs := if inputs == .null then Json.mkObj [] else inputs
  require inputs.getObj?.isOk "--inputs requires a JSON object"
  let req := Json.mkObj [("program",ir),("inputs",inputs),("bindings",bindings)]
  let plan ← match ← (r.checker #["--device2"] req.compress).toBaseIO with
    | .ok doc => pure doc
    | .error e =>
      let msg := e.toString
      if msg.contains "limit exceeded" &&
          ["device decision","native schedule","range analysis"].any (fun s => msg.contains s) then
        unknown (if arch.isEmpty then msg else arch ++ ": " ++ msg) "input"
      throw (inputIssue ir lines msg arch)
  let blocks := array plan "blocks"
  let graph := updateFields (circuitFlow (number ir "qubits") blocks (outputWidth ir))
    [("registers",field ir "registers"),("params",field ir "params"),("coefficients",field ir "coefficients")]
  let labels := nums plan "labels"
  let sites ← getAs (α := Array (Array Nat)) plan "sites"
  require (labels.size == blocks.size && sites.size == blocks.size) "invalid device labels"
  for row in sites, b in blocks do
    require (row.size == (array b "ops").size+1) "invalid device instruction positions"
  let orig := source.getD ir
  let doc := Json.mkObj [("schema",.str "llvqm.device-control/1"),("source",.str (← r.irDigest orig)),
    ("optimized",.str (← r.irDigest ir)),("inputs",inputs),("bindings",bindings),
    ("nativeSchedule",.str (← r.irDigest graph)),("labels",toJson labels),("sites",toJson sites),
    ("ranges",field plan "ranges")]
  let returns := Std.HashSet.ofArray <| (array ir "blocks").filterMap fun block =>
    if string (field block "term") "op" == "return" then some (number block "id") else none
  return ⟨orig,inputs,labels,sites,returns,graph,doc.setObjVal! "hash" (.str (← r.irDigest doc))⟩

def Schedule.positions (s : Schedule) (lines : SourceMap) : SourceMap := Id.run do
  let mut origins := ({} : Origins)
  for i in [:s.sites.size] do
    for k in s.sites[i]!, j in [:s.sites[i]!.size] do
      if let some points := lines.origins[(s.labels[i]!,k)]? then origins := origins.insert (i,j) points
  return {origins}

private def affectedExits (s : Schedule) (lines : SourceMap) (issue : Json) : Json := Id.run do
  let mut seen : Std.HashSet (String × Nat × Nat) := {}
  let mut points := #[]
  let mut result := issue
  let blocks := array s.graph "blocks"
  for b in blocks, i in [:blocks.size] do
    if field b "test" != toJson (-1 : Int) then continue
    let j := (array b "ops").size
    if result == issue then
      result := updateFields (indexed i j issue)
        [("message",.str s!"block {i}, instruction {j}: {string issue "message"}"),
         ("suggestion",.str "Use the same distinct measurement slots on every Kingston return.")]
    for pt in lines.known i j do
      let key := (string pt "file",number pt "line",number pt "column")
      if !seen.contains key then
        seen := seen.insert key
        points := points.push pt
  if let some first := points[0]? then
    result := updateFields result [("locations",.arr points),("line",field first "line")]
  return result

private def translate (s : Option Schedule) (device : String) (lines original : SourceMap)
    (issue : Json) : Json := Id.run do
  let mut diag := issue
  if let some plan := s then
    if device == "kingston" && string issue "code" == "readback" &&
        (string issue "message").startsWith "classical output assignment is outside the pinned ISA" then
      diag := affectedExits plan lines issue
  let .ok i := (field diag "block").getNat? | return diag
  let .ok j := (field diag "instruction").getNat? | return diag
  let mut label := i
  let mut index := j
  if let some plan := s then
    let some id := plan.labels[i]? | return diag
    let some k := plan.sites[i]![j]? | return diag
    label := id
    index := k
    if ["branch","nested"].contains (string diag "code") && plan.returns.contains id &&
        (field (array plan.graph "blocks")[i]! "test").getNat?.isOk then
      let message := s!"block {i}, instruction {j}: {device} requires direct measurement bits for this output. " ++
        "Computing the return value would require conditional execution."
      let suggestion := "Return the same distinct measured bits in order on every path, " ++
        "then compute the value after the shot."
      diag := updateFields diag [("code",.str "computed-output"),("message",.str message),("suggestion",.str suggestion)]
  let points := original.atIndex label index
  if let #[pt] := points then
    label := number pt "block" label
    index := number pt "instruction" index
    diag := indexed label index diag
  else
    let pos := indexed label index (Json.mkObj [("stage",.str "optimized")])
    diag := (without (without diag "block") "instruction").setObjVal! "transformed" pos
  let msg := string diag "message"
  let start := s!"block {i}, instruction {j}: "
  if msg.startsWith start then
    diag := diag.setObjVal! "message" (.str (s!"block {label}, instruction {index}: " ++ (msg.dropPrefix start).copy))
  return diag

def locateReport (s : Option Schedule) (lines original : SourceMap) (report : Json) : Json :=
  let rows := (array report "candidates").map fun row =>
    if number row "status" == 0 then row else
      let issue := translate s (string report "device") lines original (field row "diagnostic")
      updateFields row [("diagnostic",issue),("reason",field issue "message")]
  report.setObjVal! "candidates" (.arr rows)

end LLVQM.CLI.Device
