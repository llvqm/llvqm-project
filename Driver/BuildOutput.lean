import Driver.BuildPlan

namespace LLVQM.CLI.Offline
open Lean System

structure Batch where
  doc : Json
  diagnostics : Array Json := #[]
  states : Array Nat := #[]
  timings : Array Json := #[]
  emitted : Nat := 0

def failureCode (issue : Json) : Nat := if string issue "severity" == "unverified" then 3 else 1

def Batch.failure (b : Batch) (issue : Json) : Batch :=
  {b with states := b.states.push (failureCode issue), diagnostics := b.diagnostics.push issue}

def Batch.put (b : Batch) (k : String) (v : Json) : Batch := {b with doc := b.doc.setObjVal! k v}

def Batch.finish (b : Batch) : IO Json := do
  result b.states (b.doc.setObjVal! "diagnostics" (.arr b.diagnostics))

private def fileError (stage : String) (e : IO.Error) : Json :=
  Device.diagnostic stage e.toString "Check the file path and permissions." "error"

def check {α} (stage : String) (action : Device.Attempt α) : IO (Except Json α) := do
  try action.run
  catch e =>
    if ["input","output"].contains stage && !(e matches .userError ..) then
      return .error (fileError stage e)
    let issue := Device.explain stage e.toString (e matches .noFileOrDirectory ..)
    if stage == "simulation" && string issue "code" == "simulation" then
      return .error (issue.setObjVal! "suggestion" (.str "Check the draws, simulation width, bindings and local LLVM tools."))
    return .error issue

private def publish (r : Runtime) (folder : FilePath) (name : String)
    (o : Device.SearchOptions) (item : Device.Product) : IO Unit := do
  let some image := item.image | return
  let receipt := field item.record "artifact"
  let file := Device.fileName name o.phase
  require (string receipt "file" == file) "unexpected artifact name"
  let dest := folder / file
  adjacentTemp dest fun dir => do
    let staged := dir / "candidate"
    newFile staged image.bytes
    let bytes ← IO.FS.readBinFile staged
    require (bytes == image.bytes && (← r.sha bytes) == string receipt "sha256")
      "staged bytes changed after verification"
    IO.FS.rename staged dest

private def failed (name : String) (issue : Json) : Device.Product :=
  {record := Json.mkObj [("device",.str name),("verdict",field issue "severity"),
    ("status",toJson (failureCode issue)),("diagnostics",.arr #[issue])]}

/-- Each target has an independent search, verification and publication.
An unavailable adapter cannot cancel a successful file for another target. -/
def Batch.devices (b : Batch) (r : Runtime) (root : FilePath) (o : Device.SearchOptions)
    (model : Json) (plan : Plan) : IO Batch := do
  let folder ← try
      IO.FS.createDirAll root
      let dir := (← IO.FS.realPath root) / ("run-" ++ hexString (← IO.getRandomBytes 12))
      IO.FS.createDir dir
      pure dir
    catch e => return b.failure (fileError "output" e)
  let ir := field (field b.doc "input") "ir"
  let ctx : Device.Context := {
    model, schedule := plan.schedule, origins := if plan.schedule.isSome then plan.lines else {}}
  let mut batch := b.put "directory" (.str folder.toString)
  let mut items := Json.mkObj []
  let mut files := #[]
  for name in strings b.doc "targets" do
    let attempt ← check "device" do
      let product ← Device.device r ir (← Device.profile r name) o plan.lines ctx
      publish r folder name o product
      pure product
    let product := match attempt with
      | .ok product => product
      | .error issue => failed name issue
    let item := product.record
    let code := number item "status"
    items := items.setObjVal! name item
    batch := {batch with states := batch.states.push code, timings := batch.timings ++ product.timings}
    if code == 0 then
      files := files.push (string (field item "artifact") "file")
    else
      for diag in array item "diagnostics" do
        if failureCode diag == code then
          batch := {batch with diagnostics := batch.diagnostics.push (diag.setObjVal! "device" (.str name))}
  batch := (batch.put "devices" items).put "files" (toJson files)
  if files.isEmpty then
    try
      IO.FS.removeDir folder
      batch := batch.put "directory" .null
    catch e => batch := batch.failure (fileError "output" e)
  return batch

end LLVQM.CLI.Offline
