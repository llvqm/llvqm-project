import Driver.VerifyDevice

namespace LLVQM.CLI.Offline
open Lean System

def recheck (r : Runtime) (record : Json) (directory : Option String := none) : Device.Attempt Json := do
  let revision ← rules record
  let phase := string record "globalPhase"
  discard <| Device.theoremFor phase
  let src := field record "input"
  let ir ← validated r src
  let src := src.setObjVal! "ir" ir
  let old := field record "optimization"
  let skip := omitted revision (strings old "passes")
  let control := portableIR ir
  if control then
    require (revision >= 3) "unsupported version 2 build manifest"
    require ((field record "inputs").getObj?.isOk && (field src "locations").getArr?.isOk)
      "incomplete build evidence: missing control inputs or locations"
  else require (!(record.getObjVal? "inputs").isOk) "unexpected control inputs in a version 1 build"
  let bindings := field record "bindings"
  require ((fromJson? (α := IR.Bindings) bindings).isOk) "incomplete build evidence: invalid bindings"
  let names ← devices (strings record "targets")
  let plan ← prepare r src bindings (field record "inputs") names skip
  let expected := if !control && !(old.getObjVal? "rewrites").isOk then without plan.optimization "rewrites"
    else plan.optimization
  Artifact.compareAt expected old
  let items := field record "devices"
  require (Artifact.keys items names.toList) "incomplete device set"
  let location := directory.getD (string record "directory")
  let mut files := #[]
  let mut states := #[]
  let mut pending := none
  for name in names do
    let item := field items name
    let status ← getAs (α := Nat) item "status"
    require (string item "device" == name && (status == 0) == (item.getObjVal? "artifact").isOk)
      "inconsistent device status or artifact"
    if let some s := plan.schedule then
      if (item.getObjVal? "search").isOk then Artifact.compareAt s.record (field item "control") "$.control"
      else require (!(item.getObjVal? "control").isOk) "unexpected device control record"
    else require (!(item.getObjVal? "control").isOk) "unexpected device control record"
    if status == 0 then
      require (!location.isEmpty) "missing artifact directory"
      files := files.push (Device.fileName name phase)
      let act := recheckDevice r (plan.graph ir) bindings item location phase skip revision plan.schedule
      if let .error diag ← liftM (Device.attempt "device" act) then
        if string diag "severity" != "unverified" then throw diag
        if pending.isNone then pending := some diag
    states := states.push status
  for issue in ← getAs (α := Array Json) record "diagnostics" do
    states := states.push (if string issue "severity" == "unverified" then 3 else 1)
  Artifact.compareAt (toJson files) (field record "files")
  let status ← aggregate states
  Artifact.compareAt (toJson status) (field record "status")
  Artifact.compareAt (.str (verdict status)) (field record "verdict")
  if let some diag := pending then throw diag
  return Json.mkObj [("status",toJson status),("files",toJson files),("rechecked",toJson files.size)]

def verifyBuild (r : Runtime) (a : Arguments) : IO UInt32 := do
  a.only ["--directory","--json"]
  a.oneInput
  let mut manifest := Json.null
  let result ← try
      manifest ← ABI.parseStrict (← readText a.input)
      match ← Device.attempt "verify" (recheck r manifest (a.value? "--directory")) with
      | .ok doc => pure doc
      | .error diag =>
        let status := if string diag "severity" == "unverified" then 3 else 1
        pure <| Json.mkObj [("status",toJson status),("error",field diag "message")]
    catch e => pure <| Json.mkObj [("status",toJson 1),("error",.str e.toString)]
  if a.has "--json" then IO.println result.compress
  else if (result.getObjVal? "error").isOk then IO.eprintln (string result "error")
  else
    let n := number result "rechecked"
    IO.println s!"Rechecked {n} file{if n == 1 then "" else "s"}"
    for name in strings manifest "targets" do
      let item := field (field manifest "devices") name
      if number item "status" > 0 then IO.println s!"  {name}  {string item "verdict"}"
    for diag in array manifest "diagnostics" do
      if field diag "device" == .null then IO.println s!"  {string diag "severity"}  {string diag "message"}"
  return (number result "status").toUInt32

end LLVQM.CLI.Offline
