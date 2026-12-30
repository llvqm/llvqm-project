import Driver.DeviceDriver

namespace LLVQM.CLI.Offline
open Lean

def schema := "llvqm.build/4"

def rules (record : Json) : IO Nat := do
  match string record "schema" with
  | "llvqm.build/1" =>
    require ((record.getObjVal? "globalPhase").isOk)
      ("llvqm.build/1 lacks phase evidence. For a v0.1.0 manifest, use the v0.1.0 verify-build command " ++
       "with the original artifacts. For newer builds, restore the complete manifest.")
    return 1
  | "llvqm.build/2" => return 2
  | "llvqm.build/3" => return 3
  | "llvqm.build/4" => return 4
  | _ => fail "invalid build schema"

def omitted (revision : Nat) (passes : Array String) : Array String :=
  if revision >= 3 then #[] else if passes.any foldPasses.contains then (foldPasses.drop 2).toArray else foldPasses.toArray

def devices (names : Array String) : IO (Array String) := do
  if names == #["all"] then return Device.names.toArray
  require (!names.isEmpty && names.all Device.names.contains && (Std.HashSet.ofArray names).size == names.size)
    "specify all or distinct devices from kingston, forte, h2"
  return names

def aggregate (states : Array Nat) : IO Nat := do
  require (!states.isEmpty && states.all ([0,1,3].contains ·)) "incomplete device verdicts"
  return if states.contains 1 then 1 else if states.contains 3 then 3 else 0

def verdict (status : Nat) := if status == 0 then "checked" else if status == 1 then "failed" else "unverified"

def result (states : Array Nat) (record : Json) : IO Json := do
  let status ← aggregate states
  return updateFields record [("status",toJson status),("verdict",.str (verdict status))]

structure Plan where
  optimized : Json
  optimization : Json
  timings : Array Json
  lines : SourceMap
  schedule : Option Device.Schedule := none
  deriving Inhabited

def Plan.graph (p : Plan) (ir : Json) := (p.schedule.map (·.graph)).getD ir

def prepare (r : Runtime) (src bindings inputs : Json) (targets : Array String)
    (skip : Array String := #[]) (warn : Option (Diagnostics × Arguments) := none) : Device.Attempt Plan := do
  let ir := field src "ir"
  let control := portableIR ir
  let info := SourceMap.fromRows (array src "locations")
  let mut schedule := none
  if control then
    schedule := some (← Device.schedule r ir bindings inputs info targets)
  else require (inputs == .null) "--inputs requires a version 2 device program"
  if let some (d,a) := warn then
    let graph := (schedule.map (·.graph)).getD ir
    let positions := (schedule.map (·.positions info)).getD info
    warnPrograms r d a #[{ir := graph,owner := string src "name"}] false (some #[positions])
  let passes := (← defaultPasses r ir true).filter (!skip.contains ·)
  let steps ← Optimize.steps r ir passes
  let mut optimized := ir
  let mut origins := if control then info else ({} : SourceMap)
  for step in steps do
    origins ← origins.advance r optimized step.ir step.event
    optimized := step.ir
  let records := steps.map (·.event)
  Artifact.compareAt optimized (← Optimize.replay r ir records)
  let optimization := Json.mkObj [("before",(costOf ir).metrics ir),("after",(costOf optimized).metrics optimized),
    ("passes",toJson passes),("trace",.arr records),("replay",.str "checked"),("rewrites",.arr origins.changes),
    ("result",.str (← r.irDigest optimized))]
  if control && optimized != ir then
    schedule := some (← Device.schedule r optimized bindings inputs origins targets (some ir))
  return {optimized,optimization,timings := steps.map Device.timing,lines := if control then origins else info,schedule}

def validated (r : Runtime) (src : Json) : IO Json := do
  let raw := field src "ir"
  let ir ← if portableIR raw then r.control raw.compress false else r.kernel raw
  Artifact.compareAt (.str (← r.irDigest ir)) (field src "hash") "$.input.hash"
  r.checkFamily src
  return ir

end LLVQM.CLI.Offline
