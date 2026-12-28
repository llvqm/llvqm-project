import Driver.BuildPlan
import Driver.Comparison

/-! Compare one concrete execution, independently of the device verdict.
A version 2 source consumes draws on demand. Reuse just those draws
for the optimized program and its finite schedule. -/
namespace LLVQM.CLI.Offline
open Lean

private def measured (doc : Json) :=
  (array doc "events").filter (fun e => ["measure","reset"].contains (string e "kind"))

def signature (doc : Json) : IO Json := do
  require (string doc "status" == "returned" && !boolean doc "truncated")
    (string doc "message" "incomplete device simulation")
  return .arr #[field doc "bits",field doc "draws",
    .arr ((measured doc).map (fun e => .arr #[field e "kind",field e "bit"]))]

def observe (r : Runtime) (ir inputs : Json) (bindings : IR.Bindings) (limit seed : Nat)
    (supplied : Option (Array Float)) : IO Json := do
  let control := portableIR ir
  let mode := if control then "2" else "1"
  withChannel {cmd := r.exe.toString,args := #["--shot-session",mode],inheritEnv := false} "" fun c => do
    c.send ir.compress
    let row := Json.mkObj [("seed",toJson seed),("shot",toJson 0),
      ("samples",toJson (← supplied.mapM fun xs => xs.mapM floatJson))]
    c.send (Json.mkObj [("inputs",if control then inputs else Json.mkObj []),("bindings",toJson bindings),
      ("maxQubits",toJson limit),("traceLimit",toJson (staticSize ir)),
      ("classicalOnly",.bool false),("row",row)]).compress
    let status ← c.receive
    if string status "status" != "running" then return status
    c.step (staticSize ir)

private def controlShot (r : Runtime) (a : Arguments) (ir optimized : Json)
    (schedule : Device.Schedule) : IO Json := do
  let seed ← a.natural "--seed"
  let limit ← a.natural "--max-qubits" 20
  let bindings ← a.bindings
  let inputs := schedule.inputs
  let supplied ← (a.value? "--samples").mapM samples
  let original ← observe r ir inputs bindings limit seed supplied
  let baseline ← signature original
  let draws ← match supplied with
    | some xs => pure xs
    | none => (measured original).mapM (fun e => doubleValue (field e "sample").compress)
  let selected ← observe r optimized inputs bindings limit 0 draws
  let scheduled ← observe r schedule.graph inputs bindings limit 0 draws
  let selectedSig ← signature selected
  let scheduledSig ← signature scheduled
  let mut ok := baseline == selectedSig && baseline == scheduledSig
  let mut data := Json.mkObj [("samples",.arr (← draws.mapM floatJson)),("original",original),
    ("optimized",selected),("scheduled",scheduled)]
  if a.has "--jit" then
    let jit ← ControlORC.withWorker r {ir := optimized} inputs bindings limit (staticSize optimized) none fun w => do
      w.complete (← w.start 0 0 draws) none
    let seen ← signature jit
    ok := ok && seen == baseline
    data := data.setObjVal! "jit" jit
  return data.setObjVal! "matches" (toJson ok)

def execute (r : Runtime) (d : Diagnostics) (a : Arguments) (src : Json) (p : Plan) : IO Json := do
  let ir := field src "ir"
  if let some schedule := p.schedule then return ← controlShot r a ir p.optimized schedule
  let path ← Debug.Path.create a ir
  let comparison ← Debug.comparePath r d path src {} (a.has "--jit")
  let stages := array comparison "stages"
  let some initial := stages[0]? | fail "missing input comparison"
  let some last := stages.back? | fail "missing final comparison"
  Artifact.compareAt (field last "hash") (field p.optimization "result")
  let mut data := Json.mkObj [("samples",.arr (← path.draws.mapM floatJson)),
    ("original",field (field initial "lean") "result"),("optimized",field (field last "lean") "result"),
    ("matches",field comparison "matches"),("comparison",comparison)]
  if a.has "--jit" then data := data.setObjVal! "jit" (field (field last "jit") "result")
  return data

end LLVQM.CLI.Offline
