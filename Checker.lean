import LLVQM.Request
import LLVQM.Grouping
import LLVQM.ClassicalIR
import LLVQM.Control.Backend
import LLVQM.Control.Device
import LLVQM.ISA
import LLVQM.Target.ForteFile
import LLVQM.Target.H2File
import LLVQM.Target.KingstonFile
import LLVQM.Target.Standalone

/-! The checker accepts data only. Its operations either decide a verdict or
    return a circuit that is used without another check. Keep the source
    language, simulator and proposal previews in Main.lean: importing them
    here would add them to the code every verdict depends on. -/
open LLVQM Lean

private structure Request where
  action : String
  flow : Flow
  passes : Option (List String) := none
  bindings : IR.Bindings := []
  device : Option String := none
  revision : Option String := none
  placement : Option (List Nat) := none
  capacity : Option Nat := none
  entries : Option (List (List Nat)) := none
  initialZero : Option Bool := none
  phaseSpare : Option Bool := none
  projectivePrefix : Option Nat := none
  graph : Option Routing.Graph := none
  alternate : Option Bool := none
  hints : Option (Array (List Routing.Hint)) := none
  rules : Option Nat := none
  deriving FromJson

private def knownRules (rules : Option Nat) : LLVQM.Result Nat := do
  let rules := rules.getD Routing.currentRules
  unless 1 ≤ rules && rules ≤ Routing.currentRules do throw "unknown version of the build rules"
  return rules

private def check (input : String) : LLVQM.Result String := do
  let r : Request ← readRequest input
  let p ← r.flow.validate
  let rules ← knownRules r.rules
  match r.action with
  | "check" => return p.render
  | "checkClassical" => return (← LLC.checkIR p).render
  | "structure" => return (toJson (← Routing.structured p rules)).compress
  | "native" | "pipeline" | "projectivePipeline" =>
    let some placement := r.placement | throw "missing placement"
    let some graph := r.graph | throw "missing routing graph"
    let some hints := r.hints | throw "missing routing proposal"
    let some device := r.device | throw "missing device"
    let some revision := r.revision | throw "missing revision"
    let s : Target.Check.Proposal := {
      placement, graph, hints, device, revision, rules
      phaseSpare := r.phaseSpare.getD false
      bindings := r.bindings
      passes := if r.action == "native" then [] else r.passes.getD p.defaultPasses
      alternate := r.alternate.getD false
      initialZero := r.initialZero.getD false }
    if r.action == "projectivePipeline" then
      if s.phaseSpare then throw "projective output cannot allocate a phase wire"
      return (← Target.Projective.rebuild p s (r.projectivePrefix.getD 0)).json.compress
    return (← Target.Check.rebuild p s).json.compress
  | "route" =>
    let some labels := r.placement | throw "missing placement"
    let some graph := r.graph | throw "missing routing graph"
    let some hints := r.hints | throw "missing routing proposal"
    let some device := r.device | throw "missing device"
    let some revision := r.revision | throw "missing revision"
    return (toJson (← Routing.route p device revision labels graph hints)).compress
  | "targetIR" =>
    let device := r.device.getD ""
    let revision := r.revision.getD ""
    if device.isEmpty || revision.isEmpty then throw "missing device or revision"
    return (toJson (Target.identity p device revision)).compress
  | "place" =>
    let some labels := r.placement | throw "missing placement"
    let some capacity := r.capacity | throw "missing capacity"
    let some device := r.device | throw "missing device"
    let some revision := r.revision | throw "missing revision"
    if device.isEmpty || revision.isEmpty then throw "missing device or revision"
    return (toJson (← Placement.place p device revision labels capacity r.entries)).compress
  | "opt" => return (← p.optimize (r.passes.getD p.defaultPasses)).render
  | "group-wires" =>
    let (grouped, order) ← p.groupWires
    return (Json.mkObj [("flow", toJson grouped.flow), ("order", toJson order)]).compress
  | "kingston" => return (← LLVQM.OpenQASM.kingston p r.bindings).render
  | "bind" => return (← p.bindAngles r.bindings).render
  | "reducePeriods" => return (← p.reducePeriods).render
  | "lower" => return (← p.numeric r.bindings).render
  | _ => throw "unknown checker operation"

private def checkISA (input : String) : LLVQM.Result String := do
  let doc ← Json.parse input
  let rows ← doc.getObjValAs? (List LLVQM.OpenQASM.ISA.Row) "rows"
  return (← LLVQM.OpenQASM.ISA.inspect (← doc.getObjVal? "target") rows).compress

/-- The text of an IonQ file, its numbers in order, and the exact target. -/
private structure IonQFile where
  program : Target.Program
  angles : List String
  text : String
  deriving FromJson

private def checkIonQ (input : String) : LLVQM.Result String := do
  let r : IonQFile ← fromJson? (← Json.parse input)
  return (toJson (← Target.Forte.File.check r.program r.angles r.text)).compress

/-- The text of an OpenQASM file, a decimal for each exact angle, the exact
    target, and the version of the rules for its branch structure. -/
private structure KingstonFile where
  program : Target.Program
  angles : List (String × String)
  text : String
  rules : Option Nat := none
  deriving FromJson

/-- Return the register layout, which the driver needs to read the results. -/
private def checkKingston (input : String) : LLVQM.Result String := do
  let r : KingstonFile ← fromJson? (← Json.parse input)
  let d ← Target.Kingston.File.check r.program r.angles r.text (← knownRules r.rules)
  return (toJson d.layout).compress

/-- The text of an H2 module, a decimal for each exact angle, and the exact target. -/
private structure H2File where
  program : Target.Program
  angles : List (String × String)
  text : String
  deriving FromJson

/-- Return the number of static results. -/
private def checkH2 (input : String) : LLVQM.Result String := do
  let r : H2File ← fromJson? (← Json.parse input)
  return (toJson (← Target.H2.File.check r.program r.angles r.text).results).compress

def main (args : List String) : IO UInt32 := do
  try
    let run ← match args with
      | [] => pure check
      | ["--plan2"] => pure Control.Backend.request
      | ["--device2"] => pure Control.Device.request
      | ["--export2"] => pure Control.Export.request
      | ["--llqir2"] => pure fun text => do return (← Control.readIR text).render
      | ["--llcir2"] => pure fun text => do return (← Control.readClassical text).val.render
      | ["--isa"] => pure checkISA
      | ["--ionq"] => pure checkIonQ
      | ["--kingston"] => pure checkKingston
      | ["--h2"] => pure checkH2
      | _ => throw (IO.userError "usage: llvqm-checker [--plan2|--device2|--export2|--llqir2|--llcir2|--isa|--ionq|--kingston|--h2] < input.json")
    IO.println (← IO.ofExcept (run (← (← IO.getStdin).readToEnd)))
    return 0
  catch e =>
    IO.eprintln e.toString
    return 1
