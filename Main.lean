import LLVQM
import LLVQM.IR.Rules
import LLVQM.ISA
import LLVQM.Target
import LLVQM.Target.Model
import LLVQM.Placement
import LLVQM.Target.Phase
import LLVQM.Routing
import LLVQM.Target.Kingston
import LLVQM.Target.Forte
import LLVQM.Target.H2
import Lean

open LLVQM Lean

/-- Inspect resolved module headers before elaborating project code. This
    enforces a dependency boundary; it is not a sandbox for Lean programs. -/
private partial def visit (mod : Name) (chain : String) (stdlib : System.FilePath)
    (seen : NameSet) : IO NameSet := do
  if seen.contains mod then return seen
  let path := s!"{chain} → {mod}"
  if mod.getRoot == `Mathlib then throw (IO.userError s!"mathlib dependency: {path}")
  let file ← findOLean mod
  let mut done := seen.insert mod
  if file.toString.startsWith (stdlib.toString ++ "/") then return done
  unless ← file.pathExists do throw (IO.userError s!"unresolved module: {path}")
  let (info, _) ← readModuleData file
  for imp in info.imports do
    done ← visit imp.module path stdlib done
  return done

private def preflight (source file : String) : IO Unit := do
  let sysroot ← findSysroot
  initSearchPath sysroot
  let (imports, _, messages) ← Lean.Elab.parseImports source file
  if messages.hasErrors then throw (IO.userError s!"{file}: invalid import header")
  let mut done : NameSet := {}
  for imp in imports do
    done ← visit imp.module file (← getLibDir sysroot) done

private structure Request where
  action : String
  flow : Flow
  passes : List String := ["x","cx","ccx","merge-rz"]
  samples : List Float := []
  shots : Option (Array (Array Float)) := none
  bindings : IR.Bindings := []
  maxQubits : Nat := 20
  device : Option String := none
  revision : Option String := none
  placement : Option (List Nat) := none
  capacity : Option Nat := none
  entries : Option (List (List Nat)) := none
  initialZero : Option Bool := none
  graph : Option Routing.Graph := none
  alternate : Option Bool := none
  hints : Option (Array (List Routing.Hint)) := none
  deriving FromJson

private def kernel (input : String) : LLVQM.Result String := do
  let r : Request ← fromJson? (← Json.parse input)
  let p ← r.flow.validate
  match r.action with
  | "check" => return p.render
  | "structure" => return (toJson (← Routing.structured p)).compress
  | "native" =>
    let some labels := r.placement | throw "missing placement"
    let some graph := r.graph | throw "missing routing graph"
    let some hints := r.hints | throw "missing routing proposal"
    let some device := r.device | throw "missing device"
    let some revision := r.revision | throw "missing revision"
    let alternate := r.alternate.getD false
    let backend ← match device with
      | "kingston" => pure (Target.Kingston.backend alternate)
      | "forte" => pure (Target.Forte.backend alternate)
      | "h2" => pure (Target.H2.backend alternate)
      | _ => throw s!"no physical backend for {device}"
    let result ← Target.Native.compile p r.bindings backend device revision labels graph
      (r.initialZero.getD false) hints
    if device == "forte" then
      let tape ← Target.Forte.terminal result.native.program
      return (result.json.setObjVal! "terminal" (toJson tape)).compress
    if device == "h2" then
      let image ← Target.H2.pack result.native.program
      let version := Json.mkObj [("major",toJson image.major),("minor",toJson image.minor),
        ("results",toJson image.results)]
      return ((result.json.setObjVal! "program" (toJson image.program)).setObjVal! "qir" version).compress
    return result.json.compress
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
  | "phasePlan" =>
    let some capacity := r.capacity | throw "missing capacity"
    let some device := r.device | throw "missing device"
    return (← Target.Phase.preview p r.bindings device capacity
      (r.initialZero.getD false) r.placement).compress
  | "place" =>
    let some labels := r.placement | throw "missing placement"
    let some capacity := r.capacity | throw "missing capacity"
    let some device := r.device | throw "missing device"
    let some revision := r.revision | throw "missing revision"
    if device.isEmpty || revision.isEmpty then throw "missing device or revision"
    return (toJson (← Placement.place p device revision labels capacity r.entries)).compress
  | "opt" => return (← p.optimize r.passes).render
  | "kingston" => return (← LLVQM.OpenQASM.kingston p r.bindings).render
  | "lower" => return (← p.numeric r.bindings).render
  | "runMany" =>
    let some shots := r.shots | throw "missing shots"
    return (Json.arr (← p.simulateMany shots r.bindings r.maxQubits)).compress
  | "run" =>
    let samples := r.samples.toArray
    let shot ← p.simulate (fun i => samples[i]?.getD (0.0 / 0.0)) r.bindings r.maxQubits
    return shot.json.compress
  | _ => throw "unknown kernel operation"

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--check-imports", file] =>
      preflight (← (← IO.getStdin).readToEnd) file
      return 0
    | ["--isa"] =>
      let doc ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd))
      let target ← IO.ofExcept (doc.getObjVal? "target")
      let rows ← IO.ofExcept (doc.getObjValAs? (List LLVQM.OpenQASM.ISA.Row) "rows")
      IO.println (← IO.ofExcept (LLVQM.OpenQASM.ISA.inspect target rows)).compress
      return 0
    | ["--rule"] =>
      let rule ← IO.ofExcept <| LLVQM.IR.Rule.parse (← (← IO.getStdin).readToEnd)
      IO.println rule.render
      return 0
    | ["--kernel"] =>
      IO.println (← IO.ofExcept (kernel (← (← IO.getStdin).readToEnd)))
      return 0
    | _ =>
      let root := (← IO.appPath).parent.get!.parent.get!.parent.get!.parent.get!
      let localPy := root / ".venv" / "bin" / "python"
      let py := (← IO.getEnv "LLVQM_PYTHON").getD (if ← localPy.pathExists then localPy.toString else "python3")
      let child ← IO.Process.spawn { cmd := py, args := #[toString (root / "python" / "cli.py")] ++ args.toArray }
      child.wait
  catch e =>
    IO.eprintln e.toString
    return 1
