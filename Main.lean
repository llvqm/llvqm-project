import LLVQM.ClassicalFrontend
import LLVQM.IR.Rules
import LLVQM.Request
import LLVQM.Target
import LLVQM.Target.Phase
import LLVQM.Target.Projective
import Lean

/-! The driver starts the CLI, prepares source files, simulates circuits and
    previews proposals. Checker.lean decides whether a circuit or a proposal
    is accepted. -/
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

private def preflight (source file : String) (classical := false) : IO Unit := do
  let sysroot ← findSysroot
  initSearchPath sysroot
  let (header, state, messages) ← Parser.parseHeader (Parser.mkInputContext source file)
  if messages.hasErrors then throw (IO.userError s!"{file}: invalid import header")
  let mut done : NameSet := {}
  for imp in Lean.Elab.headerToImports header do
    done ← visit imp.module file (← getLibDir sysroot) done

  if classical then
    -- Retain the parsed imports, including multiline comments. No source
    -- command is executed by the unrestricted outer Lean frontend.
    let imports := String.Pos.Raw.extract source 0 state.pos
    IO.println s!"{imports}\n#llc_file {repr source}"

private structure Request where
  action : String
  flow : Flow
  passes : Option (List String) := none
  samples : List Float := []
  shots : Option (Array (Array Float)) := none
  bindings : IR.Bindings := []
  maxQubits : Nat := 20
  cursor : Option Nat := none
  maxAmplitudes : Option Nat := none
  amplitudeOffset : Option Nat := none
  device : Option String := none
  placement : Option (List Nat) := none
  capacity : Option Nat := none
  initialZero : Option Bool := none
  projectivePrefix : Option Nat := none
  rules : Option Nat := none
  deriving FromJson

/-- Simulate, explain or preview. None of these results accepts a circuit,
    and the checker reconstructs every proposal derived from them. -/
private def assist (input : String) : LLVQM.Result String := do
  let r : Request ← readRequest input
  let p ← r.flow.validate
  match r.action with
  | "phasePlan" =>
    let some capacity := r.capacity | throw "missing capacity"
    let some device := r.device | throw "missing device"
    let q ← p.optimize (r.passes.getD [])
    let merged := if r.rules.getD Routing.currentRules ≥ 3 then Target.Check.mergedResiduals
      else fun _ _ => []
    return (← Target.Phase.preview q r.bindings device capacity
      (r.initialZero.getD false) r.placement merged).compress
  | "expandOrigins" =>
    -- Reuse exactly the gate expansion used for the routing preview.
    let c := p.flow
    let model : LLVQM.IR.Program := { (← c.coefficients.model) with params := c.params }
    let env ← LLVQM.IR.environment model r.bindings
    let origins ← c.blocks.mapM fun b => do
      let rows ← b.ops.zipIdx.mapM fun (op, j) => do
        let chunk ← LLVQM.OpenQASM.realize c.qubits env c.params op false
        pure (List.replicate chunk.length j)
      pure rows.flatten
    return (toJson origins).compress
  | "foldTrace" =>
    let [pass] := r.passes.getD [] | throw "expected one folding pass"
    unless Optimize.Fold.registered pass && p.defaultPasses.contains pass do
      throw "unavailable folding pass"
    return (toJson (p.flow.blocks.map fun b => Optimize.Fold.trace p.flow.params pass b.ops)).compress
  | "erased" =>
    let positions ← p.flow.blocks.mapM fun b =>
      Optimize.erased p.flow.params (b.ops.length+1) b.ops
    return (toJson positions).compress
  | "passes" => return (toJson p.defaultPasses).compress
  | "projectivePreview" => return (← Target.Projective.preview p r.bindings (r.projectivePrefix.getD 0)).compress
  | "expand" => return (← LLVQM.OpenQASM.kingston p r.bindings false).render
  | "runMany" =>
    let some shots := r.shots | throw "missing shots"
    return (Json.arr (← p.simulateMany shots r.bindings r.maxQubits)).compress
  | "observe" =>
    let result ← p.observe r.samples.toArray r.bindings r.maxQubits
      (r.cursor.getD 0) (r.maxAmplitudes.getD 256) (r.amplitudeOffset.getD 0)
    return result.compress
  | "run" =>
    let samples := r.samples.toArray
    let shot ← p.simulate (fun i => samples[i]?.getD (0.0 / 0.0)) r.bindings r.maxQubits
    return shot.json.compress
  | _ => throw "unknown driver operation"

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--check-imports", file] =>
      preflight (← (← IO.getStdin).readToEnd) file
      return 0
    | ["--prepare-llc", file] =>
      preflight (← (← IO.getStdin).readToEnd) file true
      return 0
    | ["--rule"] =>
      let rule ← IO.ofExcept <| LLVQM.IR.Rule.parse (← (← IO.getStdin).readToEnd)
      IO.println rule.render
      return 0
    | ["--assist"] =>
      IO.println (← IO.ofExcept (assist (← (← IO.getStdin).readToEnd)))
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
