import LLVQM.ClassicalFrontend
import LLVQM.IR.Rules
import LLVQM.ISA
import LLVQM.Target
import LLVQM.Target.Model
import LLVQM.Placement
import LLVQM.Target.Phase
import LLVQM.Routing
import LLVQM.Target.Standalone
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
  deriving FromJson

/-- Only walk the failing JSON path when the derived decoder has rejected a request. -/
private def explainRequest (raw : Json) : String := Id.run do
  let .ok c := raw.getObjVal? "flow" | return "missing circuit"
  let .ok blocks := c.getObjValAs? (Array Json) "blocks" | return "expected blocks array"
  for b in blocks, i in [:blocks.size] do
    if let .error _ := fromJson? (α := Block) b then
      let .ok ops := b.getObjValAs? (Array Json) "ops" | return s!"block {i}: expected ops array"
      for op in ops, j in [:ops.size] do
        let pos := s!"block {i}, instruction {j}"
        unless (op.getObjValAs? String "name").isOk do return s!"{pos}: expected name string"
        unless (op.getObjValAs? (List Nat) "wires").isOk do
          return s!"{pos}: expected wires array of nonnegative integers"
        unless (op.getObjValAs? (List String) "angles").isOk do
          return s!"{pos}: expected angles array of strings"
        unless (op.getObjValAs? Nat "slot").isOk do
          return s!"{pos}: expected nonnegative integer slot"
      return s!"block {i}: expected integer test, nonnegative one and zero, and integer output array"
  if let .error _ := fromJson? (α := Flow) c then
    return "invalid circuit fields (check format, qubits, params, registers and coefficients)"
  return "invalid kernel arguments"

private def kernel (input : String) : LLVQM.Result String := do
  let raw ← Json.parse input
  let .ok (r : Request) := fromJson? raw | throw (explainRequest raw)
  let p ← r.flow.validate
  match r.action with
  | "check" => return p.render
  | "checkClassical" => return (← LLC.checkIR p).render
  | "structure" => return (toJson (← Routing.structured p)).compress
  | "native" | "pipeline" | "projectivePipeline" =>
    let some placement := r.placement | throw "missing placement"
    let some graph := r.graph | throw "missing routing graph"
    let some hints := r.hints | throw "missing routing proposal"
    let some device := r.device | throw "missing device"
    let some revision := r.revision | throw "missing revision"
    let s : Target.Check.Proposal := {
      placement, graph, hints, device, revision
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
  | "phasePlan" =>
    let some capacity := r.capacity | throw "missing capacity"
    let some device := r.device | throw "missing device"
    let q ← p.optimize (r.passes.getD [])
    return (← Target.Phase.preview q r.bindings device capacity
      (r.initialZero.getD false) r.placement).compress
  | "place" =>
    let some labels := r.placement | throw "missing placement"
    let some capacity := r.capacity | throw "missing capacity"
    let some device := r.device | throw "missing device"
    let some revision := r.revision | throw "missing revision"
    if device.isEmpty || revision.isEmpty then throw "missing device or revision"
    return (toJson (← Placement.place p device revision labels capacity r.entries)).compress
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
  | "opt" => return (← p.optimize (r.passes.getD p.defaultPasses)).render
  | "projectivePreview" => return (← Target.Projective.preview p r.bindings (r.projectivePrefix.getD 0)).compress
  | "expand" => return (← LLVQM.OpenQASM.kingston p r.bindings false).render
  | "kingston" => return (← LLVQM.OpenQASM.kingston p r.bindings).render
  | "bind" => return (← p.bindAngles r.bindings).render
  | "reducePeriods" => return (← p.reducePeriods).render
  | "lower" => return (← p.numeric r.bindings).render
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
  | _ => throw "unknown kernel operation"

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--check-imports", file] =>
      preflight (← (← IO.getStdin).readToEnd) file
      return 0
    | ["--prepare-llc", file] =>
      preflight (← (← IO.getStdin).readToEnd) file true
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
