import LLVQMProofs
import Lean.Util.CollectAxioms

open LLVQM

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let cancellations := ["x", "cx", "ccx", "h", "y", "z", "cy", "cz", "ch", "swap", "cswap", "s", "t"]
  let rules := cancellations.map (fun name => (name, ``Dynamic.inverse_product)) ++
    [("merge-rz", ``IR.Rule.collectedRz)]
  unless rules.map Prod.fst == Optimize.registered do
    throwError "optimizer registry does not match the audited rules"
  let targets := [``Dynamic.cancel_preserves_walk, ``Flow.validate_sound, ``IR.angle_sound, ``IR.Program.declared_sound, ``simplify_preserves,
    ``Quantum.Bell.joint, ``IR.read_unitary, ``IR.probability_sum,
    ``IR.Exact.call_eval_complex, ``Dynamic.normalized, ``Dynamic.code_append,
    ``IR.Rule.cancelX_sound, ``IR.Rule.wire_x_mul_x, ``Dynamic.zero_operator, ``Optimize.successful, ``Dynamic.optimize_preserves_segments,
    ``Dynamic.optimize_preserves_walk,
    ``IR.Rule.mergeRz_sound, ``IR.Rule.circuit_append, ``OpenQASM.piSign_sound,
    ``IR.gate_reducePi, ``OpenQASM.Kingston.decompose_sound, ``OpenQASM.realize_matrix,
    ``OpenQASM.realize_preserves, ``OpenQASM.kingston_preserves_walk, ``Target.identity_preserves,
    ``Placement.successful, ``Placement.isometry, ``Placement.embedding, ``Placement.wire,
    ``Placement.exchange, ``Placement.phase, ``Placement.measurement, ``Placement.reset_outcome,
    ``Placement.preserves_walk,
    ``Target.Phase.isometry, ``Target.Phase.correct, ``Target.Phase.relative, ``Target.Phase.reuse,
    ``Target.Phase.join, ``Target.Phase.determinant_obstruction, ``Target.Phase.native_product,
    ``Target.Phase.allocation_sound, ``Target.Phase.read_correction,
    ``Routing.exchange, ``Routing.edge_agrees, ``Routing.lower_sound, ``Routing.successful,
    ``Routing.specialize_preserves, ``Routing.preserves_walk,
    ``Target.Exact.equal_sound, ``Target.Exact.Pair.same_sound, ``Target.Exact.verify_sound,
    ``Target.Native.raw_sound, ``Target.Native.scalar_sound, ``Target.Native.lower_sound,
    ``Target.Native.block_sound, ``Target.Native.successful, ``Target.Native.execute_sound,
    ``Target.Native.compile_sound, ``Target.Native.dataFlow_none,
    ``Target.Native.readWalk_standard, ``Target.Native.emitted_walk,
    ``Target.Parity.fan_apply, ``Target.Parity.synthesize_sound, ``Target.Native.onData_sound,
    ``Target.Forte.radians, ``Target.Forte.gpi_matrix, ``Target.Forte.gpi2_matrix,
    ``Target.Forte.zz_matrix, ``Target.Forte.output_sound, ``Target.Forte.terminal_sound,
    ``Target.H2.fresh, ``Target.H2.finish_sound, ``Target.H2.code_sound, ``Target.H2.walk_sound,
    ``Target.H2.pack_sound,
    ``Target.Check.image_eq, ``Target.Check.project_sound, ``Target.Check.packed_data_walk,
    ``Target.Check.program_json, ``Target.Check.program_sound, ``Target.Check.rebuild_sound,
    ``Routing.Transport.initial, ``Routing.Transport.gate_lift, ``Routing.Transport.step_lift,
    ``Routing.Transport.exchange_lift, ``Routing.Transport.stream_lift, ``Routing.Transport.observes,
    ``Routing.Transport.walk_lift]
  let targets := targets ++ (rules.map Prod.snd).eraseDups
  let pipeline := ``Target.Check.rebuild_sound
  unless targets.contains pipeline && Target.Check.theoremName == pipeline.toString do
    throwError "kernel result names a theorem outside the audited pipeline"
  for thm in targets do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (!allowed.contains ·)
    unless unexpected.isEmpty do
      throwError "{thm} depends on unapproved axioms {unexpected}"
  if let some path ← IO.getEnv "LLVQM_AUDIT_OUTPUT" then
    let record := Lean.Json.mkObj [
      ("schema", Lean.toJson "llvqm.audit/1"),
      ("pipeline", Lean.toJson pipeline.toString),
      ("passes", Lean.toJson Optimize.registered),
      ("allowedAxioms", Lean.toJson (allowed.map (·.toString))),
      ("results", Lean.toJson (targets.map (·.toString)))]
    IO.FS.writeFile path (record.compress ++ "\n")
  Lean.logInfo m!"Checked dependencies of {targets.length} LLVQM results"
