import LLVQMProofs
import LLVQM
import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open LLVQM

private def localModule (name : Lean.Name) : Bool :=
  (`LLVQM).isPrefixOf name || (`LLVQMProofs).isPrefixOf name

/-- Trust belongs to a package, not to a module name or the place of a file.
    Lake chooses one output directory per package. The two project packages
    must keep theirs, apart from every trusted one. Any other module they
    build, under any name, then lies outside the trusted directories. -/
private def checkModuleOrigins (env : Lean.Environment) : IO Unit := do
  for dir in ["..", "."] do
    if ← (System.FilePath.mk dir / "lakefile.lean").pathExists then
      throw <| IO.userError s!"unexpected {dir}/lakefile.lean, a build program can write any module"
  let manifest ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "lake-manifest.json"))
  let packages ← IO.ofExcept (manifest.getObjValAs? (Array Lean.Json) "packages")
  let lib ← Lean.getLibDir (← Lean.findSysroot)
  let mut roots := #[(← IO.FS.realPath lib).toString ++ "/"]
  for pkg in packages do
    let name ← IO.ofExcept (pkg.getObjValAs? String "name")
    if (← IO.ofExcept (pkg.getObjValAs? String "type")) == "git" then
      let dir := System.FilePath.mk ".lake/packages" / name / ".lake/build/lib/lean"
      if ← dir.isDir then
        roots := roots.push ((← IO.FS.realPath dir).toString ++ "/")
    else unless name == "llvqm" && (pkg.getObjValAs? String "dir").toOption == some ".." do
      throw <| IO.userError s!"unexpected local package {name}"
  let output (dir : System.FilePath) := IO.FS.realPath (dir / ".lake/build/lib/lean")
  let library ← output ".."
  let proofs ← output "."
  for dir in [library, proofs] do
    let dir := dir.toString ++ "/"
    if roots.any fun root => dir.startsWith root || root.startsWith dir then
      throw <| IO.userError s!"project modules share a directory with a trusted package: {dir}"
  for name in env.header.moduleNames do
    let path ← IO.FS.realPath (← Lean.findOLean name)
    if localModule name then
      let dir := if (`LLVQMProofs).isPrefixOf name then proofs else library
      unless path == Lean.modToFilePath dir name "olean" do
        throw <| IO.userError s!"project module {name} is outside its own build directory: {path}"
    else unless roots.any (fun root => path.toString.startsWith root) do
      throw <| IO.userError s!"module {name} is outside the replay roots and trusted packages: {path}"

/-- Theorems speak about kernel terms. Reject each attribute that gives a
    project declaration other compiled code. An attribute `local csimp`
    leaves no entry in the `.olean` file, so in modules that reach an
    executable reject the only form of theorem that it accepts. -/
private def checkCompiledCode (env : Lean.Environment) : IO Unit := do
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless localModule name do continue
    for info in data.constants do
      let n := info.name
      let replaced := match Lean.Compiler.implementedByAttr.getParam? env n, n with
        | none, _ => false
        -- Lean generates this constant-time tag for each inductive type.
        | some impl, .str parent "ctorIdx" =>
          !(impl == .str n "_impl" && (env.find? parent).any (·.isInductive))
        | some _, _ => true
      if replaced || Lean.isExtern env n || Lean.hasInitAttr env n || (Lean.getExportNameFor? env n).isSome then
        throw <| IO.userError s!"{n} has compiled code other than its kernel term"
      if Lean.Compiler.hasCSimpAttribute env n then
        throw <| IO.userError s!"{n} replaces constants in compiled code"
      if info.isTheorem && (`LLVQM).isPrefixOf name then
        if let some (_, .const f _, .const g _) := info.type.eq? then
          if f != g then
            throw <| IO.userError s!"{n} can replace {f} by {g} in compiled code"

/-- The same kernel replay operation as leanchecker, run once over the
project's declarations. The starting environment contains only dependencies. -/
private def replayProject (env : Lean.Environment) (targets : List Lean.Name) : IO Lean.Kernel.Environment := do
  let mut imports := #[]
  let mut seen : Lean.NameSet := {}
  let mut decls : Std.HashMap Lean.Name Lean.ConstantInfo := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if localModule name then
      for dep in data.imports do
        unless localModule dep.module || seen.contains dep.module do
          imports := imports.push { module := dep.module : Lean.Import }
          seen := seen.insert dep.module
      for ci in data.constants do
        decls := decls.insert ci.name ci
  let base ← Lean.importModules imports {}
  if base.header.moduleNames.any localModule then
    throw <| IO.userError "kernel replay base unexpectedly imports LLVQM"
  for thm in targets do
    let some (.thmInfo _) := decls[thm]?
      | throw <| IO.userError s!"{thm} is not a project theorem"
    if base.contains thm then
      throw <| IO.userError s!"replay base already contains {thm}"
  let checked ← base.toKernelEnv.replay decls
  for thm in targets do
    unless (checked.find? thm).isSome do
      throw <| IO.userError s!"kernel did not replay {thm}"

  return checked

open Lean

/- Encode kernel syntax structurally, independent of notation, pretty-printer
options, binder display names and source positions. Keep binder kinds,
de Bruijn indices, universe arguments and fully qualified constants. -/
private def levelJSON : Level → Json
  | .zero => .str "zero"
  | .succ u => .arr #[.str "succ", levelJSON u]
  | .max u v => .arr #[.str "max", levelJSON u, levelJSON v]
  | .imax u v => .arr #[.str "imax", levelJSON u, levelJSON v]
  | .param n => .arr #[.str "param", toJson n]
  | .mvar m => .arr #[.str "mvar", toJson m.name]

private def typeJSON : Expr → Json
  | .bvar i => .arr #[.str "bvar", toJson i]
  | .fvar f => .arr #[.str "fvar", toJson f.name]
  | .mvar m => .arr #[.str "mvar", toJson m.name]
  | .sort u => .arr #[.str "sort", levelJSON u]
  | .const n us => .arr #[.str "const", toJson n, toJson (us.map levelJSON)]
  | .app f x => .arr #[.str "app", typeJSON f, typeJSON x]
  | .lam _ t b k => .arr #[.str "lam", .str (reprStr k), typeJSON t, typeJSON b]
  | .forallE _ t b k => .arr #[.str "forall", .str (reprStr k), typeJSON t, typeJSON b]
  | .letE _ t v b nd => .arr #[.str "let", toJson nd, typeJSON t, typeJSON v, typeJSON b]
  | .lit (.strVal s) => .arr #[.str "str", .str s]
  | .lit (.natVal n) => .arr #[.str "nat", toJson n]
  | .mdata _ b => typeJSON b
  | .proj n i s => .arr #[.str "proj", toJson n, toJson i, typeJSON s]

/-- Follow uses in the statement, including structure projections, and
then in each project's declaration type and computational body. Proof terms
are replayed but not pinned. Ownership is by module, even for private names
and declarations in namespaces shared with dependencies.

The compiler prefers a companion `f._unsafe_rec` to the kernel term of `f`.
Lean generates one for recursive definitions, but a source file can declare
the name first. Pin the body of each companion with its definition. -/
private def definitionRows (src : Environment) (env : Lean.Kernel.Environment)
    (targets : List Name) : IO (Array Json) := do
  let mut pending := targets
  let mut seen : NameSet := {}
  let mut rows := #[]
  while let n :: rest := pending do
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := src.getModuleIdxFor? n | continue
    unless localModule src.header.moduleNames[idx.toNat]! do continue
    let some info := env.find? n | throw <| IO.userError s!"unreplayed dependency {n}"
    pending := info.type.getUsedConstants.toList ++ pending
    let mut compiled := #[]
    if let some body := (src.find? (Compiler.mkUnsafeRecName n)).bind (·.value? (allowOpaque := true)) then
      compiled := #[typeJSON body]
      pending := body.getUsedConstants.toList.map (fun c => (Compiler.isUnsafeRecName? c).getD c) ++ pending
    let payload ← match info with
      | .thmInfo _ => continue
      | .defnInfo d =>
        pending := d.value.getUsedConstants.toList ++ pending
        pure <| Json.arr (#[.str "def", typeJSON d.value] ++ compiled)
      | .opaqueInfo d =>
        pending := d.value.getUsedConstants.toList ++ pending
        pure <| Json.arr (#[.str "opaque", typeJSON d.value] ++ compiled)
      | .inductInfo d =>
        pending := d.all ++ d.ctors ++ pending
        pure <| Json.arr #[.str "inductive", toJson d.numParams, toJson d.numIndices,
          toJson d.all, toJson d.ctors, toJson d.numNested]
      | .ctorInfo d =>
        pending := d.induct :: pending
        pure <| Json.arr #[.str "constructor", toJson d.induct, toJson d.cidx,
          toJson d.numParams, toJson d.numFields]
      | .recInfo d =>
        pending := d.all ++ pending
        let mut rules := #[]
        for rule in d.rules do
          pending := rule.ctor :: rule.rhs.getUsedConstants.toList ++ pending
          rules := rules.push <| Json.arr #[toJson rule.ctor, toJson rule.nfields, typeJSON rule.rhs]
        pure <| Json.arr #[.str "recursor", toJson d.all, toJson d.numParams, toJson d.numIndices,
          toJson d.numMotives, toJson d.numMinors, toJson d.k, .arr rules]
      | .axiomInfo _ | .quotInfo _ => throw <| IO.userError s!"unexpected project primitive {n}"
    let content := Json.arr #[toJson info.levelParams, typeJSON info.type, payload]
    rows := rows.push <| Json.arr #[toJson n, .str content.compress]
  return rows

private def auditHashes (src : Environment) (env : Lean.Kernel.Environment)
    (targets : List Name) : IO Json := do
  let statements ← targets.mapM fun n => do
    let some info := env.find? n | throw <| IO.userError s!"missing result {n}"
    let statement := Json.arr #[toJson info.levelParams, typeJSON info.type]
    return Json.arr #[toJson n, .str statement.compress]
  let python := (← IO.getEnv "LLVQM_PYTHON").getD "python3"
  let definitions ← definitionRows src env targets
  let output ← IO.Process.run {cmd := python, args := #["statement_hashes.py"]}
    (some (Json.mkObj [("statements",toJson statements), ("definitions",toJson definitions)]).compress)
  IO.ofExcept (Json.parse output)

run_cmd do
  checkModuleOrigins (← Lean.getEnv)
  checkCompiledCode (← Lean.getEnv)
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let cancellations := Optimize.Fold.inverses
  let rules := [("fold-phase", ``Dynamic.fold_segments), ("fold-rotations", ``Dynamic.fold_segments)] ++
    cancellations.map (fun name => (name, ``Dynamic.inverse_product)) ++
    [("merge-rz", ``IR.Rule.collectedRz), ("fold-nested", ``Dynamic.fold_segments)]
  unless rules.map Prod.fst == Optimize.registered do
    throwError "optimizer registry does not match the audited rules"
  let targets := [``Dynamic.cancel_preserves_walk, ``Flow.validate_sound, ``IR.angle_sound, ``IR.Program.declared_sound, ``simplify_preserves,
    ``Checked.gate_support, ``Checked.segment_unitary, ``Checked.segment_probability_sum,
    ``Quantum.Bell.joint, ``IR.read_unitary, ``IR.probability_sum,
    ``IR.Exact.call_eval_complex, ``Dynamic.normalized, ``Dynamic.code_append,
    ``IR.Rule.cancelX_sound, ``IR.Rule.wire_x_mul_x, ``Dynamic.zero_operator, ``Optimize.successful, ``Dynamic.optimize_preserves_segments,
    ``Dynamic.optimize_preserves_walk, ``Dynamic.fold_paths, ``Optimize.Fold.preserves,
    ``Optimize.Fold.agrees_sound, ``Optimize.Fold.zero_sound, ``Optimize.Fold.join_sound,
    ``Grouping.schedule_preserves, ``Grouping.successful, ``IR.Exact.disjoint_commute,
    ``Dynamic.groupWires_preserves_segments, ``Dynamic.groupWires_preserves_walk,
    ``Dynamic.groupWires_preserves_output, ``Dynamic.optimizerTrace_preserves_segments,
    ``Dynamic.optimizerTrace_preserves_walk, ``Dynamic.optimizerTrace_preserves_output,
    ``Dynamic.linked_walk, ``Dynamic.linked_segments,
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
    ``Routing.specialize_preserves, ``Routing.structured_preserves, ``Routing.preserves_walk,
    ``Target.Exact.equal_sound, ``Target.Exact.Pair.same_sound, ``Target.Exact.verify_sound,
    ``Target.Merge.action_commute, ``Target.Merge.replace_sound, ``Target.Merge.run_matrix,
    ``Target.Native.shorten_sound,
    ``Target.Native.raw_sound, ``Target.Native.scalar_sound, ``Target.Native.lower_sound,
    ``Target.Native.block_sound, ``Target.Native.successful, ``Target.Native.execute_sound,
    ``Target.Native.compile_sound, ``Target.Native.dataFlow_none,
    ``Target.Native.readWalk_standard, ``Target.Native.emitted_walk,
    ``Target.Parity.fan_apply, ``Target.Parity.synthesize_sound, ``Target.Native.onData_sound,
    ``Target.Native.corrections_agree,
    ``Target.Forte.radians, ``Target.Forte.gpi_matrix, ``Target.Forte.gpi2_matrix,
    ``Target.Forte.zz_matrix, ``Target.Forte.output_sound, ``Target.Forte.terminal_sound,
    ``Target.H2.fresh, ``Target.H2.finish_sound, ``Target.H2.code_sound, ``Target.H2.walk_sound,
    ``Target.H2.pack_sound,
    ``Target.Check.image_eq, ``Target.Check.project_sound, ``Target.Check.packed_data_walk,
    ``Target.Check.program_json, ``Target.Check.program_sound, ``Target.Check.rebuild_sound,
    ``Routing.Transport.initial, ``Routing.Transport.gate_lift, ``Routing.Transport.step_lift,
    ``Routing.Transport.exchange_lift, ``Routing.Transport.stream_lift, ``Routing.Transport.observes,
    ``Routing.Transport.layouts, ``Routing.Transport.walk_lift,
    ``IR.FiniteStage.den_dvd, ``IR.FiniteStage.embed_injective,
    ``IR.FiniteStage.root_primitive, ``IR.FiniteStage.constants,
    ``IR.FiniteStage.phase_embed, ``IR.FiniteStage.phase_add,
    ``IR.FiniteStage.phase_star, ``IR.FiniteStage.phase_norm, ``IR.FiniteStage.Model.laws,
    ``IR.FiniteStage.rule,
    ``QJIT.EntryV1.compile_spec, ``QJIT.FamilyV1.measured_spec, ``QJIT.FamilyV1.coherent_spec,
    ``QJIT.Evidence.materialized, ``QJIT.RuntimeFamily.success, ``QJIT.mem_Rinf,
    ``QJIT.Stage.contained, ``QJIT.Stage.faithful, ``QJIT.Stage.exact,
    ``QJIT.RuntimeFamily.ordered, ``QJIT.controlled_four,
    ``Interference.D.parse, ``Interference.D.denote, ``Interference.D.stage,
    ``Interference.individual, ``Interference.emitted_word, ``Interference.specialization,
    ``Interference.operators, ``Interference.ideal_readout, ``Interference.reject_pi8,
    ``Interference.covered, ``Interference.realize_selected, ``Interference.optimize_selected,
    ``Interference.accepted_instances,
    ``PhaseFamily.one_wire, ``PhaseFamily.stage_one_wire,
    ``PhaseFamily.ζ_norm, ``PhaseFamily.tensor_power, ``PhaseFamily.stage_family,
    ``PhaseFamily.special_sizes, ``PhaseFamily.gates_step, ``PhaseFamily.specialization,
    ``PhaseFamily.coherent_specialization,
    ``IR.FiniteStage.specialize_root, ``IR.FiniteStage.specialize_half,
    ``IR.FiniteStage.specialize_star, ``IR.FiniteStage.F49.field,
    ``IR.FiniteStage.F49.size, ``IR.FiniteStage.F49.frobenius,
    ``IR.FiniteStage.F49.primitive, ``IR.FiniteStage.F49.norm,
    ``IR.FiniteStage.F49.no_sixteenth, ``IR.FiniteStage.F49.images,
    ``IR.FiniteStage.F49.reject_trivial, ``IR.FiniteStage.map_adjoint,
    ``IR.FiniteStage.map_scalar, ``IR.FiniteStage.embed_matrix_injective,
    ``IR.FiniteStage.entries, ``IR.FiniteStage.Admits.faithful,
    ``IR.FiniteStage.Admits.lift_mul, ``IR.FiniteStage.Admits.wire,
    ``IR.FiniteStage.admit_H, ``IR.FiniteStage.admit_X,
    ``IR.FiniteStage.admit_turn, ``IR.FiniteStage.admit_rz,
    ``IR.FiniteStage.admit_ry, ``IR.FiniteStage.admit_u3,
    ``IR.FiniteStage.Instruction.standard_run, ``IR.FiniteStage.Instruction.map_gate,
    ``IR.FiniteStage.Instruction.map_circuit, ``IR.FiniteStage.map_weight,
    ``IR.FiniteStage.family, ``IR.FiniteStage.realizations,
    ``Optimize.selected, ``Dynamic.inverse_using, ``Dynamic.selected_laws,
    ``Dynamic.optimize_using, ``Dynamic.optimize_declared,
    ``IR.Rule.cancelH_sound, ``IR.Rule.without_normalization,
    ``Dynamic.push_exact, ``Dynamic.mapSegments_fold, ``Dynamic.map_D, ``Dynamic.optimize_D,
    ``Dynamic.natural, ``Dynamic.scalar_match, ``Dynamic.mapSegments_injective, ``Dynamic.map_injective,
    ``Dynamic.finite_optimize, ``Dynamic.realize_D, ``Dynamic.finite_natural,
    ``PhaseFamily.rewrites, ``PhaseFamily.rewrites₂, ``PhaseFamily.stage_gates,
    ``PhaseFamily.all_routes, ``PhaseFamily.checked_routes, ``PhaseFamily.both_signs,
    ``Target.Check.rebuilt, ``Target.Check.rebuild_segments, ``Target.Check.rebuild_finite,
    ``Target.Projective.exact_iff, ``Target.Projective.Rel.unit,
    ``Target.Projective.Rel.restore, ``Target.Projective.Rel.transport,
    ``Target.Projective.Rel.trans, ``Target.Projective.Rel.density,
    ``Target.Projective.Rel.readout, ``Target.Projective.matrix_ideal,
    ``Target.Projective.optimized, ``Target.Projective.scalar_norm,
    ``Target.Projective.gates_matrix, ``Target.Projective.eligible_sound,
    ``Target.Projective.certify_sound, ``Target.Projective.search_sound,
    ``Target.Projective.shorten_sound, ``Target.Projective.reduced_shape,
    ``Target.Projective.reduce_sound, ``Target.Projective.distribution,
    ``Target.Projective.four, ``Target.Projective.relative_minus,
    ``Target.Projective.decoded_matrix, ``Target.Projective.expansion,
    ``Target.Projective.lift_action, ``Target.Projective.lift_exchange,
    ``Target.Projective.lift_marks, ``Target.Projective.lift_route,
    ``Target.Projective.phase_norm, ``Target.Projective.emit_sound,
    ``Target.Projective.segments_sound, ``Target.Projective.lower_sound,
    ``Target.Projective.rebuilt, ``Target.Projective.rebuild_segments,
    ``Target.Projective.h2_matrix, ``Target.Projective.view_sound,
    ``Target.Projective.program_json, ``Target.Projective.logical,
    ``Target.Projective.combine, ``Target.Projective.matched_readout,
    ``Target.Projective.rebuild_sound,
    ``Control.Source.Shape.width_eq_types, ``Control.Source.row_split,
    ``Control.Source.variant_typed, ``Control.Source.select_row,
    ``Control.Source.signed_lanes, ``Control.Source.signed_ops, ``Control.Source.checked_narrow,
    ``Control.Source.guard_sound, ``Control.Source.resume_sound,
    ``Control.Source.iteration_sound, ``Control.Source.loop_sound,
    ``Control.Source.Projection.frames, ``Control.Source.Projection.op_project,
    ``Control.Source.Projection.project_step, ``Control.Source.Projection.project_prefix,
    ``Control.Source.lower_project, ``Control.Source.lower_sound,
    ``Control.Export.ranges_sound, ``Control.Export.frame_bound, ``Control.Export.instruction_bound,
    ``Control.Export.edge_bound, ``Control.Export.reachable_bound, ``Control.Export.no_overflow,
    ``Control.Export.Angles.graph_image, ``Control.Export.Angles.execution,
    ``Control.Backend.word_exact, ``Control.Backend.store_exact, ``Control.Backend.move_exact,
    ``Control.Backend.exit_exact, ``Control.Backend.block_exact, ``Control.Backend.dispatch_exact,
    ``Control.Backend.dispatch_preserves, ``Control.Backend.simulation, ``Control.Backend.compile_sound,
    ``Control.Source.export_sound,
    ``Control.Program.validate_sound, ``Control.prepare_of_host,
    ``Control.advance_add, ``Control.advance_returned, ``Control.advance_failed, ``Control.Shot.advance_add,
    ``Control.Source.portable_runtime, ``Control.Source.portable_prefix,
    ``Control.Prim.preservation, ``Control.Prim.bound,
    ``Control.Prim.uint64_exact, ``Control.Export.arithmetic_exact,
    ``Control.Exact.Rewrite.join, ``Control.Exact.Rewrite.substitute,
    ``Control.Exact.Rewrite.constant_branch, ``Control.Exact.Rewrite.dead,
    ``Control.Exact.Rewrite.invariant,
    ``Control.Exact.instruction_preservation, ``Control.Exact.edge_preservation,
    ``Control.Exact.step_weight, ``Control.Exact.weight, ``Control.Exact.partition,
    ``Control.Exact.normalized, ``Control.Exact.word_mono, ``Control.Exact.word_limit,
    ``Source.compile_sound, ``Source.compile_walk, ``Source.compile_output,
    ``Source.publish_vector, ``Source.publish_sound, ``Source.direct_publish,
    ``Source.direct_log, ``Source.direct_bind,
    ``Source.denote_vector, ``Source.denote_log, ``Source.denote_bind,
    ``Source.restore_value, ``Source.rebuild_source, ``Source.rebuild_source_projective,
    ``Target.Forte.File.enclosure_sound, ``Target.Forte.File.check_sound,
    ``Target.Forte.File.phase_error,
    ``Target.Kingston.File.document_sound, ``Target.Kingston.File.publish_sound,
    ``Target.Kingston.File.follow_sound, ``Target.Kingston.File.enclosure_sound,
    ``Target.Kingston.File.check_sound, ``Target.Kingston.File.phase_error,
    ``Target.H2.File.supported_sound, ``Target.H2.File.run_sound,
    ``Target.H2.File.check_sound]
  let targets := targets ++ (rules.map Prod.snd).eraseDups
  let projective := ``Target.Projective.rebuild_sound
  unless targets.contains projective && Target.Projective.theoremName == projective.toString do
    throwError "projective output is outside the audited pipeline"
  let pipeline := ``Target.Check.rebuild_sound
  unless targets.contains pipeline && Target.Check.theoremName == pipeline.toString do
    throwError "kernel result names a theorem outside the audited pipeline"
  for thm in targets do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (!allowed.contains ·)
    unless unexpected.isEmpty do
      throwError "{thm} depends on unapproved axioms {unexpected}"
  let checked ← replayProject (← Lean.getEnv) targets
  let hashes ← auditHashes (← Lean.getEnv) checked targets
  if let some path ← IO.getEnv "LLVQM_AUDIT_OUTPUT" then
    let record := Lean.Json.mkObj [
      ("schema", Lean.toJson "llvqm.audit/1"),
      ("pipeline", Lean.toJson pipeline.toString),
      ("projectivePipeline", Lean.toJson projective.toString),
      ("passes", Lean.toJson Optimize.registered),
      ("allowedAxioms", Lean.toJson (allowed.map (·.toString))),
      ("kernelReplay", .str "Lean.Kernel.Environment.replay"),
      ("configurationHashes", ← IO.ofExcept (hashes.getObjVal? "configuration")),
      ("statementHashes", ← IO.ofExcept (hashes.getObjVal? "statements")),
      ("definitionHashes", ← IO.ofExcept (hashes.getObjVal? "definitions")),
      ("results", Lean.toJson (targets.map (·.toString)))]
    IO.FS.writeFile path (record.compress ++ "\n")
  Lean.logInfo m!"Replayed and checked statements and dependencies of {targets.length} LLVQM results"
