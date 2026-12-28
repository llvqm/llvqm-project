import Lean
import Lean.Replay

/-! Only the toolchain participates in parsing or elaborating this audit.
    Read the checker, library and proofs as data in a separate environment. -/
open Lean

private def auditRoots : Array Name := #[`LLVQMProofs, `LLVQM, `Checker]

private def localModule (name : Name) : Bool :=
  name == `Checker || [`LLVQM, `LLVQMProofs].contains name.getRoot

private def projectEnvironment : IO Environment := do
  let imports := auditRoots.map fun module => {module : Import}
  let env ← Lean.importModules imports {} (loadExts := false)
  let (deps, _, messages) ← Lean.Elab.parseImports (← IO.FS.readFile "../Checker.lean")
  let some i := env.header.moduleNames.idxOf? `Checker
    | throw <| IO.userError "checker missing from the audit"
  if messages.hasErrors || deps.map (·.module) != env.header.moduleData[i]!.imports.map (·.module) then
    throw <| IO.userError "checker imports differ from the build, run lake build in the root"
  return env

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

/-- Inspect serialized extension entries without loading the project's
    initializers, parser or tactics. Also check the type of every declaration,
    since local compiler rules leave no persistent attribute behind. -/
private def checkCompiledCode (env : Environment) : IO Unit := do
  for name in env.header.moduleNames, data in env.header.moduleData, i in [:env.header.moduleNames.size] do
    unless localModule name do continue
    for rule in Compiler.CSimp.ext.ext.getModuleEntries env i do
      let entry := match rule with | .global e | .scoped _ e => e
      throw <| IO.userError s!"{entry.thmName} replaces constants in compiled code"
    for info in data.constants do
      let n := info.name
      let replaced := match Compiler.implementedByAttr.getParam? env n, n with
        | none, _ => false
        -- Both bodies of each exception are pinned in tagRows below.
        | some impl, .str parent "ctorIdx" =>
          !(impl == .str n "_impl" && (env.find? parent).any (·.isInductive))
        | some _, _ => true
      if replaced || isExtern env n || hasInitAttr env n || (getExportNameFor? env n).isSome then
        throw <| IO.userError s!"{n} has compiled code other than its kernel term"
      if let some (_, .const f _, .const g us) := info.type.eq? then
        -- Proof-only modules realize equations for a few decidable instances.
        -- Require the alias to be literally the right-hand constant.
        let aliasEq := name.getRoot == `LLVQMProofs && info.isTheorem &&
          n == .str f "eq_1" && ((env.find? f).bind (·.value?)) == some (.const g us)
        if f != g && !aliasEq then
          throw <| IO.userError s!"{n} can replace {f} by {g} in compiled code"

/-- Traverse actual kernel terms with one shared visited set for the registry.
    Imported axiom summaries do not describe a new replay environment. -/
private def checkAxioms (env : Kernel.Environment) (targets allowed : List Name)
    (phase : String) : IO Unit := do
  let mut seen : NameSet := {}
  for thm in targets do
    let mut pending := [thm]
    while let n :: rest := pending do
      pending := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some info := env.find? n
        | throw <| IO.userError s!"{phase}: missing dependency {n} of {thm}"
      if info matches .axiomInfo _ then
        unless allowed.contains n do
          throw <| IO.userError s!"{phase}: {thm} depends on unapproved axiom {n}"
      pending := info.getUsedConstantsAsSet.toList ++ pending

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
        if decls.contains ci.name then
          throw <| IO.userError s!"repeated project declaration {ci.name} in {name}"
        if ci matches .axiomInfo _ then
          throw <| IO.userError s!"project axiom {ci.name} in {name}"
        if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
          throw <| IO.userError s!"unfinished declaration {ci.name} uses sorry"
        decls := decls.insert ci.name ci
  let base ← Lean.importModules imports {}
  if base.header.moduleNames.any localModule then
    throw <| IO.userError "kernel replay base unexpectedly imports LLVQM"
  for (n, ci) in decls do
    if let some original := base.find? n then
      -- Both Std and the angle parser realize these toolchain lemmas.
      -- Compare the full theorem including its proof, then keep the base copy.
      unless [`guard.eq_1, `guard.congr_simp].contains n && ci.isTheorem &&
          ci == original && !targets.contains n do
        throw <| IO.userError s!"replay base already contains {n}"
      decls := decls.erase n
  for thm in targets do
    let some (.thmInfo _) := decls[thm]?
      | throw <| IO.userError s!"{thm} is not a project theorem"
  let checked ← base.toKernelEnv.replay decls
  for thm in targets do
    unless (checked.find? thm).isSome do
      throw <| IO.userError s!"kernel did not replay {thm}"

  return checked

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

/-- Pin the kernel projection and the actual unsafe tag reader even for
    inductives outside the statement closure. Kernel replay skips unsafe code. -/
private def tagRows (env : Environment) : IO (Array Json) := do
  let mut rows := #[]
  for module in env.header.moduleNames, data in env.header.moduleData do
    unless localModule module do continue
    for tag in data.constants do
      let some name := Compiler.implementedByAttr.getParam? env tag.name | continue
      let some (.defnInfo impl) := env.find? name
        | throw <| IO.userError s!"missing generated tag reader {name}"
      let .defnInfo proj := tag | throw <| IO.userError s!"unexpected projection {tag.name}"
      unless proj.safety == .safe && impl.safety == .unsafe &&
          proj.type == impl.type && proj.levelParams == impl.levelParams do
        throw <| IO.userError s!"unexpected tag implementation {name}"
      let content := Json.arr #[.str "ctorIdx", toJson impl.levelParams, typeJSON impl.type,
        typeJSON proj.value, typeJSON impl.value]
      rows := rows.push <| Json.arr #[toJson name, .str content.compress]
  return rows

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
  let definitions := (← definitionRows src env targets) ++ (← tagRows src)
  let output ← IO.Process.run {cmd := python, args := #["statement_hashes.py"]}
    (some (Json.mkObj [("statements",toJson statements), ("definitions",toJson definitions)]).compress)
  IO.ofExcept (Json.parse output)

run_cmd do
  let src ← projectEnvironment
  checkModuleOrigins src
  checkCompiledCode src
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let cancellations := ["x", "cx", "ccx", "h", "y", "z", "cy", "cz", "ch", "swap", "cswap", "s", "t"]
  let rules := [("fold-phase", `LLVQM.Dynamic.fold_segments), ("fold-rotations", `LLVQM.Dynamic.fold_segments)] ++
    cancellations.map (fun name => (name, `LLVQM.Dynamic.inverse_product)) ++
    [("merge-rz", `LLVQM.IR.Rule.collectedRz), ("fold-nested", `LLVQM.Dynamic.fold_segments)]
  let targets := [`LLVQM.Dynamic.cancel_preserves_walk, `LLVQM.Flow.validate_sound, `LLVQM.IR.angle_sound, `LLVQM.IR.Program.declared_sound, `LLVQM.simplify_preserves,
    `LLVQM.Checked.gate_support, `LLVQM.Checked.segment_unitary, `LLVQM.Checked.segment_probability_sum,
    `LLVQM.Quantum.Bell.joint, `LLVQM.IR.read_unitary, `LLVQM.IR.probability_sum,
    `LLVQM.IR.Exact.call_eval_complex, `LLVQM.Dynamic.normalized, `LLVQM.Dynamic.code_append,
    `LLVQM.IR.Rule.cancelX_sound, `LLVQM.IR.Rule.wire_x_mul_x, `LLVQM.Dynamic.zero_operator, `LLVQM.Optimize.successful, `LLVQM.Dynamic.optimize_preserves_segments,
    `LLVQM.Dynamic.optimize_preserves_walk, `LLVQM.Dynamic.fold_paths, `LLVQM.Optimize.Fold.preserves,
    `LLVQM.Optimize.Fold.agrees_sound, `LLVQM.Optimize.Fold.zero_sound, `LLVQM.Optimize.Fold.join_sound,
    `LLVQM.Grouping.schedule_preserves, `LLVQM.Grouping.successful, `LLVQM.IR.Exact.disjoint_commute,
    `LLVQM.Dynamic.groupWires_preserves_segments, `LLVQM.Dynamic.groupWires_preserves_walk,
    `LLVQM.Dynamic.groupWires_preserves_output, `LLVQM.Dynamic.optimizerTrace_preserves_segments,
    `LLVQM.Dynamic.optimizerTrace_preserves_walk, `LLVQM.Dynamic.optimizerTrace_preserves_output,
    `LLVQM.Dynamic.linked_walk, `LLVQM.Dynamic.linked_segments,
    `LLVQM.IR.Rule.mergeRz_sound, `LLVQM.IR.Rule.circuit_append, `LLVQM.OpenQASM.piSign_sound,
    `LLVQM.IR.gate_reducePi, `LLVQM.OpenQASM.Kingston.decompose_sound, `LLVQM.OpenQASM.realize_matrix,
    `LLVQM.OpenQASM.realize_preserves, `LLVQM.OpenQASM.kingston_preserves_walk, `LLVQM.Target.identity_preserves,
    `LLVQM.Placement.successful, `LLVQM.Placement.isometry, `LLVQM.Placement.embedding, `LLVQM.Placement.wire,
    `LLVQM.Placement.exchange, `LLVQM.Placement.phase, `LLVQM.Placement.measurement, `LLVQM.Placement.reset_outcome,
    `LLVQM.Placement.preserves_walk,
    `LLVQM.Target.Phase.isometry, `LLVQM.Target.Phase.correct, `LLVQM.Target.Phase.relative, `LLVQM.Target.Phase.reuse,
    `LLVQM.Target.Phase.join, `LLVQM.Target.Phase.determinant_obstruction, `LLVQM.Target.Phase.native_product,
    `LLVQM.Target.Phase.allocation_sound, `LLVQM.Target.Phase.read_correction,
    `LLVQM.Routing.exchange, `LLVQM.Routing.edge_agrees, `LLVQM.Routing.lower_sound, `LLVQM.Routing.successful,
    `LLVQM.Routing.specialize_preserves, `LLVQM.Routing.structured_preserves, `LLVQM.Routing.preserves_walk,
    `LLVQM.Target.Exact.equal_sound, `LLVQM.Target.Exact.Pair.same_sound, `LLVQM.Target.Exact.verify_sound,
    `LLVQM.Target.Merge.action_commute, `LLVQM.Target.Merge.replace_sound, `LLVQM.Target.Merge.run_matrix,
    `LLVQM.Target.Native.shorten_sound,
    `LLVQM.Target.Native.raw_sound, `LLVQM.Target.Native.scalar_sound, `LLVQM.Target.Native.lower_sound,
    `LLVQM.Target.Native.block_sound, `LLVQM.Target.Native.successful, `LLVQM.Target.Native.execute_sound,
    `LLVQM.Target.Native.compile_sound, `LLVQM.Target.Native.dataFlow_none,
    `LLVQM.Target.Native.readWalk_standard, `LLVQM.Target.Native.emitted_walk,
    `LLVQM.Target.Parity.fan_apply, `LLVQM.Target.Parity.synthesize_sound, `LLVQM.Target.Native.onData_sound,
    `LLVQM.Target.Native.corrections_agree,
    `LLVQM.Target.Forte.radians, `LLVQM.Target.Forte.gpi_matrix, `LLVQM.Target.Forte.gpi2_matrix,
    `LLVQM.Target.Forte.zz_matrix, `LLVQM.Target.Forte.output_sound, `LLVQM.Target.Forte.terminal_sound,
    `LLVQM.Target.H2.fresh, `LLVQM.Target.H2.finish_sound, `LLVQM.Target.H2.code_sound, `LLVQM.Target.H2.walk_sound,
    `LLVQM.Target.H2.pack_sound,
    `LLVQM.Target.Check.image_eq, `LLVQM.Target.Check.project_sound, `LLVQM.Target.Check.packed_data_walk,
    `LLVQM.Target.Check.program_json, `LLVQM.Target.Check.program_sound, `LLVQM.Target.Check.rebuild_sound,
    `LLVQM.Routing.Transport.initial, `LLVQM.Routing.Transport.gate_lift, `LLVQM.Routing.Transport.step_lift,
    `LLVQM.Routing.Transport.exchange_lift, `LLVQM.Routing.Transport.stream_lift, `LLVQM.Routing.Transport.observes,
    `LLVQM.Routing.Transport.layouts, `LLVQM.Routing.Transport.walk_lift,
    `LLVQM.IR.FiniteStage.den_dvd, `LLVQM.IR.FiniteStage.embed_injective,
    `LLVQM.IR.FiniteStage.root_primitive, `LLVQM.IR.FiniteStage.constants,
    `LLVQM.IR.FiniteStage.phase_embed, `LLVQM.IR.FiniteStage.phase_add,
    `LLVQM.IR.FiniteStage.phase_star, `LLVQM.IR.FiniteStage.phase_norm, `LLVQM.IR.FiniteStage.Model.laws,
    `LLVQM.IR.FiniteStage.rule,
    `LLVQM.QJIT.EntryV1.compile_spec, `LLVQM.QJIT.FamilyV1.measured_spec, `LLVQM.QJIT.FamilyV1.coherent_spec,
    `LLVQM.QJIT.Evidence.materialized, `LLVQM.QJIT.RuntimeFamily.success, `LLVQM.QJIT.mem_Rinf,
    `LLVQM.QJIT.Stage.contained, `LLVQM.QJIT.Stage.faithful, `LLVQM.QJIT.Stage.exact,
    `LLVQM.QJIT.RuntimeFamily.ordered, `LLVQM.QJIT.controlled_four,
    `LLVQM.Interference.D.parse, `LLVQM.Interference.D.denote, `LLVQM.Interference.D.stage,
    `LLVQM.Interference.individual, `LLVQM.Interference.emitted_word, `LLVQM.Interference.specialization,
    `LLVQM.Interference.operators, `LLVQM.Interference.ideal_readout, `LLVQM.Interference.reject_pi8,
    `LLVQM.Interference.covered, `LLVQM.Interference.realize_selected, `LLVQM.Interference.optimize_selected,
    `LLVQM.Interference.accepted_instances,
    `LLVQM.PhaseFamily.one_wire, `LLVQM.PhaseFamily.stage_one_wire,
    `LLVQM.PhaseFamily.ζ_norm, `LLVQM.PhaseFamily.tensor_power, `LLVQM.PhaseFamily.stage_family,
    `LLVQM.PhaseFamily.special_sizes, `LLVQM.PhaseFamily.gates_step, `LLVQM.PhaseFamily.specialization,
    `LLVQM.PhaseFamily.coherent_specialization,
    `LLVQM.IR.FiniteStage.specialize_root, `LLVQM.IR.FiniteStage.specialize_half,
    `LLVQM.IR.FiniteStage.specialize_star, `LLVQM.IR.FiniteStage.F49.field,
    `LLVQM.IR.FiniteStage.F49.size, `LLVQM.IR.FiniteStage.F49.frobenius,
    `LLVQM.IR.FiniteStage.F49.primitive, `LLVQM.IR.FiniteStage.F49.norm,
    `LLVQM.IR.FiniteStage.F49.no_sixteenth, `LLVQM.IR.FiniteStage.F49.images,
    `LLVQM.IR.FiniteStage.F49.reject_trivial, `LLVQM.IR.FiniteStage.map_adjoint,
    `LLVQM.IR.FiniteStage.map_scalar, `LLVQM.IR.FiniteStage.embed_matrix_injective,
    `LLVQM.IR.FiniteStage.entries, `LLVQM.IR.FiniteStage.Admits.faithful,
    `LLVQM.IR.FiniteStage.Admits.lift_mul, `LLVQM.IR.FiniteStage.Admits.wire,
    `LLVQM.IR.FiniteStage.admit_H, `LLVQM.IR.FiniteStage.admit_X,
    `LLVQM.IR.FiniteStage.admit_turn, `LLVQM.IR.FiniteStage.admit_rz,
    `LLVQM.IR.FiniteStage.admit_ry, `LLVQM.IR.FiniteStage.admit_u3,
    `LLVQM.IR.FiniteStage.Instruction.standard_run, `LLVQM.IR.FiniteStage.Instruction.map_gate,
    `LLVQM.IR.FiniteStage.Instruction.map_circuit, `LLVQM.IR.FiniteStage.map_weight,
    `LLVQM.IR.FiniteStage.family, `LLVQM.IR.FiniteStage.realizations,
    `LLVQM.Optimize.selected, `LLVQM.Dynamic.inverse_using, `LLVQM.Dynamic.selected_laws,
    `LLVQM.Dynamic.optimize_using, `LLVQM.Dynamic.optimize_declared,
    `LLVQM.IR.Rule.cancelH_sound, `LLVQM.IR.Rule.without_normalization,
    `LLVQM.Dynamic.push_exact, `LLVQM.Dynamic.mapSegments_fold, `LLVQM.Dynamic.map_D, `LLVQM.Dynamic.optimize_D,
    `LLVQM.Dynamic.natural, `LLVQM.Dynamic.scalar_match, `LLVQM.Dynamic.mapSegments_injective, `LLVQM.Dynamic.map_injective,
    `LLVQM.Dynamic.finite_optimize, `LLVQM.Dynamic.realize_D, `LLVQM.Dynamic.finite_natural,
    `LLVQM.PhaseFamily.rewrites, `LLVQM.PhaseFamily.rewrites₂, `LLVQM.PhaseFamily.stage_gates,
    `LLVQM.PhaseFamily.all_routes, `LLVQM.PhaseFamily.checked_routes, `LLVQM.PhaseFamily.both_signs,
    `LLVQM.Target.Check.rebuilt, `LLVQM.Target.Check.rebuild_segments, `LLVQM.Target.Check.rebuild_finite,
    `LLVQM.Target.Projective.exact_iff, `LLVQM.Target.Projective.Rel.unit,
    `LLVQM.Target.Projective.Rel.restore, `LLVQM.Target.Projective.Rel.transport,
    `LLVQM.Target.Projective.Rel.trans, `LLVQM.Target.Projective.Rel.density,
    `LLVQM.Target.Projective.Rel.readout, `LLVQM.Target.Projective.matrix_ideal,
    `LLVQM.Target.Projective.optimized, `LLVQM.Target.Projective.scalar_norm,
    `LLVQM.Target.Projective.gates_matrix, `LLVQM.Target.Projective.eligible_sound,
    `LLVQM.Target.Projective.certify_sound, `LLVQM.Target.Projective.search_sound,
    `LLVQM.Target.Projective.shorten_sound, `LLVQM.Target.Projective.reduced_shape,
    `LLVQM.Target.Projective.reduce_sound, `LLVQM.Target.Projective.distribution,
    `LLVQM.Target.Projective.four, `LLVQM.Target.Projective.relative_minus,
    `LLVQM.Target.Projective.decoded_matrix, `LLVQM.Target.Projective.expansion,
    `LLVQM.Target.Projective.lift_action, `LLVQM.Target.Projective.lift_exchange,
    `LLVQM.Target.Projective.lift_marks, `LLVQM.Target.Projective.lift_route,
    `LLVQM.Target.Projective.phase_norm, `LLVQM.Target.Projective.emit_sound,
    `LLVQM.Target.Projective.segments_sound, `LLVQM.Target.Projective.lower_sound,
    `LLVQM.Target.Projective.rebuilt, `LLVQM.Target.Projective.rebuild_segments,
    `LLVQM.Target.Projective.h2_matrix, `LLVQM.Target.Projective.view_sound,
    `LLVQM.Target.Projective.program_json, `LLVQM.Target.Projective.logical,
    `LLVQM.Target.Projective.combine, `LLVQM.Target.Projective.matched_readout,
    `LLVQM.Target.Projective.rebuild_sound,
    `LLVQM.Control.Source.Shape.width_eq_types, `LLVQM.Control.Source.row_split,
    `LLVQM.Control.Source.variant_typed, `LLVQM.Control.Source.select_row,
    `LLVQM.Control.Source.signed_lanes, `LLVQM.Control.Source.signed_ops, `LLVQM.Control.Source.checked_narrow,
    `LLVQM.Control.Source.guard_sound, `LLVQM.Control.Source.resume_sound,
    `LLVQM.Control.Source.iteration_sound, `LLVQM.Control.Source.loop_sound,
    `LLVQM.Control.Source.Projection.frames, `LLVQM.Control.Source.Projection.op_project,
    `LLVQM.Control.Source.Projection.project_step, `LLVQM.Control.Source.Projection.project_prefix,
    `LLVQM.Control.Source.lower_project, `LLVQM.Control.Source.lower_sound,
    `LLVQM.Control.Export.ranges_sound, `LLVQM.Control.Export.frame_bound, `LLVQM.Control.Export.instruction_bound,
    `LLVQM.Control.Export.edge_bound, `LLVQM.Control.Export.reachable_bound, `LLVQM.Control.Export.no_overflow,
    `LLVQM.Control.Export.Angles.graph_image, `LLVQM.Control.Export.Angles.execution,
    `LLVQM.Control.Backend.word_exact, `LLVQM.Control.Backend.store_exact, `LLVQM.Control.Backend.move_exact,
    `LLVQM.Control.Backend.exit_exact, `LLVQM.Control.Backend.block_exact, `LLVQM.Control.Backend.dispatch_exact,
    `LLVQM.Control.Backend.dispatch_preserves, `LLVQM.Control.Backend.simulation, `LLVQM.Control.Backend.compile_sound,
    `LLVQM.Control.Source.export_sound,
    `LLVQM.Control.Program.validate_sound, `LLVQM.Control.prepare_of_host,
    `LLVQM.Control.advance_add, `LLVQM.Control.advance_returned, `LLVQM.Control.advance_failed, `LLVQM.Control.Shot.advance_add,
    `LLVQM.Control.Source.portable_runtime, `LLVQM.Control.Source.portable_prefix,
    `LLVQM.Control.Prim.preservation, `LLVQM.Control.Prim.bound,
    `LLVQM.Control.Prim.uint64_exact, `LLVQM.Control.Export.arithmetic_exact,
    `LLVQM.Control.Exact.Rewrite.join, `LLVQM.Control.Exact.Rewrite.substitute,
    `LLVQM.Control.Exact.Rewrite.constant_branch, `LLVQM.Control.Exact.Rewrite.dead,
    `LLVQM.Control.Exact.Rewrite.invariant,
    `LLVQM.Control.Exact.instruction_preservation, `LLVQM.Control.Exact.edge_preservation,
    `LLVQM.Control.Exact.step_weight, `LLVQM.Control.Exact.weight, `LLVQM.Control.Exact.partition,
    `LLVQM.Control.Exact.normalized, `LLVQM.Control.Exact.word_mono, `LLVQM.Control.Exact.word_limit,
    `LLVQM.Source.compile_sound, `LLVQM.Source.compile_walk, `LLVQM.Source.compile_output,
    `LLVQM.Source.publish_vector, `LLVQM.Source.publish_sound, `LLVQM.Source.direct_publish,
    `LLVQM.Source.direct_log, `LLVQM.Source.direct_bind,
    `LLVQM.Source.denote_vector, `LLVQM.Source.denote_log, `LLVQM.Source.denote_bind,
    `LLVQM.Source.restore_value, `LLVQM.Source.rebuild_source, `LLVQM.Source.rebuild_source_projective,
    `LLVQM.Target.Forte.File.enclosure_sound, `LLVQM.Target.Forte.File.check_sound,
    `LLVQM.Target.Forte.File.phase_error,
    `LLVQM.Target.Kingston.File.document_sound, `LLVQM.Target.Kingston.File.publish_sound,
    `LLVQM.Target.Kingston.File.follow_sound, `LLVQM.Target.Kingston.File.enclosure_sound,
    `LLVQM.Target.Kingston.File.check_sound, `LLVQM.Target.Kingston.File.phase_error,
    `LLVQM.Target.H2.File.supported_sound, `LLVQM.Target.H2.File.run_sound,
    `LLVQM.Target.H2.File.check_sound]
  let targets := targets ++ (rules.map Prod.snd).eraseDups
  let projective := `LLVQM.Target.Projective.rebuild_sound
  let pipeline := `LLVQM.Target.Check.rebuild_sound
  unless targets.contains projective && targets.contains pipeline do
    throwError "kernel result names a theorem outside the audited pipeline"
  let checked ← replayProject src targets
  -- Compare the literal registries in the replayed environment. Do not
  -- evaluate project code to obtain the list of passes or theorem names.
  let passes := rules.map Prod.fst
  for (name, expected) in [(`LLVQM.Optimize.Fold.inverses, toExpr cancellations),
      (`LLVQM.Optimize.registered, toExpr passes),
      (`LLVQM.Target.Projective.theoremName, toExpr projective.toString),
      (`LLVQM.Target.Check.theoremName, toExpr pipeline.toString)] do
    unless ((checked.find? name).bind (·.value?)) == some expected do
      throwError "registry entry {name} does not match the audited rules"
  checkAxioms src.toKernelEnv targets allowed "import"
  checkAxioms checked targets allowed "replay"
  let hashes ← auditHashes src checked targets
  if let some path ← IO.getEnv "LLVQM_AUDIT_OUTPUT" then
    let record := Lean.Json.mkObj [
      ("schema", Lean.toJson "llvqm.audit/1"),
      ("pipeline", Lean.toJson pipeline.toString),
      ("projectivePipeline", Lean.toJson projective.toString),
      ("projectModules", Lean.toJson ((src.header.moduleNames.filter localModule).map (·.toString))),
      ("passes", Lean.toJson passes),
      ("allowedAxioms", Lean.toJson (allowed.map (·.toString))),
      ("kernelReplay", .str "Lean.Kernel.Environment.replay"),
      ("configurationHashes", ← IO.ofExcept (hashes.getObjVal? "configuration")),
      ("statementHashes", ← IO.ofExcept (hashes.getObjVal? "statements")),
      ("definitionHashes", ← IO.ofExcept (hashes.getObjVal? "definitions")),
      ("results", Lean.toJson (targets.map (·.toString)))]
    IO.FS.writeFile path (record.compress ++ "\n")
  Lean.logInfo m!"Replayed and checked statements and dependencies of {targets.length} LLVQM results"
