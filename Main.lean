import Driver.Native
import LLVQM.Control.Frontend
import LLVQM.Control.ObjectEntry
import LLVQM.Warnings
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

/-- Keep the distribution payload in a real Lean object. Additional raw
    bytes after a compacted region would be scanned as heap objects if Lean
    had to relocate the region (e.g. a second header read in one process).
    Imports neither execute the payload nor re-export it. -/
private initialize payload : SimplePersistentEnvExtension ByteArray Unit ←
  registerSimplePersistentEnvExtension {
    name := `LLVQM.ABI.ObjectData
    addEntryFn := fun _ _ => ()
    addImportedFn := fun _ => ()
  }

private def withPayload (data : ModuleData) (bytes : ByteArray) : IO ModuleData := do
  let key := `LLVQM.ABI.ObjectData
  if data.entries.any (·.1 == key) then throw (IO.userError "duplicate object data")
  let env := payload.addEntry (← mkEmptyEnvironment) bytes
  let some entry := (← mkModuleData env).entries.find? (·.1 == key)
    | throw (IO.userError "cannot serialize object data")
  return {data with entries := data.entries.push entry}

private structure ObjectOptions where
  roots : Array System.FilePath := #[]
  output? : Option Name := none
  inputs : Array (Name × System.FilePath) := #[]
  /-- Named link inputs that the current source must explicitly import. -/
  available? : Option (Array (Name × System.FilePath)) := none
  /-- Temporary .olean files produced by an inspection of this source batch. -/
  localSources? : Option (Array (Name × System.FilePath)) := none
  snapshot? : Option System.FilePath := none
  deriving FromJson

private structure Dependencies where
  seen : NameSet := {}
  objects : NameMap ImportArtifacts := {}
  modules : Array Json := #[]
  /-- Only a dependency scan can refer to modules before they have been built. -/
  planned : NameMap Nat := {}
  required : Array Nat := #[]
  libraries : NameMap System.FilePath := {}
  fetchMembers : Bool := false
  requests : Array (List String × String) := #[]

private def moduleParts (name : Name) : List String :=
  name.components.map (·.getString!)

private def libraryIndex (path? : Option String) : IO (NameMap System.FilePath) := do
  let some path := path? | return {}
  let rows : Array (List String × System.FilePath) ←
    IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  return rows.foldl (fun m (parts, file) => m.insert (parts.foldl Name.str .anonymous) file) {}

/-- A streaming scan first reads one JSON string. The remaining lines
    acknowledge members checked and extracted by the archive reader. -/
private def scanInput (fetchMembers : Bool) : IO String := do
  let input ← IO.getStdin
  if fetchMembers then IO.ofExcept (Json.parse (← input.getLine) >>= fromJson?)
  else input.readToEnd

private def fetchMember (mod : Name) (path : String) : IO Unit := do
  let output ← IO.getStdout
  output.putStrLn ("llvqm.member/1 " ++ (toJson (moduleParts mod, path)).compress)
  output.flush
  unless (← (← IO.getStdin).getLine).trimAscii == "ok".toSlice do
    throw (IO.userError s!"archive reader did not provide {path}")

/-- Inspect just this module's declarations. Never evaluate a manifest. -/
private def readManifest (info : ModuleData) (mod : Name) (chain : String)
    (reserved := `LLVQM.ABI.Manifest) : IO (Option String) := do
  let mut result := none
  for c in info.constants do
    let name := (privateToUserName? c.name).getD c.name
    if reserved.isPrefixOf name then
      if result.isSome then throw (IO.userError s!"duplicate ABI manifest: {chain}")
      unless c.name == reserved ++ mod do
        throw (IO.userError s!"ABI module name mismatch or reserved declaration: {chain}: {c.name}")
      let .defnInfo d := c | throw (IO.userError s!"invalid ABI declaration: {chain}")
      unless d.type.isConstOf ``String && d.levelParams.isEmpty do
        throw (IO.userError s!"invalid ABI manifest type: {chain}")
      let .lit (.strVal payload) := d.value |
        throw (IO.userError s!"ABI manifest must be a string literal: {chain}")
      result := some payload
  return result

private def importNames (imports : Array Import) := imports.map fun imp => moduleParts imp.module

/-- Freeze non-SDK inputs so the importer consumes the bytes inspected in preflight. -/
private def moduleArtifacts (file : System.FilePath) (isObject : Bool)
    (dir? : Option System.FilePath) : IO (ModuleData × ImportArtifacts) := do
  let bind (path : System.FilePath) (part : String) : IO System.FilePath := do
    let some dir := dir? | return path
    let dst := dir / ("module." ++ part)
    IO.FS.writeBinFile dst (← IO.FS.readBinFile path)
    return dst
  if let some dir := dir? then IO.FS.createDirAll dir
  let first ← bind file (if isObject then "oq" else "olean")
  let (info, _) ← readModuleData first
  let mut parts := #[first]
  let mut ir := #[]
  if info.isModule then
    if isObject then throw (IO.userError s!"expected a single Lean object: {file}")
    for ext in ["olean.server", "olean.private"] do
      parts := parts.push (← bind (file.withExtension ext) ext)
  if !isObject && (← (file.withExtension "ir.sig").pathExists) then
    for ext in ["ir.sig", "ir"] do
      ir := ir.push (← bind (file.withExtension ext) ext)
  return (info, ⟨#[parts, ir]⟩)

/-- Only consider the requested module. Ordinary Lean imports keep Lean's
    package search order, including its choice of root for nested names. -/
private def resolveImport (opts : ObjectOptions) (mod : Name) (chain : String)
    (member? : Option System.FilePath) :
    IO (System.FilePath × Bool) := do
  if let some (_, file) := (opts.localSources?.getD #[]).find? (·.1 == mod) then
    return (file, false)
  if let some (_, file) := opts.inputs.find? (·.1 == mod) then
    return (file, true)
  let mut objects := member?.toArray
  for root in opts.roots do
    let file := modToFilePath root mod "oq"
    if ← file.pathExists then
      let file ← IO.FS.realPath file
      unless objects.contains file do objects := objects.push file
  if objects.isEmpty then
    let file ← try findOLean mod catch ex =>
      throw (IO.userError s!"unresolved module: {chain}\n{ex}")
    unless ← file.pathExists do throw (IO.userError s!"unresolved module: {chain}")
    return (file, false)
  if let some olean ← (← searchPathRef.get).findModuleWithExt "olean" mod then
    objects := objects.push olean
  if objects.size > 1 then
    let files := String.intercalate ", " (objects.toList.map toString)
    throw (IO.userError s!"ambiguous module: {chain}: {files}")
  return (objects[0]!, true)

/-- Inspect resolved module headers before elaborating project code. This
    enforces a dependency boundary; it is not a sandbox for Lean programs. -/
private partial def visit (opts : ObjectOptions) (stdlib : System.FilePath) (mod : Name)
    (chain : String) (active : NameSet) : StateT Dependencies IO Unit := do
  if (← get).seen.contains mod then return
  let path := s!"{chain} → {mod}"
  if active.contains mod then throw (IO.userError s!"cyclic import: {path}")
  if mod.getRoot == `Mathlib then throw (IO.userError s!"mathlib dependency: {path}")
  if let some i := (← get).planned.find? mod then
    modify fun d => { d with seen := d.seen.insert mod, required := d.required.push i }
    return
  let member? := (← get).libraries.find? mod
  let (file, isObject) ← resolveImport opts mod path member?
  -- Resolve explicit inputs first. Resume this same header walk only
  -- after the reader has verified the selected archive member.
  if member? == some file && !(← file.pathExists) then
    if (← get).fetchMembers then
      fetchMember mod path
    else
      modify fun d => { d with seen := d.seen.insert mod, requests := d.requests.push (moduleParts mod, path) }
      return
  if isObject || !file.toString.startsWith (stdlib.toString ++ "/") then
    let sdk := (← IO.appPath).parent.get!.parent.get! / "lib" / "lean"
    let isSDK := !isObject && mod.getRoot == `LLVQM && file == modToFilePath sdk mod "olean"
    let index := (← get).objects.size
    let dir? := if isSDK then none else opts.snapshot?.map (· / toString index)
    let (info, arts) ← try moduleArtifacts file isObject dir? catch ex =>
      throw (IO.userError s!"cannot read module {path} ({file}): {ex}")
    let manifest ← if isSDK then pure none else readManifest info mod path
    let index ← if isSDK then pure none else readManifest info mod path `LLVQM.ABI.Index
    let row := Json.mkObj [
      ("module", toJson (moduleParts mod)), ("chain", toJson path), ("file", toJson file),
      ("kind", toJson (if isSDK then "sdk" else if isObject then "oq" else "olean")),
      ("plain", toJson (isObject && Control.Source.ObjectEntry.plain info)),
      ("artifacts", toJson arts), ("imports", toJson (importNames info.imports)),
      ("manifest", toJson manifest), ("index", toJson index)]
    modify fun d => { d with objects := d.objects.insert mod arts, modules := d.modules.push row }
    for imp in info.imports do
      visit opts stdlib imp.module path (active.insert mod)
  modify fun d => { d with seen := d.seen.insert mod }

private def sourceHeader (source file : String) : IO (Array Import × String.Pos.Raw) := do
  let (header, state, messages) ← Parser.parseHeader (Parser.mkInputContext source file)
  if messages.hasErrors then
    let some msg := messages.toList.head? | throw (IO.userError s!"{file}: invalid import header")
    throw (IO.userError s!"{file}:{msg.pos.line}:{msg.pos.column + 1}: error: invalid import header, {← msg.data.toString}")
  return (Lean.Elab.headerToImports header, state.pos)

private abbrev Sources := Array (Name × (String × String))

private def sourceIndices (sources : Sources) : IO (NameMap Nat) := do
  let mut indices : NameMap Nat := {}
  for h : i in [:sources.size] do
    let name := sources[i].1
    if indices.contains name then throw (IO.userError s!"duplicate input module {name}")
    indices := indices.insert name i
  return indices

/-- Use Lean's import parser to order the sources in a single link invocation. -/
private def sourceDeps (sources : Sources) : IO (Array (Array Nat)) := do
  let indices ← sourceIndices sources
  sources.mapM fun (_, (file, source)) => do
    let (imports, _) ← sourceHeader source file
    return imports.filterMap fun imp => indices.find? imp.module

/-- Keep the parser's import ranges for missing, cyclic and incompatible modules.
    The prefix is the only user text sent to the outer module parser. -/
private def inspectionPlan (sources : Sources) : IO Json := do
  let indices ← sourceIndices sources
  let rows ← sources.mapM fun (_, (file, source)) => do
    let input := Parser.mkInputContext source file
    let (header, state, messages) ← Parser.parseHeader input
    if messages.hasErrors then
      let errors ← (messages.toList.filter (·.severity == .error)).mapM fun msg => msg.toJson
      return Json.mkObj [("errors", toJson errors), ("deps", .arr #[])]
    let imports := Lean.Elab.headerToImports header
    let mut ranges := #[]
    for imp in imports do
      if let some id := header.raw.find? (fun s => s.isIdent && s.getId == imp.module) then
        let p := input.fileMap.toPosition (id.getPos?.getD 0)
        let q := input.fileMap.toPosition (id.getTailPos?.getD 0)
        ranges := ranges.push (Json.mkObj [
          ("module", toJson imp.module.toString), ("input", toJson (indices.find? imp.module)),
          ("line", toJson p.line),
          ("column", toJson (p.column + 1)), ("endLine", toJson q.line),
          ("endColumn", toJson (q.column + 1))])
    return Json.mkObj [
      ("header", .str (String.Pos.Raw.extract source 0 state.pos)),
      ("ranges", .arr ranges),
      ("deps", toJson (imports.filterMap fun imp => indices.find? imp.module))]
  return .arr rows

/-- Parse only headers. Explicit sources shadow stale objects on the search path.
    Read other modules without elaborating the input or running initializers. -/
private def makeDeps (sources : Sources) (opts : ObjectOptions)
    (libraries : NameMap System.FilePath) (fetchMembers := false) : IO Json := do
  let planned ← sourceIndices sources
  let sysroot ← findSysroot
  initSearchPath sysroot
  let stdlib ← getLibDir sysroot
  let scan (file : String) (imports : Array Import) : IO Json := do
    let (_, deps) ← (imports.forM fun imp =>
      visit opts stdlib imp.module file {}).run { planned, libraries, fetchMembers }
    return Json.mkObj [("required", toJson deps.required), ("modules", .arr deps.modules),
                       ("requests", toJson deps.requests)]
  let rows ← sources.mapM fun (_, (file, source)) => do
    let (imports, _) ← sourceHeader source file
    scan file imports
  if opts.inputs.isEmpty then return .arr rows
  -- A previously compiled consumer may itself import one of the sources.
  -- Resolve its graph too, without implicitly importing it into that source.
  let objects ← scan "link" (opts.inputs.map fun (moduleName, _) => {module := moduleName})
  return .arr (rows.push objects)

private def preflight (source file : String) (opts : ObjectOptions)
    (libraries : NameMap System.FilePath := {}) (fetchMembers := false) :
    IO (ModuleSetup × Json × String.Pos.Raw) := do
  let sysroot ← findSysroot
  initSearchPath sysroot
  let (initial, endPos) ← sourceHeader source file
  let mut imports := initial
  let mut explicit : NameMap System.FilePath := {}
  for (name, path) in opts.inputs do
    if let some other := explicit.find? name then
      throw (IO.userError s!"duplicate input module {name}: {other}, {path}")
    explicit := explicit.insert name path
    unless imports.any (·.module == name) do
      imports := imports.push { module := name }
  -- Bind temporary modules to their exact paths without injecting any imports.
  let resolved := { opts with inputs := opts.inputs ++ opts.available?.getD #[] }
  let active := opts.output?.map (fun n => ({} : NameSet).insert n) |>.getD {}
  let stdlib ← getLibDir sysroot
  let (_, deps) ← (imports.forM fun imp =>
    visit resolved stdlib imp.module file active).run { libraries, fetchMembers }
  let setup : ModuleSetup := { name := opts.output?.getD `_stdin, importArts := deps.objects
                               imports? := if opts.inputs.isEmpty then none else some imports }
  return (setup, Json.mkObj [
    ("requests", toJson deps.requests),
    ("header", toJson (String.Pos.Raw.extract source 0 endPos)),
    ("modules", .arr deps.modules), ("imports", toJson (importNames imports)),
    ("module", toJson (moduleParts setup.name)), ("sysroot", toJson sysroot),
    ("lean", toJson Lean.versionString), ("commit", toJson Lean.githash),
    ("target", toJson System.Platform.target)], endPos)

private def prepareSource (source file mode : String) (asModule := false) : IO Unit := do
  let (_, _, endPos) ← preflight source file {}
  -- Retain the parsed imports, including multiline comments. No source
  -- command is executed by the unrestricted outer Lean frontend.
  let imports := String.Pos.Raw.extract source 0 endPos
  let command := if mode == "llc1" then "#llc_file"
    else if asModule then s!"#control_module {repr mode}" else s!"#control_file {repr mode}"
  IO.println s!"{imports}\n{command} {repr source}"

/-- One checked classical program and one input object per session. Only
    additional step counts may follow. A closed input releases the state. -/
private def controlSession : IO Unit := do
  let program ← IO.ofExcept (Control.readClassical (← (← IO.getStdin).getLine).trimAscii.toString)
  Control.serve (Control.startJson program · (some 16777216))

private structure Request where
  action : String
  flow : Flow
  passes : Option (List String) := none
  priorWires : Option (List Nat) := none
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
  | "warnings" => return (toJson (← p.warnings (r.priorWires.getD []))).compress
  | "phasePlan" =>
    let some capacity := r.capacity | throw "missing capacity"
    let some device := r.device | throw "missing device"
    let q ← p.optimize (r.passes.getD [])
    let merged := if r.rules.getD Routing.currentRules ≥ 3 then Target.Check.mergedResiduals (r.rules.getD Routing.currentRules)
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
  | "passes" => return (toJson p.safePasses).compress
  | "availablePasses" => return (toJson p.defaultPasses).compress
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

private def pythonCommand (root : System.FilePath) : IO String := do
  if let some py ← IO.getEnv "LLVQM_PYTHON" then return py
  let localPy := root / ".venv" / "bin" / "python"
  -- A relocated virtualenv may still have an executable but no standard library.
  if ← localPy.pathExists then
    try
      let check ← IO.Process.output { cmd := localPy.toString, args := #["-I", "-S", "-c", "pass"] }
      if check.exitCode == 0 then return localPy.toString
    catch _ => pure ()
  return "python3"

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "--native-cli" :: rest => CLI.main rest
    | ["--link-native"] =>
      -- Internal llvqm.link/1 transport. The frontend has already staged
      -- the selected inputs. Inherit its working directory and all streams.
      let helper := (← IO.appPath).parent.get! / "llvqm-link"
      let child ← IO.Process.spawn { cmd := helper.toString }
      child.wait
    | ["--select-control"] =>
      let request ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd) >>= fromJson?)
      Control.Source.ObjectEntry.run request
      return 0
    | ["--prepare-shot"] =>
      -- Validate bindings and capacity before publishing a standalone program.
      -- Preparing a plan does not start a shot or require runtime port values.
      let input ← IO.getStdin
      let c ← IO.ofExcept (Control.readIR (← input.getLine).trimAscii.toString)
      let (bindings, limit) ← IO.ofExcept (Json.parse (← input.getLine) >>= fromJson?)
      let plan ← IO.ofExcept (Control.prepare c bindings limit)
      IO.println plan.size
      return 0
    | ["--shot-session", "2"] =>
      let c ← IO.ofExcept (Control.readIR (← (← IO.getStdin).getLine).trimAscii.toString)
      Control.serveShots (Control.prepare c · ·)
      return 0
    | ["--shot-session", "1"] =>
      let c ← IO.ofExcept (LLVQM.readIR (← (← IO.getStdin).getLine))
      Control.serveShots (Control.prepareLegacy c · ·)
      return 0
    | ["--control-session"] =>
      controlSession
      return 0
    | ["--make-deps", opts] | ["--make-deps", opts, _] | ["--make-deps", opts, _, "--fetch-members"]
    | ["--link-deps", opts] | ["--link-deps", opts, _] | ["--link-deps", opts, _, "--fetch-members"] =>
      let fetch := args[3]? == some "--fetch-members"
      let doc ← IO.ofExcept (Json.parse (← scanInput fetch))
      let options : ObjectOptions ← if args.head? == some "--make-deps" then do
          pure {roots := ← IO.ofExcept (Json.parse opts >>= fromJson?)}
        else IO.ofExcept (Json.parse opts >>= fromJson?)
      let deps ← makeDeps (← IO.ofExcept (fromJson? doc)) options (← libraryIndex args[2]?) fetch
      IO.println deps.compress
      return 0
    | ["--source-deps"] =>
      let doc ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd))
      let deps ← sourceDeps (← IO.ofExcept (fromJson? doc))
      IO.println (toJson deps).compress
      return 0
    | ["--inspection-plan"] =>
      let doc ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd))
      IO.println (← inspectionPlan (← IO.ofExcept (fromJson? doc))).compress
      return 0
    | ["--check-imports", file] =>
      discard <| preflight (← (← IO.getStdin).readToEnd) file {}
      return 0
    | ["--pack-object", file, name, bytes, output] =>
      let (info, _) ← readModuleData file
      let mod ← IO.ofExcept (fromJson? (α := Name) (.str name))
      let some _ ← readManifest info mod file `LLVQM.ABI.Index
        | throw (IO.userError "missing object index")
      let packed ← withPayload info (← IO.FS.readBinFile bytes)
      saveModuleData output mod packed
      return 0
    | ["--read-abi", file, name] =>
      let (info, _) ← readModuleData file
      let mod ← IO.ofExcept (fromJson? (α := Name) (.str name))
      let payload ← readManifest info mod file
      let index ← readManifest info mod file `LLVQM.ABI.Index
      IO.println (Json.mkObj [("manifest", toJson payload), ("index", toJson index),
        ("imports", toJson (importNames info.imports))]).compress
      return 0
    | ["--check-imports", file, options] | ["--abi-imports", file, options]
    | ["--abi-imports", file, options, _] | ["--abi-imports", file, options, _, "--fetch-members"] =>
      let fetch := args[4]? == some "--fetch-members"
      let opts ← IO.ofExcept (Json.parse options >>= fromJson? (α := ObjectOptions))
      let (setup, graph, _) ← preflight (← scanInput fetch) file opts (← libraryIndex args[3]?) fetch
      if args.head? == some "--check-imports" then IO.println (toJson setup).compress
      else IO.println (Json.mkObj [("setup", toJson setup), ("graph", graph)]).compress
      return 0
    | ["--prepare-llc", file] =>
      prepareSource (← (← IO.getStdin).readToEnd) file "llc1"
      return 0
    | ["--prepare-control", mode, file] | ["--prepare-control-module", mode, file] =>
      unless mode == "llc" || mode == "llq" do throw (IO.userError "expected llc or llq")
      prepareSource (← (← IO.getStdin).readToEnd) file mode (args.head? == some "--prepare-control-module")
      return 0
    | ["--rule"] =>
      let rule ← IO.ofExcept <| LLVQM.IR.Rule.parse (← (← IO.getStdin).readToEnd)
      IO.println rule.render
      return 0
    | ["--assist"] =>
      IO.println (← IO.ofExcept (assist (← (← IO.getStdin).readToEnd)))
      return 0
    | _ =>
      let build := (← IO.appPath).parent.get!.parent.get!
      unless ← CLI.Runtime.development build do return ← CLI.main args
      let root := build.parent.get!.parent.get!
      let py ← pythonCommand root
      let child ← IO.Process.spawn { cmd := py, args := #[toString (root / "python" / "cli.py")] ++ args.toArray }
      child.wait
  catch e =>
    IO.eprintln e.toString
    return 1
