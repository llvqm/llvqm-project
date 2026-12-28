import Driver.Dependencies

/-! Compile independent units to ordinary Lean modules with a checked,
target-independent payload. Stage the complete batch before publishing. -/
namespace LLVQM.CLI
open Lean System

def readSources (d : Diagnostics) (files : Array String) : IO (Array Source) :=
  files.mapM fun file => Source.read d file (sourceLanguage file)

/-- A source upstream of an explicit object must never implicitly import
that object. It would introduce a false cycle and change the ABI identity. -/
def planSources (r : Runtime) (sources : Array Source) (modules : ABI.Inputs)
    (f : Option Frontend := none) (inputs : ABI.Inputs := #[]) :
    IO (Array Nat × Std.HashSet Nat) := do
  let headers := (sourceHeaders (modules.map Prod.fst) sources).compress
  if let some frontend := f then
    if !inputs.isEmpty || ((!frontend.includes.isEmpty || !r.libraries.isEmpty) && sources.size > 1) then
      let opts := Json.mkObj [("roots", toJson frontend.includes), ("inputs", toJson inputs)]
      let raw ← r.importPlan #["--link-deps", opts.compress] headers frontend.env
      let rows ← IO.ofExcept raw.getArr?
      let all ← rows.mapM (getAs (α := Array Nat) · "required")
      let required := Std.HashSet.ofArray all.flatten
      let extra := if inputs.isEmpty then #[] else all.back!
      let deps := (all.extract 0 sources.size).mapIdx fun i row =>
        if required.contains i then row else row ++ extra
      return (← sourceOrder sources deps, required)
  let deps ← IO.ofExcept (fromJson? (← parse (← r.invoke #["--source-deps"] headers)))
  return (← sourceOrder sources deps, {})

def Build.compileUnit (b : Build) (f : Frontend) (src : Source) (output : String × FilePath)
    (relative : String) (available : ABI.Inputs) (inputs : ABI.Inputs := #[]) : IO Unit := do
  b.traceCmd ["compile", src.file]
  let (mod, path) := output
  let r := b.runtime
  ensureParent path
  IO.FS.withTempDir fun work => do
    let opts := [("output", .str mod), ("available", toJson available), ("inputs", toJson inputs)]
    let imports ← f.preflight src work opts
    let graph := imports.graph
    let manifest ← b.session.check graph src.mode true
    let original ← b.session.describe src graph
    b.record src.file graph
    let payload := manifest.compress
    let id ← OQ.sourceId r (field graph "module")
    let body := if src.classical || src.control then imports.header ++ "\n" ++ inspectionCommand src false
      else src.body
    let body := body ++ "\ndef _root_.LLVQM.ABI.Manifest." ++ mod ++ " : _root_.String := " ++
      (toJson payload).compress ++ "\n#llvqm_object_index\n"
    let c := work / "module.c"
    let env : Env := #[("LLVQM_OBJECT", some "1"), ("LLVQM_EMIT_OBJECT", some src.mode),
      ("LLVQM_DEBUG_SOURCE", some id)]
    let args := #["--stdin", s!"--setup={imports.setup}", "-c", c.toString, "-o", path.toString]
    b.traceCmd ("lean" :: args.toList ++ ["-DElab.async=false", "--json"])
    original.runLean b.diagnostics (f.lean args env) body
    let saved ← parse (← r.invoke #["--read-abi", path.toString, mod] "" f.env)
    require (string saved "manifest" == payload && field saved "imports" == field graph "imports")
      s!"{src.file}: ABI manifest or imports changed during compilation"
    let bytes ← IO.FS.readBinFile c
    let data ← OQ.build r mod path bytes saved src.file work b.session.debug (b.args.value? "--root")
    IO.FS.writeBinFile path data
    let key ← getAs (α := ABI.Module) graph "module"
    b.session.sources.modify (·.insert key src.file)
    b.session.sourceLines.modify (·.insert id src.text)
    let name := (← IO.FS.realPath path).toString
    b.aliases.modify (·.insert name src.file)
    let savedName := "sources/" ++ relative
    b.save (withSuffix savedName "lean") body.toUTF8
    b.save (withSuffix savedName "abi.json") (payload ++ "\n").toUTF8
    b.save (withSuffix savedName "c") bytes

def previewModules (b : Build) (sources : Array String) (objects : ABI.Inputs)
    (order : Array Nat) (publish : Bool) : IO Unit := do
  for i in order do
    let (mod, output) := objects[i]!
    report ["compile", sources[i]!]
    report ["lean", "--stdin", "--setup=<tmp>/setup.json", "-DElab.async=false",
      "-c", "<tmp>/module.c", "-o", output.toString]
    report ["llvqm", "--pack-object", output.toString, mod, "<tmp>/object.bin", "<tmp>/packed.olean"]
    if publish then
      report ["write", output.toString]
      if let some mode := b.args.value? "-save-temps" then report ["save-temps", defaultTemp output.toString mode]

def objectOutputs (a : Arguments) : IO (Array String) := do
  checkOption (!a.any ["--check-abi", "--allow-legacy"])
    "-c requires verified dependencies and cannot use --check-abi or --allow-legacy"
  checkOption (!a.any ["--entry", "--stage", "--bind", "--max-qubits"])
    "-c does not accept --entry, --stage, --bind or --max-qubits"
  if a.has "-o" then
    checkOption (a.files.size == 1) "-c cannot use -o with multiple inputs"
    checkOption (extension a.output == "oq") "-c requires an output path ending in .oq"
  let mut outputs := #[]
  for file in a.files do
    checkOption (["llq", "llc", "lean"].contains (extension file))
      s!"-c requires .llq, .llc or .lean inputs, got {file}"
    let target := a.value "-o" (withSuffix (baseName file) "oq")
    checkOption (!(← a.files.anyM fun path : String => aliases target path)) "-c cannot overwrite an input"
    checkOption (!outputs.contains target) s!"duplicate output {target}"
    outputs := outputs.push target
  return outputs

def compileObjects (b : Build) : IO UInt32 := do
  let a := b.args
  let outputs ← objectOutputs a
  Make.checkOutputs a outputs
  let first := FilePath.mk outputs[0]!
  if !a.has "-###" then ensureParent first
  let modules ← ABI.objectInputs outputs (a.value? "--root")
  if a.has "-###" then
    let order ← if a.files.size == 1 then pure #[0] else do
      pure (← planSources b.runtime (← readSources b.diagnostics a.files) modules).1
    previewModules b a.files modules order true
    return 0
  let sources ← readSources b.diagnostics a.files
  let f ← b.runtime.frontend a.includes
  let (order, _) ← planSources b.runtime sources modules (some f)
  adjacentTemp first fun work => do
    let mut staged : ABI.Inputs := #[]
    let probe := work / "names"
    IO.FS.createDir probe
    for (mod, output) in modules do
      require (!(← output.isDir)) s!"output is a directory: {output}"
      let file := output.fileName.getD ""
      let token := probe / file
      checkOption (!(← token.pathExists)) s!"duplicate output {output}"
      newFile token .empty
      staged := staged.push (mod, work / file)
    for i in order do
      let output := outputs[i]!
      b.compileUnit f sources[i]! staged[i]! (baseName output) staged
      let path := (← IO.FS.realPath staged[i]!.2).toString
      b.aliases.modify (·.insert path output)
      b.queue output
      b.current.set {}
    b.withDeps outputs (owners := some a.files) do
      for i in order do
        IO.FS.rename staged[i]!.2 outputs[i]!
        b.traceCmd ["write", outputs[i]!]
    return 0

end LLVQM.CLI
