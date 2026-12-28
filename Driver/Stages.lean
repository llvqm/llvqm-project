import Driver.Inputs
import Driver.LLVM
import Driver.Optimize
import Driver.Warnings
import Driver.DeviceDriver

/-! Stage emission is a single transaction. Compute all requested
representations from one specialization per entry, then stage the entire
batch and its optional companions before replacing any output. -/
namespace LLVQM.CLI
open Lean System

def Arguments.enabled (a : Arguments) (name : String) : Bool :=
  let positive := "-f" ++ name
  let negative := "-fno-" ++ name
  (a.options.filter (fun p => p.1 == positive || p.1 == negative)).back?.map Prod.fst == some positive

def deviceSuffix (arch : String) : String :=
  match arch with
  | "kingston" => "qasm" | "forte" => "json" | "h2" => "bc" | _ => "out"

def Build.additionalInputs (b : Build) (staged : Array String) (device : Bool) : IO (Array String) := do
  let a := b.args
  let policy ← a.policy
  let mut inputs := staged
  if !staged.isEmpty || a.debug || a.has "-save-temps" || device || policy.reporting || policy.requested then
    for path in a.files ++ staged do
      if !["llqir","llcir"].contains (extension path) then continue
      let file := Companion.sidecar path
      if (← (FilePath.mk file).metadata.toBaseIO).toOption.any (·.type == .file) then inputs := inputs.push file
  if device then
    inputs := inputs.push (b.runtime.project / "profiles" / (a.arch ++ ".json")).toString
    inputs := inputs ++ (← PlacementCost.paths a)
  return inputs

def Arguments.checkDriver (a : Arguments) : IO Unit := do
  let common := ["-v","-###","-save-temps","-g","-g0","--passes","-march","-mtune","--inputs",
    "--calibration","--noise-model","--profile-use","--prefer-estimated","-arch","--lean-sdk","--linker",
    "-mmacosx-version-min","-o","-I","-L","-l","--root","--check-abi","--abi-profile","--allow-legacy",
    "--entry","--stage","--max-qubits","--bind"]
  let modes := ["-E","-c","-S","-M","-MM","-MD","-MMD","-MP","-MF","-MT","-MQ","-fsyntax-only"]
  for (key, _) in a.options do
    if key.startsWith "-W" || key.startsWith "-O" || (key.startsWith "-f" && key != "-fsyntax-only") then continue
    checkOption (common.contains key || a.command == "driver" && modes.contains key) s!"unrecognized arguments: {key}"
  discard <| a.bindings
  discard <| a.natural "--max-qubits"
  let linking := !a.any ["--check-abi","--abi-profile","-c","-E","-fsyntax-only","-S","-M","-MM"]
  let nativeLink := linking && a.arch.isEmpty
  a.choice "-march" ("generic" :: Device.names)
  a.choice "-mtune" ("generic" :: Device.names)
  let stages := a.all "--stage"
  let device := !a.arch.isEmpty && (linking || a.has "-S" && (stages.contains "device" || stages.contains "all"))
  checkOption (!linking || a.arch.isEmpty || !a.has "--max-qubits")
    "--max-qubits is a local simulator limit, -march uses the device capacity"
  let paths ← PlacementCost.paths a
  checkOption (device || !a.has "--inputs" && paths.isEmpty)
    "--inputs and placement profiles require a device output. Choose -march and emit a device file."
  discard <| a.deviceInputs
  checkOption (!a.has "--linker" || nativeLink) "--linker requires a host executable link"
  checkOption (!a.enabled "host-lto" || nativeLink)
    "-fhost-lto requires a host executable link. Omit it for a device file or intermediate output."
  checkOption (!a.enabled "lto" || linking) "-flto is a link option. Use it when linking the inputs with llvqm or qlink."
  checkOption (nativeLink || !a.any ["-arch","--lean-sdk","-mmacosx-version-min"])
    "-arch, --lean-sdk and -mmacosx-version-min apply only to executable links"
  checkOption (!a.files.any (fun f => extension f == "aq")) "use -L DIR -lNAME to resolve imports from DIR/libNAME.aq"
  checkOption (["","cwd","obj"].contains (a.value "-save-temps")) "expected -save-temps, -save-temps=cwd or -save-temps=obj"
  discard <| a.policy
  if let some out := a.value? "-o" then
    let inputs := if linking && a.savedInput then a.files ++ a.all "--stage" else a.files
    for file in inputs do
      if ["llqir","llcir"].contains (extension file) then
        let info := Companion.sidecar file
        if a.debug || (← (FilePath.mk info).pathExists) then
          checkOption (!(← aliases info out)) "cannot overwrite an input's debug information"

def irStages := ["checked", "bound", "llqir", "lowered"]
def emissionStages := irStages ++ ["qir"] ++ LLVM.hostStages

def Arguments.stageNames (a : Arguments) : IO (Array String) := do
  let names := a.all "--stage"
  if names.isEmpty then
    checkOption (!a.savedInput) "-S expects .llc, .lean, .llq or .oq inputs, select --stage to process saved .llqir or .llcir data"
    return #["llqir"]
  if names.contains "all" then
    checkOption (names.size == 1) "--stage all cannot be combined with another --stage"
    return if a.arch.isEmpty then emissionStages.toArray else emissionStages.toArray.push "device"
  let mut stages := #[]
  for name in names do
    let stage := match name with
      | "frontend" | "raw" => "checked"
      | "optimized" | "ir" => "llqir"
      | "numeric" => "lowered" | "bc" => "bitcode" | "assembly" => "asm"
      | _ => name
    checkOption (stage != "device" || !a.arch.isEmpty) "--stage device requires -march=kingston, forte or h2"
    checkOption (emissionStages.contains stage || stage == "device")
      s!"unknown -S --stage '{name}', choose from {String.intercalate ", " emissionStages}, all"
    checkOption (!stages.contains stage) s!"duplicate -S --stage {stage}"
    stages := stages.push stage
  return stages

def stagePath (owner stage arch : String) : String := Id.run do
  let file := baseName owner
  let ext := extension file
  if ["llc","llcir"].contains ext && ["checked","bound","llqir"].contains stage then
    if stage == "llqir" then return withSuffix file (if ext == "llc" then "llcir" else "optimized.llcir")
    return withSuffix file (stage ++ ".llcir")
  let suffix := match stage with
    | "checked" | "bound" | "lowered" => stage ++ ".llqir"
    | "llqir" => if ext == "llqir" then "optimized.llqir" else "llqir"
    | "llvm" => "ll" | "bitcode" => "bc" | "asm" => "s"
    | "device" => "device." ++ deviceSuffix arch
    | _ => stage
  return withSuffix file suffix

def distributeBindings (programs : Array Json) (bindings : IR.Bindings) : IO (Array IR.Bindings) := do
  let params := programs.map (strings · "params")
  for (name, _) in bindings do
    require (params.any (·.contains name)) s!"unknown parameter '{name}'"
  return params.map fun names => bindings.filter fun (name, _) => names.contains name

structure Circuit where
  checked : Json
  bound : Json
  optimized : Json
  lowered : Json
  originalMap : SourceMap
  info : SourceMap
  log : Option OptLog
  bindings : IR.Bindings
  policy : Policy

def Build.circuit (b : Build) (ir : Json) (info : SourceMap) (bindings : IR.Bindings)
    (policy : Policy) (stages : Array String) : IO Circuit := do
  let bind := stages.any (· != "checked")
  let opt := stages.any (fun s => !["checked","bound"].contains s)
  let lower := stages.any (fun s => ["lowered","qir"].contains s || LLVM.hostStages.contains s)
  let r := b.runtime
  if bind && !bindings.isEmpty then b.traceCmd ["kernel","bind"]
  let bound ← if bind then Gate.bind r ir bindings else pure ir
  let (optimized, log) ← if opt then do
      let (result, log) ← Optimize.run r b.diagnostics bound policy info
      pure (result, some log)
    else pure (bound, none)
  let mut lowered := Json.null
  if lower then
    b.traceCmd ["kernel","lower"]
    let original ← r.kernel ir "lower" [("bindings", toJson bindings)]
    lowered ← if policy.level != some "0" || policy.requested then r.kernel optimized "lower" else pure original
  return {
    checked := ir, bound, optimized, lowered, originalMap := info,
    info := (log.map OptLog.info).getD info, log, bindings, policy}

def Circuit.graph (c : Circuit) (stage : String) :=
  match stage with
  | "checked" => c.checked
  | "bound" => c.bound
  | "llqir" | "device" => c.optimized
  | _ => c.lowered

def Circuit.debugMap (c : Circuit) (stage : String) :=
  if ["checked","bound"].contains stage then c.originalMap else c.info

def Circuit.snapshot (c : Circuit) (r : Runtime) (stop : String) (root : Option String)
    (initial : Files := {}) : IO Files := do
  let mut files := initial
  for stage in irStages do
    let name := if stage == "llqir" then "optimized" else stage
    let graph := c.graph stage
    let suffix := if hostIR graph then ".host.json" else ".llqir"
    files := files.insert (name ++ suffix) (irText graph).toUTF8
    if stage == "llqir" then
      if let some log := c.log then for (file,data) in ← log.files r root do files := files.insert file data
    if stage == stop || (stop == "device" && stage == "llqir") then break
  return files

def Build.previewStages (b : Build) (policy : Policy) (stages : Array String) : IO UInt32 := do
  let a := b.args
  let (owners, _) ← b.previewOwners true
  for name in owners do
    if owners.size > 1 || (a.files.size > 1 && !a.has "--entry" && a.files.all (fun f => extension f != "oq")) then
      report ["if","entry","in",name]
    report (["emit",name,policy.label] ++ stages.toList)
    if stages.any (· != "checked") then
      if a.has "--bind" then report (["kernel","bind"] ++ (a.all "--bind").toList)
      if (policy.level != some "0" || policy.requested) && stages.any (fun s => !["checked","bound"].contains s) then
        report ["kernel","opt",policy.label]
    if stages.any (fun s => (LLVM.hostStages ++ ["lowered","qir"]).contains s) then report ["kernel","lower"]
    if stages.any LLVM.hostStages.contains then LLVM.preview 1 stages false
    if stages.contains "device" then Device.reportSelection b policy
    let mut deps := #[]
    for stage in stages do
      let base := stagePath name stage a.arch
      let path := a.value "-o" base
      report ["write",path]
      if a.debug then report ["write", Companion.sidecar path]
      if let some mode := a.value? "-save-temps" then
        report ["save-temps",defaultTemp (if path == "-" then base else path) mode]
      if a.deps then deps := deps.push (Make.pathFor a path (stages.size > 1))
    for dep in Make.unique deps do report ["dependencies",dep]
  return 0

structure Product where
  name : String
  owner : String
  data : ByteArray
  debug : Option ByteArray := none
  deriving Inhabited

private def checkInput (a : Arguments) (out : String) : IO Unit := do
  checkOption (!(← a.files.anyM fun src : String => aliases src out)) "-S cannot overwrite an input"
  checkOption (!(["llq","llc","lean","oq","aq","olean"].contains (extension out).toLower))
    "-S cannot write a source, object or library file"

def Build.stageProducts (b : Build) (p : Program) (policy : Policy) (params : IR.Bindings)
    (stages : Array String) : IO (Array Product) := do
  let a := b.args
  let r := b.runtime
  let track := a.debug || policy.reporting || policy.requested || a.has "-save-temps" || stages.contains "device"
  let info ← if track then SourceMap.start r p else pure {}
  if stages.contains "device" then Device.validateInput b p.ir params info
  let ir ← p.portable
  if p.control then
    require (stages.all (["checked","bound","llqir","device"].contains ·))
      "version 2 accepts -S --stage checked, bound, llqir or device"
  b.traceCmd (["emit",baseName p.owner,policy.label] ++ stages.toList)
  let host := stages.filter LLVM.hostStages.contains
  if !host.isEmpty then QIR.checkCapacity ir (← a.natural "--max-qubits" 20)
  let c ← b.circuit ir info params policy stages
  let (generated, kept) ← if !host.isEmpty then LLVM.emit b c.lowered host else pure (∅, ∅)
  let mut products := #[]
  for stage in stages do
    let base := stagePath p.owner stage a.arch
    let name := a.value "-o" base
    let graph := c.graph stage
    let mut deviceFiles : Files := {}
    let mut image := ByteArray.empty
    if stage == "device" then
      if name != "-" then Device.checkOutput b name
      let (bytes, files) ← Device.emit b graph c.info policy ir params
      image := bytes
      deviceFiles := files
    let data ← if LLVM.hostStages.contains stage then pure (generated.get! stage)
      else if stage == "qir" then do
        let text ← QIR.render graph
        QIR.verifyGenerated graph text
        pure text.toUTF8
      else if stage == "device" then pure image
      else pure (irText graph).toUTF8
    if extension name == "llcir" then
      checkOption (irStages.contains stage) "an .llcir output requires a classical IR stage"
      if p.control then discard <| r.control graph.compress true
      else discard <| r.kernel graph "checkClassical"
    let root := a.value? "--root"
    let mut debug := none
    if a.debug then debug := some (← (c.debugMap stage).encode r graph data stage policy.numeric root)
    if a.has "-save-temps" then
      let extra := if stage == "qir" then (∅ : Files).insert "circuit.qir" data
        else if LLVM.hostStages.contains stage then kept else deviceFiles
      b.queue (if name == "-" then base else name) (← c.snapshot r stage root extra)
    products := products.push {name, owner := p.owner, data, debug}
  return products

private def Build.publishStages (b : Build) (products : Array Product) (stages : Array String) :
    IO Unit := do
  let a := b.args
  if a.has "-o" then
    checkOption (products.size == 1) "-S cannot use -o with multiple outputs, omit -o or select one with --entry"
  let outputs := products.map Product.name
  if outputs == #["-"] then
    b.publish #[]
    b.traceCmd ["write","-"]
    return ← writeBytes "-" products[0]!.data
  for output in outputs do
    checkInput a output
    for file in ← PlacementCost.paths a do
      checkOption (!(← CLI.aliases file output)) "-S cannot overwrite an input"
      if a.debug then checkOption (!(← CLI.aliases file (Companion.sidecar output))) "debug output conflicts with an input"
    if a.debug then
      let dest := Companion.sidecar output
      checkOption (!(← a.files.anyM fun s : String => CLI.aliases s dest)) "debug output conflicts with an input"
      Companion.check b.runtime output
  let multi := stages.size > 1
  let extra ← b.additionalInputs #[] (stages.contains "device")
  Make.checkOutputs a outputs multi extra
  let collect := !a.has "--entry" && a.files.size > 1 && a.files.all (fun s => extension s != "oq")
  let owners := if collect then some (products.map Product.owner) else none
  let first := FilePath.mk outputs[0]!
  ensureParent first
  adjacentTemp first fun dir => do
    for item in products do
      let output := item.name
      checkOption (!(← (FilePath.mk output).isDir)) s!"output is a directory: {output}"
      let file := dir / baseName output
      checkOption (!(← file.pathExists)) s!"duplicate output {output}"
      newFile file item.data
      if let some data := item.debug then
        let dest := FilePath.mk (Companion.sidecar file.toString)
        checkOption (!(← dest.pathExists)) s!"duplicate output {dest}"
        newFile dest data
    b.withDeps outputs (owners := owners) (multi := multi) (extra := extra) do
      for output in outputs do
        let staged := dir / baseName output
        let companion := if a.debug then some (FilePath.mk (Companion.sidecar staged.toString)) else none
        Companion.publish b.runtime staged output companion a.verbose

def Build.emitStages (b : Build) : IO UInt32 := do
  let a := b.args
  let policy ← a.policy
  let stages ← a.stageNames
  checkOption (!a.any ["--check-abi","--allow-legacy"]) "-S does not accept --check-abi or --allow-legacy"
  checkOption (!a.has "--max-qubits" || stages.any LLVM.hostStages.contains)
    "-S accepts --max-qubits only for --stage llvm, bitcode, asm or all"
  if let some out := a.value? "-o" then
    checkOption (stages.size == 1) "-S cannot use -o with multiple outputs, select a single --stage"
    checkOption (out != "-" || !a.deps) "-MD and -MMD need a named IR output"
    checkOption (out != "-" || !a.debug) "-g needs a named output"
    if stages == #["device"] && out != "-" then Device.checkOutput b out
    checkInput a out
  if a.has "-###" then return ← b.previewStages policy stages
  let programs ← b.programs (collect := true)
  warnPrograms b.runtime b.diagnostics a programs
  let params ← distributeBindings (programs.map Program.ir) (← a.bindings)
  let mut products := #[]
  for p in programs, bindings in params do
    products := products ++ (← b.stageProducts p policy bindings stages)
  b.publishStages products stages
  return 0

end LLVQM.CLI
