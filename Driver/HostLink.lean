import Driver.ControlLink

/-! Driver link transactions. Generate the executable and any companions
off to the side and verify the final image before publishing anything. -/
namespace LLVQM.CLI
open Lean System

def Build.linkInputs (b : Build) (output : String) : IO (Array String) := do
  let a := b.args
  let extra := if a.savedInput then a.all "--stage" else #[]
  let mut inputs := a.files ++ extra ++ b.runtime.libraries
  if !a.arch.isEmpty then
    Device.checkOutput b output
    inputs := inputs ++ (← PlacementCost.paths a)
  for file in inputs do
    if ["llqir","llcir"].contains (extension file) then
      let info := Companion.sidecar file
      if ← (FilePath.mk info).pathExists then inputs := inputs.push info
  require (!(← inputs.anyM fun path : String => CLI.aliases path output)) "cannot overwrite a linker input"
  if a.arch.isEmpty then
    require (output != "-" && !["llq","llc","lean","oq","aq","olean","llqir","llcir"].contains (extension output).toLower)
      "expected an executable output path, use 'llvqm -c' for .oq or 'llvqm -S' or 'llvqm compile' for IR"
  require (!(← (FilePath.mk output).isDir)) s!"output is a directory: {output}"
  if a.debug then
    let dest := Companion.sidecar output
    require (!(← inputs.anyM fun path : String => CLI.aliases path dest)) "debug output conflicts with a linker input"
    require (!(← (FilePath.mk dest).isDir)) s!"output is a directory: {dest}"
    if !a.has "-###" then Companion.check b.runtime output
  let protectedFiles := if a.arch.isEmpty then inputs else
    inputs ++ Device.names.toArray.map (fun name => (b.runtime.project / "profiles" / (name ++ ".json")).toString)
  Make.checkOutputs a #[output] false (protectedFiles.extract a.files.size)
  return ← b.additionalInputs extra (!a.arch.isEmpty)

def Build.previewLink (b : Build) (policy : Policy) (output : String) (t : LinkTarget)
    (helper : Option FilePath) : IO UInt32 := do
  let a := b.args
  let (_, control) ← b.previewOwners false
  let parts := (a.all "--stage").size+1
  let lto := a.enabled "lto"
  report ["qlink", policy.label, "lower", if control then "control/2" else "qir"]
  if lto then report ["logical-lto", toString parts,"parts","check","bind","compose",policy.label]
  if a.has "--bind" then report (["kernel","bind"] ++ (a.all "--bind").toList)
  if policy.level != some "0" || policy.requested then report ["kernel","opt",policy.label]
  if control then
    ControlLink.preview b t helper
  else
    report ["kernel","lower"]
    HostLTO.qir b helper t (if lto then 1 else parts)
  report ["verify","executable index",t.os,t.cpu]
  report ["write",output]
  if a.debug then report ["write", Companion.sidecar output]
  if let some mode := a.value? "-save-temps" then report ["save-temps",defaultTemp output mode]
  if a.deps then report ["dependencies",Make.pathFor a output]
  return 0

def Build.commitLink (b : Build) (work : FilePath) (output : String) (policy : Policy)
    (unit : Lowered) (extra : Array String) : IO Unit := do
  let r := b.runtime
  let a := b.args
  let image := work / "program"
  let mut companion := none
  if a.debug then
    let stage := if a.arch.isEmpty then "executable" else "device"
    let data ← unit.info.encode r unit.ir (← IO.FS.readBinFile image) stage policy.numeric (a.value? "--root")
    newFile (work / "debug.json") data
    companion := some (work / "debug.json")
  b.queue output
  b.withDeps #[output] (extra := extra) do
    Companion.publish r image output companion a.verbose

private def Build.linkPrograms (b : Build) (output : String) : IO (Array Program) := do
  let programs ← b.programs (b.args.all "--stage")
  -- Imported files become known during specialization. Validate the
  -- depfile against them before looking up any external target tools.
  if b.args.deps then
    let mut imported := #[]
    for (_,graph) in ← b.graphs.get do imported := imported ++ (← Make.importedFiles b graph)
    Make.checkOutputs b.args #[output] false imported
  return programs

private def Build.linkDevice (b : Build) (policy : Policy) (output : String) (extra : Array String) : IO UInt32 := do
  let r := b.runtime
  let a := b.args
  let stages := a.all "--stage"
  if a.has "-###" then
    discard <| b.previewOwners false
    report ["qlink",policy.label,"lower",a.arch]
    if a.enabled "lto" then report ["logical-lto",toString (stages.size+1),"parts","check","bind","compose",policy.label]
    Device.reportSelection b policy
    report ["write",output]
    if a.debug then report ["write", Companion.sidecar output]
    if let some mode := a.value? "-save-temps" then report ["save-temps",defaultTemp output mode]
    if a.deps then report ["dependencies",Make.pathFor a output]
    return 0
  let programs ← b.linkPrograms output
  let unit ← b.lowerPrograms programs policy
  let mut source := programs.back!.ir
  let mut bindings ← a.bindings
  if programs.size > 1 && a.has "--profile-use" then
    let raw := programs.map Program.ir
    let args ← distributeBindings raw bindings
    let mut parts := #[]
    for ir in raw, params in args do
      parts := parts.push (← Gate.bind r ir params)
    source := (← LogicalLink.join r (← LogicalLink.liftStages r parts)).1
    bindings := []
  let (bytes,files) ← Device.emit b unit.ir unit.info policy source bindings
  for (name,data) in files do b.save name data
  ensureParent output
  adjacentTemp output fun tmp => do
    newFile (tmp / "program") bytes
    b.commitLink tmp output policy unit extra
  return 0

def Build.link (b : Build) : IO UInt32 := do
  let r := b.runtime
  let a := b.args
  let policy ← a.policy
  let output := a.value "-o" ("a." ++ deviceSuffix a.arch)
  let extra ← b.linkInputs output
  if !a.arch.isEmpty then return ← b.linkDevice policy output extra
  let t ← LinkTarget.select a
  let helper ← RustLink.select b
  if a.has "-###" then return ← b.previewLink policy output t helper
  if let some sdk := t.sdk then
    require (!(← beneath (← futurePath output) (← futurePath sdk))) s!"refusing to overwrite target SDK: {output}"
  let unit ← b.lowerPrograms (← b.linkPrograms output) policy
  let doc ← Executable.index b t unit.ir unit.main policy
  ensureParent output
  adjacentTemp output fun tmp => do
    let work ← IO.FS.realPath tmp
    if legacyIR unit.ir then
      HostLTO.qir b helper t unit.circuits.size work unit.circuits doc
    else ControlLink.build b t helper work unit doc
    let observed ← Executable.readIndex r (← IO.FS.readBinFile (work / "program"))
    require (observed == doc) "executable index disagrees with the selected program"
    b.save "index.json" (doc.compress ++ "\n").toUTF8
    b.commitLink work output policy unit extra
    return 0

end LLVQM.CLI
