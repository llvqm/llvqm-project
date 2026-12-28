import Driver.ControlUnits
import Driver.ControlSDK

namespace LLVQM.CLI.ControlLink
open Lean System ControlSDK ControlUnits

/-- Dry runs can inspect direct indexes. They cannot open an implicit
library or evaluate an initializer just to guess which units are needed. -/
private def directUnits (b : Build) : IO (Option (Array String)) := do
  let a := b.args
  if a.savedInput then return some #[]
  let mut indices : ABI.Rows := {}
  let mut controls : Std.HashMap String (ABI.Module × Json) := {}
  let mut targets : Array String := #[]
  for file in a.files do
    if extension file != "oq" || !(← (FilePath.mk file).pathExists) then return none
    let data ← IO.FS.readBinFile file
    if (OQ.findMagic? data).isNone then return none
    let index := (← OQ.readBytes b.runtime data).index
    let key ← getAs (α := ABI.Module) index "module"
    indices := indices.insert key index
    for e in array index "entries" do
      if !(string e "target").isEmpty then targets := targets.push (string e "target")
    for ctl in array index "controls" do controls := controls.insert (string ctl "name") (key,ctl)
  let some entry := a.value? "--entry" <|> (if targets.size == 1 then targets[0]? else none) | return none
  let mut todo := #[(entry.trimAscii.copy.takeWhile (fun (c : Char) => !c.isWhitespace)).copy]
  let mut seen : Std.HashSet String := {}
  let mut units : Array ABI.Module := #[]
  let mut hosts := false
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some (key,ctl) := controls[name]? | return none
    hosts := hosts || !(array ctl "hosts").isEmpty
    if !units.contains key then units := units.push key
    todo := todo ++ (strings ctl "calls").reverse
  if !hosts then return some #[]
  let mut pending := units
  let mut inventory : Array ABI.Module := #[]
  while !pending.isEmpty do
    let key := pending.back!
    pending := pending.pop
    let some idx := indices[key]? | continue
    if !ABI.isArray (field (field idx "abi") "imports") then return none
    for item in array (field idx "abi") "imports" do
      if string item "kind" != "oq" then continue
      let dep ← getAs (α := ABI.Module) item "module"
      if !inventory.contains dep then inventory := inventory.push dep
    for dep in ← getAs (α := Array ABI.Module) idx "imports" do
      if !units.contains dep && inventory.contains dep then
        pending := pending.push dep
        units := units.push dep
  for key in inventory do
    if !units.contains key then units := units.push key
  return some (units.map ABI.name)

private def fullLink (b : Build) (t : LinkTarget) (work : FilePath) (tools : Tools) (units : Units) : IO Unit := do
  b.traceCmd (["host-lto","full",t.os,t.cpu] ++ units.names.toList)
  let modules := (Array.range units.names.size).map fun i => (work / s!"unit{i}.bc").toString
  let mut jobs := #[]
  try
    for file in modules, i in [:modules.size] do
      let text ← utf8 (units.code[i]?.getD .empty)
      jobs := jobs.push (tools.args ++ #["-O2","-flto=full","-ffp-contract=off","-emit-llvm","-c","-x","c","-","-o",file],text)
    discard <| parallel b tools.cmd jobs tools.env
    let tail := #[tools.runtime] ++ tools.archives ++ tools.flags
    let args ← HostLTO.linkArgs work t modules tail
    discard <| ControlSDK.run b tools.cmd (tools.args ++ args) tools.env
    if !b.args.has "-###" then HostLTO.record b t work units.names modules
  catch e => t.failure (toString e)

def preview (b : Build) (t : LinkTarget) (helper : Option FilePath) : IO Unit := do
  let units ← directUnits b
  let portable := units == some #[]
  if units.isNone || portable then
    report ["qlink","embed",(template b.runtime true).toString]
    report ["qlink","portable initializer if available",minimal]
  if !portable then
    report ["qlink","embed",(template b.runtime false).toString,"if selected host symbols match"]
    report ["lean","--stdin","-DElab.async=false","-c","<tmp>/main.c"]
  if let some sdk := t.sdk then
    report (["xcrun","clang"] ++ t.flags.toList ++ ["-I",(sdk / "include").toString])
    report ["qlink","runtime",t.cpu, if (← IO.getEnv "LLVQM_MACOS_CACHE") == some "0" then "rebuild" else "check cache"]
  let names := (units.getD #["<selected user module>"]).push runner
  if let some path := helper then
    let tools ← ControlSDK.preview t portable
    if units.isNone then report ["qlink","conditional on selected callbacks","one representative user unit"]
    discard <| RustLink.invoke b path t (RustLink.controlInput names) tools.description
  else if b.args.enabled "host-lto" then
    fullLink b t "<tmp>" (← ControlSDK.preview t portable) {names}
  else report [if t.sdk.isSome then "clang" else "leanc","-O2","<selected units>",library,"-o","<tmp>/program"]

private def compile (b : Build) (dir : FilePath) (tools : Tools) (units : Units) : IO Unit := do
  let cc := tools.args ++ #["-O2","-ffp-contract=off"]
  let tail := #[tools.runtime] ++ tools.archives ++ tools.flags ++ #["-o",(dir / "program").toString]
  let mut sources := #[]
  for code in units.code, i in [:units.code.size] do
    let path := dir / s!"unit{i}.c"
    IO.FS.writeBinFile path code
    sources := sources.push path.toString
  if sources.size == 1 then return ← discard <| ControlSDK.run b tools.cmd (cc ++ sources ++ tail) tools.env
  let objects := sources.map (withSuffix · "o")
  let jobs := (sources.zip objects).map fun (src,obj) => (cc ++ #["-c",src,"-o",obj],"")
  discard <| parallel b tools.cmd jobs tools.env
  discard <| ControlSDK.run b tools.cmd (tools.args ++ objects ++ tail) tools.env

def build (b : Build) (t : LinkTarget) (helper : Option FilePath) (work : FilePath)
    (target : Lowered) (index : Json) : IO Unit := do
  let main := target.main
  let entry := string index "entry"
  let portable := !main.hosted
  let chain := if portable then entry else String.intercalate ", " (strings main.details "hosts").toList
  b.traceCmd ["qlink",entry,"control/2",t.os,t.cpu]
  try
    let tools ← ControlSDK.select b t work portable
    let units ← generate b work target index
    let mut sources : Files := {}
    let mut artifacts := #[]
    for data in units.code, i in [:units.code.size] do
      let file := s!"unit{i}.c"
      if helper.isSome then sources := sources.insert file data
      else b.save file data
      if b.args.enabled "host-lto" then artifacts := artifacts.push s!"unit{i}.bc"
    if let some path := helper then
      RustLink.build b path work t index (RustLink.controlInput units.names) tools.description sources tools.env artifacts
    else if b.args.enabled "host-lto" then fullLink b t work tools units
    else compile b work tools units
  catch e =>
    let msg := e.toString
    let hint := if t.os == "macos" && (msg.contains "built for newer" || msg.contains "newer than target minimum") then
        s!"\nRaise the deployment target or change SDK. Use --lean-sdk DIR for {t.cpu} to rebuild the LLVQM runtime at the requested minimum."
      else ""
    fail (s!"{chain} → {t.os} {t.cpu} runtime: {msg}{hint}\n" ++
      "Install the matching Lean toolchain and run lake build LLVQM:static. Rebuild missing user modules with llvqm -c.")

end LLVQM.CLI.ControlLink
