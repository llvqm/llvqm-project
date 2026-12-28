import Driver.Lower

/-! Standalone control programs link only their selected definitions and
the transitive imports needed by their initializers. Unrelated objects
must not have observable effects in the resulting program. -/
namespace LLVQM.CLI.ControlUnits
open Lean System

def runner := "LLVQMHostMain"

def template (r : Runtime) (portable : Bool) : FilePath :=
  let base := if r.bundle.isSome then r.root / "native" else r.root / "ir/LLVQM/Control"
  base / (if portable then "PortableMain.c" else "HostMain.c")

structure Units where
  names : Array String := #[]
  code : Array ByteArray := #[]
  roots : Array String := #[]
  initializers : Array String := #[]
  definitions : Array Json := #[]
  deriving Inhabited

def Units.push (u : Units) (name : String) (code : ByteArray) : Units :=
  {u with names := u.names.push name, code := u.code.push code}

private def selectedUnits (r : Runtime) (linked : Linked) (entry : String) : IO Units := do
  let mut modules : Std.HashMap ABI.Module Json := {}
  let mut controls : Std.HashMap String Json := {}
  for row in array linked.graph "modules" do
    if string row "kind" == "sdk" then continue
    let key ← getAs (α := ABI.Module) row "module"
    modules := modules.insert key row
  for item in array linked.abi "objects" do
    let idx := field item "index"
    for ctl in array idx "controls" do
      controls := controls.insert (string ctl "name") (ctl.setObjVal! "module" (field idx "module"))
  let mut units : Units := {}
  let mut todo := #[entry]
  let mut seen : Std.HashSet String := {}
  let mut needed : Std.HashMap ABI.Module String := {}
  let mut order := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ctl := controls[name]? | fail s!"missing control declaration: {name}"
    todo := todo ++ (strings ctl "calls").reverse
    units := {units with definitions := units.definitions.push ctl}
    let key ← getAs (α := ABI.Module) ctl "module"
    if !needed.contains key then
      units := {units with roots := units.roots.push (ABI.quoted key)}
      needed := needed.insert key (name ++ " → " ++ ABI.name key)
      order := order.push key
  let mut pending := order
  while !pending.isEmpty do
    let key := pending.back!
    pending := pending.pop
    let row := modules[key]?.getD .null
    require (string row "kind" == "oq" && field row "index" != .null)
      (s!"{needed[key]!}: missing generated C for {ABI.name key}. Rebuild the defining module and its users with llvqm -c.")
    for dep in ← getAs (α := Array ABI.Module) row "imports" do
      if needed.contains dep || !modules.contains dep then continue
      needed := needed.insert dep (needed[key]! ++ " → " ++ ABI.name dep)
      order := order.push dep
      pending := pending.push dep
  for key in order, i in [:order.size] do
    let file := (← ABI.parts modules[key]!)[0]!.2.toString
    let some data := linked.frozen[file]? | fail s!"missing compiled object for {ABI.name key}"
    let obj ← OQ.readBytes r data
    require (field obj.index "module" == toJson key) s!"native object mismatch at {ABI.name key}"
    if i < units.roots.size then
      units := {units with initializers := units.initializers.push (string obj.index "initializer")}
    units := units.push (ABI.name key) obj.code
  return units

/-- Only fixed-width octal byte escapes enter generated C literals. -/
private def cString (text : String) : String := Id.run do
  let data := text.toUTF8
  let mut lines := #[]
  for i in [:data.size:128] do
    let mut line := "\""
    for b in (data.extract i (i+128)).data do
      let n := b.toNat
      line := line ++ s!"\\{n/64}{(n/8)%8}{n%8}"
    lines := lines.push (line ++ "\"")
  return String.intercalate "\n" lines.toList

private def portableCode (b : Build) (path : FilePath) (ir config : String) : IO ByteArray := do
  b.traceCmd ["qlink","embed",path.toString]
  let code := "\nlean_object* llvqm_control_data(uint32_t field) {\n    static const char program[] =\n" ++
    cString ir ++ ";\n    static const char config[] =\n" ++ cString config ++ ";\n" ++
    "    return field == 0 ? lean_mk_string_from_bytes(program, sizeof program - 1)\n" ++
    "                      : lean_mk_string_from_bytes(config, sizeof config - 1);\n}\n"
  return (← IO.FS.readBinFile path) ++ code.toUTF8

private def hostCode (b : Build) (path : FilePath) (units : Units) (symbols config : Json) :
    IO (Option ByteArray) := do
  let .ok pairs := fromJson? (α := Array (String × String)) symbols | return none
  if pairs.isEmpty then return none
  let names := Std.HashMap.ofArray pairs
  let mut decls := #[]
  let mut init := #[]
  let mut loads := #[]
  for name in units.initializers do
    decls := decls.push s!"lean_object* {name}(uint8_t);"
    init := init ++ #[s!"    result = {name}(1);","    if (lean_io_result_is_error(result)) return result;",
      "    lean_dec_ref(result);"]
  for fn in units.definitions do
    let some sym := names[string fn "symbol"]? | return none
    if !sym.startsWith "l_" || !sym.toList.all (fun c => c.isAlphanum || c == '_') then return none
    let key ← getAs (α := ABI.Module) fn "module"
    let some i := units.names.idxOf? (ABI.name key) | return none
    let text ← utf8 units.code[i]!
    let ty := ["","const "].find? fun qualifier =>
      let start := "LEAN_EXPORT " ++ qualifier ++ "lean_object* " ++ sym
      (text.splitOn "\n").any fun line => line.startsWith (start ++ ";") || line.startsWith (start ++ " = ")
    let some qualifier := ty | return none
    decls := decls.push s!"extern {qualifier}lean_object* {sym};"
    loads := loads ++ #[s!"    lean_inc((lean_object*){sym});",s!"    acc = lean_array_push(acc, (lean_object*){sym});"]
  b.traceCmd ["qlink","embed",path.toString]
  let lines := #[""] ++ decls ++ #["lean_object* llvqm_host_initialize(void) {","    lean_object* result;"] ++
    init ++ #["    return lean_io_result_mk_ok(lean_box(0));","}","lean_object* llvqm_host_definitions(lean_object* acc) {"] ++
    loads ++ #["    return acc;","}","lean_object* llvqm_host_config(lean_object* unit) {",
      "    static const char config[] =",cString config.compress ++ ";",
      "    return lean_mk_string_from_bytes(config, sizeof config - 1);","}",""]
  return some ((← IO.FS.readBinFile path) ++ (String.intercalate "\n" lines.toList).toUTF8)

/-- Rehydrate the exact checked module parts when a definition needs to
be elaborated, e.g. to run a user module initializer. Never re-resolve
imports from paths that may have changed after selection. -/
private def restore (work : FilePath) (linked : Linked) (roots : Array String) : IO String := do
  let setup := linked.setup
  let mut imports := (array setup "imports").filter (fun i => string i "module" == "Init")
  for name in #["LLVQM.Control.Standalone"] ++ roots do
    imports := imports.push (Json.mkObj [("module",.str name),("importAll",.bool false),
      ("isExported",.bool true),("isMeta",.bool false)])
  let rows ← IO.ofExcept (field setup "importArts").getObj?
  let mut arts := #[]
  for (name, groups) in rows.toList, i in [:rows.size] do
    let mut result := #[]
    for group in ← IO.ofExcept (fromJson? (α := Array (Array String)) groups) do
      let mut files := #[]
      for path in group do
        if let some bytes := linked.frozen[path]? then
          let dest := work / toString i / baseName path
          ensureParent dest
          IO.FS.writeBinFile dest bytes
          files := files.push dest.toString
        else files := files.push path
      result := result.push files
    arts := arts.push (name, toJson result)
  let updated := updateFields setup [("name", .str runner), ("imports", .arr imports), ("importArts", Json.mkObj arts.toList)]
  let file := work / "setup.json"
  IO.FS.writeFile file updated.compress
  return s!"--setup={file}"

private def argument (value : Json) : IO String := do
  if value.getObj?.isOk then return s!".port ⟨{(field value "name").compress}, .{(string value "type").toLower}⟩"
  if value.getBool?.isOk then return s!".constant (.bool {value.compress})"
  if let .ok n := value.getStr? then
    if n.toNat?.isSome then return s!".constant (.nat {n})"
  fail "invalid argument in checked control selection"

private def literal (s : String) := (Json.str s).compress

def generate (b : Build) (work : FilePath) (target : Lowered) (index : Json) : IO Units := do
  let r := b.runtime
  let p := target.main
  let ir := target.ir
  let limit := target.limit
  let bindings := target.hostBindings
  let pairs := String.intercalate ", " (bindings.map fun (k,v) => s!"({literal k}, {literal v})")
  let mut header := "import LLVQM.Control.Standalone\n"
  let mut call := ""
  let mut units : Units := {}
  let mut code := none
  let path := template r (!p.hosted)
  if p.hosted then
    let some linked := p.linked | fail "missing checked objects for the selected control program"
    let d := p.details
    let entry := string d "entry"
    units ← selectedUnits r linked entry
    for root in units.roots do header := header ++ s!"import {root}\n"
    let defs := String.intercalate ", " (units.definitions.toList.map fun fn => "_root_." ++ string fn "symbol")
    let args := String.intercalate ", " (← (array d "arguments").toList.mapM argument)
    let lower := s!"LLVQM.Control.Source.lower {p.classical} [{defs}] ⟨{literal entry}, [{args}]⟩"
    let changes ← Gate.edits (field d "layout") ir
    let edits := if changes == .arr #[] then "" else changes.compress
    let size := staticSize ir
    let prelude := (d.getObjVal? "prelude").toOption.map Json.compress |>.getD ""
    call := s!"run ({lower}) args {limit} {literal edits} (some {size})"
    if !prelude.isEmpty || !bindings.isEmpty then call := call ++ " " ++ literal prelude
    if !bindings.isEmpty then call := call ++ s!" [{pairs}]"
    let config := Json.mkObj [("classical", toJson p.classical), ("entry", .str entry),
      ("arguments",field d "arguments"), ("limit", toJson limit), ("edits",.str edits),
      ("size", toJson size), ("prelude", .str prelude), ("bindings", toJson bindings)]
    if ← path.pathExists then code ← hostCode b path units linked.symbols config
  else
    let data := ir.compress
    call := s!"runData {literal data} [{pairs}] {limit} args"
    if ← path.pathExists then code := some (← portableCode b path data (toJson (bindings, limit)).compress)
  let body := header ++ "def main (args : List String) : IO UInt32 :=\n  LLVQM.Control.Standalone." ++ call ++ "\n"
  let output ← if let some data := code then pure data else do
    let file := work / "main.c"
    let f ← r.frontend
    let mut args := #["--stdin","-c",file.toString]
    if p.hosted then args := args.push (← restore work p.linked.get! units.roots)
    b.traceCmd ("lean" :: args.toList)
    discard <| checkedOutput (f.lean args) (some body)
    IO.FS.readBinFile file
  units := units.push runner (output ++ (← Executable.declaration r index).toUTF8)
  b.save "main.lean" body.toUTF8
  b.save "units.json" (toJson units.names).compress.toUTF8
  return units

end LLVQM.CLI.ControlUnits
