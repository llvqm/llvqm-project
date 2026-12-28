import Driver.Object

namespace LLVQM.CLI.ABI
open Lean System

abbrev Rows := Std.HashMap Module Json
abbrev Declarations := Std.HashMap (Module × String) String

private def external (rows actual : Rows) (imports : Array Module) :
    IO (Std.TreeMap Module Json) := do
  -- Ordinary Lean modules have no ABI manifest. Record their full external
  -- closure in the nearest .oq so a transitive replacement is visible.
  let mut todo := imports
  let mut seen : Std.TreeMap Module Json := {}
  while !todo.isEmpty do
    let key := todo.back!
    todo := todo.pop
    if seen.contains key then continue
    let some record := actual[key]? | continue
    seen := seen.insert key record
    if string record "kind" == "olean" then
      todo := todo ++ (← getAs (α := Array Module) rows[key]! "imports")
  return seen

private def checkHosts (index : Json) (decls : Declarations) : IO Unit := do
  for f in array index "controls" do
    for h in array f "hosts" do
      let mod ← getAs (α := Module) h "module"
      let some actual := decls[(mod, string h "name")]? | continue
      let expected := string h "type"
      require (actual == expected)
        (s!"host signature mismatch for {string f "name"} → {string h "name"} in " ++
         s!"{name mod}, expected {expected}, got {actual}")

private def checkImports (doc : Json) (resolved : Std.TreeMap Module Json) : IO Unit := do
  let mut expected : Std.HashMap Module Json := {}
  for dep in array doc "imports" do
    let mod ← getAs (α := Module) dep "module"
    expected := expected.insert mod dep
  for mod in (expected.keys ++ resolved.keys).eraseDups.mergeSort do
    let want := expected[mod]?.getD .null
    let got := resolved.get? mod |>.getD .null
    if string want "digest" != string got "digest" || string want "kind" != string got "kind" then
      fail s!"ABI import mismatch for {name mod}, expected {want.compress}, got {got.compress}"

private def Session.checkRow (s : Session) (row : Json) (mod : Module)
    (decls : Declarations) (rows actual indexed : Rows) (profile lean : String) : IO (Option Json) := do
  let file := string row "file"
  let chain := string row "chain"
  if field row "manifest" == .null then
    if string row "kind" != "oq" then return none
    require (s.allowLegacy && (array row "archives").isEmpty)
      s!"{chain}: legacy .oq without ABI manifest, rebuild {file} from source"
    IO.eprintln s!"qlink: warning: unverified legacy .oq: {file}"
    return none
  try
    let item := indexed[mod]?.getD (Json.mkObj [("digest", field actual[mod]! "digest")])
    let index := field item "index"
    let dialect := string index "dialect" "llq1"
    let doc ← parseStrict (string row "manifest")
    validateManifest doc (toJson mod) (field row "imports") dialect (some profile) (some lean)
    let resolved ← external rows actual (← getAs row "imports")
    checkImports doc resolved
    checkHosts index decls
    return some ((item.setObjVal! "manifest" doc).setObjVal! "file" (.str file))
  catch e => fail s!"{chain}: {e}, rebuild {file} from source"

def Session.check (s : Session) (graph : Json) (dialect := "") (emit := false) : IO Json := do
  let r := s.runtime
  s.debugFiles.set {}
  let modulesInOrder := array graph "modules"
  if !emit && !modulesInOrder.any (fun row => string row "kind" == "oq" || field row "manifest" != .null) then
    return .null
  let rows ← modules graph
  let sdk ← closure rows
  let (_, profile) ← s.measure graph rows sdk
  let mut actual : Rows := {}
  let mut indexed : Rows := {}
  let mut decls : Declarations := {}
  for row in modulesInOrder do
    let mod ← getAs (α := Module) row "module"
    if sdk.contains mod then continue
    let kind := if string row "kind" == "oq" then "oq" else "olean"
    let mut identity := ""
    if field row "index" != .null then
      let file := (← parts row)[0]!.2
      let obj ← try OQ.readBytes r (← IO.FS.readBinFile file) (some row) catch e =>
        fail s!"{string row "chain"}: {e}, rebuild {string row "file"} from source"
      indexed := indexed.insert mod (Json.mkObj [("index", obj.index),
        ("digest", .str obj.digest), ("linkDigest", .str obj.linkDigest)])
      for decl in array obj.index "declarations" do
        decls := decls.insert (mod, string decl "name") (string decl "type")
      if let some path := (← s.sources.get)[mod]? <|> obj.debugFile then
        let id ← OQ.sourceId r (toJson mod)
        s.debugFiles.modify (·.insert id path)
      identity := obj.linkDigest
    else identity ← artifact r row
    let record := Json.mkObj [("module", toJson mod), ("kind", .str kind), ("digest", .str identity)]
    if let some prior := (← s.pinned.get)[mod]? then
      require (prior == record) s!"ABI dependency changed during build: {string row "chain"}"
    else s.pinned.modify (·.insert mod record)
    actual := actual.insert mod record
  let mut checked := #[]
  for row in modulesInOrder.reverse do
    let mod ← getAs (α := Module) row "module"
    unless actual.contains mod do continue
    if let some obj ← s.checkRow row mod decls rows actual indexed profile (string graph "lean") then
      checked := checked.push obj
  if !dialect.isEmpty then checkDialect checked dialect
  if emit then
    let deps ← external rows actual (← getAs graph "imports")
    let producer := Json.mkObj [("llvqm", .str version), ("lean", field graph "lean")]
    return Json.mkObj [("schema", .str schema), ("minor", toJson (0 : Nat)), ("module", field graph "module"),
      ("producer", producer), ("profile", .str profile), ("imports", toJson (deps.toList.map Prod.snd)),
      ("requires", toJson (features dialect))]
  return Json.mkObj [("schema", .str schema), ("profile", .str profile), ("objects", .arr checked)]

abbrev Inputs := Array (String × FilePath)

def objectInputs (files : Array String) (root : Option String := none) : IO Inputs :=
  files.mapM fun path => do return (← moduleName path root, FilePath.mk path)

def Session.describe (s : Session) (src : Source) (graph : Json) : IO Source := do
  return {src with sharedStdin := (array graph "modules").any (fun row => string row "kind" == "oq"),
                   objectFiles := ← s.debugFiles.get, objectLines := ← s.sourceLines.get}

def checkObjects (r : Runtime) (a : Arguments) : IO UInt32 := do
  checkOption (!a.any ["-o", "--entry", "--stage", "--bind", "--max-qubits", "--allow-legacy"] &&
    a.value "-march" "generic" == "generic" && a.value "-mtune" "generic" == "generic" &&
    a.files.all (extension · == "oq"))
    "--check-abi accepts only .oq inputs, -I, -L, -l and --root"
  if a.has "-###" then report ("check-abi" :: a.files.toList); return 0
  let inputs ← objectInputs a.files (a.value? "--root")
  let session ← Session.create r a
  let f ← r.frontend a.includes
  IO.FS.withTempDir fun work => do
    let src : Source := {file := "qlink", text := "llq 1\n", mode := "llq1", body := "import LLVQM\n"}
    let imports ← f.preflight src work [("inputs", toJson inputs)]
    IO.println (← session.check imports.graph).compress
    return 0

end LLVQM.CLI.ABI

namespace LLVQM.CLI

def withSource {α} (r : Runtime) (d : Diagnostics) (a : Arguments) (src : String)
    (act : Consumer α) : IO α := do
  let original ← Source.read d a.input src (a.value? "--entry")
  let f ← r.frontend a.includes
  IO.FS.withTempDir fun dir => do
    let imports ← f.preflight original dir
    let session ← ABI.Session.create r a
    discard <| session.check imports.graph original.mode
    let s ← session.describe original imports.graph
    if s.control then f.control s d dir imports (a.command == "run" && !a.has "--jit") act
    else act (← f.legacy s d dir imports) none

end LLVQM.CLI
