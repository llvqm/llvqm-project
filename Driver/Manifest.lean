import Driver.Profile

namespace LLVQM.CLI.ABI
open Lean

def schema := "llvqm.abi/1"

def dialects := ["llq1", "llq2", "llc1", "llc2", "lean"]

def features (dialect : String) : List String :=
  if dialect == "lean" then [] else ["llvqm.ir/" ++ (dialect.takeEnd 1).copy]

def frontend (dialect : String) : Module :=
  match dialect with
  | "llc1" => ["LLVQM", "ClassicalFrontend"]
  | "llc2" | "llq2" => ["LLVQM", "Control", "Frontend"]
  | _ => ["LLVQM"]

def parseStrict (text : String) : IO Json := do
  match Json.parse text with
  | .ok doc => return doc
  | .error msg =>
    if msg.contains "duplicate object key" then fail s!"duplicate JSON field: {msg}"
    fail s!"invalid JSON: {msg}"

def isArray (data : Json) := data.getArr?.isOk
def fields (data : Json) (names : List String) := names.all (fun k => !(string data k).isEmpty)
def texts (data : Json) := isArray data && (data.getArr?.toOption.getD #[]).all fun s =>
  s.getStr?.toOption.any (!·.isEmpty)
def moduleParts (data : Json) := texts data && !(data.getArr?.toOption.getD #[]).isEmpty

def validateManifest (doc mod imports : Json) (dialect : String)
    (profile lean : Option String := none) : IO Unit := do
  require (string doc "schema" == schema)
    s!"unsupported ABI schema, expected {schema}, got {field doc "schema"}"
  require ((field doc "minor").getNat?.isOk) "invalid ABI minor version"
  require (field doc "module" == mod) s!"ABI module mismatch, expected {mod}, got {field doc "module"}"
  require ((imports.getArr?.toOption.getD #[]).contains (toJson (frontend dialect)))
    "missing LLVQM SDK import in ABI v1 module"
  let producer := field doc "producer"
  require (fields producer ["lean", "llvqm"]) "invalid ABI producer"
  if let some ver := lean then
    require (string producer "lean" == ver) s!"Lean version mismatch, expected {string producer "lean"}, got {ver}"
  if let some id := profile then
    require (string doc "profile" == id) s!"ABI profile mismatch, expected {string doc "profile"}, got {id}"
  require (isDigest (string doc "profile")) "invalid ABI profile"
  let supported := toJson (features dialect)
  require (field doc "requires" == supported)
    s!"unsupported ABI requirements {field doc "requires"}, supported {supported}"
  require (isArray (field doc "imports")) "invalid ABI imports"
  let mut seen : Std.HashSet String := {}
  for dep in array doc "imports" do
    let key := field dep "module"
    require (moduleParts key && !seen.contains key.compress &&
             ["oq", "olean"].contains (string dep "kind") && isDigest (string dep "digest"))
      s!"invalid or duplicate ABI import {dep}"
    seen := seen.insert key.compress

def literal (row : Json) (key : String) : IO Json := do
  let .str text := field row key | fail s!"missing .oq {key} literal"
  let value ← parseStrict text
  require value.getObj?.isOk s!"invalid .oq {key} literal"
  return value

def checkDialect (objects : Array Json) (dialect := "") : IO Unit := do
  let mut descriptions := #[]
  let mut versions := #[]
  if !dialect.isEmpty && dialect != "lean" then versions := versions.push (dialect.takeEnd 1).copy
  for obj in objects do
    let mode := string (field obj "index") "dialect"
    if mode.isEmpty || mode == "lean" then continue
    descriptions := descriptions.push s!"{string obj "file"} ({mode})"
    versions := versions.push (mode.takeEnd 1).copy
  require (versions.toList.eraseDups.length <= 1)
    ("cannot mix version 1 and version 2 modules: " ++ String.intercalate ", " descriptions.toList)

end LLVQM.CLI.ABI
