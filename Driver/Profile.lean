import Driver.Hash
import Driver.Modules

/-! ABI v1 identities include the pinned Lean toolchain and the transitive
LLVQM SDK closure. Path spellings and local cache stamps are excluded. -/
namespace LLVQM.CLI.ABI
open Lean System

abbrev Module := List String

def name (m : Module) : String := String.intercalate "." m
def quoted (m : Module) : String := String.intercalate "." (m.map ("«" ++ · ++ "»"))

def parts (row : Json) : IO (Array (String × FilePath)) := do
  let (data, ir) ← getAs (α := Array FilePath × Array FilePath) row "artifacts"
  require (data.size >= 1 && data.size <= 3 && ir.size <= 2) "invalid Lean module artifacts"
  return (#["olean", "olean.server", "olean.private"].zip data) ++ (#["ir.sig", "ir"].zip ir)

def artifact (r : Runtime) (row : Json) : IO String := do
  let files ← parts row
  let hashes ← r.hashFiles (files.map Prod.snd)
  if files.size == 1 then return "sha256:" ++ hashes[0]!
  r.inventoryDigest (Std.TreeMap.ofArray ((files.map Prod.fst).zip hashes)) "llvqm.parts/1"

def modules (graph : Json) : IO (Std.HashMap Module Json) := do
  let mut rows := {}
  for row in array graph "modules" do
    let key ← getAs (α := Module) row "module"
    rows := rows.insert key row
  return rows

def closure (rows : Std.HashMap Module Json) : IO (Std.HashSet Module) := do
  let mut seen := {}
  let mut todo := #[["LLVQM"]]
  while !todo.isEmpty do
    let key := todo.back!
    todo := todo.pop
    if seen.contains key then continue
    let some row := rows[key]? | continue
    require (string row "kind" == "sdk") s!"unexpected LLVQM SDK dependency: {string row "chain"}"
    seen := seen.insert key
    todo := todo ++ (← getAs (α := Array Module) row "imports")
  require (seen.contains ["LLVQM"]) "missing LLVQM SDK in ABI preflight"
  return seen

def recordsJson (records : Records) : Json :=
  Json.mkObj (records.toList.map fun (k, v) => (k, .str v))

private def cached (r : Runtime) (file : FilePath) (stamp : String)
    (names : Array String) : IO (Option Records) := do
  if stamp.isEmpty || !(← file.pathExists) then return none
  try
    let data ← parse (← IO.FS.readFile file)
    if string data "stamp" != stamp then return none
    let files ← IO.ofExcept (field data "files").getObj?
    if files.size != names.size then return none
    let mut records : Records := {}
    for name in names do
      let some (.str sum) := files.get? name | return none
      records := records.insert name sum
    if string data "digest" != (← r.inventoryDigest records) then return none
    return some records
  catch _ => return none

private def suffixes :=
  [".olean", ".olean.server", ".olean.private", ".ir.sig", ".ir", ".so", ".dylib", ".dll"]

private def toolchain (r : Runtime) (root : FilePath) (write : Bool) : IO Records := do
  if let some b := r.bundle then
    -- Runtime.locate rehashed the installed file set before dispatch.
    let table ← IO.ofExcept (field (field b "common") "files").getObj?
    let mut sums : Records := {}
    for (key, row) in table do
      if key == "bin/lean" || (key.startsWith "lib/lean/" && suffixes.any (fun ext => key.endsWith ext)) then
        sums := sums.insert key (string row "sha256")
    return sums
  let mut names := #["bin/lean"]
  for path in ← (root / "lib" / "lean").walkDir do
    if suffixes.any (fun ext => path.toString.endsWith ext) then
      names := names.push (path.toString.dropPrefix (root.toString ++ "/")).copy
  require (names.contains "lib/lean/Init.olean") s!"incomplete Lean installation at {root}"
  names := names.qsort (· < ·)
  let paths := names.map fun name : String => root / name
  let scanner ← r.scanner write
  let stamp ← if let some tool := scanner then scanFiles tool paths "stamp" else pure ""
  let file := r.root / "llvqm-lean-native-v1.json"
  if let some records ← cached r file stamp names then return records
  let records := Std.TreeMap.ofArray (names.zip (← r.hashFiles paths scanner))
  if write && !stamp.isEmpty then
    let record := Json.mkObj [("stamp", .str stamp), ("files", recordsJson records),
                              ("digest", .str (← r.inventoryDigest records))]
    try writeText file.toString record.compress catch _ => pure ()
  return records

structure Session where
  runtime : Runtime
  inventory : IO.Ref (Option Records)
  profile : IO.Ref (Option String)
  pinned : IO.Ref (Std.HashMap Module Json)
  sources : IO.Ref (Std.HashMap Module String)
  debugFiles : IO.Ref (Std.HashMap String String)
  sourceLines : IO.Ref (Std.HashMap String String)
  writeCache : Bool := true
  allowLegacy : Bool := false
  debug : Bool := false

def Session.create (runtime : Runtime) (a : Arguments) (writeCache := true) : IO Session := do
  return {runtime, writeCache, allowLegacy := a.has "--allow-legacy", debug := a.debug,
          inventory := ← IO.mkRef none, profile := ← IO.mkRef none,
          pinned := ← IO.mkRef {}, sources := ← IO.mkRef {},
          debugFiles := ← IO.mkRef {}, sourceLines := ← IO.mkRef {}}

def Session.measure (s : Session) (graph : Json) (rows : Std.HashMap Module Json)
    (sdk : Std.HashSet Module) : IO (Records × String) := do
  let r := s.runtime
  let mut records ← match ← s.inventory.get with
    | some records => pure records
    | none => do
      let records ← toolchain r (string graph "sysroot") s.writeCache
      s.inventory.set (some records)
      pure records
  for key in ["lean", "commit", "target"] do
    records := records.insert ("build/" ++ key) (← r.sha (string graph key).toUTF8)
  let mut files := #[]
  for key in sdk do
    let path := "sdk/" ++ String.intercalate "/" key
    for (ext, file) in ← parts rows[key]! do files := files.push (path ++ "." ++ ext, file)
  let hashes ← r.hashFiles (files.map Prod.snd)
  for (key, _) in files, sum in hashes do records := records.insert key sum
  let profile ← r.inventoryDigest records
  if let some prior ← s.profile.get then
    require (prior == profile) s!"ABI profile changed during build: {prior} → {profile}"
  s.profile.set (some profile)
  return (records, profile)

def inventoryReport (r : Runtime) (a : Arguments) : IO UInt32 := do
  checkOption ((a.original.filter fun flag => !["-v", "--verbose", "-###"].contains flag) == ["--abi-profile"])
    "--abi-profile takes no inputs or other options"
  if a.has "-###" then return 0
  let f ← r.frontend
  IO.FS.withTempDir fun work => do
    let source : Source := {file := "qlink", text := "llq 1\n", body := "import LLVQM\n", mode := "llq1"}
    let graph := (← f.preflight source work).graph
    let rows ← modules graph
    let (records, profile) ← (← Session.create r a).measure graph rows (← closure rows)
    IO.println (Json.mkObj [("profile", .str profile), ("records", recordsJson records)]).compress
    return 0

end LLVQM.CLI.ABI
