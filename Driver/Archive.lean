import Driver.Zip
import Driver.Selection

/-! A qar library is a deterministic ZIP of .oq members and an independent
index. Validate the index immediately, and the selected members on demand. -/
namespace LLVQM.CLI.AQ
open Lean System

def schema := "llvqm.aq/1"

def memberName (mod : ABI.Module) : String := "objects/" ++ String.intercalate "/" mod ++ ".oq"

private def valid (mod : ABI.Module) : Bool :=
  !mod.isEmpty && mod.all (fun part =>
    !["", ".", ".."].contains part && part.toList.all fun c =>
      c.toNat >= 32 && c.toNat != 127 && !"/\\«»".contains c)

structure Entry where
  digest : String
  linkDigest : String
  deriving Inhabited

structure Archive where
  path : String
  zip : Zip.File
  index : Std.TreeMap ABI.Module Entry
  deriving Inhabited

def readArchive (r : Runtime) (path : String) : IO Archive := do
  let data ← IO.FS.readBinFile path
  try
    let zip ← Zip.openBytes data
    let doc ← ABI.parseStrict (← utf8 (← zip.read r "manifest.json"))
    require (string doc "schema" == schema && ABI.isArray (field doc "modules"))
      s!"expected {schema} manifest"
    let mut index : Std.TreeMap ABI.Module Entry := {}
    for row in array doc "modules" do
      let .ok key := row.getObjValAs? ABI.Module "module" | fail "invalid archive index entry"
      require (valid key) s!"invalid archive module name {key}"
      let member := memberName key
      require (!index.contains key && string row "path" == member)
        s!"duplicate module or incorrect member path for {member}"
      let digest := string row "digest"
      require (isDigest digest) s!"invalid digest for {member}"
      let linkDigest := if (row.getObjVal? "linkDigest").isOk then string row "linkDigest" else digest
      require (isDigest linkDigest) s!"invalid link digest for {member}"
      require (zip.entries.contains member) "ZIP entries do not match manifest.json"
      index := index.insert key {digest, linkDigest}
    require (zip.entries.size == index.size+1) "ZIP entries do not match manifest.json"
    return {path, zip, index}
  catch e => fail s!"{path}: invalid .aq archive: {e}"

def Archive.checked (a : Archive) (r : Runtime) (key : ABI.Module) : IO ByteArray := do
  let member := memberName key
  let data ← try a.zip.read r member catch e => fail s!"cannot read {a.path}!{member}: {e}"
  let actual ← r.digest data
  let expected := a.index.get! key
  require (expected.digest == actual) s!"{a.path}!{member}: SHA-256 mismatch, expected {expected.digest}, got {actual}"
  return data

def Archive.readObject (a : Archive) (r : Runtime) (key : ABI.Module) : IO OQ.Object := do
  let data ← a.checked r key
  let origin := a.path ++ "!" ++ memberName key
  let obj ← try OQ.readBytes r data catch e => fail s!"{origin}: {e}"
  require (field obj.index "module" == toJson key) s!"{origin}: archive module disagrees with .oq index"
  require (obj.linkDigest == (a.index.get! key).linkDigest) s!"{origin}: link digest mismatch"
  return obj

def linkDigest (r : Runtime) (data : ByteArray) : IO String := do
  if (OQ.findMagic? data).isNone then return ← r.digest data
  return (← OQ.readBytes r data).linkDigest

def Archive.read (a : Archive) (r : Runtime) (key : ABI.Module) : IO ByteArray := do
  let data ← a.checked r key
  let link ← linkDigest r data
  require ((a.index.get! key).linkDigest == link) s!"{a.path}!{memberName key}: link digest mismatch"
  return data

abbrev Members := Std.TreeMap ABI.Module ByteArray

def write (r : Runtime) (members : Members) : IO ByteArray := do
  let mut files := #[]
  let mut rows := #[]
  for (key, data) in members do
    require (valid key) s!"invalid archive module name {key}"
    let member := memberName key
    let row := Json.mkObj [("module", toJson key), ("path", .str member), ("digest", .str (← r.digest data)),
      ("linkDigest", .str (← linkDigest r data))]
    rows := rows.push row
    files := files.push (member, data)
  let doc := Json.mkObj [("schema", .str schema), ("modules", .arr rows)]
  Zip.write (files.push ("manifest.json", (asciiJson (prettyJson doc) ++ "\n").toUTF8))

private def supplied (r : Runtime) (a : Arguments) (files : Array String) (work : FilePath) : IO Members := do
  let base := a.value? "--root"
  let roots := if let some path := base then #[FilePath.mk path]
    else files.map (fun file => (FilePath.mk file).parent.getD ".")
  let bundle := a.has "--bundle-deps"
  let f ← r.frontend (if bundle then a.includes ++ roots else #[])
  let session ← ABI.Session.create r a false
  let src : Source := {file := "qlink", text := "llq 1\n", mode := "llq1", body := "import LLVQM\n"}
  let mut members : Members := {}
  if bundle then
    let inputs ← ABI.objectInputs files base
    let imports ← f.preflight src work [("inputs", toJson inputs)]
    let report ← session.check imports.graph
    for item in array report "objects" do
      let file := string item "file"
      if extension file != "oq" then continue
      let data ← IO.FS.readBinFile file
      require ((← r.digest data) == string item "digest") s!"object changed during archiving: {file}"
      let mod ← getAs (α := ABI.Module) (field item "manifest") "module"
      members := members.insert mod data
  else
    -- A consumer may ship dependencies separately. Inspect only the
    -- requested modules and their own ABI literals in this mode.
    let graph := (← f.preflight src work).graph
    let rows ← ABI.modules graph
    let (_, profile) ← session.measure graph rows (← ABI.closure rows)
    let snapshot := work / "input.oq"
    for path in files do
      let key := ((← modulePath path base).withExtension "").components
      require (!members.contains key) s!"duplicate input module {ABI.name key}"
      let data ← IO.FS.readBinFile path
      IO.FS.writeBinFile snapshot data
      try
        let row ← parse (← r.invoke #["--read-abi", snapshot.toString, ABI.quoted key] "")
        require (field row "manifest" != .null) "legacy .oq without ABI manifest"
        let mode ← if field row "index" == .null then pure "llq1"
          else do pure (string (← OQ.readBytes r data (some row)).index "dialect")
        let doc ← ABI.parseStrict (string row "manifest")
        ABI.validateManifest doc (toJson key) (field row "imports") mode (some profile) (some Lean.versionString)
      catch e => fail s!"{path}: {e}"
      members := members.insert key data
  return members

def qar (r : Runtime) (a : Arguments) : IO UInt32 := do
  let op :: path :: rest := a.files.toList | usage "qar requires an operation (rcs or t) and LIBRARY.aq"
  checkOption (extension path == "aq") "expected a library path ending in .aq"
  if op == "t" then
    checkOption (rest.isEmpty && !a.any ["--root", "--bundle-deps", "-I"]) "t takes only the archive path"
    let archive ← readArchive r path
    for (mod, _) in archive.index do IO.println (String.intercalate "/" mod ++ ".oq")
    return 0
  checkOption (op == "rcs") "expected qar operation rcs or t"
  checkOption (!rest.isEmpty && rest.all (extension · == "oq")) "rcs requires one or more .oq inputs"
  checkOption (!a.has "-I" || a.has "--bundle-deps") "-I requires --bundle-deps"
  for file in rest do require (!(← aliases file path)) "cannot overwrite an archive input"
  ensureParent path
  adjacentTemp path fun work => do
    let old ← if ← (FilePath.mk path).pathExists then some <$> readArchive r path else pure none
    let mut members ← supplied r a rest.toArray work
    if let some archive := old then
      for (mod, _) in archive.index do
        if !members.contains mod then members := members.insert mod (← archive.read r mod)
    let staged := work / "library.aq"
    IO.FS.writeBinFile staged (← write r members)
    IO.FS.rename staged path
    return 0

end LLVQM.CLI.AQ
