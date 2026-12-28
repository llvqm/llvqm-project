import Driver.Inspection

/-! Collect per-invocation intermediate files. Only replace a prior output
directory if its complete contents still match its own inventory. -/
namespace LLVQM.CLI
open Lean System

abbrev Files := Std.TreeMap String ByteArray

def baseName (path : String) := (FilePath.mk path).fileName.getD path

def withSuffix (path ext : String) := ((FilePath.mk path).withExtension ext).toString

def beneath (file dir : FilePath) : IO Bool := do
  let cwd ← IO.currentDir
  let mut path := if file.isAbsolute then file else cwd / file
  repeat
    if ← aliases path dir then return true
    let some parent := path.parent | break
    if parent == path then break
    path := parent
  return false

def defaultTemp (path : String) (mode : String) : String :=
  if mode == "cwd" then baseName path ++ ".temps" else path ++ ".temps"

def tempManifest (hashes : Records) : Json :=
  Json.mkObj [("schema", .str "llvqm.temps/1"), ("files", ABI.recordsJson hashes)]

private def validateTemp (r : Runtime) (dest : FilePath) : IO Unit := do
  let some info := (← dest.symlinkMetadata.toBaseIO).toOption | return
  require (info.type == .dir) s!"invalid -save-temps directory: {dest}"
  if (← dest.readDir).isEmpty then return
  let error := s!"-save-temps refuses to replace an unrelated or modified directory: {dest}"
  let manifest := dest / "manifest.json"
  require ((← manifest.symlinkMetadata.toBaseIO).toOption.any (·.type == .file)) error
  let saved ← try parse (← IO.FS.readFile manifest) catch _ => fail error
  let mut hashes : Records := {}
  let mut todo := #[("", dest)]
  while !todo.isEmpty do
    let (dir, path) := todo.back!
    todo := todo.pop
    let entries ← path.readDir
    require (!entries.isEmpty) error
    for entry in entries do
      let file := dir ++ entry.fileName
      let kind := (← entry.path.symlinkMetadata).type
      if kind == .dir then todo := todo.push (file ++ "/", entry.path)
      else
        require (kind == .file) error
        if file != "manifest.json" then
          hashes := hashes.insert file (← r.sha (← IO.FS.readBinFile entry.path))
  require (saved == tempManifest hashes) error

def ensureParent (path : FilePath) : IO Unit := do
  if let some parent := path.parent then IO.FS.createDirAll parent

def newFile (path : FilePath) (bytes : ByteArray) : IO Unit := do
  let h ← IO.FS.Handle.mk path .writeNew
  h.write bytes
  h.flush

private def replaceTemp (r : Runtime) (dest : FilePath) (files : Files) : IO Unit := do
  ensureParent dest
  adjacentTemp dest fun work => do
    let fresh := work / "new"
    IO.FS.createDir fresh
    let mut hashes : Records := {}
    for (file, data) in files do
      require (!(FilePath.mk file).isAbsolute && !(file.splitOn "/").contains "..") "invalid temporary path"
      let path := fresh / file
      ensureParent path
      newFile path data
      hashes := hashes.insert file (← r.sha data)
    newFile (fresh / "manifest.json") (prettyJson (tempManifest hashes) ++ "\n").toUTF8
    let old := work / "old"
    if ← dest.pathExists then
      validateTemp r dest
      IO.FS.rename dest old
    try IO.FS.rename fresh dest catch e =>
      if ← old.pathExists then IO.FS.rename old dest
      throw e

structure Build where
  session : ABI.Session
  args : Arguments
  diagnostics : Diagnostics
  current : IO.Ref Files
  snapshots : IO.Ref (Array (FilePath × Files))
  graphs : IO.Ref (Array (String × Json))
  aliases : IO.Ref (Std.HashMap String String)
  entries : IO.Ref Nat

namespace Build

def create (r : Runtime) (d : Diagnostics) (a : Arguments) : IO Build := do
  return {session := ← ABI.Session.create r a, args := a, diagnostics := d, current := ← IO.mkRef {},
          snapshots := ← IO.mkRef #[], graphs := ← IO.mkRef #[], aliases := ← IO.mkRef {},
          entries := ← IO.mkRef 0}

def runtime (b : Build) := b.session.runtime

def traceCmd (b : Build) (args : List String) : IO Unit := do
  if b.args.verbose then report args

def save (b : Build) (name : String) (data : ByteArray) : IO Unit := do
  if b.args.has "-save-temps" then b.current.modify (·.insert name data)

def saveEntry (b : Build) (body : String) : IO Unit := do
  let i ← b.entries.get
  b.save s!"entry{i}.lean" body.toUTF8
  b.entries.set (i+1)

def record (b : Build) (file : String) (graph : Json) : IO Unit := do
  b.graphs.modify (·.push (file, graph))

def queue (b : Build) (output : String) (extras : Files := {}) : IO Unit := do
  let some mode := b.args.value? "-save-temps" | return
  let dest := defaultTemp output mode
  require (!(← (FilePath.mk output).isDir)) s!"output is a directory: {output}"
  let mut files ← b.current.get
  for (name, data) in extras do files := files.insert name data
  b.snapshots.modify (·.push (dest, files))

def publish (b : Build) (outputs : Array String) (extra : Array String := #[]) : IO Unit := do
  let jobs ← b.snapshots.get
  if jobs.isEmpty then return
  let mut inputs := b.args.files ++ b.runtime.libraries ++ extra
  for (_, graph) in ← b.graphs.get do
    for row in array graph "modules" do
      if string row "kind" != "sdk" then inputs := inputs.push (string row "file")
  for (dest, _) in jobs do
    for file in inputs do
      require (!(← beneath file dest)) s!"-save-temps conflicts with an input or dependency file in {dest}"
    for file in outputs do
      require (!(← beneath file dest)) s!"output conflicts with -save-temps directory: {dest}"
    validateTemp b.runtime dest
  for (dest, files) in jobs do
    replaceTemp b.runtime dest files
    b.traceCmd ["save-temps", dest.toString]
  b.snapshots.set #[]

end Build
end LLVQM.CLI
