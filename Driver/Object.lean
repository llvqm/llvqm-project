import Driver.Manifest

/-! The .oq payload is a byte array inside a Lean object. Its checksum
covers the complete serialized module, excluding the checksum itself.
Clearing the fixed debug path slot recovers the ordinary link identity. -/
namespace LLVQM.CLI.OQ
open Lean System ABI

def schema := "llvqm.oq/1"
def magic : ByteArray := (ByteArray.mk #[0, 255]) ++ "LLVQM.oq/1\r\n\x1a\n".toUTF8
def pathSize := 4096

def sourceId (r : Runtime) (mod : Json) : IO String := do
  return "llvqm-object-" ++ (← r.sha mod.compress.toUTF8)

def relative? (path base : FilePath) : Option String := do
  let start := if base.toString == "/" then "/" else base.toString ++ "/"
  guard (path.toString.startsWith start)
  return (path.toString.dropPrefix start).copy

def reference (r : Runtime) (path : FilePath) (root : Option String) : IO (String × Bool) := do
  if !path.isAbsolute then return (path.normalize.toString, false)
  let cwd ← IO.currentDir
  let mut current := path.normalize
  let base := root.map fun dir => (cwd / FilePath.mk dir).normalize
  for _ in [:2] do
    if let some parent := base then
      if let some name := relative? current parent then return (name, false)
      if let some real := (← (IO.FS.realPath parent).toBaseIO).toOption then
        if let some name := relative? current real then return (name, false)
    if let some name := relative? current cwd then return (name, false)
    if let some name := relative? current r.project then return (name, true)
    if let some real := (← (IO.FS.realPath (path.parent.getD ".")).toBaseIO).toOption then
      current := real / (path.fileName.getD "")
  return (path.fileName.getD "", false)

private def debugSlot (r : Runtime) (path : FilePath) (root : Option String) : IO ByteArray := do
  let (name, sdk) ← reference r path root
  let raw := ((if sdk then "S" else "R") ++ name).toUTF8
  require (raw.size <= pathSize) "debug source path exceeds the .oq path slot"
  return raw ++ zeros (pathSize-raw.size)

private def initializerName (c : ByteArray) : IO String := do
  let start := "LEAN_EXPORT lean_object* "
  let ending := "(uint8_t builtin) {"
  let mut symbols := #[]
  for row in (← utf8 c "invalid .oq code").splitOn "\n" do
    unless row.startsWith (start ++ "initialize_") && row.contains ending do continue
    let name := (((row.dropPrefix start).copy.splitOn ending).headD "")
    if name.toList.all (fun ch => ch.isAlphanum || ch == '_') then symbols := symbols.push name
  require (symbols.size == 1) "expected one Lean module initializer in generated C"
  return symbols[0]!

private def located (row : Json) : Bool :=
  let p := field row "range"
  let l := number p "line"
  let c := number p "column"
  let e := number p "endLine"
  let t := number p "endColumn"
  l > 0 && c > 0 && e > 0 && t > 0 && (l < e || (l == e && c <= t))

private def validateSymbols (index : Json) : IO Unit := do
  let mod := field index "module"
  require (mod == field (field index "abi") "module" && moduleParts mod &&
      fields index ["source"] && ["imports", "declarations", "controls", "entries"].all
        (fun key => isArray (field index key)) && (array index "imports").all moduleParts)
    "invalid .oq module index"
  for decl in array index "declarations" do
    require (fields decl ["name", "type"] && located decl && isArray (field decl "references") &&
             (array decl "references").all (fun r => fields r ["name"] && moduleParts (field r "module")))
      "invalid .oq declaration"
  let control := (string index "dialect").endsWith "2"
  for f in array index "controls" do
    require (control && fields f ["name", "type", "symbol"] && located f &&
             texts (field f "calls") && isArray (field f "hosts")) "invalid .oq control definition"
    if let .ok expanded := f.getObjVal? "expandedCalls" then
      require (texts expanded && (array f "expandedCalls").all ((array f "calls").contains ·))
        "invalid .oq expanded control calls"
    for h in array f "hosts" do
      require (fields h ["name", "type", "label"] && moduleParts (field h "module") && located h)
        "invalid .oq host reference"
  for e in array index "entries" do
    let kind := string e "kind"
    let shape := if control then kind == "#run" && fields e ["target", "selection"]
      else field e "target" == .null && field e "selection" == .null
    require ((string e "symbol").startsWith "LLVQM.ABI.Entries." && located e &&
             ["#run", "#circuit"].contains kind && shape) "invalid .oq deferred entry"

def findMagic? (data : ByteArray) : Option Nat := Id.run do
  if data.size < magic.size then return none
  let mut pos := data.size - magic.size + 1
  while pos > 0 do
    pos := pos - 1
    if data[pos]! == 0 && data[pos+1]! == 255 && data.extract pos (pos+magic.size) == magic then
      return some pos
  return none

private def checksum (r : Runtime) (data : ByteArray) (pos : Nat) : IO ByteArray := do
  unhex (← r.sha (data.extract 0 pos ++ data.extract (pos+32) data.size))

private def fillChecksum (r : Runtime) (data : ByteArray) (pos : Nat) : IO ByteArray := do
  return data.extract 0 pos ++ (← checksum r data pos) ++ data.extract (pos+32) data.size

def build (r : Runtime) (mod : String) (output : FilePath) (c : ByteArray)
    (row : Json) (file : FilePath) (work : FilePath) (debug : Bool) (root : Option String) : IO ByteArray := do
  let mut index ← literal row "index"
  let codeInfo := Json.mkObj [("size", toJson c.size), ("digest", .str (← r.digest c))]
  for (k, v) in [("schema", .str schema), ("source", .str (file.fileName.getD "")),
                 ("abi", ← literal row "manifest"), ("imports", field row "imports"),
                 ("c", codeInfo), ("initializer", .str (← initializerName c))] do
    require (!(index.getObjVal? k).isOk) s!"duplicate .oq index key: {k}"
    index := index.setObjVal! k v
  validateSymbols index
  let doc := index.compress.toUTF8
  let slot ← if debug then debugSlot r file root else pure (zeros pathSize)
  let payload := magic ++ encodeNat doc.size 8 ++ encodeNat c.size 8 ++ zeros 32 ++ doc ++ c ++ slot
  let body := work / "object.bin"
  let packed := work / "packed.olean"
  IO.FS.writeBinFile body payload
  discard <| r.invoke #["--pack-object", output.toString, mod, body.toString, packed.toString] ""
  let data ← IO.FS.readBinFile packed
  let some start := findMagic? data | fail "Lean did not preserve the .oq payload"
  require (data.extract start (start + payload.size) == payload) "Lean did not preserve the .oq payload"
  fillChecksum r data (start + 32)

structure Object where
  index : Json
  code : ByteArray
  debugFile : Option String
  core : ByteArray
  digest : String
  linkDigest : String
  indexSize : Nat
  debugPathSize : Nat
  deriving Inhabited

def Object.sizes (o : Object) : Json := Json.mkObj [
  ("bytes", toJson o.core.size), ("generatedCBytes", toJson o.code.size),
  ("indexBytes", toJson o.indexSize), ("debugSlotBytes", toJson pathSize),
  ("debugPathBytes", toJson o.debugPathSize)]

def readBytes (r : Runtime) (data : ByteArray) (row : Option Json := none) : IO Object := do
  let missing := "missing or unsupported .oq index, or truncated object"
  let some start := findMagic? data | fail missing
  let pos := start + 32
  require (data.size >= pos+32 && data.extract 0 5 == "olean".toUTF8) missing
  require ((← checksum r data pos) == data.extract pos (pos+32)) "SHA-256 mismatch in .oq data"
  let size := decodeNat data (start+16) 8
  let codeSize := decodeNat data (start+24) 8
  let first := pos+32
  let offset := first + size
  let path := offset + codeSize
  require (size != 0 && codeSize != 0 && path + pathSize <= data.size) "invalid .oq section lengths"
  let index ← parseStrict (← utf8 (data.extract first offset))
  let dialect := string index "dialect"
  require (string index "schema" == schema && dialects.contains dialect) "unsupported .oq schema or dialect"
  validateSymbols index
  let abi := field index "abi"
  if let some source := row then
    let mirror := Json.mkObj (["module", "dialect", "declarations", "controls", "entries"].map
      fun k => (k, field index k))
    let manifest ← literal source "manifest"
    let expected ← literal source "index"
    require (abi == manifest && field index "imports" == field source "imports" && mirror == expected)
      "inconsistent .oq index and Lean module"
  else validateManifest abi (field index "module") (field index "imports") dialect
  let c := data.extract offset path
  let codeInfo := Json.mkObj [("size", toJson codeSize), ("digest", .str (← r.digest c))]
  require (field index "c" == codeInfo && string index "initializer" == (← initializerName c))
    "incorrect .oq code or module initializer"
  let mut endPos := path + pathSize
  while endPos > path && data[endPos-1]! == 0 do endPos := endPos - 1
  let mut debugFile := none
  let mut core := data
  if endPos > path then
    let raw ← utf8 (data.extract path endPos) "invalid .oq debug path"
    let file := (raw.drop 1).copy
    require ((raw.startsWith "R" || raw.startsWith "S") && !file.isEmpty &&
             !file.contains '\u0000' && !(FilePath.mk file).isAbsolute) "invalid .oq debug path"
    debugFile := some (if raw.startsWith "S" then (r.project / file).toString else file)
    core ← fillChecksum r (data.extract 0 path ++ zeros pathSize ++ data.extract (path+pathSize) data.size) pos
  let linkDigest ← r.digest core
  let digest ← if debugFile.isSome then r.digest data else pure linkDigest
  return {index, code := c, debugFile, core, digest, linkDigest, indexSize := size, debugPathSize := endPos-path}

def read (r : Runtime) (path : FilePath) : IO Object := do
  let bytes ← IO.FS.readBinFile path
  try readBytes r bytes catch e => fail s!"{path}: {e}"

def dialect (r : Runtime) (path : FilePath) : IO String := do
  let bytes ← IO.FS.readBinFile path
  if (findMagic? bytes).isNone then return "llq1"
  try return string (← readBytes r bytes).index "dialect" catch e => fail s!"{path}: {e}"

end LLVQM.CLI.OQ
