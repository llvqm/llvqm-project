import Driver.Circuit
import Driver.Selection

namespace LLVQM.CLI
open Lean System

abbrev Address := Nat × Nat
abbrev Origins := Std.HashMap Address (Array Json)

def indexed (i j : Nat) (p : Json := Json.mkObj []) :=
  updateFields p [("block", toJson i), ("instruction", toJson j)]

def pointJson (p : Point) : Json :=
  let value := toJson p
  if p.candidate then value else without value "candidate"

def jsonPoint (j : Json) : Point :=
  {file := string j "file", line := number j "line", column := number j "column" 1,
   endLine := number j "endLine" (number j "line"), endColumn := number j "endColumn" (number j "column"+1),
   text := string j "text", candidate := boolean j "candidate"}

structure SourceMap where
  origins : Origins := {}
  changes : Array Json := #[]
  deriving Inhabited

def controlPosition (ir : Json) (reason : String) : Option Address := do
  guard (reason.startsWith "block ")
  let label ← ((reason.drop 6).takeWhile Char.isDigit).copy.toNat?
  let rest := (reason.dropPrefix s!"block {label}, ").copy
  if rest.startsWith "instruction " then
    return (label,← ((rest.drop 12).takeWhile Char.isDigit).copy.toNat?)
  guard (rest.startsWith "terminator" || rest.startsWith "edge to ")
  let b ← (array ir "blocks").find? fun b => field b "id" == toJson label
  return (label,(array b "ops").size)

namespace SourceMap

def atIndex (m : SourceMap) (i j : Nat) : Array Json :=
  m.origins[(i,j)]?.getD #[indexed i j]

def known (m : SourceMap) (i j : Nat) :=
  (m.atIndex i j).filter (fun p => number p "line" > 0)

def controlIssue? (m : SourceMap) (ir : Json) (msg : String) : Option Issue := do
  let (i,j) ← controlPosition ir msg
  let points := (m.known i j).map jsonPoint
  guard (!points.isEmpty)
  let hint := if msg.contains "cannot prove Nat fits" then
      "Bound the counter before incrementing it, or count down from a bounded value."
    else ""
  return {message := msg, code := "llvqm.control", points, hint, context := indexed i j}

def location (m : SourceMap) (i j : Nat) (full := false) : Option Json := do
  let points := m.known i j
  let first ← (points.find? fun p => !boolean p "candidate") <|> points[0]?
  let row := indexed i j first
  return if full || points.size > 1 then row.setObjVal! "origins" (.arr points) else row

def locations (m : SourceMap) (ir : Json) (full := true) : Array Json := Id.run do
  let mut result := #[]
  for b in array ir "blocks", i in [:(array ir "blocks").size] do
    let id := number b "id" i
    for j in [:(array b "ops").size+1] do
      if let some row := m.location id j full then result := result.push row
  return result

private def wireName? (text : String) (column : Nat) : Option String := do
  let segment := (text.drop (column-1)).copy
  let op ← ["measure","reset"].find? (fun name => segment.startsWith name)
  let rest := segment.drop op.length
  guard (rest.front.isWhitespace)
  let candidate := rest.trimAsciiStart
  let word := candidate.takeWhile fun c => c.isAlphanum || c == '_' || c.toNat >= 128
  guard (!word.isEmpty && !word.front.isDigit)
  let last := (candidate.drop word.positions.length).takeWhile (· == '\'')
  let tail := candidate.drop (word.positions.length + last.positions.length)
  guard (tail.isEmpty || tail.front.isWhitespace || "),;".contains tail.front)
  return word.copy ++ last.copy

private def resolve (src : Source) (lines : Array String) (files : Std.HashMap String (Array String))
    (op p : Json) : Option Json := do
  let name := string p "file"
  let line := number p "line"
  let col := number p "column"
  guard (!name.isEmpty && line > 0 && col > 0)
  let stdin := ["<stdin>", "stdin"].contains name
  guard (!src.sharedStdin || !stdin)
  let mut point := p
  let mut source := none
  if name.startsWith "llvqm-object-" then
    let path ← src.objectFiles[name]?
    point := p.setObjVal! "file" (.str path)
    source := files[name]?
  else if stdin || name == src.file then
    if src.entry.isSome && line >= (src.body.splitOn "\n").length + 1 then
      return pointJson (src.point line col (number p "endLine" line) (number p "endColumn" col))
    point := p.setObjVal! "file" (.str src.file)
    source := some lines
  if let some rows := source then
    let text ← rows[line-1]?
    guard (col <= text.length)
    point := point.setObjVal! "text" (.str text)
    if ["measure", "reset"].contains (string op "name") then
      if let some w := wireName? text col then point := point.setObjVal! "wireName" (.str w)
  return point

private def legacy (p : Program) (s : Source) : IO SourceMap := do
  let .arr data := p.sites | return {}
  let lines := (s.text.splitOn "\n").toArray
  let files := s.objectLines.fold (fun m k text => m.insert k (text.splitOn "\n").toArray)
    (∅ : Std.HashMap String (Array String))
  let mut origins : Origins := {}
  for block in array p.ir "blocks", rows in data, i in [:data.size] do
    let ops := array block "ops"
    for op in ops, row in rows.getArr?.toOption.getD #[], j in [:ops.size] do
      let spans := row.getArr?.toOption.getD #[]
      let mut points := #[]
      for span in spans do
        if let some pt := resolve s lines files op span then
          let pt := if spans.size > 1 then pt.setObjVal! "candidate" (.bool true) else pt
          points := points.push (indexed i j pt)
      if !points.isEmpty then
        origins := origins.insert (i,j) points
        if j+1 == ops.size && (field block "test").getNat?.isOk then
          let edge := points.map fun origin => (indexed i (j+1) origin).setObjVal! "origin" (.str "measurement")
          origins := origins.insert (i,j+1) edge
  return {origins}

private def control (p : Program) (s : Source) : IO SourceMap := do
  let mut origins : Origins := {}
  let .arr rows := p.sites | return {}
  let mut texts : Std.HashMap String (Array String) := {}
  for row in rows do
    let (i, j, name, site) ← IO.ofExcept (fromJson? (α := Nat × Nat × String × String) row)
    if site.isEmpty then continue
    let [some l, some col, some endLine, some endColumn] := (site.splitOn ":").map String.toNat?
      | fail "invalid control source position"
    let file := (p.linked.bind fun link => link.files[name]?).getD s.file
    if !texts.contains file then
      let source := (p.linked.bind fun link => link.lines[name]?).getD s.text
      texts := texts.insert file (if source.isEmpty then #[] else (source.splitOn "\n").toArray)
    let mut point := Json.mkObj [("file", .str file), ("line", toJson l), ("column", toJson col),
        ("endLine", toJson endLine), ("endColumn", toJson endColumn)]
    if let some line := (texts[file]?.getD #[])[l-1]? then point := point.setObjVal! "text" (.str line)
    origins := origins.insert (i,j) #[indexed i j point]
  return {origins}

def fromProgram (p : Program) : IO SourceMap := do
  let some src := p.source | return {}
  if p.control then control p src else legacy p src

def fromRows (rows : Array Json) (changes : Array Json := #[]) : SourceMap := Id.run do
  let mut origins : Origins := {}
  for row in rows do
    let i := number row "block"
    let j := number row "instruction"
    let data := array row "origins"
    let points := if data.isEmpty then #[row] else data
    origins := origins.insert (i,j) (points.map fun point =>
      indexed (number point "block" i) (number point "instruction" j) point)
  return {origins, changes}

private def storePoint (r : Runtime) (root : Option String)
    (cache : IO.Ref (Std.HashMap String (String × Bool))) (p : Json) : IO Json := do
  let file := string p "file"
  if file.isEmpty then return p
  let (name, sdk) ← match (← cache.get)[file]? with
    | some result => pure result
    | none => do
      let result ← OQ.reference r file root
      cache.modify (·.insert file result)
      pure result
  let p := p.setObjVal! "file" (.str name)
  return if sdk then p.setObjVal! "sdkRelative" (.bool true) else p

private def loadPoint (r : Runtime) (p : Json) : IO Json := do
  if !(p.getObjVal? "sdkRelative").isOk then return p
  let path := FilePath.mk (string p "file")
  require (boolean p "sdkRelative" && !path.isAbsolute && !(path.toString.splitOn "/").contains "..")
    "invalid SDK source reference"
  return (without p "sdkRelative").setObjVal! "file" (.str (r.project / path).toString)

def mapChanges (rows : Array Json) (f : Json → IO Json) : IO (Array Json) :=
  rows.mapM fun row => do return row.setObjVal! "originals" (.arr (← (array row "originals").mapM f))

def mapLocations (rows : Array Json) (f : Json → IO Json) : IO (Array Json) :=
  rows.mapM fun row => do return (← f row).setObjVal! "origins" (.arr (← (array row "origins").mapM f))

def storedChanges (m : SourceMap) (r : Runtime) (root : Option String) : IO (Array Json) := do
  mapChanges m.changes (storePoint r root (← IO.mkRef {}))

def encode (m : SourceMap) (r : Runtime) (ir : Json) (artifact : ByteArray)
    (stage : String) (level : Json) (root : Option String := none) : IO ByteArray := do
  let store ← IO.mkRef {}
  let encodePoint := storePoint r root store
  let locations ← mapLocations (m.locations ir) encodePoint
  let changes ← mapChanges m.changes encodePoint
  let data := Json.mkObj [("schema", .str Companion.schema), ("stage", .str stage), ("level", level),
    ("artifactSha256", .str (← r.sha artifact)), ("ir", ir), ("hash", .str (← r.irDigest ir)),
    ("locations", .arr locations), ("changes", .arr changes)]
  return (prettyJson (data.setObjVal! "checksum" (.str (← r.irDigest data))) ++ "\n").toUTF8

private def validate (ir : Json) (rows : Array Json) : IO Unit := do
  let mut seen : Std.HashSet Address := {}
  let mut limits : Std.HashMap Nat Nat := {}
  for b in array ir "blocks", n in [:(array ir "blocks").size] do
    limits := limits.insert (number b "id" n) (array b "ops").size
  for row in rows do
    let i ← getAs (α := Nat) row "block"
    let j ← getAs (α := Nat) row "instruction"
    require (!seen.contains (i,j) && limits[i]?.any (j <= ·)) "invalid instruction index"
    seen := seen.insert (i,j)
    let origins := array row "origins"
    require (!origins.isEmpty) "missing source origin"
    for p in origins.push row do
      let pos := (number p "line", number p "column")
      require (!(string p "file").isEmpty && pos.1 > 0 && pos.2 > 0 &&
        (p.getObjVal? "text").toOption.all (·.getStr?.isOk)) "invalid source position"
      if (p.getObjVal? "endLine").isOk || (p.getObjVal? "endColumn").isOk then
        let stop := (number p "endLine", number p "endColumn")
        require (stop.1 > 0 && stop.2 > 0 && (stop.1 > pos.1 || (stop.1 == pos.1 && stop.2 > pos.2))) "invalid source range"
      require ((p.getObjVal? "candidate").toOption.all (·.getBool?.isOk)) "invalid source alternative"

private def hostLayout (r : Runtime) (data : ByteArray) (ir : Json) : IO Json := do
  let index ← Executable.readIndex r data
  let blocks := array ir "blocks"
  let labels := Std.HashSet.ofArray (blocks.map (number · "id"))
  let calls := (blocks.flatMap (array · "ops")).filter (string · "op" == "host")
  let outputs := Std.HashSet.ofArray (calls.map (string · "out"))
  let hosts := array index "hosts"
  require (!calls.isEmpty && calls.size == hosts.size && hosts.all (fun h => outputs.contains (string h "out"))
    && labels.contains (number ir "entry") && labels.size == blocks.size &&
    staticSize ir == number index "staticInstructions") "host layout mismatch"
  return ir

def readInfo (r : Runtime) (file : String) (expected : Option Json := none) (controlOnly := false) :
    IO (Option Json) := do
  let info := FilePath.mk (Companion.sidecar file)
  if !(← info.pathExists) then return none
  try
    let doc ← Companion.read r info
    let ir := field doc "ir"
    if controlOnly && legacyIR ir then return none
    let artifact ← IO.FS.readBinFile file
    require (string doc "artifactSha256" == (← r.sha artifact)) s!"artifact mismatch for {file}"
    let stage := string doc "stage"
    if ["checked", "bound", "llqir", "llcir", "lowered", "ir", "json"].contains stage then
      require ((← ABI.parseStrict (← utf8 artifact)) == ir) "saved IR mismatch"
    let checked ← if let some input := expected then pure input
      else if portableIR ir then r.control ir.compress (extension file == "llcir")
      else if hostIR ir && stage == "executable" then hostLayout r artifact ir
      else r.kernel ir
    require (checked == ir && string doc "hash" == (← r.irDigest ir)) "circuit mismatch"
    let rows ← getAs (α := Array Json) doc "locations"
    validate ir rows
    let edits ← getAs (α := Array Json) doc "changes"
    for edit in edits do
      require (ABI.fields edit ["rule", "reason"] && ABI.isArray (field edit "originals") &&
        (array edit "originals").all (·.getObj?.isOk)) "invalid changes"
    let locations ← mapLocations rows (loadPoint r)
    let changes ← mapChanges edits (loadPoint r)
    return some (Json.mkObj [("name", .str file), ("arguments", .arr #[]), ("ir", ir), ("hash", field doc "hash"),
      ("locations", .arr locations), ("changes", .arr changes), ("stage", .str stage), ("level", field doc "level")])
  catch e => fail s!"invalid debug information in {info}: {e}. Rebuild with -g"

def start (r : Runtime) (p : Program) (saved := true) : IO SourceMap := do
  if p.source.isSome then return ← fromProgram p
  if let .arr rows := p.sites then return fromRows rows
  if saved && !p.owner.isEmpty && p.owner != "-" then
    if let some doc ← readInfo r p.owner (some p.ir) then
      return fromRows (array doc "locations") (array doc "changes")
  return {}

end SourceMap
end LLVQM.CLI
