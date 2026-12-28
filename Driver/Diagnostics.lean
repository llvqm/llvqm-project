import Driver.Arguments

namespace LLVQM.CLI
open Lean System

structure Point where
  file : String
  line : Nat := 0
  column : Nat := 1
  endLine : Nat := 0
  endColumn : Nat := 1
  text : String := ""
  candidate : Bool := false
  deriving BEq, Inhabited, ToJson, FromJson

def position (file : String) (line col stop last : Nat) (source := "") : Point :=
  let valid := stop > line || (stop == line && last > col)
  {file, line, column := col, endLine := if valid then stop else line,
   endColumn := if valid then last else col + 1, text := (source.splitOn "\n").getD (line-1) ""}

structure Issue where
  message : String
  code : String := "llvqm.driver"
  level : String := "error"
  points : Array Point := #[]
  hint : String := ""
  context : Json := Json.mkObj []
  deriving Inhabited

private def uri (s : String) : String := Id.run do
  if s == "--entry" then return "llvqm:argument/--entry"
  if s == "-" then return "llvqm:stdin"
  let hex := "0123456789ABCDEF".toList.toArray
  let mut out := if s.startsWith "/" then "file://" else ""
  for b in s.toUTF8.data do
    let c := Char.ofNat b.toNat
    if b < 128 && (c.isAlphanum || "-._~/".contains c) then out := out.push c
    else out := ((out.push '%').push hex[b.toNat / 16]!).push hex[b.toNat % 16]!
  return out

private def Point.location (p : Point) (role : String) : Json := Id.run do
  let mut physical := Json.mkObj [("artifactLocation", Json.mkObj [("uri", .str (uri p.file))])]
  if p.line > 0 then
    physical := physical.setObjVal! "region" <| Json.mkObj [
      ("startLine", toJson p.line), ("startColumn", toJson p.column),
      ("endLine", toJson p.endLine), ("endColumn", toJson p.endColumn)]
  return Json.mkObj [("physicalLocation", physical),
    ("properties", Json.mkObj [("role", .str role)])]

private def Issue.locations (issue : Issue) : Array Point := Id.run do
  let mut seen := {}
  let mut rows := #[]
  for p in issue.points.filter (!·.candidate) ++ issue.points.filter (·.candidate) do
    let key := (p.file,p.line,p.column,p.endLine,p.endColumn,p.candidate)
    if (seen : Std.HashSet _).contains key then continue
    rows := rows.push p
    seen := seen.insert key
  return rows

def Issue.sarif (issue : Issue) : Json := Id.run do
  let hint := if issue.hint.isEmpty then "" else "\nHelp: " ++ issue.hint
  let props := if hint.isEmpty then issue.context else issue.context.setObjVal! "suggestion" (.str issue.hint)
  let level := if issue.level == "unverified" then "warning" else issue.level
  let mut result := Json.mkObj [("ruleId", .str issue.code), ("level", .str level),
    ("message", Json.mkObj [("text", .str (issue.message ++ hint))]), ("properties", props)]
  let mut other := #[]
  for p in issue.locations, i in [:issue.points.size] do
    if i == 0 && !p.candidate then
      result := result.setObjVal! "locations" (.arr #[p.location "primary"])
    else
      let role := if p.candidate then "candidate" else "contributor"
      let loc := (p.location role).setObjVal! "id" (toJson (i+1))
      other := other.push (loc.setObjVal! "message" (Json.mkObj [("text", .str role)]))
  if !other.isEmpty then result := result.setObjVal! "relatedLocations" (.arr other)
  return result

private def cells (s : String) : Nat := s.toList.foldl (fun n c =>
  let u := c.toNat
  if c == '\t' then n + 8 - n % 8
  else if 0x300 <= u && u <= 0x36F then n
  else if (0x2e80 <= u && u <= 0xa4cf) || (0xac00 <= u && u <= 0xd7a3) ||
    (0xf900 <= u && u <= 0xfaff) || (0xff01 <= u && u <= 0xff60) ||
    (0x1f300 <= u && u <= 0x1faff) || (0x20000 <= u && u <= 0x3fffd) then n+2
  else n+1) 0

def Issue.render (issue : Issue) (color : Bool) : String := Id.run do
  let paint := fun (text code : String) => if color then s!"\x1b[1;{code}m{text}\x1b[0m" else text
  if issue.code == "llvqm.driver" && issue.level == "error" && issue.points.isEmpty then
    return paint "llvqm" "31" ++ ": " ++ issue.message
  let place := fun (p : Point) =>
    if p.line == 0 || p.file == "--entry" then p.file else s!"{p.file}:{p.line}:{p.column}"
  let points := issue.locations
  let primary := points[0]?.filter (!·.candidate)
  let mut name := (primary.map place).getD (string issue.context "input" "llvqm")
  if primary.all (·.line == 0) then
    let indices := ["stage","block","instruction"].filterMap fun key =>
      (issue.context.getObjVal? key).toOption.map fun x => key ++ " " ++ (x.getStr?.toOption.getD x.compress)
    if !indices.isEmpty then name := name ++ ": " ++ String.intercalate ", " indices
  let shade := if issue.level == "warning" then "35" else if issue.level == "error" then "31" else "36"
  let mut lines := #[paint name "37" ++ ": " ++ paint issue.level shade ++ ": " ++ issue.message]
  for p in points, i in [:points.size] do
    if i > 0 || p.candidate then lines := lines.push (place p ++ (if p.candidate then ": candidate" else ": contributor"))
    if p.line == 0 then continue
    lines := lines.push s!"  range [{p.line}:{p.column}, {p.endLine}:{p.endColumn})"
    if !p.text.isEmpty then
      let first := cells (p.text.take (p.column-1)).copy
      let last := cells (if p.line == p.endLine then (p.text.take (p.endColumn-1)).copy else p.text)
      let ruler := "^" ++ String.ofList (List.replicate (last-first-1) '~')
      lines := (lines.push p.text).push (String.ofList (List.replicate first ' ') ++ paint ruler "32")
  if !issue.hint.isEmpty then lines := lines.push ("  " ++ paint "help" "36" ++ ": " ++ issue.hint)
  return String.intercalate "\n" lines.toList

structure Diagnostics where
  issues : IO.Ref (Array Issue)
  input : IO.Ref String
  format : String := "text"
  color : Bool := false

def Diagnostics.create (args : List String) : IO (Diagnostics × List String) := do
  let mut format := "text"
  let mut color := "auto"
  let mut rest := #[]
  let mut options := true
  for arg in args do
    if arg == "--" then options := false
    if options && arg.startsWith "-fdiagnostics-format=" then
      format := (arg.dropPrefix "-fdiagnostics-format=").copy
    else if options && arg.startsWith "-fdiagnostics-color=" then
      color := (arg.dropPrefix "-fdiagnostics-color=").copy
    else if options && arg == "-fdiagnostics-color" then color := "always"
    else if options && arg == "-fno-diagnostics-color" then color := "never"
    else rest := rest.push arg
  checkOption (["text", "sarif", "sarif-stderr", "sarif-file"].contains format)
    "expected -fdiagnostics-format=text, sarif-stderr or sarif-file"
  checkOption (["auto", "always", "never"].contains color)
    "expected -fdiagnostics-color=auto, always or never"
  let auto := (← (← IO.getStderr).isTty) && (← IO.getEnv "NO_COLOR").isNone &&
              (← IO.getEnv "TERM") != some "dumb"
  return ({issues := ← IO.mkRef #[], input := ← IO.mkRef "-", format,
           color := color == "always" || (color == "auto" && auto)}, rest.toList)

def Diagnostics.emit (d : Diagnostics) (issue : Issue) : IO Unit :=
  d.issues.modify (·.push issue)

def Diagnostics.finish (d : Diagnostics) (args : List String) : IO Unit := do
  let issues ← d.issues.get
  if d.format == "text" then
    for i in issues do IO.eprintln (i.render d.color)
    return
  let rules := (issues.toList.map Issue.code).eraseDups.map fun id => Json.mkObj [("id", .str id)]
  let driver := Json.mkObj [("name", .str "llvqm"), ("rules", toJson rules)]
  let report := Json.mkObj [("tool", Json.mkObj [("driver", driver)]),
    ("columnKind", .str "unicodeCodePoints"), ("results", .arr (issues.map Issue.sarif))]
  let data := (Json.mkObj [("version", .str "2.1.0"), ("runs", .arr #[report])]).compress
  if d.format == "sarif-file" && !args.contains "-###" then
    let input ← d.input.get
    let base := if input == "-" then "llvqm" else (FilePath.mk input).fileName.getD "llvqm"
    let dest := FilePath.mk (base ++ ".sarif")
    let sym := (← dest.symlinkMetadata.toBaseIO).toOption.any (·.type == .symlink)
    if sym || (← args.anyM fun arg => aliases dest (FilePath.mk arg)) then
      fail s!"refusing to overwrite another input or output with diagnostics: {dest}"
    writeText dest.toString (data ++ "\n")
  else IO.eprintln data

def Diagnostics.error (d : Diagnostics) (e : IO.Error) : IO UInt32 := do
  let msg := e.toString
  if msg.isEmpty && (← d.issues.get).back?.any (·.level == "unverified") then return 3
  let invalid := msg.startsWith "llvqm: error: "
  if !msg.isEmpty then
    d.emit {message := (msg.dropPrefix "llvqm: ").copy}
  return if invalid then 2 else 1

end LLVQM.CLI
