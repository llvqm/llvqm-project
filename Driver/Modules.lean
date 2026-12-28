import Driver.Source

namespace LLVQM.CLI
open Lean System

def extension (path : String) := (FilePath.mk path).extension.getD ""

def sourceLanguage (file : String) :=
  let ext := extension file
  if ["llc", "llq", "lean"].contains ext then ext else ""

def modulePath (path : FilePath) (root : Option String := none) : IO FilePath := do
  let some file := path.fileName | fail s!"invalid module path: {path}"
  let some base := root | return file
  let dir ← IO.FS.realPath (path.parent.getD ".")
  -- Source parents already exist and object writers prepare their output
  -- parent first. A nonexistent root cannot contain either directory.
  require (← (FilePath.mk base).pathExists) s!"{path} is outside --root {base}"
  let top ← IO.FS.realPath base
  if dir == top then return file
  let initial := if top.toString == "/" then "/" else top.toString ++ "/"
  require (dir.toString.startsWith initial) s!"{path} is outside --root {top}"
  return FilePath.mk (dir.toString.dropPrefix initial).copy / file

def moduleName (file : String) (root : Option String := none) : IO String := do
  let path := (← modulePath file root).withExtension ""
  let parts := path.toString.splitOn "/"
  for part in parts do
    require (!part.isEmpty && !part.toList.any (fun c =>
      c.toNat < 32 || c.toNat == 127 || c == '«' || c == '»')) s!"invalid module path: {file}"
  return String.intercalate "." (parts.map fun part => "«" ++ part ++ "»")

def sourceHeaders (modules : Array String) (sources : Array Source) : Json :=
  toJson <| modules.zip <| sources.map fun s => (s.file, s.body)

def Source.range (s : Source) (span : Json) : Point :=
  s.point (number span "line" 1) (number span "column" 1)
    (number span "endLine" 1) (number span "endColumn" 1)

/-- Kahn's algorithm with stable input order within each batch. Retain a
cycle witness for the editor, including every import token on the cycle. -/
def sourceOrder (sources : Array Source) (deps : Array (Array Nat))
    (diagnostics : Option (Diagnostics × Array Json) := none) : IO (Array Nat) := do
  let size := sources.size
  require (deps.size == size) "expected one dependency row per source"
  let mut uses : Array (Array Nat) := Array.replicate size #[]
  let mut counts := deps.map Array.size
  let mut order := #[]
  for row in deps, i in [:size] do
    if row.isEmpty then order := order.push i
    for j in row do
      require (j < size) "invalid source dependency"
      uses := uses.modify j (·.push i)
  let mut next := 0
  while next < order.size do
    let n := order[next]!
    for m in uses[n]! do
      counts := counts.modify m (·-1)
      if counts[m]! == 0 then order := order.push m
    next := next + 1
  if order.size == size then return order
  let mut path : Array Nat := #[]
  let mut seen := Array.replicate size size
  let mut node := counts.findIdx (· != 0)
  while seen[node]! == size do
    seen := seen.set! node path.size
    path := path.push node
    node := (deps[node]!.find? (fun i => counts[i]! > 0)).get!
  let cycle := ((path.extract seen[node]!).push node).reverse
  let msg := "cyclic import: " ++ String.intercalate " → " (cycle.toList.map fun i => sources[i]!.file)
  if let some (d, headers) := diagnostics then
    let mut points := #[]
    for i in cycle, j in cycle.toList.drop 1 do
      for span in array headers[j]! "ranges" do
        if field span "input" == toJson i then points := points.push (sources[j]!.range span)
    d.emit {message := msg, code := "llvqm.import", points, hint := "Remove an import from the cycle."}
    fail ""
  fail msg

def shellWord (s : String) : String :=
  if s.isEmpty then "''"
  else if s.toList.all fun c => c.isAlphanum || "_@%+=:,./-".contains c then s
  else "'" ++ s.replace "'" "'\"'\"'" ++ "'"

def report (args : List String) : IO Unit :=
  IO.eprintln (" " ++ String.intercalate " " (args.map shellWord))

def Arguments.verbose (a : Arguments) := a.any ["-###", "-v"]

def Arguments.banner (a : Arguments) : IO Unit := do
  if a.verbose then
    let name := if a.command == "driver" then "llvqm" else "llvqm " ++ a.command
    let mode := if a.has "-###" then " (dry run)" else ""
    IO.eprintln s!"{name} {version}  {leanPin}{mode}"
    report ((name.splitOn " ") ++ a.original)

end LLVQM.CLI
