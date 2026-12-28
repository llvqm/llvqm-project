import Driver.Runtime

namespace LLVQM.CLI
open Lean System

/-- Response files use POSIX quoting without variable expansion or comments. -/
def splitArgs (text chain : String) : IO (List String) := do
  let mut words := #[]
  let mut word := ""
  let mut started := false
  let mut quoteMark := none
  let mut escaped := false
  let mut line := 1
  let text := (text.dropPrefix "\uFEFF").copy.replace "\r\n" "\n"
  for ch in text.toList do
    if ch == '\n' then line := line + 1
    if ch == '\u0000' then fail s!"invalid response file {chain}: NUL in arguments"
    if escaped then
      if quoteMark.isSome && ch != '"' && ch != '\\' then word := word.push '\\'
      word := word.push ch
      escaped := false
    else if ch == '\\' && quoteMark != some '\'' then
      escaped := true
      started := true
    else if let some mark := quoteMark then
      if ch == mark then quoteMark := none else word := word.push ch
    else if ch == '\'' || ch == '"' then
      quoteMark := some ch
      started := true
    else if ch.isWhitespace then
      if started then words := words.push word
      word := ""
      started := false
    else
      word := word.push ch
      started := true
  if escaped then fail s!"invalid response file {chain}:{line}: No escaped character"
  if quoteMark.isSome then fail s!"invalid response file {chain}:{line}: No closing quotation"
  return (if started then words.push word else words).toList

/-- On POSIX, two hard links can refer to one file even after realpath. -/
def fileKey (path : FilePath) : IO String := do
  let real ← IO.FS.realPath path
  if (← real.metadata).numLinks <= 1 then return real.toString
  let opts := if System.Platform.isOSX then #["-f", "%d:%i"] else #["-c", "%d:%i"]
  return (← checkedOutput {cmd := "/usr/bin/stat", args := opts.push real.toString,
                           inheritEnv := false}).trimAscii.copy

/-- Resolve existing ancestors even for outputs that do not yet exist. -/
def futurePath (p : FilePath) : IO FilePath := do
  let cwd ← IO.currentDir
  let mut path := if p.isAbsolute then p else cwd / p
  let mut tail := []
  repeat
    if ← path.pathExists then
      path ← IO.FS.realPath path
      break
    let some parent := path.parent | break
    tail := path.fileName.getD "" :: tail
    path := parent
  for part in tail do
    if part == "." || part.isEmpty then continue
    if part == ".." then path := path.parent.getD path else path := path / part
  return path

def aliases (left right : FilePath) : IO Bool := do
  if left.normalize == right.normalize then return true
  if (← left.pathExists) && (← right.pathExists) then
    if (← fileKey left) == (← fileKey right) then return true
    if System.Platform.isOSX then
      let args := #["-f", "%d:%i", (← IO.FS.realPath left).toString, (← IO.FS.realPath right).toString]
      let rows := (← checkedOutput {cmd := "/usr/bin/stat", args, inheritEnv := false}).trimAscii.copy.splitOn "\n"
      if let [x, y] := rows then return x == y
    return false
  return (← futurePath left) == (← futurePath right)

def responseArgs (args : List String) : IO (List String) := do
  let mut result := #[]
  let mut stack := [args]
  let mut ancestors : List (String × String) := []
  repeat
    match stack with
    | [] => break
    | [] :: rest =>
      stack := rest
      ancestors := ancestors.drop 1
    | (arg :: rest) :: tail =>
      stack := rest :: tail
      if !arg.startsWith "@" || arg.startsWith "@@" then
        result := result.push (if arg.startsWith "@@" then (arg.drop 1).copy else arg)
        continue
      let path := (arg.drop 1).copy
      let chain := String.intercalate " -> " ((path :: ancestors.map Prod.snd).reverse)
      let (key, text) ← try
          let file : FilePath := path
          require ((← file.metadata).type == .file) "expected a regular file"
          pure (← fileKey file, ← IO.FS.readFile file)
        catch e =>
          fail s!"cannot read response file {chain}: {e}. Use a UTF-8 @FILE path relative to {← IO.currentDir} or an absolute path."
      if ancestors.any (·.1 == key) then
        fail s!"cyclic response file reference: {chain}. Remove the recursive @FILE."
      ancestors := (key, path) :: ancestors
      stack := (← splitArgs text chain) :: stack
  return result.toList

def toolCommands := ["run", "verify", "compile", "opt", "inspect", "export", "replay", "check-isa"]

def commands := toolCommands ++ ["qjit", "report", "reduce", "reproduce", "debug", "build",
  "verify-build", "qlink", "qar", "qnm", "qobjdump", "qsize", "qstrip", "profile"]

structure Arguments where
  command : String
  files : Array String := #[]
  options : Array (String × String) := #[]
  original : List String := []
  deriving Inhabited

namespace Arguments

def has (a : Arguments) (key : String) := a.options.any (·.1 == key)
def any (a : Arguments) (keys : List String) := keys.any a.has
def all (a : Arguments) (key : String) := a.options.filterMap fun (k, v) =>
  if k == key then some v else none
def value? (a : Arguments) (key : String) := (a.all key).back?
def value (a : Arguments) (key : String) (d := "") := (a.value? key).getD d
def output (a : Arguments) := a.value "-o" "-"
def input (a : Arguments) := a.files[0]?.getD "-"

def oneInput (a : Arguments) : IO Unit := do
  checkOption (!a.files.isEmpty) "the following arguments are required: input"
  checkOption (a.files.size == 1) ("unrecognized arguments: " ++ String.intercalate " " (a.files.toList.drop 1))

def only (a : Arguments) (allowed : List String) : IO Unit := do
  for (key, _) in a.options do
    checkOption (allowed.contains key) s!"unrecognized arguments: {key}"

def includes (a : Arguments) := (a.all "-I").map FilePath.mk
def debug (a : Arguments) := (a.options.filter (["-g", "-g0"].contains ·.1)).back?.map Prod.fst == some "-g"

def level? (a : Arguments) : Option String :=
  (a.options.filterMap fun (s, _) =>
    if s.startsWith "-O" then some (s.drop 2).copy else none).back?

def natural (a : Arguments) (key : String) (d := 0) : IO Nat := do
  let some text := a.value? key | return d
  let some n := text.toNat? | usage s!"argument {key}: expected a nonnegative integer"
  return n

def bindings (a : Arguments) : IO IR.Bindings := do
  (a.all "--bind").toList.mapM fun v => do
    let [name, angle] := v.splitOn "=" | usage "expected --bind NAME=ANGLE"
    checkOption (!name.trimAscii.isEmpty && !angle.trimAscii.isEmpty) "expected --bind NAME=ANGLE"
    pure (name, angle)

def source (a : Arguments) : IO String := do
  let suffix := if a.input == "-" then "llq" else (FilePath.mk a.input).extension.getD ""
  let fmt := a.value "--from" suffix
  if suffix == "llc" && fmt != "llc" then fail "an .llc file requires LLC source checks"
  if ["llcir", "llqir"].contains suffix && ["llc", "llq"].contains fmt then
    fail "IR files cannot be used as Lean source"
  return fmt

def destination (a : Arguments) : IO String := do
  let src ← a.source
  let ext := (FilePath.mk a.output).extension.map String.toLower
  let fmt := a.value "--to" (ext.getD (if src == "llc" then "llcir" else "llqir"))
  checkOption (ext != some "llcir" || fmt == "llcir") "an .llcir output requires LLCIR validation"
  checkOption (ext != some "oq" || fmt == "oq") s!".oq output conflicts with --to {fmt}"
  return fmt

private def valued := ["-W", "-o", "-I", "-L", "-l", "--from", "--to", "--bind", "--root", "--entry",
  "--inputs", "--seed", "--samples", "--samples-file", "--shots", "--max-steps", "--max-qubits",
  "--trace-limit", "--save-checkpoint", "--restore-checkpoint", "--passes", "--trace", "--target",
  "--isa", "--consumer", "--qasm-version", "--global-phase", "--input-bits", "--stage", "--request",
  "-march", "-mtune", "-MF", "-MT", "-MQ", "-arch", "--lean-sdk", "--linker", "-mmacosx-version-min",
  "--step", "--break", "--gate", "--occurrence", "--wire", "--line", "--file", "--back", "--offset",
  "--max-amplitudes", "--against", "--mode", "--max-trials", "--debug", "--path-samples", "--report",
  "--budget", "--directory", "--calibration", "--noise-model", "--profile-use", "--events",
  "--objective", "--replay", "--placements"]

private def switches := ["-h", "--help", "--json", "--session", "--counts", "--jit", "-g", "-g0",
  "-O0", "-O1", "-O2", "-O3", "-Og", "-Os", "-Oz", "-v", "-###", "-save-temps", "-E", "-c", "-S",
  "-fsyntax-only", "-M", "-MM", "-MD", "-MMD", "-MP", "--check-abi", "--abi-profile", "--allow-legacy",
  "--prefer-estimated", "--diff", "--simulate", "--bundle-deps"]

private def splitOption (s : String) : String × Option String := Id.run do
  for opt in ["-MF", "-MT", "-MQ", "-I", "-L", "-l", "-o"] do
    if s.startsWith opt && s != opt then return (opt, some (s.drop opt.length).copy)
  let (key, value) := match s.splitOn "=" with
    | k :: v :: rest => (k, some (String.intercalate "=" (v :: rest)))
    | _ => (s, none)
  let key := match key with
    | "--include" => "-I" | "--output" => "-o" | "--verbose" => "-v"
    | "--strip-debug" => "-g" | "-O" => "-O1" | "-fprofile-use" => "--profile-use" | _ => key
  return (key, value)

def read (args : List String) : IO Arguments := do
  let (command, rest) := match args with
    | k :: tail => if commands.contains k then (k, tail) else ("driver", args)
    | [] => ("driver", args)
  let mut a : Arguments := {command, original := rest}
  let mut want : Option String := none
  let mut positional := false
  for arg in rest do
    if let some key := want then
      a := {a with options := a.options.push (key, arg)}
      want := none
    else if positional || arg == "-" || !arg.startsWith "-" then
      a := {a with files := a.files.push arg}
    else if arg == "--" then positional := true
    else
      let (k, v) := splitOption arg
      if valued.contains k then
        if let some value := v then a := {a with options := a.options.push (k, value)}
        else want := some k
      else if switches.contains k || k.startsWith "-W" || k.startsWith "-f" then
        if v.isSome && k != "-save-temps" && !k.startsWith "-W" then
          usage s!"argument {k}: ignored explicit argument '{v.getD ""}'"
        a := {a with options := a.options.push (k, v.getD "")}
      else usage s!"unrecognized arguments: {arg}"
  if let some k := want then usage s!"argument {k}: expected one argument"
  if a.any ["--help", "-h"] then return a
  if toolCommands.contains command then a.oneInput
  return a

end Arguments
end LLVQM.CLI
