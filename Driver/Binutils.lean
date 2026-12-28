import Driver.Archive
import Driver.Companion
import Driver.Executable

/-! Offline inspection. Only saved IR reaches the checker. Neither object
inspection nor stripping resolves imports or loads executable code. -/
namespace LLVQM.CLI.Binutils
open Lean System

def commands := ["qnm", "qobjdump", "qsize", "qstrip"]
private def formats := ["llqir", "llcir", "ir", "json"]

private def kind (file : FilePath) : IO String := do
  require ((← file.metadata.toBaseIO).toOption.any (·.type == .file)) "expected a regular file"
  let ext := file.extension.getD ""
  if ["oq", "aq"].contains ext then return ext
  let head ← IO.FS.withFile file .read fun f => f.read 4
  if head == Executable.mac || head == Executable.elf then return "executable"
  if formats.contains ext then return "ir"
  fail "unsupported artifact, expected .oq, .aq, saved LLVQM IR or an indexed executable"

private def symbols (index : Json) : Array Json := Id.run do
  let mod := field index "module"
  let mut rows := #[]
  let controls := array index "controls"
  let names := controls.map (field · "name")
  for (tag, defs) in [("definition", array index "declarations"), ("control", controls)] do
    for decl in defs do
      let caller := field decl "name"
      rows := rows.push (Json.mkObj [("kind", .str tag), ("module", mod), ("name", caller),
        ("type", field decl "type")])
      for ref in array decl "references" do
        if field ref "module" != mod then
          rows := rows.push (Json.mkObj [("kind", .str "reference"), ("caller", caller),
            ("name", field ref "name"), ("module", field ref "module")])
      for fn in array decl "calls" do
        if !names.contains fn then
          rows := rows.push (Json.mkObj [("kind", .str "reference"), ("caller", caller), ("name", fn)])
      for h in array decl "hosts" do
        rows := rows.push (Json.mkObj [("kind", .str "host"), ("caller", caller), ("name", field h "name"),
          ("module", field h "module"), ("type", field h "type")])
  return rows

private def object (o : OQ.Object) (cmd : String) : Json :=
  if cmd == "qnm" then Json.mkObj [("symbols", .arr (symbols o.index))]
  else
    let doc := o.sizes.setObjVal! "module" (field o.index "module")
    if cmd != "qobjdump" then doc
    else ((doc.setObjVal! "index" o.index).setObjVal! "digest" (.str o.digest)).setObjVal!
      "linkDigest" (.str o.linkDigest)

private def checked (r : Runtime) (file : FilePath) : IO Json := do
  let text ← IO.FS.readFile file
  let raw ← ABI.parseStrict text
  let classical := file.extension == some "llcir"
  if string raw "format" == "llvqm.ir/2" then return ← r.control text classical
  r.kernel raw (if classical then "checkClassical" else "check")

private def inspect (r : Runtime) (path cmd : String) : IO Json := do
  let file := FilePath.mk path
  let fmt ← kind file
  let bytes := toJson (← file.metadata).byteSize.toNat
  let info := fun format => Json.mkObj [("file", .str path), ("bytes", bytes), ("format", .str format)]
  match fmt with
  | "oq" =>
    let obj ← OQ.read r file
    let row := (object obj cmd).setObjVal! "file" (.str path)
    return (row.setObjVal! "bytes" bytes).setObjVal! "format" (.str OQ.schema)
  | "aq" =>
    let archive ← AQ.readArchive r path
    let mut rows := #[]
    for (key, _) in archive.index do rows := rows.push (object (← archive.readObject r key) cmd)
    let doc := info AQ.schema
    if cmd == "qnm" then return doc.setObjVal! "symbols" (.arr (rows.flatMap (array · "symbols")))
    let size := rows.foldl (fun n row => n + number row "generatedCBytes") 0
    return (doc.setObjVal! "members" (.arr rows)).setObjVal! "generatedCBytes" (toJson size)
  | "ir" =>
    require (cmd != "qnm") "qnm requires .oq, .aq or an indexed executable. Use qobjdump for saved IR."
    let ir ← checked r file
    let doc := (info (string ir "format")).setObjVal! "staticInstructions" (toJson (staticSize ir))
    return if cmd == "qobjdump" then doc.setObjVal! "ir" ir else doc
  | _ =>
    let doc ← Executable.readIndex r (← IO.FS.readBinFile file)
    let row := (info Executable.schema).setObjVal! "staticInstructions" (field doc "staticInstructions")
    if cmd == "qnm" then
      return row.setObjVal! "symbols" (.arr #[Json.mkObj [("kind", .str "entry"), ("name", field doc "entry")]])
    return if cmd == "qobjdump" then row.setObjVal! "index" doc else row

private def strip (r : Runtime) (file output : String) : IO Unit := do
  let fmt ← kind file
  for src in [file, Companion.sidecar file] do
    for dst in [output, Companion.sidecar output] do
      require (!(← aliases src dst)) "qstrip requires a separate output. Keep the input and its debug information."
  let dest := FilePath.mk output
  let previous := (← dest.symlinkMetadata.toBaseIO).toOption
  require (output != "-" && !previous.any (·.type != .file)) s!"expected a regular output file: {output}"
  if fmt != "executable" then
    let ext := (FilePath.mk file).extension
    require (ext == dest.extension) s!"keep the .{ext.getD ""} suffix on the output copy"
  else require (!(["llq", "llc", "lean", "olean", "oq", "aq"] ++ formats).contains
        ((dest.extension.getD "").toLower)) "expected an executable output name"
  Companion.check r output
  ensureParent dest
  adjacentTemp dest fun tmp => do
    let staged := tmp / baseName file
    match fmt with
    | "oq" => IO.FS.writeBinFile staged (← OQ.read r file).core
    | "aq" =>
      let archive ← AQ.readArchive r file
      let mut members : AQ.Members := {}
      for (key, _) in archive.index do members := members.insert key (← archive.readObject r key).core
      IO.FS.writeBinFile staged (← AQ.write r members)
    | _ =>
      let data ← IO.FS.readBinFile file
      IO.FS.writeBinFile staged data
      if fmt == "ir" then discard <| checked r staged
      else
        discard <| Executable.readIndex r data
        let args := if System.Platform.isOSX then #["-f", "%Lp"] else #["-c", "%a"]
        let mode ← checkedOutput {cmd := "/usr/bin/stat", args := args.push (← IO.FS.realPath file).toString,
                                  inheritEnv := false}
        let perm := (mode.trimAscii.takeEnd 3).copy
        require (!perm.isEmpty && perm.toList.all (fun c => '0' <= c && c <= '7')) "invalid executable permissions"
        discard <| checkedOutput {cmd := "/bin/chmod", args := #[perm, staged.toString], inheritEnv := false}
    Companion.publish r staged output

private def valText (j : Json) := j.getStr?.toOption.getD j.compress
private def join (xs : Array String) := String.intercalate ", " xs.toList
private def pad (n : Nat) (s : String) := String.ofList (List.replicate (n-s.length) ' ') ++ s
private def bitValue (j : Json) :=
  match j.compress with
  | "-1" => "false"
  | "-2" => "true"
  | slot => "m" ++ slot

private def operand (v : Json) :=
  if let .ok ref := v.getObjValAs? String "ref" then "%" ++ ref
  else if let .ok n := v.getObjVal? "nat" then valText n
  else (field v "bool").compress

private def operation (op : Json) : String := Id.run do
  let mut name := string op "name" (string op "op")
  let mut dest := ""
  if let .ok out := op.getObjValAs? String "out" then dest := "%" ++ out ++ " = "
  else if name == "measure" then dest := bitValue (field op "slot") ++ " = "
  if let .ok args := op.getObjValAs? (Array Json) "args" then
    return dest ++ name ++ " " ++ join (args.map operand)
  let wires := if let .ok w := op.getObjVal? "wire" then #[w] else array op "wires"
  let angles := array op "angles"
  if !angles.isEmpty then name := name ++ "(" ++ join (angles.map valText) ++ ")"
  return dest ++ name ++ " " ++ join (wires.map fun w => "q[" ++ valText w ++ "]")

private def edge (e : Json) :=
  s!"block {number e "target"}(" ++ join ((array e "args").map operand) ++ ")"

private def terminator (block : Json) : String := Id.run do
  if let .ok t := block.getObjVal? "term" then
    match string t "op" with
    | "jump" => return "jump " ++ edge (field t "edge")
    | "br" => return "br " ++ operand (field t "cond") ++ " one " ++ edge (field t "one") ++
        " zero " ++ edge (field t "zero")
    | "fail" => return "fail " ++ (field t "message").compress
    | _ => return "return [" ++ join ((array t "bits").map operand) ++ "]"
  match (field block "test").compress with
  | "-1" => return "return [" ++ join ((array block "output").map bitValue) ++ "]"
  | "-2" => return s!"jump block {number block "one"}"
  | test => return s!"br m{test} one block {number block "one"} zero block {number block "zero"}"

private def listing (ir : Json) : IO Unit := do
  let blocks := array ir "blocks"
  IO.println s!"  entry block {number ir "entry" (blocks.size-1)}, qubits {number ir "qubits"}"
  for key in ["inputs", "params", "registers", "coefficients"] do
    let value := field ir key
    if !["null", "[]", "{}", "0"].contains value.compress then IO.println s!"  {key} {value.compress}"
  for block in blocks, i in [:blocks.size] do
    let args := join ((array block "params").map fun p => "%" ++ string p "name" ++ " : " ++ string p "type")
    IO.println (s!"  block {number block "id" i}" ++ if args.isEmpty then "" else "(" ++ args ++ ")")
    let ops := array block "ops"
    for op in ops, j in [:ops.size] do IO.println s!"    {pad 4 (toString j)}  {operation op}"
    IO.println s!"    {pad 4 (toString ops.size)}  {terminator block}"

private def moduleLabel (j : Json) :=
  String.intercalate "." ((array j "module").toList.map valText)

private def describe (doc : Json) (cmd : String) : IO Unit := do
  let path := string doc "file"
  let members := array doc "members"
  if cmd == "qsize" then
    for row in #[doc] ++ members, i in [:members.size+1] do
      let label := if i == 0 then path else "  " ++ moduleLabel row
      let column := fun k => pad 12 (((row.getObjVal? k).toOption.map valText).getD "-")
      IO.println s!"{column "bytes"} {column "generatedCBytes"} {column "staticInstructions"}  {label}"
    return
  IO.println (path ++ "  " ++ string doc "format")
  if cmd == "qnm" then
    for sym in array doc "symbols" do
      let tag := match string sym "kind" with
        | "definition" => "D" | "control" => "C" | "entry" => "E" | "reference" => "U" | _ => "H"
      let mut text := s!"  {tag} {string sym "name"}"
      if let .ok ty := sym.getObjValAs? String "type" then text := text ++ " : " ++ ty
      let mod := moduleLabel sym
      if !mod.isEmpty then text := text ++ "  [" ++ mod ++ "]"
      if let .ok caller := sym.getObjValAs? String "caller" then text := text ++ "  used by " ++ caller
      IO.println text
  else if let .ok ir := doc.getObjVal? "ir" then listing ir
  else
    let rows := if (doc.getObjVal? "members").isOk then members else #[doc]
    for row in rows do IO.println (prettyJson (field row "index"))

private def atFile {α} (d : Diagnostics) (path : String) (act : IO α) : IO α := do
  d.input.set path
  try act catch e =>
    if e.toString.startsWith (path ++ ":") || e.toString.startsWith (path ++ "!") then throw e
    fail s!"{path}: {e}"

def run (r : Runtime) (d : Diagnostics) (a : Arguments) : IO UInt32 := do
  let cmd := a.command
  if cmd == "qstrip" then
    checkOption (a.has "-o" && a.files.size == 1) "qstrip requires one INPUT and -o OUTPUT"
    for (k, _) in a.options do checkOption (["-g", "-o"].contains k) s!"unrecognized arguments: {k}"
    atFile d a.input (strip r a.input a.output)
    return 0
  checkOption (!a.files.isEmpty) "expected at least one FILE"
  for (k, _) in a.options do checkOption (k == "--json") s!"unrecognized arguments: {k}"
  let docs ← a.files.mapM fun path => atFile d path (inspect r path cmd)
  if a.has "--json" then
    IO.println (prettyJson (Json.mkObj [("schema", .str s!"llvqm.{cmd}/1"), ("files", .arr docs)]))
  else
    if cmd == "qsize" then IO.println "       bytes  generated C static insns  file"
    for doc in docs do describe doc cmd
  return 0

end LLVQM.CLI.Binutils
