import Driver.Runtime

/-! Hash data through the platform SHA-256 library, including arbitrary binary
module data. The development checkout also works with the system openssl
command. Installed bundles always use their inventoried native helper. -/
namespace LLVQM.CLI
open Lean System

def Runtime.project (r : Runtime) : FilePath :=
  if r.bundle.isSome then r.root else r.root.parent.get!.parent.get!

def Runtime.inventory (r : Runtime) : FilePath :=
  r.root / "bin" / "llvqm-inventory"

def utf8 (bytes : ByteArray) (reason := "invalid UTF-8") : IO String := do
  let some text := String.fromUTF8? bytes | fail reason
  return text

/-- Drain both pipes while sending input. A large file list can exceed
the pipe capacity on both sides of the process. -/
def binaryOutput (proc : IO.Process.SpawnArgs) (input : ByteArray := .empty) : IO ByteArray := do
  let child ← IO.Process.spawn {proc with stdin := .piped, stdout := .piped, stderr := .piped}
  let out ← IO.asTask child.stdout.readBinToEnd Task.Priority.dedicated
  let err ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
  let (reader, result) ← do
    let (h, reader) ← child.takeStdin
    let result ← (do h.write input; h.flush).toBaseIO
    pure (reader, result)
  let code ← reader.wait
  let stderr ← IO.ofExcept err.get
  if code != 0 then
    fail (if stderr.isEmpty then s!"{proc.cmd} exited with status {code}" else stderr.trimAscii.copy)
  IO.ofExcept result
  IO.ofExcept out.get

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def hexString (bytes : ByteArray) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut out := ""
  for b in bytes.data do
    out := (out.push digits[b.toNat / 16]!).push digits[b.toNat % 16]!
  return out

def hexValue? (n : UInt8) : Option UInt8 :=
  if 48 <= n && n <= 57 then some (n - 48)
  else if 97 <= n && n <= 102 then some (n - 87)
  else none

def unhex (s : String) : IO ByteArray := do
  let bytes := s.toUTF8
  require (bytes.size % 2 == 0) "incomplete hex string"
  let mut ans := ByteArray.emptyWithCapacity (bytes.size / 2)
  for i in [:bytes.size:2] do
    let some a := hexValue? bytes[i]! | fail "invalid hex string"
    let some b := hexValue? bytes[i+1]! | fail "invalid hex string"
    ans := ans.push (16 * a + b)
  return ans

def isSha (text : String) : Bool :=
  text.utf8ByteSize == 64 && text.toUTF8.data.all (hexValue? · |>.isSome)

def isDigest (text : String) : Bool :=
  text.startsWith "sha256:" && isSha (text.drop 7).copy

def Runtime.sha (r : Runtime) (data : ByteArray) : IO String := do
  if r.bundle.isNone then
    let bytes ← binaryOutput {cmd := "/usr/bin/openssl", args := #["dgst", "-sha256", "-binary"],
                              inheritEnv := false} data
    require (bytes.size == 32) "invalid digest length"
    return hexString bytes
  let res ← binaryOutput {cmd := r.inventory.toString, args := #["sha256"], inheritEnv := false} data
  let sum := (← utf8 res).trimAscii.copy
  require (isSha sum) "invalid SHA-256 response"
  return sum

def Runtime.digest (r : Runtime) (data : ByteArray) : IO String := do
  return "sha256:" ++ (← r.sha data)

/-- Optional checkout acceleration. Do not require build outputs in a
read-only SDK. Skip compilation entirely for editor inspection. -/
def Runtime.scanner (r : Runtime) (write : Bool) : IO (Option FilePath) := do
  if r.bundle.isSome then return some r.inventory
  let path := r.root / "bin" / "llvqm-inventory-dev"
  let src := r.project / "native" / "inventory.c"
  try
    if ← path.pathExists then
      if (← path.metadata).modified >= (← src.metadata).modified then return some path
    if !write then return none
    adjacentTemp path fun work => do
      let args := #["-std=c11", "-O2", "-pthread", src.toString, "-o", (work / "inventory").toString, "-lz"]
      let args := if Platform.isOSX then args else args.push "-lcrypto"
      discard <| checkedOutput {cmd := "/usr/bin/cc", args}
      IO.FS.rename (work / "inventory") path
    return some path
  catch _ => return none

def scanFiles (scanner : FilePath) (files : Array FilePath) (action : String) : IO String := do
  let input := files.foldl (fun bytes path => (bytes ++ path.toString.toUTF8).push 0) ByteArray.empty
  let result ← binaryOutput {cmd := scanner.toString, args := #[action], inheritEnv := false} input
  return (← utf8 result).trimAscii.copy

def Runtime.hashFiles (r : Runtime) (paths : Array FilePath) (scanner : Option FilePath := none) :
    IO (Array String) := do
  if paths.isEmpty then return #[]
  if let some tool := scanner <|> (if r.bundle.isSome then some r.inventory else none) then
    let hashes := ((← scanFiles tool paths "files").splitOn "\n").toArray
    require (hashes.size == paths.size && hashes.all isSha) "invalid file hash response"
    return hashes
  let mut hashes := #[]
  for start in [:paths.size:128] do
    let part := paths.extract start (start+128)
    let files ← part.mapM IO.FS.realPath
    let args := #["dgst", "-sha256", "-binary"] ++ files.map (·.toString)
    let bytes ← binaryOutput {cmd := "/usr/bin/openssl", args, inheritEnv := false}
    require (bytes.size == 32 * files.size) "file count mismatch during hashing"
    for i in [:bytes.size:32] do hashes := hashes.push (hexString (bytes.extract i (i+32)))
  return hashes

def encodeNat (n size : Nat) (little := true) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity size
  for i in [:size] do
    let k := if little then i else size-i-1
    out := out.push (n >>> (8*k)).toUInt8
  return out

def decodeNat (bytes : ByteArray) (start size : Nat) (little := true) : Nat := Id.run do
  let mut n := 0
  for i in [:size] do
    let k := if little then size-i-1 else i
    n := n * 256 + bytes[start+k]!.toNat
  return n

abbrev Records := Std.TreeMap String String

def Runtime.inventoryDigest (r : Runtime) (records : Records) (tag := "llvqm.profile/1") : IO String := do
  let mut data := tag.toUTF8.push 0
  for (key, value) in records do
    let name := key.toUTF8
    require (value.utf8ByteSize == 64) s!"invalid file digest: {key}"
    data := data ++ encodeNat name.size 4 false ++ name ++ (← unhex value)
  r.digest data

end LLVQM.CLI
