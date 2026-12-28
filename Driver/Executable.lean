import Driver.Manifest

/-! Read the named LLVQM section of a 64-bit Mach-O or ELF executable.
The candidate image is never loaded or run by the inspection tools. -/
namespace LLVQM.CLI
open Lean System

def staticSize (ir : Json) : Nat :=
  (array ir "blocks").foldl (fun n block => n + 1 + (array block "ops").size) 0

namespace Executable

def schema := "llvqm.executable/1"
def magic := ByteArray.mk #[0, 255] ++ "LLVQM.exe/1\r\n\x1a\n".toUTF8
def mac := ByteArray.mk #[207, 250, 237, 254]
def elf := ByteArray.mk #[127, 69, 76, 70]

def declaration (r : Runtime) (doc : Json) : IO String := do
  let data := doc.compress.toUTF8
  let blob := magic ++ encodeNat data.size 4 ++ (← unhex (← r.sha data)) ++ data
  let mut rows := #[]
  for i in [:blob.size:32] do
    rows := rows.push (String.intercalate "," ((blob.extract i (i+32)).toList.map toString))
  return "\n#if defined(__APPLE__)\n__attribute__((used, section(\"__TEXT,__llvqm\")))\n" ++
    "#else\n__attribute__((used, retain, section(\".llvqm\")))\n#endif\n" ++
    "static const unsigned char llvqm_executable_index[] = {\n" ++
    String.intercalate ",\n" rows.toList ++ "\n};\n"

abbrev Sections := Array (Nat × Nat)

private def machO (data : ByteArray) : IO (Json × Sections) := do
  let n := decodeNat data 16 4
  let size := decodeNat data 20 4
  require (decodeNat data 12 4 == 2 && 32+size <= data.size) "invalid Mach-O executable"
  let mut pos := 32
  let mut version := none
  let mut sections := #[]
  for _ in [:n] do
    require (pos+8 <= 32+size) "truncated Mach-O load commands"
    let cmd := decodeNat data pos 4
    let length := decodeNat data (pos+4) 4
    require (length >= 8 && pos+length <= 32+size) "invalid Mach-O load command size"
    if cmd == 0x32 && length >= 24 then
      require (decodeNat data (pos+8) 4 == 1) "expected a macOS target"
      version := some (decodeNat data (pos+12) 4)
    else if cmd == 0x24 && length >= 16 then version := some (decodeNat data (pos+8) 4)
    else if cmd == 0x19 && length >= 72 then
      let count := decodeNat data (pos+64) 4
      require (72+80*count <= length) "invalid Mach-O section count"
      for i in [:count] do
        let row := pos+72+80*i
        if data.extract row (row+8) == "__llvqm\u0000".toUTF8 &&
            data.extract (row+16) (row+23) == "__TEXT\u0000".toUTF8 then
          sections := sections.push (decodeNat data (row+48) 4, decodeNat data (row+40) 8)
    pos := pos + length
  let some ver := version | fail "missing Mach-O deployment target"
  let cpu := match decodeNat data 4 4 with
    | 0x100000c => "arm64"
    | 0x1000007 => "x86_64"
    | _ => ""
  let minimum := s!"{ver >>> 16}.{(ver >>> 8) &&& 255}"
  return (Json.mkObj [("os", .str "macos"), ("cpu", .str cpu), ("minimum", .str minimum)], sections)

private def elf64 (data : ByteArray) : IO (Json × Sections) := do
  let table := decodeNat data 40 8
  let stride := decodeNat data 58 2
  let count := decodeNat data 60 2
  let names := decodeNat data 62 2
  require ([2, 3].contains (decodeNat data 16 2) && stride >= 64 && names > 0 && names < count &&
           table + stride*count <= data.size) "invalid ELF executable or section table"
  let strings := table + stride*names
  let start := decodeNat data (strings+24) 8
  let length := decodeNat data (strings+32) 8
  require (start+length <= data.size) "truncated ELF section names"
  let mut sections := #[]
  for i in [:count] do
    let row := table+stride*i
    let offset := decodeNat data row 4
    if offset+7 <= length && data.extract (start+offset) (start+offset+7) == ".llvqm\u0000".toUTF8 then
      let flags := decodeNat data (row+8) 8
      require (decodeNat data (row+4) 4 == 1 && flags &&& 3 == 2) "expected a read-only ELF index"
      sections := sections.push (decodeNat data (row+24) 8, decodeNat data (row+32) 8)
  let cpu := match decodeNat data 18 2 with
    | 62 => "x86_64"
    | 183 => "arm64"
    | _ => ""
  return (Json.mkObj [("os", .str "linux"), ("cpu", .str cpu), ("minimum", .null)], sections)

def levels := ["-O0", "-O1", "-O2", "-O3", "-Og", "-Os", "-Oz"]

def validate (doc target : Json) : IO Unit := do
  let abi := field doc "abi"
  let settings := field doc "optimization"
  require (string doc "schema" == schema && ABI.fields doc ["entry"] && number doc "staticInstructions" > 0 &&
           ABI.isArray (field doc "hosts") && abi.getObj?.isOk && settings.getObj?.isOk)
    "invalid LLVQM executable index"
  require (!(string target "cpu").isEmpty && field doc "target" == target)
    s!"executable target mismatch: {target.compress}, expected {(field doc "target").compress}"
  let runtime := string abi "runtime"
  let hosts := array doc "hosts"
  require (ABI.fields abi ["schema", "llvqm"] &&
           ((runtime == "qir/1" && hosts.isEmpty) || (runtime == "control/2" && ABI.fields abi ["lean"])))
    "invalid executable ABI"
  let flags := (settings.getObjVal? "overrides").toOption.getD (Json.mkObj [])
  let settingsError := "invalid executable optimization settings"
  let .ok overrides := flags.getObj? | fail settingsError
  require (ABI.fields settings ["tune"] && ["lto", "hostLto"].all (fun k => (field settings k).getBool?.isOk)
           && overrides.toList.all (fun (k, v) => !k.isEmpty && v.getBool?.isOk)) settingsError
  if field settings "level" == .null then
    require (ABI.texts (field settings "passes") && overrides.isEmpty) "invalid executable pass list"
  else require (levels.contains (string settings "level") && !(settings.getObjVal? "passes").isOk)
         "invalid executable optimization level"
  let mut seen : Std.HashSet String := {}
  for host in hosts do
    let out := string host "out"
    require (ABI.fields host ["name", "out"] && !seen.contains out && ABI.moduleParts (field host "module"))
      "invalid executable host reference"
    seen := seen.insert out

def readIndex (r : Runtime) (data : ByteArray) : IO Json := do
  let (target, sections) ←
    if data.size >= 32 && data.extract 0 4 == mac then machO data
    else if data.size >= 64 && data.extract 0 6 == elf ++ ByteArray.mk #[2,1] then elf64 data
    else fail "expected a Mach-O or ELF executable"
  let #[(start, size)] := sections | fail "missing or duplicate LLVQM executable index section"
  let pos := start+magic.size
  let last := start+size
  require (last <= data.size && pos+36 <= last && data.extract start pos == magic)
    "invalid or truncated LLVQM executable index"
  let raw := data.extract (pos+36) last
  let hash := hexString (data.extract (pos+4) (pos+36))
  require (decodeNat data pos 4 == raw.size && (← r.sha raw) == hash) "LLVQM executable index checksum mismatch"
  let doc ← ABI.parseStrict (← utf8 raw)
  validate doc target
  return doc

end Executable
end LLVQM.CLI
