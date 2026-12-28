import Driver.Hash

namespace LLVQM.CLI

/-- Match the ASCII form of a JSON document when it is part of a
historical digest or an archive manifest. -/
def asciiJson (text : String) : String := Id.run do
  if text.length == text.utf8ByteSize && !text.contains '\x7f' then return text
  let escape := fun n => "\\u" ++ hexString (encodeNat n 2 false)
  let mut out := ""
  for c in text.toList do
    let n := c.toNat
    if n < 127 then out := out.push c
    else if n < 65536 then out := out ++ escape n
    else
      let d := n - 65536
      out := out ++ escape (0xd800 + d / 1024) ++ escape (0xdc00 + d % 1024)
  return out

namespace Zip

private def crcTable : Array UInt32 := Id.run do
  let mut table := #[]
  for i in [:256] do
    let mut n := i.toUInt32
    for _ in [:8] do
      n := if n &&& 1 == 1 then (n >>> 1) ^^^ 0xedb88320 else n >>> 1
    table := table.push n
  return table

def crc32 (bytes : ByteArray) : UInt32 :=
  (bytes.foldl (fun (n : UInt32) (b : UInt8) => (n >>> 8) ^^^ crcTable[((n ^^^ b.toUInt32) &&& 255).toNat]!)
   (0xffffffff : UInt32)) ^^^ 0xffffffff

structure Entry where
  offset : Nat
  method : Nat
  flags : Nat
  crc : Nat
  size : Nat
  compressed : Nat
  deriving Inhabited

structure File where
  bytes : ByteArray
  entries : Std.HashMap String Entry
  central : Nat
  deriving Inhabited

private def endRecord (bytes : ByteArray) : IO Nat := do
  require (bytes.size >= 22) "missing ZIP directory"
  let mut pos := bytes.size - 22
  repeat
    if bytes[pos]! == 0x50 && decodeNat bytes pos 4 == 0x06054b50 &&
        pos + 22 + decodeNat bytes (pos+20) 2 == bytes.size then return pos
    if pos == 0 || pos + 22 + 65535 <= bytes.size then break
    pos := pos - 1
  fail "missing ZIP directory"

def openBytes (bytes : ByteArray) : IO File := do
  let footer ← endRecord bytes
  let count := decodeNat bytes (footer+10) 2
  let central := decodeNat bytes (footer+16) 4
  require (decodeNat bytes (footer+4) 4 == 0 && decodeNat bytes (footer+8) 2 == count &&
           central + decodeNat bytes (footer+12) 4 == footer) "invalid or multi-volume ZIP directory"
  let mut entries : Std.HashMap String Entry := {}
  let mut pos := central
  for _ in [:count] do
    require (pos+46 <= footer && decodeNat bytes pos 4 == 0x02014b50) "bad ZIP directory entry"
    let get := fun offset size => decodeNat bytes (pos+offset) size
    let start := pos+46
    let stop := start + get 28 2
    let next := stop + get 30 2 + get 32 2
    require (next <= footer && get 34 2 == 0) "invalid ZIP entry size"
    let key ← utf8 (bytes.extract start stop)
    require (!entries.contains key && !key.contains '\u0000') "duplicate ZIP entries or invalid name"
    entries := entries.insert key {offset := get 42 4, method := get 10 2, flags := get 8 2, crc := get 16 4,
                                   size := get 24 4, compressed := get 20 4}
    pos := next
  require (pos == footer) "wrong ZIP directory length"
  return {bytes, entries, central}

def File.read (zip : File) (r : Runtime) (key : String) : IO ByteArray := do
  let some e := zip.entries[key]? | fail s!"missing ZIP member {key}"
  let pos := e.offset
  let bytes := zip.bytes
  let get := fun offset size => decodeNat bytes (pos+offset) size
  require (pos+30 <= zip.central && get 0 4 == 0x04034b50) "invalid ZIP member header"
  require (e.flags &&& 1 == 0 && get 6 2 == e.flags && get 8 2 == e.method) "unsupported ZIP member flags"
  let stop := pos+30+get 26 2
  let start := stop+get 28 2
  require (start + e.compressed <= zip.central && bytes.extract (pos+30) stop == key.toUTF8)
    "incorrect ZIP member or length"
  let raw := bytes.extract start (start+e.compressed)
  let data ← match e.method with
    | 0 => pure raw
    | 8 => do
      let some tool ← r.scanner true | fail "deflated ZIP members require the native inventory helper with zlib"
      binaryOutput {cmd := tool.toString, args := #["inflate", toString e.size], inheritEnv := false} raw
    | _ => fail s!"unsupported ZIP compression method {e.method}"
  require (data.size == e.size && (crc32 data).toNat == e.crc) "wrong ZIP member size or CRC-32"
  return data

/-- ZIP_STORED, fixed 1980-01-01 timestamp, Unix creator and mode 0600.
These fields match the original qar representation byte for byte. -/
def write (files : Array (String × ByteArray)) : IO ByteArray := do
  let u16 := fun n => encodeNat n 2
  let u32 := fun n => encodeNat n 4
  let mut body := ByteArray.empty
  let mut central := ByteArray.empty
  require (files.size < 65536) "too many ZIP members"
  for (name, data) in files do
    let raw := name.toUTF8
    require (raw.size < 65536 && data.size < 2^32 && body.size < 2^32) "ZIP member exceeds ZIP32 limit"
    let flags := if raw.size == name.length then 0 else 0x800
    let info := u16 20 ++ u16 flags ++ u16 0 ++ u16 0 ++ u16 33 ++ u32 (crc32 data).toNat ++
      u32 data.size ++ u32 data.size ++ u16 raw.size ++ u16 0
    central := central ++ u32 0x02014b50 ++ u16 0x0314 ++ info ++ zeros 6 ++ u32 0x01800000 ++ u32 body.size ++ raw
    body := body ++ u32 0x04034b50 ++ info ++ raw ++ data
  require (body.size < 2^32 && central.size < 2^32) "archive exceeds ZIP32 limit"
  let endDir := u32 0x06054b50 ++ zeros 4 ++ u16 files.size ++ u16 files.size ++
    u32 central.size ++ u32 body.size ++ u16 0
  return body ++ central ++ endDir

end Zip
end LLVQM.CLI
