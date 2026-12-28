import Driver.OpenQasm

/-! QPY circuit data, with bounded readers for nested payloads. The wire
format uses network byte order except for instruction parameters through
version 17. The writer uses version 13 for compatibility with Qiskit 2.x. -/
namespace LLVQM.CLI.Qpy
open Lean

def classes := [
  ("id","IGate"),("x","XGate"),("y","YGate"),("z","ZGate"),("h","HGate"),("s","SGate"),
  ("sdg","SdgGate"),("t","TGate"),("tdg","TdgGate"),("sx","SXGate"),("rx","RXGate"),
  ("ry","RYGate"),("rz","RZGate"),("p","PhaseGate"),("U","UGate"),("u3","U3Gate"),("u2","U2Gate"),
  ("u1","U1Gate"),("gphase","GlobalPhaseGate"),("cx","CXGate"),("cy","CYGate"),("cz","CZGate"),
  ("ch","CHGate"),("swap","SwapGate"),("crx","CRXGate"),("cry","CRYGate"),("crz","CRZGate"),
  ("cp","CPhaseGate"),("cu","CUGate"),("ccx","CCXGate"),("cswap","CSwapGate"),
  ("measure","Measure"),("barrier","Barrier"),("reset","Reset")]

def controls (name : String) : Nat :=
  if ["ccx"].contains name then 2 else if name.startsWith "c" then 1 else 0

def binaryOps : List (String × Nat) :=
  [("&&",4),("||",5),("==",6),("!=",7),("<",8),("+",14),("-",15),("*",16)]

structure Cursor where
  data : ByteArray
  pos : IO.Ref Nat
  stop : Nat
  ver : Nat

def Cursor.openBytes (data : ByteArray) : IO Cursor := do
  return {data, pos := ← IO.mkRef 0, stop := data.size, ver := 0}

def Cursor.reserve (c : Cursor) (n : Nat) : IO Nat := do
  let start ← c.pos.get
  require (start+n <= c.stop) "truncated QPY data"
  c.pos.set (start+n)
  return start

def Cursor.done (c : Cursor) : IO Unit := do
  require ((← c.pos.get) == c.stop) "trailing QPY data"

def Cursor.child (c : Cursor) (n : Nat) : IO Cursor := do
  let start ← c.reserve n
  return {c with pos := ← IO.mkRef start, stop := start+n}

def Cursor.read (c : Cursor) (n : Nat) : IO ByteArray := do
  let start ← c.reserve n
  return c.data.extract start (start+n)

def Cursor.str (c : Cursor) (n : Nat) : IO String := do
  let some s := String.fromUTF8? (← c.read n) | fail "invalid QPY text"
  return s

def Cursor.num (c : Cursor) (n : Nat) (little := false) : IO Nat := do
  let start ← c.reserve n
  let mut v := 0
  for i in [:n] do
    let pos := if little then start+n-i-1 else start+i
    v := v*256 + c.data[pos]!.toNat
  return v

def Cursor.tag (c : Cursor) : IO Char := do return Char.ofNat (← c.num 1)

def Cursor.float (c : Cursor) (little := false) : IO Float := do
  let x := Float.ofBits (← c.num 8 little).toUInt64
  require x.isFinite "nonfinite QPY angle"
  return x

def Cursor.keyValue (c : Cursor) : IO (Char × Cursor) := do
  let tag ← c.tag
  return (tag, ← c.child (← c.num 8))

def Cursor.width (c : Cursor) : IO Nat := do
  let k ← c.tag
  if k == 'b' then return 0
  require (k == 'u') "unsupported QPY classical type"
  let n ← c.num 4
  require (1 <= n && n <= 64) "expected 1 to 64 input bits"
  return n

def file (bytes : ByteArray) : IO Cursor := do
  let c ← Cursor.openBytes bytes
  require ((← c.str 6) == "QISKIT") "invalid QPY header"
  let ver ← c.num 1
  require (ver >= 1 && ver <= 18) "invalid or unsupported QPY header"
  discard <| c.reserve 3
  require ((← c.num 8) == 1) "expected one bound QPY circuit"
  if ver >= 10 then discard <| c.reserve 1
  if ver >= 5 then require ((← c.tag) == 'q') "expected a QPY circuit"
  if ver >= 16 then
    let offset ← c.num 8
    require (offset >= (← c.pos.get) && offset <= bytes.size) "invalid QPY circuit table"
    c.pos.set offset
  return {c with ver}

def byte (n : Nat) : ByteArray := ByteArray.empty.push n.toUInt8
def pack (width value : Nat) (little := false) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [:width] do
    let bit := 8*(if little then i else width-i-1)
    b := b.push (value >>> bit).toUInt8
  return b

def typed (tag : String) (data : ByteArray) := tag.toUTF8 ++ pack 8 data.size ++ data
def typeBytes (bits : Nat) := if bits == 0 then "b".toUTF8 else "u".toUTF8 ++ pack 4 bits

def packFile (data : ByteArray) : ByteArray :=
  "QISKIT".toUTF8 ++ byte 13 ++ byte 2 ++ byte 0 ++ byte 0 ++ pack 8 1 ++ "pq".toUTF8 ++ data

def readBytes (path : String) (control : Bool) : IO ByteArray := do
  let maxSize := if control then 16*1024*1024 else 256*1024*1024
  let msg := s!"QPY input exceeds {maxSize / 1024 / 1024} MiB"
  if path != "-" then
    require ((← (System.FilePath.mk path).metadata).byteSize.toNat <= maxSize) msg
    return ← IO.FS.readBinFile path
  let input ← IO.getStdin
  let mut data := ByteArray.empty
  repeat
    let chunk ← input.read 65536
    if chunk.isEmpty then break
    require (data.size+chunk.size <= maxSize) msg
    data := data ++ chunk
  return data

end LLVQM.CLI.Qpy
