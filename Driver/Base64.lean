import Driver.Runtime

/-! RFC 4648 encoding for binary checkpoints. Require padding exactly at
the end and reject nonzero unused bits in the final group. -/
namespace LLVQM.CLI.Base64

private def alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8

def encode (input : ByteArray) : String := Id.run do
  let mut output := ByteArray.emptyWithCapacity ((input.size+2)/3*4)
  for i in [:input.size:3] do
    let a := input[i]!.toNat
    let b := if i+1 < input.size then input[i+1]!.toNat else 0
    let c := if i+2 < input.size then input[i+2]!.toNat else 0
    output := output.push alphabet[a/4]!
    output := output.push alphabet[(a%4)*16+b/16]!
    output := output.push (if i+1 < input.size then alphabet[(b%16)*4+c/64]! else 61)
    output := output.push (if i+2 < input.size then alphabet[c%64]! else 61)
  return String.fromUTF8! output

private def lookup : Array Nat := Id.run do
  let mut table := Array.replicate 256 64
  for b in alphabet.data, i in [:64] do table := table.set! b.toNat i
  return table

def decode (text : String) (reason := "invalid base64 encoding") : IO ByteArray := do
  let bytes := text.toUTF8
  require (bytes.size % 4 == 0) reason
  let mut data := ByteArray.emptyWithCapacity (bytes.size/4*3)
  for i in [:bytes.size:4] do
    let a := lookup[bytes[i]!.toNat]!
    let b := lookup[bytes[i+1]!.toNat]!
    let c := lookup[bytes[i+2]!.toNat]!
    let d := lookup[bytes[i+3]!.toNat]!
    require (a < 64 && b < 64) reason
    data := data.push (4*a+b/16).toUInt8
    if c == 64 then
      require (bytes[i+2]! == 61 && bytes[i+3]! == 61 && i+4 == bytes.size && b%16 == 0) reason
      break
    data := data.push (16*b+c/4).toUInt8
    if d == 64 then
      require (bytes[i+3]! == 61 && i+4 == bytes.size && c%4 == 0) reason
      break
    data := data.push (64*c+d).toUInt8
  return data

end LLVQM.CLI.Base64
