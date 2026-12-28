import Driver.Circuit

/-! Native tool input and output use binary64. Decimal conversion here uses
round-to-nearest-even on the complete dyadic fraction, including subnormals. -/
namespace LLVQM.CLI
open Lean

def doubleValue (text : String) : IO Float := do
  let invalid := "invalid QIR double: " ++ text
  let mut x := 0.0
  if text.startsWith "0x" || text.startsWith "f0x" then
    let .ok value := (Number.llvmDouble <* Std.Internal.Parsec.eof).run text | fail invalid
    x := value
  else
    let raw := (text.dropPrefix "-").copy
    let .ok (q, _) := (Number.exactLiteral <* Std.Internal.Parsec.eof).run raw | fail invalid
    let value := IR.binary64 q
    x := if text.startsWith "-" then -value else value
  require x.isFinite "nonfinite QIR angle"
  return x

def zeroDigits (n : Nat) := String.ofList (List.replicate n '0')

private def exactDigits (x : Float) : String × String × Nat :=
  let bits := x.toBits.toNat
  let sign := if bits >= 2^63 then "-" else ""
  let exp := bits / 2^52 % 2048
  let sig := bits % 2^52 + if exp == 0 then 0 else 2^52
  let places := 1075 - max exp 1
  (sign, toString (sig * 5^places * 2^(exp-1075)), places)

def exactDouble (x : Float) : String := Id.run do
  let (sign, digits, places) := exactDigits x
  if x == 0 then return sign ++ "0"
  if places == 0 then return sign ++ digits
  let full := zeroDigits (places+1-digits.length) ++ digits
  let right := (full.takeEnd places).dropEndWhile (· == '0')
  return sign ++ (full.dropEnd places).copy ++ if right.isEmpty then "" else "." ++ right.copy

def scientific (x : Float) (precision := 17) : String := Id.run do
  let (sign, digits, places) := exactDigits x
  if x == 0 then return sign ++ "0." ++ zeroDigits precision ++ "e+00"
  let mut exp := Int.ofNat digits.length - Int.ofNat places - 1
  let take := precision+1
  let mut dec := digits ++ zeroDigits (take-digits.length)
  if digits.length > take then
    let scale := 10^(digits.length-take)
    let mantissa := digits.toNat?.get!
    let first := mantissa / scale
    let twice := 2*(mantissa % scale)
    let up := twice > scale || (twice == scale && first % 2 == 1)
    dec := toString (first + if up then 1 else 0)
    if dec.length > take then
      exp := exp+1
      dec := (dec.take take).copy
  let power := toString exp.natAbs
  let signExp := if exp < 0 then "-" else "+"
  return s!"{sign}{dec.take 1}.{dec.drop 1}e{signExp}{zeroDigits (2-power.length)}{power}"

/-- Return the shortest decimal that reads back to the same binary64.
Ordinary JSON float conversion via `toString` retains only six decimals. -/
def floatText (x : Float) : IO String := do
  require x.isFinite "nonfinite numeric value"
  if x == 0 then return if x.toBits == 0 then "0.0" else "-0.0"
  let sign := if x < 0 then "-" else ""
  let value := x.abs
  for i in [:17] do
    let [raw,power] := (scientific value i).splitOn "e" | fail "invalid decimal form"
    let digits := raw.replace "." ""
    let exponent := ((power.dropPrefix "+").copy.toInt?).get!
    let ratio : Rat := (digits.toNat?.get! : Rat) * (10 : Rat) ^ (exponent - Int.ofNat i)
    if IR.binary64 ratio != value then continue
    if exponent < -4 || exponent >= 16 then
      return sign ++ (raw.dropSuffix ".").copy ++ "e" ++ power
    if exponent < 0 then return sign ++ "0." ++ zeroDigits (exponent.natAbs-1) ++ digits
    let n := exponent.toNat+1
    if n >= digits.length then return sign ++ digits ++ zeroDigits (n-digits.length) ++ ".0"
    return sign ++ (digits.take n).copy ++ "." ++ (digits.drop n).copy
  fail "cannot represent binary64"

def floatJson (x : Float) : IO Json := do parse (← floatText x)

end LLVQM.CLI
