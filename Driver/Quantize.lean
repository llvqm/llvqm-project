import Driver.FloatText

/-! Enclose each rational combination of 1 and π before rounding a
device angle. Emit a decimal upper bound on absolute error, rounded up
at twelve significant digits. -/
namespace LLVQM.CLI.Device
open Lean

def coefficients (text : String) : IO (Rat × Rat) := do
  for term in text.splitOn "+" do
    let parts := ((term.dropPrefix "-").copy.replace "*pi" "").splitOn "/"
    require (parts.all (·.length <= 4096)) "exact circuit angle exceeds the reader limit of 4096 digits per integer"
  let some pieces := IR.angle? [] text | fail s!"expected a closed rational target angle, found '{text}'"
  IO.ofExcept (IR.coefficients [] pieces)

private def arctan (scale base : Nat) : Int × Int := Id.run do
  let mut power := base
  let mut low : Int := 0
  let mut high : Int := 0
  let mut i := 0
  repeat
    let den := (2*i+1)*power
    let lower := scale / den
    let upper := lower + if scale % den == 0 then 0 else 1
    if i % 2 == 1 then
      low := low-upper
      high := high-lower
    else
      low := low+lower
      high := high+upper
    if lower == 0 then break
    power := power*base*base
    i := i+1
  return (low,high)

private def piBounds (bits : Nat) : Rat × Rat :=
  let scale := 2^bits
  let (a,b) := arctan scale 5
  let (c,d) := arctan scale 239
  (((16*a-4*d : Int) : Rat) / scale, ((16*b-4*c : Int) : Rat) / scale)

private def pi128 := piBounds 128

def upperText (error : Rat) : String := Id.run do
  if error == 0 then return "0"
  let mut exp := (Int.ofNat (toString error.num.natAbs).length) - Int.ofNat (toString error.den).length
  if error < (10:Rat)^exp then exp := exp-1
  let scaled := error * (10:Rat)^(11-exp)
  let mut digits := toString ((scaled.num.natAbs + scaled.den - 1) / scaled.den)
  if digits.length > 12 then
    digits := (digits.take 12).copy
    exp := exp+1
  if scaled.den == 1 then
    while digits.endsWith "0" && Int.ofNat digits.length > exp+1 do digits := (digits.dropEnd 1).copy
  if exp < -6 || exp > 11 then
    let mantissa := if digits.length > 1 then (digits.take 1).copy ++ "." ++ (digits.drop 1).copy else digits
    return mantissa ++ "E" ++ (if exp >= 0 then "+" else "") ++ toString exp
  if exp < 0 then return "0." ++ zeroDigits (exp.natAbs-1) ++ digits
  let left := exp.toNat+1
  if left >= digits.length then return digits ++ zeroDigits (left-digits.length)
  return (digits.take left).copy ++ "." ++ (digits.drop left).copy

def quantize (text unit : String) (periodic := false) : IO (Float × Json) := do
  require (["radian","turn"].contains unit) "unknown external angle precision or unit"
  require (!periodic || unit == "turn") "one-turn reduction requires a periodic native axis"
  let (rad,k) ← coefficients text
  for precision in [128,256,512,1024,2048,4096,8192] do
    let (a,b) := if precision == 128 then pi128 else piBounds precision
    let value := fun p => if unit == "radian" then rad + k*p else rad/(2*p) + k/2
    let mut lo := min (value a) (value b)
    let mut hi := max (value a) (value b)
    if periodic then
      if lo.floor != hi.floor then continue
      lo := lo - lo.floor
      hi := hi - hi.floor
    let x := IR.binary64 lo
    if !x.isFinite || x.toBits != (IR.binary64 hi).toBits then continue
    let exact := IR.dyadic x
    let err := max (exact-lo).abs (exact-hi).abs
    return (x, Json.mkObj [("exactRadians",.str text),("value",← floatJson x),("unit",.str unit),
      ("precision",.str "binary64"),("periodic",toJson periodic),("absoluteErrorUpperBound",.str (upperText err))])
  fail s!"cannot establish binary64 rounding in {unit} for '{text}'"

end LLVQM.CLI.Device
