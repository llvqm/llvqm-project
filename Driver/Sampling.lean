import Driver.Source
import Driver.FloatText
import LLVQM.Simulator

namespace LLVQM.CLI
open Lean

/-! Version 1 compatibility. Keep the integer-seeded MT19937 sequence and
the 27+26-bit draw used by the original simulator. Version 2 uses the
existing shot-indexed generator in LLVQM.Control. -/
structure LegacyRng where
  state : Array UInt32
  cursor : Nat := 624
  deriving Inhabited

namespace LegacyRng

def init (seed : Nat) : LegacyRng := Id.run do
  let mut key : Array UInt32 := #[seed.toUInt32]
  let mut rest := seed >>> 32
  while rest > 0 do
    key := key.push rest.toUInt32
    rest := rest >>> 32
  let mut xs : Array UInt32 := #[19650218]
  for i in [1:624] do
    let prev := xs[i-1]!
    xs := xs.push ((1812433253 : UInt32) * (prev ^^^ (prev >>> 30)) + i.toUInt32)
  let mut i := 1
  for k in [:max 624 key.size] do
    let j := k % key.size
    let prev := xs[i-1]!
    let next := (xs[i]! ^^^ ((prev ^^^ (prev >>> 30)) * 1664525)) + key[j]! + j.toUInt32
    xs := xs.set! i next
    i := i + 1
    if i == 624 then
      xs := xs.set! 0 xs[623]!
      i := 1
  for _ in [:623] do
    let prev := xs[i-1]!
    xs := xs.set! i ((xs[i]! ^^^ ((prev ^^^ (prev >>> 30)) * 1566083941)) - i.toUInt32)
    i := i + 1
    if i == 624 then
      xs := xs.set! 0 xs[623]!
      i := 1
  return {state := xs.set! 0 0x80000000}

private def twist (xs : Array UInt32) : Array UInt32 := Id.run do
  let mut xs := xs
  for i in [:624] do
    let y := (xs[i]! &&& 0x80000000) ||| (xs[(i+1)%624]! &&& 0x7fffffff)
    let next := xs[(i+397)%624]! ^^^ (y >>> 1) ^^^ (if y &&& 1 == 1 then 0x9908b0df else 0)
    xs := xs.set! i next
  return xs

def word (g : LegacyRng) : UInt32 × LegacyRng := Id.run do
  let g := if g.cursor >= 624 then {state := twist g.state, cursor := 0} else g
  let x := g.state[g.cursor]!
  let x := x ^^^ (x >>> 11)
  let x := x ^^^ ((x <<< 7) &&& 0x9d2c5680)
  let x := x ^^^ ((x <<< 15) &&& 0xefc60000)
  return (x ^^^ (x >>> 18), {g with cursor := g.cursor+1})

def row (n : Nat) (g : LegacyRng) : Array Float × LegacyRng := Id.run do
  let mut g := g
  let mut xs := Array.emptyWithCapacity (α := Float) n
  for _ in [:n] do
    let (a, next) := g.word
    let (b, after) := next.word
    let mantissa := (a >>> 5).toUInt64 * (67108864 : UInt64) + (b >>> 6).toUInt64
    xs := xs.push (mantissa.toFloat / 9007199254740992.0)
    g := after
  return (xs, g)
end LegacyRng

def seedFor (a : Arguments) : IO Nat := do
  if a.has "--seed" then return ← a.natural "--seed"
  if a.has "--samples" then return 0
  return (← IO.getRandomBytes 8).data.foldl (fun v n => v*256+n.toNat) 0

def drawCount (ir : Json) : Nat :=
  (array ir "blocks").foldl (fun n b =>
    n + ((array b "ops").filter (fun op => ["measure", "reset"].contains (string op "name"))).size) 0

def slots (ir : Json) : Nat :=
  (array ir "blocks").foldl (fun n b =>
    (array b "ops").foldl (fun m op =>
      if string op "name" == "measure" then max m (number op "slot" + 1) else m) n) 0

def samples (text : String) : IO (Array Float) := do
  if text.isEmpty then return #[]
  let decoder := Number.exactLiteral <* Std.Internal.Parsec.eof
  let mut row := #[]
  for raw in text.splitOn "," do
    let .ok (q, _) := decoder.run raw.trimAscii.copy | usage "expected comma-separated draws in [0,1)"
    let x := IR.binary64 q
    checkOption (0 <= x && x < 1) "samples must be in [0,1)"
    row := row.push x
  return row

def sampleFile (path : String) (ir : Json) : IO (Array (Array Float)) := do
  let words := fun (s : String) => (s.splitToList Char.isWhitespace).filter (!·.isEmpty)
  IO.FS.withFile path .read fun h => do
    let [q, r, ns] := words (← h.getLine) | fail "expected header: qubits result-slots shot-count"
    let count := ns.toNat?.getD 0
    require (q.toNat? == some (number ir "qubits") && r.toNat? == some (slots ir) && count > 0)
      s!"sample header does not match the input circuit, expected {number ir "qubits"} {slots ir} SHOTS with SHOTS positive"
    let mut out := #[]
    for i in [:count] do
      let parts := words (← h.getLine)
      require (parts.head?.bind String.toNat? == some (parts.length-1)) s!"sample row {i+1} has an invalid draw count"
      out := out.push (← samples (String.intercalate "," (parts.drop 1)))
    require (← h.readToEnd).trimAscii.isEmpty "extra sample rows"
    return out

def bitstring (result : Json) : String :=
  String.ofList ((array result "bits").toList.map fun v => if v == .bool true then '1' else '0')

structure Results where
  lines : Array String := #[]
  counts : Std.TreeMap String Nat := {}
  total : Nat := 0
  deriving Inhabited

def Results.record (s : Results) (a : Arguments) (row : Json) : Results :=
  if a.has "--counts" then
    let key := bitstring row
    {s with counts := s.counts.insert key (s.counts.getD key 0 + 1), total := s.total + 1}
  else
    let text := if a.has "--json" || (a.value "--trace-limit" "0").toNat?.getD 0 > 0 then row.compress else bitstring row
    {s with lines := s.lines.push text}

/-- A decimal frequency rounded to ten significant figures. -/
private def fraction (n total : Nat) : String := Id.run do
  if n == total then return "1"
  let mut power := 1
  let mut digits := 0
  while n * power < total do
    power := power * 10
    digits := digits + 1
  let scaled := n * power * 10^9
  let base := scaled / total
  let twice := 2 * (scaled % total)
  let rounded := base + (if twice > total || (twice == total && base % 2 == 1) then 1 else 0)
  if digits <= 4 then return toString (JsonNumber.mk rounded (digits+9))
  let exp := if digits < 10 then "0" ++ toString digits else toString digits
  return toString (JsonNumber.mk rounded 9) ++ "e-" ++ exp

def Results.publish (s : Results) (a : Arguments) : IO UInt32 := do
  let mut lines := s.lines
  if a.has "--counts" then
    if a.has "--json" then
      let rows ← s.counts.toList.mapM fun (key, count) => do
        let value ← floatJson (count.toUInt64.toFloat / s.total.toUInt64.toFloat)
        return Json.mkObj [("bits", .str key), ("count", toJson count), ("fraction", value)]
      lines := #[(toJson rows).compress]
    else
      lines := (s.counts.toList.map fun (key, count) =>
        s!"{key}\t{count}\t{fraction count s.total}").toArray
  writeText a.output (String.intercalate "\n" lines.toList ++ "\n")
  return 0

end LLVQM.CLI
