import Driver.Circuit
import Driver.Sampling

/-! Lowered angles enter LLVM as binary64. Decimal conversion here uses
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

def outputWidth (ir : Json) := (array ir "registers").foldl (fun n row => n + number row "width") 0

namespace QIR

def qisPrefix := "__quantum__qis__"
def rt := "__quantum__rt__"

def qis (gate : String) : String :=
  let key := match gate with
    | "cx" => "cnot" | "sdg" => "s__adj" | "tdg" => "t__adj" | "measure" => "mz" | "U" => "u"
    | _ => gate
  qisPrefix ++ key ++ if key.endsWith "__adj" then "" else "__body"

def handle (n : Nat) : String :=
  if n == 0 then "ptr null" else s!"ptr inttoptr (i64 {n} to ptr)"

def checkCapacity (ir : Json) (limit : Nat) (backend := "qlink") : IO Unit := do
  let qubits := number ir "qubits"
  require (qubits <= min limit 24)
    s!"{backend} capacity exceeded: {qubits} qubits (--max-qubits {limit}, hard limit 24)"
  let count := slots ir
  require (count <= 1000000) s!"{backend} capacity exceeded: {count} result slots (limit 1000000)"

structure Writer where
  lines : Array String := #[]
  names : Std.HashSet String := {}
  declarations : Array String := #[]
  deriving Inhabited

def Writer.add (w : Writer) (line : String) : Writer := {w with lines := w.lines.push line}

def Writer.call (w : Writer) (key : String) (args : Array String) (dest := "") : Writer := Id.run do
  let result := if dest.isEmpty then "void" else "i1"
  let start := if dest.isEmpty then "" else dest ++ " = "
  let call := s!"  {start}call {result} @{key}({String.intercalate ", " args.toList})"
  let w := w.add call
  if w.names.contains key then return w
  let attr := if key == qis "measure" || key == qis "reset" then " #1" else ""
  let sig := String.intercalate ", " (args.toList.map fun s => (s.takeWhile (· != ' ')).copy)
  let decl := s!"declare {result} @{key}({sig}){attr}"
  return {w with names := w.names.insert key, declarations := w.declarations.push decl}

def isBase (ir : Json) : Bool := Id.run do
  let #[block] := array ir "blocks" | return false
  if !(array block "output").all (·.getNat?.isOk) then return false
  let mut seen := false
  for op in array block "ops" do
    let key := string op "name"
    if key == "reset" || (seen && key != "measure") then return false
    seen := seen || key == "measure"
  return true

def footer (ir : Json) (base : Bool) : Array String := Id.run do
  let profile := if base then "base" else "adaptive"
  let attrs := "attributes #0 = { \"entry_point\" \"qir_profiles\"=\"" ++ profile ++ "_profile\" " ++
    "\"output_labeling_schema\"=\"llvqm\" \"required_num_qubits\"=\"" ++ toString (number ir "qubits") ++
    "\" \"required_num_results\"=\"" ++ toString (slots ir) ++ "\" }"
  let flags := "!llvm.module.flags = !{!0, !1, !2, !3" ++ (if base then "" else ", !4, !5") ++ "}"
  let tail := #[attrs, "attributes #1 = { \"irreversible\" }", flags,
    "!0 = !{i32 1, !\"qir_major_version\", i32 2}",
    "!1 = !{i32 7, !\"qir_minor_version\", i32 0}",
    "!2 = !{i32 1, !\"dynamic_qubit_management\", i1 false}",
    "!3 = !{i32 1, !\"dynamic_result_management\", i1 false}"]
  if base then return tail
  return tail ++ #["!4 = !{i32 1, !\"backwards_branching\", i2 0}",
    "!5 = !{i32 1, !\"multiple_return_points\", i1 false}"]

def registers (ir : Json) : String :=
  let rows := (array ir "registers").toList.map fun row =>
    "{\"name\": " ++ (field row "name").compress ++ ", \"width\": " ++ (field row "width").compress ++ "}"
  asciiJson ("[" ++ String.intercalate ", " rows ++ "]")

def render (ir : Json) (symbol := "main") (initializeShot := true) (record := true) : IO String := do
  let blocks := array ir "blocks"
  require (legacyIR ir && !blocks.isEmpty) "expected a checked version 1 circuit"
  let count := outputWidth ir
  let base := isBase ir
  let mut w : Writer := {lines := #["; llvqm.registers " ++ registers ir]}
  for k in [:count+1] do
    let label := if k == 0 then "out" else "out" ++ toString (k-1)
    w := w.add s!"@{label} = internal constant [{label.length+1} x i8] c\"{label}\\00\""
  w := ((w.add "").add ("define i64 @" ++ symbol ++ "() #0 {")).add "entry:"
  if initializeShot then w := w.call (rt ++ "initialize") #["ptr null"]
  w := w.add s!"  br label %b{blocks.size-1}"
  for k in [:blocks.size] do
    let i := blocks.size-k-1
    let b := blocks[i]!
    w := w.add s!"b{i}:"
    let mut split := false
    for op in array b "ops" do
      let key := string op "name"
      let mut args := #[]
      for angle in strings op "angles" do args := args.push ("double " ++ scientific (← doubleValue angle))
      args := args ++ (nums op "wires").map handle
      let key := if key == "barrier" then s!"barrier_{args.size}" else key
      if key == "measure" then
        if base && !split then
          w := (w.add "  br label %measurements").add "measurements:"
          split := true
        args := args.push (handle (number op "slot"))
      w := w.call (qis key) args
    match (field b "test").compress with
    | "-2" => w := w.add s!"  br label %b{number b "one"}"
    | "-1" =>
      if base then
        if !split then w := (w.add "  br label %measurements").add "measurements:"
        w := (w.add "  br label %output").add "output:"
      if record then
        w := w.call (rt ++ "array_record_output") #[s!"i64 {count}", "ptr @out"]
        let bits ← getAs (α := Array Int) b "output"
        for x in bits, j in [:bits.size] do
          let label := s!"ptr @out{j}"
          if x >= 0 then w := w.call (rt ++ "result_record_output") #[handle x.toNat, label]
          else w := w.call (rt ++ "bool_record_output") #[if x == -2 then "i1 1" else "i1 0", label]
      w := w.add (if base then "  ret i64 0" else "  br label %exit")
    | _ =>
      w := w.call (rt ++ "read_result") #[handle (number b "test")] s!"%m{i}"
      w := w.add s!"  br i1 %m{i}, label %b{number b "one"}, label %b{number b "zero"}"
  if !base then w := (w.add "exit:").add "  ret i64 0"
  let lines := w.lines ++ #["}", ""] ++ w.declarations ++ #[""] ++ footer ir base
  return String.intercalate "\n" lines.toList ++ "\n"

end QIR
end LLVQM.CLI
