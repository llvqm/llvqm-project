import Driver.FloatText
import Driver.Sampling
import Driver.Quantize

namespace LLVQM.CLI
open Lean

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

def render (ir : Json) (symbol := "main") (initializeShot := true) (record := true)
    (h2 := false) : IO String := do
  let blocks := array ir "blocks"
  require (legacyIR ir && !blocks.isEmpty) "expected a checked version 1 circuit"
  let count := outputWidth ir
  let base := !h2 && isBase ir
  let label := fun (i k : Nat) =>
    let name := if h2 then s!"exit{i}" else "out"
    if k == 0 then name else name ++ (if h2 then "_" else "") ++ toString (k-1)
  let mut w : Writer := {lines := if h2 then #[] else #["; llvqm.registers " ++ registers ir]}
  let exits := if h2 then (Array.range blocks.size).filter (fun i => field blocks[i]! "test" == toJson (-1 : Int))
    else #[0]
  for i in exits do
    for k in [:count+1] do
      let l := label i k
      w := w.add s!"@{l} = internal constant [{l.length+1} x i8] c\"{l}\\00\""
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
      for angle in strings op "angles" do
        let x ← if h2 then Prod.fst <$> Device.quantize angle "radian" else doubleValue angle
        args := args.push ("double " ++ scientific x)
      args := args ++ (nums op "wires").map handle
      let key := if key == "barrier" then (if h2 then "barrier" else "barrier_") ++ toString args.size else key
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
        w := w.call (rt ++ "array_record_output") #[s!"i64 {count}", "ptr @" ++ label i 0]
        let bits ← getAs (α := Array Int) b "output"
        for x in bits, j in [:bits.size] do
          let label := "ptr @" ++ label i (j+1)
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
