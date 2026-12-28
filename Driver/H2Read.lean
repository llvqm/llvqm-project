import Driver.LLVM

/-! The H2 projection is a strict subset of adaptive QIR. Check the full
disassembly, including global initializers, record labels, signatures and
metadata, independently of both the writer and general logical importer.
Only constants and descending block edges are admitted. -/
namespace LLVQM.CLI.Device.H2
open Lean

private structure Reader where
  lines : Array String
  pos : Nat := 0
  width : Option Nat := none
  results : Nat := 0
  globals : Std.HashSet String := {}
  decls : Std.HashSet String := {}
  deriving Inhabited

private abbrev Read := StateT Reader IO

private def peek : Read String := do
  let r ← get
  return r.lines[r.pos]?.getD ""

private def pop : Read String := do
  let r ← get
  let some s := r.lines[r.pos]? | fail s!"unexpected end of H2 QIR at statement {r.pos+1}"
  modify fun state => {state with pos := state.pos + 1}
  return s

private def expect (expected : String) : Read Unit := do
  let actual ← pop
  require (actual == expected) s!"unexpected H2 QIR at statement {(← get).pos}: '{actual}'"

private def series (start : String) : Read (Std.HashSet String) := do
  let mut values : Std.HashSet String := {}
  while (← peek).startsWith start do
    let line ← pop
    require (!values.contains line) s!"duplicate H2 definition '{line}'"
    values := values.insert line
  return values

private def call (dest := "") : Read (String × Array String) := do
  let ret := if dest.isEmpty then "void" else "i1"
  let start := (if dest.isEmpty then "" else dest ++ " = ") ++ "call " ++ ret ++ " @__quantum__"
  let line ← pop
  require (line.startsWith start && line.endsWith ")") s!"invalid H2 call '{line}'"
  let body := (line.dropPrefix start).dropEnd 1
  let name := (body.takeWhile (· != '(')).copy
  require (body.startsWith (name ++ "(")) s!"invalid H2 call '{line}'"
  let raw := (body.drop (name.length+1)).copy
  let args := if raw.isEmpty then #[] else (raw.splitOn ", ").toArray
  let types := String.intercalate ", " (args.toList.map fun arg => (arg.takeWhile (· != ' ')).copy)
  let attr := if ["qis__mz__body","qis__reset__body"].contains name then " #1" else ""
  let decl := s!"declare {ret} @__quantum__{name}({types}){attr}"
  modify fun r => {r with decls := r.decls.insert decl}
  return (name,args)

private def gate : Read Json := do
  let (key,args) ← call
  if !args.isEmpty && key == s!"qis__barrier{args.size}__body" then
    return instruction "barrier" (← args.mapM (fun arg => do pure (← QIR.pointer arg)))
  let gates := ["x","y","z","h","s","t","rx","ry","rz","cz","rzz","reset"]
  let name ← match key with
    | "qis__cnot__body" => pure "cx"
    | "qis__mz__body" => pure "measure"
    | "qis__s__adj" => pure "sdg"
    | "qis__t__adj" => pure "tdg"
    | _ =>
      let some s := gates.find? (fun g => key == "qis__" ++ g ++ "__body")
        | fail s!"unexpected H2 intrinsic {key}"
      pure s
  let mut angles := #[]
  if ["rx","ry","rz","rzz"].contains name then
    let some arg := args[0]? | fail "expected an H2 double angle"
    require (arg.startsWith "double ") "expected an H2 double angle"
    angles := angles.push (← floatJson (← doubleValue (arg.drop 7).copy))
  let wires ← (args.extract angles.size args.size).mapM (fun arg => do pure (← QIR.pointer arg))
  let arity := if ["measure","cx","cz","rzz"].contains name then 2 else 1
  require (wires.size == arity) s!"wrong H2 operand count for {key}"
  if name == "measure" then
    modify fun r => {r with results := r.results+1}
    return instruction name #[wires[0]!] #[] wires[1]!
  return (instruction name wires).setObjVal! "angles" (.arr angles)

private def label (name : String) : Read String := do
  let row := s!"@{name} = internal constant [{name.length+1} x i8] c\"{name}\\00\""
  require (!(← get).globals.contains row) "duplicate H2 output label"
  modify fun r => {r with globals := r.globals.insert row}
  return "ptr @" ++ name

private def suffixNat (s start : String) : IO Nat := do
  let msg := s!"unexpected H2 operand '{s}'"
  require (s.startsWith start) msg
  let some n := (s.dropPrefix start).copy.toNat? | fail msg
  return n

private def output (i : Nat) : Read (Array Int) := do
  let ("rt__array_record_output",#[arg,addr]) ← call | fail "invalid H2 output array"
  require (addr == (← label s!"exit{i}")) "invalid H2 output array"
  let n ← suffixNat arg "i64 "
  let r ← get
  require (r.width.all (· == n) && n <= r.lines.size-r.pos) "inconsistent H2 output widths"
  modify fun state => {state with width := some n}
  let mut bits := #[]
  for j in [:n] do
    let (key,#[bit,target]) ← call | fail "invalid H2 output bit"
    require (target == (← label s!"exit{i}_{j}")) "changed H2 output label"
    match key with
    | "rt__result_record_output" => bits := bits.push (Int.ofNat (← QIR.pointer bit))
    | "rt__bool_record_output" =>
      require (bit == "i1 true" || bit == "i1 false") "invalid H2 output bit"
      bits := bits.push (if bit == "i1 true" then -2 else -1)
    | _ => fail "invalid H2 output bit"
  expect "br label %exit"
  return bits

private def region (i : Nat) : Read Json := do
  expect s!"b{i}:"
  let mut ops := #[]
  while (← peek).startsWith "call void @__quantum__qis__" do ops := ops.push (← gate)
  if (← peek).startsWith "br label" then
    let target ← suffixNat (← pop) "br label %b"
    require (target < i) "H2 does not allow backwards branches"
    return circuitBlock ops #[] (-2) target target
  if (← peek).startsWith "%" then
    let ("rt__read_result",#[ptr]) ← call s!"%m{i}" | fail "invalid H2 read_result"
    let [head,a,b] := (← pop).splitOn ", label %b" | fail "invalid H2 conditional branch"
    require (head == s!"br i1 %m{i}") "invalid H2 conditional branch"
    let yes ← suffixNat a ""
    let no ← suffixNat b ""
    require (yes < i && no < i) "H2 does not allow backwards branches"
    return circuitBlock ops #[] (Int.ofNat (← QIR.pointer ptr)) yes no
  return circuitBlock ops (← output i)

private def readModule : Read Json := do
  if (← peek).startsWith "source_filename" then
    let line ← pop
    require (line.startsWith "source_filename = \"" && line.endsWith "\"" &&
      (line.splitOn "\"").length == 3) "invalid H2 source name"
  let globals ← series "@"
  expect "define i64 @main() #0 {"
  expect "entry:"
  let ("rt__initialize",#["ptr null"]) ← call | fail "invalid H2 initialization"
  let entry ← suffixNat (← pop) "br label %b"
  require (entry < (← get).lines.size) "invalid H2 entry"
  let mut blocks := #[]
  for k in [:entry+1] do blocks := blocks.push (← region (entry-k))
  expect "exit:"
  expect "ret i64 0"
  expect "}"
  let state ← get
  let some width := state.width | fail "missing H2 output"
  require (globals == state.globals) "unexpected H2 globals"
  require ((← series "declare ") == state.decls) "unexpected H2 declaration or signature"
  let attrs ← pop
  let [qs] := QIR.attrValues attrs "required_num_qubits" | fail "missing H2 qubit count"
  let some qubits := qs.toNat? | fail "invalid H2 qubit count"
  let [rs] := QIR.attrValues attrs "required_num_results" | fail "missing H2 result count"
  require (rs.toNat? == some state.results) "incorrect H2 static result count"
  let expected := "attributes #0 = { \"entry_point\" \"output_labeling_schema\"=\"llvqm\" " ++
    "\"qir_profiles\"=\"adaptive_profile\" \"required_num_qubits\"=\"" ++ qs ++
    "\" \"required_num_results\"=\"" ++ rs ++ "\" }"
  require (attrs == expected) "unexpected H2 QIR attributes"
  if state.decls.toList.any (·.endsWith " #1") then expect "attributes #1 = { \"irreversible\" }"
  let flags := #["!llvm.module.flags = !{!0, !1, !2, !3, !4, !5}",
    "!0 = !{i32 1, !\"qir_major_version\", i32 2}", "!1 = !{i32 7, !\"qir_minor_version\", i32 0}",
    "!2 = !{i32 1, !\"dynamic_qubit_management\", i1 false}",
    "!3 = !{i32 1, !\"dynamic_result_management\", i1 false}",
    "!4 = !{i32 1, !\"backwards_branching\", i2 0}", "!5 = !{i32 1, !\"multiple_return_points\", i1 false}"]
  require (state.lines.extract (← get).pos state.lines.size == flags)
    "expected H2 QIR 2.0 module flags and no other definitions"
  return Json.mkObj [("blocks",.arr blocks.reverse),("qubits",toJson qubits),
    ("results",toJson state.results),("width",toJson width)]

def read (text : String) : IO Json := do
  let lines := ((text.splitOn "\n").map fun line => ((line.splitOn ";").headD "").trimAscii.copy).filter (!·.isEmpty)
  readModule.run' {lines := lines.toArray}

end LLVQM.CLI.Device.H2
