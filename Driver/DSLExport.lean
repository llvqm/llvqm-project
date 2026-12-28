import Driver.QIR

/-! Regenerate an editable checked LLQ 1 specialization. Keep large vector
literals in typed chunks and measure terminal wires in draw order. -/
namespace LLVQM.CLI.DSLExport
open Lean

def chunk := 64

private def literal (xs : Array String) :=
  "[" ++ String.intercalate ", " xs.toList ++ "]"

private def vector (xs : Array String) (ty : String) : String := Id.run do
  if xs.size <= chunk then return "#v" ++ literal xs
  let mut parts := #[]
  for i in [:(xs.size+chunk-1)/chunk] do
    let vals := literal (xs.extract (i*chunk) ((i+1)*chunk))
    parts := parts.push s!"(#v{vals} : Vector {ty} _)"
  return "(" ++ String.intercalate " ++ " parts.toList ++ ")"

private def bitValue (slot : Json) :=
  match slot.compress with
  | "-1" => "false"
  | "-2" => "true"
  | value => "m" ++ value

private def terminal (ops output : Array Json) (qubits : Nat) : String := Id.run do
  let ids := ops.map (fun op => (nums op "wires")[0]!)
  let bounds := if max ops.size output.size > chunk then "'(by decide)" else ""
  let qs := if ids == Array.range qubits then "qs"
    else vector (ids.map fun i => s!"qs[{i}]{bounds}") "Qubit"
  let slots := ops.map (field · "slot")
  if slots == output then return "measureAll " ++ qs
  if slots.reverse == output then return s!"measureWith {qs} Vector.reverse"
  let mapping := Std.HashMap.ofArray (slots.mapIdx (fun i x => (x.compress,i)))
  let bits := output.map fun x => if let some i := mapping[x.compress]? then
      s!"bits[{i}]{bounds}" else ".fixed " ++ bitValue x
  let arg := if output.any (fun x => mapping.contains x.compress) then "bits" else "_"
  let layout := vector bits s!"(LLVQM.ReadoutBit {ops.size})"
  return s!"measureWith {qs} fun {arg} => {layout}"

private def config (ir : Json) : IO String := do
  let regs := (array ir "registers").map fun row => s!"⟨{(field row "name").compress}, {number row "width"}⟩"
  let names := fun (doc : Json) (key : String) => literal ((array doc key).map Json.compress)
  let mut cfg := "registers := some " ++ literal regs ++ ", params := " ++ names ir "params"
  let c := field ir "coefficients"
  if field c "name" != .null then
    let syms ← (array c "symbols").mapM fun row => do
      let some #[x,k] := row.getArr?.toOption | fail "invalid symbol"
      return s!"({x.compress}, {k.compress})"
    let eqs := (array c "equations").map fun e =>
      s!"⟨{(field e "vars").compress}, {names e "lhs"}, {names e "rhs"}⟩"
    cfg := cfg ++ ", coefficients := { name := some " ++ (field c "name").compress ++
      ", features := " ++ names c "features" ++ ", symbols := " ++ literal syms ++
      ", equations := " ++ literal eqs ++ ", hadamard := " ++ names c "hadamard" ++ " }"
  return "#circuit specialized with { " ++ cfg ++ " }"

def render (ir : Json) : IO String := do
  let qubits := number ir "qubits"
  let mut lines := #["llq 1","",s!"def specialized : Circuit (Vector Bool {outputWidth ir}) := do"]
  if qubits > 0 then lines := lines.push s!"  let qs ← (Vector.range {qubits}).mapM fun _ => qubit"
  let blocks := array ir "blocks"
  let mut stack : Array (Option Nat × String) := #[(some (blocks.size-1),"  ")]
  let mut count := 0
  while !stack.isEmpty do
    let (key, pad) := stack.back!
    stack := stack.pop
    let some first := key | do
      lines := lines.push (pad ++ "else")
      continue
    let mut ops := #[]
    let mut b := blocks[first]!
    repeat
      count := count+1
      require (count <= 65536) "DSL expansion exceeds 65536 blocks"
      ops := ops ++ array b "ops"
      if (field b "test").compress != "-2" then break
      b := blocks[number b "one"]!
    let mut stop := ops.size
    if (field b "test").compress == "-1" then
      while stop > 0 && opName ops[stop-1]! == "measure" do stop := stop-1
    for i in [:stop] do
      let op := ops[i]!
      let wires := (nums op "wires").map (fun q => s!"qs[{q}]")
      let stmt := match opName op with
        | "measure" => s!"let m{number op "slot"} ← measure {wires[0]!}"
        | "reset" => "reset " ++ wires[0]!
        | "barrier" => "barrier " ++ literal wires
        | gate =>
          let args := literal ((array op "angles").map Json.compress)
          s!"applyGate .{if gate == "U" then "u" else gate} {literal wires} {args}"
      lines := lines.push (pad ++ stmt)
    if stop < ops.size then
      lines := lines.push (pad ++ terminal (ops.extract stop) (array b "output") qubits)
    else if let .ok slot := (field b "test").getNat? then
      lines := lines.push (pad ++ s!"if m{slot} then")
      stack := stack ++ #[(some (number b "zero"),pad ++ "  "),(none,pad),(some (number b "one"),pad ++ "  ")]
    else lines := lines.push (pad ++ "return " ++ vector ((array b "output").map bitValue) "Bool")
  return String.intercalate "\n" (lines.toList ++ ["",← config ir,""])

end LLVQM.CLI.DSLExport
