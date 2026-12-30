import LLVQM.Control.Check

/-! Strict, data-only LLQIR 2 codec. The version tag is fixed by the Lean
type. Every object has a closed set of fields, including the shared header. -/
namespace LLVQM.Control
open Lean (Json FromJson ToJson fromJson? toJson)

private def fields (j : Json) (allowed : List String) : Result Unit := do
  for name in (← j.getObj?).keys do
    unless allowed.contains name do throw s!"unknown field '{name}'"

private def field {α} [FromJson α] (j : Json) (name : String) : Result α := do
  let value ← j.getObjVal? name
  (fromJson? value).mapError (s!"{name}: {·}")

instance : ToJson Ty := ⟨fun t => .str (toString t)⟩
instance : FromJson Ty where
  fromJson?
    | .str "Bool" => .ok .bool
    | .str "Nat" => .ok .nat
    | _ => .error "expected Bool or Nat"

deriving instance ToJson for Param
instance : FromJson Param where
  fromJson? j := do
    fields j ["name", "type"]
    return ⟨← field j "name", ← field j "type"⟩

instance : ToJson Operand where
  toJson
    | .ref x => Json.mkObj [("ref", .str x)]
    | .bool b => Json.mkObj [("bool", .bool b)]
    | .nat n => Json.mkObj [("nat", .str (toString n))]

/-- Natural literals and runtime inputs share one exact decimal encoding. -/
def readNat (digits : String) : Result Nat := do
  if digits.utf8ByteSize > maxDigits then throw s!"natural literal exceeds {maxDigits} digits"
  let some n := digits.toNat? | throw "invalid natural literal"
  unless toString n == digits do throw "noncanonical natural literal"
  return n

instance : FromJson Operand where
  fromJson? j := do
    match (← j.getObj?).toList with
    | [("ref", .str x)] => return .ref x
    | [("bool", .bool b)] => return .bool b
    | [("nat", .str digits)] => return .nat (← readNat digits)
    | _ => throw "expected one ref, bool or decimal nat operand"

deriving instance ToJson for Edge
instance : FromJson Edge where
  fromJson? j := do
    fields j ["target", "args"]
    return ⟨← field j "target", ← field j "args"⟩

instance : ToJson Instruction where
  toJson
    | .compute out op args => Json.mkObj [
        ("op", toJson op), ("out", .str out), ("args", toJson args)]
    | .gate g qs angles => Json.mkObj [
        ("op", .str "gate"), ("name", .str g.name), ("wires", toJson qs), ("angles", toJson angles)]
    | .measure out q => Json.mkObj [("op", .str "measure"), ("out", .str out), ("wire", toJson q)]
    | .reset q => Json.mkObj [("op", .str "reset"), ("wire", toJson q)]
    | .barrier qs => Json.mkObj [("op", .str "barrier"), ("wires", toJson qs)]

instance : FromJson Instruction where
  fromJson? j := do
    match ← field (α := String) j "op" with
    | "gate" =>
      fields j ["op", "name", "wires", "angles"]
      let name ← field j "name"
      let some g := findGate name | throw s!"unknown gate '{name}'"
      return .gate g (← field j "wires") (← field j "angles")
    | "measure" =>
      fields j ["op", "out", "wire"]
      return .measure (← field j "out") (← field j "wire")
    | "reset" =>
      fields j ["op", "wire"]
      return .reset (← field j "wire")
    | "barrier" =>
      fields j ["op", "wires"]
      return .barrier (← field j "wires")
    | name =>
      let .ok op := fromJson? (α := Prim) (.str name) | throw s!"unknown instruction '{name}'"
      fields j ["op", "out", "args"]
      return .compute (← field j "out") op (← field j "args")

instance : ToJson Terminator where
  toJson
    | .jump e => Json.mkObj [("op", .str "jump"), ("edge", toJson e)]
    | .br cond a b => Json.mkObj [
        ("op", .str "br"), ("cond", toJson cond), ("one", toJson a), ("zero", toJson b)]
    | .ret bits => Json.mkObj [("op", .str "return"), ("bits", toJson bits)]
    | .fail msg => Json.mkObj [("op", .str "fail"), ("message", .str msg)]

instance : FromJson Terminator where
  fromJson? j := do
    match ← field (α := String) j "op" with
    | "jump" =>
      fields j ["op", "edge"]
      return .jump (← field j "edge")
    | "br" =>
      fields j ["op", "cond", "one", "zero"]
      return .br (← field j "cond") (← field j "one") (← field j "zero")
    | "return" =>
      fields j ["op", "bits"]
      return .ret (← field j "bits")
    | "fail" =>
      fields j ["op", "message"]
      return .fail (← field j "message")
    | name => throw s!"unknown terminator '{name}'"

deriving instance ToJson for BlockF
instance : FromJson Block where
  fromJson? j := do
    let id : Nat ← field j "id"
    let read : Result Block := do
      fields j ["id", "params", "ops", "term"]
      let raw : Array Json ← field j "ops"
      let mut ops := #[]
      for x in raw, i in [:raw.size] do
        ops := ops.push (← (fromJson? x).mapError (s!"instruction {i}: {·}"))
      return ⟨id, ← field j "params", ops.toList, ← field j "term"⟩
    read.mapError (s!"block {id}: {·}")

instance : ToJson Program where
  toJson p := Json.mkObj [
    ("format", .str format), ("inputs", toJson p.inputs), ("qubits", toJson p.qubits),
    ("params", toJson p.params), ("coefficients", toJson p.coefficients),
    ("registers", toJson p.registers), ("entry", toJson p.entry), ("blocks", toJson p.blocks)]

instance : FromJson Program where
  fromJson? j := do
    let tag : String ← field j "format"
    unless tag == format do throw s!"expected {format}, got '{tag}'"
    fields j ["format", "inputs", "qubits", "params", "coefficients", "registers", "entry", "blocks"]
    let registers : List Register ← field j "registers"
    let coefficients : Coefficients ← field j "coefficients"
    -- The shared version 1 decoders allow omitted and additional fields.
    -- Require an exact match here, down to the fields on each equation.
    unless toJson registers == (← j.getObjVal? "registers") do throw "unexpected register fields"
    unless toJson coefficients == (← j.getObjVal? "coefficients") do throw "unexpected coefficient fields"
    return { inputs := ← field j "inputs", qubits := ← field j "qubits", params := ← field j "params"
             registers, coefficients, entry := ← field j "entry", blocks := ← field j "blocks" }

/-- Control documents and their request envelopes use JSON numbers only
    for bounded structural integers. Check the spelling before the JSON
    parser converts numbers. Literal Nats and angles travel as strings. -/
def parseDataJson (text : String) : Result Json := do
  let mut quoted := false
  let mut escaped := false
  let mut digits := 0
  for c in text do
    if quoted then
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then quoted := false
    else if c.isDigit then
      digits := digits + 1
      if digits > 20 then throw "JSON integer exceeds 20 digits"
    else
      if digits != 0 && (c == '.' || c == 'e' || c == 'E') then
        throw "expected a JSON integer without fraction or exponent"
      digits := 0
      quoted := c == '"'
  Json.parse text

def readIR (text : String) : Result Checked := do
  if text.utf8ByteSize > 16 * 1024 * 1024 then throw "LLQIR 2 input exceeds 16 MiB"
  let p : Program ← fromJson? (← parseDataJson text)
  p.validate

def readClassical (text : String) : Result Classical := do
  (← readIR text).classical

def Checked.render (c : Checked) : String := (toJson c.program).compress

end LLVQM.Control
