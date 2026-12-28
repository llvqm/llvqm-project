import Driver.QpyHeader

namespace LLVQM.CLI.Qpy
open Lean

private def cell (s : Scope) (i : Nat) : IO String := do
  let some name := s.cells[i]? | fail "invalid QPY classical bit"
  return name

private def register (s : Scope) (name : String) : IO String := do
  let some r := s.regs.find? (·.name == name) | fail "unknown QPY classical register"
  let #[i] := r.cells | fail "expected a single-bit QPY test"
  cell s i

private partial def expression (c : Cursor) (s : Scope) (depth := 0) : IO String := do
  require (depth <= 256) "QPY expression nesting limit exceeded"
  let op ← c.tag
  let width ← c.width
  match op with
  | 'x' =>
    match ← c.tag with
    | 'U' =>
      let some var := s.vars[← c.num 2]? | fail "unknown QPY variable"
      require (var.bits == width) "inconsistent QPY variable type"
      return var.name
    | 'C' =>
      require (width == 0) "invalid QPY clbit type"
      cell s (← c.num 4)
    | _ => fail "unsupported QPY register expression"
  | 'v' =>
    let tag ← c.tag
    if tag == 'b' && width == 0 then
      let v ← c.num 1
      require (v <= 1) "invalid QPY bool"
      return if v == 1 then "true" else "false"
    require (tag == 'i') "unsupported QPY literal"
    let size ← c.num 1
    require (size <= 9) "invalid QPY literal"
    let n ← c.num size
    require ((c.ver >= 18 || size == 0 || n < 2^(size*8-1)) && n < 2^(max width 1)) "invalid QPY literal"
    if width == 0 then return if n == 1 then "true" else "false"
    return toString n
  | 'c' =>
    discard <| c.num 1
    require (width == 64) "unsupported QPY narrowing cast"
    return "uint[64](" ++ (← expression c s (depth+1)) ++ ")"
  | 'u' =>
    let key ← c.num 1
    require (width == 0 && key == 2) "unsupported QPY unary operation"
    return "!(" ++ (← expression c s (depth+1)) ++ ")"
  | 'b' =>
    let key ← c.num 1
    let some (name,_) := binaryOps.find? (·.2 == key) | fail "unsupported QPY binary operation"
    require (width == (if key >= 14 then 64 else 0)) "unsupported QPY arithmetic width"
    let a ← expression c s (depth+1)
    let b ← expression c s (depth+1)
    return s!"({a} {name} {b})"
  | _ => fail "unsupported QPY expression"

private def readExpr (c : Cursor) (s : Scope) : IO String := do
  let result ← expression c s
  c.done
  return result

private def singleTest (c : Cursor) (s : Scope) (bytes : ByteArray) : IO String := do
  if c.ver >= 18 then
    let raw ← Cursor.openBytes bytes
    let kind ← raw.num 1
    if kind == 0 then
      let i ← raw.num 4
      raw.done
      return ← cell s i
    require (kind == 1 && !s.control) "expected a single-bit QPY condition"
    return ← register s (← raw.str (bytes.size-1))
  let some raw := String.fromUTF8? bytes | fail "invalid QPY test"
  if raw.startsWith "\u0000" then
    let some i := (raw.drop 1).copy.toNat? | fail "expected a single-bit QPY condition"
    return ← cell s i
  require (!s.control) "expected a single-bit condition"
  register s raw

structure Operation where
  kind : String
  condition : Option String := none
  wires : Array String
  cells : Array String
  params : Array String := #[]
  bodies : Array Cursor := #[]

def Cursor.operation (c : Cursor) (s : Scope) : IO Operation := do
  let nameLen ← c.num 2
  let labelLen ← c.num 2
  let nArgs ← c.num 2
  let nq ← c.num 4
  let nc ← c.num 4
  let conditionType ← c.num 1
  let regSize ← c.num 2
  let test ← c.num 8
  let ctrl ← if c.ver < 5 then pure 0 else c.num 4
  let state ← if c.ver < 5 then pure 0 else c.num 4
  let key ← c.str nameLen
  discard <| c.str labelLen
  let reg ← c.read regSize
  let mut cond := none
  if conditionType == 1 then
    require (test <= 1) "invalid QPY test value"
    let bit ← singleTest c s reg
    cond := some (if test == 1 then bit else "!" ++ bit)
  else if conditionType == 2 then
    require s.control "unsupported QPY condition expression"
    let ('x',expr) ← c.keyValue | fail "expected a QPY condition expression"
    cond := some (← readExpr expr s)
  else require (conditionType == 0 && regSize == 0) "unsupported QPY instruction flags"
  let mut wires := #[]
  let mut cells := #[]
  require (nq <= s.wires.size && nc <= s.cells.size) "invalid QPY operand count"
  for _ in [:nq] do
    require ((← c.tag) == 'q') "invalid QPY qubit operand"
    let some q := s.wires[← c.num 4]? | fail "invalid QPY qubit index"
    wires := wires.push q
  for _ in [:nc] do
    require ((← c.tag) == 'c') "invalid QPY clbit operand"
    cells := cells.push (← cell s (← c.num 4))
  let mut params := #[]
  let mut bodies := #[]
  let nested := key == "IfElseOp" || key == "WhileLoopOp"
  require (nested == cond.isSome) "unexpected QPY condition"
  for i in [:nArgs] do
    let (tag,p) ← c.keyValue
    if nested then
      if tag == 'q' then bodies := bodies.push p
      else
        require (i == 1 && key == "IfElseOp" && tag == 'z') "expected nested QPY circuit"
        p.done
    else if key == "Store" then
      require (tag == 'x') "unsupported QPY store"
      let value ← readExpr p s
      if i == 0 then
        require (value.startsWith "var_" || value.startsWith "llvqm_") "unsupported QPY store destination"
      params := params.push value
    else
      let little := c.ver < 18
      if tag == 'f' then params := params.push (exactDouble (← p.float little))
      else if tag == 'i' then
        let n ← p.num 8 little
        let value := if n >= 2^63 then (Int.ofNat n) - 2^64 else Int.ofNat n
        params := params.push (exactDouble (IR.binary64 value))
      else fail "expected a bound QPY gate parameter"
      p.done
  if nested then
    require ((key == "WhileLoopOp" && s.control && nArgs == 1) || (key == "IfElseOp" && (nArgs == 2 || nArgs == 1)))
      "unsupported QPY control flow"
    return {kind := if key == "IfElseOp" then "if" else "while", condition := cond,wires,cells,bodies}
  if key == "Store" then
    require (params.size == 2 && wires.isEmpty && cells.isEmpty) "invalid QPY store"
    return {kind := "store",params,wires,cells}
  let some (gate,_) := classes.find? (·.2 == key) | fail s!"unsupported QPY instruction {key}"
  if c.ver >= 5 then
    require (ctrl == controls gate && state == 2^ctrl-1) "open QPY controls unsupported"
  require ((gate == "measure" && cells.size == 1 && wires.size == 1 && params.isEmpty) ||
           (gate != "measure" && cells.isEmpty)) "invalid QPY measurement"
  if gate == "barrier" || gate == "reset" then require params.isEmpty "malformed QPY gate"
  return {kind := if gate == "u3" then "U" else gate,params,wires,cells}

end LLVQM.CLI.Qpy
