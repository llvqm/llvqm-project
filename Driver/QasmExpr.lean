import Driver.OpenQasm

/-! Exact, typed affine arithmetic. Integer division is evaluated before
an expression is promoted to an angle, so 1/2 and 1.0/2 are distinct. -/
namespace LLVQM.CLI.OpenQasm
open Lean

inductive Term where
  | atom (tokens : Words)
  | unary (op : String) (e : Term)
  | binary (op : String) (lhs rhs : Term)
  | cast (ty : Words) (e : Term)
  deriving Inhabited

private def precedence : String → Nat
  | "||" => 1 | "&&" => 2 | "|" => 3 | "^" => 4 | "&" => 5
  | "==" | "!=" => 6 | "<" | ">" | "<=" | ">=" => 7 | "<<" | ">>" => 8
  | "+" | "-" => 9 | "*" | "/" | "%" => 10 | "**" => 11 | _ => 0

partial def term (w : Words) (depth := 0) : IO Term := do
  require (depth <= 256) "OpenQASM expression nesting limit exceeded"
  require (!w.isEmpty) invalid
  let mut best := 12
  let mut cut := 0
  let mut i := 0
  let mut operand := true
  while i < w.size do
    let op := w[i]!
    if op == "(" || op == "[" then
      let j ← afterGroup w i
      if i == 0 && j == w.size && op == "(" then return ← term (w.extract 1 (j-1)) (depth+1)
      i := j
      operand := false
      continue
    let rank := precedence op
    if rank != 0 && !operand && rank <= best then
      best := rank
      cut := i
    operand := rank != 0 || op == "!" || op == "~"
    i := i+1
  if cut != 0 then
    let a ← term (w.extract 0 cut) (depth+1)
    let b ← term (w.extract (cut+1) w.size) (depth+1)
    return .binary w[cut]! a b
  if ["-","!","~"].contains w[0]! then return .unary w[0]! (← term (w.extract 1 w.size) (depth+1))
  if ["bool","bit","uint","int","float","angle"].contains w[0]! then
    let j ← if get w 1 == "[" then afterGroup w 1 else pure 1
    require (get w j == "(" && (← afterGroup w j) == w.size) invalid
    return .cast (w.extract 0 j) (← term (w.extract (j+1) (w.size-1)) (depth+1))
  if w.size > 1 then discard <| address w
  return .atom w

def whole? (raw : String) : Option Nat := do
  let text := raw.toLower
  let base := if text.startsWith "0x" then 16 else if text.startsWith "0b" then 2
    else if text.startsWith "0o" then 8 else 10
  if base == 10 then return ← (text.replace "_" "").toNat?
  let digits := (text.drop 2).copy.replace "_" ""
  if digits.isEmpty then none else
    let mut n := 0
    for c in digits.toList do
      let x := if c.isDigit then c.toNat - '0'.toNat else
        if 'a' <= c && c <= 'f' then c.toNat - 'a'.toNat + 10 else 16
      if x >= base then return ← none
      n := base*n + x
    return n

def literalNat (w : Words) (msg := "expected a literal integer") : IO Nat := do
  let #[s] := w | fail msg
  let some n := whole? s | fail msg
  return n

structure Affine where
  terms : Array (String × Rat) := #[]
  integral : Bool := false
  deriving Inhabited

abbrev Env := Std.HashMap String Affine

def Affine.single (key : String) (v : Rat := 1) (integral := false) : Affine :=
  {terms := #[(key,v)], integral}
def Affine.int (n : Int) := single "" n true
def Affine.pi (v : Rat := 1) := single "pi" v
def Affine.scalar? (a : Affine) : Option Rat :=
  match a.terms with
  | #[("",x)] => some x
  | _ => none

private def maxComponent : Nat := 10^4096

def bounded (x : Rat) : IO Rat := do
  require (x.num.natAbs < maxComponent && x.den <= maxComponent) "OpenQASM intermediate angle exceeds digit limit"
  return x

def Affine.scale (a : Affine) (k : Rat) : IO Affine := do
  return {a with terms := ← a.terms.mapM fun (s,v) => do pure (s, ← bounded (v*k))}

def Affine.plus (a b : Affine) : IO Affine := do
  let mut t := a.terms
  for (key,v) in b.terms do
    if let some i := t.findIdx? (·.1 == key) then
      t := t.set! i (key, ← bounded (t[i]!.2 + v))
    else t := t.push (key,v)
  return {terms := t, integral := a.integral && b.integral}

def Affine.render (a : Affine) (aliases : Json := .null) : String := Id.run do
  let mut result := #[]
  for (s,v) in a.terms do
    if v == 0 then continue
    let name := string aliases s s
    let p := if s.isEmpty then toString v.num else
      (if v.num == 1 then "" else if v.num == -1 then "-" else s!"{v.num}*") ++ name
    result := result.push (if v.den == 1 then p else s!"{p}/{v.den}")
  return if result.isEmpty then "0" else String.intercalate "+" result.toList

def decimal (raw : String) : IO Rat := do
  let raw := (raw.replace "_" "").toLower
  let parts := raw.splitOn "e"
  let exp := (parts[1]?.getD "0").dropPrefix "+"
  let msg := "OpenQASM decimal literal exceeds digit or exponent limit"
  let some e := exp.copy.toInt? | fail "unreadable decimal literal"
  require ((parts[0]!.replace "." "").length <= 2048 && e.natAbs <= 2048 &&
           (exp.dropPrefix "-").copy.length <= 4) msg
  let .ok (v,_) := (Number.exactLiteral <* Std.Internal.Parsec.eof).run raw | fail "unreadable decimal literal"
  bounded v

def value (env : Env) : Term → IO Affine
  | .atom #[s] => do
    if let some v := env[s]? then return v
    if ["pi","π","tau","τ"].contains s then return .pi (if s == "tau" || s == "τ" then 2 else 1)
    if identifier s then return .single (← nameOf s)
    if let some n := whole? s then return .single "" (← bounded n) true
    return .single "" (← decimal s)
  | .unary "-" expr => do (← value env expr).scale (-1)
  | .binary op lhs rhs => do
    let left ← value env lhs
    let right ← value env rhs
    let both := left.integral && right.integral
    if op == "+" then return ← left.plus right
    if op == "-" then return ← left.plus (← right.scale (-1))
    if op == "*" then
      if let some k := left.scalar? then return {← right.scale k with integral := both}
      if let some k := right.scalar? then return {← left.scale k with integral := both}
    if op == "/" || op == "%" then
      if let some k := right.scalar? then
        require (k != 0) "division by zero"
        if both then
          let some n := left.scalar? | fail invalid
          let quotient := (n / k).floor
          return .int (if op == "/" then quotient else n.num - quotient*k.num)
        require (op != "%") "expected integer remainder"
        return {← left.scale (1/k) with integral := false}
    fail "non-affine OpenQASM expression"
  | _ => fail "non-affine OpenQASM expression"

def eval (env : Env) (w : Words) : IO Affine := do value env (← term w)
def integer (env : Env) (w : Words) : IO Int := do
  let v ← eval env w
  if let some x := v.scalar? then
    if v.integral then return x.num
  fail "expected a constant integer"

def bitLiteral : Term → Option Bool
  | .atom #["true"] => some true
  | .atom #["false"] => some false
  | .atom #[x] => do
    let n ← whole? x
    if n > 1 then none else some (n == 1)
  | _ => none

def oneBit (cond : Term) (line : Nat) : IO (Words × Bool) := do
  let mut flipped := false
  let mut e := cond
  if let .binary op lhs rhs := e then
    let some b := bitLiteral rhs | fail s!"line {line}: expected a one-bit comparison"
    require (op == "==" || op == "!=") s!"line {line}: expected a one-bit comparison"
    flipped := (op == "==") != b
    e := lhs
  if let .unary "!" x := e then
    flipped := !flipped
    e := x
  let .atom w := e | fail s!"line {line}: expected a single classical bit"
  return (w,flipped)

end LLVQM.CLI.OpenQasm
