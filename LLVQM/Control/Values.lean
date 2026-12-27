import LLVQM.Control

namespace LLVQM.Control

inductive Value where
  | bool (b : Bool)
  | nat (n : Nat)
  deriving DecidableEq, Repr

def Value.type : Value → Ty
  | .bool _ => .bool
  | .nat _ => .nat

def Prim.eval : Prim → List Value → Result Value
  | .not, [.bool a] => .ok (.bool (!a))
  | .and, [.bool a, .bool b] => .ok (.bool (a && b))
  | .or, [.bool a, .bool b] => .ok (.bool (a || b))
  | .xor, [.bool a, .bool b] => .ok (.bool (a ^^ b))
  | .add, [.nat a, .nat b] => .ok (.nat (a + b))
  | .sub, [.nat a, .nat b] => .ok (.nat (a - b))
  | .mul, [.nat a, .nat b] => .ok (.nat (a * b))
  | .lt, [.nat a, .nat b] => .ok (.bool (a < b))
  | .eq, [a, b] => if a.type == b.type then .ok (.bool (a == b)) else .error "type mismatch"
  | .select, [.bool c, a, b] => if a.type == b.type then .ok (if c then a else b) else .error "type mismatch"
  | _, _ => .error "invalid primitive arguments"

open Lean (Json)

def parseInputs (text : String) : Result (List (String × Value)) := do
  let fields ← (← Json.parse text).getObj?
  let mut inputs := []
  for (name, value) in fields do
    let v ← match value with
      | .bool b => pure (Value.bool b)
      | .str digits => Value.nat <$> (readNat digits).mapError (s!"input '{name}': {·}")
      | _ => throw s!"input '{name}': expected a Boolean or decimal string"
    inputs := (name, v) :: inputs
  return inputs

end LLVQM.Control
