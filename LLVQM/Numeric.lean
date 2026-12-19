-- Adapted from LLVQM, Apache-2.0.
import LLVQM.IR.Coefficients
namespace LLVQM.IR

/-- Sufficient conditions for the built-in complex interpretation. Extra
    operation symbols are harmless when the equations never refer to them. -/
def Program.Standard (p : Program) : Prop :=
  p.hTerm = ["h"] ∧ ∀ e ∈ p.laws,
    e = ⟨0, ["h","star"], ["h"]⟩ ∨ e = ⟨0, ["2","h","*","h","*"], ["1"]⟩

instance (p : Program) : Decidable p.Standard := by unfold Program.Standard; infer_instance

/-- Recover the exact dyadic value of a finite machine angle. Both signed
    zeros denote zero radians. Machine validation excludes NaNs and infinities. -/
def dyadic (x : Float) : Rat :=
  match x.toModel.unpack with
  | .finite sign mantissa exponent _ =>
    let value := (mantissa : Rat) * (2 : Rat) ^ exponent
    if sign = .negative then -value else value
  | _ => 0

/-- A machine gate enters IR with one constant radian term per angle. -/
def Call.ofMachine (gate : Gate) (args : List Float) (qs : List Nat) : Call :=
  ⟨gate, args.map (fun x => [⟨dyadic x, ""⟩]), qs⟩

/-- Round the whole fraction, avoiding overflow of either operand. -/
def binary64 (q : Rat) : Float :=
  if q == 0 then 0 else
    let (m, e, acc) := Float.Model.UnpackedFloat.divCore .binary64 q.num.natAbs 0 q.den 0
    let rounded := Float.Model.UnpackedFloat.roundWithAccuracy .binary64
      (if q.num < 0 then .negative else .positive) m e acc
    Float.ofBits (Float.Model.pack rounded).toBits

abbrev Bindings := List (String × String)

/-- Keep radians and multiples of π separate until the numerical boundary. -/
def coefficients (env : List (String × (Rat × Rat))) (a : Angle) :
    Except String (Rat × Rat) := do
  let mut rad : Rat := 0
  let mut pi : Rat := 0
  for piece in a do
    match piece.symbol with
    | "" => rad := rad + piece.factor
    | "pi" => pi := pi + piece.factor
    | name =>
      let some (r,k) := env.lookup name | throw s!"unbound angle '{name}' (use --bind {name}=VALUE)"
      rad := rad + piece.factor * r
      pi := pi + piece.factor * k
  return (rad, pi)

def environment (p : Program) (bindings : Bindings) :
    Except String (List (String × (Rat × Rat))) := do
  let mut env := []
  for (name, value) in bindings do
    unless p.params.contains name do
      let names := if p.params.isEmpty then "none" else String.intercalate ", " p.params
      throw s!"unknown parameter '{name}' (circuit parameters: {names})"
    if (env.lookup name).isSome then throw s!"duplicate binding for '{name}'"
    let some a := angle? [] value <|> (decimal? value).map (fun r => [⟨r, ""⟩])
      | throw s!"expected a closed IR angle for '{name}'"
    env := (name, ← coefficients [] a) :: env
  return env

/-- The denominator of a reduced number of turns must divide 2^k.
    Avoid constructing 2^k from an untrusted stage index. -/
def inStage (k : Nat) (turns : Rat) : Bool :=
  turns.den == 2 ^ turns.den.log2 && turns.den.log2 ≤ k

/-- Phase gates use the full angle. Rotations use both half angles.
    The extra scalar of u3 also uses half angles for phi and lambda. -/
def turnsFor (g : Gate) (i : Nat) (multipleOfPi : Rat) : Rat :=
  match g with
  | .p | .cp | .gphase => multipleOfPi / 2
  | .u | .cu => if i == 0 then multipleOfPi / 4 else multipleOfPi / 2
  | _ => multipleOfPi / 4

def Angle.closed (rad pi : Rat) : Angle :=
  if pi == 0 then [⟨rad, ""⟩] else if rad == 0 then [⟨pi, "pi"⟩]
  else [⟨rad, ""⟩, ⟨pi, "pi"⟩]

/-- Period of an argument in multiples of π, including the global phase.
    In u3 the extra phase cancels the sign of a 2π shift in θ, but
    introduces a sign for a 2π shift in φ or λ. -/
def piPeriod (g : Gate) (index : Nat) : Rat :=
  match g with
  | .p | .cp | .gphase => 2
  | .u | .cu => if index == 0 then 4 else 2
  | .u3 => if index == 0 then 2 else 4
  | _ => 4

/-- Use the nearest period, breaking ties towards zero so ±π and ±2π
    retain their signs at the boundary. Only the symbolic π part changes. -/
def reducePi (g : Gate) (index : Nat) (k : Rat) : Rat :=
  let period := piPeriod g index
  let turns := k / period
  let whole := if k < 0 then (turns + 1/2).floor else (turns - 1/2).ceil
  k - (whole : Rat) * period

/-- Fixed-point evaluation of the alternating atan(1/base) series. -/
private def inverseAtan (scale base : Nat) : Int := Id.run do
  let mut power := base
  let mut odd := 1
  let mut value : Int := 0
  let mut subtract := false
  repeat
    let term := scale / (odd * power)
    if term == 0 then break
    value := if subtract then value - term else value + term
    subtract := !subtract
    odd := odd + 2
    power := power * base * base
  return value

/-- Reduce an inexact large argument before rounding it. Machin's formula
    supplies precision proportional to the size of the quotient, so a
    binary64 approximation of π is never multiplied by a large turn count. -/
private def reduceLargeAngle (period r k : Rat) : Except String Float := do
  let magnitude := r.num.natAbs.log2 + 1 - r.den.log2
  -- Budget for discarded fixed-point terms as well as the final rounding.
  let precision := magnitude + magnitude.log2 + 128
  let scale := 2 ^ precision
  let pi := (↑(16 * inverseAtan scale 5 - 4 * inverseAtan scale 239) : Rat) / scale
  let turns := ((r + k * pi) / (period * pi) + 1/2).floor
  let coefficient := k - turns * period
  let reduced := r + coefficient * pi
  let rounded := binary64 reduced
  -- Each alternating series uses at most precision terms and leaves a
  -- tail smaller than one fixed-point unit. Include binary64 rounding.
  let piError : Rat := (20 * (precision + 1) : Nat) / (scale : Rat)
  unless rounded.isFinite &&
      (reduced - dyadic rounded).abs + coefficient.abs * piError ≤ 1 / (2 : Rat)^50 do
    throw "cannot lower angle accurately to binary64"
  return rounded

/-- Preserve exactly representable values, including imported binary64 angles. -/
def lowerAngle (g : Gate) (i : Nat) (r k : Rat) : Except String Float := do
  let k := reducePi g i k
  let value := r + k * dyadic 3.141592653589793
  let rounded := binary64 value
  if (r < -16 || 16 < r) && (k != 0 || !rounded.isFinite || dyadic rounded != r) then
    reduceLargeAngle (piPeriod g i) r k
  else return rounded

end LLVQM.IR

namespace LLVQM.OpenQASM
def scaleAngle (k : Rat) (a : IR.Angle) : IR.Angle :=
  a.map fun term => { term with factor := term.factor * k }

/-- Add one term to the first term of the same generator. -/
def addTerm (term : IR.Piece) : IR.Angle → IR.Angle
  | [] => [term]
  | head :: rest =>
    if head.symbol = term.symbol then {head with factor := head.factor + term.factor} :: rest
    else head :: addTerm term rest

/-- Exact sum. Like terms are collected and zero terms dropped, so the sum
of closed angles is closed. -/
def addAngle (a b : IR.Angle) : IR.Angle :=
  match (b.foldl (fun sum term => addTerm term sum) a).filter (·.factor != 0) with
  | [] => [⟨0, ""⟩]
  | sum => sum

end LLVQM.OpenQASM
