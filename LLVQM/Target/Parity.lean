import LLVQM.Target.Verify
import LLVQM.Routing

/-! Data-only scalar synthesis. Sum the signs of all nonempty parities
on m distinct data wires. This gives exp(ia) I when exp(i·2^m·a) = 1. -/
namespace LLVQM.Target.Parity
open IR
variable {n : Nat}

def rz (t : Fin n) (a : Angle) : Call := ⟨.rz,[OpenQASM.scaleAngle 2 a],[t]⟩
def cx (c t : Fin n) : Call := ⟨.cx,[],[c,t]⟩
def swap (c t : Fin n) : Call := ⟨.swap,[],[c,t]⟩

/-- Add the phases of all subsets containing t. Move the target down the
line and back on a device that requires nearest-neighbor interactions. -/
def fan (line : Bool) (a : Angle) (t : Fin n) : List (Fin n) → List Call
  | [] => [rz t a]
  | c :: cs =>
    -- The last subproblem rotates t directly and needs no exchange.
    let sub := if line && !cs.isEmpty then [swap t c] ++ fan line a c cs ++ [swap t c]
               else fan line a t cs
    sub ++ [cx c t] ++ sub ++ [cx c t]

def circuit (line : Bool) (a : Angle) : List (Fin n) → List Call
  | [] => []
  | t :: ts => circuit line a ts ++ fan line a t ts

def period (a : Angle) (m : Nat) :=
  Exact.equal (Exact.ident.scale (Exact.wave (OpenQASM.scaleAngle (2^m) a))) Exact.ident

def emit (c : Call) : Result Op := OpenQASM.Kingston.Inst.emit (.gate c)

def index (n q : Nat) : Result (Fin n) :=
  if h : q < n then .ok ⟨q,h⟩ else .error "phase carrier outside data register"

/-- Find a simple path entirely on the allocated data wires. Both
directions must work because exchanges use both orientations. -/
def extend (g : Routing.Graph) (labels : List Nat) : Nat → List Nat → Option (List Nat)
  | 0, rev => some rev.reverse
  | k+1, rev =>
    let choices := match rev with
      | [] => labels
      | q :: _ => labels.filter fun r => g.link q r && g.link r q
    choices.findSome? fun r =>
      if rev.contains r then none else extend g labels k (r :: rev)

def carriers (g : Routing.Graph) (labels : List Nat) (line : Bool) (m : Nat) :
    Result (List Nat) := do
  if !line || g.allToAll then return labels.take m
  let some path := extend g (labels.mergeSort (· ≤ ·)) m []
    | throw s!"phase synthesis needs a coupled path of {m} data wires in this placement"
  return path

def synthesize (n : Nat) (labels : List Nat) (line : Bool) (g : Routing.Graph) (a : Angle) : Result (List Op) := do
  -- Exponential circuit. Stop at 255 nonempty subsets, never infer a
  -- need for a clean wire from a resource limit.
  let some m := (List.range (min labels.length 8 + 1)).find? (period a)
    | throw "exact data-only phase synthesis exceeds eight wires"
  let qs ← carriers g labels line m
  let used ← qs.mapM (index n)
  unless used.Nodup ∧ period a used.length do throw "invalid data-only phase carriers"
  (circuit line a used).mapM emit

end LLVQM.Target.Parity
