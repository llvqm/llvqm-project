import LLVQM.Target.Verify

/-! Shorter pulse lists for one coherent run. A strategy proposes local
replacements. Each one is checked by exact evaluation of both windows, so
a strategy has no authority over the operator or its phase. -/
namespace LLVQM.Target.Merge
open IR Phase

/-- A pulse with the position of the input gate that it belongs to. -/
structure Entry where
  op : Op
  source : Nat

/-- `tape` lists the emitted pulses, newest first. -/
structure State where
  tape : List Entry
  input : List Entry
  amount : Angle

/-- Take the pulses on `wires` out of the newest `depth` pulses of the tape.
Followed by the next input pulse they form the window that `new` replaces. -/
structure Step where
  wires : List Nat
  depth : Nat
  new : List Op
  phase : Angle := zero

abbrev Strategy := List Entry → Op → Option Step

def inside (ws : List Nat) (u : Entry) : Bool := u.op.wires.all ws.contains
def outside (ws : List Nat) (u : Entry) : Bool := u.op.wires.all fun q => !ws.contains q

/-- The window `old` is exp(i·a) times the window `new`. -/
def same (n : Nat) (support : List Nat) (old new : List Op) (a : Angle) : Result Bool := do
  match support with
  | [p] =>
    return p < n && Exact.equal (← Exact.evalOne p old) ((← Exact.evalOne p new).scale (Exact.wave a))
  | [p,q] =>
    return p < n && q < n && p != q &&
      Exact.Pair.same (← Exact.evalPair p q old) ((← Exact.evalPair p q new).scale (Exact.wave a))
  | _ => return false

def replace (n : Nat) (s : State) (u : Entry) (rest : List Entry) (t : Step) : Result State := do
  let recent := s.tape.take t.depth
  let mine := recent.filter (inside t.wires)
  let others := recent.filter (fun v => !inside t.wires v)
  unless others.all (outside t.wires) do throw "a pulse blocks this replacement"
  unless ← same n u.op.wires ((mine.reverse ++ [u]).map Entry.op) t.new t.phase do
    throw "inexact pulse replacement"
  return ⟨others ++ s.tape.drop t.depth, t.new.map (⟨·,u.source⟩) ++ rest,
    OpenQASM.addAngle s.amount t.phase⟩

def run (n : Nat) (plan : Strategy) : Nat → State → Result State
  | 0, _ => .error "pulse replacement limit"
  | fuel+1, s =>
    match s.input with
    | [] => .ok s
    | u :: rest =>
      match plan s.tape u.op with
      | none => run n plan fuel ⟨u :: s.tape, rest, s.amount⟩
      | some t => do run n plan fuel (← replace n s u rest t)

/-! Helpers for strategies. Nothing below is part of a certificate. -/

/-- Look at a bounded part of the tape. A longer distance only loses a
replacement. -/
def lookback : Nat := 4096

/-- The newest `count` pulses that touch wire `q`, with their depths. -/
def recent (q : Nat) (count : Nat) (tape : List Entry) : List (Op × Nat) :=
  go count lookback 1 tape
where
  go : Nat → Nat → Nat → List Entry → List (Op × Nat)
    | 0, _, _, _ | _, 0, _, _ | _, _, _, [] => []
    | c+1, l+1, d, u :: us =>
      if u.op.wires.contains q then (u.op,d) :: go c l (d+1) us else go (c+1) l (d+1) us

/-- An angle r + kπ. -/
structure Turn where
  r : Rat
  k : Rat
  deriving DecidableEq

namespace Turn
def angle (t : Turn) : Angle := Angle.closed t.r t.k
def add (s t : Turn) : Turn := ⟨s.r + t.r, s.k + t.k⟩
def neg (t : Turn) : Turn := ⟨-t.r, -t.k⟩
def sub (s t : Turn) : Turn := s.add t.neg
def half (t : Turn) : Turn := ⟨t.r/2, t.k/2⟩
def pi (k : Rat) : Turn := ⟨0,k⟩

/-- The approximate multiple of π. It only selects between valid forms. -/
def size (t : Turn) : Rat :=
  if t.r = 0 then t.k else t.r * (10^20) / 314159265358979323846 + t.k

/-- The representative in (-π,π] and the number of removed full turns. -/
def wrap (t : Turn) : Turn × Int :=
  let m := ((t.size - 1) / 2).ceil
  (⟨t.r, t.k - 2*m⟩, m)

def read (u : Op) : Option Turn := do
  let a ← (Exact.parameter u).toOption
  let (r,k) := Exact.parts a
  return ⟨r,k⟩
end Turn

def turnOp (name : String) (q : Nat) (t : Turn) : Op := ⟨name,[q],[t.angle.render],0⟩
def rz := turnOp "rz"

/-- Replace a rotation by its representative below half a turn. -/
def reduced (q : Nat) (a : Turn) : Option Step :=
  let (b,m) := a.wrap
  let sign := Phase.pi ((m % 2 : Int) : Rat)
  if b = Turn.pi 0 then some ⟨[],0,[],sign⟩
  else if m = 0 then none
  else some ⟨[],0,[rz q b],sign⟩

end LLVQM.Target.Merge
