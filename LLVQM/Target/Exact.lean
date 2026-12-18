import LLVQM.Target.Phase

/-! Exact sparse sums of rational multiples of exp(i(r + kπ)). Reducing k
modulo 1 only costs a sign. The zero test is sufficient, never approximate. -/
namespace LLVQM.Target.Exact
open IR

structure Term where
  weight : Rat
  rad : Rat
  pi : Rat
  deriving Repr, DecidableEq

abbrev Sum := List Term

def normal (t : Term) : Term :=
  let n := t.pi.floor
  ⟨if n % 2 = 0 then t.weight else -t.weight, t.rad, t.pi - n⟩

def insert (t : Term) : Sum → Sum
  | [] => if t.weight = 0 then [] else [t]
  | u :: us =>
    if t.rad = u.rad ∧ t.pi = u.pi then
      if t.weight + u.weight = 0 then us else {u with weight := t.weight + u.weight} :: us
    else u :: insert t us

def add (a b : Sum) := a.foldr insert b
def neg (a : Sum) := a.map fun t => {t with weight := -t.weight}
def sub (a b : Sum) := add a (neg b)

def times (t : Term) (u : Term) := normal
  ⟨t.weight * u.weight, t.rad + u.rad, t.pi + u.pi⟩

def mul (a b : Sum) := a.foldr (fun t rest => add (b.map (times t)) rest) []

def constant (q : Rat) : Sum := [⟨q,0,0⟩]
def phase (r k : Rat) : Sum := [normal ⟨1,r,k⟩]

def parts : Angle → Rat × Rat
  | [] => (0,0)
  | p :: ps =>
    let (r,k) := parts ps
    if p.symbol = "pi" then (r,k+p.factor)
    else if p.symbol = "" then (r+p.factor,k) else (r,k)

def wave (a : Angle) : Sum := phase (parts a).1 (parts a).2

/-- Materialize all four cells, keeping products of long templates linear
in the number of gates when intermediate sums stay bounded. -/
structure Small where
  a : Sum
  b : Sum
  c : Sum
  d : Sum
  deriving Repr

def Small.atBit (M : Small) (i j : Bool) : Sum :=
  if i then (if j then M.d else M.c) else (if j then M.b else M.a)

def Small.tabulate (f : Bool → Bool → Sum) : Small :=
  ⟨f false false, f false true, f true false, f true true⟩

def Small.prod (A B : Small) := tabulate fun i j =>
  add (mul (A.atBit i false) (B.atBit false j)) (mul (A.atBit i true) (B.atBit true j))

def Small.scale (z : Sum) (M : Small) := tabulate fun i j => mul z (M.atBit i j)

def equal (A B : Small) : Bool :=
  [false,true].all fun i => [false,true].all fun j => (sub (A.atBit i j) (B.atBit i j)).isEmpty

def one : Sum := constant 1
def ident : Small := ⟨one, [], [], one⟩
def x : Small := ⟨[], one, one, []⟩
def z : Small := ⟨one, [], [], neg one⟩
def halfRoot : Sum := mul (constant (1/2)) (add (phase 0 (1/4)) (phase 0 (-1/4)))
def h : Small := ⟨halfRoot, halfRoot, halfRoot, neg halfRoot⟩

def p (a : Angle) : Small := ⟨one, [], [], wave a⟩
def rz (a : Angle) : Small :=
  ⟨wave (OpenQASM.scaleAngle (-1/2) a), [], [], wave (OpenQASM.scaleAngle (1/2) a)⟩
def rx (a : Angle) := (h.prod (rz a)).prod h
def ry (a : Angle) : Small :=
  let f := wave (OpenQASM.scaleAngle (1/2) a)
  let b := wave (OpenQASM.scaleAngle (-1/2) a)
  let c := mul (add f b) (constant (1/2))
  let s := mul (mul (sub b f) (phase 0 (1/2))) (constant (1/2))
  ⟨c,neg s,s,c⟩

abbrev Bits := Bool × Bool

structure Pair where
  a : Small
  b : Small
  c : Small
  d : Small
  deriving Repr

namespace Pair

def cell (A : Pair) (i j : Bits) :=
  (if i.1 then (if j.1 then A.d else A.c) else (if j.1 then A.b else A.a)).atBit i.2 j.2

def tabulate (f : Bits → Bits → Sum) : Pair :=
  let block := fun i j => Small.tabulate fun k l => f (i,k) (j,l)
  ⟨block false false, block false true, block true false, block true true⟩

def prod (A B : Pair) := tabulate fun i j =>
  let t := fun k => mul (A.cell i k) (B.cell k j)
  add (add (t (true,true)) (t (true,false))) (add (t (false,true)) (t (false,false)))

def scale (k : Sum) (M : Pair) := tabulate fun i j => mul k (M.cell i j)

def same (A B : Pair) := equal A.a B.a && equal A.b B.b && equal A.c B.c && equal A.d B.d

def left (v : Small) := tabulate fun i j =>
  if i.2 = j.2 then v.atBit i.1 j.1 else []

def right (v : Small) := tabulate fun i j =>
  if i.1 = j.1 then v.atBit i.2 j.2 else []

def control (v : Small) := tabulate fun i j =>
  if i.1 = j.1 then (if i.1 then v else ident).atBit i.2 j.2 else []

def reverse (A : Pair) := tabulate fun i j => A.cell i.swap j.swap

def cx := control x
def cz := control z
def swap := (cx.prod cx.reverse).prod cx

/-- The argument is 2π times the ZZ angle in turns. -/
def zz (a : Angle) := (cx.prod (right (rz a))).prod cx

end Pair

end LLVQM.Target.Exact
