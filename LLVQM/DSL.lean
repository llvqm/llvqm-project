import LLVQM.Flow

namespace LLVQM

class Readout (α : Type) where
  width : Nat
  encode : α → Vector Bool width
  decode : Vector Bool width → Option α

namespace Readout

instance : Readout Bool where
  width := 1
  encode b := #v[b]
  decode v := some v[0]

instance : Readout Unit where
  width := 0
  encode _ := #v[]
  decode _ := some ()

instance {n} : Readout (Vector Bool n) where
  width := n
  encode := id
  decode := some

variable {α β : Type} [Readout α] [Readout β]

def bits (x : α) := (encode x).toArray.toList

def ofBits (xs : List Bool) : Option α :=
  if h : xs.length = width α then decode ⟨xs.toArray, by simpa using h⟩ else none

instance : Readout (α × β) where
  width := width α + width β
  encode p := encode p.1 ++ encode p.2
  decode v := do
    let xs := v.toArray.toList
    return (← ofBits (xs.take (width α)), ← ofBits (xs.drop (width α)))

instance : Readout (Option α) where
  width := 1 + width α
  encode
    | none => Vector.replicate _ false
    | some a => #v[true] ++ encode a
  decode v := do
    let flag :: tail := v.toArray.toList | none
    if flag then return some (← ofBits tail)
    guard (tail.all (!·))
    return none

def restore (α : Type) [Readout α] (bits : List Bool) : Result α := do
  unless bits.length == width α do throw s!"expected {width α} output bits, got {bits.length}"
  let some a := ofBits (α := α) bits | throw "invalid encoded result"
  return a

end Readout

structure Qubit where
  index : Nat
  deriving BEq, Repr

/-- Measurement holds a typed continuation. It is evaluated in the compiler
    for each outcome, never in a backend. -/
inductive Circuit (α : Type) where
  | done (value : α)
  | alloc (next : Qubit → Circuit α)
  | step (op : Op) (next : Circuit α)
  | sample (wire : Nat) (next : Bool → Circuit α)
  | terminal {n : Nat} (wires : Vector Nat n) (direct : Vector Bool n = α)
  | fail (message : String)

namespace Circuit

variable {α β : Type}

private def sampleList (k : List Bool → Circuit β) : List Nat → Circuit β
  | [] => k []
  | q :: qs => .sample q fun b => sampleList (fun bs => k (b::bs)) qs

def bind (c : Circuit α) (k : α → Circuit β) : Circuit β :=
  match c with
  | .done a => k a
  | .alloc f => .alloc fun q => bind (f q) k
  | .step op next => .step op (bind next k)
  | .sample q f => .sample q fun b => bind (f b) k
  | .terminal qs direct => sampleList
    (fun bs => k (cast direct (Vector.ofFn fun i => bs[i.val]?.getD false))) qs.toArray.toList
  | .fail msg => .fail msg

instance : Monad Circuit where
  pure := .done
  bind := bind

end Circuit

def qubit : Circuit Qubit := .alloc .done
def measure (q : Qubit) : Circuit Bool := .sample q.index .done
def reset (q : Qubit) : Circuit Unit := .step ⟨"reset",[q.index],[],0⟩ (.done ())
def barrier (qs : List Qubit) : Circuit Unit :=
  .step ⟨"barrier",qs.map Qubit.index,[],0⟩ (.done ())

/-- A terminal vector is emitted as slots, with no enumeration of its values. -/
def measureAll {n} (qs : Vector Qubit n) : Circuit (Vector Bool n) :=
  .terminal (qs.map Qubit.index) rfl

def applyGate (g : Gate) (qs : List Qubit) (angles : List String := []) : Circuit Unit :=
  .step ⟨g.name, qs.map Qubit.index, angles, 0⟩ (.done ())

def gate (g : Gate) (first : Qubit) : Circuit Unit := applyGate g [first]
def cx (c q : Qubit) : Circuit Unit := applyGate .cx [c,q]

structure Config where
  maxBranches : Nat := 65536
  params : List String := []
  coefficients : Coefficients := {}
  registers : Option (List Register) := none

namespace Compiler

private structure Build where
  blocks : Array Block := #[]
  table : Std.HashMap Block Nat := {}
  slots : Nat := 0
  wires : Nat := 0
  remaining : Nat

private abbrev M := StateT Build Result

private def intern (block : Block) : M Nat := do
  let s ← get
  if let some i := s.table[block]? then return i
  let i := s.blocks.size
  set { s with blocks := s.blocks.push block, table := s.table.insert block i }
  return i

private def fresh : M Nat := do
  let s ← get
  set { s with slots := s.slots+1 }
  return s.slots

private def constant (b : Bool) : Int := if b then -2 else -1

private def expand {α : Type} [Readout α] (c : Circuit α) (n : Nat)
    (rev : List Op) : M Nat := do
  match c with
  | .done v =>
    intern { ops := rev.reverse, output := (Readout.bits v).map constant }
  | .fail msg => throw msg
  | .step op next =>
    if op.wires.any (· >= n) then throw s!"{op.name}: unallocated wire"
    expand next n (op::rev)
  | .alloc f =>
    modify fun s => { s with wires := max s.wires (n+1) }
    expand (f ⟨n⟩) (n+1) rev
  | .sample q f =>
    if q >= n then throw "measurement on unallocated wire"
    if (← get).remaining == 0 then throw "branch expansion limit exceeded; use measureAll for terminal vectors"
    modify fun s => { s with remaining := s.remaining - 1 }
    let id ← fresh
    let ops := (Op.mk "measure" [q] [] id :: rev).reverse
    let yes := f true
    let no := f false
    -- Output projections do not need a feedback branch.
    if let .done a := yes then
      if let .done b := no then
        let pairs := (Readout.bits a).zip (Readout.bits b)
        if pairs.all (fun (u,v) => u || !v) then
          let output := pairs.map fun (u,v) => if u == v then constant u else Int.ofNat id
          return ← intern {ops, output}
    let one ← expand yes n []
    let other ← expand no n []
    intern { ops, test := id, one, zero := other }
  | .terminal qs _ =>
    let mut ops := rev
    let mut out := []
    for q in qs.toArray do
      if q >= n then throw "terminal measurement on unallocated wire"
      let id ← fresh
      ops := Op.mk "measure" [q] [] id :: ops
      out := Int.ofNat id :: out
    intern {ops := ops.reverse, output := out.reverse}

end Compiler

def compile {α} [Readout α] (c : Circuit α) (cfg : Config := {}) : Result Checked := do
  let (_, s) ← (Compiler.expand c 0 []).run { remaining := cfg.maxBranches }
  let registers := cfg.registers.getD [⟨"out",Readout.width α⟩]
  if (registers.map (·.width)).sum != Readout.width α then throw "readout width mismatch"
  Flow.validate { qubits := s.wires, blocks := s.blocks, registers, params := cfg.params, coefficients := cfg.coefficients }

end LLVQM
