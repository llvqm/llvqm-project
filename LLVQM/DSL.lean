import LLVQM.Flow
import Lean.Elab.Term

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

/-- A reference to one of the final n measurements, or an already known bit. -/
inductive ReadoutBit (n : Nat) where
  | measured (index : Fin n)
  | fixed (value : Bool)

/-- Static source coordinates never enter the portable or device IR. -/
abbrev Site := String × Nat × Nat
def nowhere : Site := ("",0,0)

open Lean Elab Term in
elab "llvqmSite%" : term => do
  let some pos := (← getRef).getPos? | return toExpr ("", 0, 0)
  let p := (← getFileMap).toPosition pos
  return toExpr ((← getFileName), p.line, p.column+1)

/-- Measurement holds a typed continuation. It is evaluated in the compiler
    for each outcome, never in a backend. -/
inductive Circuit (α : Type) where
  | done (value : α)
  | alloc (next : Qubit → Circuit α)
  | step (op : Op) (next : Circuit α) (site : Site := nowhere)
  | sample (wire : Nat) (next : Bool → Circuit α) (site : Site := nowhere)
  | terminal {n m : Nat} (wires : Vector Nat n) (layout : Vector (ReadoutBit n) m)
      (direct : Vector Bool m = α) (site : Site := nowhere)
  | fail (message : String)

namespace Circuit

variable {α β : Type}

private def sampleVector (site : Site) : {n : Nat} → Vector Nat n → (Vector Bool n → Circuit β) → Circuit β
  | 0, _, k => k #v[]
  | n+1, qs, k => .sample qs[0] (fun b =>
    sampleVector site qs.tail fun bs => k ((#v[b] ++ bs).cast (Nat.add_comm 1 n))) site

def bind (c : Circuit α) (k : α → Circuit β) : Circuit β :=
  match c with
  | .done a => k a
  | .alloc f => .alloc fun q => bind (f q) k
  | .step op next site => .step op (bind next k) site
  | .sample q f site => .sample q (fun b => bind (f b) k) site
  | .terminal qs layout direct site => sampleVector site qs fun bs =>
    k (cast direct (layout.map fun
      | .measured i => bs.get i
      | .fixed b => b))
  | .fail msg => .fail msg

instance : Monad Circuit where
  pure := .done
  bind := bind

end Circuit

def qubit : Circuit Qubit := .alloc .done
def measure (q : Qubit) (site : Site := by exact llvqmSite%) : Circuit Bool :=
  .sample q.index .done site
def reset (q : Qubit) (site : Site := by exact llvqmSite%) : Circuit Unit :=
  .step ⟨"reset",[q.index],[],0⟩ (.done ()) site
def barrier (qs : List Qubit) (site : Site := by exact llvqmSite%) : Circuit Unit :=
  .step ⟨"barrier",qs.map Qubit.index,[],0⟩ (.done ()) site

/-- Measure in wire order and select public bits without inspecting their values. -/
def measureWith {n m} (qs : Vector Qubit n)
    (select : Vector (ReadoutBit n) n → Vector (ReadoutBit n) m)
    (site : Site := by exact llvqmSite%) : Circuit (Vector Bool m) :=
  .terminal (qs.map Qubit.index) (select (Vector.ofFn .measured)) rfl site

/-- A terminal vector is emitted as slots, with no enumeration of its values. -/
def measureAll {n} (qs : Vector Qubit n) (site : Site := by exact llvqmSite%) : Circuit (Vector Bool n) :=
  measureWith qs id site

def applyGate (g : Gate) (qs : List Qubit) (angles : List String := [])
    (site : Site := by exact llvqmSite%) : Circuit Unit :=
  .step ⟨g.name, qs.map Qubit.index, angles, 0⟩ (.done ()) site

def gate (g : Gate) (first : Qubit) (site : Site := by exact llvqmSite%) : Circuit Unit :=
  applyGate g [first] [] site
def cx (c q : Qubit) (site : Site := by exact llvqmSite%) : Circuit Unit :=
  applyGate .cx [c,q] [] site

structure Config where
  maxBranches : Nat := 65536
  params : List String := []
  coefficients : Coefficients := {}
  registers : Option (List Register) := none

namespace Compiler

private structure Build where
  blocks : Array Block := #[]
  sites : Array (List Site) := #[]
  table : Std.HashMap Block Nat := {}
  slots : Nat := 0
  wires : Nat := 0
  remaining : Nat

private abbrev M := StateT Build Result

private def intern (block : Block) (sites : List Site) : M Nat := do
  let s ← get
  if let some i := s.table[block]? then
    -- Shared blocks can arise at distinct call sites. Retain only a unique location.
    let merged := s.sites[i]!.zipWith (fun a b => if a == b then a else nowhere) sites
    set {s with sites := s.sites.set! i merged}
    return i
  let i := s.blocks.size
  set { s with
    blocks := s.blocks.push block
    sites := s.sites.push sites
    table := s.table.insert block i }
  return i

private def fresh : M Nat := do
  let s ← get
  set { s with slots := s.slots+1 }
  return s.slots

private def constant (b : Bool) : Int := if b then -2 else -1

def atSite (site : Site) (fallback : String) : String :=
  let (file, line, column) := site
  if file.isEmpty then fallback else s!"{file}:{line}:{column}"

private def expand {α : Type} [Readout α] (c : Circuit α) (n : Nat)
    (rev : List Op) (loc : List Site) : M Nat := do
  match c with
  | .done v =>
    intern { ops := rev.reverse, output := (Readout.bits v).map constant } loc.reverse
  | .fail msg => throw msg
  | .step op next site =>
    if op.wires.any (· >= n) then throw s!"{atSite site "gate"}: {op.name}: unallocated wire"
    expand next n (op::rev) (site::loc)
  | .alloc f =>
    modify fun s => { s with wires := max s.wires (n+1) }
    expand (f ⟨n⟩) (n+1) rev loc
  | .sample q f site =>
    if q >= n then throw s!"{atSite site "measure"}: measurement on unallocated wire"
    if (← get).remaining == 0 then throw "branch expansion limit exceeded; use measureAll for terminal vectors"
    modify fun s => { s with remaining := s.remaining - 1 }
    let id ← fresh
    let ops := (Op.mk "measure" [q] [] id :: rev).reverse
    let sites := (site::loc).reverse
    let yes := f true
    let no := f false
    -- Output projections do not need a feedback branch.
    if let .done a := yes then
      if let .done b := no then
        let pairs := (Readout.bits a).zip (Readout.bits b)
        if pairs.all (fun (u,v) => u || !v) then
          let output := pairs.map fun (u,v) => if u == v then constant u else Int.ofNat id
          return ← intern {ops, output} sites
    let one ← expand yes n [] []
    let other ← expand no n [] []
    intern { ops, test := id, one, zero := other } sites
  | .terminal qs layout _ site =>
    let measurements ← qs.mapM fun q => do
      if q >= n then throw s!"{atSite site "measure"}: terminal measurement on unallocated wire"
      return Op.mk "measure" [q] [] (← fresh)
    let output := layout.toList.map fun
      | .measured i => Int.ofNat (measurements.get i).slot
      | .fixed b => constant b
    intern {ops := rev.reverse ++ measurements.toList, output}
      (loc.reverse ++ List.replicate qs.size site)

end Compiler

def compileWithSites {α} [Readout α] (c : Circuit α) (cfg : Config := {}) :
    Result (Checked × Array (List Site)) := do
  let (_, s) ← (Compiler.expand c 0 [] []).run { remaining := cfg.maxBranches }
  let registers := cfg.registers.getD [⟨"out",Readout.width α⟩]
  if (registers.map (·.width)).sum != Readout.width α then throw "readout width mismatch"
  let flow : Flow := {
    qubits := s.wires, blocks := s.blocks, registers
    params := cfg.params, coefficients := cfg.coefficients }
  match flow.validate with
  | .ok p => return (p,s.sites)
  | .error e =>
    flow.checkWith fun i j =>
      let site := (s.sites[i]![j]?).getD nowhere
      Compiler.atSite site s!"block {i}, instruction {j}"
    throw e

def compile {α} [Readout α] (c : Circuit α) (cfg : Config := {}) : Result Checked := do
  return (← compileWithSites c cfg).1

end LLVQM
