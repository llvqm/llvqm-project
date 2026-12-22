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
  -- A bundled generator is part of the audited declaration body. Keep
  -- its coordinates stable across checkout roots, including CI workers.
  let file ← getFileName
  let mod ← getMainModule
  let relative := mod.toString.replace "." "/" ++ ".lean"
  let file := if (`LLVQM).isPrefixOf mod && file.endsWith ("/" ++ relative) then relative else file
  return toExpr (file, p.line, p.column+1)

/-- Measurement holds a typed continuation. It is evaluated in the compiler
    for each outcome, never in a backend. -/
inductive Circuit (α : Type) where
  | done (value : α)
  | alloc (next : Qubit → Circuit α)
  | step (op : Op) (next : Circuit α) (site : Site := nowhere)
  | sample (wire : Nat) (next : Bool → Circuit α) (site : Site := nowhere)
  | terminal {n m : Nat} (wires : Vector Nat n) (layout : Vector (ReadoutBit n) m)
      (direct : Vector Bool m = α) (site : Site := nowhere)
  /-- A static stream, with all observations returned in order. -/
  | recorded {m : Nat} (code : List (Op × Site)) (padding : Bool)
      (direct : Vector Bool m = α)
  | fail (message : String)

namespace Circuit

variable {α β : Type}

private def sampleVector (site : Site) : {n : Nat} → Vector Nat n → (Vector Bool n → Circuit β) → Circuit β
  | 0, _, k => k #v[]
  | n+1, qs, k => .sample qs[0] (fun b =>
    sampleVector site qs.tail fun bs => k ((#v[b] ++ bs).cast (Nat.add_comm 1 n))) site

/-- If the result is later consumed, recover the ordinary Boolean
    continuations, including any gates and resets between measurements. -/
private def sampleLog (bits : Array Bool) (k : Array Bool → Circuit β) :
    List (Op × Site) → Circuit β
  | [] => k bits
  | (⟨"measure", [q], _, _⟩, site) :: rest =>
    .sample q (fun b => sampleLog (bits.push b) k rest) site
  | (op, site) :: rest => .step op (sampleLog bits k rest) site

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
  | .recorded code padding direct =>
    sampleLog #[] (fun bits => k (cast direct (Vector.ofFn fun i => bits.getD i.val padding))) code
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
  visits : Nat

private abbrev M := StateT Build Result

private def intern (block : Block) (sites : List Site) : M Nat := do
  let s ← get
  if let some i := s.table[block]? then
    -- Shared blocks can arise at distinct call sites. Retain only a unique location.
    let merged := s.sites[i]!.zipWith (fun a b => if a == b then a else nowhere) sites
    set {s with sites := s.sites.set! i merged}
    return i
  let i := s.blocks.size
  let cost := if block.test >= 0 then 1 else 0
  if cost > s.remaining then throw "branch expansion limit exceeded, increase maxBranches"
  set { s with
    remaining := s.remaining-cost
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

-- Slots in a plan are path-local measurement ordinals. Global IDs are
-- allocated only once we know which continuations can share a block.
private abbrev Code := List (Op × Site)

private inductive Plan where
  | ret (ops : Code) (output : List Int)
  | fork (ops : Code) (slot : Nat) (yes no : Plan)
  | join (ops : Code) (slot : Nat) (yes no : Code) (rest : Plan)

private def Plan.code : Plan → Code
  | .ret ops _ | .fork ops .. | .join ops .. => ops

private def Plan.withCode (p : Plan) (ops : Code) : Plan :=
  match p with
  | .ret _ output => .ret ops output
  | .fork _ slot yes no => .fork ops slot yes no
  | .join _ slot yes no rest => .join ops slot yes no rest

private def sharedSite (a b : Site) := if a == b then a else nowhere

private def sameCode (xs ys : Code) : Option Code := do
  guard (xs.length == ys.length)
  let mut common := []
  for (x,a) in xs, (y,b) in ys do
    guard (x == y)
    common := (x,sharedSite a b) :: common
  return common.reverse

/-- The one and zero continuations can differ in an output that is just
    the tested bit. An inverted or computed bit still needs feedback. -/
private def project (slot : Nat) (xs ys : List Int) : Option (List Int) := do
  guard (xs.length == ys.length)
  let mut output := []
  for x in xs, y in ys do
    if x == y then output := x :: output
    else if x == -2 && y == -1 then output := Int.ofNat slot :: output
    else failure
  return output.reverse

private def merge (slot : Nat) : Plan → Plan → Option Plan
  | .ret a xs, .ret b ys => do
    return .ret (← sameCode a b) (← project slot xs ys)
  | .fork a i l r, .fork b j u v => do
    guard (i == j)
    return .fork (← sameCode a b) i (← merge slot l u) (← merge slot r v)
  | .join a i l r rest, .join b j u v tail => do
    guard (i == j)
    return .join (← sameCode a b) i (← sameCode l u) (← sameCode r v) (← merge slot rest tail)
  | _, _ => none

private def commonSuffix (xs ys : Code) : Code × Code × Code := Id.run do
  let mut shared := []
  for (x,a) in xs.reverse, (y,b) in ys.reverse do
    if x != y then break
    shared := (x,sharedSite a b) :: shared
  return (xs.take (xs.length-shared.length), ys.take (ys.length-shared.length), shared)

/-- Factor a common suffix only across prefixes that write no results.
    Thus every output reference in the shared tail has one defining op. -/
private def branch (ops : Code) (slot : Nat) (yes no : Plan) : Plan := Id.run do
  let (l,r,shared) := commonSuffix yes.code no.code
  if !(l ++ r).any (fun (op,_) => op.name == "measure" || op.name == "reset") then
    if let some rest := merge slot (yes.withCode []) (no.withCode []) then
      if l.isEmpty && r.isEmpty then return rest.withCode (ops ++ shared)
      return .join ops slot l r (rest.withCode shared)
  return .fork ops slot yes no

private def expand {α : Type} [Readout α] (c : Circuit α) (n id : Nat)
    (rev : Code) : M Plan := do
  match c with
  | .done v =>
    return .ret rev.reverse ((Readout.bits v).map constant)
  | .fail msg => throw msg
  | .step op next site =>
    if op.wires.any (· >= n) then throw s!"{atSite site "gate"}: {op.name}: unallocated wire"
    let nextId := if op.name == "measure" then id+1 else id
    expand next n nextId ((op,site)::rev)
  | .alloc f =>
    modify fun s => { s with wires := max s.wires (n+1) }
    expand (f ⟨n⟩) (n+1) id rev
  | .sample q f site =>
    if q >= n then throw s!"{atSite site "measure"}: measurement on unallocated wire"
    if (← get).visits == 0 then
      throw s!"{atSite site "measure"}: continuation visit limit exceeded, use measureAll or measureWith"
    modify fun s => { s with visits := s.visits - 1 }
    let ops := ((Op.mk "measure" [q] [] id, site) :: rev).reverse
    let yes ← expand (f true) n (id+1) []
    let no ← expand (f false) n (id+1) []
    return branch ops id yes no
  | .recorded (m := m) actions padding _ =>
    let mut code := rev
    let mut count := 0
    for (op, site) in actions do
      if op.wires.any (· >= n) then throw s!"{atSite site op.name}: {op.name}: unallocated wire"
      code := (op, site) :: code
      if op.name == "measure" then count := count + 1
    let output := (List.range m).map fun i =>
      if i < count then Int.ofNat (id+i) else constant padding
    return .ret code.reverse output
  | .terminal qs layout _ site =>
    let mut code := rev
    for q in qs, i in [:qs.size] do
      if q >= n then throw s!"{atSite site "measure"}: terminal measurement on unallocated wire"
      code := (Op.mk "measure" [q] [] (id+i), site) :: code
    let output := layout.toList.map fun
      | .measured i => Int.ofNat (id + i.val)
      | .fixed b => constant b
    return .ret code.reverse output

private def arm (ops : Code) (dst : Nat) : M Nat := do
  if ops.isEmpty then return dst
  intern {ops := ops.map Prod.fst, test := -2, one := dst, zero := dst} (ops.map Prod.snd)

private def emit (plan : Plan) (previous : Array Nat) : M Nat := do
  let mut ids := previous
  let mut ops := []
  for (op,_) in plan.code do
    if op.name == "measure" then
      let id ← fresh
      ids := ids.push id
      ops := {op with slot := id} :: ops
    else ops := op :: ops
  let code := ops.reverse
  let sites := plan.code.map Prod.snd
  match plan with
  | .ret _ values =>
    let output := values.map fun v => if v < 0 then v else Int.ofNat ids[v.toNat]!
    intern {ops := code, output} sites
  | .fork _ slot yes no =>
    let one ← emit yes ids
    let other ← emit no ids
    intern {ops := code, test := ids[slot]!, one, zero := other} sites
  | .join _ slot left right rest =>
    let tail ← emit rest ids
    let one ← arm left tail
    let other ← arm right tail
    intern {ops := code, test := ids[slot]!, one, zero := other} sites

private def build {α} [Readout α] (c : Circuit α) : M Nat := do
  let plan ← expand c 0 0 []
  emit plan #[]

end Compiler

def compileWithSites {α} [Readout α] (c : Circuit α) (cfg : Config := {}) :
    Result (Checked × Array (List Site)) := do
  let (_, s) ← (Compiler.build c).run {
    remaining := cfg.maxBranches
    visits := max 1048575 (16 * cfg.maxBranches) }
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
