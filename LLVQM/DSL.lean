import LLVQM.Flow
import Lean.Elab.Term

namespace LLVQM

class Readout (α : Type) where
  width : Nat
  encode : α → Vector Bool width
  decode : Vector Bool width → Option α
  /-- Evidence that α is a bit vector whose encoding is the vector itself.
      Only then can a terminal measurement publish its slots directly. -/
  direct : Option (PLift (∃ h : Vector Bool width = α, ∀ v, encode (cast h v) = v)) := none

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
  direct := some ⟨rfl, fun _ => rfl⟩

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

/-- One-based Unicode positions. The end is exclusive, as in the parser.
    Static source coordinates never enter the portable or device IR. -/
structure SourceRange where
  file : String
  line : Nat
  column : Nat
  endLine : Nat
  endColumn : Nat
  deriving BEq, Lean.ToJson

/-- A shared continuation can have several possible source ranges. -/
abbrev Site := List SourceRange
def nowhere : Site := []

-- Older handwritten circuits can still supply an explicit starting point.
instance : Coe (String × Nat × Nat) Site where
  coe p := if p.1.isEmpty then [] else [⟨p.1, p.2.1, p.2.2, p.2.1, p.2.2 + 1⟩]

open Lean Elab Term in
elab "llvqmSite%" : term => do
  let ref ← getRef
  let some pos := ref.getPos? | return mkConst ``nowhere
  let map ← getFileMap
  let p := map.toPosition pos
  -- Lean supplies the head identifier to an autoParam. Recover the full
  -- application using the same grammar and indentation as the caller.
  let env ← getEnv
  let input := Parser.InputContext.mk map.source (← getFileName) (fileMap := map)
  let parser := Parser.withPosition Parser.termParser
  let ctx := {env, options := ← getOptions, currNamespace := ← getCurrNamespace,
              openDecls := ← getOpenDecls : Parser.ParserModuleContext}
  let parsed := parser.fn.run input ctx (Parser.getTokenTable env) ((Parser.mkParserState map.source).setPos pos)
  let stop := if parsed.allErrors.isEmpty && !parsed.stxStack.isEmpty &&
      parsed.stxStack.back.isOfKind ``Parser.Term.app then parsed.stxStack.back.getTailPos?
    else ref.getTailPos?
  let stop := map.toPosition (stop.getD pos)
  let endColumn := if stop.line == p.line then max (p.column+2) (stop.column+1)
    else stop.column+1
  -- A bundled generator is part of the audited declaration body. Keep
  -- its coordinates stable across checkout roots, including CI workers.
  let file := (← IO.getEnv "LLVQM_DEBUG_SOURCE").getD (← getFileName)
  let mod ← getMainModule
  let relative := mod.toString.replace "." "/" ++ ".lean"
  let file := if (`LLVQM).isPrefixOf mod && file.endsWith ("/" ++ relative) then relative else file
  let span := mkApp5 (mkConst ``SourceRange.mk) (toExpr file) (toExpr p.line)
    (toExpr (p.column+1)) (toExpr stop.line) (toExpr endColumn)
  let ty := Lean.mkConst ``SourceRange
  return mkApp3 (mkConst ``List.cons [.zero]) ty span (mkApp (mkConst ``List.nil [.zero]) ty)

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

def sampleVector (site : Site) : {n : Nat} → Vector Nat n → (Vector Bool n → Circuit β) → Circuit β
  | 0, _, k => k #v[]
  | n+1, qs, k => .sample qs[0] (fun b =>
    sampleVector site qs.tail fun bs => k ((#v[b] ++ bs).cast (Nat.add_comm 1 n))) site

/-- If the result is later consumed, recover the ordinary Boolean
    continuations, including any gates and resets between measurements. -/
def sampleLog (bits : Array Bool) (k : Array Bool → Circuit β) :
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

/-! The proofs in LLVQMProofs/Source.lean follow these definitions step by
    step. Loops are structural functions with an accumulator for this reason. -/
namespace Compiler

structure Build where
  blocks : Array Block := #[]
  sites : Array (List Site) := #[]
  table : Std.HashMap Block Nat := {}
  slots : Nat := 0
  wires : Nat := 0
  remaining : Nat
  visits : Nat

abbrev M := StateT Build Result

def sharedSite (a b : Site) : Site :=
  if a.isEmpty || b.isEmpty then nowhere
  else if a == b then a else (a ++ b).eraseDups

def intern (block : Block) (sites : List Site) : M Nat := do
  let s ← get
  match s.table[block]? with
  | some i =>
    let merged := s.sites[i]!.zipWith sharedSite sites
    set {s with sites := s.sites.set! i merged}
    return i
  | none =>
    let i := s.blocks.size
    let cost := if block.test >= 0 then 1 else 0
    if cost > s.remaining then throw "branch expansion limit exceeded, increase maxBranches"
    set { s with
      remaining := s.remaining-cost
      blocks := s.blocks.push block
      sites := s.sites.push sites
      table := s.table.insert block i }
    return i

def constant (b : Bool) : Int := if b then -2 else -1

def atSite (site : Site) (fallback : String) : String :=
  match site with
  | [p] => s!"{p.file}:{p.line}:{p.column}:{p.endLine}:{p.endColumn}"
  | _ => fallback

-- Slots in a plan are path-local measurement ordinals. Global IDs are
-- allocated only once we know which continuations can share a block.
abbrev Code := List (Op × Site)

inductive Plan where
  | ret (ops : Code) (output : List Int)
  | fork (ops : Code) (slot : Nat) (yes no : Plan)
  | join (ops : Code) (slot : Nat) (yes no : Code) (rest : Plan)

def Plan.code : Plan → Code
  | .ret ops _ | .fork ops .. | .join ops .. => ops

def Plan.withCode (p : Plan) (ops : Code) : Plan :=
  match p with
  | .ret _ output => .ret ops output
  | .fork _ slot yes no => .fork ops slot yes no
  | .join _ slot yes no rest => .join ops slot yes no rest

def sameCode : Code → Code → (rev : Code := []) → Option Code
  | [], [], rev => some rev.reverse
  | (x,a) :: xs, (y,b) :: ys, rev =>
    if x == y then sameCode xs ys ((x,sharedSite a b) :: rev) else none
  | _, _, _ => none

/-- The one and zero continuations can differ in an output that is just
    the tested bit. An inverted or computed bit still needs feedback. -/
def project (slot : Nat) : List Int → List Int → (rev : List Int := []) → Option (List Int)
  | [], [], rev => some rev.reverse
  | x :: xs, y :: ys, rev =>
    if x == y then project slot xs ys (x :: rev)
    else if x == -2 && y == -1 then project slot xs ys (Int.ofNat slot :: rev)
    else none
  | _, _, _ => none

def merge (slot : Nat) : Plan → Plan → Option Plan
  | .ret a xs, .ret b ys => do
    return .ret (← sameCode a b) (← project slot xs ys)
  | .fork a i l r, .fork b j u v => do
    guard (i == j)
    return .fork (← sameCode a b) i (← merge slot l u) (← merge slot r v)
  | .join a i l r rest, .join b j u v tail => do
    guard (i == j)
    return .join (← sameCode a b) i (← sameCode l u) (← sameCode r v) (← merge slot rest tail)
  | _, _ => none

/-- Read two reversed instruction lists while they agree. -/
def commonTail : Code → Code → (shared : Code := []) → Code
  | (x,a) :: xs, (y,b) :: ys, shared =>
    if x == y then commonTail xs ys ((x,sharedSite a b) :: shared) else shared
  | _, _, shared => shared

def commonSuffix (xs ys : Code) : Code × Code × Code :=
  let shared := commonTail xs.reverse ys.reverse
  (xs.take (xs.length-shared.length), ys.take (ys.length-shared.length), shared)

/-- Factor a common suffix only across prefixes that write no results.
    Thus every output reference in the shared tail has one defining op. -/
def branch (ops : Code) (slot : Nat) (yes no : Plan) : Plan :=
  let (l,r,shared) := commonSuffix yes.code no.code
  if (l ++ r).any (fun (op,_) => op.name == "measure" || op.name == "reset") then .fork ops slot yes no
  else match merge slot (yes.withCode []) (no.withCode []) with
    | none => .fork ops slot yes no
    | some rest =>
      if l.isEmpty && r.isEmpty then rest.withCode (ops ++ shared)
      else .join ops slot l r (rest.withCode shared)

/-- A circuit that enumerates the outcomes of a terminal vector, unless they are too many. -/
def enumerate {α : Type} (visits count : Nat) (site : Site) (c : Circuit α) : Circuit α :=
  if count > (visits+1).log2 then
    .fail s!"{atSite site "measure"}: a custom Readout encodes each outcome of {count} measurements, continuation visit limit exceeded"
  else c

/-- Continue with the value of a recorded vector. It holds the first m results
    of the stream, so the later measurements need no continuations. -/
def exposeLog {α : Type} {m : Nat} (padding : Bool) (direct : Vector Bool m = α)
    (bits : Array Bool) : List (Op × Site) → Circuit α
  | [] => .done (cast direct (Vector.ofFn fun i => bits.getD i.val padding))
  | (op,site) :: rest =>
    if op.name == "measure" && bits.size < m then
      .sample (op.wires.headD 0) (fun b => exposeLog padding direct (bits.push b) rest) site
    else .step op (exposeLog padding direct bits rest) site

/-- Pass each terminal vector on as a value instead of a list of slots. -/
def expose {α : Type} (visits : Nat) : Circuit α → Circuit α
  | .done v => .done v
  | .alloc f => .alloc fun q => expose visits (f q)
  | .step op next site => .step op (expose visits next) site
  | .sample q f site => .sample q (fun b => expose visits (f b)) site
  | .terminal (n := n) qs layout direct site =>
    enumerate visits n site ((Circuit.terminal qs layout direct site).bind .done)
  | .recorded (m := m) code padding direct =>
    let measured := code.filter fun (op,_) => op.name == "measure"
    if measured.all fun (op,_) => op.wires.length == 1 then
      enumerate visits (min m measured.length) ((measured.head?.map Prod.snd).getD nowhere)
        (exposeLog padding direct #[] code)
    else .fail "invalid measure"
  | .fail msg => .fail msg

/-- Slots are published without calling the encoding. A readout has to prove
    that this is the same, otherwise its encoding receives the measured value. -/
def publish {α : Type} [Readout α] (visits : Nat) (c : Circuit α) : Circuit α :=
  if (Readout.direct (α := α)).isSome then c else expose visits c

def expand {α : Type} [Readout α] (c : Circuit α) (n id : Nat)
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
      throw s!"{atSite site "measure"}: continuation visit limit exceeded, use measureAll or measureWith. \
        In a loop with gates or resets, push each result to an Array Bool and read it only in the returned Vector.ofFn"
    modify fun s => { s with visits := s.visits - 1 }
    let ops := ((Op.mk "measure" [q] [] id, site) :: rev).reverse
    let yes ← expand (f true) n (id+1) []
    let no ← expand (f false) n (id+1) []
    return branch ops id yes no
  | .recorded (m := m) actions padding _ =>
    if let some (op,site) := actions.find? (fun (op,_) => op.wires.any (· >= n)) then
      throw s!"{atSite site op.name}: {op.name}: unallocated wire"
    let count := actions.countP (fun (op,_) => op.name == "measure")
    let output := (List.range m).map fun i =>
      if i < count then Int.ofNat (id+i) else constant padding
    return .ret (rev.reverse ++ actions) output
  | .terminal qs layout _ site =>
    if qs.toList.any (· >= n) then
      throw s!"{atSite site "measure"}: terminal measurement on unallocated wire"
    let code := (qs.toList.zipIdx id).map fun (q,slot) => (Op.mk "measure" [q] [] slot, site)
    let output := layout.toList.map fun
      | .measured i => Int.ofNat (id + i.val)
      | .fixed b => constant b
    return .ret (rev.reverse ++ code) output

/-- Reversed instructions, and the global ID of each path-local result. -/
structure Numbering where
  ops : List Op
  ids : Array Nat
  slots : Nat

def number (s : Numbering) (op : Op) : Numbering :=
  if op.name == "measure" then
    ⟨{op with slot := s.slots} :: s.ops, s.ids.push s.slots, s.slots+1⟩
  else {s with ops := op :: s.ops}

def arm (ops : Code) (dst : Nat) : M Nat := do
  if ops.isEmpty then return dst
  intern {ops := ops.map Prod.fst, test := -2, one := dst, zero := dst} (ops.map Prod.snd)

def emit (plan : Plan) (previous : Array Nat) : M Nat := do
  let s := (plan.code.map Prod.fst).foldl number ⟨[],previous,(← get).slots⟩
  modify fun b => {b with slots := s.slots}
  let code := s.ops.reverse
  let sites := plan.code.map Prod.snd
  match plan with
  | .ret _ values =>
    let output := values.map fun v => if v < 0 then v else Int.ofNat s.ids[v.toNat]!
    intern {ops := code, output} sites
  | .fork _ slot yes no =>
    let one ← emit yes s.ids
    let other ← emit no s.ids
    intern {ops := code, test := s.ids[slot]!, one, zero := other} sites
  | .join _ slot left right rest =>
    let tail ← emit rest s.ids
    let one ← arm left tail
    let other ← arm right tail
    intern {ops := code, test := s.ids[slot]!, one, zero := other} sites

def build {α} [Readout α] (c : Circuit α) : M Nat := do
  let plan ← expand (publish (← get).visits c) 0 0 []
  emit plan #[]

end Compiler

def compileWithSites {α} [Readout α] (c : Circuit α) (cfg : Config := {}) :
    Result (Checked × Array (List Site)) := do
  let (entry, s) ← (Compiler.build c).run {
    remaining := cfg.maxBranches
    visits := max 1048575 (16 * cfg.maxBranches) }
  -- Execution starts at the last block of a flow.
  unless entry + 1 == s.blocks.size do throw "internal compiler error: the entry block is not last"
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
