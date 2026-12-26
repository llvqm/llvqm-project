import LLVQM.QJIT

/-! Versioned producer/consumer boundary for trusted Lean source. Only a
    successfully specialized and checked Flow crosses the data boundary. -/
namespace LLVQM.QJIT

universe u v w

structure FamilyV1 (sig : Signature.{u,v,w}) where
  family : Family sig
  workspace : Request sig → Nat
  admitRequest : Request sig → Result Unit := fun _ => .ok ()
  /-- Optional specification including readout and public slot order.
      Keep construction lazy so a rejected request never builds its graph. -/
  reference : Request sig → Option (Unit → Array Block) := fun _ => none
  /-- A separate graph for the body without the signature's readout. -/
  coherentReference : Request sig → Option (Unit → Array Block) := fun _ => none

/-- The width is the number of public bits, independent of the allocation. -/
structure EntryV1 (width : Nat) where
  circuit : Unit → Circuit (Vector Bool width)
  allocation : Nat
  admissible : Result Unit
  coherent : Bool
  reference : Option (Unit → Array Block) := none

variable {sig : Signature.{u,v,w}}

def FamilyV1.measured (e : FamilyV1 sig) (r : Request sig) :
    EntryV1 (sig.width r.T r.n r.args) :=
  ⟨fun _ => e.family.specialize r, r.n + e.workspace r, e.admitRequest r, false, e.reference r⟩

/-- Omit terminal readout. To use the body as an operator on the data
    alone, the producer must prove it restores initially zero workspace to
    zero for every data input. A graph comparison alone does not imply this. -/
def FamilyV1.coherent (e : FamilyV1 sig) (r : Request sig) : EntryV1 0 where
  circuit _ := do
    let qs ← (Vector.range r.n).mapM fun _ => qubit
    e.family.body r.T r.n r.args qs
    return #v[]
  allocation := r.n + e.workspace r
  admissible := e.admitRequest r
  coherent := true
  reference := e.coherentReference r

/-- A proof-carrying producer can specify the ordered gates, observations,
    branches and result mapping independently of the DSL compiler. -/
def EntryV1.specification {m} (e : EntryV1 m) (cfg : Config) (blocks : Array Block) : Flow :=
  { qubits := e.allocation, blocks, registers := cfg.registers.getD [⟨"out",m⟩],
    params := cfg.params, coefficients := cfg.coefficients }

def EntryV1.conforms {m} (e : EntryV1 m) (cfg : Config) (p : Checked) : Bool :=
  match e.reference with
  | none => true
  | some ref => decide (p.flow = e.specification cfg (ref ()))

private def showOp (op : Op) : String :=
  let angles := if op.angles.isEmpty then "" else s!" {op.angles}"
  let slot := if op.name == "measure" then s!" to slot {op.slot}" else ""
  s!"{op.name}{angles} {op.wires}{slot}"

private def showEdge (b : Block) : String := s!"test {b.test}, one {b.one}, zero {b.zero}"

private def blockDifference (a b : Block) : Option String :=
  let op := (a.ops.zip b.ops).zipIdx.findSome? fun ((x, y), j) =>
    if x = y then none
    else some s!", operation {j}: compiled {showOp x}, declared {showOp y}"
  if op.isSome then op
  else if a.ops.length ≠ b.ops.length then
    some s!": compiled {a.ops.length} operations, declared {b.ops.length}"
  else if a.output ≠ b.output then
    some s!": compiled output {a.output}, declared {b.output}"
  else if a ≠ b then
    some s!": compiled {showEdge a}, declared {showEdge b}"
  else none

/-- Name the first difference for the error message. `EntryV1.conforms`
    alone decides whether the two programs agree. -/
private def difference (compiled declared : Array Block) : String :=
  let pairs := (compiled.toList.zip declared.toList).zipIdx
  match pairs.findSome? fun ((a, b), i) => (blockDifference a b).map (s!" at block {i}{·}") with
  | some place => place
  | none =>
    if compiled.size = declared.size then ""
    else s!": compiled {compiled.size} blocks, declared {declared.size}"

private def EntryV1.mismatch {m} (e : EntryV1 m) (p : Checked) : String :=
  "family_v1 compiler output differs from the declared program" ++
    match e.reference with
    | none => ""
    | some ref => difference p.flow.blocks (ref ())

def EntryV1.compileWithSites {m} (e : EntryV1 m) (cfg : Config := {}) :
    Result (Checked × Array (List Site)) := do
  e.admissible
  let (p, sites) ← LLVQM.compileWithSites (e.circuit ()) cfg
  unless p.flow.qubits == e.allocation do
    throw s!"family_v1 expected {e.allocation} allocated wires, got {p.flow.qubits}"
  unless p.flow.width == m do throw "family_v1 readout width mismatch"
  unless e.conforms cfg p do throw (e.mismatch p)
  if e.coherent then
    unless p.flow.blocks.size == 1 && p.flow.blocks.all (fun b =>
      b.test == -1 && b.ops.all fun op => op.name != "measure" && op.name != "reset") do
      throw "family_v1 coherent body contains measurement, reset or control flow"
  return (p, sites)

def EntryV1.compile {m} (e : EntryV1 m) (cfg : Config := {}) : Result Checked := do
  return (← e.compileWithSites cfg).1

def FamilyV1.prepare (e : FamilyV1 sig) (r : Request sig) (cfg : Config := {}) :
    Except String (Prepared (sig.Output r.T r.n r.args)) :=
  match (e.measured r).compile cfg with
  | .error msg => .error msg
  | .ok p => .ok ⟨p, fun bits =>
    if h : p.flow.width = sig.width r.T r.n r.args then
      sig.decode r.T r.n r.args (bits.cast h)
    else .error "family_v1 readout width mismatch"⟩

end LLVQM.QJIT
