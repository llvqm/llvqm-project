import LLVQM.Target.Parity
import LLVQM.Routing

/-! Checked lowering from routed, closed circuits. Backends propose native
templates. Proposals have no authority to change the source circuit. -/
namespace LLVQM.Target.Native
open IR Phase

structure Backend where
  family : Family
  expand : Op → Result (List Op)
  scalar : Nat → Angle → Result (List Op)

/-- A level of d provides one-wire multiples of π/d. -/
def units (d : Nat) (a : Angle) : Result Nat := do
  let (r,k) ← coefficients [] a
  let x := k * d
  unless r = 0 ∧ x = (x.floor : Rat) do throw "no exact one-wire scalar for this phase"
  return (x.floor % (2 * d : Int)).toNat

structure Data where
  ops : List Op
  sizes : List Nat
  amount : Angle

def raw (backend : Backend) (n : Nat) : List Op → Result Data
  | [] => .ok ⟨[],[],zero⟩
  | op :: ops => do
    if fence op then throw "measurement, reset or barrier inside a coherent run"
    let emitted ← backend.expand op
    let offset ← debt backend.family op
    Exact.verify n op emitted offset
    let tail ← raw backend n ops
    return ⟨emitted ++ tail.ops, emitted.length :: tail.sizes,
      OpenQASM.addAngle offset tail.amount⟩

def scalar (backend : Backend) (n q : Nat) (a : Angle) : Result (List Op) := do
  unless q < n do throw "invalid phase carrier"
  let ops ← backend.scalar q a
  let actual ← Exact.evalOne q ops
  unless Exact.equal (Exact.ident.scale (Exact.wave a)) actual do
    throw "incorrect data-only phase correction"
  return ops

inductive Group where
  | event (op : Op)
  | run (ops : List Op)

def groups (xs : List Op) : List Group :=
  xs.foldr (fun u acc =>
    if fence u then .event u :: acc
    else match acc with
      | .run ops :: rest => .run (u :: ops) :: rest
      | _ => .run [u] :: acc) []

def Group.inputs : Group → List Op
  | .event op => [op]
  | .run ops => ops

structure Segment where
  group : Group
  data : Data
  extra : List Op

def Segment.emit (s : Segment) := s.data.ops ++ s.extra

structure Context where
  backend : Backend
  n : Nat
  labels : List Nat
  aux : Option Nat
  graph : Routing.Graph

def parityFor (c : Context) (a : Angle) : Result (List Op) :=
  Parity.synthesize c.n c.labels (c.backend.family == .kingston) c.graph a

/-- Bound the aggregate expansion before performing any exact matrix checks
on the proposed corrections. A resource limit cannot justify a new wire. -/
def correctionLimit : Nat := 8192

def correctionSize (c : Context) (a : Angle) : Result Nat := do
  if c.aux.isSome then return (pulses c.backend.family a).length
  let q := c.labels.headD 0
  match c.backend.scalar q a with
  | .ok ops => return ops.length
  | .error _ =>
    let parity ← parityFor c a
    let mut size := 0
    for op in parity do
      size := size + (← c.backend.expand op).length
    let residual ← total c.backend.family parity
    return size + (← c.backend.scalar q residual).length

def preflight (c : Context) (debts : List Angle) : Result Nat := do
  let mut size := 0
  for a in debts do
    size := size + (← correctionSize c a)
    if size > correctionLimit then
      throw s!"phase synthesis requires at least {size} native correction gates (limit {correctionLimit})"
  return size

/-- Prefer the one-wire correction. A wider dyadic scalar can be checked
on data alone. Each CX occurs in a pair, so the residual of the parity
network itself lies on the backend's one-wire grid. -/
def onData (c : Context) (a : Angle) : Result (List Op) := do
  let q := c.labels.headD 0
  match scalar c.backend c.n q a with
  | .ok ops => return ops
  | .error _ =>
    let parity ← parityFor c a
    let d ← raw c.backend c.n parity
    let tail ← scalar c.backend c.n q d.amount
    return d.ops ++ tail

def fixup (c : Context) (a : Angle) : Result (List Op) :=
  match c.aux with
  | some q => correction c.backend.family q a
  | none => onData c a

def lower (c : Context) : Group → Result Segment
  | .event op => do
    unless fence op do throw "invalid fence"
    return ⟨.event op,⟨[op],[1],zero⟩,[]⟩
  | .run xs => do
    let data ← raw c.backend c.n xs
    let extra ← fixup c data.amount
    return ⟨.run xs, data, extra⟩

structure Trace where
  input : Block
  segments : List Segment

def Trace.emit (t : Trace) := {t.input with ops := t.segments.flatMap Segment.emit}

/-- Every emitted pulse retains the origin of its input gate. An end-of-run
correction belongs to the last gate contributing to this coherent run. -/
def Trace.origins (t : Trace) (sources : List Origin) : List Origin := Id.run do
  let mut rest := sources
  let mut out := #[]
  let mut last : Origin := ⟨0,0⟩
  for seg in t.segments do
    for size in seg.data.sizes do
      last := rest.headD last
      rest := rest.drop 1
      out := out ++ (List.replicate size last).toArray
    out := out ++ (List.replicate seg.extra.length last).toArray
  return out.toList

def onRegister (aux : Option Nat) (u : Op) : Bool :=
  aux.all fun q => !u.wires.contains q

/-- Operations that also have a standard, closed Flow interpretation. -/
def standardPulse (u : Op) : Bool :=
  u.name != "gpi" && u.name != "gpi2" && u.name != "zz" &&
    match u.wires with
    | [_] => (Exact.readOne u).toOption.isSome
    | [_,_] => (Exact.readTwo u).toOption.isSome
    | _ => false

/-- Check that the data operations can be recovered from the emitted
wires alone. The clean carrier has its own exact zero-column certificate. -/
def readable (c : Context) (s : Segment) : Bool :=
  let ops := s.emit.filter (onRegister c.aux)
  match s.group with
  | .event _ => decide (ops = s.emit)
  | .run _ =>
    (c.aux.isNone || decide (ops = s.data.ops)) &&
      ops.all fun u => !fence u && (decide (c.backend.family = .forte) || standardPulse u)

def lowerBlock (c : Context) (b : Block) : Result Trace := do
  let segments ← (groups b.ops).mapM (lower c)
  unless segments.flatMap (·.group.inputs) = b.ops do throw "native segmentation mismatch"
  unless segments.all (readable c) do throw "native readback does not isolate the clean phase wire"
  return ⟨b,segments⟩

structure Output where
  source : Program
  ctx : Context
  traces : Array Trace
  plan : Allocation

def Output.program (o : Output) : Program :=
  let qubits := match o.plan.wire with
    | some q => max o.source.flow.qubits (q+1)
    | none => o.source.flow.qubits
  {o.source with
    ancilla := o.plan.wire
    flow := {o.source.flow with qubits, params := [], blocks := o.traces.map Trace.emit}
    origins := o.traces.mapIdx fun i t => t.origins (o.source.origins[i]?.getD [])}

structure CorrectionStats where
  gates : Nat := 0
  two_qubit : Nat := 0
  runs : Nat := 0
  corrected : Nat := 0
  limit : Nat := correctionLimit
  deriving Lean.ToJson

/-- Count the actual appended operations across all blocks, once per run. -/
def stats (traces : Array Trace) : CorrectionStats := Id.run do
  let mut result : CorrectionStats := {}
  for t in traces do
    for s in t.segments do
      if let .run _ := s.group then
        result := { result with
          gates := result.gates + s.extra.length
          two_qubit := result.two_qubit + s.extra.countP (fun op => op.wires.length == 2)
          runs := result.runs + 1
          corrected := result.corrected + (if s.extra.isEmpty then 0 else 1) }
  return result

def translate (backend : Backend) (graph : Routing.Graph) (initialZero : Bool) (p : Program)
    (spare : Bool := false) : Result Output := do
  let capacity := graph.capacity
  let debts ← amounts backend.family p.flow
  let plan ← allocate backend.family p.placement capacity initialZero true debts spare
  unless plan.wire.all (fun q => q < capacity && !p.placement.contains q &&
      p.flow.blocks.all (fun b => b.ops.all fun op => !op.wires.contains q)) do
    throw "phase wire overlaps data or exceeds device capacity"
  let c : Context := ⟨backend,p.flow.qubits,p.placement,plan.wire,graph⟩
  let predicted ← preflight c debts
  let traces ← p.flow.blocks.mapM (lowerBlock c)
  unless (stats traces).gates = predicted do throw "phase correction size mismatch"
  return ⟨p,c,traces,plan⟩

structure Candidate where
  expanded : Checked
  routed : Routing.Routed
  native : Output

def Candidate.json (r : Candidate) : Lean.Json :=
  Lean.Json.mkObj [("program", Lean.toJson r.native.program),
    ("allocation", Lean.toJson r.native.plan),
    ("phase", Lean.toJson (stats r.native.traces)),
    ("parts", Lean.toJson r.routed.parts),
    ("expanded", Lean.toJson r.expanded.flow)]

/-- Reconstruct the route on the bound input even when all proposals came
from an external search. None of the proposed operations are trusted. -/
def compile (p : Checked) (bindings : Bindings) (b : Backend) (device revision : String)
    (labels : List Nat) (g : Routing.Graph) (initialZero : Bool)
    (hints : Array (List Routing.Hint)) (spare : Bool := false) : Result Candidate := do
  unless (← family device) = b.family do throw "inconsistent native backend"
  let expanded ← OpenQASM.kingston p bindings false
  let routed ← Routing.route expanded device revision labels g hints
  let native ← translate b g initialZero routed.program spare
  return ⟨expanded,routed,native⟩

end LLVQM.Target.Native
