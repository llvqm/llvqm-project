import LLVQM.Target.Merge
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
  /-- Proposals that merge the pulses of neighboring templates. -/
  shorten : Option Merge.Strategy := none
  finish : Merge.Strategy := fun _ _ => none
  legacyJoins : Bool := false

/-- A level of d provides one-wire multiples of π/d. -/
def units (d : Nat) (a : Angle) : Result Nat := do
  let (r,k) ← coefficients [] a
  let x := k * d
  unless r = 0 ∧ x = (x.floor : Rat) do throw "no exact one-wire scalar for this phase"
  return (x.floor % (2 * d : Int)).toNat

/-- `sizes` counts the pulses of each input gate. Merged pulses are no longer
in that order, so `marks` names the input gate of each one. -/
structure Data where
  ops : List Op
  sizes : List Nat
  amount : Angle
  marks : Option (List (Nat × List Nat)) := none

def raw (backend : Backend) (n : Nat) : List Op → Result Data
  | [] => .ok ⟨[],[],zero,none⟩
  | op :: ops => do
    if fence op then throw "measurement, reset or barrier inside a coherent run"
    let emitted ← backend.expand op
    let offset ← debt backend.family op
    Exact.verify n op emitted offset
    let tail ← raw backend n ops
    return ⟨emitted ++ tail.ops, emitted.length :: tail.sizes,
      OpenQASM.addAngle offset tail.amount, none⟩

/-- Merge the pulses of a run. Every replacement is checked against the pulses
that it replaces, and its scalar is added to the residual of the run. A
strategy that fails only loses the shorter form. -/
def shorten (backend : Backend) (n : Nat) (d : Data) : Option Data := do
  let plan ← backend.shorten
  let input := (d.sizes.zipIdx.flatMap fun (k,i) => List.replicate k i).zipWith
    (fun i op => Merge.Entry.mk op i {i}) d.ops
  guard (input.map (·.op) = d.ops)
  let fuel := 64 * (input.length + 1)
  let strategy := if backend.legacyJoins then plan else Merge.bounded plan
  let s ← (Merge.run n strategy fuel ⟨[],input,d.amount⟩).toOption
  let s ← (Merge.run n backend.finish fuel ⟨[],s.tape.reverse,s.amount⟩).toOption
  let (r,k) := Exact.parts s.amount
  let amount := Angle.closed r (k - 2*((k-1)/2).ceil)
  guard (Exact.wave amount = Exact.wave s.amount)
  let out := s.tape.reverse
  let marks := out.map fun u =>
    if backend.legacyJoins then (u.source, [])
    else (u.contributors.max?.getD u.source, u.contributors.toList)
  return ⟨out.map (·.op), d.sizes, amount, some marks⟩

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

/-- The checked pulses of a group before its scalar is corrected. -/
structure Draft where
  group : Group
  plain : Data
  short : Option Data := none

def draft (backend : Backend) (n : Nat) (merge : Bool) : Group → Result Draft
  | .event op => do
    unless fence op do throw "invalid fence"
    return ⟨.event op,⟨[op],[1],zero,none⟩,none⟩
  | .run xs => do
    let d ← raw backend n xs
    return ⟨.run xs, d, if merge then shorten backend n d else none⟩

/-- The residual scalar of each coherent run. -/
def Draft.residual (d : Draft) : Option Angle :=
  match d.group with
  | .event _ => none
  | .run _ => some (d.short.getD d.plain).amount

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
  explicitZero : Bool := false

def parityFor (c : Context) (a : Angle) : Result (List Op) :=
  Parity.synthesize c.n c.labels (c.backend.family == .kingston) c.graph a

/-- Bound the aggregate expansion before performing any exact matrix checks
on the proposed corrections. A resource limit cannot justify a new wire. -/
def correctionLimit : Nat := 8192

/-- Two-wire gates, pulses and all gates. A rotation about Z is a change of
frame and no pulse. -/
structure Cost where
  double : Nat := 0
  pulses : Nat := 0
  gates : Nat := 0

def Cost.of (ops : List Op) : Cost :=
  let double := ops.countP (·.wires.length == 2)
  ⟨double, ops.countP (·.name != "rz") - double, ops.length⟩

def Cost.add (a b : Cost) : Cost := ⟨a.double+b.double, a.pulses+b.pulses, a.gates+b.gates⟩

def Cost.atMost (a b : Cost) : Bool :=
  a.double < b.double || (a.double == b.double &&
    (a.pulses < b.pulses || (a.pulses == b.pulses && a.gates ≤ b.gates)))

def correctionCost (c : Context) (a : Angle) : Result Cost := do
  if c.aux.isSome then
    -- The spare wire carries rotations or GPi pulses.
    let k := (pulses c.backend.family a c.explicitZero).length
    return ⟨0, if c.backend.family == .forte then k else 0, k⟩
  let q := c.labels.headD 0
  match c.backend.scalar q a with
  | .ok ops => return .of ops
  | .error _ =>
    let parity ← parityFor c a
    let mut cost : Cost := {}
    for op in parity do
      cost := cost.add (.of (← c.backend.expand op))
    let residual ← total c.backend.family parity
    return cost.add (.of (← c.backend.scalar q residual))

/-- A group with the pulses that will be used and the size of its correction. -/
structure Choice where
  group : Group
  data : Data
  correction : Nat

/-- Merged pulses can leave a scalar that costs more than they save. Compare
both forms together with their corrections. -/
def select (c : Context) (d : Draft) : Result Choice := do
  match d.group with
  | .event _ => return ⟨d.group,d.plain,0⟩
  | .run _ =>
    let plain := correctionCost c d.plain.amount
    match d.short with
    | none => return ⟨d.group,d.plain,(← plain).gates⟩
    | some s =>
      match correctionCost c s.amount, plain with
      | .ok a, .ok b =>
        if ((Cost.of s.ops).add a).atMost ((Cost.of d.plain.ops).add b) then
          return ⟨d.group,s,a.gates⟩
        else return ⟨d.group,d.plain,b.gates⟩
      | .ok a, .error _ => return ⟨d.group,s,a.gates⟩
      | .error _, _ => return ⟨d.group,d.plain,(← plain).gates⟩

def preflight (sizes : List Nat) : Result Nat := do
  let mut size := 0
  for k in sizes do
    size := size + k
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
  | some q => correction c.backend.family q a c.explicitZero
  | none => onData c a

def lower (c : Context) (d : Choice) : Result Segment :=
  match d.group with
  | .event _ => .ok ⟨d.group,d.data,[]⟩
  | .run _ => do return ⟨d.group, d.data, ← fixup c d.data.amount⟩

structure Trace where
  input : Block
  segments : List Segment

def Trace.emit (t : Trace) := {t.input with ops := t.segments.flatMap Segment.emit}

/-- Every emitted pulse retains the origin of its input gate. An end-of-run
correction belongs to the last gate contributing to this coherent run. -/
def Trace.origins (t : Trace) (sources : List Origin) : List Origin := Id.run do
  let mut rest := sources
  let mut out := #[]
  let mut last : Origin := ⟨0,0,[]⟩
  for seg in t.segments do
    let inputs := rest.toArray.extract 0 seg.data.sizes.length
    match seg.data.marks with
    | some marks =>
      for (i, indices) in marks do
        let point := inputs[i]?.getD last
        let all := indices.foldl (fun (acc : Std.TreeSet Nat) j =>
          acc.insert (inputs[j]?.getD point).instruction) {}
        out := out.push (if all.size > 1 then {point with contributors := all.toList} else point)
    | none =>
      for (size,i) in seg.data.sizes.zipIdx do
        out := out ++ (List.replicate size (inputs[i]?.getD last)).toArray
    last := inputs.back?.getD last
    rest := rest.drop seg.data.sizes.length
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

def draftBlock (backend : Backend) (n : Nat) (merge : Bool) (b : Block) :
    Result (Block × List Draft) := do
  return (b, ← (groups b.ops).mapM (draft backend n merge))

def selectBlock (c : Context) (b : Block × List Draft) : Result (Block × List Choice) := do
  return (b.1, ← b.2.mapM (select c))

def residuals (blocks : Array (Block × List Draft)) : List Angle :=
  blocks.toList.flatMap fun b => b.2.filterMap Draft.residual

def lowerBlock (c : Context) (block : Block × List Choice) : Result Trace := do
  let b := block.1
  let segments ← block.2.mapM (lower c)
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
    (spare : Bool := false) (rules : Nat := Routing.currentRules) : Result Output := do
  let capacity := graph.capacity
  let merge : Bool := rules ≥ 3
  let drafts ← p.flow.blocks.mapM (draftBlock backend p.flow.qubits merge)
  let debts := residuals drafts
  -- Merged pulses can cancel every residual. Then the optional wire is not used.
  let spare := spare && (!merge || debts.any (fun a => decide (a ≠ zero)))
  let plan ← allocate backend.family p.placement capacity initialZero true debts spare
  unless plan.wire.all (fun q => q < capacity && !p.placement.contains q &&
      p.flow.blocks.all (fun b => b.ops.all fun op => !op.wires.contains q)) do
    throw "phase wire overlaps data or exceeds device capacity"
  let c : Context := ⟨backend,p.flow.qubits,p.placement,plan.wire,graph,rules == 1⟩
  let chosen ← drafts.mapM (selectBlock c)
  let predicted ← preflight (chosen.toList.flatMap fun b => b.2.map (·.correction))
  let traces ← chosen.mapM (lowerBlock c)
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
    (hints : Array (List Routing.Hint)) (spare : Bool := false)
    (rules : Nat := Routing.currentRules) : Result Candidate := do
  unless (← family device) = b.family do throw "inconsistent native backend"
  let expanded ← OpenQASM.kingston p bindings false
  let routed ← Routing.route expanded device revision labels g hints
  let native ← translate b g initialZero routed.program spare rules
  return ⟨expanded,routed,native⟩

end LLVQM.Target.Native
