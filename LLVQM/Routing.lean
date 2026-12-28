import LLVQM.Placement
import LLVQM.Optimize

/-! Checked routing. A proposal may insert physical exchanges before an
operation. It cannot change an operation, a result address or a branch. -/
namespace LLVQM.Routing
open Lean Placement

structure Edge where
  a : Nat
  b : Nat
  deriving FromJson, ToJson, DecidableEq, Repr

def Edge.flip (e : Edge) (i : Nat) : Nat :=
  if i = e.a then e.b else if i = e.b then e.a else i

def Edge.move (e : Edge) (layout : List Nat) := layout.map e.flip

structure Hint where
  moves : List Edge
  keep : Bool
  deriving FromJson, ToJson, Repr, Inhabited

structure Graph where
  capacity : Nat
  /-- No graph means unknown. An explicitly empty graph is disconnected. -/
  edges : Option (List (List Nat))
  allToAll : Bool
  deriving FromJson, ToJson

def Graph.link (g : Graph) (a b : Nat) : Bool :=
  a < g.capacity && b < g.capacity && a != b &&
    (g.allToAll || (g.edges.getD []).contains [a,b])

inductive Event where
  | exchange (edge : Edge)
  | execute (op : Op)
  deriving Repr, ToJson

structure Mark where
  source : Nat
  event : Event
  deriving Repr, ToJson

def Mark.emit (m : Mark) : Op :=
  match m.event with
  | .exchange e => ⟨"swap", [e.a,e.b], [], 0⟩
  | .execute op => op

def Mark.supported (g : Graph) (labels : List Nat) (m : Mark) : Bool :=
  match m.event with
  | .exchange e =>
    labels.contains e.a && labels.contains e.b && g.link e.a e.b && g.link e.b e.a
  | .execute op =>
    if op.name == "barrier" then true
    else match op.wires with
    | [a,b] => g.link a b
    | [] | [_] => true
    | _ => false

/-- Reconstruct the logical operations from the actual stream, applying
a change of coordinates only for a compiler-inserted SWAP. -/
def decode (layout : List Nat) : List Mark → List Op × List Nat
  | [] => ([], layout)
  | ⟨_, .exchange e⟩ :: rest => decode (e.move layout) rest
  | ⟨_, .execute op⟩ :: rest =>
    let (ops, final) := decode layout rest
    (renameOp layout.idxOf op :: ops, final)

def advance (layout : List Nat) (moves : List Edge) : List Nat :=
  moves.foldl (fun l e => e.move l) layout

def propose (layout : List Nat) (i : Nat) : List Op → List Hint → Result (List Mark)
  | [], [] => .ok []
  -- One more hint than operations gives the exchanges before the terminator.
  | [], [hint] =>
    if hint.keep then .ok (hint.moves.map fun e => ⟨i,.exchange e⟩)
    else .error "exchanges at the end of a block must be kept"
  | op :: ops, hint :: hints => do
    let middle := advance layout hint.moves
    let after := if hint.keep then [] else hint.moves.reverse
    let swaps := fun (xs : List Edge) => xs.map fun e => Mark.mk i (.exchange e)
    let physical := renameOp (address middle) op
    let rest ← propose (advance middle after) (i+1) ops hints
    return swaps hint.moves ++ [⟨i,.execute physical⟩] ++ swaps after ++ rest
  | _, _ => .error "wrong number of routing hints"

/-- `entry` is the layout at the start of the block. Without it the block
starts in the initial placement. -/
structure Part where
  trace : List Mark
  exit : List Nat
  entry : Option (List Nat) := none
  deriving Repr

instance : ToJson Part where
  toJson p := Json.mkObj ([("trace", toJson p.trace), ("exit", toJson p.exit)] ++
    (p.entry.map fun xs => ("entry", toJson xs)).toList)

/-- The layout in which block `i` starts. -/
def start (labels : List Nat) (parts : Array Part) (i : Nat) : List Nat :=
  ((parts[i]?).bind Part.entry).getD labels

/-- The blocks that can follow. A jump reads only its first field. -/
def next (b : Block) : List Nat :=
  if b.test = -1 then [] else if b.test = -2 then [b.one] else [b.one, b.zero]

/-- Propose the entry layouts from the hints. The first block that reaches
another one determines the layout there. The result is checked at every edge. -/
def arrange (labels : List Nat) (nodes : Array (Block × List Hint)) : Array (Option (List Nat)) := Id.run do
  let mut entries := Array.replicate nodes.size none
  for j in [0:nodes.size] do
    let i := nodes.size - 1 - j
    let (b,hints) := nodes[i]?.getD ({},[])
    let first := (entries[i]?.join).getD labels
    let final := hints.foldl (fun l h => if h.keep then advance l h.moves else l) first
    for k in next b do
      if entries[k]?.join.isNone then entries := entries.modify k fun _ => some final
  return entries.map fun xs => xs.filter (· ≠ labels)

structure Leg where
  block : Block
  hints : List Hint
  entry : Option (List Nat)

def lowerBlock (g : Graph) (labels : List Nat) (node : Leg) : Result Part := do
  let first := node.entry.getD labels
  let trace ← propose first 0 node.block.ops node.hints
  if !g.allToAll && g.edges.isNone then throw "unknown coupling graph"
  unless trace.all (Mark.supported g labels) do throw "unsupported routing edge or direction"
  let (original, final) := decode first trace
  unless original = node.block.ops do throw "routing changed the logical operation stream"
  return ⟨trace, final, node.entry⟩

structure Routed where
  program : Target.Program
  parts : Array Part
  deriving ToJson

def render (p : Checked) (device revision : String) (labels : List Nat) (parts : Array Part) :
    Target.Program :=
  let blocks := p.flow.blocks.zipWith (fun b part => {b with ops := part.trace.map Mark.emit}) parts
  {Target.identity p device revision with
    placement := labels
    flow := {p.flow with qubits := span labels, blocks}
    origins := parts.mapIdx fun i part => part.trace.map fun mark => ⟨i,mark.source,[]⟩}

/-- Every edge connects equal layouts. -/
def joined (labels : List Nat) (blocks : Array Block) (parts : Array Part) : Bool :=
  (List.range blocks.size).all fun i =>
    (next (blocks[i]?.getD {})).all fun k =>
      (parts[i]?.map Part.exit).getD labels == start labels parts k

def route (p : Checked) (device revision : String) (labels : List Nat) (g : Graph)
    (hints : Array (List Hint)) : Result Routed := do
  Placement.check p.flow labels g.capacity none
  unless hints.size = p.flow.blocks.size do throw "missing block routing hints"
  let entries := arrange labels (p.flow.blocks.zip hints)
  let nodes := p.flow.blocks.mapIdx fun i b => Leg.mk b (hints[i]?.getD []) (entries[i]?.join)
  let parts ← nodes.mapM (lowerBlock g labels)
  unless joined labels p.flow.blocks parts do throw "inconsistent routing at join"
  let program := render p device revision labels parts
  program.flow.check
  return ⟨program,parts⟩

/-- A condition may be specialized only while the corresponding fact holds.
No fact is carried over a new measurement into that same slot. -/
abbrev Facts := List (Nat × Bool)

def remaining (known : Facts) (ops : List Op) : Facts :=
  known.filter fun pair => !ops.any fun op => op.name == "measure" && op.slot == pair.1

def decideBranch (known : Facts) (b : Block) : Option Nat :=
  if b.test = -2 then some b.one
  else if b.test < 0 then none
  else ((remaining known b.ops).lookup b.test.toNat).map fun bit => if bit then b.one else b.zero


inductive Tree where
  | stop
  | done (block : Nat)
  | next (block : Nat) (tail : Tree)
  | branch (block slot : Nat) (one zero : Tree)
  deriving ToJson

/-- Specialize repeated tests with the value observed on this path. The
original blocks are referenced by index and are never duplicated in the IR. -/
def specialize (c : Flow) : Nat → Nat → Facts → Tree
  | 0, _, _ => .stop
  | fuel+1, i, known =>
    let b := c.blocks[i]?.getD {}
    let facts := remaining known b.ops
    if b.test = -1 then .done i
    else match decideBranch known b with
    | some j => .next i (specialize c fuel j facts)
    | none => .branch i b.test.toNat
        (specialize c fuel b.one ((b.test.toNat,true) :: facts))
        (specialize c fuel b.zero ((b.test.toNat,false) :: facts))

/-- The same block references as Tree, with explicit edges to shared tails.
    Successors have smaller indices. The last node is the entry. -/
structure Node where
  block : Nat
  test : Int := -1
  one : Nat := 0
  zero : Nat := 0
  deriving Inhabited, BEq, Hashable, ToJson

/-- The version of the rules for structured branches and zero phase debts,
    as recorded by the schema of a build manifest: 1 in v0.1.1, 2 in v0.1.2.
    An older version only reproduces an older proposal. The certificate and
    the proofs are the same for every version. -/
def currentRules : Nat := 4

abbrev Live := Nat → (Nat × Bool) → Bool
abbrev Memo := Std.HashMap (Nat × Facts) Nat

/-- Check the builder's memo as a certificate. Each lookup connects a
    source block under known facts to the actual index in the emitted graph.
    A destination may forget facts, but cannot introduce assumptions. -/
def nodeValid (c : Flow) (ns : Array Node) (memo : Memo) (live : Live)
    (entry : (Nat × Facts) × Nat) : Bool :=
  let ((i, f), j) := entry
  let b := c.blocks[i]?.getD {}
  let u := ns[j]?.getD default
  let link := fun (target index : Nat) (facts : Facts) =>
    memo[(target, facts.filter (live target))]? == some index
  let keep := remaining f b.ops
  decide (j < ns.size) && u.block == i &&
    (if b.test == -1 then u.test == -1 else
      match decideBranch f b with
      | some k => u.test == -2 && link k u.one keep && u.zero == u.one
      | none => u.test == b.test &&
        link b.one u.one ((b.test.toNat, true) :: keep) &&
        link b.zero u.zero ((b.test.toNat, false) :: keep))

def validView (c : Flow) (ns : Array Node) (memo : Memo) (live : Live) : Bool :=
  memo[(c.blocks.size-1, ([] : Facts))]? == some (ns.size-1) &&
    memo.toList.all (nodeValid c ns memo live)

private structure Builder where
  nodes : Array Node := #[]
  shared : Std.HashMap Node Nat := {}
  memo : Memo := {}
  left : Nat := 100000

/-- Filter the path's facts before looking up the shared suffix. -/
private def buildView (c : Flow) (live : Live) :
    Nat → Nat → Facts → StateT Builder Result Nat
  | 0, _, _ => throw "incomplete structured branch view"
  | fuel+1, i, incoming => do
    let known := incoming.filter (live i)
    if let some j := (← get).memo[(i, known)]? then return j
    if (← get).left == 0 then throw "structured branch view exceeds 100000 block visits"
    modify fun st => { st with left := st.left - 1 }
    let b := c.blocks[i]!
    let facts := remaining known b.ops
    let node : Node ← if b.test == -1 then pure { block := i } else do
      match decideBranch known b with
      | some j =>
        let tail ← buildView c live fuel j facts
        pure { block := i, test := -2, one := tail, zero := tail }
      | none =>
        let one ← buildView c live fuel b.one ((b.test.toNat, true) :: facts)
        let no ← buildView c live fuel b.zero ((b.test.toNat, false) :: facts)
        pure { block := i, test := b.test, one, zero := no }
    let st ← get
    let j := st.shared.getD node st.nodes.size
    let st := if j == st.nodes.size then
        { st with nodes := st.nodes.push node, shared := st.shared.insert node j }
      else st
    set { st with memo := st.memo.insert (i, known) j }
    return j

private structure Incoming where
  facts : Facts
  joined : Bool := false

private def arriveFacts (ins : Array (Option Incoming)) (dst : Nat) (facts : Facts) :=
  ins.modify dst fun
    | none => some { facts }
    | some prior => some { facts := prior.facts.filter (facts.contains ·), joined := true }

/-- Edges go to smaller indices, so every predecessor has contributed before
    we visit a block. Follow known tests along their feasible edge only.
    At an internal join, keep any enclosing condition common to all arrivals. -/
private def liveFacts (c : Flow) (rules : Nat) : Live := Id.run do
  let n := c.blocks.size
  let mut lastUse : Std.HashMap Nat Nat := {}
  for i in [:n] do
    let test := c.blocks[i]!.test
    if test ≥ 0 && !lastUse.contains test.toNat then
      lastUse := lastUse.insert test.toNat i
  let needed : Live := fun i f => lastUse.getD f.1 n ≤ i
  if rules == 1 then return needed
  let mut ins := (Array.replicate n (none : Option Incoming)).set! (n-1) (some { facts := [] })
  for k in [:n] do
    let i := n-1-k
    let some entry := ins[i]! | continue
    let b := c.blocks[i]!
    if b.test == -1 then continue
    let known := entry.facts.filter (needed i)
    let facts := remaining known b.ops
    match decideBranch known b with
    | some dst => ins := arriveFacts ins dst facts
    | none =>
      if b.one == b.zero then
        -- Both edges arrive at one block, which cannot know the outcome.
        ins := arriveFacts ins b.one facts
        if rules != 2 then ins := arriveFacts ins b.one facts
      else
        ins := arriveFacts ins b.one ((b.test.toNat, true) :: facts)
        ins := arriveFacts ins b.zero ((b.test.toNat, false) :: facts)
  return fun i f => needed i f && match ins[i]! with
    | some entry => !entry.joined || entry.facts.contains f
    | none => false

def proposeView (p : Checked) (rules : Nat := currentRules) : Result (Array Node × Memo × Live) := do
  let n := p.flow.blocks.size
  let live := liveFacts p.flow rules
  let (_, st) ← buildView p.flow live n (n-1) [] |>.run {}
  return (st.nodes, st.memo, live)

def structured (p : Checked) (rules : Nat := currentRules) : Result (Array Node) := do
  let (ns, memo, live) ← proposeView p rules
  unless validView p.flow ns memo live do throw "invalid structured branch certificate"
  return ns

def structuredFlow (c : Flow) (rules : Nat := currentRules) : Result (Array Node) := do
  structured (← c.validate) rules

end LLVQM.Routing
