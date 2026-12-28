import Driver.JointRoute
import Driver.Sampling

/-! Deterministic and seeded physical placement. Replay depends on the
order of the shuffle, draws discarded by rejection sampling, and the
backtracking budget as well as on the seed. All plans remain untrusted. -/
namespace LLVQM.CLI.Device.Placement
open Lean

abbrev Random := StateM LegacyRng

def bits (k : Nat) : Random Nat := do
  let (word,next) := (← get).word
  set next
  return word.toNat >>> (32-k)

def draw (n : Nat) : Random Nat := do
  let k := n.log2 + 1
  repeat
    let x ← bits k
    if x < n then return x
  return 0

def shuffle (xs : Layout) : Random Layout := do
  let mut out := xs
  for i in [1:xs.size] do
    let n := xs.size + 1 - i
    out := out.swapIfInBounds (n-1) (← draw n)
  return out

def sample (n : Nat) : Random Layout := do
  let mut pool := Array.range n
  let mut out := #[]
  for i in [:n] do
    let j ← draw (n-i)
    out := out.push pool[j]!
    pool := pool.set! j pool[n-i-1]!
  return out

abbrev Neighbors := Array (Array (Nat × Nat))
abbrev Links := Array (Array Nat)
abbrev Sites := Std.HashSet Nat

structure Interactions where
  neighbors : Neighbors
  links : Links
  deriving Inhabited

def collect (ir : Json) (g : Topology) : Interactions := Id.run do
  let mut links := Array.replicate g.capacity (#[] : Array Nat)
  for (a,b) in g.edges do links := links.modify a (·.push b)
  let n := number ir "qubits"
  let mut rows := Array.replicate n ({} : Std.HashMap Nat Nat)
  if !g.full then
    for block in array ir "blocks" do
      for op in array block "ops" do
        if opName op == "barrier" then continue
        let wires := opWires op
        for x in wires do
          for y in wires do
            if x != y then rows := rows.modify x fun row => row.insert y (row.getD y 0 + 1)
  return ⟨rows.map (·.toArray),links⟩

private def choose [Ord α] (items : Array Nat) (score : Nat → α) : Nat := Id.run do
  let mut best := items[0]!
  let mut value := score best
  for item in items do
    let candidate := score item
    if compare candidate value == .gt then
      best := item
      value := candidate
  return best

private def order (ns : Neighbors) (chain : Bool) : Array (Nat × Array Nat) := Id.run do
  let mut todo := Array.range ns.size
  let mut placed : Sites := {}
  let mut out := #[]
  while !todo.isEmpty do
    let prior := fun (q : Nat) => (ns[q]!.map Prod.fst).filter placed.contains
    let q := if chain && out.isEmpty then choose todo (fun i => ns[i]!.size == 1)
      else choose todo (fun i => [(prior i).size,ns[i]!.size])
    out := out.push (q,prior q)
    todo := todo.erase q
    placed := placed.insert q
  return out

private def extend (frontier : Sites) (addr : Nat) (links : Links) (used : Sites) :=
  (links[addr]!.foldl (fun xs x => if used.contains x then xs else xs.insert x) frontier).erase addr

private partial def embed (g : Interactions) (tasks : Array (Nat × Array Nat)) (tie : Layout)
    (labels : Layout) (taken frontier : Sites) (limit : Nat) : Option Layout × Nat := Id.run do
  let some (q,placed) := tasks[taken.size]? | return (some labels,limit)
  let pool := if taken.isEmpty then Array.range g.links.size else frontier.toArray
  let pool := pool.filter fun a => placed.all fun i => g.links[labels[i]!]!.contains a
  let need := g.neighbors[q]!.size - placed.size
  let mut remaining := limit
  for a in pool.qsort (fun x y => tie[x]! < tie[y]!) do
    if remaining == 0 then break
    remaining := remaining - 1
    if (g.links[a]!.filter (!taken.contains ·)).size < need then continue
    let used := taken.insert a
    let result := embed g tasks tie (labels.set! q a) used (extend frontier a g.links used) remaining
    if result.1.isSome then return result
    remaining := result.2
  return (none,remaining)

def layout (g : Interactions) (tie : Layout) (extended : Bool) : Layout := Id.run do
  let n := g.neighbors.size
  let degree := g.neighbors.foldl (fun m xs => max m xs.size) 0
  let mut labels := Array.replicate n g.links.size
  if degree > 0 && g.links.any (fun row => row.size >= degree) then
    let budget := max (if extended then 100000 else 2048) (32*n)
    let tasks := order g.neighbors (degree <= 2)
    if let some direct := (embed g tasks tie labels {} {} budget).1 then return direct
  let priority := g.neighbors.map (fun row => row.foldl (fun w pair => w + pair.2) 0)
  let mut todo := Array.range n
  let mut taken : Sites := {}
  let mut frontier : Sites := {}
  let mut active := Array.replicate n 0
  while !todo.isEmpty do
    let q := choose todo (fun i => [active[i]!,priority[i]!])
    let pool := if frontier.isEmpty then (Array.range g.links.size).filter (!taken.contains ·)
      else frontier.toArray
    let addr := choose pool fun x =>
      let links := g.links[x]!
      let w := g.neighbors[q]!.foldl (fun acc (i,v) => if links.contains labels[i]! then acc+v else acc) 0
      [w,(links.filter (!taken.contains ·)).size,tie.size - tie[x]!]
    labels := labels.set! q addr
    todo := todo.erase q
    taken := taken.insert addr
    frontier := extend frontier addr g.links taken
    for (i,w) in g.neighbors[q]! do active := active.modify i (· + w)
  return labels

def seeded (graph : Interactions) (full : Bool) : Random Layout := do
  if full then return ← sample graph.neighbors.size
  return layout graph (← shuffle (Array.range graph.links.size)) false

def refine (ir : Json) (g : Topology) (labels : Layout) (rules : Option Nat) : Random (Option Layout) := do
  let blocks := array ir "blocks"
  if g.full || blocks.size != 1 && oldRouting rules then return none
  let pairs := blocks.reverse.flatMap interactions
  unless canPlan labels pairs do return none
  if pairs.all (fun (x,y) => g.available.contains (labels[x]!,labels[y]!)) then return none
  let links := (g.paths (Array.range g.capacity)).moves
  let degree := links.foldl (fun m row => max m row.size) 0
  let centers := (Array.range g.capacity).filter fun i => links[i]!.size == degree
  let mut best : Option (Nat × Layout) := none
  for i in [:min 32 (12000/(labels.size*pairs.size))] do
    let mut patch := labels
    if i > 0 then
      patch := #[centers[← draw centers.size]!]
      while patch.size < labels.size do
        let frontier := patch.flatMap (fun u => links[u]!.filter (!patch.contains ·))
        if frontier.isEmpty then break
        patch := patch.push frontier[← draw frontier.size]!
      if patch.size != labels.size then continue
      if i % 2 == 1 then patch ← shuffle patch
    let search := (g.paths patch).search
    let some back := search.plan patch pairs.reverse 10 | continue
    let some next := search.plan back.layout pairs | continue
    if best.all (next.cost < ·.1) then best := some (next.cost,back.layout)
  return best.map Prod.snd

end LLVQM.CLI.Device.Placement
