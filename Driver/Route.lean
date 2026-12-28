import Driver.DeviceProfile

/-! The router proposes occupied-wire SWAP sequences. Only the separate
checker reconstructs the resulting circuit and certifies each transition. -/
namespace LLVQM.CLI.Device
open Lean

abbrev Edge := Nat × Nat
abbrev Edges := Array Edge
abbrev Layout := Array Nat

structure Obstacle where
  code : String
  detail : String
  block : Nat
  index : Nat
  deriving Inhabited

abbrev Proposal := Except Obstacle

def obstacle (code detail : String) (i j : Nat) : Obstacle := ⟨code,detail,i,j⟩

structure Topology where
  capacity : Nat
  full : Bool
  edges : Edges
  available : Std.HashSet Edge
  deriving Inhabited

def topology (profile : Json) : IO Topology := do
  let capacity := number profile "qubits"
  let coupling := field profile "coupling"
  let full := coupling == .str "all-to-all"
  let edges ← if full then pure #[] else IO.ofExcept (fromJson? (α := Edges) coupling)
  require (edges.all fun (a,b) => a < capacity && b < capacity) "invalid coupling graph"
  return {capacity,full,edges,available := Std.HashSet.ofArray edges}

def Topology.toDoc (g : Topology) :=
  Json.mkObj [("edges",if g.full then .null else toJson g.edges),("allToAll",.bool g.full),("capacity",toJson g.capacity)]

def Topology.validate (g : Topology) (labels : Layout) (count : Nat) : IO Unit := do
  require (labels.size == count && (Std.HashSet.ofArray labels).size == labels.size)
    "expected a distinct physical address for every logical wire"
  require (labels.all (· < g.capacity)) "placement exceeds device capacity"

structure Paths where
  graph : Topology
  moves : Array (Array Nat)
  labels : Layout
  reverse : Bool
  deriving Inhabited

def Topology.paths (g : Topology) (labels : Layout) (reverse := false) : Paths := Id.run do
  let used := Std.HashSet.ofArray labels
  let mut moves := Array.replicate g.capacity (#[] : Array Nat)
  for (a,b) in g.edges do
    if used.contains a && used.contains b && g.available.contains (b,a) then
      moves := moves.modify a (·.push b)
  for i in labels do
    moves := moves.modify i (·.qsort (fun a b => if reverse then a > b else a < b))
  return {graph := g,labels,reverse,moves}

def Paths.path (p : Paths) (start : Edge) : Option Edges := Id.run do
  if p.graph.full || p.graph.available.contains start then return some #[]
  let mut seen := ({} : Std.HashSet Edge).insert start
  let mut queue := #[(start,(#[] : Edges))]
  let mut head := 0
  while head < queue.size do
    let (pair,route) := queue[head]!
    head := head+1
    if p.graph.available.contains pair then return some route
    for second in [p.reverse,!p.reverse] do
      let a := if second then pair.2 else pair.1
      for b in p.moves[a]! do
        if b == pair.1 || b == pair.2 then continue
        let next := if second then (pair.1,b) else (b,pair.2)
        if seen.contains next then continue
        seen := seen.insert next
        queue := queue.push (next,route.push (a,b))
  return none

def Paths.route (p : Paths) (fromPair : Edge) (i j : Nat) : Proposal Edges := do
  if let some moves := p.path fromPair then return moves
  let pair := s!"({fromPair.1}, {fromPair.2})"
  if p.graph.available.contains (fromPair.2,fromPair.1) then
    throw (obstacle "direction" s!"only the reverse edge of {pair} exists" i j)
  throw (obstacle "disconnected" s!"no SWAP path for {pair} on these wires" i j)

def interaction (op : Json) : Option Edge := do
  guard (opName op != "barrier")
  let #[a,b] := opWires op | none
  return (a,b)

def interactions (b : Json) := (array b "ops").filterMap interaction

def applyMoves (labels : Layout) (moves : Edges) : Layout := Id.run do
  let mut result := labels
  for (a,b) in moves do result := result.swapIfInBounds (result.idxOf a) (result.idxOf b)
  return result

def hint (moves : Edges) (keep : Bool) :=
  let swaps := moves.map fun (a,b) => Json.mkObj [("a",toJson a),("b",toJson b)]
  Json.mkObj [("moves",.arr swaps),("keep",.bool (keep && !moves.isEmpty))]

def canPlan (labels : Layout) (pairs : Edges) :=
  pairs.size > 1 && pairs.size <= 128 && labels.size <= 24

structure Lookahead extends Paths where
  dist : Array (Array Nat)
  deriving Inhabited

def Paths.search (p : Paths) : Lookahead := Id.run do
  let n := p.graph.capacity
  let mut dist := Array.replicate n (#[] : Array Nat)
  for src in p.labels do
    let mut row := (Array.replicate n (n+1)).set! src 0
    let mut q := #[src]
    let mut i := 0
    while i < q.size do
      let a := q[i]!
      i := i+1
      for b in p.moves[a]! do
        if row[b]! > n then
          row := row.set! b (row[a]!+1)
          q := q.push b
    dist := dist.set! src row
  return {toPaths := p, dist}

namespace Lookahead

/-- Split each of the first three shortest paths at all candidate gate edges. -/
def choices (s : Lookahead) (a b : Nat) : Array Edges := Id.run do
  let mut stack := [(a,(#[] : Edges))]
  let mut remaining := 3
  let mut out := #[]
  let row := s.dist[b]!
  while remaining != 0 do
    let (u,edges) :: rest := stack | break
    stack := rest
    if u == b then
      for i in [:edges.size] do
        out := out.push (edges.extract 0 i ++ (edges.extract (i+1) edges.size).reverse)
      remaining := remaining-1
    else
      for v in s.moves[u]!.reverse do
        if row[v]! < row[u]! then stack := (v,edges.push (u,v)) :: stack
  return if s.reverse then out.reverse else out

def penalty (s : Lookahead) (layout : Layout) (cost : Nat) (ahead : Edges) : Nat := Id.run do
  let mut score := 12*cost
  for (u,v) in ahead, w in #[8,6,5,4,3,3,2,2] do score := score + w*s.dist[layout[u]!]![layout[v]!]!
  return score

private def tree (s : Lookahead) (ordered : Layout) : Array Nat × Array Nat := Id.run do
  let n := s.graph.capacity
  let mut parent := Array.replicate n n
  let mut order := #[]
  for root in ordered do
    if parent[root]! != n then continue
    parent := parent.set! root root
    let mut i := order.size
    order := order.push root
    while i < order.size do
      let a := order[i]!
      i := i+1
      for b in s.moves[a]! do
        if parent[b]! == n then
          parent := parent.set! b a
          order := order.push b
  return (order,parent)

private def ancestors (parent : Array Nat) (a : Nat) : Array Nat := Id.run do
  let mut path := #[a]
  while parent[path.back!]! != path.back! do path := path.push parent[path.back!]!
  return path

def wayBack (s : Lookahead) (start goal : Layout) : Edges := Id.run do
  if start == goal then return #[]
  let ordered := s.labels.qsort (· < ·)
  let edges := ordered.flatMap fun a => (s.moves[a]!.filter (a < ·)).map fun b => (a,b)
  let mut moves := #[]
  let mut layout := start
  while layout != goal do
    let mut best := none
    let mut score := 0
    for (a,b) in edges do
      let u := s.dist[goal[layout.idxOf a]!]!
      let v := s.dist[goal[layout.idxOf b]!]!
      let gain := u[a]! + v[b]! - (u[b]! + v[a]!)
      if gain > score then
        best := some (a,b)
        score := gain
    let some e := best | break
    moves := moves.push e
    layout := applyMoves layout #[e]
  let (order,parent) := tree s ordered
  for leaf in order.reverse do
    let mut down := ancestors parent leaf
    let mut up := ancestors parent layout[goal.idxOf leaf]!
    while down.size > 1 && up.size > 1 && down[down.size-2]! == up[up.size-2]! do
      down := down.pop
      up := up.pop
    let route := up ++ down.pop.reverse
    for i in [1:route.size] do
      let edge := (route[i-1]!,route[i]!)
      layout := applyMoves layout #[edge]
      moves := moves.push edge
  return moves

end Lookahead

end LLVQM.CLI.Device
