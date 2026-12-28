import Driver.Beam

/-! Preserve the same layout on all edges entering a join. A search
can plan consecutive common blocks together, while intervening arms
must restore the layout at the appropriate continuation. -/
namespace LLVQM.CLI.Device
open Lean

private def find (parent : Array Nat) (x : Nat) : Nat := Id.run do
  let mut r := x
  while parent[r]! != r do r := parent[r]!
  return r

private structure Joint where
  blocks : Array Json
  pairs : Array Edges
  search : Lookahead
  lookahead : Bool
  roots : Array Nat
  joins : Array Nat

private def Joint.prepare (blocks : Array Json) (p : Paths) (lookahead : Bool) : Joint := Id.run do
  let mut parent := Array.range (2*blocks.size)
  let mut joins := #[0]
  for b in blocks, i in [:blocks.size] do
    let ends := successors b
    for k in ends do
      let a := find parent (2*k)
      let v := find parent (2*i+1)
      if a != v then parent := parent.set! a v
    let mut a := ends[0]?.map (·+1) |>.getD 0
    let mut z := ends.back?.map (·+1) |>.getD 0
    while a != z do
      if a > z then a := joins[a]! else z := joins[z]!
    joins := joins.push a
  for k in [:parent.size] do
    let i := parent.size-k-1
    parent := parent.set! i (find parent i)
  return {blocks,pairs := blocks.map interactions,search := p.search,lookahead,roots := parent,joins}

private def Joint.entry (j : Joint) (i : Nat) := j.roots[2*i]!
private def Joint.exit (j : Joint) (i : Nat) := j.roots[2*i+1]!
private abbrev Placements := Std.HashMap Nat Layout

private def Joint.group (j : Joint) (layouts : Placements) (hints : Array Json) (first : Nat) :
    Array Nat := Id.run do
  let mut group := #[]
  let mut exits : Std.HashSet Nat := {}
  let mut count := 0
  let mut pos := first+1
  while pos != 0 && hints[pos-1]! == .null do
    let i := pos-1
    count := count + j.pairs[i]!.size
    let incoming := j.entry i
    let outgoing := j.exit i
    if !group.isEmpty && (count > 128 || exits.contains outgoing || layouts.contains incoming ||
        (exits.contains incoming && incoming != j.exit group.back!)) then break
    group := group.push i
    if layouts.contains outgoing then break
    exits := (exits.insert incoming).insert outgoing
    pos := j.joins[pos]!
  return group

private def Joint.ahead (j : Joint) (last : Nat) : Edges := Id.run do
  let mut tail := #[]
  let mut pos := j.joins[last+1]!
  while pos > 0 && tail.size < 8 do
    tail := tail ++ j.pairs[pos-1]!
    pos := j.joins[pos]!
  return tail.extract 0 8

private structure Row where
  hints : Array Json := #[]
  layout : Layout
  cost : Nat := 0
  offset : Nat := 0
  deriving Inhabited

private def routeRow (paths : Paths) (b : Json) (i : Nat) (start : Layout) (keep : Bool)
    (plan : Option Lookahead.Plan := none) (index := 0) : Proposal Row := do
  let mut layout := start
  let mut hints := #[]
  let mut cost := 0
  let mut offset := index
  let mut cache : Std.HashMap Edge Edges := {}
  let ops := array b "ops"
  for op in ops, k in [:ops.size] do
    let mut moves := #[]
    if let some (x,y) := interaction op then
      if let some p := plan then
        moves := p.history[offset]!
        offset := offset+1
      else
        let pair := (layout[x]!,layout[y]!)
        if let some saved := cache[pair]? then moves := saved
        else
          moves ← paths.route pair i k
          cache := cache.insert pair moves
      if keep then layout := applyMoves layout moves
      cost := cost+moves.size
    hints := hints.push (hint moves keep)
  return {hints,layout,cost,offset}

private def Joint.plan (j : Joint) (layouts : Placements) (group : Array Nat) : Proposal (Array Row) := do
  let start := layouts[j.entry group[0]!]!
  let last := group.back!
  let target := if (field j.blocks[last]! "test").compress == "-1" then none else layouts[j.exit last]?
  let pairs := group.flatMap (j.pairs[·]!)
  let tail := if target.isSome then #[] else j.ahead last
  let plan := if j.lookahead && start.size <= 24 && pairs.size <= 128 &&
      (pairs.size > 1 || (!pairs.isEmpty && (!tail.isEmpty || target.isSome)))
    then j.search.plan start pairs 16 target tail else none
  let mut rows := #[]
  let mut current := start
  let mut index := 0
  let mut cost := 0
  for i in group do
    let row ← routeRow j.search.toPaths j.blocks[i]! i current true plan index
    current := row.layout
    cost := cost + row.cost
    index := row.offset
    rows := rows.push row
  if let some goal := target then
    let back := j.search.wayBack current goal
    cost := cost + back.size
    if group.size == 1 && start == goal && cost != 0 then
      let single ← routeRow j.search.toPaths j.blocks[last]! last start false
      if 2*single.cost <= cost then return #[single]
    let row := rows.back!
    let hints := if back.isEmpty then row.hints else row.hints.push (hint back true)
    rows := rows.pop.push {row with layout := goal, hints}
  return rows

private def Joint.propose (j : Joint) : Proposal (Array Json) := do
  let mut layouts : Placements := {}
  let mut hints := Array.replicate j.blocks.size Json.null
  layouts := layouts.insert (j.entry (j.blocks.size-1)) j.search.labels
  for n in [:j.blocks.size] do
    let first := j.blocks.size-n-1
    if hints[first]! != .null then continue
    let group := j.group layouts hints first
    let rows ← j.plan layouts group
    for i in group, row in rows do
      hints := hints.set! i (.arr row.hints)
      if (field j.blocks[i]! "test").compress != "-1" then layouts := layouts.insert (j.exit i) row.layout
      if i != group.back! then layouts := layouts.insert (j.entry (j.joins[i+1]!-1)) row.layout
  return hints

def oldRouting (rules : Option Nat) := rules == some 1 || rules == some 2

def propose (ir : Json) (p : Paths) (retain lookahead : Bool) (rules : Option Nat := none) :
    Proposal (Array Json) := do
  let blocks := array ir "blocks"
  if retain && !p.graph.full && !oldRouting rules then return ← (Joint.prepare blocks p lookahead).propose
  let mut result := #[]
  for b in blocks, i in [:blocks.size] do
    let keep := retain && (field b "test").compress == "-1"
    let pairs := interactions b
    let planned := if keep && lookahead && !p.graph.full && canPlan p.labels pairs then
        p.search.plan p.labels pairs
      else none
    result := result.push (.arr (← routeRow p b i p.labels keep planned).hints)
  return result

end LLVQM.CLI.Device
