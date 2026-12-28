import Driver.Route

namespace LLVQM.CLI.Device.Lookahead

structure Plan where
  layout : Layout
  cost : Nat := 0
  history : Array Edges := #[]
  deriving Inhabited

/-- Keep one cheapest history per layout. Break ties in discovery order,
including ties at the cutoff, for reproducible seeded placement. -/
def plan (s : Lookahead) (start : Layout) (pairs : Edges) (beam := 16)
    (target : Option Layout := none) (tail : Edges := #[]) : Option Plan := Id.run do
  if start.isEmpty || start.any (fun x => s.dist[start[0]!]![x]! > s.graph.capacity) then return none
  let mut layouts : Array Plan := #[{layout := start}]
  let mut cache : Std.HashMap Edge (Array Edges) := {}
  for (x,y) in pairs, i in [:pairs.size] do
    let mut pool : Array Plan := #[]
    let mut indexes : Std.HashMap Layout Nat := {}
    for row in layouts do
      let u := row.layout[x]!
      let v := row.layout[y]!
      if !cache.contains (u,v) then cache := cache.insert (u,v) (s.choices u v)
      for path in cache[(u,v)]! do
        let next := applyMoves row.layout path
        let score := row.cost + path.size
        let k := indexes.getD next pool.size
        if k == pool.size then
          indexes := indexes.insert next k
          pool := pool.push ⟨next,score,row.history.push path⟩
        else if score < pool[k]!.cost then
          pool := pool.set! k ⟨next,score,row.history.push path⟩
    if pool.size > beam then
      let ahead := pairs.extract (i+1) (i+9) ++ tail
      let ranked := pool.mapIdx fun j p => (s.penalty p.layout p.cost ahead,j)
      let winners := (ranked.qsort (fun a b => a.1 < b.1 || a.1 == b.1 && a.2 < b.2)).extract 0 beam
      layouts := winners.map (fun (_,j) => pool[j]!)
    else layouts := pool
  let mut best : Option (Nat × Plan) := none
  for p in layouts do
    let score := match target with
      | some goal => p.cost + (s.wayBack p.layout goal).size
      | none => s.penalty p.layout p.cost tail
    if best.all (score < ·.1) then best := some (score,p)
  return best.map Prod.snd

end LLVQM.CLI.Device.Lookahead
