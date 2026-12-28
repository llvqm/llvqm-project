import Driver.ControlQIR

/-! Structured rendering of a checked legacy DAG. Children have smaller
indices. Index zero in the parent table denotes the virtual exit. -/
namespace LLVQM.CLI.Structured
open Lean

private inductive Work where
  | segment (index stop : Nat) (rows : Array Json)
  | first (slot second join stop : Nat) (rows : Array Json)
  | second (slot join stop : Nat) (rows first : Array Json)
  deriving Inhabited

def schedule (r : Runtime) (ir : Json) (rules : Option Nat := none) : IO (Array Json) := do
  let doc ← r.kernel ir "structure" [("rules",toJson rules)]
  let graph ← IO.ofExcept doc.getArr?
  let mut parents := #[0]
  for b in graph do
    if (field b "test").compress == "-1" then
      parents := parents.push 0
      continue
    let mut i := number b "one" + 1
    let mut j := number b "zero" + 1
    require (i < parents.size && j < parents.size) "invalid control graph"
    while i != j do
      if i > j then i := parents[i]! else j := parents[j]!
    parents := parents.push i
  let mut result := #[]
  let mut visits := 0
  let mut pending : Array Work := #[.segment graph.size 0 #[]]
  while !pending.isEmpty do
    let item := pending.back!
    pending := pending.pop
    match item with
    | .segment i stop rows =>
      if i == stop then
        result := rows
        continue
      visits := visits + 1
      require (visits <= 100000) "structured output exceeds 100000 block visits"
      let node := graph[i-1]!
      let rows := rows.push (Json.mkObj [("block",field node "block")])
      let join := parents[i]!
      if let .ok slot := (field node "test").getNat? then
        pending := (pending.push (.first slot (number node "zero"+1) join stop rows)).push
          (.segment (number node "one"+1) join #[])
      else pending := pending.push (.segment join stop rows)
    | .first slot other join stop rows =>
      pending := (pending.push (.second slot join stop rows result)).push (.segment other join #[])
    | .second slot join stop rows first =>
      let node := Json.mkObj [("slot",toJson slot),("one",.arr first),("zero",.arr result)]
      pending := pending.push (.segment join stop (rows.push node))
  return result

inductive Action where
  | block (index : Nat)
  | branch (slot : Nat)
  | otherwise
  | finish
  deriving Inhabited

def actions (view : Array Json) : Array Action := Id.run do
  let mut result := #[]
  let mut stack : Array Json := view.reverse
  while !stack.isEmpty do
    let node := stack.back!
    stack := stack.pop
    if let .ok i := (field node "block").getNat? then result := result.push (Action.block i)
    else if node == .null then result := result.push .finish
    else if node == .bool false then result := result.push .otherwise
    else
      result := result.push (.branch (number node "slot"))
      stack := ((stack.push .null ++ (array node "zero").reverse).push (.bool false)) ++ (array node "one").reverse
  return result

end LLVQM.CLI.Structured
