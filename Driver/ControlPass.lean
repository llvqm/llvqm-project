import Driver.Circuit

/-! Portable control rewrites. Only total classical primitives with
explicit arguments can be removed or hoisted. A measurement, reset or
host call is never inferred to be pure from its output type. -/
namespace LLVQM.CLI.ControlPass
open Lean

def edges (term : Json) : Array (String × Json) :=
  #["edge", "one", "zero"].filterMap fun key =>
    (term.getObjVal? key).toOption.map (key, ·)

private abbrev Blocks := Std.HashMap Nat Json
private abbrev Values := Std.HashMap String Json

private def lit (v : Json) := if (v.getObjVal? "ref").isOk then Json.null else v
private def ref (name : String) := Json.mkObj [("ref", .str name)]
private def bit (v : Bool) := Json.mkObj [("bool", .bool v)]
private def subst (env : Values) (arg : Json) :=
  match env[string arg "ref"]? with
  | none | some .null => arg
  | some value => value

private def fold (op : String) (args : Array Json) : Json := Id.run do
  if args.any (lit · == .null) then return .null
  let a := args[0]!
  let b := args[1]?.getD .null
  let x := boolean a "bool"
  let y := boolean b "bool"
  match op with
  | "select" => return if x then b else args[2]!
  | "eq" => return bit (a == b)
  | "not" => return bit (!x)
  | "and" => return bit (x && y)
  | "or" => return bit (x || y)
  | "xor" => return bit (x != y)
  | _ =>
    if args.any fun arg => (string arg "nat").length > 256 then return .null
    let some u := (string a "nat").toNat? | return .null
    let some v := (string b "nat").toNat? | return .null
    if op == "lt" then return bit (u < v)
    let value ← match op with
      | "add" => pure (u + v)
      | "sub" => pure (u - v)
      | "mul" => pure (u * v)
      | _ => return .null
    return Json.mkObj [("nat", .str (toString value))]

/-- Once reached, a slot can change only from a literal to unknown. -/
private def propagate (ir : Json) (blocks : Blocks) : Blocks := Id.run do
  let entry := number ir "entry"
  let mut incoming : Std.HashMap Nat (Array Json) := {}
  incoming := incoming.insert entry (Array.replicate (array ir "inputs").size .null)
  let mut queue := #[entry]
  let mut queued := Std.HashSet.ofArray queue
  let mut next := 0
  let mut result : Blocks := {}
  while next < queue.size do
    let key := queue[next]!
    next := next+1
    queued := queued.erase key
    let b := blocks[key]!
    let mut env : Values := {}
    for param in array b "params", value in incoming[key]! do env := env.insert (string param "name") value
    let mut ops := #[]
    for op in array b "ops" do
      if (op.getObjVal? "args").isOk then
        let args := (array op "args").map (subst env)
        ops := ops.push (op.setObjVal! "args" (.arr args))
        env := env.insert (string op "out") (fold (string op "op") args)
      else
        if let .ok name := op.getObjValAs? String "out" then env := env.insert name .null
        ops := ops.push op
    let mut term := field b "term"
    match string term "op" with
    | "return" => term := term.setObjVal! "bits" (.arr ((array term "bits").map (subst env)))
    | "br" =>
      let cond := subst env (field term "cond")
      if (cond.getObjVal? "bool").isOk || field term "one" == field term "zero" then
        let edge := field term (if boolean cond "bool" true then "one" else "zero")
        term := Json.mkObj [("op", .str "jump"), ("edge", edge), ("_origin", field term "_origin")]
      else term := term.setObjVal! "cond" cond
    | _ => pure ()
    for (name, edge) in edges term do
      let target := number edge "target"
      let args := (array edge "args").map (subst env)
      term := term.setObjVal! name (edge.setObjVal! "args" (.arr args))
      let mut row := args.map lit
      if let some old := incoming[target]? then
        row := row.zipWith (fun x y => if x == y then x else .null) old
        if row == old then continue
      incoming := incoming.insert target row
      if !queued.contains target then
        queue := queue.push target
        queued := queued.insert target
    result := result.insert key (updateFields b [("ops", .arr ops), ("term", term)])
  return result

private abbrev Var := Nat × String

private def uses (key : Nat) (args : Array Json) : Array Var :=
  args.filterMap fun arg => (arg.getObjValAs? String "ref").toOption.map (key, ·)

private def dead (ir : Json) (blocks : Blocks) : Blocks := Id.run do
  let mut links : Std.HashMap Var (Array Var) := {}
  let mut todo := (array ir "inputs").map fun p => (number ir "entry", string p "name")
  for (key, b) in blocks do
    for op in array b "ops" do
      if (op.getObjVal? "args").isOk then
        links := links.insert (key, string op "out") (uses key (array op "args"))
    let term := field b "term"
    todo := todo ++ uses key ((array term "bits").push (field term "cond"))
    for (_, edge) in edges term do
      let target := number edge "target"
      for param in array blocks[target]! "params", arg in array edge "args" do
        if let .ok name := arg.getObjValAs? String "ref" then
          let v := (target, string param "name")
          links := links.insert v ((links[v]?.getD #[]).push (key, name))
  let mut live : Std.HashSet Var := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if !live.contains name then
      live := live.insert name
      todo := todo ++ (links[name]?.getD #[])
  let project := fun (key : Nat) (args : Array Json) =>
    ((array blocks[key]! "params").zip args).filterMap fun (p, arg) =>
      if live.contains (key, string p "name") then some arg else none
  let mut result := blocks
  for (key, b) in blocks do
    let ops := (array b "ops").filter fun op =>
      !(op.getObjVal? "args").isOk || live.contains (key, string op "out")
    let mut term := field b "term"
    for (k, edge) in edges term do
      let args := project (number edge "target") (array edge "args")
      term := term.setObjVal! k (edge.setObjVal! "args" (.arr args))
    result := result.insert key (updateFields b [("ops", .arr ops), ("term", term),
      ("params", .arr (project key (array b "params")))])
  return result

private def hoist (ir : Json) (blocks : Blocks) : Blocks := Id.run do
  let mut incoming : Std.HashMap Nat (Array (Nat × String)) := {}
  for (key, b) in blocks do
    for (k, edge) in edges (field b "term") do
      let target := number edge "target"
      incoming := incoming.insert target ((incoming[target]?.getD #[]).push (key,k))
  let mut result := blocks
  for original in array ir "blocks" do
    let id := number original "id"
    if id == number ir "entry" then continue
    let b := result[id]!
    let preds := incoming[id]?.getD #[]
    let back := (preds.filter (·.1 == id)).map Prod.snd
    let #[(preId, "edge")] := preds.filter (·.1 != id) | continue
    if back.isEmpty then continue
    let pre := result[preId]!
    let entry := field (field pre "term") "edge"
    let mut term := field b "term"
    let mut params := array b "params"
    let mut first := array entry "args"
    let mut stable : Values := {}
    let mut types : Std.HashMap String String := {}
    for p in params, arg in first, i in [:params.size] do
      let name := string p "name"
      types := types.insert name (string p "type")
      if back.all (fun k => (array (field term k) "args")[i]? == some (ref name)) then
        stable := stable.insert name arg
    let mut preOps := array pre "ops"
    let used := Std.HashSet.ofArray (((array pre "params").map (string · "name")) ++ preOps.map (string · "out"))
    let mut keep := #[]
    let mut fresh := 0
    for op in array b "ops" do
      let args := array op "args"
      if !(op.getObjVal? "args").isOk || args.any (fun x => (x.getObjVal? "ref").isOk &&
          !stable.contains (string x "ref")) then
        keep := keep.push op
        continue
      while used.contains s!"hoist{fresh}" do fresh := fresh+1
      let name := s!"hoist{fresh}"
      fresh := fresh+1
      let dst := string op "out"
      let kind := string op "op"
      let mut ty := if ["add","mul","sub"].contains kind then "Nat" else "Bool"
      if kind == "select" then
        let arg := args[1]!
        ty := types[string arg "ref"]?.getD (if (arg.getObjVal? "nat").isOk then "Nat" else "Bool")
      preOps := preOps.push (updateFields op [("out", .str name), ("args", .arr (args.map (subst stable)))])
      stable := stable.insert dst (ref name)
      types := types.insert dst ty
      params := params.push (Json.mkObj [("name", .str dst), ("type", .str ty)])
      first := first.push (ref name)
      for k in back do
        let edge := field term k
        term := term.setObjVal! k (edge.setObjVal! "args" (.arr ((array edge "args").push (ref dst))))
    let preTerm := (field pre "term").setObjVal! "edge" (entry.setObjVal! "args" (.arr first))
    result := result.insert preId (updateFields pre [("ops", .arr preOps), ("term", preTerm)])
    result := result.insert id (updateFields b [("ops", .arr keep), ("params", .arr params), ("term", term)])
  return result

def rewrite (r : Runtime) (source : Json) (stage : String) : IO (Json × Json) := do
  require (portableIR source) s!"{stage} requires a portable version 2 graph without host callbacks"
  let ir ← r.control source.compress false
  let mut blocks : Blocks := {}
  for b in array ir "blocks" do
    let id := number b "id"
    let mark := fun (i : Nat) (op : Json) => op.setObjVal! "_origin" (toJson (id,i))
    let ops := (array b "ops").mapIdx mark
    blocks := blocks.insert id (updateFields b [("ops", .arr ops), ("term", mark ops.size (field b "term"))])
  let updated ← match stage with
    | "control-const" => pure (propagate ir blocks)
    | "control-dead" => pure (dead ir blocks)
    | "control-hoist" => pure (hoist ir blocks)
    | _ => fail s!"unknown control pass {stage}"
  let mut rows := #[]
  let mut origins := #[]
  for original in array ir "blocks" do
    let some b := updated[number original "id"]? | continue
    let ops := array b "ops"
    let term := field b "term"
    origins := origins.push (Json.arr ((ops.push term).map (field · "_origin")))
    rows := rows.push (updateFields b [("ops", .arr (ops.map (without · "_origin"))),
      ("term", without term "_origin")])
  return (← r.control (ir.setObjVal! "blocks" (.arr rows)).compress false, .arr origins)

end LLVQM.CLI.ControlPass
