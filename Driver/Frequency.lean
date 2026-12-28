import Driver.Artifact

/-! Profile completed, failed and interrupted shots separately. A session
may make many advances, but contributes exactly one final snapshot. -/
namespace LLVQM.CLI.Frequency
open Lean

def schema := "llvqm.frequency/1"
def states := ["completed","failed","cutoff"]
abbrev Visits := Std.HashMap Nat Nat
abbrev Outcomes := Std.HashMap Address (Nat × Nat)

def sorted (bindings : IR.Bindings) : IR.Bindings :=
  bindings.mergeSort (fun x y => (compare x.1 y.1).then (compare x.2 y.2) != .gt)

def natural (value : Json) (label : String) : IO Nat := do
  let .ok n := value.getNat? | fail s!"expected a nonnegative integer for {label}"
  return n

def term (block : Json) : String :=
  if let .ok t := block.getObjVal? "term" then string t "op"
  else match (field block "test").compress with
  | "-1" => "return"
  | "-2" => "jump"
  | _ => "br"

def targets (block : Json) : Array Nat := Id.run do
  let t := field block "term"
  let dest := fun key => if t == .null then number block (if key == "edge" then "one" else key)
    else number (field t key) "target"
  match term block with
  | "br" => return #[dest "zero",dest "one"]
  | "jump" => return #[dest "edge"]
  | _ => return #[]

structure Group where
  shots : Nat := 0
  steps : Nat := 0
  visits : Visits := {}
  outcomes : Outcomes := {}
  deriving Inhabited

def Group.doc (g : Group) (ir : Json) : IO Json := do
  let mut blocks := #[]
  let mut outcomes := #[]
  let mut visits := g.visits
  let mut sites := g.outcomes
  let rows := array ir "blocks"
  for block in rows, i in [:rows.size] do
    let label := number block "id" i
    blocks := blocks.push <| Json.mkObj [("block",toJson label),("visits",toJson (visits.getD label 0))]
    visits := visits.erase label
    let ops := array block "ops"
    for j in [:ops.size+1] do
      let mut event := indexed label j
      if let some op := ops[j]? then
        if string op "op" (string op "name") != "measure" then continue
        let some wire := (opWires op)[0]? | fail "measurement has no wire"
        event := updateFields event [("kind",.str "measure"),("wire",toJson wire)]
      else
        let #[no,yes] := targets block | continue
        event := updateFields event [("kind",.str "branch"),("zeroTarget",toJson no),("oneTarget",toJson yes)]
      let (no,yes) := sites.getD (label,j) (0,0)
      sites := sites.erase (label,j)
      outcomes := outcomes.push <| updateFields event [("zero",toJson no),("one",toJson yes)]
  require (visits.isEmpty && sites.isEmpty) "execution counters disagree with the input graph"
  return Json.mkObj [("shots",toJson g.shots),("steps",toJson g.steps),("blocks",.arr blocks),("outcomes",.arr outcomes)]

def Group.add (g : Group) (result : Json) : IO Group := do
  let profile := field result "profile"
  require profile.getObj?.isOk "the interpreter did not provide counters. Rebuild LLVQM with lake build."
  let mut visits := g.visits
  let mut sites := g.outcomes
  for (id,count) in ← getAs (α := Array (Nat × Nat)) profile "visits" do
    visits := visits.insert id (visits.getD id 0 + count)
  for row in array profile "outcomes" do
    let loc := (number row "block", number row "instruction")
    let (no,yes) := sites.getD loc (0,0)
    sites := sites.insert loc (no + number row "zero", yes + number row "one")
  return {visits, outcomes := sites, shots := g.shots+1, steps := g.steps + number result "steps"}

private def checkGroup (ir : Json) (state : String) (doc : Json) : IO Visits := do
  let mut visits : Visits := {}
  let mut outcomes : Outcomes := {}
  let shots ← natural (field doc "shots") "shots"
  let steps ← natural (field doc "steps") "steps"
  for row in array doc "blocks" do
    visits := visits.insert (number row "block") (← natural (field row "visits") "visits")
  for row in array doc "outcomes" do
    let label := number row "block"
    let no ← natural (field row "zero") "outcomes"
    let yes ← natural (field row "one") "outcomes"
    let n := visits.getD label 0
    require (no+yes <= n && (state != "completed" || no+yes == n))
      s!"execution outcomes disagree with visits in block {label}"
    outcomes := outcomes.insert (label,number row "instruction") (no,yes)
  let group : Group := {shots,steps,visits,outcomes}
  Artifact.compareAt (← group.doc ir) doc ("$.frequency." ++ state)
  if state != "completed" then return visits
  let blocks := array ir "blocks"
  let entry := number ir "entry" (blocks.size-1)
  let mut incoming : Visits := (∅ : Visits).insert entry shots
  let mut edges : Std.HashMap Nat (Array Nat) := {}
  let mut total := 0
  let mut returned := 0
  for b in blocks, i in [:blocks.size] do
    let label := number b "id" i
    let count := visits.getD label 0
    let length := (array b "ops").size
    total := total + (length+1)*count
    if term b == "return" then returned := returned+count
    if term b == "fail" && count > 0 then fail s!"completed profile visits failure block {label}"
    let (no,yes) := outcomes.getD (label,length) (count,0)
    let mut reached := #[]
    for dest in targets b, n in #[no,yes] do
      incoming := incoming.insert dest (incoming.getD dest 0 + n)
      if n > 0 then reached := reached.push dest
    edges := edges.insert label reached
  require (total == steps && returned == shots && visits.toList.all (fun (k,n) => incoming.getD k 0 == n))
    "inconsistent completed execution profile: check visits, branches and step counts"
  -- Flow conservation alone also permits a disconnected cycle.
  let mut seen : Std.HashSet Nat := {}
  let mut pending := if shots > 0 then #[entry] else #[]
  while !pending.isEmpty do
    let label := pending.back!
    pending := pending.pop
    if seen.contains label then continue
    seen := seen.insert label
    pending := pending ++ edges.getD label #[]
  require (visits.toList.all fun (k,n) => seen.contains k == decide (n > 0))
    "execution profile has visits disconnected from the entry"
  return visits

def validate (r : Runtime) (doc ir : Json) (bindings : IR.Bindings) (inputs := Json.null) : IO Visits := do
  require (string doc "schema" == schema) s!"expected {schema} execution profile"
  require (string doc "ir" == (← r.irDigest ir)) "execution profile IR mismatch. Collect a profile for this checked input."
  Artifact.compareAt (toJson (sorted bindings)) (field doc "bindings") "$.frequency.bindings"
  if inputs != .null then Artifact.compareAt inputs (field doc "inputs") "$.frequency.inputs"
  require (Artifact.keys doc (["schema","origin","ir","bindings","inputs","sha256"] ++ states) &&
    string doc "origin" == "reference" && (field doc "inputs").getObj?.isOk)
    "incomplete or unknown execution profile fields"
  require (string doc "sha256" == (← r.irDigest (without doc "sha256"))) "execution profile checksum mismatch"
  let mut result := {}
  for state in states do
    let counts ← checkGroup ir state (field doc state)
    if state == "completed" then result := counts
  return result

def collect (r : Runtime) (a : Arguments) (ir inputs : Json) (bindings : IR.Bindings) : IO Json := do
  let bindings := sorted bindings
  let rows ← (a.all "--samples").mapM samples
  require (rows.isEmpty || !a.any ["--seed","--shots"]) "supply sample rows or seed and shots"
  let count ← if rows.isEmpty then a.natural "--shots" 1 else pure rows.size
  require (count > 0) "expected at least one shot"
  if a.has "--session" then
    require (!a.has "--max-steps" && (!a.has "--shots" || count == 1))
      "a session advances one shot and supplies its own step counts"
    require (count == 1) "a session accepts one sample row"
  let seed ← a.natural "--seed"
  let steps ← a.natural "--max-steps"
  let limit ← a.natural "--max-qubits" 20
  let legacy := legacyIR ir
  let width := drawCount ir
  let rng ← IO.mkRef (LegacyRng.init seed)
  let groups ← IO.mkRef (∅ : Std.HashMap String Group)
  let next ← IO.mkRef 0
  let stdin ← IO.getStdin
  let cmd : IO.Process.SpawnArgs := {
    cmd := r.exe.toString, inheritEnv := false,
    args := #["--shot-session", if legacy then "1" else "2"]}
  while (← next.get) < count do
    withChannel cmd "" fun c => do
      c.send ir.compress
      let first ← next.get
      for index in [first:count] do
        let mut xs := rows[index]?
        if legacy && xs.isNone then
          let (values,g) := LegacyRng.row width (← rng.get)
          rng.set g
          xs := some values
        let row := Json.mkObj [("seed",toJson seed),("shot",toJson (if legacy then 0 else index)),
          ("samples",toJson (← xs.mapM fun v => v.mapM floatJson))]
        if index == first then
          c.send <| (Json.mkObj [("inputs",inputs),("bindings",toJson bindings),("maxQubits",toJson limit),
            ("classicalOnly",.bool false),("traceLimit",toJson (0 : Nat)),("profile",.bool true),("row",row)]).compress
        else c.send row.compress
        let mut result ← c.receive
        if a.has "--session" then
          while string result "status" == "running" do
            let line ← stdin.getLine
            if line.isEmpty then break
            let some n := line.trimAscii.copy.toNat? | fail "expected a nonnegative step count"
            result ← c.step n
        else if a.has "--max-steps" then result ← c.step steps
        else
          while string result "status" == "running" do result ← c.step 65536
        let state ← match string result "status" with
          | "running" => pure "cutoff"
          | "returned" => pure "completed"
          | "failed" => pure "failed"
          | _ => fail "invalid reply from control interpreter"
        let totals ← groups.get
        groups.set (totals.insert state (← (totals.getD state {}).add result))
        next.set (index+1)
        -- A suspended interpreter cannot restart. Reopen it, preserving
        -- the legacy random stream and the next control shot index.
        if state == "cutoff" then break
  let mut doc := Json.mkObj [("schema",.str schema),("origin",.str "reference"),
    ("ir",.str (← r.irDigest ir)),("bindings",toJson bindings),("inputs",inputs)]
  for state in states do
    doc := doc.setObjVal! state (← ((← groups.get).getD state {}).doc ir)
  doc := doc.setObjVal! "sha256" (.str (← r.irDigest doc))
  discard (validate r doc ir bindings inputs)
  return doc

end LLVQM.CLI.Frequency
