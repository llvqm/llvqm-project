import Driver.DebugReplay

/-! Compare adjacent optimization stages and the ORC executor on one
fixed replay path. A changed region is a candidate, not a proof of cause. -/
namespace LLVQM.CLI.Debug
open Lean

def observable (events : Array Json) :=
  events.filter (fun e => !["gate","barrier"].contains (string e "kind"))

private def close (x y : Json) : IO Bool := do
  return ((← doubleValue x.compress) - (← doubleValue y.compress)).abs <= 1e-12

private def mismatch (i : Nat) (x y : Json) (fields : List String) : IO Json := do
  let mut near := false
  if ["measure","reset"].contains (string x "kind") && field x "kind" == field y "kind" &&
      fields.contains "bit" && field x "sample" == field y "sample" && field x "wire" == field y "wire" then
    near ← [x,y].allM (fun e => close (field e "sample") (field e "p1"))
  return Json.mkObj [("observation",toJson i),("fields",toJson fields),("expected",x),
    ("actual",y),("possibleRounding",toJson near)]

def difference (left right : Json) : IO Json := do
  let a := observable (array left "events")
  let b := observable (array right "events")
  for i in [:max a.size b.size] do
    let x := a[i]?.getD .null
    let y := b[i]?.getD .null
    let kind := string x "kind"
    if x == .null || y == .null || kind != string y "kind" then return ← mismatch i x y ["kind"]
    let keys := ["block","draws"] ++ match kind with
      | "measure" | "reset" => ["slot","wire","sample","bit"]
      | "branch" => ["slot","bit","next"]
      | "jump" => ["next"]
      | _ => ["bits"]
    let mut changed := keys.filter (fun key => field x key != field y key)
    if let .ok px := x.getObjVal? "p1" then
      unless ← close px (field y "p1") do changed := changed ++ ["p1"]
    if !changed.isEmpty then return ← mismatch i x y changed
  let x := field left "result"
  let y := field right "result"
  let changed := ["bits","draws","measurements","path"].filter (fun key => field x key != field y key)
  if changed.isEmpty then return .null
  mismatch a.size x y changed

private def findings (row expected actual : Json) (executors : Bool) : IO Json := do
  let issue ← difference expected actual
  if issue == .null then return .null
  let mut visited : Std.HashSet Nat := {}
  for recd in [expected,actual] do
    for e in (observable (array recd "events")).extract 0 (number issue "observation" + 1) do
      visited := visited.insert (number e "block")
  let candidates := if executors then #[] else
    (array row "changes").filter (fun e => visited.contains (number e "block"))
  let why := if boolean issue "possibleRounding" then
      "A draw lies near both probability thresholds. Floating-point rounding may contribute."
    else if executors then "The two local executors disagree for this stage."
    else if candidates.size == 1 then "One changed region lies on the observed path. Causation is unconfirmed."
    else if !candidates.isEmpty then "Several changes occurred on this path. The replay isolates the stage only."
    else "The replay isolates the observation but no individual rewrite."
  let what := if executors then "Lean vs JIT" else "previous vs current"
  return updateFields issue [("stage",field row "name"),("stageIndex",field row "index"),
    ("comparison",.str what),("candidates",.arr candidates),("explanation",.str why)]

private def edits (before after : Json) (info : SourceMap) : Array Json := Id.run do
  let left := array before "blocks"
  let right := array after "blocks"
  let mut changes := #[]
  for i in [:max left.size right.size] do
    let item := Json.mkObj [("rule",.str "external"),("block",toJson i),("originals",.arr #[])]
    if i >= left.size || i >= right.size then
      changes := changes.push (item.setObjVal! "reason" (.str "The supplied stage changes the block count."))
      continue
    let a := array left[i]! "ops"
    let b := array right[i]! "ops"
    if a != b then
      let mut start := 0
      while start < min a.size b.size && a[start]! == b[start]! do start := start+1
      let mut stop := 0
      while stop < min a.size b.size - start && a[a.size-stop-1]! == b[b.size-stop-1]! do stop := stop+1
      let mut origins := #[]
      for j in [start:a.size-stop] do origins := origins ++ info.atIndex i j
      changes := changes.push <| updateFields item [("instruction",toJson start),("originals",.arr origins),
        ("original",.arr (a.extract start (a.size-stop))),("replacement",.arr (b.extract start (b.size-stop))),
        ("reason",.str "The supplied stage changes this instruction range.")]
    let ending := ["test","one","zero","output"]
    let x := selectFields left[i]! ending
    let y := selectFields right[i]! ending
    if x != y then
      changes := changes.push <| updateFields item [("instruction",toJson a.size),
        ("originals",.arr (info.atIndex i a.size)),("original",x),("replacement",y),
        ("reason",.str "The supplied stage changes the terminator.")]
  return changes

private def externalMap (before after : Json) (info : SourceMap) (sites : Array Json) : SourceMap := Id.run do
  if !sites.isEmpty then return SourceMap.fromRows sites
  let left := array before "blocks"
  let mut measured : Std.HashMap Nat (Array Json) := {}
  for b in left, i in [:left.size] do
    for op in array b "ops", j in [:(array b "ops").size] do
      if string op "name" == "measure" then measured := measured.insert (number op "slot") (info.atIndex i j)
  let mut origins : Origins := {}
  let right := array after "blocks"
  for b in right, i in [:right.size] do
    let ops := array b "ops"
    if left[i]? == some b then
      for j in [:ops.size+1] do origins := origins.insert (i,j) (info.atIndex i j)
    else
      for op in ops, j in [:ops.size] do
        if string op "name" == "measure" then
          if let some pts := measured[number op "slot"]? then origins := origins.insert (i,j) pts
  return {origins}

structure Comparison where
  rows : Array Json := #[]
  first : Json := .null

def Comparison.inspect (c : Comparison) (r : Runtime) (p : Path) (jit : Bool)
    (name : String) (ir : Json) (info : SourceMap) (changes : Array Json)
    (event : Json := .null) (initial : Option Json := none) : IO Comparison := do
  let sites := positions (info.locations ir false)
  let path := {p with bindings := p.bindings.filter (fun (k,_) => (strings ir "params").contains k)}
  let run ← if let some recd := initial then pure recd else path.observe r ir
  let seen := observable (array run "events")
  let events := if initial.isSome then seen else seen.map (annotate sites)
  let lean := Json.mkObj [("events",.arr events),("result",field run "result")]
  let mut row := Json.mkObj [("index",toJson c.rows.size),("name",.str name),("lean",lean),
    ("hash",.str (← r.irDigest ir)),("trace",event),("changes",.arr changes)]
  let mut issues := #[]
  if let some prev := c.rows.back? then
    let diff ← findings row (field prev "lean") lean false
    if diff != .null then issues := issues.push diff
  if jit then
    let numeric ← r.kernel ir "lower" [("bindings",toJson path.bindings)]
    let result ← ORC.observe r numeric p.draws p.limit
    let result := result.setObjVal! "events" (.arr ((array result "events").map (annotate sites)))
    row := row.setObjVal! "jit" result
    let diff ← findings row lean result true
    if diff != .null then issues := issues.push diff
  row := row.setObjVal! "mismatches" (.arr issues)
  return {rows := c.rows.push row, first := if c.first != .null then c.first else issues[0]?.getD .null}

private def stages (r : Runtime) (d : Diagnostics) (ir : Json) (p : Path) (policy : Policy) :
    IO (Array Optimize.Step) := do
  if policy.level.isNone then
    let pipeline ← if let some names := policy.pipeline then pure names else defaultPasses r ir
    return ← Optimize.steps r ir pipeline
  let (_, log) ← Optimize.run r d ir policy {} p.bindings
  let mut current := ir
  let mut result := #[]
  for event in log.events do
    current ← Optimize.replay r current #[event]
    result := result.push {ir := current, event}
  return result

def comparePath (r : Runtime) (d : Diagnostics) (p : Path) (src : Json) (policy : Policy)
    (jit : Bool) (extra : Array (String × Json) := #[]) (initial : Option Json := none) : IO Json := do
  let mut ir := field src "ir"
  let mut info := SourceMap.fromRows (array src "locations")
  let mut out ← Comparison.inspect {} r p jit "input" ir info #[] .null initial
  for step in ← stages r d ir p policy do
    let name := String.intercalate " + " (passNames step.event).toList
    let next ← info.advance r ir step.ir step.event
    out ← out.inspect r p jit name step.ir next next.changes step.event
    info := {next with changes := #[]}
    ir := step.ir
  for (label, other) in extra do
    let after := field other "ir"
    require (legacyIR after) "stage comparison requires LLQIR 1"
    let changes := edits ir after info
    info := externalMap ir after info (array other "locations")
    out ← out.inspect r p jit label after info changes
    ir := after
  return Json.mkObj [("schema",.str "llvqm.comparison/1"),("matches",toJson (out.first == .null)),
    ("first",out.first),("stages",.arr out.rows),("scope",.str "one sampled path"),
    ("probabilityTolerance",.num ⟨1,12⟩)]

private def display (j : Json) :=
  match j with
  | .bool b => if b then "True" else "False"
  | .null => "None"
  | .str text => text
  | _ => j.compress

def describeComparison (report : Json) : String := Id.run do
  let heading := s!"{(array report "stages").size} stages on one sampled path"
  let issue := field report "first"
  if issue == .null then return heading ++ ". All observed results match."
  let mut rows := #[heading,s!"First mismatch at stage {number issue "stageIndex"} ({string issue "stage"}), " ++
    s!"observation {number issue "observation"}  {string issue "comparison"}"]
  for (tag,key) in [("Expected","expected"),("Observed","actual")] do
    let event := field issue key
    if event == .null then
      rows := rows.push (tag ++ "  missing event")
      continue
    let src := field event "source"
    let location := fun site => s!"{string site "file"}:{number site "line"}"
    let site := if boolean src "candidate" then "candidates " ++ String.intercalate ", " ((points src).toList.map location)
      else if src != .null then location src
      else if field event "block" != .null then s!"block {number event "block"}, instruction {number event "instruction"}"
      else "block ?, instruction ?"
    let detail := String.intercalate ", " ((strings issue "fields").toList.map (fun k => k ++ "=" ++ display (field event k)))
    rows := rows.push s!"{tag}  {site}  {string event "kind" "result"}  {detail}"
  rows := rows.push (string issue "explanation")
  for change in array issue "candidates" do
    let lines := (array change "originals").toList.filterMap (fun pt => (pt.getObjVal? "line").toOption.map Json.compress)
    let label := if lines.isEmpty then s!"block {number change "block"}" else "lines " ++ String.intercalate ", " lines
    rows := rows.push s!"  {label}  {string change "reason"}"
  return String.intercalate "\n" rows.toList

def run (r : Runtime) (d : Diagnostics) (a : Arguments) : IO UInt32 := do
  a.oneInput
  a.only ["--from","--entry","-I","-L","-l","--bind","--samples","--seed","--step","--break","--inputs",
    "--events","--max-steps","--occurrence","--wire","--line","--file","--back","--max-qubits",
    "--max-amplitudes","--offset","--diff","-O0","-O1","-O2","-O3","-Og","-Os","-Oz","--passes",
    "-mtune","--jit","--against","--json"]
  let bp ← breakpoint a
  let policy ← a.policy
  checkOption (policy.tune == "generic" || policy.level.isSome) "debug -mtune requires an optimization level such as -O3"
  let limit ← a.natural "--max-amplitudes" 256
  let offset ← a.natural "--offset"
  let src ← input r d a
  if !legacyIR (field src "ir") then
    let doc ← ControlStop.stop r a bp src
    IO.println (if a.has "--json" then doc.compress else ControlStop.describe doc)
    return 0
  checkOption (!a.any ["--inputs","--events","--max-steps"])
    "--inputs, --events and --max-steps need a version 2 output built with -g"
  let p ← Path.create a (field src "ir")
  let recd ← p.replay r src bp limit offset
  if a.any ["--diff","--jit","--against"] || policy.level.isSome then
    let extra ← (a.all "--against").mapM fun path => do
      let other ← input {r with libraries := #[], resolveImports := none} d {command := "debug", files := #[path]}
      return (path,other)
    let report ← comparePath r d p src policy (a.has "--jit") extra (some recd)
    IO.println (if a.has "--json" then (recd.setObjVal! "comparison" report).compress else describeComparison report)
    return if boolean report "matches" then 0 else 1
  if a.has "--json" then IO.println recd.compress else IO.println (← describe recd)
  return 0

end LLVQM.CLI.Debug
