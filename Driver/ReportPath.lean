import Driver.BuildShot

/-! Offline reports read only the saved data. Commands are display text.
Replaying a debug record cannot open a source or launch a recorded program. -/
namespace LLVQM.CLI.Offline.Report
open Lean

def samplesOf (doc : Json) : IO (Array Float) := do
  let .ok xs := (field doc "samples").getArr? | fail "expected replay samples"
  xs.mapM fun x => do
    let .num n := x | fail "expected replay samples"
    let value ← Artifact.numeric n
    require (0 <= value && value < 1) "samples must be in [0,1)"
    return value

private def path (src : Json) (bindings : IR.Bindings) (draws : Array Float) (out events : Json)
    (limit : Nat) (inputs := Json.null) : IO Json := do
  let name := string src "name"
  let mut command := Json.null
  if !["-","<IR>"].contains name then
    let mut args := ["llvqm",if inputs != .null then "run" else "debug",name] ++ (strings src "arguments").toList
    if inputs != .null then
      let words := (Artifact.entries inputs).map fun (k,v) => (toJson k).compress ++ ": " ++ v.compress
      args := args ++ ["--inputs",asciiJson ("{" ++ String.intercalate ", " words ++ "}"),
        "--trace-limit", toString (staticSize (field src "ir"))]
    for (k,v) in bindings do args := args ++ ["--bind", k ++ "=" ++ v]
    if limit != 20 then args := args ++ ["--max-qubits",toString limit]
    args := args ++ ["--samples",String.intercalate "," (← draws.toList.mapM floatText),"--json"]
    command := .str (String.intercalate " " (args.map shellWord))
  return Json.mkObj [("bits",.str (bitstring out)),("result",out),("events",events),
    ("samples",.arr (← draws.mapM floatJson)),("command",command)]

private def livePath (src : Json) (bindings : IR.Bindings) (draws : Array Float) (out : Json)
    (limit : Nat) (inputs : Json) : IO Json := do
  let labels := (array out "events").filterMap fun e =>
    if field e "instruction" == toJson 0 then some (field e "block") else none
  let view := (without out "events").setObjVal! "path" (.arr labels)
  path src bindings draws view (field out "events") limit inputs

private def comparison (check : Json) (jit : Bool) (count : Nat) :=
  Json.mkObj [("matches",field check "matches"),("first",field check "first"),
    ("jit",toJson jit),("stages",toJson count)]

def paths (r : Runtime) (build initial : Json) (records : Array Json)
    (extra : Array (Array Float)) (limit : Nat) : IO Json := do
  let src := field build "input"
  let ir := field src "ir"
  let bindings ← getAs (α := IR.Bindings) build "bindings"
  let saved := field build "execution"
  let savedLimit := number build "maxQubits" limit
  let jit := (saved.getObjVal? "jit").isOk
  let mut data := initial
  let mut rows := #[]
  if portableIR ir then
    require records.isEmpty "use --path-samples with a version 2 device build"
    let inputs := field build "inputs"
    data := data.setObjVal! "input" (updateFields (field data "input") [("entry",field ir "entry"),("inputs",inputs)])
    if saved != .null then
      let original := field saved "original"
      let baseline ← signature original
      let keys := ["optimized","scheduled"] ++ if jit then ["jit"] else []
      let seen ← keys.mapM fun k => signature (field saved k)
      require (toJson (seen.all (· == baseline)) == field saved "matches") "inconsistent saved simulation"
      data := data.setObjVal! "comparison" (comparison saved jit (keys.length+1))
      rows := rows.push (← livePath src bindings (← samplesOf saved) original savedLimit inputs)
    if !extra.isEmpty then
      let names ← devices (strings build "targets")
      discard <| Device.passed (Device.schedule r ir (toJson bindings) inputs {} names)
      for draws in extra do
        let out ← observe r ir inputs bindings limit 0 draws
        discard <| signature out
        rows := rows.push (← livePath src bindings draws out limit inputs)
  else
    let check := field saved "comparison"
    if check != .null then
      let stages := array check "stages"
      let some first := stages[0]? | fail "inconsistent saved simulation"
      let lean := field first "lean"
      require (field first "hash" == field src "hash" && field lean "result" == field saved "original" &&
        field check "matches" == field saved "matches") "inconsistent saved simulation"
      data := data.setObjVal! "comparison" (comparison check jit stages.size)
      rows := rows.push (← path src bindings (← samplesOf saved) (field lean "result") (field lean "events") savedLimit)
    for doc in records do
      let input := field doc "input"
      require (field input "hash" == field src "hash" && field doc "bindings" == toJson bindings)
        "debug record belongs to a different input or binding"
      require (string doc "schema" == "llvqm.debug/1") "unexpected debugging schema"
      require (field input "ir" == ir) "replay input mismatch"
      let draws ← samplesOf doc
      let p : Debug.Path := {draws,bindings,limit}
      let cursor ← getAs (α := Nat) doc "cursor"
      let offset ← getAs (α := Nat) (field doc "state") "offset"
      let bp ← Debug.breakpoint {command := "debug"}
      let replay ← p.replay r input {bp with step := cursor} 0 offset
      for k in ["events","result"] do
        require ((← Artifact.serialize (field replay k)) == (← Artifact.serialize (field doc k)))
          "recorded execution mismatch"
      rows := rows.push (← path src bindings draws (field replay "result") (field replay "events") limit)
    let sites := Debug.positions (array src "locations")
    for draws in extra do
      let p : Debug.Path := {draws,bindings,limit}
      let replay ← p.observe r ir
      let events := (array replay "events").map (Debug.annotate sites)
      rows := rows.push (← path src bindings draws (field replay "result") (.arr events) limit)
  return data.setObjVal! "paths" (.arr rows)

end LLVQM.CLI.Offline.Report
