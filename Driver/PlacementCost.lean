import Driver.DeviceProfile
import Driver.Frequency

/-! Snapshot-based placement estimates. Calibrations are exact decimal
weights. Device eligibility and execution counts are checked separately. -/
namespace LLVQM.CLI.PlacementCost
open Lean

def schema := "llvqm.placement-cost/1"
def calibration := "llvqm.calibration/1"
def noise := "llvqm.noise/1"
def formula := "sum(multiplicity * calibration * factor * completed block visits) / completed shots"
def pathFlags := ["--calibration","--noise-model","--profile-use"]

def paths (a : Arguments) : IO (Array String) := do
  if !a.has "--prefer-estimated" && !a.any pathFlags then return #[]
  let missing := pathFlags.filter (!a.has ·)
  require missing.isEmpty ("placement estimates require " ++ String.intercalate ", " missing)
  return (pathFlags.map (fun key => a.value key)).toArray

def read (path : String) : IO Json := do
  try Artifact.read path
  catch e => fail s!"cannot read placement input {path}: {e}"

def snapshot (a : Arguments) : IO Json := do
  let files ← paths a
  if files.isEmpty then return .null
  return Json.mkObj [("calibration",← read files[0]!),("noise",← read files[1]!),
    ("frequency",← read files[2]!),("preferEstimated",toJson (a.has "--prefer-estimated"))]

def decimal (value : Json) (label : String) : IO Rat := do
  if let .ok n := value.getNat? then return n
  let err := s!"{label}: expected a nonnegative integer or exact decimal string"
  let .str text := value | fail err
  let parts := text.splitOn "."
  require (parts.length <= 2 && parts.all (fun word => !word.isEmpty && word.toList.all Char.isDigit)) err
  let some n := (text.replace "." "").toNat? | fail err
  return (n : Rat) / (10 ^ (parts.getD 1 "").length : Nat)

private def deviceRecord (doc profile : Json) (tag : String) (fields : List String) : IO Unit := do
  require (string doc "schema" == tag) s!"expected {tag}"
  require (field doc "device" == field profile "device" && field doc "revision" == field profile "revision")
    s!"{tag}: expected {string profile "device"} revision {string profile "revision"}"
  require (Artifact.keys doc (["schema","device","revision","id"] ++ fields) && !(string doc "id").trimAscii.isEmpty)
    s!"{tag}: provide a nonempty id and exactly {String.intercalate ", " fields}"

structure Weights where
  ops : Std.HashMap (String × Array Nat) Rat := {}
  factors : Std.HashMap String Rat := {}

def weights (profile cal model : Json) : IO Weights := do
  deviceRecord cal profile calibration ["origin","operations"]
  require (["synthetic","measured"].contains (string cal "origin")) "expected calibration origin synthetic or measured"
  deviceRecord model profile noise ["factors"]
  require ((field cal "operations").getArr?.isOk && (field model "factors").getObj?.isOk)
    "expected a calibration operation list and a noise model factor table"
  let device := string profile "device"
  let mut arity : Std.HashMap String Nat := (∅ : Std.HashMap String Nat).insert "measure" 1
  for (name,rule) in Artifact.entries (field profile "instructions") do
    let some n := (rule.getArrVal? 0).toOption.bind (·.getNat?.toOption) | continue
    if n > 0 then arity := arity.insert name n
  let mut factors : Std.HashMap String Rat := {}
  for (name,factor) in Artifact.entries (field model "factors") do
    require (arity.contains name) s!"unknown {device} operation '{name}' in noise model"
    factors := factors.insert name (← decimal factor s!"noise factor for {name}")
  let edges := array profile "coupling"
  let all := string profile "coupling" == "all-to-all"
  let mut ops : Std.HashMap (String × Array Nat) Rat := {}
  for row in array cal "operations" do
    require (Artifact.keys row ["name","wires","weight"]) "calibration operations require name, wires and weight"
    let name := string row "name"
    let wires := nums row "wires"
    let address := String.intercalate ", " (wires.toList.map toString)
    require (arity[name]? == some wires.size && field row "wires" == toJson wires &&
      wires.all (· < number profile "qubits") && (Std.HashSet.ofArray wires).size == wires.size &&
      (wires.size != 2 || all || edges.contains (toJson wires))) s!"invalid {device} calibration address: {name} [{address}]"
    require (!ops.contains (name,wires)) s!"duplicate calibration for {name} [{address}]"
    ops := ops.insert (name,wires) (← decimal (field row "weight") s!"calibration for {name} [{address}]")
  return {ops,factors}

abbrev Operation := Nat × String × Array Nat

def operations (program : Json) (labels : Option (Array (Option Nat)) := none) : IO (Array Json) := do
  let blocks := array (field program "flow") "blocks"
  require (labels.all (·.size == blocks.size)) "placement profile needs one source label per physical block"
  let mut seen : Std.HashSet Nat := {}
  let mut counts : Std.HashMap Operation Nat := {}
  for b in blocks, i in [:blocks.size] do
    let native := (array b "ops").filter (string · "name" != "barrier")
    if native.isEmpty then continue
    let some label := (labels.map (·[i]!)).getD (some i) | fail "physical operation without a profile block"
    require (!seen.contains label) (s!"profile cannot distinguish physical copies of block {label}. " ++
      "Omit placement estimates or split the source block.")
    seen := seen.insert label
    for op in native do
      let key := (label,string op "name",nums op "wires")
      counts := counts.insert key (counts.getD key 0 + 1)
  let less := fun (x y : Operation) =>
    ((compare x.1 y.1).then (compare x.2.1 y.2.1) |>.then (compare x.2.2.toList y.2.2.toList)) == .lt
  return (counts.keys.toArray.qsort less).map fun (label,name,wires) =>
    Json.mkObj [("block",toJson label),("name",.str name),("wires",toJson wires),
      ("count",toJson (counts.getD (label,name,wires) 0))]

private def estimate (rows : Array Json) (w : Weights) (visits : Frequency.Visits)
    (shots : Nat) : IO (Rat × Json) := do
  let mut total : Rat := 0
  let mut terms := #[]
  for op in rows do
    let name := string op "name"
    let wires ← getAs (α := Array Nat) op "wires"
    let label ← Frequency.natural (field op "block") "block"
    let some seen := visits[label]? | fail s!"missing execution frequency for block {label}"
    let some weight := w.ops[(name,wires)]? |
      fail s!"missing calibration for {name} on physical wires {wires.toList}, block {label}"
    let some factor := w.factors[name]? | fail s!"missing noise factor for {name}, block {label}"
    let count ← Frequency.natural (field op "count") "operation count"
    let contribution := (count : Rat) * weight * factor * seen / shots
    total := total + contribution
    terms := terms.push <| updateFields op [("visits",toJson seen),("weight",.str (toString weight)),
      ("factor",.str (toString factor)),("contribution",.str (toString contribution))]
  let shown := IR.binary64 total
  require shown.isFinite "estimated cost exceeds the numeric reporting range"
  return (total, Json.mkObj [("estimatedCost",← floatJson shown),("exact",.str (toString total)),("terms",.arr terms)])

def calculate (r : Runtime) (facts : Json) : IO Json := do
  let device := string facts "device"
  let profile ← Device.profile r device
  Artifact.compareAt (.str (Device.pin device)) (field facts "profileHash") "$.cost.profileHash"
  let model := field facts "model"
  let .bool prefer := field model "preferEstimated" | fail "expected a Boolean placement priority"
  let counts := field model "frequency"
  let visits ← Frequency.validate r counts (field facts "source") (← getAs facts "bindings") (field facts "inputs")
  let shots := Json.mkObj (Frequency.states.map fun k => (k, field (field counts k) "shots"))
  let done := number shots "completed"
  require (done > 0) "no completed shots for placement estimates. Increase --max-steps or check failed shots."
  let cal := field model "calibration"
  let w ← weights profile cal (field model "noise")
  let proposals := array facts "candidates"
  let objective := string facts "objective"
  let analysis := string facts "mode" == "analysis"
  let ranked ← match string facts "mode" with
    | "analysis" => pure proposals
    | "device" => Device.rank proposals objective (string facts "globalPhase")
    | _ => fail "unknown placement estimate mode"
  let some winner := ranked[0]? | fail "no eligible placement candidates"
  let mut totals : Std.HashMap Nat Rat := {}
  let mut scores := Json.mkObj []
  for row in ranked do
    let id ← getAs (α := Nat) row "id"
    require (!totals.contains id) "duplicate placement candidate"
    let (total,score) ← estimate (← getAs row "operations") w visits done
    totals := totals.insert id total
    scores := scores.setObjVal! (toString id) score
  let original := ranked.toList.map (number · "id")
  let estimated := original.mergeSort (fun i j => totals.getD i 0 <= totals.getD j 0)
  let leader := estimated.head!
  let selected := if prefer then leader else original.head!
  let priorities ← if analysis then pure [] else Device.order objective
  for row in ranked do
    let id := number row "id"
    let structural := if !analysis then Device.structuralReason row winner priorities
      else if id == original.head! then "First assignment" else "Same operations, later assignment"
    let comparison := if id == leader then "Lowest estimated cost, breaking ties by the structural order"
      else if totals[id]? == totals[leader]? then "Equal estimated cost, later in the structural order"
      else s!"Estimated cost {totals.getD id 0} exceeds selected {totals.getD leader 0}"
    let next := updateFields (field scores (toString id)) [("structuralReason",.str structural),
      ("estimatedReason",.str comparison),("reason",.str (if prefer then comparison else structural))]
    scores := scores.setObjVal! (toString id) next
  let mut unobserved := #[]
  for site in array (field counts "completed") "outcomes" do
    if string site "kind" != "branch" then continue
    for arm in ["zero","one"] do
      if number site arm == 0 then
        unobserved := unobserved.push <| Json.mkObj [("block",field site "block"),
          ("arm",.str arm),("target",field site (arm ++ "Target"))]
  let hashes ← (Artifact.entries model).mapM fun (k,v) => do return (k, Json.str (← Artifact.digest r v))
  let result := Json.mkObj [("schema",.str schema),("facts",facts),("hashes",Json.mkObj hashes),
    ("calibrationOrigin",field cal "origin"),("kind",.str "estimate"),("formula",.str formula),
    ("shots",shots),("unobserved",.arr unobserved),("scores",scores),("structuralOrder",toJson original),
    ("estimatedOrder",toJson estimated),("priority",.str (if prefer then "estimated" else "structural")),
    ("selected",toJson selected),("reason",field (field scores (toString selected)) "reason")]
  Artifact.sealedDoc r result

def replay (r : Runtime) (doc : Json) : IO Json := do
  let mut record := doc
  if (doc.getObjVal? "devices").isOk then
    let choices := (Artifact.entries (field doc "devices")).filterMap fun (_,v) =>
      ((field v "search").getObjVal? "cost").toOption
    let [choice] := choices | fail "expected exactly one placement cost record"
    record := choice
  else if (doc.getObjVal? "search").isOk then record := field (field doc "search") "cost"
  else if !(doc.getObjVal? "schema").isOk then record := field doc "cost"
  require (string record "schema" == schema) s!"expected {schema}"
  Artifact.compareAt (.str (← Artifact.digest r (without record "sha256"))) (field record "sha256") "$.cost.sha256"
  let result ← calculate r (field record "facts")
  Artifact.compareAt result record "$.cost"
  return result

def analyze (r : Runtime) (ir placements model : Json) (bindings : IR.Bindings) (inputs : Json) : IO Json := do
  let .arr places := placements | fail "expected a nonempty JSON array of placements"
  require (!places.isEmpty) "expected a nonempty JSON array of placements"
  let cal := field model "calibration"
  require cal.getObj?.isOk s!"expected {calibration}"
  let device := string cal "device"
  let profile ← Device.profile r device
  let mut candidates := #[]
  for place in places, i in [:places.size] do
    let msg := s!"invalid physical placement #{i}, assign one distinct physical wire per qubit"
    let .ok wires := fromJson? (α := Array Nat) place | fail msg
    require (wires.size == number ir "qubits" && wires.all (· < number profile "qubits") &&
      (Std.HashSet.ofArray wires).size == wires.size) msg
    let mut labels := #[]
    let mut blocks := #[]
    for b in array ir "blocks", id in [:(array ir "blocks").size] do
      let mut ops := #[]
      for op in array b "ops" do
        let kind := string op "op" "gate"
        if !["gate","measure","reset"].contains kind then continue
        let physical := (opWires op).map (fun q => wires[q]!)
        ops := ops.push (Json.mkObj [("name",.str (opName op)),("wires",toJson physical)])
      blocks := blocks.push (Json.mkObj [("ops",.arr ops)])
      labels := labels.push (some (number b "id" id))
    let program := Json.mkObj [("flow",Json.mkObj [("blocks",.arr blocks)])]
    candidates := candidates.push (Json.mkObj [("id",toJson i),("placement",place),
      ("operations",.arr (← operations program (some labels)))])
  calculate r (Json.mkObj [("mode",.str "analysis"),("source",ir),("bindings",toJson (Frequency.sorted bindings)),
    ("inputs",inputs),("device",.str device),("profileHash",.str (Device.pin device)),("model",model),
    ("candidates",.arr candidates),("objective",.str "same native operations in input order")])

abbrev Programs := Std.HashMap Nat Json

def reorder (r : Runtime) (model ir inputs : Json) (bindings : IR.Bindings)
    (profile report : Json) (ordered : Array Json) (programs : Programs)
    (labels : Option (Array (Option Nat)) := none) : IO (Array Json × Json) := do
  let fields := ["id","status","verdict","checks","theorem","ancillas","metrics","plan"]
  let mut rows := (array report "candidates").map (selectFields · fields)
  let mut byId : Std.HashMap Nat Json := {}
  for row in ordered do
    let i := number row "id"
    let some program := programs[i]? | fail "missing checked candidate"
    let some item := rows[i]? | fail "invalid candidate index"
    let target ← Artifact.digest r program
    Artifact.compareAt (.str target) (field (field (field row "evidence") "fields") "target") s!"$.candidates[{i}].target"
    rows := rows.set! i (updateFields item [("target",.str target),("operations",.arr (← operations program labels))])
    byId := byId.insert i row
  let facts := Json.mkObj [("mode",.str "device"),("source",ir),("bindings",toJson (Frequency.sorted bindings)),
    ("inputs",inputs),("device",field profile "device"),("profileHash",.str (← Artifact.digest r profile)),("model",model),
    ("candidates",.arr rows),("objective",field report "objective"),("globalPhase",field report "globalPhase")]
  let result ← calculate r facts
  Artifact.compareAt (toJson (ordered.map (number · "id"))) (field result "structuralOrder") "$.cost.structuralOrder"
  if !boolean model "preferEstimated" then return (ordered,result)
  let ranked ← (nums result "estimatedOrder").mapM fun id => do
    let some row := byId[id]? | fail "invalid candidate order"
    return row
  return (ranked,result)

def run (r : Runtime) (d : Diagnostics) (a : Arguments) : IO UInt32 := do
  a.only (pathFlags ++ ["--replay","-o","--entry","--from","-I","-L","-l","--bind","--inputs","--samples",
    "--shots","--seed","--max-qubits","--max-steps","--session","--placements","--prefer-estimated"])
  let cost ← paths a
  let protectedPaths := (a.files ++ a.all "--replay") ++ cost
  if a.output != "-" then
    for file in protectedPaths do
      if ← aliases file a.output then usage "cannot overwrite a profile input"
  let result ← if let some file := a.value? "--replay" then do
      checkOption (a.files.isEmpty && a.options.all (fun (k,_) => ["-o","--replay"].contains k))
        "--replay accepts only the saved comparison and -o"
      replay r (← read file)
    else do
      checkOption (!a.files.isEmpty) "expected a source file or --replay FILE"
      a.oneInput
      checkOption (a.has "--placements" == !cost.isEmpty)
        "--placements requires --calibration, --noise-model and --profile-use together"
      checkOption (cost.isEmpty || !a.any ["--session","--samples","--shots","--seed","--max-steps","--max-qubits"])
        "--placements uses the saved execution frequencies"
      checkOption (!a.has "--session" || a.input != "-") "--session reads step counts from stdin and needs a named program"
      let inputs ← inputsFor a
      let bindings ← a.bindings
      let ir ← (← checkedProgram r d a).portable
      if let some v := a.value? "--placements" then
        analyze r ir (← ABI.parseStrict v) (← snapshot a) bindings (if a.has "--inputs" then inputs else .null)
      else Frequency.collect r a ir inputs bindings
  writeText a.output ((← Artifact.serialize result true) ++ "\n")
  return 0

end LLVQM.CLI.PlacementCost
