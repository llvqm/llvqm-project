import Driver.BuildPlan

namespace LLVQM.CLI.Offline
open Lean

private def summary (name : String) (item : Json) : IO (Array String) := do
  if number item "status" != 0 then return #[s!"  {name}  {string item "verdict"}"]
  let search := field item "search"
  let some best := (array search "candidates")[number search "selected"]? | fail "missing selected device"
  let eq := field best "equivalence"
  let metrics := field best "metrics"
  let phase := field best "phase"
  let pulses := if field metrics "pulses" == .null then "" else s!"1Q pulses {number metrics "pulses"}  "
  let mut rows := #[s!"  {name}  checked  {string (field item "artifact") "file"}  " ++
    s!"{string eq "effective"} ({string eq "scope"})  " ++
    s!"max 2Q {number metrics "path_two_qubit_max"}  depth ≤ {number metrics "path_depth_bound"}  " ++
    pulses ++ s!"phase wires {number best "ancillas"}  " ++
    s!"phase correction {number phase "gates"}/{number metrics "gates"} gates, " ++
    s!"{number phase "two_qubit"}/{number metrics "two_qubit"} 2Q  " ++
    s!"candidate #{number best "id"}  {number search "eligible"}/{number search "tried"} eligible"]
  if string eq "effective" == "projective" then
    let stage := field (field (field item "transformation") "realization") "stage"
    let scalar ← Device.residualScalar (field eq "residual") stage.getNat?.toOption
    rows := rows.push s!"    U = {scalar} V  Restore and verify the scalar before coherent reuse."
  if let .ok cost := search.getObjVal? "cost" then rows := rows.push ("    " ++ Device.estimate cost)
  return rows

def describe (doc : Json) : IO String := do
  let files := array doc "files"
  let targets := strings doc "targets"
  let mut rows := #[s!"LLVQM {string doc "verdict"}  {files.size}/{targets.size} devices",
    "  Global phase requested " ++ string doc "globalPhase"]
  if let .ok opt := doc.getObjVal? "optimization" then
    let a := field opt "before"
    let b := field opt "after"
    rows := rows.push (s!"  Gates {number a "gates"} → {number b "gates"}   Depth bound " ++
      s!"{number a "path_depth_bound"} → {number b "path_depth_bound"}   Replay {string opt "replay"}")
  if let .ok shot := doc.getObjVal? "execution" then
    let out := field shot "optimized"
    let sources := if (shot.getObjVal? "jit").isOk then "Lean and LLVM JIT" else "Lean"
    let label := if boolean shot "matches" then "matched" else "differed"
    rows := rows.push s!"  Local {sources}  {bitstring out}  {number out "draws"} draws  {label}"
  for name in targets do
    let item := field (field doc "devices") name
    if item == .null then continue
    rows := rows ++ (← summary name item)
    for issue in array item "diagnostics" do
      rows := rows.push s!"    {string issue "message"}  {string issue "suggestion"}"
    for step in array (field item "search") "notTried" do
      rows := rows.push ("    The budget excluded a candidate with one clean spare wire for the phase correction. " ++
        s!"--budget {number step "budget"} includes it.")
  for issue in array doc "diagnostics" do
    if field issue "device" == .null then
      rows := rows.push s!"  {string issue "message"}  {string issue "suggestion"}"
  if !files.isEmpty then rows := rows.push ("  Output  " ++ string doc "directory")
  if let .str file := field doc "report" then rows := rows.push ("  Report  " ++ file)
  return String.intercalate "\n" rows.toList

end LLVQM.CLI.Offline
