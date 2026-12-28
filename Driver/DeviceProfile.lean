import Driver.Artifact

/-! Offline device identities and the common structural order. Costs
can only break ties or change priority among fully checked candidates. -/
namespace LLVQM.CLI.Device
open Lean

def names := ["kingston","forte","h2"]
def objectives := names ++ ["two-qubit","depth","total"]
def defaultBudget := 6
def maxBudget := 64

def pin (device : String) :=
  match device with
  | "kingston" => "a9a1500fd6053e406e8c08274741afc11436928e87fae52a7f2f98def02dcb25"
  | "forte" => "e41ffa0cfc714d5688fcaa08a049d5242c434e4d1ca3ac6381fc34907c8f142c"
  | "h2" => "83185380b97134c601a453ac11de8be96ce22f830bb9b9f95e10e0b60ee36247"
  | _ => ""

def profile (r : Runtime) (name : String) : IO Json := do
  require (names.contains name) s!"no pinned device profile for '{name}'"
  let doc ← try Artifact.read (r.project / "profiles" / (name ++ ".json"))
    catch _ => fail s!"{name}: missing or invalid profile"
  require ((← Artifact.digest r doc) == pin name) s!"{name}: unexpected profile identity"
  return doc

def theoremFor (phase : String) : IO String := do
  match phase with
  | "exact" => return "LLVQM.Target.Check.rebuild_sound"
  | "projective" => return "LLVQM.Target.Projective.rebuild_sound"
  | _ => fail "global phase must be exact or projective"

def order (objective : String) (legacy := false) : IO (List String) := do
  let metrics ← match objective with
    | "kingston" => pure ["path_multi_qubit_max","non_rz_gates","path_depth_bound"]
    | "forte" => pure ["path_multi_qubit_max","gates","path_depth_bound"]
    | "h2" => pure ["path_depth_bound","path_multi_qubit_max","gates"]
    | "two-qubit" => pure ["path_two_qubit_max","path_depth_bound"]
    | "depth" => pure ["path_depth_bound","path_two_qubit_max"]
    | "total" => pure ["two_qubit","path_two_qubit_max","path_depth_bound"]
    | _ => fail s!"unknown optimization objective '{objective}'"
  return if legacy then ["ancillas"] ++ metrics ++ ["id"] else metrics ++ ["ancillas","id"]

def eligible (row : Json) (proof : String) : Bool :=
  let checks := field row "checks"
  field row "status" == toJson (0 : Nat) && string row "verdict" == "checked" &&
    string row "theorem" == proof && (field row "ancillas").getNat?.toOption.any (· <= 1) &&
    ["proof","constraints","readback","isa"].all (fun k => string checks k == "checked") &&
    (Artifact.entries checks).all (·.2 == .str "checked")

def score (row : Json) (key : String) :=
  if ["ancillas","id"].contains key then number row key else number (field row "metrics") key

def rank (rows : Array Json) (objective : String) (phase := "exact") (legacy := false) :
    IO (Array Json) := do
  let priorities ← order objective legacy
  let proof ← theoremFor phase
  let ok := rows.filter (eligible · proof)
  for row in ok do
    for key in priorities do
      let obj := if ["ancillas","id"].contains key then row else field row "metrics"
      require (field obj key).getNat?.isOk s!"expected numeric metric {key}"
  let key := fun row => priorities.map (score row)
  return ok.qsort (fun x y => compare (key x) (key y) == .lt)

def structuralReason (row winner : Json) (priorities : List String) : String := Id.run do
  if field row "id" == field winner "id" then
    return "Best checked candidate under " ++ String.intercalate ", " priorities
  for key in priorities.dropLast do
    let x := score row key
    let y := score winner key
    if x != y then return s!"{key} {x} exceeds selected {y}"
  return "Equal objective, later proposal"

end LLVQM.CLI.Device
