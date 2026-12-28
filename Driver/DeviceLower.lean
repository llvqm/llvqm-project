import Driver.DeviceIsa

/-! Native proposals and independent reconstruction. Candidate generation
has no authority to accept a placement, equivalence class or physical ISA. -/
namespace LLVQM.CLI.Device
open Lean

def contract (phase proof : String) (residual correction : Json) : Attempt Json := do
  if proof != (← theoremFor phase) then unknown "missing audited pipeline theorem for requested global phase"
  let projective := phase == "projective"
  let scope := if projective then "standalone-terminal-readout" else "exact-segments"
  let mut witness := residual
  if projective then
    require (Artifact.keys residual ["zeta8Exponent","nativeAngle"] &&
      (field residual "zeta8Exponent").getNat?.isOk && string residual "nativeAngle" != "" &&
      ["gates","two_qubit","corrected"].all (fun k => field correction k == toJson 0))
      "invalid projective scalar witness or correction cost"
  else
    require (residual == .null) "unexpected projective scalar in exact mode"
    witness := Json.mkObj [("zeta8Exponent",toJson 0),("nativeAngle",.str "0")]
  return Json.mkObj [("requested",.str phase),("effective",.str phase),("scope",.str scope),
    ("theorem",.str proof),("residual",witness),("correction",correction)]

private def digits (alphabet : String) (n : Nat) :=
  let chars := alphabet.toList.toArray
  String.ofList <| (toString n).toList.map (fun c => chars[c.toNat-'0'.toNat]!)

def residualScalar (witness : Json) (stage : Option Nat) : IO String := do
  let (rad,k) ← coefficients (string witness "nativeAngle")
  let f := k/2 + (number witness "zeta8Exponent" : Rat)/8
  let turns := f - f.floor
  if rad == 0 then
    if turns == 0 then return "1"
    let bits := turns.den.log2
    if turns.den == 1 <<< bits && stage.all (bits <= ·) then
      let m := if let some n := stage.filter (· <= 128) then n else max 3 bits
      let sub := digits "₀₁₂₃₄₅₆₇₈₉" (1 <<< m)
      let sup := digits "⁰¹²³⁴⁵⁶⁷⁸⁹" (turns.num.toNat <<< (m-bits))
      return "ζ" ++ sub ++ sup
  let mut terms := if rad == 0 then #[] else #[toString rad]
  if turns != 0 then
    let v := 2*turns
    let num := if v.num == 1 then "" else s!"{v.num}*"
    let den := if v.den == 1 then "" else s!"/{v.den}"
    terms := terms.push (num ++ "pi" ++ den)
  return "exp(i·(" ++ String.intercalate "+" terms.toList ++ "))"

def realization (ir : Json) (phase : String) : Json :=
  let model := field ir "coefficients"
  let name := string model "name"
  let stage := if name.startsWith "llvqm.dyadic/" then (name.dropPrefix "llvqm.dyadic/").copy.toNat? else none
  let term := if phase == "projective" then "LLVQM.Target.Projective.rebuild_segments" else "LLVQM.Target.Check.rebuild_segments"
  Json.mkObj [("coefficients",model),("target",.str "complex"),("stage",toJson stage),("term",.str term)]

private def allocation (data plan program result : Json) (rules : Option Nat) : Bool :=
  let wire := field program "ancilla"
  let free := wire.getNat?.toOption.any (fun k =>
    boolean data "initial_zero" && !(nums plan "placement").contains k && k < number data "qubits")
  field program "device" == field data "device" && field program "revision" == field data "revision" &&
    field program "placement" == field plan "placement" && wire == field (field result "allocation") "wire" &&
    (free || wire == .null && !(boolean plan "phaseSpare" && oldRouting rules))

def coverage (result data plan optimized : Json) (phase : String) : Attempt Unit := do
  let device := string data "device"
  let required := ["optimized","program","expanded","parts","hints","allocation","phase","constraints",
    "control","theorem","equivalence"]
  let proof := string result "theorem"
  unless required.all (fun k => (result.getObjVal? k).isOk) && proof == (← theoremFor phase) do
    unknown "missing audited proof conditions or device projection"
  let eq := field result "equivalence"
  let residual := if phase == "projective" then field eq "residual" else .null
  Artifact.compareAt (← contract phase proof residual (field result "phase")) eq
  let checks := field result "constraints"
  unless field checks "status" == toJson 0 && string checks "verdict" == "checked" &&
      field checks "isa" == field data "revision" && field checks "placement_unverified" == .arr #[] do
    unknown "incomplete native constraint verification"
  let program := field result "program"
  let width := (array optimized "blocks").size
  require (field result "optimized" == optimized && (array (field result "expanded") "blocks").size == width &&
    (array result "hints").size == width && (array result "parts").size == width &&
    field program "placement" == field plan "placement") "proof conditions do not match the input or proposal"
  require (allocation data plan program result none) "invalid proof conditions for phase correction"
  let qir := field result "qir"
  if (device == "h2" && (field qir "major" != toJson 2 || field qir "minor" != toJson 0)) ||
      (device == "forte" && !(field result "terminal").getObj?.isOk) ||
      (device == "kingston" && !(field result "control").getArr?.isOk) then
    unknown "missing proof projection for the pinned device"

def lower (r : Runtime) (ir data optimized plan : Json) (o : SearchOptions)
    (lines : SourceMap := {}) (projectivePrefix := 0) (explicitHints : Option (Array Json) := none) :
    Attempt Json := do
  let proof ← theoremFor o.phase
  let projective := o.phase == "projective"
  let g ← topology data
  let labels ← getAs (α := Layout) plan "placement"
  g.validate labels (number ir "qubits")
  let opts := [("bindings",o.bindings),("projectivePrefix",toJson projectivePrefix)]
  let preview ← r.assist optimized (if projective then "projectivePreview" else "expand") opts
  let expanded := if projective then field preview "expanded" else preview
  let diagnose := fun (e : Obstacle) => locate r e ir optimized expanded plan lines o.bindings
    (projective && boolean preview "shortened")
  let view ← match ← checkControl r expanded data o.rules with
    | .error e => throw (← diagnose e)
    | .ok v => pure v
  let hints ← match explicitHints with
    | some hints => pure hints
    | none =>
      match propose expanded (g.paths labels (boolean plan "reverse")) (boolean plan "retain")
          (boolean plan "lookahead") o.rules with
      | .ok hints => pure hints
      | .error e => throw (← diagnose e)
  let action := if projective then "projectivePipeline" else "pipeline"
  let result ← r.kernel ir action (opts ++ [("passes",field plan "passes"),("device",field data "device"),
    ("revision",field data "revision"),("graph",g.toDoc),("placement",toJson labels),("hints",.arr hints),
    ("alternate",.bool (boolean plan "alternate")),("initialZero",field data "initial_zero"),
    ("phaseSpare",.bool (boolean plan "phaseSpare")),("rules",toJson o.rules)])
  unless string result "theorem" == proof do unknown "missing audited pipeline theorem"
  require (field result "realization" == realization optimized o.phase)
    "coefficient realization differs from the original declaration"
  require (field result "optimized" == optimized && field result "expanded" == expanded)
    "native input differs from proposed circuit"
  let program := field result "program"
  require (allocation data plan program result o.rules) "inconsistent native target or phase allocation"
  let eq ← contract o.phase proof (field result "residual") (field result "phase")
  if projective then
    require (string preview "mode" == o.phase &&
      field (field eq "residual") "zeta8Exponent" == field preview "zeta8Exponent" && field program "ancilla" == .null)
      "projective input or phase allocation differs from preview"
  let physical := field program "flow"
  let .ok actual ← checkControl r physical data o.rules | fail "native control structure changed"
  require (view == actual) "native control structure changed"
  let constraints ← if string data "device" == "forte" then Forte.checkNative r program (field result "terminal") data
    else inspect r data (nativeRows physical view) (string program "angleUnit")
  let doc := updateFields (without result "residual") [("equivalence",eq),("hints",.arr hints),
    ("control",view),("constraints",constraints)]
  coverage doc data plan optimized o.phase
  return doc

end LLVQM.CLI.Device
