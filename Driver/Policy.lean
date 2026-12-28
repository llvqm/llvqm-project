import Driver.Rewrites

/-! Keep level selection, explicit pipelines and overrides independent
of the backend. Passes requiring exact coefficients can be deferred
until an angle binding satisfies the original operand constraints. -/
namespace LLVQM.CLI
open Lean

structure Policy where
  level : Option String := none
  pipeline : Option (Array String) := none
  flags : Std.TreeMap String Bool := {}
  tune : String := "generic"
  applied : Bool := false
  missed : Bool := false
  verbose : Bool := false
  deriving Inhabited

def Policy.numeric (policy : Policy) : Json :=
  match policy.level with
  | none => .null
  | some s => (s.toNat?.map toJson).getD (.str s)

def Policy.label (policy : Policy) : String :=
  if let some passes := policy.pipeline then "--passes=" ++ String.intercalate "," passes.toList
  else (policy.level.map ("-O" ++ ·)).getD "default passes"

def Policy.requested (policy : Policy) := policy.pipeline.isSome || !policy.flags.isEmpty
def Policy.reporting (policy : Policy) := policy.applied || policy.missed
def Policy.active (policy : Policy) := policy.requested || policy.level.isSome

def Arguments.policy (a : Arguments) : IO Policy := do
  let mut flags : Std.TreeMap String Bool := {}
  for (key, _) in a.options do
    if !key.startsWith "-f" || ["-fsyntax-only","-fopt-info","-fopt-info-missed"].contains key then continue
    let positive := !key.startsWith "-fno-"
    let opt := (key.drop (if positive then 2 else 5)).copy
    if ["lto","host-lto"].contains opt then continue
    let name := (opt.dropPrefix "cancel-").copy
    if opt != name then checkOption (cancellations.contains name) s!"unrecognized arguments: {key}"
    checkOption (allPasses.contains name || name == "group-wires") s!"unrecognized arguments: {key}"
    flags := flags.insert name positive
  let mut level := a.level?
  let mut pipeline := none
  if let some raw := a.value? "--passes" then
    checkOption (a.command != "run") "unrecognized arguments: --passes"
    let names := if raw.isEmpty then [] else raw.splitOn ","
    for name in names do
      let available := allPasses ++ controlPasses
      checkOption (available.contains name) s!"unknown pass '{name}', choose from {String.intercalate ", " available}"
    checkOption (level.isNone && flags.isEmpty)
      "choose either --passes or an optimization level and individual pass flags"
    pipeline := some names.toArray
  if pipeline.isNone && level.isNone && (["driver","qlink"].contains a.command ||
      (!flags.isEmpty && a.command != "opt")) then level := some "0"
  let arch := a.value "-march" "generic"
  let tune := a.value "-mtune" arch
  checkOption (["generic","kingston","forte","h2"].contains tune) s!"unknown tuning {tune}"
  return {level, pipeline, flags, tune, applied := a.has "-fopt-info", missed := a.has "-fopt-info-missed",
          verbose := a.verbose}

structure PassPlan where
  passes : Array String := #[]
  group : Bool := false
  deferred : Std.HashMap String String := {}
  deriving Inhabited

def defaultPasses (r : Runtime) (ir : Json) (original := false) : IO (Array String) := do
  if field (field ir "coefficients") "name" == .null then return allPasses.toArray
  IO.ofExcept (fromJson? (← Gate.request r ir (if original then "availablePasses" else "passes")))

def Policy.resolve (policy : Policy) (r : Runtime) (ir : Json) : IO PassPlan := do
  let level := policy.level.getD ""
  let symbolic := !(array ir "params").isEmpty && (string (field ir "coefficients") "name").startsWith "llvqm.dyadic/"
  let angles := "merge-rz" :: foldPasses
  let bindFirst := "Bind all dyadic angles first to preserve operand constraints."
  if let some passes := policy.pipeline then
    require (!symbolic || !passes.any angles.contains) bindFirst
    return {passes}
  if level == "0" && !policy.requested then return {}
  let available ← defaultPasses r ir
  let order := if policy.level.isNone then allPasses else cancellations ++ "merge-rz" :: foldPasses
  let mut passes := #[]
  let mut deferred : Std.HashMap String String := {}
  for name in order do
    let enabled := level != "0" && (level != "1" || cancellations.contains name)
    let flag := policy.flags.get? name
    if !flag.getD enabled then
      if enabled then deferred := deferred.insert name "Disabled by the individual pass flag."
      continue
    if level == "g" then
      passes := passes.push name
      continue
    if symbolic && angles.contains name then
      deferred := deferred.insert name bindFirst
      continue
    let overlap := match name with
      | "fold-phase" => ["z", "cz", "s", "t"]
      | "fold-rotations" => ["merge-rz"]
      | "fold-nested" => cancellations ++ ["merge-rz","fold-phase","fold-rotations"]
      | _ => []
    if flag.isNone && overlap.any (fun p => policy.flags.get? p == some false) then
      deferred := deferred.insert name "An overlapping rule was explicitly disabled."
      continue
    if !available.contains name then
      require (flag != some true) s!"unsupported optimization pass '{name}' for this coefficient model"
      continue
    passes := passes.push name
  let full := ["3","z"].contains level
  let group := (policy.flags.get? "group-wires").getD full
  if full && !group then deferred := deferred.insert "group-wires" "Disabled by the individual pass flag."
  return {passes, group, deferred}

def Policy.isBetter (policy : Policy) (candidate previous : Json) : Bool :=
  if policy.level.any (["s","z"].contains ·) then staticSize candidate < staticSize previous
  else
    let (a,b,c) := (costOf candidate).score policy.tune
    let (x,y,z) := (costOf previous).score policy.tune
    a < x || (a == x && (b < y || (b == y && c < z)))

def Policy.report (policy : Policy) (args : List String) : IO Unit := do
  if policy.verbose then CLI.report args

end LLVQM.CLI
