import Driver.Artifact
import Driver.PhysicalRead

namespace LLVQM.CLI.Physical
open Lean System

private def bound (j : Json) : IO Float := do
  let .num n := j | fail "invalid ISA angle bound"
  Artifact.numeric n

private def legacy (ir isa : Json) : IO Json := do
  require (legacyIR ir && (field isa "gates").getObj?.isOk && (field isa "qubits").getNat?.isOk)
    "expected a legacy instruction set and a version 1 circuit"
  let mut errors := #[]
  let mut unknown := #[]
  if number ir "qubits" > number isa "qubits" then errors := errors.push "qubit count exceeds target"
  for b in array ir "blocks", i in [:(array ir "blocks").size] do
    if (field b "test").getNat?.isOk && !boolean isa "feedback" then
      errors := errors.push s!"block {i}: feedback unsupported"
    for op in array b "ops" do
      let name := opName op
      if name == "barrier" then continue
      let desc := s!"{i}: {name} {(opWires op).toList}"
      let .ok allowed := (field isa "gates").getObjVal? name | do
        errors := errors.push (desc ++ " unsupported")
        continue
      if allowed == .null then
        unknown := unknown.push (desc ++ " undeclared placement")
        continue
      if allowed != .str "*" && !allowed.getArr?.toOption.any (·.contains (field op "wires")) then
        errors := errors.push (desc ++ " invalid placement")
      for arg in strings op "angles", limits in array (field isa "bounds") name do
        if limits == .null then
          unknown := unknown.push (desc ++ " missing angle bound")
          continue
        let .ok #[lo,hi] := limits.getArr? | fail "invalid ISA angle bounds"
        let some value := (← (doubleValue arg).toBaseIO).toOption | do
          unknown := unknown.push (desc ++ " unresolved angle")
          continue
        if value < (← bound lo) || value > (← bound hi) then errors := errors.push (desc ++ " angle outside bounds")
  return Json.mkObj [("status",toJson (if !errors.isEmpty then 1 else if !unknown.isEmpty then 3 else 0)),
    ("violations",toJson errors),("undecided",toJson unknown)]

def inspectRows (r : Runtime) (target : Json) (rows : Array Json) : IO Json := do
  r.checker #["--isa"] (Json.mkObj [("target",target),("rows",.arr rows)]).compress

private def unplaced (r : Runtime) (target : Json) : IO Json := do
  let report ← inspectRows r target #[]
  let finding := unverified 1 "placement" "logical circuit has no physical placement; supply OpenQASM with $0, $1, ..."
  return updateFields report [("status",toJson 3),("verdict",.str "unverified"),("findings",.arr #[finding])]

private def check (r : Runtime) (d : Diagnostics) (a : Arguments) (target : Json) : IO Json := do
  if target.getObj?.isOk && !(target.getObjVal? "llvqm_isa").isOk then
    return ← legacy (← (← checkedProgram r d a).portable) target
  let fmt := a.value "--from" ((FilePath.mk a.input).extension.getD "")
  if ["llq","llqir","ir","json","ll","qir","qpy","oq"].contains fmt then
    discard <| (← checkedProgram r d a).portable
    return ← unplaced r target
  let text ← readText a.input
  if a.command == "verify" && a.input == "-" && !a.has "--from" &&
      ((text.splitOn "\n").headD "").trimAscii.copy == "llq 1" then
    let stream := IO.FS.Stream.ofBuffer (← IO.mkRef {data := text.toUTF8})
    discard <| IO.withStdin stream (checkedProgram r d a)
    return ← unplaced r target
  require (!a.has "--entry") "--entry requires Lean DSL input"
  let nodes ← OpenQasm.parse text
  if nodes.any (·.kind == "qubit") then
    discard <| r.kernel (← OpenQasm.readNodes text nodes)
    return ← unplaced r target
  let strict := hasStore nodes && nodes.any fun n => n.kind == "bit" && n.head.back? == some out
  let doc ← decode text nodes strict
  let mut report ← inspectRows r target doc.rows
  if !doc.findings.isEmpty then
    report := report.setObjVal! "findings" (.arr (array report "findings" ++ doc.findings))
    if number report "status" == 0 then
      report := updateFields report [("status",toJson 3),("verdict",.str "unverified")]
  return report

def run (r : Runtime) (d : Diagnostics) (a : Arguments) : IO UInt32 := do
  let target ← if let some file := a.value? "--isa" then do
      let isa ← Artifact.read file
      checkOption isa.getObj?.isOk "--isa requires a JSON object"
      pure isa
    else pure (Json.str (a.value "--target"))
  let report ← check r d a target
  IO.println report.compress
  return (number report "status").toUInt32

end LLVQM.CLI.Physical
