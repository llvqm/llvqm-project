import Driver.Optimize
import Driver.Warnings
import Driver.Checkpoint
import Driver.QIRRead
import Driver.DSLExport
import Driver.QpyControl

namespace LLVQM.CLI
open Lean System

def coordinate (j : Json) : String :=
  let q := number j "qubits"
  let b := (array j "blocks").size
  s!"valid: {q} qubit{if q == 1 then "" else "s"}, {b} block{if b == 1 then "" else "s"}"

def verify (p : Program) : IO UInt32 := do
  if p.control && p.source.isSome then
    let mode := if p.hosted then "host-only" else "portable"
    IO.println s!"valid: {mode}, {number p.details "qubits"} qubits, {number p.details "blocks"} blocks"
  else IO.println (coordinate p.ir)
  return 0

def inspectProgram (a : Arguments) (p : Program) : IO UInt32 := do
  let ir := p.ir
  let mut doc := (costOf ir).metrics ir
  if legacyIR ir then doc := doc.setObjVal! "result_slots" (toJson (slots ir))
  else
    let mode := if p.hosted then "host-only" else "portable"
    if let .ok rows := p.details.getObj? then
      for (k,v) in rows do
        if !["sites", "ir", "layout", "arguments", "hostOutputs"].contains k then doc := doc.setObjVal! k v
    else
      let width := (array ir "registers").foldl (fun n row => n + number row "width") 0
      doc := updateFields doc [("hosts", .arr #[]), ("inputs", field ir "inputs"), ("qubits", field ir "qubits"),
        ("blocks", toJson (array ir "blocks").size), ("width", toJson width)]
    doc := doc.setObjVal! "mode" (.str mode)
  doc := doc.setObjVal! "staticInstructions" (toJson (staticSize ir))
  writeText a.output (prettyJson doc ++ "\n")
  return 0

def checkToolDebug (r : Runtime) (a : Arguments) : IO Unit := do
  checkOption (a.output != "-") "-g needs a named output"
  let fmt ← a.destination
  if a.command == "compile" && fmt == "oq" then return
  checkOption (["llqir","llcir","json","ir","ll","qir"].contains fmt) "-g requires .oq, LLVQM IR or QIR output"
  let info := Companion.sidecar a.output
  checkOption (!(← (FilePath.mk info).isDir) && !(← (FilePath.mk a.output).isDir)) "-g requires file destinations"
  let mut inputs := #[a.input, Companion.sidecar a.input]
  if let some path := a.value? "--trace" then
    checkOption (!(← inputs.anyM fun s : String => aliases path s)) "trace conflicts with input or debug information"
    inputs := inputs.push path
  for file in inputs do
    checkOption (!(← aliases file a.output) && !(← aliases file info)) "-g output conflicts with input or trace"
  Companion.check r a.output

def publishTool (r : Runtime) (a : Arguments) (data : ByteArray) (ir : Json) (map : SourceMap)
    (level : Json) (fmt : String) : IO Unit := do
  if a.output == "-" then return ← writeBytes a.output data
  adjacentTemp a.output fun dir => do
    let staged := dir / "output"
    IO.FS.writeBinFile staged data
    let mut debug := none
    if a.debug then
      let file := dir / "output.debug.json"
      IO.FS.writeBinFile file (← map.encode r ir data fmt level)
      debug := some file
    Companion.publish r staged a.output debug a.verbose

def exportIR (r : Runtime) (a : Arguments) (p : Program) (info : SourceMap)
    (level : Json) : IO UInt32 := do
  let fmt ← a.destination
  let mut ir ← p.portable
  if !p.control && p.classical && (p.source.isNone || a.command != "compile" ||
      !["llcir", "llqir", "json", "ir"].contains fmt) && ["compile", "export"].contains a.command then
    usage "use verify for LLCIR 1 or compile LLC 1 to classical IR"
  let bindings ← a.bindings
  let ver := a.value "--qasm-version" "3.0"
  if fmt != "qasm" && (a.any ["--target","--consumer"] || ver != "3.0") then
    fail "target, consumer and version require OpenQASM output (use --to qasm)"
  if p.control && (a.has "--target" || a.value "--consumer" "standard" != "standard") then
    fail "version 2 control requires a general consumer without a device target"
  if p.control && ["qir","ll","qasm","cudaq","qpy"].contains fmt then
    let inputs ← inputsFor a
    let width ← if a.has "--input-bits" then do pure (some (← a.natural "--input-bits")) else pure none
    let target := if fmt == "ll" then "qir" else fmt
    let plan ← ControlIR.plan r ir target bindings inputs width
    let data ← if target == "qpy" then Qpy.control plan inputs width else do
      let text ← if target == "qir" then ControlIR.render plan inputs else ControlText.render plan inputs width ver
      pure text.toUTF8
    publishTool r a data ir info level fmt
    return 0
  if a.any ["--inputs", "--input-bits"] then
    fail "--inputs and --input-bits require version 2 OpenQASM, QIR, QPY or CUDA-Q output"
  if !p.control && fmt == "qpy" then
    publishTool r a (← Qpy.legacy r ir bindings) ir info level fmt
    return 0
  if !p.control && ["llq","qasm","cudaq"].contains fmt then
    let text ← match fmt with
      | "llq" => do DSLExport.render (← Gate.bind r ir bindings)
      | "cudaq" => Cuda.render r ir bindings
      | _ => do
        let physical := a.has "--target"
        let selected ← if physical then r.kernel ir "kingston" [("bindings",toJson bindings)] else pure ir
        Qasm.render r selected (if physical then [] else bindings) ver
          (a.value "--consumer" (if physical then "ibm-composer-v1" else "standard"))
    publishTool r a text.toUTF8 ir info level fmt
    return 0
  if !p.control && ["qir","ll"].contains fmt then
    let graph ← r.kernel ir "lower" [("bindings", toJson bindings)]
    let text ← QIR.render graph
    QIR.verifyGenerated graph text
    publishTool r a text.toUTF8 graph info level fmt
    return 0
  if !["llqir", "llcir", "ir", "json"].contains fmt then
    if p.control then fail s!"unsupported version 2 export to '{fmt}'"
    fail s!"unsupported export to '{fmt}'"
  ir ← Gate.bind r ir bindings
  if p.control then ir ← r.control ir.compress (fmt == "llcir")
  else if fmt == "llcir" then
    require bindings.isEmpty "LLCIR 1 has no parameter bindings"
    ir ← r.kernel ir "checkClassical"
  publishTool r a (irText ir).toUTF8 ir info level fmt
  return 0

def operate (r : Runtime) (d : Diagnostics) (a : Arguments) (policy : Policy) (p : Program)
    (c : Option Channel) : IO UInt32 := do
  warnPrograms r d a #[p]
  if a.command == "verify" then return ← verify p
  if p.hosted && !["inspect", "run"].contains a.command then discard <| p.portable
  if a.command == "run" && a.any ["--save-checkpoint","--restore-checkpoint"] then
    return ← Checkpoint.run r d a p policy
  let track := a.debug || policy.reporting || policy.requested ||
    (p.control && (a.command == "export" || a.has "--jit"))
  let mut info ← if track then SourceMap.start r p else pure {}
  let mut selected := p
  let mut args := a
  let mut changes := ""
  if a.command == "opt" || policy.active then
    let bindings ← a.bindings
    if a.command == "run" then validateOriginal r p.ir bindings (← a.natural "--max-qubits" 20)
    let (ir, log) ← Optimize.run r d p.ir policy info bindings
    if a.command == "opt" then
      if let some trace := a.value? "--trace" then writeText trace (prettyJson (.arr log.events) ++ "\n")
    info := log.info
    selected := {p with ir}
    if !p.hosted then args := {a with options := a.options.filter (·.1 != "--bind")}
    else if c.isSome then
      let edits ← Gate.edits p.ir ir
      if edits != .arr #[] then changes := edits.compress
  else if a.command == "replay" then
    let some trace := a.value? "--trace" | usage "replay requires --trace"
    if a.has "--bind" then discard <| Gate.bind r p.ir (← a.bindings)
    let records ← IO.ofExcept (← ABI.parseStrict (← readText trace)).getArr?
    selected := {p with ir := ← Optimize.replay r p.ir records}
  try
    match a.command with
    | "run" => run r args selected c changes
    | "inspect" => inspectProgram args selected
    | "compile" | "export" | "opt" | "replay" => exportIR r args selected info policy.numeric
    | _ => fail s!"unsupported command: {a.command}"
  catch e =>
    if selected.control then
      if let some issue := info.controlIssue? selected.ir e.toString then
        d.emit issue
        fail ""
    throw e

end LLVQM.CLI
