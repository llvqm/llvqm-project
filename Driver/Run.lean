import Driver.ControlORC

namespace LLVQM.CLI
open Lean System

def validateRun (a : Arguments) : IO Unit := do
  checkOption ((["--samples", "--samples-file", "--seed"].filter a.has).length <= 1)
    "choose --samples, --samples-file or --seed"
  checkOption (!(a.has "--samples-file" && a.has "--shots")) "--samples-file cannot be combined with --shots"
  let shots ← a.natural "--shots" 1
  checkOption (shots > 0) "--shots must be positive"
  checkOption (shots == 1 || !a.has "--samples") "--samples requires a single shot, use --seed with --shots instead"
  if a.has "--session" then
    checkOption (!a.any ["-o", "--max-steps", "--shots", "--counts"] && a.input != "-")
      "--session advances one shot from stdin and writes observations to stdout"
  if (← a.natural "--trace-limit") > 0 && a.has "--counts" then usage "--trace-limit requires individual shots"
  if a.any ["--save-checkpoint", "--restore-checkpoint"] then
    checkOption (!a.any ["--jit", "--shots", "--counts", "--session", "--samples-file"])
      "checkpoints require one interpreter shot without --jit or --session"
    if let some path := a.value? "--restore-checkpoint" then
      checkOption (!a.any ["--inputs", "--seed", "--samples", "--bind"])
        "checkpoint already supplies inputs, bindings and draws"
      if a.output != "-" && (← aliases path a.output) then usage "output must not overwrite a checkpoint"
    if let some path := a.value? "--save-checkpoint" then
      checkOption (a.has "--max-steps" && !a.has "-o")
        "--save-checkpoint requires --max-steps and reports the cursor on stdout"
      if a.input != "-" && (← aliases path a.input) then usage "checkpoint must not overwrite the program"

def legacyRun (a : Arguments) (program : Program) (orc : Option ORC.Batch := none) : IO UInt32 := do
  let p ← IO.ofExcept (LLVQM.readIR program.ir.compress)
  let bindings ← a.bindings
  let limit ← a.natural "--max-qubits" 20
  if program.classical then
    checkOption (!a.has "--jit") "LLC 1 has no quantum JIT options"
    checkOption program.source.isSome "LLCIR 1 stores an evaluated result. Use verify or run the .llc source"
    let result ← IO.ofExcept (p.simulate (Control.replay #[]) [] limit)
    let row := Json.mkObj [("bits", toJson result.bits)]
    return ← (Results.record {} a row).publish a
  let mut results : Results := {}
  let mut rng := LegacyRng.init (← seedFor a)
  let rows ← if let some path := a.value? "--samples-file" then sampleFile path program.ir
    else if let some text := a.value? "--samples" then pure #[← samples text]
    else pure #[]
  let count ← if rows.isEmpty then a.natural "--shots" 1 else pure rows.size
  let width := drawCount program.ir
  let batch := max 1 (min 1024 (262144 / max 1 (max width p.flow.width)))
  for batchIndex in [:(count+batch-1)/batch] do
    let start := batchIndex*batch
    let mut chunk := #[]
    for i in [start:min (start+batch) count] do
      if let some row := rows[i]? then chunk := chunk.push row
      else
        let (row, next) := LegacyRng.row width rng
        chunk := chunk.push row
        rng := next
    let shots ← if let some batch := orc then batch.run chunk else IO.ofExcept (p.simulateMany chunk bindings limit)
    for result in shots do
      results := results.record a result
  results.publish a

def inputsFor (a : Arguments) : IO Json := do
  let inputs ← parse (a.value "--inputs" "{}")
  checkOption inputs.getObj?.isOk "--inputs requires a JSON object"
  return inputs

def shotError (a : Arguments) (result : Json) : IO UInt32 := do
  let limited := string result "status" == "running"
  let result := if limited then result.setObjVal! "status" (.str "step_limit") else result
  if a.has "--json" || (← a.natural "--trace-limit") > 0 then IO.eprintln result.compress
  else
    let reason := string result "message" (string result "status")
    IO.eprintln s!"llvqm: {reason} at block {number result "block"}, instruction {number result "instruction"} after {number result "steps"} steps"
  return if limited then 3 else 1

def Channel.step (c : Channel) (n : Nat) : IO Json := do
  c.send (toString n)
  c.receive

def controlRun (a : Arguments) (p : Program) (c : Channel) (gateChanges := "")
    (worker : Option ControlORC.Worker := none) : IO UInt32 := do
  checkOption (!a.has "--samples-file") "live execution accepts --samples or --seed"
  let bits ← inputsFor a
  let seed ← seedFor a
  let mut rng := LegacyRng.init seed
  let traceLimit ← a.natural "--trace-limit"
  let supplied ← (a.value? "--samples").mapM samples
  let limit ← a.natural "--max-qubits" 20
  let maxSteps ← a.natural "--max-steps"
  let bindings ← a.bindings
  let shots ← a.natural "--shots" 1
  let mut results : Results := {}
  let advance := fun status n => match worker with
    | some w => w.advance status n
    | none => c.step n
  for i in [:shots] do
    let mut explicit := supplied
    if !p.control && explicit.isNone then
      let (row, next) := LegacyRng.row (drawCount p.ir) rng
      explicit := some row
      rng := next
    let mut result ← if let some w := worker then w.start seed i explicit else do
      let row := Json.mkObj [("seed", toJson seed), ("shot", toJson i),
        ("samples", toJson (← explicit.mapM fun xs => xs.mapM floatJson))]
      if i == 0 then
        if p.hosted then c.send gateChanges
        let cfg := Json.mkObj [("inputs", bits), ("bindings", toJson bindings),
          ("maxQubits", toJson limit), ("traceLimit", toJson traceLimit),
          ("classicalOnly", toJson (p.control && p.classical)), ("row", row)]
        c.send cfg.compress
      else c.send row.compress
      c.receive
    if !(result.getObjVal? "draws").isOk && a.any ["--shots", "--counts", "--samples", "--seed", "--max-qubits"] then
      usage "classical IR takes --inputs and no quantum execution options"
    if a.has "--session" then
      let input ← IO.getStdin
      let output ← IO.getStdout
      repeat
        let line ← input.getLine
        if line.isEmpty then break
        let some n := line.trimAscii.copy.toNat? | usage "expected one nonnegative step count per line"
        result ← advance result n
        output.putStrLn result.compress
        output.flush
        if string result "status" != "running" then return if string result "status" == "returned" then 0 else 1
    else if a.has "--max-steps" then result ← advance result maxSteps
    else
      while string result "status" == "running" do result ← advance result 65536
    if string result "status" != "returned" then return ← shotError a result
    results := results.record a result
  results.publish a

def run (r : Runtime) (a : Arguments) (p : Program) (channel : Option Channel)
    (gateChanges := "") : IO UInt32 := do
  if !p.control then checkOption (!a.has "--inputs") "--inputs requires version 2 control"
  if p.control && a.has "--samples-file" then usage "live execution accepts --samples or --seed"
  if !p.control && !a.any ["--max-steps", "--session"] && (← a.natural "--trace-limit") == 0 then
    if !a.has "--jit" || p.classical then return ← legacyRun a p
    let lowered ← r.kernel p.ir "lower" [("bindings", toJson (← a.bindings))]
    return ← IO.FS.withTempDir fun dir => do
      let batch ← ORC.prepare r dir lowered (← a.natural "--max-qubits" 20)
      legacyRun a p (some batch)
  if a.has "--jit" then
    checkOption p.control "live qJIT sessions require version 2"
    return ← ControlORC.withWorker r p (← inputsFor a) (← a.bindings)
      (← a.natural "--max-qubits" 20) (← a.natural "--trace-limit") none fun worker =>
        controlRun a p worker.channel "" (some worker)
  if let some c := channel then return ← controlRun a p c gateChanges
  let mode := if p.control then "2" else "1"
  withChannel {cmd := r.exe.toString, args := #["--shot-session", mode], inheritEnv := false} "" fun c => do
    c.send p.ir.compress
    controlRun a p c

def validateOriginal (r : Runtime) (ir : Json) (bindings : IR.Bindings) (limit : Nat) : IO Unit := do
  if !legacyIR ir then
    let n := number ir "qubits"
    require (n <= min limit 24) s!"qlink capacity exceeded: {n} qubits (--max-qubits {limit}, hard limit 24)"
  if portableIR ir then
    let text := ir.compress ++ "\n" ++ (toJson (bindings,limit)).compress ++ "\n"
    let count ← r.invoke #["--prepare-shot"] text
    require (count.trimAscii.copy.toNat? == some (staticSize ir)) "native plan size disagrees with checked IR"
  else discard <| Gate.request r ir "lower" [("bindings", toJson bindings)]

end LLVQM.CLI
