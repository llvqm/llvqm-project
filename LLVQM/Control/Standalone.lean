import LLVQM.Control.Lower

/-! A single entry point for linked version 2 programs. The caller supplies
    the selected module's closed value. No Lean source or plugin is loaded. -/
namespace LLVQM.Control.Standalone

private structure Options where
  inputs : String := "{}"
  samples : Option (Array Float) := none
  seed : Option UInt64 := none
  shots : Option Nat := none
  traceLimit : Nat := 0
  budget : Option Nat := none
  json : Bool := false
  session : Bool := false

private def draws (text : String) : Result (Array Float) := do
  if text.isEmpty then return #[]
  let parser := Number.decimal <* Std.Internal.Parsec.eof
  let mut row := #[]
  for raw in text.splitOn "," do
    let .ok x := parser.run raw.trimAscii.toString | throw "expected comma-separated draws in [0,1)"
    unless 0 ≤ x && x < 1 do throw "samples must be in [0,1)"
    row := row.push x
  return row

private def parse : List String → Options → Result Options
  | [], opts => do
    if opts.samples.isSome && opts.seed.isSome then throw "choose --samples or --seed"
    if opts.samples.isSome && opts.shots.getD 1 > 1 then throw "--samples requires a single shot"
    if opts.session && opts.shots.isSome then throw "choose --session or --shots"
    if opts.session && opts.budget.isSome then throw "choose --session or --max-steps"
    return opts
  | "--inputs" :: text :: rest, opts => parse rest {opts with inputs := text}
  | "--samples" :: text :: rest, opts => do
    parse rest {opts with samples := some (← draws text)}
  | "--seed" :: text :: rest, opts => do
    let some n := text.toNat? | throw "expected a nonnegative seed"
    parse rest {opts with seed := some n.toUInt64}
  | "--shots" :: text :: rest, opts => do
    let some n := text.toNat? | throw "--shots must be positive"
    if n == 0 then throw "--shots must be positive"
    parse rest {opts with shots := some n}
  | "--trace-limit" :: text :: rest, opts => do
    let some n := text.toNat? | throw "expected a nonnegative trace limit"
    parse rest {opts with traceLimit := n}
  | "--max-steps" :: text :: rest, opts => do
    let some n := text.toNat? | throw "expected a nonnegative step limit"
    parse rest {opts with budget := some n}
  | "--session" :: rest, opts => parse rest {opts with session := true}
  | "--json" :: rest, opts => parse rest {opts with json := true}
  | flag :: _, _ => .error s!"invalid option or missing value: {flag}"

private def executeShot (initial : Shot) (opts : Options) : IO UInt32 := do
  let mut shot := initial
  if opts.session then
    let input ← IO.getStdin
    let output ← IO.getStdout
    while shot.isRunning do
      let line ← input.getLine
      if line.isEmpty then break
      let some n := line.trimAscii.toString.toNat?
        | throw (IO.userError "expected one nonnegative step count per line")
      shot := shot.advance n
      output.putStrLn shot.json.compress
      output.flush
    unless shot.isRunning do return if shot.status matches .returned .. then 0 else 1
  else if let some budget := opts.budget then
    shot := shot.advance budget
  else
    while shot.isRunning do shot := shot.advance 65536
  let json := opts.json || opts.traceLimit > 0
  match shot.status with
  | .returned bits _ =>
    if json then IO.println shot.json.compress
    else IO.println (String.ofList (bits.map fun b => if b then '1' else '0'))
    return 0
  | .failed msg _ =>
    IO.eprintln (if json then shot.json.compress else msg)
    return 1
  | .running _ =>
    let result := shot.json.setObjVal! "status" (.str "step_limit")
    IO.eprintln (if json then result.compress else s!"step_limit after {shot.steps} steps")
    return 3

private def execute (plan : Plan) (opts : Options) : IO UInt32 := do
  if plan.qubits.isNone && (opts.samples.isSome || opts.seed.isSome || opts.shots.isSome) then
    throw (IO.userError "classical IR takes --inputs and no quantum execution options")
  let inputs ← IO.ofExcept (parseInputs opts.inputs)
  -- One key per invocation. The shot index selects a fresh draw stream
  -- independently of the length of any previous path.
  let key ← if plan.qubits.isSome && opts.samples.isNone && opts.seed.isNone then
      pure (ByteArray.toUInt64LE! (← IO.getRandomBytes 8))
    else pure (opts.seed.getD 0)
  for i in [:opts.shots.getD 1] do
    let sample := match opts.samples with
      | some row => replay row
      | none => seeded key i
    let shot ← IO.ofExcept (plan.start inputs sample i opts.traceLimit (some 16777216))
    let status ← executeShot shot opts
    if status != 0 then return status
  return 0

private def launch (plan : Result Plan) (args : List String) : IO UInt32 := do
  if args == ["-h"] || args == ["--help"] then
    IO.println "Usage: PROGRAM [--inputs JSON] [--json] [--trace-limit N] [--max-steps N | --session]"
    IO.println "Quantum options: [--seed N | --samples X,Y,...] [--shots N]"
    IO.println "Use --samples for a single shot. A session advances one shot from stdin."
    return 0
  try
    let opts ← IO.ofExcept (parse args {})
    execute (← IO.ofExcept plan) opts
  catch e =>
    IO.eprintln s!"llvqm: {e}"
    return 1

/-- Prepend a checked sequence to the actual runtime program. A jump to
    the original entry must not execute the prologue a second time.
    The serialized input cannot introduce a callback, value or branch. -/
private def prepend (p : RuntimeProgram) (text : String) : Result RuntimeProgram := do
  if text.isEmpty then return p
  let data : List Instruction ← Lean.Json.parse text >>= Lean.fromJson?
  for op in data do
    unless op matches .gate .. | .barrier .. do
      throw "a stage may contain only gates and barriers"
  let ops := data.map RuntimeOp.data
  if p.blocks.any (fun b => b.term.edges.any (·.target == p.entry)) then
    let id := 1 + p.blocks.foldl (fun n b => max n b.id) 0
    let args := p.inputs.map fun a => Operand.ref a.name
    let head := {id, params := p.inputs, ops, term := .jump ⟨p.entry, args⟩ : BlockF RuntimeOp}
    return {p with entry := id, blocks := p.blocks.push head}
  let blocks := p.blocks.map fun b => if b.id == p.entry then {b with ops := ops ++ b.ops} else b
  return {p with blocks}

def run (program : Result Source.Lowered) (args : List String) (limit := 20)
    (edits := "") (expectedSize : Option Nat := none) (stageText := "")
    (bindings : IR.Bindings := []) : IO UInt32 :=
  launch (do
    let r ← program
    let plan ← Source.prepareLinked (← prepend r.program stageText) edits bindings limit
    if expectedSize.any (· != plan.size) then throw "linked control plan size mismatch"
    return plan) args

/-- The portable executable needs no native code or initializer from a user module. -/
def runData (text : String) (bindings : IR.Bindings) (limit : Nat) (args : List String) : IO UInt32 :=
  launch (readIR text >>= fun c => prepare c bindings limit) args

end LLVQM.Control.Standalone
