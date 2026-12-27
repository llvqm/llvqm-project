import LLVQM.Control.Interpreter

/-! Native and source-host sessions share the live execution protocol. -/
namespace LLVQM.Control
open Lean (Json FromJson fromJson?)

private structure Draws where
  shot : Nat
  seed : Nat
  samples : Option (Array Float) := none
  deriving FromJson

private structure Config where
  inputs : Json
  bindings : IR.Bindings
  maxQubits : Nat
  traceLimit : Nat
  classicalOnly : Bool
  row : Draws
  profile : Option Bool := none
  resume : Option SavedCursor := none
  deriving FromJson

private def decode {α} [FromJson α] (line : String) : IO α :=
  IO.ofExcept (Json.parse line >>= fromJson?)

-- A profile has one counter per entered block and two per observed site.
-- It never keeps a trace, and a resumed shot retains the original counters.
private structure Counts where
  visits : Std.TreeMap Nat Nat := {}
  outcomes : Std.TreeMap (Nat × Nat) (Nat × Nat)
    (fun a b => (compare a.1 b.1).then (compare a.2 b.2)) := {}

private def Counts.start (entry : Nat) : Counts :=
  {visits := ({} : Std.TreeMap Nat Nat).insert entry 1}

private def Counts.advance (n : Nat) (r : Shot) (counts : Counts) : Shot × Counts := Id.run do
  let mut shot := r
  let mut totals := counts
  for _ in [:n] do
    let .running s := shot.status | break
    let (next, bit) := shot.stepWithBit
    if let some value := bit then
      let site := (s.block, s.instruction)
      let (no, yes) := totals.outcomes.getD site (0, 0)
      let pair := if value then (no, yes+1) else (no+1, yes)
      totals := {totals with outcomes := totals.outcomes.insert site pair}
    if let .running t := next.status then
      if t.instruction == 0 then
        let n := totals.visits.getD t.block 0
        totals := {totals with visits := totals.visits.insert t.block (n+1)}
    shot := next
  return (shot, totals)

private def Counts.json (counts : Counts) : Json :=
  Json.mkObj [("visits", Lean.toJson counts.visits.toList),
    ("outcomes", Lean.toJson (counts.outcomes.toList.map fun ((b, i), (no, yes)) =>
      Json.mkObj [("block", Lean.toJson b), ("instruction", Lean.toJson i),
        ("zero", Lean.toJson no), ("one", Lean.toJson yes)]))]

/-- A budget continues the current shot. A new row is accepted only after
    termination. It shares the prepared plan and inputs, never the live state. -/
def serveShots (build : IR.Bindings → Nat → Result Plan) (marker := "") : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let send (value : Json) := do
    output.putStrLn (marker ++ value.compress)
    output.flush
  let cfg : Config ← decode (← input.getLine)
  let profiling := cfg.profile.getD false
  let plan ← IO.ofExcept (build cfg.bindings cfg.maxQubits)
  if cfg.classicalOnly && plan.qubits.isSome then
    throw (IO.userError "LLCIR 2: expected a classical program")
  let inputs ← IO.ofExcept (parseInputs cfg.inputs.compress)
  let startRow (row : Draws) := do
    let sample := match row.samples with
      | some values => replay values
      | none => seeded row.seed.toUInt64 row.shot
    IO.ofExcept (plan.start inputs sample row.shot cfg.traceLimit (some 16777216))
  let mut r ← startRow cfg.row
  let portable := marker.isEmpty && !plan.legacy && !profiling
  if let some cursor := cfg.resume then
    unless portable && cursor.qubits == plan.qubits && cursor.qubits.getD 0 ≤ 20 do
      throw (IO.userError "checkpoint requires portable IR 2 with at most 20 qubits")
    if let some samples := cfg.row.samples then
      if cursor.draws > samples.size then throw (IO.userError "checkpoint draw exceeds sample row")
    let n := (plan.qubits.map fun q => 2^q).getD 0
    let mut words := Array.emptyWithCapacity n
    for i in [:n:4096] do
      let chunk : Array (Nat × Nat) ← decode (← input.getLine)
      unless chunk.size == min 4096 (n-i) do throw (IO.userError "invalid checkpoint chunk size")
      words := words ++ chunk
    r ← IO.ofExcept (r.restore cursor words)
  let mut counts := Counts.start plan.entry
  let observe (s : Shot) (p : Counts) :=
    send (if profiling then s.json.setObjVal! "profile" p.json else s.json)
  observe r counts
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let cmd := line.trimAscii.toString
    if portable && cmd == "checkpoint" then
      match r.checkpoint with
      | .ok cursor => send (Json.mkObj [("cursor", Lean.toJson cursor)])
      | .error msg => send (Json.mkObj [("error", .str msg)])
    else if let ["words", offset] := cmd.splitOn " " then
      unless portable do throw (IO.userError "checkpoint requires portable IR 2")
      let some state := r.state? | throw (IO.userError "no quantum state")
      let some i := offset.toNat? | throw (IO.userError "expected a checkpoint offset")
      let chunk := (state.amplitudes.extract i (min state.amplitudes.size (i+4096))).map
        fun z => (z.re.toBits.toNat, z.im.toBits.toNat)
      send (Json.mkObj [("words", Lean.toJson chunk)])
    else if let ["snapshot", offset, limit] := cmd.splitOn " " then
      let some i := offset.toNat? | throw (IO.userError "expected an offset")
      let some n := limit.toNat? | throw (IO.userError "expected an amplitude limit")
      match r.snapshot i n with
      | .ok snapshot => send snapshot
      | .error msg => send (Json.mkObj [("error", .str msg)])
    else
      if let some n := cmd.toNat? then
        if profiling then
          let (next, totals) := counts.advance n r
          r := next
          counts := totals
        else
          r := r.advance n
      else
        if r.isRunning then throw (IO.userError "expected a step count")
        r ← startRow (← decode cmd)
        counts := Counts.start plan.entry
      observe r counts

end LLVQM.Control
