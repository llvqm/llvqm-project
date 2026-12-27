import LLVQM.Control.Plan
import LLVQM.Amplitude

/-! A shot owns its frame, instruction cursor, optional quantum state and
    sample source. Observing more steps never replays an earlier prefix. -/
namespace LLVQM.Control

private structure Frame where
  values : Std.TreeMap String Value := {}
  natBits : Nat := 0

private def Frame.bind (frame : Frame) (name : String) (value : Value)
    (limit : Option Nat) : Result Frame := do
  let mut bits := frame.natBits
  if let some cap := limit then
    if let .nat n := value then
      bits := bits + n.log2 + 1
      if bits > cap then throw s!"memory_limit: local natural numbers exceed {cap} bits"
  return ⟨frame.values.insert name value, bits⟩

private def Frame.read (frame : Frame) : Operand → Result Value
  | .nat n => pure (.nat n)
  | .bool b => pure (.bool b)
  | .ref name => do
    let some value := frame.values[name]? | throw s!"undefined local '{name}'"
    return value

private def Frame.bit (frame : Frame) (x : Operand) : Result Bool := do
  let .bool b ← frame.read x | throw "expected a Boolean"
  return b

/-- The next instruction is zero-based. The terminator follows the last op.
    Keep a list cursor so that sequential access costs one list step. -/
structure Machine where
  private mk ::
  private program : Plan
  private limit : Option Nat
  private frame : Frame
  private pending : List Action
  private term : Terminator
  block : Nat
  instruction : Nat
  steps : Nat

inductive Status where
  | running (state : Machine)
  | returned (bits : List Bool) (steps : Nat)
  | failed (reason : String) (state : Machine)

private def initializeMachine (p : Plan) (inputs : List (String × Value))
    (maxFrameBits : Option Nat) : Result Status := do
  let mut remaining : Std.HashMap String Ty := {}
  for param in p.inputs do remaining := remaining.insert param.name param.type
  let mut frame : Frame := {}
  for (name, value) in inputs do
    if frame.values.contains name then throw s!"duplicate input '{name}'"
    let some ty := remaining[name]? | throw s!"unknown input '{name}'"
    unless value.type == ty do throw s!"input '{name}': expected {ty}, got {value.type}"
    remaining := remaining.erase name
    frame ← frame.bind name value maxFrameBits
  for x in p.inputs do
    if remaining.contains x.name then throw s!"missing input '{x.name}'"
  let some entry := p.block? p.entry | throw "missing entry"
  return .running ⟨p, maxFrameBits, frame, entry.ops, entry.term, entry.id, 0, 0⟩

def start (c : Classical) (inputs : List (String × Value) := [])
    (maxFrameBits : Option Nat := none) : Result Status := do
  initializeMachine (← prepare c.val) inputs maxFrameBits

/-- All arguments are read from the old frame, even on a self-edge. -/
private def Machine.jump (s : Machine) (e : Edge) : Result Status := do
  let some dst := s.program.block? e.target | throw "missing target"
  let mut frame : Frame := if s.program.legacy then s.frame else {}
  for arg in e.args, param in dst.params do
    frame ← frame.bind param.name (← s.frame.read arg) s.limit
  return .running ⟨s.program, s.limit, frame, dst.ops, dst.term, dst.id, 0, s.steps + 1⟩

private def Machine.next (s : Machine) (tail : List Action) (frame : Frame) : Status :=
  .running {s with frame, pending := tail, instruction := s.instruction + 1, steps := s.steps + 1}

private def Machine.execute (s : Machine) : Result Status := do
  match s.pending with
  | inst :: tail =>
    let (out, v) ← match inst with
      | .compute out op args => do pure (out, ← op.eval (← args.mapM s.frame.read))
      | .call out fn args => do
        let v ← fn.invoke (← args.mapM s.frame.read)
        unless v.type == fn.result do throw "host result type mismatch"
        pure (out, v)
      | _ => throw "use a shot for quantum instructions"
    let frame ← s.frame.bind out v s.limit
    return s.next tail frame
  | [] =>
    match s.term with
    | .jump e => s.jump e
    | .br cond one zero => s.jump (if ← s.frame.bit cond then one else zero)
    | .ret bits => return .returned (← bits.mapM s.frame.bit) (s.steps + 1)
    | .fail msg => throw msg

def step (s : Machine) : Status :=
  match s.execute with
  | .ok r => r
  | .error reason => .failed reason {s with steps := s.steps + 1}

/-- Each instruction and terminator costs one step. A paused observation
    retains the next position. Terminal observations are stable. -/
def advance : Nat → Status → Status
  | 0, r => r
  | n+1, .running s => advance n (step s)
  | _+1, r => r

theorem advance_add (n m : Nat) (r : Status) :
    advance (n + m) r = advance m (advance n r) := by
  induction n generalizing r with
  | zero => simp [advance]
  | succ n ih =>
    rw [Nat.succ_add]
    cases r with
    | running s => exact ih (step s)
    | returned | failed => cases m <;> rfl

theorem advance_returned (n steps : Nat) (bits : List Bool) :
    advance n (.returned bits steps) = .returned bits steps := by
  cases n <;> rfl

theorem advance_failed (n : Nat) (msg : String) (s : Machine) :
    advance n (.failed msg s) = .failed msg s := by
  cases n <;> rfl

open Lean (Json toJson)

def startJson (c : Classical) (text : String) (maxFrameBits : Option Nat := none) :
    Result Status := do
  start c (← parseInputs text) maxFrameBits

def startHost (p : RuntimeProgram) (text : String) (maxFrameBits : Option Nat := none) :
    Result Status := do
  unless p.isClassical do throw "use a shot for quantum instructions"
  initializeMachine (← prepareHost p) (← parseInputs text) maxFrameBits

private def Machine.location (s : Machine) : List (String × Json) :=
  [("steps", toJson s.steps), ("block", toJson s.block), ("instruction", toJson s.instruction)]

/-- Observations never expose the frame or let clients replace a continuation. -/
def Status.json : Status → Json
  | .running s => Json.mkObj (("status", .str "running") :: s.location)
  | .failed msg s => Json.mkObj (("status", .str "failed") :: ("message", .str msg) :: s.location)
  | .returned bits steps => Json.mkObj [
      ("status", .str "returned"), ("bits", toJson bits), ("steps", toJson steps)]

/-- Classical driver protocol retained for data-only clients. -/
def serve (init : String → Result Status) (marker := "") : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let send (r : Status) := do
    output.putStrLn (marker ++ r.json.compress)
    output.flush
  let mut r ← IO.ofExcept (init (← input.getLine))
  send r
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some n := line.trimAscii.toString.toNat? | throw (IO.userError "expected a step count")
    r := advance n r
    send r
    unless r matches .running _ do break

/-- A finite replay row is read on demand. An exhausted row produces an
    invalid sample only if the program actually asks for that draw. -/
def replay (row : Array Float) (i : Nat) : Float := row[i]?.getD (0.0 / 0.0)

private def mix64 (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

/-- LLVQM draw stream v2. SplitMix64 finalizer with a per-shot key and
    a draw counter. Keep the high 53 bits for a binary64 in [0,1). -/
def seeded (seed : UInt64) (shot draw : Nat) : Float :=
  let key := mix64 (seed + shot.toUInt64 * 0xd1342543de82ef95)
  let word := mix64 (key + (draw.toUInt64 + 1) * 0x9e3779b97f4a7c15)
  (word >>> 11).toFloat / 9007199254740992.0

structure Shot where
  private mk ::
  status : Status
  private vector : Option StateVector.State
  private sample : Nat → Float
  id : Nat
  private traceLimit : Nat
  private log : List Json := []
  private legacy : Bool
  private history : List (Nat × Bool) := []
  private visited : List Nat := []

def Plan.start (p : Plan) (inputs : List (String × Value)) (sample : Nat → Float)
    (shot := 0) (traceLimit := 0) (maxFrameBits : Option Nat := none) : Result Shot := do
  let status ← initializeMachine p inputs maxFrameBits
  return {status, vector := p.qubits.map StateVector.initial, sample, id := shot,
          traceLimit, legacy := p.legacy, visited := if p.legacy then [p.entry] else []}

def startShot (c : Checked) (inputs : List (String × Value)) (sample : Nat → Float)
    (bindings : IR.Bindings := []) (maxQubits := 20) (shot := 0) (traceLimit := 0) :
    Result Shot := do
  (← prepare c bindings maxQubits).start inputs sample shot traceLimit

def Shot.state? (r : Shot) := r.vector
def Shot.draws (r : Shot) := r.vector.map (·.draws) |>.getD 0
def Shot.events (r : Shot) := r.log.reverse.toArray
def Shot.measurements (r : Shot) := r.history.reverse.toArray
def Shot.path (r : Shot) := r.visited.reverse.toArray
def Shot.isRunning (r : Shot) : Bool := r.status matches .running _
def Shot.steps (r : Shot) : Nat :=
  match r.status with
  | .running s | .failed _ s => s.steps
  | .returned _ n => n

-- Preserve the exact binary64 value in debug records.
private def number (x : Float) : Json :=
  (Json.parse (Number.render x)).toOption.getD .null

def Shot.snapshot (r : Shot) (offset := 0) (limit := 256) : Result Json := do
  let some s := r.vector | throw "no quantum state in a classical shot"
  let n := s.amplitudes.size
  if offset >= n then throw "amplitude offset outside state"
  let entries := (s.amplitudes.extract offset (min n (offset+limit))).map fun z =>
    (number z.re, number z.im)
  return Json.mkObj [("offset", toJson offset), ("amplitudeCount", toJson n),
    ("truncated", toJson (n > entries.size : Bool)), ("amplitudes", toJson entries),
    ("draws", toJson s.draws)]

private def Shot.event (r : Shot) (s : Machine) (kind : String)
    (details : List (String × Json)) : Shot :=
  let event := Json.mkObj ([
    ("index", toJson s.steps), ("draws", toJson r.draws), ("block", toJson s.block),
    ("instruction", toJson s.instruction), ("kind", toJson kind)] ++ details)
  {r with log := event :: r.log}

private def Shot.traceControl (r : Shot) (s : Machine) (next : Status) : Shot := Id.run do
  if s.steps >= r.traceLimit then return r
  match s.pending with
  | .compute out op _ :: _ => return r.event s "compute" [("op", toJson op), ("out", toJson out)]
  | .call out .. :: _ => return r.event s "host" [("out", toJson out)]
  | [] =>
    match s.term with
    | .jump e => return r.event s "jump" [("next", toJson e.target)]
    | .br cond a b =>
      let bit := (s.frame.bit cond).toOption.getD false
      let label := match cond with
        | .ref name => if r.legacy then [("slot", toJson name.toNat?)] else [("cond", toJson name)]
        | _ => []
      return r.event s "branch" (label ++ [("bit", toJson bit),
        ("next", toJson (if bit then a.target else b.target)), ("one", toJson a.target), ("zero", toJson b.target)])
    | .ret outputs =>
      let .returned bits _ := next | return r
      let slots := outputs.map fun x => match x with
        | .bool b => if b then (-2 : Int) else -1
        | .ref name => Int.ofNat (name.toNat?.getD 0)
        | _ => -1
      return r.event s "return" ([("bits", toJson bits)] ++
        if r.legacy then [("output", toJson slots)] else [])
    | .fail _ => return r
  | _ => return r

def checkDraw (u : Float) (block instruction draws : Nat) (remaining : Unit → Nat) :
    Result Unit := do
  unless u.isFinite && u >= 0 && u < 1 do
    throw s!"invalid draw {draws} in block {block}, instruction {instruction}: need at least {draws + remaining ()} draws on this path, got {draws} valid draws"

private def Shot.measure (r : Shot) (s : Machine) (tail : List Action)
    (q : Nat) (out : Option String) : Result Shot := do
  let some state := r.vector | throw "missing state vector"
  let u := r.sample state.draws
  checkDraw u s.block s.instruction state.draws fun _ =>
    s.pending.countP fun op => op matches .measure .. | .reset _
  let (post, bit, p0, p1) := StateVector.measureWithWeights (fun _ => u) state q
  let mut result := r
  let slot := if r.legacy then out.bind String.toNat? else none
  if s.steps < r.traceLimit then
    let kind := if out.isSome then "measure" else "reset"
    let label := if r.legacy then ("slot", toJson slot) else ("out", toJson out)
    result := r.event s kind [("wires", toJson [q]), ("wire", toJson q), label,
      ("p1", number (p1 / (p0+p1))), ("sample", number u), ("bit", toJson bit)]
  if let some id := slot then result := {result with history := (id, bit) :: r.history}
  let frame ← match out with
    | some name => s.frame.bind name (.bool bit) s.limit
    | none => pure s.frame
  let vector := if out.isNone && bit then
      {post with amplitudes := StateVector.gate post.amplitudes .x [] [q]}
    else post
  return {result with vector := some vector, status := s.next tail frame}

private def Shot.execute (r : Shot) (s : Machine) : Result Shot := do
  match s.pending with
  | .gate g qs args angles :: tail =>
    let some v := r.vector | throw "missing state vector"
    let result := if s.steps < r.traceLimit then r.event s "gate"
        [("name", toJson g.name), ("wires", toJson qs), ("angles", toJson angles)]
      else r
    let v := {v with amplitudes := StateVector.gate v.amplitudes g args qs}
    return {result with vector := some v, status := s.next tail s.frame}
  | .barrier qs :: tail =>
    let result := if s.steps < r.traceLimit then r.event s "barrier"
        [("name", .str "barrier"), ("wires", toJson qs), ("angles", .arr #[])]
      else r
    return {result with status := s.next tail s.frame}
  | .measure out q :: tail => r.measure s tail q (some out)
  | .reset q :: tail => r.measure s tail q none
  | _ =>
    let status ← s.execute
    let result := r.traceControl s status
    if r.legacy && s.pending.isEmpty then
      if let .running next := status then
        return {result with status, visited := next.block :: r.visited}
    return {result with status}

def Shot.step (r : Shot) : Shot := Id.run do
  let .running s := r.status | return r
  match r.execute s with
  | .ok next => return next
  | .error msg =>
    let result := if s.steps < r.traceLimit then r.event s "fail" [("message", .str msg)] else r
    return {result with status := .failed msg {s with steps := s.steps + 1}}

def Shot.advance : Nat → Shot → Shot
  | 0, r => r
  | n+1, r => if r.isRunning then Shot.advance n r.step else r

theorem Shot.advance_add (n m : Nat) (r : Shot) :
    r.advance (n + m) = (r.advance n).advance m := by
  induction n generalizing r with
  | zero => simp [Shot.advance]
  | succ n ih =>
    rw [Nat.succ_add]
    by_cases h : r.isRunning
    · simp [Shot.advance, h, ih]
    · cases m <;> simp [Shot.advance, h]

def Shot.json (r : Shot) : Json := Id.run do
  let mut result := r.status.json
  if r.vector.isSome then
    result := (result.setObjVal! "draws" (toJson r.draws)).setObjVal! "shot" (toJson r.id)
  if r.traceLimit > 0 then
    let events := r.events.map fun e => e.setObjVal! "shot" (toJson r.id)
    result := (result.setObjVal! "events" (.arr events)).setObjVal! "truncated" (toJson (r.steps > r.traceLimit : Bool))
  if r.legacy && r.status matches .returned .. then
    result := (result.setObjVal! "measurements" (toJson r.measurements)).setObjVal! "path" (toJson r.path)
  return result

/-- Share only a deterministic prefix. The returned function starts each
    legacy row from the same immutable, pre-measurement state. Only version
    1 has a structural bound on the number of steps in a complete shot. -/
def Plan.legacyRows (p : Plan) : Result (Shot × (Array Float → Shot)) := do
  unless p.legacy do throw "a cyclic graph requires a live shot"
  let some entry := p.block? p.entry | throw "missing entry"
  let first := entry.ops.takeWhile fun op => !(op matches .measure .. | .reset _)
  let base := (← p.start [] (replay #[])).advance first.length
  return (base, fun row => ({base with sample := replay row} : Shot).advance p.size)

/-- Observe the outcome of a completed measurement or conditional edge.
    A successor label alone does not distinguish two edges to the same block.
    The original step owns the only evaluation and the only possible draw. -/
def Shot.stepWithBit (r : Shot) : Shot × Option Bool :=
  let before := r.status
  let next := r.step
  let bit := match before, next.status with
    | .running s, .running t =>
      match s.pending, s.term with
      | .measure name _ :: _, _ => (t.frame.bit (.ref name)).toOption
      | [], .br cond .. => (s.frame.bit cond).toOption
      | _, _ => none
    | _, _ => none
  (next, bit)

end LLVQM.Control
