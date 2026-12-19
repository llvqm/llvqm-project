-- Adapted from the LLVQM exact offline ISA checker (Apache-2.0).
import LLVQM.Optimize
import Lean.Data.Json

/-! Offline check of final physical instructions against declared constraints.
A result covers only what the ISA declares and the text it was given. -/
namespace LLVQM.OpenQASM

/-- Sign of `rad + pi·π` from a twenty-digit enclosure of π. The result is
`none` when the enclosure cannot separate the value from zero. -/
def piSign (rad pi : Rat) : Option Ordering :=
  let below : Rat := 314159265358979323846 / 100000000000000000000
  let above : Rat := 314159265358979323847 / 100000000000000000000
  if pi == 0 then some (if rad < 0 then .lt else if rad == 0 then .eq else .gt)
  else if 0 < pi then
    if 0 ≤ rad + pi * below then some .gt else if rad + pi * above ≤ 0 then some .lt else none
  else
    if 0 ≤ rad + pi * above then some .gt else if rad + pi * below ≤ 0 then some .lt else none

/-- A closed interval in exact radians with symbolic π. -/
structure Interval where
  lo : IR.Angle
  hi : IR.Angle
  deriving Repr, BEq

structure Native where
  name : String
  arity : Nat
  parameters : Nat := 0
  /-- Supported ordered operand tuples. Placement is undeclared when absent. -/
  operands : Option (List (List Nat)) := none
  /-- One entry per parameter. A parameter without an interval is unbounded. -/
  bounds : List (Option Interval) := []
  deriving Repr, BEq

structure ISA where
  name : String
  /-- Physical indices lie below this count when it is declared. -/
  qubits : Option Nat := none
  natives : List Native
  /-- Instructions that are legal only outside conditional bodies. -/
  forbiddenInBranch : List String := []
  deriving Repr, BEq

namespace ISA

/-- Constraints observed on the Composer route to `ibm_kingston`. The gates,
measurement and the `rzz` range come from the two jobs of issue #64. Reset and
branches come from a completed feedback job. The job views relabel the wires,
so this ISA declares no placement. Control flow appears as `if_else`. -/
def kingstonComposerV1 : ISA where
  name := "ibm-kingston-composer-v1"
  natives := [
    ⟨"x", 1, 0, none, []⟩, ⟨"sx", 1, 0, none, []⟩,
    ⟨"rx", 1, 1, none, []⟩, ⟨"rz", 1, 1, none, []⟩,
    ⟨"cz", 2, 0, none, []⟩,
    ⟨"rzz", 2, 1, none, [some ⟨IR.Angle.closed 0 0, IR.Angle.closed 0 (1/2)⟩]⟩,
    ⟨"measure", 1, 0, none, []⟩, ⟨"reset", 1, 0, none, []⟩, ⟨"if_else", 0, 0, none, []⟩]

def ofName (name : String) : Except String ISA :=
  if name == kingstonComposerV1.name then .ok kingstonComposerV1
  else .error s!"unknown ISA '{name}' (available: {kingstonComposerV1.name})"

private def coefficients (angle : IR.Angle) : Except String (Rat × Rat) :=
  angle.foldlM (init := (0, 0)) fun (rad, pi) piece =>
    if piece.symbol.isEmpty then pure (rad + piece.factor, pi)
    else if piece.symbol == "pi" then pure (rad, pi + piece.factor)
    else throw s!"unbound angle symbol '{piece.symbol}'"

private def readAngle (text : String) : Except String IR.Angle :=
  parseAngle [] text

private def field? {α : Type} [Lean.FromJson α] (json : Lean.Json) (key : String) :
    Except String (Option α) :=
  match json.getObjVal? key with
  | .error _ | .ok .null => pure none
  | .ok value => (some <$> Lean.fromJson? value).mapError fun message => s!"{key}: {message}"

private def field {α : Type} [Lean.FromJson α] (json : Lean.Json) (key : String) : Except String α := do
  let some value ← field? json key | throw s!"missing {key}"
  return value

/-- A misspelled field must not silently drop a constraint. -/
private def onlyFields (json : Lean.Json) (allowed : List String) : Except String Unit := do
  for key in (← json.getObj?).keys do
    unless allowed.contains key do throw s!"unknown field '{key}'"

private def readNative (json : Lean.Json) : Except String Native := do
  let name : String ← field json "name"
  let context := fun (message : String) => s!"instruction {name}: {message}"
  (onlyFields json ["name", "arity", "parameters", "operands", "bounds"]).mapError context
  let arity : Nat ← (field json "arity").mapError context
  let parameters := (← (field? json "parameters").mapError context).getD 0
  let operands : Option (List (List Nat)) ← (field? json "operands").mapError context
  if let some tuples := operands then
    unless tuples.all (·.length == arity) do throw (context "an operand tuple has the wrong length")
  let entries : List Lean.Json := (← (field? json "bounds").mapError context).getD []
  unless entries.length ≤ parameters do throw (context "more bounds than parameters")
  let bounds ← entries.mapM fun entry => do
    if entry.isNull then return none
    let [lo, hi] ← (Lean.fromJson? entry : Except String (List String)).mapError context
      | throw (context "a bound needs a lower and an upper angle")
    let interval : Interval := ⟨← (readAngle lo).mapError context, ← (readAngle hi).mapError context⟩
    discard ((coefficients interval.lo).mapError context)
    discard ((coefficients interval.hi).mapError context)
    return some interval
  return { name, arity, parameters, operands, bounds }

/-- Read version 1 of the JSON constraint format. -/
def ofJson (text : String) : Except String ISA := do
  let json ← (Lean.Json.parse text).mapError fun message => s!"invalid ISA JSON ({message})"
  onlyFields json ["llvqm_isa", "name", "qubits", "instructions", "forbidden_in_branch"]
  unless (← field json "llvqm_isa") == (1 : Nat) do throw "unsupported llvqm_isa version"
  let name : String ← field json "name"
  let qubits : Option Nat ← field? json "qubits"
  let entries : List Lean.Json ← field json "instructions"
  let natives ← entries.mapM readNative
  let names := natives.map (·.name)
  unless names.eraseDups.length == names.length do throw "duplicate instruction name"
  let forbiddenInBranch := (← field? json "forbidden_in_branch").getD []
  unless forbiddenInBranch.all (names.contains ·) do
    throw "conditional restriction for an unknown instruction"
  return { name, qubits, natives, forbiddenInBranch }

end ISA

inductive Physical where
  | call (offset : Nat) (name : String) (angles : List IR.Angle) (qubits : List Nat)
  | barrier (offset : Nat) (qubits : List Nat)
  | branch (offset : Nat) (onTrue onFalse : List Physical)
  | store (offset : Nat)
  deriving Inhabited

inductive Severity where
  | violation | unverified
  deriving BEq, Repr

structure Finding where
  line : Nat
  severity : Severity
  instruction : String
  message : String
  deriving Repr

structure Report where
  isa : String
  /-- Calls, measurements, resets and branches. Barriers are directives. -/
  instructions : Nat := 0
  findings : Array Finding := #[]
  /-- Instructions used although the ISA declares no placement for them. -/
  unplaced : List String := []
  deriving Repr

private def plural (n : Nat) (noun : String) : String :=
  s!"{n} {noun}{if n == 1 then "" else "s"}"

namespace Report

def violations (r : Report) : Nat := (r.findings.filter (·.severity == .violation)).size

/-- `checked` requires declared placement for every instruction used. -/
def verdict (r : Report) : String :=
  if r.violations != 0 then "violation"
  else if r.findings.isEmpty && r.unplaced.isEmpty then "checked" else "unverified"

/-- Process status of a completed check. Only `checked` is 0. -/
def exitCode (r : Report) : UInt32 :=
  if r.violations != 0 then 1 else if r.verdict == "checked" then 0 else 3

private def Severity.name : Severity → String
  | .violation => "violation"
  | .unverified => "unverified"

def render (r : Report) (input : String) : String := Id.run do
  let mut lines := r.findings.toList.map fun f =>
    s!"{input}:{f.line}: {Severity.name f.severity}: {f.instruction}: {f.message}"
  let undecided := r.findings.size - r.violations
  lines := lines ++ [s!"{r.isa}: {r.verdict}: {plural r.violations "violation"} and " ++
    s!"{undecided} undecided in {plural r.instructions "instruction"}"]
  unless r.unplaced.isEmpty do
    lines := lines ++ [s!"{r.isa}: placement unverified for " ++
      String.intercalate ", " r.unplaced ++ " (no operand tuples declared)"]
  return String.intercalate "\n" lines ++ "\n"

def toJson (r : Report) : Lean.Json :=
  Lean.Json.mkObj [("schema_version", Lean.toJson (1 : Nat)), ("isa", Lean.toJson r.isa),
    ("verdict", Lean.toJson r.verdict), ("instructions", Lean.toJson r.instructions),
    ("violations", Lean.toJson r.violations),
    ("findings", Lean.toJson (r.findings.map fun f => Lean.Json.mkObj
      [("line", Lean.toJson f.line), ("severity", Lean.toJson (Severity.name f.severity)),
       ("instruction", Lean.toJson f.instruction), ("message", Lean.toJson f.message)])),
    ("placement_unverified", Lean.toJson r.unplaced)]

end Report

namespace ISA

private def operandText (qubits : List Nat) : String :=
  String.intercalate ", " (qubits.map fun q => s!"${q}")

/-- An exact angle with radians in positional decimals where they terminate. -/
private def angleText (angle : IR.Angle) : String :=
  let pieces := angle.map fun piece =>
    if !piece.symbol.isEmpty || piece.factor.den == 1 then piece.render
    else match (List.range 64).find? (10 ^ · % piece.factor.den == 0) with
      | none => piece.render
      | some places =>
        let digits := (toString (piece.factor.num.natAbs * 10 ^ places / piece.factor.den)).toList
        let digits := List.replicate (places + 1 - digits.length) '0' ++ digits
        let point := digits.length - places
        let sign := if piece.factor < (0 : Rat) then "-" else ""
        sign ++ String.ofList (digits.take point) ++ "." ++ String.ofList (digits.drop point)
  match pieces with
  | [] => "0"
  | first :: rest => rest.foldl (fun text piece =>
      text ++ (if piece.startsWith "-" then "" else "+") ++ piece) first

private def callText (name : String) (angles : List IR.Angle) (qubits : List Nat) : String :=
  let arguments := if angles.isEmpty then "" else
    "(" ++ String.intercalate ", " (angles.map angleText) ++ ")"
  name ++ arguments ++ (if qubits.isEmpty then "" else " " ++ operandText qubits)

/-- Compare `angle - bound` with zero. -/
private def compareAngles (angle bound : IR.Angle) : Except String (Option Ordering) := do
  let (rad, pi) ← coefficients angle
  let (boundRad, boundPi) ← coefficients bound
  return piSign (rad - boundRad) (pi - boundPi)

private def checkQubits (isa : ISA) (qubits : List Nat) : List String :=
  (if qubits.eraseDups.length == qubits.length then [] else ["repeats a physical qubit"]) ++
  match isa.qubits with
  | some count => (qubits.filter (count ≤ ·)).eraseDups.map fun q =>
      s!"${q} is outside the {count}-qubit target"
  | none => []

private def checkBounds (native : Native) (angles : List IR.Angle) :
    List (Severity × String) :=
  (angles.zip native.bounds).zipIdx.flatMap fun ((angle, bound), index) =>
    match bound with
    | none => []
    | some interval =>
      let range := s!"[{angleText interval.lo}, {angleText interval.hi}]"
      let label := if native.parameters == 1 then "angle" else s!"angle {index + 1}"
      match compareAngles angle interval.lo, compareAngles interval.hi angle with
      | .ok (some .lt), _ | _, .ok (some .lt) =>
        [(.violation, s!"{label} {angleText angle} is outside {range}")]
      | .ok (some _), .ok (some _) => []
      | .error message, _ | _, .error message => [(.unverified, s!"{label}: {message}")]
      | _, _ => [(.unverified,
          s!"{label} {angleText angle} is too close to an end of {range} to decide")]

private partial def checkAll (isa : ISA) (lineOf : Nat → Nat) :
    List Physical → Report → Report
  | [], report => report
  | statement :: rest, report =>
    let add := fun (r : Report) (offset : Nat) (text : String) (severity : Severity) (message : String) =>
      { r with findings := r.findings.push ⟨lineOf offset, severity, text, message⟩ }
    let report := match statement with
      | .barrier offset qubits =>
        (checkQubits isa qubits).foldl (add · offset ("barrier " ++ operandText qubits) .violation) report
      | .store offset =>
        add { report with instructions := report.instructions + 1 } offset "store" .unverified
          "classical output assignment is outside the pinned ISA"
      | .branch offset onTrue onFalse =>
        let report := { report with instructions := report.instructions + 1 }
        let report := if isa.natives.any (·.name == "if_else") then report
          else add report offset "if" .violation "control flow is not a native instruction of this ISA"
        checkAll isa lineOf onFalse (checkAll isa lineOf onTrue report)
      | .call offset name angles qubits =>
        let text := callText name angles qubits
        let report := { report with instructions := report.instructions + 1 }
        match isa.natives.find? (·.name == name) with
        | none => add report offset text .violation "not a native instruction of this ISA"
        | some native =>
          let shape :=
            (if qubits.length == native.arity then [] else
              [s!"takes {plural native.arity "operand"}, found {qubits.length}"]) ++
            (if angles.length == native.parameters then [] else
              [s!"takes {plural native.parameters "angle"}, found {angles.length}"])
          if !shape.isEmpty then shape.foldl (add · offset text .violation) report
          else
            let malformed := checkQubits isa qubits
            let report := malformed.foldl (add · offset text .violation) report
            let report := match native.operands with
              | none => if report.unplaced.contains name then report
                  else { report with unplaced := report.unplaced ++ [name] }
              | some tuples => if !malformed.isEmpty || tuples.contains qubits then report
                  else add report offset text .violation
                    s!"not supported on ({operandText qubits})"
            (checkBounds native angles).foldl
              (fun r (severity, message) => add r offset text severity message) report
    checkAll isa lineOf rest report

structure Row where
  line : Nat
  op : LLVQM.Op
  depth : Option Nat := none
  deriving Lean.FromJson

/-- The front end visits both arms of every condition. Check each physical
    call and the branch instruction itself once at its original source line. -/
def inspect (target : Lean.Json) (rows : List Row) : Except String Lean.Json := do
  let isa ← if let .str name := target then ofName name else ofJson target.compress
  let calls ← rows.mapM fun row => do
    let op := row.op
    if op.name == "barrier" then return Physical.barrier row.line op.wires
    if op.name == "store" && op.angles.isEmpty && op.wires.isEmpty then
      return Physical.store row.line
    if op.name == "if_else" then
      unless op.angles.isEmpty && op.wires.isEmpty do
        throw s!"line {row.line}: if_else is reserved for branch rows"
      return Physical.branch row.line [] []
    return Physical.call row.line op.name (← op.angles.mapM readAngle) op.wires
  let mut r := checkAll isa id calls {isa := isa.name}
  for row in rows do
    if isa.forbiddenInBranch.contains row.op.name then
      match row.depth with
      | some 0 => pure ()
      | some _ =>
        let f := Finding.mk row.line .violation row.op.name "not supported inside a conditional"
        r := { r with findings := r.findings.push f }
      | none =>
        let f := Finding.mk row.line .unverified row.op.name "conditional depth is unknown"
        r := { r with findings := r.findings.push f }
  return r.toJson.setObjVal! "status" (Lean.toJson r.exitCode.toNat)

end ISA
end LLVQM.OpenQASM
