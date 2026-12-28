import Driver.DeviceFailure
import Driver.CheckIsa
import Driver.Structured
import Driver.Quantize

namespace LLVQM.CLI.Device
open Lean

def checkTerminal (ir : Json) : Proposal Unit := do
  let blocks := array ir "blocks"
  for block in blocks, i in [:blocks.size] do
    if (field block "test").getNat?.isOk then
      throw (obstacle "branch" "target has no conditional execution" i (array block "ops").size)
  let mut measured : Std.HashSet Nat := {}
  let mut i := blocks.size-1
  for _ in [:blocks.size] do
    let some b := blocks[i]? | break
    let ops := array b "ops"
    for op in ops, j in [:ops.size] do
      if opName op == "measure" then
        let #[q] := opWires op | throw (obstacle "measure" "invalid measurement" i j)
        if measured.contains q then throw (obstacle "repeat" "repeated readout is unavailable" i j)
        measured := measured.insert q
      else if !measured.isEmpty && opName op != "barrier" then
        throw (obstacle "mid-measure" "only terminal readout is supported" i j)
    if field b "test" == toJson (-1 : Int) then return ()
    i := number b "one"
  throw (obstacle "branch" "invalid control graph" i 0)

def checkControl (r : Runtime) (ir data : Json) (rules : Option Nat) : IO (Proposal Json) := do
  if string data "device" == "h2" then return .ok .null
  if !boolean data "branch" then return (checkTerminal ir).map fun _ => .null
  let blocks := array ir "blocks"
  let view ← Structured.schedule r ir rules
  let forbidden := strings data "forbidden_in_branch"
  let mut depth := 0
  let mut last := 0
  for action in Structured.actions view do
    match action with
    | .block i =>
      last := i
      if depth == 0 then continue
      let ops := array blocks[i]! "ops"
      for op in ops, j in [:ops.size] do
        if forbidden.contains (opName op) then
          return .error (obstacle "conditional-op" s!"{opName op} inside a conditional" i j)
    | .branch _ =>
      if depth > 0 && forbidden.contains "if_else" then
        return .error (obstacle "nested" "nested conditionals are unavailable" last (array blocks[last]! "ops").size)
      depth := depth+1
    | .otherwise => pure ()
    | .finish => depth := depth-1
  return .ok (.arr view)

def nativeRows (ir view : Json) : Array Json := Id.run do
  let mut result := #[]
  let blocks := array ir "blocks"
  let branch := instruction "if_else" #[]
  if view == .null then
    for b in blocks.reverse do
      for op in array b "ops" do result := result.push (Physical.row (result.size+1) 0 op)
      if (field b "test").getNat?.isOk then result := result.push (Physical.row (result.size+1) 0 branch)
    return result
  let mut depth := 0
  for action in Structured.actions (view.getArr?.toOption.getD #[]) do
    match action with
    | .block i =>
      for op in array blocks[i]! "ops" do result := result.push (Physical.row (result.size+1) depth op)
    | .branch _ =>
      result := result.push (Physical.row (result.size+1) depth branch)
      depth := depth+1
    | .otherwise => pure ()
    | .finish => depth := depth-1
  return result

/-- Materialize the pinned instruction domains for the exact ISA checker.
A complete coupling graph admits every ordered pair of different wires. -/
def isa (data : Json) : IO Json := do
  let n := number data "qubits"
  let wires := Array.range n
  let pairs := if field data "coupling" != .str "all-to-all" then field data "coupling"
    else toJson (wires.flatMap fun i => (wires.filter (· != i)).map fun j => #[i,j])
  let operands := #[toJson (#[#[]] : Array Layout), toJson (wires.map (fun q => #[q])), pairs]
  let mut ops := #[]
  for (name,desc) in Artifact.entries (field data "instructions") do
    let values ← IO.ofExcept desc.getArr?
    let .ok arity := values[0]!.getNat? | fail "invalid ISA arity"
    let some domain := operands[arity]? | fail "invalid ISA domain"
    ops := ops.push <| Json.mkObj [("name",.str name),("arity",toJson arity),("parameters",toJson (values.size-1)),
      ("bounds",.arr (values.extract 1 values.size)),("operands",domain)]
  return Json.mkObj [("llvqm_isa",toJson 1),("name",field data "revision"),("qubits",toJson n),
    ("instructions",.arr ops),("forbidden_in_branch",field data "forbidden_in_branch")]

private def findings (rows : Array Json) : String := Id.run do
  let mut counts : Std.HashMap (String × String) Nat := {}
  let mut first := #[]
  for row in rows do
    let key := (string row "severity",string row "message")
    if !counts.contains key then first := first.push row
    counts := counts.insert key (counts.getD key 0 + 1)
  let mut notes := #[]
  for row in first.extract 0 5 do
    let mut message := string row "message"
    let count := counts[(string row "severity",message)]!
    if count > 1 then message := message ++ s!" ({count} occurrences)"
    if let .ok line := (field row "line").getNat? then
      message := message ++ (if count > 1 then " first" else "") ++ s!" at native instruction {line}"
      if string row "instruction" != "" then message := message ++ " (" ++ string row "instruction" ++ ")"
    notes := notes.push message
  if first.size > notes.size then notes := notes.push s!"{first.size-notes.size} other distinct findings"
  return String.intercalate " · " notes.toList

def inspect (r : Runtime) (data : Json) (rows : Array Json) (unit : String) (stage := "native") : Attempt Json := do
  require (unit == string data "unit") s!"expected {string data "unit"} angles, got {unit}"
  let doc ← Physical.inspectRows r (← isa data) rows
  if field doc "status" != toJson 0 then
    throw (explain stage (findings (array doc "findings")) (number doc "status" 3 == 3))
  return doc

namespace Forte

def terminal (program data : Json) : IO Json := do
  let ir := field program "flow"
  require (string program "angleUnit" == "radian" && field program "revision" == field data "revision")
    "unexpected Forte target unit or revision"
  let width := number ir "qubits"
  require (1 <= width && width <= number data "qubits") "invalid Forte register width"
  let placement := nums program "placement"
  let ancilla ← getAs (α := Option Nat) program "ancilla"
  let active := placement ++ ancilla.toList.toArray
  require ((Std.HashSet.ofArray active).size == active.size && active.all (· < width))
    "invalid Forte data or phase address"
  let blocks := array ir "blocks"
  require (!blocks.isEmpty) "empty Forte control graph"
  let mut pulses := #[]
  let mut measurements := #[]
  let mut slots : Std.HashMap Nat Nat := {}
  for j in [:blocks.size] do
    let i := blocks.size-1-j
    let block := blocks[i]!
    for op in array block "ops" do
      let wires := opWires op
      require (wires.all active.contains) "operand outside the allocated Forte wires"
      if opName op == "measure" then
        let #[q] := wires | fail "invalid Forte readout"
        let key := number op "slot"
        require (placement.contains q && !slots.contains key) "invalid Forte readout"
        slots := slots.insert key q
        measurements := measurements.push op
      else if ((field data "instructions").getObjVal? (opName op)).isOk then pulses := pulses.push op
      else require (opName op == "barrier") s!"unsupported Forte operation {opName op}"
    if i == 0 && field block "test" == toJson (-1 : Int) then break
    require (i > 0 && field block "test" == toJson (-2 : Int) &&
      number block "one" == i-1 && number block "zero" == i-1) "expected a straight-line Forte trace"
  if let .error e := checkTerminal ir then fail e.detail
  let mut output := #[]
  for ref in array blocks[0]! "output" do
    if let .ok idx := ref.getNat? then
      let some q := slots[idx]? | fail "unknown Forte result reference"
      output := output.push (toJson q)
    else output := output.push ref
  return Json.mkObj [("pulses",.arr pulses),("measurements",.arr measurements),("output",.arr output)]

def checkNative (r : Runtime) (program tape data : Json) : Attempt Json := do
  Artifact.compareAt (← terminal program data) tape
  let mut rows := #[]
  for op in array tape "pulses" do
    let name := opName op
    let #[angle] := strings op "angles" | fail "invalid Forte pulse angle"
    let msg := "ZZ must lie between 0 and 1/4 turn"
    if name == "zz" then
      let (rad,k) ← coefficients angle
      require (rad != 0 || 0 <= k && k <= 1/2) msg
    let (x,_) ← quantize angle "turn" (name != "zz")
    if name == "zz" then require (0 <= x && x <= 0.25) msg
    let actual := instruction name (opWires op) #[toString (IR.dyadic x)]
    rows := rows.push (Physical.row (rows.size+1) 0 actual)
  inspect r data rows "turn"

end Forte

end LLVQM.CLI.Device
