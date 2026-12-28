import Driver.Breakpoint

namespace LLVQM.CLI.Debug
open Lean System

def input (r : Runtime) (d : Diagnostics) (a : Arguments) : IO Json := do
  if a.input != "-" && !a.has "--from" then
    let ext := extension a.input
    if ext == "oq" then fail "select an entry with llvqm -S -g --entry EXPR and debug the resulting .llqir"
    if !["llq","llc"].contains ext then
      if let some src ← SourceMap.readInfo r a.input then
        require (!a.has "--entry") "--entry requires Lean DSL input"
        return src
      if !["llqir","json","ir","ll","qir","qasm","qpy"].contains ext then
        fail s!"missing {a.input}.debug.json, rebuild with -g"
  let p ← checkedProgram r d a
  require (!p.control) "debug a version 2 output built with -g"
  inputRecord r a p

structure Path where
  draws : Array Float
  bindings : IR.Bindings := []
  limit : Nat := 20

def Path.create (a : Arguments) (ir : Json) : IO Path := do
  let draws ← if let some raw := a.value? "--samples" then samples raw else do
    pure (LegacyRng.row (drawCount ir) (LegacyRng.init (← a.natural "--seed"))).1
  return {draws, bindings := ← a.bindings, limit := ← a.natural "--max-qubits" 20}

def Path.observe (p : Path) (r : Runtime) (ir : Json) (cursor limit offset : Nat := 0) : IO Json := do
  try
    r.assist ir "observe" [("samples", .arr (← p.draws.mapM floatJson)), ("bindings", toJson p.bindings),
      ("maxQubits", toJson p.limit), ("cursor", toJson cursor), ("maxAmplitudes", toJson limit),
      ("amplitudeOffset", toJson offset)]
  catch e =>
    if e.toString.contains "invalid draw" then
      fail s!"missing replay sample at index {p.draws.size} (include resets)"
    throw e

def Path.replay (p : Path) (r : Runtime) (src : Json) (b : Breakpoint)
    (limit offset : Nat) : IO Json := do
  let ir := field src "ir"
  let start ← p.observe r ir 0 limit offset
  let sites := positions (array src "locations")
  let events := (array start "events").map (annotate sites)
  let cursor ← b.locate events src
  let mut state := field start "state"
  if cursor != 0 then
    let step ← p.observe r ir cursor limit offset
    require (field start "events" == field step "events" && field start "result" == field step "result")
      "replay diverged from the recorded execution"
    state := field step "state"
  return Json.mkObj [("schema",.str "llvqm.debug/1"),("input",src),("bindings",toJson p.bindings),
    ("samples",.arr (← p.draws.mapM floatJson)),("result",field start "result"),("events",.arr events),
    ("cursor",toJson cursor),("state",state)]

def bit (j : Json) := if boolean j "bit" then "1" else "0"

def binary (n width : Nat) : String := Id.run do
  let mut s := ""
  for i in [:width] do s := (if n / 2^i % 2 == 1 then "1" else "0") ++ s
  return s

def describe (doc : Json) : IO String := do
  let events := array doc "events"
  let cursor := number doc "cursor"
  let step := events[cursor]!
  let state := field doc "state"
  let src := field step "source"
  let mut pos := s!"block {number step "block"}, instruction {number step "instruction"}"
  if src != .null then
    pos := s!"{place src}  ({pos})"
    if boolean src "candidate" then pos := "Candidate " ++ pos
  let kind := string step "kind"
  let name := string step "name" kind
  let wires := String.intercalate ", " <| (nums step "wires").toList.map (fun j => "q" ++ toString j)
  let mut rows := #[s!"Step {cursor} of {events.size-1}  {name} {wires}  {pos}"]
  if let .str txt := field src "text" then rows := rows.push ("  " ++ txt.trimAscii.copy)
  let pts := points src
  for point in ((pts.filter (!boolean · "candidate")) ++ (pts.filter (boolean · "candidate"))).extract 1 do
    let tag := if boolean point "candidate" then "Candidate" else "Also from"
    rows := rows.push s!"  {tag} {place point}"
    if let .str txt := field point "text" then rows := rows.push ("  " ++ txt.trimAscii.copy)
  if ["measure","reset"].contains kind then
    let p ← floatText (← doubleValue (field step "p1").compress)
    let x ← floatText (← doubleValue (field step "sample").compress)
    rows := rows.push s!"  P(1) {p}  sample[{number step "draws"}] {x}  bit {bit step}"
  if kind == "branch" then
    rows := rows.push s!"  result[{number step "slot"}] = {bit step} → block {number step "next"}"
  if kind == "jump" then rows := rows.push s!"  → block {number step "next"}"
  if kind == "gate" && !(array step "angles").isEmpty then
    rows := rows.push ("  Radians " ++ String.intercalate ", " (strings step "angles").toList)
  let amps := array state "amplitudes"
  rows := rows.push s!"  Before step  {number state "draws"} draws  {amps.size}/{number state "amplitudeCount"} amplitudes"
  rows := rows.push "  Basis states are written with q0 on the right."
  let n := number (field (field doc "input") "ir") "qubits"
  for amp in amps, j in [:amps.size] do
    let some #[x, y] := amp.getArr?.toOption | fail "invalid amplitude"
    let re ← doubleValue x.compress
    let im ← doubleValue y.compress
    if re != 0 || im != 0 then
      let i := j + number state "offset"
      let sign := if im.toBits >>> 63 == 0 then "+" else ""
      rows := rows.push s!"    [{i}]  |{binary i n}⟩  {← floatText re} {sign}{← floatText im}i"
  if boolean state "truncated" then
    rows := rows.push "  Partial state. Use --offset and --max-amplitudes to change the range."
  rows := rows.push ("  Replayed output  " ++ bitstring (field doc "result"))
  return String.intercalate "\n" rows.toList

end LLVQM.CLI.Debug
