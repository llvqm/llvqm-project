import Driver.Input

/-! Breakpoints on checked program positions. A recorded host program is
inspected as data, including its index. Never launch the input executable. -/
namespace LLVQM.CLI.Debug
open Lean System

abbrev Positions := Std.HashMap Address Json

def address (j : Json) : Address := (number j "block", number j "instruction")

def positions (rows : Array Json) : Positions :=
  rows.foldl (fun m row => m.insert (address row) row) {}

def annotate (sites : Positions) (event : Json) :=
  if let some src := sites[address event]? then event.setObjVal! "source" src else event

def points (site : Json) : Array Json :=
  if let .arr rows := field site "origins" then rows else if site == .null then #[] else #[site]

def place (site : Json) := s!"{string site "file"}:{number site "line"}:{number site "column"}"

structure Breakpoint where
  kind : Option String
  line : Option Nat
  file : Option String
  wire : Option Nat
  step : Nat
  back : Nat
  occurrence : Nat
  cwd : FilePath
  resolved : Option FilePath

def breakpoint (a : Arguments) : IO Breakpoint := do
  let kind := a.value? "--break"
  let choices := ["gate","barrier","measure","reset","branch","jump","return","compute","host","fail"]
  checkOption (kind.all choices.contains) "unknown breakpoint kind"
  let file := a.value? "--file"
  let line ← if a.has "--line" then some <$> a.natural "--line" else pure none
  let wire ← if a.has "--wire" then some <$> a.natural "--wire" else pure none
  let occurrence ← a.natural "--occurrence" 1
  checkOption (occurrence > 0) "--occurrence must be positive"
  let cwd ← IO.currentDir
  let resolved ← file.mapM fun name => futurePath (FilePath.mk name)
  return {kind, line, file, wire, step := ← a.natural "--step", back := ← a.natural "--back",
          occurrence, cwd, resolved}

def Breakpoint.site (b : Breakpoint) (pt : Json) : Bool := Id.run do
  if b.line.any (· != number pt "line") then return false
  let some target := b.file | return true
  let name := string pt "file"
  if name == target then return true
  if name.isEmpty then return false
  let path := (b.cwd / name).normalize
  return path == (b.cwd / target).normalize || b.resolved == some path

def Breakpoint.accepts (b : Breakpoint) (event : Json) : Bool :=
  b.kind.all (· == string event "kind") && b.wire.all ((nums event "wires").contains ·) &&
  ((b.file.isNone && b.line.isNone) || (points (field event "source")).any b.site)

def Breakpoint.removed (b : Breakpoint) (info : Json) (control : Bool) : IO Unit := do
  let some line := b.line | return
  for edit in array info "changes" do
    if !(edit.getObjVal? "instruction").isOk && (array edit "originals").any b.site then
      let msg := if control then "optimization" else "no matching breakpoint on this execution path. Optimization"
      fail s!"{msg} removed an operation on line {line} ({string edit "rule"}). {string edit "reason"}"

def Breakpoint.locate (b : Breakpoint) (events : Array Json) (info : Json) (control := false) : IO Nat := do
  if !control then
    require (b.step < events.size) "step outside execution path"
    require (b.line != some 0) "source lines start at one"
  let mut remaining := b.occurrence
  for i in [b.step:events.size] do
    if b.accepts events[i]! then
      remaining := remaining - 1
      if remaining == 0 then
        require (i >= b.back) "step outside execution path"
        return i - b.back
  if control then fail "no matching breakpoint in the recorded events"
  let msg := "no matching breakpoint on this execution path"
  if b.line.isSome && !(array info "locations").any (fun row => (points row).any b.site) then
    b.removed info false
    if (array info "locations").isEmpty then
      fail (msg ++ ". No source positions available. Rebuild the defining modules and output with -g")
  fail msg

namespace ControlStop

def event (block : Json) (i : Nat) (hosts : Std.HashMap String String) : IO Json := do
  let some op := (array block "ops")[i]? | do
    let kind := string (field block "term") "op"
    return Json.mkObj [("kind", .str (if kind == "br" then "branch" else kind))]
  let kind := string op "op"
  let tag := Json.mkObj [("kind", .str kind)]
  if ["gate","barrier"].contains kind then return mergeObject tag (selectFields op ["name","wires","angles"])
  if ["measure","reset"].contains kind then return tag.setObjVal! "wires" (.arr #[field op "wire"])
  if kind == "host" then
    let some name := hosts[string op "out"]? | fail "unknown host output"
    return updateFields tag [("out",field op "out"),("name",.str name)]
  return Json.mkObj [("kind",.str "compute"),("op",.str kind),("out",field op "out")]

def record (event state : Json) :=
  Json.mkObj [("schema",.str "llvqm.control-stop/1"),("cursor",field event "index"),
    ("event",event),("state",state)]

/-- Validate the entire final observation, including the part after the
breakpoint. Compare realized numeric angles before restoring expressions. -/
def recorded (r : Runtime) (path : FilePath) (ir : Json) (events : Positions) : IO (Array Json) := do
  let last := ((← IO.FS.readFile path).splitOn "\n").reverse.find? (!·.trimAscii.isEmpty)
  let result ← ABI.parseStrict (last.getD "{}")
  let rows := array result "events"
  require (!rows.isEmpty) "expected a shot observation with --trace-limit N"
  let blocks := array ir "blocks"
  let table := blocks.foldl (fun m b => m.insert (number b "id") b) (∅ : Std.HashMap Nat Json)
  let mut numeric : Positions := {}
  if events.toList.any (fun (_,e) => !(array e "angles").isEmpty) then
    let lowered ← Gate.request r ir "lower"
    for b in blocks, native in array lowered "blocks" do
      for op in array native "ops", i in [:(array native "ops").size] do
        if !(array op "angles").isEmpty then
          numeric := numeric.insert (number b "id",i) (field op "angles")
  let mut key := some (number ir "entry", 0)
  let mut trace := #[]
  for actual in rows, i in [:rows.size] do
    let unexpected := s!"unexpected recorded event at step {i}"
    let some loc := key | fail unexpected
    let some original := events[loc]? | fail unexpected
    require actual.getObj?.isOk unexpected
    let kind := string original "kind"
    let mut expected := (without original "source").setObjVal! "index" (toJson i)
    if let some angles := numeric[loc]? then expected := expected.setObjVal! "angles" angles
    if kind == "host" then expected := without expected "name"
    require ((← IO.ofExcept expected.getObj?).toList.all (fun (k,v) => field actual k == v))
      s!"recorded event disagrees with the debug map at step {i}"
    trace := trace.push (mergeObject (without actual "source") original)
    let some block := table[loc.1]? | fail unexpected
    if loc.2 < (array block "ops").size then key := some (loc.1, loc.2 + 1)
    else if ["branch","jump"].contains kind then
      if kind == "branch" then
        require (field actual "bit").getBool?.isOk s!"missing recorded branch condition at step {i}"
      let edge := if kind == "jump" then "edge" else if boolean actual "bit" then "one" else "zero"
      let target := field (field (field block "term") edge) "target"
      require (target.getNat?.isOk && field actual "next" == target) s!"recorded control edge mismatch at step {i}"
      key := some (← IO.ofExcept target.getNat?,0)
    else key := none
  return trace

def live (r : Runtime) (a : Arguments) (b : Breakpoint) (ir : Json)
    (events : Positions) : IO Json := do
  let seed ← a.natural "--seed"
  let draws ← (a.value? "--samples").mapM samples
  let row := Json.mkObj [("seed",toJson seed), ("shot",toJson (0 : Nat)),
    ("samples", toJson (← draws.mapM fun xs => xs.mapM floatJson))]
  let cfg := Json.mkObj [("inputs", ← inputsFor a), ("bindings",toJson (← a.bindings)),
    ("maxQubits",toJson (← a.natural "--max-qubits" 20)), ("traceLimit",toJson (0 : Nat)),
    ("classicalOnly",.bool (extension a.input == "llcir")), ("row",row)]
  let limit ← a.natural "--max-steps"
  if a.has "--max-steps" then require (b.step <= limit) "initial step exceeds --max-steps"
  let cmd : IO.Process.SpawnArgs := {cmd := r.exe.toString, args := #["--shot-session","2"], inheritEnv := false}
  let replay := fun (step : Nat) (search : Bool) => withChannel cmd "" fun c => do
    c.send ir.compress
    c.send cfg.compress
    let mut state ← c.receive
    if step > 0 && string state "status" == "running" then state ← c.step step
    let mut remaining := if search then b.occurrence else 1
    while string state "status" == "running" do
      let some e := events[address state]? | fail "missing control position"
      let index := number state "steps"
      if !search || b.accepts e then
        remaining := remaining - 1
        if remaining == 0 then
          if search && b.back > 0 then
            require (index >= b.back) "step outside execution path"
            return Sum.inl (index - b.back)
          if (state.getObjVal? "draws").isOk then
            c.send s!"snapshot {← a.natural "--offset"} {← a.natural "--max-amplitudes" 256}"
            let reply ← c.receive
            if let .str msg := field reply "error" then fail msg
            state := mergeObject state reply
          return Sum.inr (record (e.setObjVal! "index" (toJson index)) state)
      if a.has "--max-steps" && index >= limit then fail s!"breakpoint not reached in {index} steps"
      state ← c.step 1
    fail (string state "message" "no matching breakpoint on this execution path")
  match ← replay b.step true with
  | .inr result => return result
  | .inl step =>
    let .inr result ← replay step false | fail "step outside execution path"
    return result

def stop (r : Runtime) (a : Arguments) (b : Breakpoint) (src : Json) : IO Json := do
  require (!a.any ["--entry","--diff","--jit","--against","--passes"] && a.level?.isNone)
    "debug a selected version 2 program directly. Apply optimization flags when building it."
  let ir := field src "ir"
  let mut hosts : Std.HashMap String String := {}
  if hostIR ir then
    require (a.has "--events") "supply --events FILE from a trusted run with --trace-limit N to inspect host calls"
    let index ← Executable.readIndex r (← IO.FS.readBinFile a.input)
    for h in array index "hosts" do hosts := hosts.insert (string h "out") (string h "name")
  let sites := positions (array src "locations")
  let mut events : Positions := {}
  let mut found := false
  for block in array ir "blocks" do
    let id := number block "id"
    for j in [:(array block "ops").size + 1] do
      let e := annotate sites (indexed id j (← event block j hosts))
      found := found || b.accepts e
      events := events.insert (id,j) e
  unless found do
    b.removed src true
    fail "no matching breakpoint in this control program"
  if let some path := a.value? "--events" then
    require (!a.any ["--inputs","--samples","--bind","--max-steps"])
      "--events already specifies the recorded execution path"
    let history ← recorded r path ir events
    let cursor ← b.locate history src true
    return record (history[cursor]!) .null
  live r a b ir events

def describe (doc : Json) :=
  let e := field doc "event"
  let site := field e "source"
  let origin := if site == .null then "" else place site ++ "  "
  let label := string e "name" (string e "op" (string e "kind"))
  s!"Step {number doc "cursor"}  {label}  {origin}(block {number e "block"}, instruction {number e "instruction"})"

end ControlStop
end LLVQM.CLI.Debug
