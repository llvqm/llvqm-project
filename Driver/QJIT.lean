import Driver.Run
import Driver.ABI
import Driver.Companion
import Driver.SourceMap

/-! Request-oriented ORC execution. An LLQ 1 host retains the Lean
environment and the dependent decoder. Only the runtime library persists
on the LLVM side. The module is freshly assembled for each request. -/
namespace LLVQM.CLI.QJIT
open Lean System

private def checked (r : Runtime) (msg : Json) : IO Json := do
  for key in ["stage", "dataQubits", "workspace", "width"] do
    require (field msg key).getNat?.isOk "invalid qJIT allocation or stage"
  let k := number msg "stage"
  let model := string msg "model"
  let suffix := (model.drop 1).copy
  require (k >= 3 && (model == "Rinf" || (model.startsWith "R" && !suffix.startsWith "0" &&
    suffix.toNat?.any (· >= k)))) "qJIT stage is outside the selected model"
  let ir ← r.kernel (field msg "ir")
  require (ir == field msg "ir" && (array ir "params").isEmpty &&
    string (field ir "coefficients") "name" == s!"llvqm.dyadic/{k}" &&
    number ir "qubits" == number msg "dataQubits" + number msg "workspace" &&
    outputWidth ir == number msg "width")
    "qJIT instance disagrees with the selected stage, allocation or readout"
  return ir

private def summarize (a : Arguments) (base : Json) (shots : Array Json) : IO Json := do
  if !a.has "--shots" then
    return updateFields base (← IO.ofExcept shots[0]!.getObj?).toList
  if !a.has "--counts" then return base.setObjVal! "shots" (.arr shots)
  let mut counts : Std.TreeMap String Nat := {}
  for row in shots do
    let key := asciiJson (field row "decoded").compress
    counts := counts.insert key (counts.getD key 0 + 1)
  let entries ← counts.toList.mapM fun (key, n) => do
    let fraction ← floatJson (n.toUInt64.toFloat / shots.size.toUInt64.toFloat)
    return Json.mkObj [("decoded", ← parse key), ("count", toJson n), ("fraction", fraction)]
  return base.setObjVal! "counts" (toJson entries)

private def control (r : Runtime) (a : Arguments) (p : Program) (cache : FilePath)
    (digest : String) (data : Json) : IO Json := do
  require data.getObj?.isOk "a version 2 request must be an object of control inputs"
  let bindings ← a.bindings
  let supplied ← (a.value? "--samples").mapM samples
  let seed ← seedFor a
  let steps ← if a.has "--max-steps" then some <$> a.natural "--max-steps" else pure none
  ControlORC.withWorker r p data bindings (← a.natural "--max-qubits" 20) 0 (some cache) fun w => do
    let mut base := Json.mkObj [("schema", .str "llvqm.qjit/2"), ("request", data),
      ("bindings", toJson bindings), ("checkedSha256", .str digest), ("orc", w.emission)]
    if w.classical then
      require (!a.any ["--shots","--samples","--seed"]) "classical IR takes inputs and no sampling options"
    else if let some xs := supplied then
      base := base.setObjVal! "samples" (.arr (← xs.mapM floatJson))
    else base := base.setObjVal! "seed" (toJson seed)
    let mut records := #[]
    for i in [:(← a.natural "--shots" 1)] do
      let row ← w.complete (← w.start seed i supplied) steps
      if string row "status" != "returned" then
        fail (s!"{string row "message" "step_limit"} at block {number row "block"}, " ++
          s!"instruction {number row "instruction"} after {number row "steps"} steps")
      records := records.push (Json.mkObj [("result", row), ("decoded", field row "bits")])
    summarize a base records

private def ask (c : Channel) (data : Json) : IO Json := do
  c.send data.compress
  let reply ← c.receive
  require reply.getObj?.isOk "invalid qJIT host reply"
  if let .str msg := field reply "error" then fail msg
  return reply

private def legacy (r : Runtime) (a : Arguments) (c : Channel) (cache : FilePath)
    (digest : String) (data : Json) : IO Json := do
  let msg ← ask c data
  let (ir, numeric, draws, results, emission) ← try
    let ir ← checked r msg
    let mut rng := LegacyRng.init (← seedFor a)
    let mut draws := #[]
    if let some text := a.value? "--samples" then draws := #[← samples text]
    else
      for _ in [:(← a.natural "--shots" 1)] do
        let (row, next) := LegacyRng.row (drawCount ir) rng
        draws := draws.push row
        rng := next
    let numeric ← r.kernel ir "lower"
    IO.FS.withTempDir fun dir => do
      let batch ← ORC.prepare r dir numeric (← a.natural "--max-qubits" 20) false (some cache) true
      return (ir, numeric, draws, ← batch.run draws, batch.emitting)
  catch e =>
    -- A successful selection always expects one message from the driver.
    -- Cancel the pending decode before accepting the next request.
    c.send "null"
    throw e
  let reply ← ask c (toJson (results.map (field · "bits")))
  let decoded := array reply "decoded"
  require (decoded.size == results.size) "qJIT decoded shot count mismatch"
  let mut records := #[]
  for xs in draws, row in results, value in decoded do
    records := records.push (Json.mkObj [("samples", .arr (← xs.mapM floatJson)),
      ("result", row), ("decoded", value)])
  let base := updateFields msg [("schema", .str "llvqm.qjit/1"), ("request", data),
    ("sourceSha256", .str digest), ("reference", .str "checked"), ("orc", emission),
    ("checkedSha256", .str (← r.irDigest ir)), ("numericSha256", .str (← r.irDigest numeric))]
  summarize a base records

private def parseRecord (bytes : ByteArray) : IO Json := do
  let some text := String.fromUTF8? bytes | fail "invalid JSON artifact: invalid UTF-8"
  -- Bound recursive parsing independently on each line. Brackets inside
  -- quoted strings are data, including after escaped quotes.
  let mut depth := 0
  let mut quoted := false
  let mut escape := false
  for ch in text.toSlice do
    if escape then escape := false
    else if quoted && ch == '\\' then escape := true
    else if ch == '"' then quoted := !quoted
    else if !quoted then
      if ch == '[' || ch == '{' then
        depth := depth + 1
        require (depth < 1000) "invalid JSON artifact: maximum recursion depth exceeded"
      if ch == ']' || ch == '}' then depth := depth - 1
  try ABI.parseStrict text
  catch e => fail s!"invalid JSON artifact: {e}"

private def requestError (d : Diagnostics) (msg : String) : IO Json := do
  let mut reason := msg
  let mut issue : Issue := {message := msg}
  let parts := msg.splitOn ":"
  let mut name := ""
  let mut rest := parts
  while rest.length >= 6 do
    name := if name.isEmpty then rest.head! else name ++ ":" ++ rest.head!
    rest := rest.drop 1
    if let some (l,c,e,t,why) := parseSite rest then
      reason := s!"{name}:{l}:{c}: {why}"
      issue := {message := why, code := "llvqm.source", points := #[position name l c e t]}
      break
  if d.format != "text" then d.emit issue
  return Json.mkObj [("error", .str reason)]

private def stream (d : Diagnostics) (a : Arguments) (act : Json → IO Json)
    (driver : Option String := none) (locate : String → Option Issue := fun _ => none) : IO UInt32 := do
  let out ← IO.getStdout
  let line := fun (bytes : ByteArray) => do
    let (record, ok) ← try
      pure (← act (← parseRecord bytes), true)
    catch e =>
      let msg := if let some path := driver then e.toString.replace path a.input else e.toString
      if let some issue := locate msg then
        if d.format != "text" then d.emit issue
        let p := issue.points[0]!
        let extra := if issue.hint.isEmpty then "" else " " ++ issue.hint
        let reason := s!"{p.file}:{p.line}:{p.column}: {msg}{extra}"
        pure (Json.mkObj [("error", .str reason)], false)
      else pure (← requestError d msg, false)
    out.putStrLn record.compress
    out.flush
    return ok
  let mut failed := false
  if a.has "--request" then
    for data in a.all "--request" do
      unless ← line data.toUTF8 do failed := true
  else
    -- Read bytes, not a UTF-8 line, so a bad sequence cannot desynchronize
    -- a live client. Do not wait for another request to fill the buffer.
    let input ← IO.getStdin
    let mut buf := ByteArray.empty
    repeat
      let b ← input.read 1
      if b.isEmpty && buf.isEmpty then break
      if b.isEmpty || b[0]! == 10 then
        unless ← line buf do failed := true
        buf := ByteArray.empty
        if b.isEmpty then break
      else buf := buf.push b[0]!
  return if failed then 1 else 0

def run (r : Runtime) (d : Diagnostics) (a : Arguments) : IO UInt32 := do
  a.oneInput
  a.only ["--max-steps","--bind","-I","--request","--max-qubits","--samples","--seed","--shots","--counts"]
  checkOption (!a.has "--counts" || a.has "--shots") "--counts requires --shots"
  checkOption ((← a.natural "--shots" 1) > 0) "--shots must be positive"
  checkOption (!a.has "--samples" || !a.has "--shots") "--samples requires a single shot, use --seed with --shots instead"
  checkOption (!a.has "--seed" || !a.has "--samples") "choose --samples or --seed"
  for k in ["--max-qubits","--max-steps","--seed"] do discard <| a.natural k
  discard <| (a.value? "--samples").mapM samples
  discard a.bindings
  let path := FilePath.mk a.input
  let fmt := (path.extension.getD "").toLower
  IO.FS.withTempDir fun cache => do
    let consume : Consumer UInt32 := fun p _ => do
      require p.control "qjit requires a version 2 program or a version 1 Lean host"
      let digest ← r.irDigest (← p.portable)
      let info ← SourceMap.start r {p with owner := a.input}
      stream d a (control r a p cache digest) none (info.controlIssue? p.ir)
    if ["llcir","llqir","ir","json"].contains fmt then
      return ← consume (← readData r (← readText a.input) (fmt == "llcir")) none
    let header ← IO.FS.withFile path .read fun f => f.getLine
    let first := header.trimAscii.copy
    if fmt == "llc" || first == "llq 2" || first == "llc 2" then
      return ← withSource r d a (if fmt == "llc" || first == "llc 2" then "llc" else "llq") consume
    checkOption (!a.any ["--bind","--max-steps"]) "--bind and --max-steps require version 2"
    let s ← Source.read d a.input "llq"
    let f ← r.frontend a.includes
    let imports ← f.preflight s cache
    let driver := cache / "Host.lean"
    IO.FS.writeFile driver (s.body ++ "\n#llvqm_host qjit\n")
    let proc := f.lean #[s!"--setup={imports.setup}", "--run", driver.toString] #[("LLVQM_OVERRIDE", some "1")]
    withChannel proc "llvqm.qjit/1 " fun c => do
      let ready ← c.receive (some (s, d))
      require (ready == Json.mkObj [("ready",.bool true)]) "expected a qJIT host with a definition named qjit"
      stream d a (legacy r a c cache (← r.sha s.text.toUTF8)) (some driver.toString)

end LLVQM.CLI.QJIT
