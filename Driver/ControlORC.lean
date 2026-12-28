import Driver.ControlQIR
import Driver.ORC

/-! A single control shot stays on the ORC stack between advances. The
runtime sends compact event tuples. Resolve all user names and sparse
block IDs using the checked plan, without executing them as LLVM text. -/
namespace LLVQM.CLI.ControlORC
open Lean System

structure Worker where
  channel : Channel
  plan : Json
  trace : Nat
  emission : Json

def Worker.classical (w : Worker) := boolean w.plan "classical"

def withWorker {α} (r : Runtime) (p : Program) (inputs : Json) (bindings : IR.Bindings)
    (limit trace : Nat) (cache : Option FilePath) (act : Worker → IO α) : IO α := do
  let plan ← ControlIR.plan r (← p.portable) "qir" bindings inputs
  require (!p.classical || boolean plan "classical") "LLCIR 2: expected a classical program"
  let n := number plan "qubits"
  let results := (array plan "blocks").foldl (fun k b =>
    k + ((array b "ops").filter fun op => string op "op" == "measure").size) 0
  require (n <= min 24 limit) s!"qJIT capacity exceeded: {n} qubits (--max-qubits {limit}, hard limit 24)"
  require (results <= 1000000) s!"qJIT capacity exceeded: {results} result slots (limit 1000000)"
  IO.FS.withTempDir fun dir => do
    let text ← ControlIR.render plan inputs true
    let code := "#define LLVQM_CONTROL 1\n" ++ LLVM.runtimeSource #[plan] ++ "\n" ++ (include_str "../native/control.c")
    let lib ← ORC.runtime r (cache.getD dir) code
    let cmd ← ORC.assemble dir lib text
    let bc ← IO.FS.readBinFile (dir / "run.bc")
    let emission := Json.mkObj [("engine",.str "llvm-orc"),("entry",.str "llvqm_batch"),
      ("moduleSha256",.str (← r.sha (text ++ ORC.driver).toUTF8)), ("bitcodeSha256",.str (← r.sha bc))]
    withChannel cmd "" fun channel => do
      channel.send s!"{n} {results} {min trace (2^64-1)}"
      act {channel,plan,trace,emission}

private def nextEvent (plan : Json) (shot : Nat) (events row : Array Json) : IO (Array Json) := do
  let invalid := "invalid qJIT observation"
  match row with
  | #[.str "draw",sample,p1,bit] =>
    let some event := events.back? | fail invalid
    return events.pop.push (updateFields event [("sample",sample), ("p1",p1), ("bit",bit)])
  | #[.str "branch",bit] =>
    let some event := events.back? | fail invalid
    let label := field event (if bit == .bool true then "one" else "zero")
    return events.pop.push (updateFields event [("bit",bit),("next",label)])
  | #[.str "step",block,idx,draws] =>
    let some b := (array plan "blocks")[(← IO.ofExcept block.getNat?)]? | fail invalid
    let i ← IO.ofExcept idx.getNat?
    let ops := array b "ops"
    let mut e := Json.mkObj [("index",toJson events.size), ("shot",toJson shot), ("block",field b "id"),
      ("instruction",idx), ("draws",draws)]
    if i == ops.size then
      let t := field b "term"
      match string t "op" with
      | "br" =>
        e := updateFields e [("kind",.str "branch"), ("one",field (field t "one") "target"),
          ("zero",field (field t "zero") "target")]
        if let .str ref := field (field t "cond") "ref" then e := e.setObjVal! "cond" (.str ref)
      | "jump" => e := updateFields e [("kind",.str "jump"),("next",field (field t "edge") "target")]
      | other => e := e.setObjVal! "kind" (.str other)
    else
      let some op := ops[i]? | fail invalid
      let kind := string op "op"
      if ["measure","reset"].contains kind then
        e := updateFields e [("kind",.str kind),("wire",field op "wire"),("wires",.arr #[field op "wire"]),("out",field op "out")]
      else if ["gate","barrier"].contains kind then
        e := updateFields e [("kind",.str kind),("name",.str (opName op)),("wires",field op "wires"),
          ("angles",.arr (array op "angles"))]
      else
        let prim := match kind with
          | "xorTrue" => "not" | "minSub" => "sub" | "mux" => "select" | _ => kind
        e := updateFields e [("kind",.str "compute"),("op",.str prim),("out",field op "out")]
    return events.push e
  | _ => fail invalid

def Worker.read (w : Worker) (shot : Nat) (history : Array Json := #[]) : IO Json := do
  let mut events := history
  let mut result := Json.null
  repeat
    let reply ← w.channel.receive
    if let .arr row := reply then events ← nextEvent w.plan shot events row
    else
      require reply.getObj?.isOk "invalid qJIT result"
      result := reply
      break
  let status := string result "status"
  let recorded := number result "steps" <= w.trace && !events.isEmpty
  if status == "returned" then
    require ((array result "bits").size == outputWidth w.plan) "qJIT result width mismatch"
    if recorded then events := events.pop.push (events.back!.setObjVal! "bits" (field result "bits"))
  else
    let some block := (array w.plan "blocks")[number result "block"]? | fail "invalid qJIT block"
    result := result.setObjVal! "block" (field block "id")
    if status == "failed" then result := result.setObjVal! "message" (field (field block "term") "message")
    if status == "invalid" then
      let i := number result "instruction"
      let n := number result "draws"
      let missing := ((array block "ops").extract i).filter fun op => ["measure","reset"].contains (string op "op")
      let msg := s!"invalid draw {n} in block {number block "id"}, instruction {i}: " ++
        s!"need at least {n+missing.size} draws on this path, got {n} valid draws"
      result := updateFields result [("status",.str "failed"),("message",.str msg)]
    if string result "status" == "failed" && recorded then
      let last := events.back!
      let failEvent := Json.mkObj [("kind",.str "fail"),("message",field result "message"),("shot",toJson shot),
        ("index",field last "index"),("block",field block "id"),("instruction",field last "instruction"),("draws",field last "draws")]
      events := events.pop.push failEvent
  if w.classical then result := without result "draws"
  else result := result.setObjVal! "shot" (toJson shot)
  if w.trace > 0 then
    result := updateFields result [("events",.arr events), ("truncated",toJson (decide (number result "steps" > w.trace)))]
  return result

def Worker.start (w : Worker) (seed shot : Nat) (draws : Option (Array Float)) : IO Json := do
  let mode := if draws.isSome then 1 else 0
  let values := draws.getD #[]
  let data := String.intercalate " " (values.toList.map fun x => if 0 <= x && x < 1 then scientific x else "-1")
  w.channel.send s!"r {seed.toUInt64} {shot.toUInt64} {mode} {values.size} {data}"
  w.read shot

def Worker.advance (w : Worker) (result : Json) (steps : Nat) : IO Json := do
  let mut remaining := steps
  let mut row := result
  while remaining > 0 && string row "status" == "running" do
    let n := min remaining (2^24)
    w.channel.send s!"a {n}"
    row ← w.read (number row "shot") (array row "events")
    remaining := remaining-n
  return row

def Worker.complete (w : Worker) (row : Json) (limit : Option Nat) : IO Json := do
  if let some n := limit then return ← w.advance row n
  let mut status := row
  while string status "status" == "running" do status ← w.advance status 65536
  return status

end LLVQM.CLI.ControlORC
