import Driver.Readback

/-! Offline Kingston OpenQASM. Read the physical file into a canonical
successor-first graph independently of the writer. Sharing equal tails
avoids enumerating paths and keeps older branch layouts replayable. -/
namespace LLVQM.CLI.Device.Kingston
open Lean Physical

structure Registers where
  memory : Nat
  direct : Bool
  slots : Array Nat
  addresses : Array Nat
  exits : Array Json
  deriving Inhabited

def layout (ir : Json) : Attempt Registers := do
  let blocks := array ir "blocks"
  let exits := (Array.range blocks.size).filterMap fun i =>
    let b := blocks[i]!
    if field b "test" == toJson (-1 : Int) then
      some <| Json.mkObj [("block",toJson i),("output",field b "output")]
    else none
  let count := slots ir
  if count > 1000000 then unknown "physical readback supports up to one million result slots" "readback"
  let all := Array.range count
  let some first := exits[0]? | fail "expected a terminating circuit"
  if exits.all (fun e => field e "output" == field first "output") then
    if let .ok order := first.getObjValAs? (Array Nat) "output" then
      let visible := Std.HashSet.ofArray order
      if visible.size == order.size && order.all (· < count) then
        let hidden := all.filter (!visible.contains ·)
        let order := hidden ++ order
        let mut addresses := Array.replicate count 0
        for k in order, i in [:count] do addresses := addresses.set! k i
        return ⟨hidden.size,true,order,addresses,exits⟩
  return ⟨count,false,all,all,exits⟩

def Registers.readout (regs : Registers) (width : Nat) : Json :=
  let names := (if regs.memory != 0 then #[mem] else #[]) ++
    (if regs.direct && width > 0 then #[out] else #[])
  Json.mkObj [("register",if names.size == 1 then .str names[0]! else .null),("registers",toJson names),
    ("slots",toJson regs.addresses),("exits",.arr regs.exits)]

private def bit (regs : Registers) (slot : Nat) : String :=
  let i := regs.addresses[slot]!
  if i < regs.memory then s!"{mem}[{i}]" else s!"{out}[{i-regs.memory}]"

def write (r : Runtime) (program data : Json) : Attempt ByteArray := do
  let ir := field program "flow"
  let .ok view ← checkControl r ir data none | fail "invalid Kingston control flow"
  let regs ← layout ir
  let width := outputWidth ir
  let blocks := array ir "blocks"
  let mut lines := #["OPENQASM 3.0;","include \"stdgates.inc\";"]
  if regs.memory > 0 then lines := lines.push s!"bit[{regs.memory}] {mem};"
  if width > 0 then lines := lines.push s!"bit[{width}] {out};"
  let mut pad := ""
  let .ok schedule := view.getArr? | fail "invalid Kingston control flow"
  for action in Structured.actions schedule do
    match action with
    | .branch slot =>
      lines := lines.push (pad ++ "if (" ++ bit regs slot ++ ") {")
      pad := pad ++ "  "
    | .otherwise => lines := lines.push ((pad.drop 2).copy ++ "} else {")
    | .finish =>
      pad := (pad.drop 2).copy
      lines := lines.push (pad ++ "}")
    | .block i =>
      let b := blocks[i]!
      for op in array b "ops" do
        let wires := String.intercalate ", " ((opWires op).toList.map fun w => "$" ++ toString w)
        let name := opName op
        if name == "measure" then
          lines := lines.push (pad ++ bit regs (number op "slot") ++ " = measure " ++ wires ++ ";")
        else
          let params ← (strings op "angles").mapM fun s => do floatText (← quantize s "radian").1
          let args := if params.isEmpty then "" else "(" ++ String.intercalate ", " params.toList ++ ")"
          lines := lines.push (pad ++ name ++ args ++ " " ++ wires ++ ";")
      if !regs.direct && field b "test" == toJson (-1 : Int) then
        let refs ← getAs (α := Array Int) b "output"
        for v in refs, j in [:refs.size] do
          let source := if v == -1 then "0" else if v == -2 then "1" else s!"{mem}[{v}]"
          lines := lines.push (pad ++ s!"{out}[{j}] = {source};")
  return (String.intercalate "\n" lines.toList ++ "\n").toUTF8

private structure Tape where
  nodes : Array Json := #[]
  ids : Std.HashMap String Int := {}
  branched : Bool := false
  deriving Inhabited

private def add (op : Json) : StateT Tape IO Int := do
  let key ← Artifact.serialize op
  let tape ← get
  if let some k := tape.ids[key]? then return k
  let idx := Int.ofNat tape.nodes.size
  set ({nodes := tape.nodes.push op, ids := tape.ids.insert key idx,
        branched := tape.branched || (op.getObjVal? "equals").isOk} : Tape)
  return idx

private def document (memory width : Nat) (build : StateT Tape IO Int) : IO Json := do
  let (first,tape) ← build.run {}
  let body := if tape.branched then Json.mkObj [("entry",toJson first),("nodes",.arr tape.nodes)]
    else .arr (tape.nodes.reverse.map (without · "next"))
  return Json.mkObj [("memory",toJson memory),("output",toJson width),("body",body)]

private def byGraph (graph : Array Json) (blocks : Array (Array Json)) (regs : Registers) :
    StateT Tape IO Int := do
  let mut entries : Array Int := #[]
  for node in graph do
    let test ← getAs (α := Int) node "test"
    let mut tail := -1
    if test == -2 then tail := entries[number node "one"]!
    if test >= 0 then
      tail ← add <| Json.mkObj [("slot",toJson regs.addresses[test.toNat]!),("equals",toJson 1),
        ("one",toJson entries[number node "one"]!),("zero",toJson entries[number node "zero"]!)]
    for op in blocks[number node "block"]!.reverse do
      tail ← add (op.setObjVal! "next" (toJson tail))
    entries := entries.push tail
  return entries.back!

private def expected (r : Runtime) (ir : Json) (regs : Registers) (rules : Option Nat) :
    IO (Json × Array Json) := do
  let graph ← IO.ofExcept (← r.kernel ir "structure" [("rules",toJson rules)]).getArr?
  let mut blocks := #[]
  let mut rounding := #[]
  for b in array ir "blocks" do
    let mut body := #[]
    for op in array b "ops" do
      let (converted,entries) ← rounded op
      rounding := rounding ++ entries
      body := body.push <| if opName op == "measure" then
        converted.setObjVal! "slot" (toJson regs.addresses[number op "slot"]!) else converted
    if !regs.direct && field b "test" == toJson (-1 : Int) then
      body := body ++ (array b "output").mapIdx (fun j v => Json.mkObj [("store",toJson j),("value",v)])
    blocks := blocks.push body
  return (← document regs.memory (outputWidth ir) (byGraph graph blocks regs),rounding)

private partial def sequence (body : Array Json) (start : Int) : StateT Tape IO Int := do
  let mut tail := start
  for item in body.reverse do
    if (item.getObjVal? "equals").isOk then
      let one ← sequence (array item "one") tail
      let zero ← sequence (array item "zero") tail
      tail ← add (updateFields item [("one",toJson one),("zero",toJson zero)])
    else tail ← add (item.setObjVal! "next" (toJson tail))
  return tail

def verify (r : Runtime) (program data : Json) (bytes : ByteArray) (rules : Option Nat) :
    Attempt Projection := do
  if field program "revision" != field data "revision" || string program "angleUnit" != "radian" then
    unknown "unexpected Kingston profile revision or angle unit" "readback"
  let ir := field program "flow"
  let regs ← layout ir
  let (ideal,rounding) ← expected r ir regs rules
  let text ← utf8 bytes "physical OpenQASM"
  let decoded ← Physical.decode text (← OpenQasm.parse text) true
  let observed ← document (decoded.sizes.getD mem 0) (decoded.sizes.getD out 0) (sequence decoded.body (-1))
  Artifact.compareAt ideal observed
  let request := Json.mkObj [("program",program),("angles",← angleProposals ir floatText),
    ("rules",toJson rules),("text",.str text)]
  let projection := Json.mkObj [("memory",toJson regs.memory),("direct",.bool regs.direct),("slots",toJson regs.slots)]
  Artifact.compareAt projection (← r.checker #["--kingston"] request.compress)
  discard <| inspect r data decoded.rows "radian" "readback"
  return {observed,rounding,checks := ["openqasm","isa","control"],readout := regs.readout (outputWidth ir)}

end LLVQM.CLI.Device.Kingston
