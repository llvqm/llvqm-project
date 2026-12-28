import Driver.Run
import Driver.Optimize
import Driver.Base64

/-! A portable shot crosses a process boundary only as data. The digest
covers the cursor, the exact graph, specialization recipe, draw row and
all binary64 state words. The interpreter rechecks the restored frame. -/
namespace LLVQM.CLI.Checkpoint
open Lean System

def maxBytes := 64 * 1024 * 1024
def format := "llvqm.checkpoint/1"
def encoding := "complex128-le-wire0-lsb"

private def keys (obj : Json) (names : String) : IO Unit := do
  let fields := names.splitOn " "
  require (obj.getObj?.toOption.any fun o => o.size == fields.length && fields.all o.contains)
    s!"invalid checkpoint fields, expected {names}"

private def counter (obj : Json) (key : String) : IO Nat := do
  let err := "expected a nonnegative 64-bit checkpoint counter"
  let .ok n := obj.getObjValAs? Nat key | fail err
  require (n < 2^64) err
  return n

/-- The original format distinguishes integer zero and floating zero in a
replay row. Its digest also uses short scientific notation for small draws. -/
private def replay (row : Json) : IO String := do
  let values := field row "samples"
  if values == .null then return row.compress
  let err := "invalid checkpoint replay row"
  let .arr xs := values | fail err
  let mut texts := #[]
  for x in xs do
    let .num n := x | fail err
    require (n.exponent <= 4096 && n.mantissa >= 0 && n.mantissa.natAbs < 10^n.exponent) err
    if n.exponent == 0 then texts := texts.push "0"
    else texts := texts.push (← floatText (IR.binary64 ((n.mantissa : Rat) / 10^n.exponent)))
  let samples := "[" ++ String.intercalate "," texts.toList ++ "]"
  return "{\"samples\":" ++ samples ++ ",\"seed\":" ++ (field row "seed").compress ++
    ",\"shot\":" ++ (field row "shot").compress ++ "}"

private def serialize (doc : Json) : IO String := do
  let props ← IO.ofExcept doc.getObj?
  let mut entries := #[]
  for (name,v) in props.toList do
    let value ← if name == "row" then replay v else pure v.compress
    entries := entries.push ((Json.str name).compress ++ ":" ++ value)
  return "{" ++ String.intercalate "," entries.toList ++ "}"

private def digest (r : Runtime) (doc : Json) : IO String := do
  r.sha (asciiJson (← serialize doc)).toUTF8

private def validate (doc : Json) (limit : Nat) : IO ByteArray := do
  let extra := (doc.getObjVal? "specialization").isOk
  keys doc ("format program inputs bindings row cursor encoding state" ++ if extra then " specialization" else "")
  require (string doc "format" == format && string doc "encoding" == encoding)
    "incompatible checkpoint version or numeric encoding"
  require ((field doc "program").getStr?.isOk && (field doc "inputs").getObj?.isOk)
    "invalid checkpoint program or inputs"
  for name in if extra then ["bindings","specialization"] else ["bindings"] do
    require ((doc.getObjValAs? IR.Bindings name).isOk) "invalid checkpoint bindings"
  require ((array doc "specialization").isEmpty || (array doc "bindings").isEmpty)
    "checkpoint bindings cannot be both specialized and live"
  let cursor := field doc "cursor"
  keys cursor "block instruction steps draws qubits frame"
  discard <| counter cursor "block"
  let draws ← counter cursor "draws"
  require ((← counter cursor "steps") >= max draws (← counter cursor "instruction")) "inconsistent checkpoint counters"
  let .ok frame := (field cursor "frame").getObj? | fail "invalid checkpoint frame"
  require (frame.size <= 1000000) "invalid checkpoint frame"
  for (_, value) in frame.toList do
    if value.getBool?.isOk then continue
    let .str s := value | fail "invalid checkpoint frame value"
    require (!s.isEmpty && s.utf8ByteSize <= 100000 && s.toList.all Char.isDigit) "invalid checkpoint frame value"
  let row := field doc "row"
  keys row "shot seed samples"
  discard <| counter row "shot"
  discard <| counter row "seed"
  if field row "samples" != .null then
    require (draws <= (array row "samples").size) "invalid checkpoint replay row"
  if field cursor "qubits" == .null then
    require (draws == 0 && field doc "state" == .null) "unexpected state for a classical checkpoint"
    return .empty
  let n ← counter cursor "qubits"
  require (n <= min limit 20) "checkpoint exceeds qubit limit"
  let size := 2^n*16
  let text := string doc "state"
  require (text.utf8ByteSize == (size+2)/3*4) "checkpoint state dimension mismatch"
  let data ← Base64.decode text "invalid checkpoint state encoding"
  require (data.size == size) "noncanonical checkpoint state"
  let mut norm := 0.0
  for offset in [:size:16] do
    let re := Float.ofBits (decodeNat data offset 8).toUInt64
    let im := Float.ofBits (decodeNat data (offset+8) 8).toUInt64
    norm := norm + (re*re + im*im)
  require (norm.isFinite && (norm-1.0).abs < 1.0e-7) "invalid checkpoint state norm"
  return data

def load (r : Runtime) (file : FilePath) (limit : Nat) : IO (Json × ByteArray) := do
  let bytes ← IO.FS.withFile file .read fun f => f.read (maxBytes+1).toUSize
  require (bytes.size <= maxBytes) "checkpoint exceeds 64 MiB"
  let doc ← ABI.parseStrict (← utf8 bytes)
  let data := without doc "checksum"
  require (doc.getObj?.isOk && string doc "checksum" == (← digest r data)) "invalid checkpoint checksum"
  return (data, ← validate data limit)

private def get (c : Channel) (command : String) : IO Json := do
  c.send command
  let reply ← c.receive
  if let .str err := field reply "error" then fail err
  return reply

private def save (r : Runtime) (path : String) (c : Channel) (program : String)
    (cfg : Json) (specialization : IR.Bindings) : IO Unit := do
  let cursor := field (← get c "checkpoint") "cursor"
  let mut state := Json.null
  if field cursor "qubits" != .null then
    let n ← counter cursor "qubits"
    require (n <= 20) "checkpoint exceeds qubit limit"
    let size := 2^n
    let mut data := ByteArray.emptyWithCapacity (size*16)
    for i in [:size:4096] do
      let reply ← get c s!"words {i}"
      let pairs ← getAs (α := Array (Nat × Nat)) reply "words"
      require (pairs.size == min 4096 (size-i)) "invalid checkpoint chunk size"
      for (re,im) in pairs do
        require (re < 2^64 && im < 2^64) "invalid checkpoint float encoding"
        data := data ++ encodeNat re 8 ++ encodeNat im 8
    state := .str (Base64.encode data)
  let mut doc := Json.mkObj [("format",.str format),("encoding",.str encoding),("program",.str program),
    ("inputs",field cfg "inputs"),("bindings",field cfg "bindings"),("row",field cfg "row"),
    ("cursor",cursor),("state",state)]
  if !specialization.isEmpty then doc := doc.setObjVal! "specialization" (toJson specialization)
  discard <| validate doc (number cfg "maxQubits")
  let signed := doc.setObjVal! "checksum" (.str (← digest r doc))
  let text := (← serialize signed) ++ "\n"
  require (text.utf8ByteSize <= maxBytes) "checkpoint exceeds 64 MiB"
  -- A dash is a literal checkpoint name. The cursor always goes to stdout.
  adjacentTemp path fun dir => do
    let file := dir / "checkpoint"
    IO.FS.writeFile file text
    IO.FS.rename file path

private def restore (c : Channel) (data : ByteArray) : IO Unit := do
  let step := 4096 * 16
  for i in [:data.size:step] do
    let mut words := #[]
    for j in [i:min (i+step) data.size:16] do
      words := words.push (decodeNat data j 8, decodeNat data (j+8) 8)
    c.send (toJson words).compress

def run (r : Runtime) (d : Diagnostics) (a : Arguments) (p : Program) (policy : Policy) : IO UInt32 := do
  checkOption (portableIR p.ir && !p.hosted) "checkpoints require portable IR version 2"
  let cap ← a.natural "--max-qubits" 20
  let limit := min 20 cap
  let mut ir := p.ir
  let mut inputs ← inputsFor a
  let mut bindings ← a.bindings
  let mut specialization : IR.Bindings := []
  let mut row := Json.null
  let mut resume := none
  if let some path := a.value? "--restore-checkpoint" then
    let (doc, bytes) ← load r path limit
    inputs := field doc "inputs"
    bindings ← getAs doc "bindings"
    specialization := (doc.getObjValAs? IR.Bindings "specialization").toOption.getD []
    row := field doc "row"
    resume := some (doc,bytes)
  else
    let draws ← (a.value? "--samples").mapM fun text => do (← samples text).mapM floatJson
    row := Json.mkObj [("shot",toJson (0 : Nat)), ("seed",toJson (← seedFor a)), ("samples", toJson draws)]
  if policy.active then
    if specialization.isEmpty then specialization := bindings
    validateOriginal r ir specialization cap
    let info ← if policy.reporting || policy.requested then SourceMap.start r p else pure {}
    ir := (← Optimize.run r d ir policy info specialization).1
    bindings := []
  let identity ← r.irDigest ir
  let mut cfg := Json.mkObj [("inputs",inputs),("bindings",toJson bindings),("maxQubits",toJson limit),
    ("row",row),("traceLimit",toJson (← a.natural "--trace-limit")),("classicalOnly",.bool p.classical)]
  if let some (doc,_) := resume then
    require (string doc "program" == identity) "checkpoint program mismatch"
    cfg := cfg.setObjVal! "resume" (field doc "cursor")
  withChannel {cmd := r.exe.toString,args := #["--shot-session","2"],inheritEnv := false} "" fun c => do
    c.send ir.compress
    c.send cfg.compress
    if let some (_,bytes) := resume then restore c bytes
    let mut result ← c.receive
    if !(result.getObjVal? "draws").isOk && a.any ["--samples","--seed","--max-qubits"] then
      usage "classical IR takes --inputs and no quantum execution options"
    if a.has "--max-steps" then result ← c.step (← a.natural "--max-steps")
    else
      while string result "status" == "running" do result ← c.step 65536
    if let some path := a.value? "--save-checkpoint" then
      require (string result "status" == "running") "checkpoint requires a running shot"
      save r path c identity cfg specialization
      IO.println result.compress
      return 0
    if string result "status" != "returned" then return ← shotError a result
    (Results.record {} a result).publish a

end LLVQM.CLI.Checkpoint
