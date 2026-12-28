import Driver.AdaptiveOps

/-! Adaptive QIR is read as data. The import path never assembles the
input or loads code. Unsupported module items or instructions fail closed. -/
namespace LLVQM.CLI.Adaptive
open Lean ControlData

private def hasFlag (text name value : String) : Bool :=
  ((text.splitOn ("!\"" ++ name ++ "\",")).drop 1).any fun s =>
    let raw := s.trimAsciiStart.copy
    raw.startsWith value && (raw.length == value.length || !validName ((raw.drop value.length).take 1).copy)

private def resource (text kind : String) : IO Nat := do
  let msg := s!"invalid QIR {kind} count"
  let [v] := QIR.attrValues text ("required_num_" ++ kind) | fail msg
  let some n := v.toNat? | fail msg
  require (n <= 100000) msg
  return n

private def declaration (line : String) : Bool := Id.run do
  if ["!","attributes ","declare ","source_filename ","target "].any (fun s => line.startsWith s) then return true
  let [name,body] := line.splitOn " = internal constant [" | return false
  let [n,quoted] := body.splitOn " x i8] c\"" | return false
  return name.startsWith "@" && validName (name.drop 1).copy && n.toNat?.isSome &&
    quoted.endsWith "\"" && !(quoted.dropEnd 1).copy.contains '"'

private def entry (line : String) : IO String := do
  let msg := "unsupported QIR entry signature"
  let [ty,rest] := (line.drop 7).copy.splitOn " @" | fail msg
  let [name,attrs] := rest.splitOn "() #" | fail msg
  require (["i64","void"].contains ty && validName name &&
    attrs.endsWith " {" && (attrs.dropEnd 2).copy.toNat?.isSome) msg
  return ty

private def lineStep (s : Reader) (line : String) : IO Reader := do
  if s.resultType.isEmpty || s.closed then
    if line.startsWith "define " then
      require (!s.closed) "expected a single entry"
      return {s with resultType := ← entry line}
    require (declaration line) "unsupported module item"
    return s
  if line == "}" || line.endsWith ":" then
    let mut g := s.graph
    if !s.current.label.isEmpty then
      require (s.current.last != .null) "missing terminator"
      g := {g with blocks := g.blocks.push s.current}
    if line == "}" then return {s with graph := g, closed := true}
    let label := (line.dropEnd 1).copy
    require (validName label && !g.labels.contains label) "invalid or duplicate label"
    g := {g with labels := g.labels.insert label g.blocks.size}
    return {graph := g, current := {label}, initialized := s.initialized, resultType := s.resultType}
  let (_,next) ← (readInstruction line).run s
  return next

def read (r : Runtime) (text : String) : IO Json := do
  require (text.utf8ByteSize <= 16*1024*1024) "input exceeds 16 MiB"
  require (QIR.attrValues text "qir_profiles" == ["adaptive_profile"] &&
    hasFlag text "qir_major_version" "i32 2") "expected adaptive QIR 2"
  for key in ["dynamic_qubit_management","dynamic_result_management"] do
    require (!hasFlag text key "i1 true" && !hasFlag text key "i1 1") "dynamic resources are unsupported"
  let qubits ← resource text "qubits"
  let results ← resource text "results"
  let mut s : Reader := {graph := {qubits,results}}
  let rows := (text.splitOn "\n").toArray
  for raw in rows, i in [:rows.size] do
    if raw.startsWith "; llvqm.registers " then
      require s.graph.layout.isNone "duplicate QIR register metadata"
      let layout ← ABI.parseStrict (raw.dropPrefix "; llvqm.registers ").copy
      s := {s with graph := {s.graph with layout := some layout}}
    let line := ((raw.splitOn ";").headD "").trimAscii.copy
    if line.isEmpty then continue
    try s ← lineStep s line
    catch e => fail s!"block {s.current.label}, line {i+1}: {e}"
  let raw ← try
      require s.closed "incomplete entry"
      resolve s.graph
    catch e => fail s!"block {s.current.label}, line {rows.size}: {e}"
  let ir ← r.control raw.compress false
  if (array ir "blocks").any fun b => (array b "ops").any (fun x => ["add","mul"].contains (opName x)) then
    discard <| ControlIR.plan r ir "qir" [] (Json.mkObj [])
  return ir

end LLVQM.CLI.Adaptive
