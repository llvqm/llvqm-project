import Driver.AdaptiveGraph

namespace LLVQM.CLI.Adaptive
open Lean ControlData

structure Reader where
  graph : Graph
  current : Region := {}
  initialized : Bool := false
  resultType : String := ""
  closed : Bool := false
  recorded : Array Json := #[]
  recording : Option Nat := none
  pending : Option (Nat × String) := none
  tests : Std.HashMap String (String × String) := {}
  minima : Std.HashMap String String := {}
  deriving Inhabited

abbrev ReadM := StateT Reader IO

def validName (v : String) :=
  !v.isEmpty && v.toList.all fun c => c.isAlphanum || ['_','.','$','-'].contains c

private def identifier (v : String) := v.startsWith "%" && validName (v.drop 1).copy

private def arg (x t : String) : ReadM Json := do
  require (t == "i1" || t == "i64") "unsupported operand type"
  if identifier x then
    let g := (← get).graph
    if let some v := g.values[x]? then
      require (g.types[v]? == some t) s!"inconsistent type of {x}"
      return ref v
    let v := s!"v{g.values.size}"
    modify fun s => {s with graph := {g with values := g.values.insert x v, types := g.types.insert v t}}
    return ref v
  if t == "i1" && ["0","1","true","false"].contains x then return bit (x == "1" || x == "true")
  if t == "i64" then
    if let some n := x.toNat? then return ← nat n
  fail s!"invalid {t} operand {x}"

private def define (x t : String) : ReadM String := do
  require (identifier x) "expected SSA destination"
  let dest := string (← arg x t) "ref"
  require (!(← get).graph.defined.contains dest) s!"duplicate SSA value {x}"
  modify fun s => {s with
    graph := {s.graph with defined := s.graph.defined.insert dest}
    current := {s.current with defined := s.current.defined.insert dest}}
  return dest

private def emit (v : Json) : ReadM Unit :=
  modify fun s => {s with current := {s.current with ops := s.current.ops.push v}}

private def finish (v : Json) : ReadM Unit :=
  modify fun s => {s with current := {s.current with last := v}}

private def target (s : String) : IO Json := do
  require (s.startsWith "label %" && validName (s.drop 7).copy) "invalid branch target"
  return Json.mkObj [("target",.str (s.drop 7).copy),("args",.arr #[])]

private def phi (dst raw : String) : ReadM Unit := do
  let s ← get
  require (s.current.ops.isEmpty && (!s.initialized || !s.graph.blocks.isEmpty)) "phi after instruction"
  let ty := (raw.takeWhile (· != ' ')).copy
  let dest ← define dst ty
  let mut fields := (raw.drop ty.length).trimAscii.copy
  let mut row : Incoming := {}
  let msg := "malformed phi"
  repeat
    require (fields.startsWith "[") msg
    let text := ((fields.drop 1).takeWhile (· != ']')).copy
    let [value,pred] := text.splitOn "," | fail msg
    let pred := pred.trimAscii.copy
    require (identifier pred && !row.contains (pred.drop 1).copy) msg
    row := row.insert (pred.drop 1).copy (← arg value.trimAscii.copy ty)
    let tail := (fields.drop (1+text.length)).copy
    require (tail.startsWith "]") msg
    let rest := (tail.drop 1).trimAscii.copy
    if rest.isEmpty then break
    require (rest.startsWith ",") msg
    fields := (rest.drop 1).trimAscii.copy
  modify fun st => {st with current := {st.current with phis := st.current.phis.push (dest,row)}}

private def binary (dst body : String) : ReadM Unit := do
  let fields := (body.replace "icmp eq " "eq ").replace "icmp ult " "lt "
  let [kind,t,a,rhs] := fields.splitOn " " | fail "unsupported instruction"
  require (a.endsWith "," && ["eq","lt","and","or","xor","add","mul","sub"].contains kind &&
    (kind != "eq" && kind != "lt" || body.startsWith "icmp ")) "unsupported instruction"
  let lhs := (a.dropEnd 1).copy
  require (kind == "eq" || ((t == "i1") == ["and","or","xor"].contains kind)) "unsupported arithmetic width"
  if kind == "lt" then modify fun s => {s with tests := s.tests.insert dst (lhs,rhs)}
  if kind == "sub" then
    let valid := match lhs.toNat?, rhs.toNat? with
      | some x, some y => x >= y
      | _, _ => false
    require (valid || (← get).minima[rhs]? == some lhs) "sub requires a checked unsigned minimum"
  let name ← define dst (if kind == "eq" || kind == "lt" then "i1" else t)
  emit (compute kind name #[← arg lhs t,← arg rhs t])

private def selectOp (dst body : String) : ReadM Unit := do
  let ["select","i1",test,t,a,u,rhs] := body.splitOn " " | fail "unsupported select"
  require (t == u && test.endsWith "," && a.endsWith ",") "unsupported select"
  let cond := (test.dropEnd 1).copy
  let lhs := (a.dropEnd 1).copy
  if (← get).tests[cond]? == some (lhs,rhs) then modify fun s => {s with minima := s.minima.insert dst lhs}
  let name ← define dst t
  emit (compute "select" name #[← arg cond "i1",← arg lhs t,← arg rhs t])

private def quantum (fn : String) (args : Array String) : ReadM Unit := do
  let key := ((fn.dropPrefix QIR.qisPrefix).dropSuffix "__body").copy
  let gate := match key with
    | "cnot" => "cx" | "s__adj" => "sdg" | "t__adj" => "tdg" | "mz" => "measure" | "u" => "U" | _ => key
  require (fn == QIR.qis gate) "unsupported QIS specialization"
  if gate == "measure" then
    require (args.size == 2) "invalid result handle"
    let index ← QIR.pointer args[1]!
    require (index < (← get).graph.results) "invalid result handle"
    let wire ← QIR.pointer args[0]!
    modify fun s => {s with pending := some (wire,args[1]!)}
    return
  let mut angles := #[]
  let mut wires := #[]
  for x in args do
    if x.startsWith "double " then
      require wires.isEmpty "angle follows wire in QIR call"
      angles := angles.push (exactDouble (← doubleValue (x.drop 7).copy))
    else wires := wires.push (← QIR.pointer x)
  if gate == "reset" && wires.size == 1 && angles.isEmpty then emit (op "reset" [("wire",toJson wires[0]!)])
  else if gate == s!"barrier_{wires.size}" && angles.isEmpty then emit (op "barrier" [("wires",toJson wires)])
  else emit (op "gate" [("name",.str gate),("angles",toJson angles),("wires",toJson wires)])

private def call (dst body : String) : ReadM Unit := do
  let ty :: tail := body.splitOn " @" | fail "unsupported call"
  let raw := String.intercalate " @" tail
  let fn := (raw.takeWhile (· != '(')).copy
  require (validName fn && raw.endsWith ")" && fn.length+2 <= raw.length) "malformed QIR call"
  let content := ((raw.drop (fn.length+1)).dropEnd 1).copy
  let args := if content.isEmpty then #[] else ((content.splitOn ",").map (·.trimAscii.copy)).toArray
  let s ← get
  if fn == QIR.rt ++ "read_result" then
    let some (wire,x) := s.pending | fail "unmatched result read"
    require (ty == "call i1" && args == #[x]) "unmatched result read"
    emit (op "measure" [("wire",toJson wire),("out",.str (← define dst "i1"))])
    modify fun st => {st with pending := none}
    return
  require (dst.isEmpty && ty == "call void") "unexpected call result"
  if fn == QIR.rt ++ "initialize" then
    require (args == #["ptr null"] && !s.initialized && s.graph.blocks.isEmpty && s.current.ops.isEmpty)
      "unexpected initialization"
    modify fun st => {st with initialized := true}
  else if fn == QIR.rt ++ "array_record_output" || fn == QIR.rt ++ "bool_record_output" then
    let #[a,b] := args | fail "invalid output arguments"
    require (b == "ptr null" || b.startsWith "ptr @" && validName (b.drop 5).copy) "invalid output arguments"
    if fn.endsWith "array_record_output" then
      let some n := (a.drop 4).copy.toNat? | fail "expected one array"
      require (s.recording.isNone && a.startsWith "i64 ") "expected one array"
      modify fun st => {st with recording := some n}
    else
      require (s.recording.isSome && a.startsWith "i1 ") "invalid bool output"
      let v ← arg (a.drop 3).copy "i1"
      modify fun st => {st with recorded := st.recorded.push v}
  else if fn.startsWith QIR.qisPrefix then quantum fn args
  else fail s!"unsupported call @{fn}"

def readInstruction (line : String) : ReadM Unit := do
  let s ← get
  require (!s.current.label.isEmpty && s.current.last == .null) "instruction outside block or after terminator"
  if s.pending.isSome then
    require (line.contains (" = call i1 @" ++ QIR.rt ++ "read_result(")) "measurement requires immediate read_result"
  if s.recording.isSome then
    require (line.startsWith "ret " || line.startsWith ("call void @" ++ QIR.rt ++ "bool_record_output("))
      "expected terminal output records"
  if line.startsWith "br label " then return ← finish (jump (← target (line.drop 3).copy))
  if line.startsWith "br i1 " then
    let [test,yes,no] := (line.drop 6).copy.splitOn ", " | fail "invalid conditional branch"
    return ← finish (branch (← arg test "i1") (← target yes) (← target no))
  if ["ret i64 0","ret i64 1","ret void"].contains line then
    require (line.startsWith ("ret " ++ s.resultType) && s.recording.all (· == s.recorded.size))
      "inconsistent return or output count"
    if line == "ret i64 1" then
      require s.recording.isNone "recorded output on failure"
      return ← finish (op "fail" [("message",.str "QIR entry returned 1")])
    require (s.graph.width.all (· == s.recorded.size)) "inconsistent result widths"
    modify fun st => {st with graph := {st.graph with width := some st.recorded.size}}
    return ← finish (done s.recorded)
  let (dst,body) := match line.splitOn " = " with
    | [x,rest] => (x,rest)
    | _ => ("",line)
  if body.startsWith "call " then return ← call dst body
  require (identifier dst) s!"unsupported instruction {line.take 90}"
  if body.startsWith "phi " then return ← phi dst (body.drop 4).copy
  if body.startsWith "select " then return ← selectOp dst body
  binary dst body

end LLVQM.CLI.Adaptive
