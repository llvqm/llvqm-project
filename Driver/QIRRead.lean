import Driver.QIR

/-! Parse a single QIR 2 entry as data. Resolve result addresses at the
read site, before later writes can change their meaning. Explicit work
lists handle long feedback chains without recursive graph traversal. -/
namespace LLVQM.CLI.QIR
open Lean

private structure Line where
  text : String
  n : Nat
  deriving Inhabited

private structure Module where
  qubits : Nat
  results : Nat
  base : Bool
  registers : Option Json
  entry : String
  table : Std.HashMap String (Array Line)
  incoming : Std.HashMap String Nat
  source : Array String
  file : String
  deriving Inhabited

private def word (c : Char) := c.isAlphanum || c == '_' || c == '.'

def attrValues (text name : String) : List String :=
  ((text.splitOn ("\"" ++ name ++ "\"=\"")).drop 1).filterMap fun tail =>
    if tail.contains '"' then some (tail.takeWhile (· != '"')).copy else none

private def resource (text name : String) : IO Nat := do
  let some n := (attrValues text ("required_num_" ++ name)).findSome? String.toNat?
    | fail ("missing QIR resource count: " ++ name)
  return n

private def labels (text : String) :=
  ((text.splitOn "label %").drop 1).map fun label => (label.takeWhile word).copy

private def header (line : String) : Bool := Id.run do
  let [ty, rest] := line.splitOn " @" | return false
  let [name, attrs] := rest.splitOn "() #" | return false
  return ["define i64", "define void"].contains ty && !name.isEmpty && name.toList.all word &&
    attrs.endsWith " {" && (attrs.dropEnd 2).copy.toNat?.isSome

private def readModule (text file : String) : IO Module := do
  let qubits ← resource text "qubits"
  let results ← resource text "results"
  let [profile] := attrValues text "qir_profiles" | fail "unsupported QIR profile"
  require (["base_profile","adaptive_profile"].contains profile) "unsupported QIR profile"
  let tags := (text.splitOn "!\"qir_major_version\", i32 2").drop 1
  require (tags.any fun s => s.isEmpty || !word s.toSlice.front) "expected QIR 2"
  let source := (text.splitOn "\n").toArray
  let mut heads := #[]
  let mut registers := none
  for line in source, i in [:source.size] do
    let raw := line.trimAsciiStart
    if raw.startsWith "define " || raw.startsWith "define\t" then heads := heads.push i
    if line.startsWith "; llvqm.registers " && registers.isNone then
      registers := some (← ABI.parseStrict (line.dropPrefix "; llvqm.registers ").copy)
  let #[start] := heads | fail "expected one QIR entry"
  require (header source[start]!.trimAsciiEnd.copy) "unsupported QIR entry signature"
  let mut table : Std.HashMap String (Array Line) := {}
  let mut names := #[]
  let mut incoming : Std.HashMap String Nat := {}
  let mut chunk := #[]
  let mut done := false
  for i in [start+1:source.size] do
    let line := ((source[i]!.splitOn ";").headD "").trimAscii.copy
    if line.isEmpty then continue
    if line == "}" then
      done := true
      break
    if line.endsWith ":" then
      if let some previous := names.back? then table := table.insert previous chunk
      let key := (line.dropEnd 1).copy
      require (!key.isEmpty && !table.contains key) "duplicate QIR label"
      names := names.push key
      chunk := #[]
      continue
    require (!names.isEmpty) "expected QIR label"
    chunk := chunk.push {text := line, n := i+1}
    for target in labels line do incoming := incoming.insert target ((incoming[target]?.getD 0)+1)
  require done "unterminated QIR entry"
  let some entry := names[0]? | fail "empty QIR"
  table := table.insert names.back! chunk
  for label in names do
    if let some line := table[label]!.back? then
      for name in labels line.text do
        if table.contains name then continue
        let unused := names.filter fun k => k != entry && !incoming.contains k
        let hint := if unused.size == 1 then ". Check the unreferenced block %" ++ unused[0]! else ""
        fail s!"{file}:{line.n}: missing QIR label %{name}{hint}"
  return {qubits, results, base := profile == "base_profile", registers, entry, table, incoming, source, file}

def pointer (arg : String) : IO Nat := do
  if arg == "ptr null" then return 0
  if arg.startsWith "ptr inttoptr (i64 " && arg.endsWith " to ptr)" then
    let value := (arg.dropPrefix "ptr inttoptr (i64 ").dropSuffix " to ptr)"
    if let some n := value.copy.toNat? then return n
  fail s!"expected constant QIR pointer: {arg}"

private structure Region where
  ops : Array Json := #[]
  output : Array Int := #[]
  reads : Std.HashMap String Nat := {}
  declared : Option Nat := none
  test : Int := -1
  children : Array String := #[]
  line : Nat := 0
  deriving Inhabited

private def capture (ops : Array Json) (address : Nat) := ops.push (Json.mkObj [("_read", toJson address)])

private def readCall (m : Module) (b : Region) (line : Line) : IO Region := do
  let unsupported := "unsupported QIR instruction: " ++ line.text
  let (dest, call) := match line.text.splitOn " = " with
    | [dst, body] => (dst, body)
    | _ => ("", line.text)
  let ty :: restParts := call.splitOn " @" | fail unsupported
  let raw := String.intercalate " @" restParts
  require (["call void", "call i1"].contains ty &&
    (dest.isEmpty || (dest.startsWith "%" && dest.length > 1 && (dest.drop 1).copy.toList.all word))) unsupported
  let name := (raw.takeWhile (· != '(')).copy
  let rest := (raw.drop name.length).copy
  let argsText ← match rest.splitOn " #" with
    | [args] => pure args
    | [args, attr] => do require attr.toNat?.isSome unsupported; pure args
    | _ => fail unsupported
  require (argsText.startsWith "(" && argsText.endsWith ")") unsupported
  let args := (((argsText.drop 1).dropEnd 1).copy.splitOn ",").filterMap fun a =>
    if a.isEmpty then none else some a.trimAscii.copy
  let args := args.toArray
  let read := name == rt ++ "read_result"
  require (read == (ty == "call i1" && !dest.isEmpty)) "invalid QIR return signature"
  require (read || (dest.isEmpty && ty == "call void")) "unexpected QIR call result"
  if name.startsWith rt then
    let key := (name.dropPrefix rt).copy
    let arity := if read || key == "initialize" then 1 else 2
    require (args.size == arity && (arity == 1 || args[1]!.startsWith "ptr ")) "invalid QIR runtime arguments"
    match key with
    | "initialize" =>
      require (args[0]! == "ptr null") "unexpected initialization argument"
      return b
    | "read_result" =>
      let address ← pointer args[0]!
      require (!b.reads.contains dest && address < m.results && !m.base) "invalid QIR result read"
      return {b with ops := capture b.ops address, reads := b.reads.insert dest b.ops.size}
    | "array_record_output" =>
      let some n := (args[0]!.dropPrefix "i64 ").copy.toNat? | fail "invalid QIR output array"
      require (b.declared.isNone && args[0]!.startsWith "i64 ") "invalid QIR output array"
      return {b with declared := some n}
    | "result_record_output" =>
      let address ← pointer args[0]!
      require (address < m.results) "output exceeds QIR allocation"
      return {b with ops := capture b.ops address, output := b.output.push (Int.ofNat b.ops.size)}
    | "bool_record_output" =>
      require (["i1 0", "i1 1", "i1 false", "i1 true"].contains args[0]!) "expected constant bool output"
      return {b with output := b.output.push (if ["i1 1","i1 true"].contains args[0]! then -2 else -1)}
    | _ => fail s!"unsupported QIR call: {name}"
  require (name.startsWith qisPrefix) s!"unsupported QIR call: {name}"
  require (name.endsWith "__body" || name.endsWith "__adj") "unsupported QIR gate specialization"
  let key := ((name.dropPrefix qisPrefix).dropSuffix "__body").copy
  let key := match key with
    | "cnot" => "cx" | "s__adj" => "sdg" | "t__adj" => "tdg" | "mz" => "measure" | "u" => "U"
    | _ => if key.startsWith "barrier_" then "barrier" else key
  let mut angles := #[]
  let mut wires := #[]
  for arg in args do
    if arg.startsWith "double " then
      require wires.isEmpty "angle follows wire in QIR call"
      angles := angles.push (exactDouble (← doubleValue (arg.drop 7).copy))
    else wires := wires.push (← pointer arg)
  let mut slot := 0
  if key == "measure" then
    require (wires.size == 2) "invalid QIR measurement signature"
    slot := wires.back!
    wires := wires.pop
    require (slot < m.results) "result exceeds QIR allocation"
  if key == "barrier" then require (name == qis s!"barrier_{wires.size}") "invalid QIR barrier signature"
  let op := (instruction key wires angles slot).setObjVal! "_line" (toJson line.n)
  return {b with ops := b.ops.push op}

private def readRegion (m : Module) (start : String) : IO (Region × Array String) := do
  let mut label := start
  let mut b : Region := {}
  let mut chain := #[]
  let mut seen : Std.HashSet String := {}
  repeat
    let some chunk := m.table[label]? | fail s!"missing or cyclic QIR label {label}"
    require (!seen.contains label) s!"missing or cyclic QIR label {label}"
    seen := seen.insert label
    chain := chain.push label
    let some last := chunk.back? | fail "empty QIR block"
    for line in chunk.pop do b ← readCall m b line
    let term := last.text
    b := {b with line := last.n}
    if term.startsWith "br label %" then
      let target := (term.drop 10).copy
      let dest := (m.table[target]?.getD #[]).map Line.text
      if (m.incoming[target]?.getD 0) > 1 && dest != #["ret i64 0"] && dest != #["ret void"] then
        b := {b with test := -2, children := #[target, target]}
        break
      label := target
      continue
    if term.startsWith "br i1 %" then
      let [name, yes, no] := (term.drop 6).copy.splitOn ", label %" | fail s!"unexpected QIR terminator: {term}"
      let some pos := b.reads[name]? | fail "expected measured branch condition"
      require b.output.isEmpty "expected measured branch condition"
      b := {b with test := Int.ofNat pos, children := #[yes, no]}
    else require (["ret i64 0", "ret void"].contains term) s!"unexpected QIR terminator: {term}"
    break
  require (b.declared.all (· == b.output.size)) "QIR output count mismatch"
  return (b, chain)

private def graph (m : Module) : IO (Std.HashMap String Region × Bool) := do
  let mut regions : Std.HashMap String Region := {}
  let mut active : Std.HashSet String := {}
  let mut reachable : Std.HashSet String := {}
  let mut writes : Std.HashSet Nat := {}
  let mut reused := false
  let mut todo := #[(m.entry, false)]
  while !todo.isEmpty do
    let (key, exit) := todo.back!
    todo := todo.pop
    if exit then
      active := active.erase key
      continue
    require (!active.contains key) s!"missing or cyclic QIR label {key}"
    if regions.contains key then continue
    let (b, labels) ← readRegion m key
    active := active.insert key
    for label in labels do reachable := reachable.insert label
    for op in b.ops do
      if string op "name" == "measure" then
        let slot := number op "slot"
        reused := reused || writes.contains slot
        writes := writes.insert slot
    regions := regions.insert key b
    todo := todo.push (key,true)
    for child in b.children.reverse do todo := todo.push (child,false)
  require (reachable.size == m.table.size) "unreachable QIR block"
  return (regions, reused)

private abbrev Visible := Std.TreeMap Nat Nat
private abbrev Key := String × List (Nat × Nat)

private inductive Visit where
  | enter (label : String) (visible : Visible)
  | leave (key : Key) (node : Json) (branch : Bool)
  deriving Inhabited

/-- A second write needs an independent slot. Memoize shared suffixes by
their incoming values only when an address actually has multiple writes. -/
private def resolve (m : Module) (regions : Std.HashMap String Region) (reuse : Bool)
    (budget : Nat) : IO (Array Json) := do
  let mut blocks := #[]
  let mut memo : Std.HashMap Key Nat := {}
  let mut todo := #[Visit.enter m.entry {}]
  let mut built : Array Nat := #[]
  let mut next := 0
  let mut remaining := 100000
  let mut room := budget
  while !todo.isEmpty do
    let task := todo.back!
    todo := todo.pop
    match task with
    | .leave key node branch =>
      let mut b := node
      if branch then
        b := updateFields b [("one", toJson built[built.size-2]!), ("zero", toJson built.back!)]
        built := built.pop.pop
      memo := memo.insert key blocks.size
      built := built.push blocks.size
      blocks := blocks.push b
    | .enter label visible =>
      -- A memo lookup creates an address snapshot even on a cache hit.
      if reuse then
        require (visible.size <= room) "QIR expansion limit exceeded"
        room := room - visible.size
      let key := (label, if reuse then visible.toList else [])
      if let some id := memo[key]? then
        built := built.push id
        continue
      let b := regions[label]!
      let size := 1 + b.ops.size + b.output.size
      require (size <= remaining) "QIR expansion limit exceeded"
      remaining := remaining-size
      let mut values := visible
      let mut captured : Std.HashMap Nat Int := {}
      let mut ops := #[]
      for op in b.ops, j in [:b.ops.size] do
        if let .ok address := op.getObjValAs? Nat "_read" then
          let some slot := values.get? address | fail s!"read of uninitialized QIR result {address}"
          captured := captured.insert j (Int.ofNat slot)
          continue
        let charge := (strings op "angles").foldl (fun n s => n+s.length) (1+(array op "wires").size)
        require (charge <= room) "QIR expansion limit exceeded"
        room := room-charge
        let mut saved := op
        if string op "name" == "measure" then
          let address := number op "slot"
          let slot := if reuse then next else address
          values := values.insert address slot
          if reuse then
            saved := op.setObjVal! "slot" (toJson slot)
            next := next+1
        ops := ops.push saved
      let value := fun (i : Int) => if i < 0 then i else captured[i.toNat]!
      let bits := if b.test == -1 then b.output.map value else #[]
      let node := (circuitBlock ops bits (value b.test)).setObjVal! "_line" (toJson b.line)
      todo := todo.push (.leave key node (!b.children.isEmpty))
      for child in b.children.reverse do todo := todo.push (.enter child values)
  return blocks

def readIR (text : String) (file := "<QIR>") (locations := false) : IO (Json × Array Json) := do
  let m ← readModule text file
  let (regions, reuse) ← graph m
  let rows ← resolve m regions reuse (4000000 + 2*text.length)
  require (!rows.isEmpty) "empty QIR"
  let mut sites := #[]
  let mut blocks := #[]
  for b in rows, i in [:rows.size] do
    let ops := array b "ops"
    if locations then
      for op in ops.push b, j in [:ops.size+1] do
        let n := number op "_line"
        let line := m.source[n-1]!
        let col := line.length - line.trimAsciiStart.copy.length + 1
        sites := sites.push (Json.mkObj [("block", toJson i), ("instruction", toJson j), ("line", toJson n),
          ("column", toJson col), ("file", .str file), ("text", .str line)])
    blocks := blocks.push ((without b "_line").setObjVal! "ops" (.arr (ops.map (without · "_line"))))
  let mut ir := circuitFlow m.qubits blocks (array blocks[0]! "output").size
  if let some regs := m.registers then ir := ir.setObjVal! "registers" regs
  if m.base then
    require (blocks.size == 1 && (array blocks[0]! "output").all (·.getNat?.isOk)) "invalid Base Profile control flow"
    require (isBase ir) "non-terminal measurement or reset in Base Profile"
  return (ir, sites)

/-- Intern instruction and immediate successor identities. Jump boundaries
are immaterial. Sharing the same table allows linear structural comparison. -/
private def structureId (ir : Json) (table : IO.Ref (Std.HashMap String Nat)) : IO Nat := do
  let intern := fun key => do
    let ids ← table.get
    if let some id := ids[key]? then return id
    let id := ids.size
    table.set (ids.insert key id)
    return id
  let mut ids : Array Nat := #[]
  for b in array ir "blocks" do
    let test := (field b "test").compress
    let mut node ← match test with
      | "-2" => pure ids[number b "one"]!
      | "-1" => intern ("return:" ++ (field b "output").compress)
      | _ => intern s!"br:{test}:{ids[number b "one"]!}:{ids[number b "zero"]!}"
    for op in (array b "ops").reverse do
      let values ← (strings op "angles").mapM fun s => do
        let x ← doubleValue s
        pure (if x == 0 then 0 else x.toBits.toNat)
      let key := Json.arr #[field op "name", field op "wires", field op "slot", toJson values, toJson node]
      node ← intern key.compress
    ids := ids.push node
  return ids.back!

def verifyGenerated (ir : Json) (text : String) : IO Unit := do
  let (actual, _) ← readIR text
  let ids ← IO.mkRef {}
  require (field actual "qubits" == field ir "qubits" && field actual "registers" == field ir "registers" &&
           (← structureId actual ids) == (← structureId ir ids)) "QIR check failed"

def renderPart (ir : Json) (index count : Nat) : IO String := do
  require (index+1 == count || outputWidth ir == 0) "only the last QIR module may return bits"
  let text ← render ir s!"llvqm_part_{index}" (index == 0) (index+1 == count)
  verifyGenerated ir text
  return text

end LLVQM.CLI.QIR
