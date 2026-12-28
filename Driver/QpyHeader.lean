import Driver.Qpy

namespace LLVQM.CLI.Qpy
open Lean

structure Register where
  name : String
  cells : Array Nat
  deriving Inhabited

structure Header where
  n : Nat
  m : Nat
  count : Nat
  phase : Float
  metadata : Json
  regs : Array Register := #[]
  variables : Nat
  deriving Inhabited

structure Variable where
  name : String
  bits : Nat
  deriving Inhabited

structure Scope where
  wires : Array String := #[]
  cells : Array String := #[]
  vars : Array Variable := #[]
  bindings : Std.HashMap Nat Variable := {}
  regs : Array Register := #[]
  control : Bool := false
  deriving Inhabited

private def readRegisters (c : Cursor) (n m count : Nat) : IO (Array Register) := do
  let mut registers := #[]
  let mut taken : Std.HashSet Nat := {}
  let mut names : Std.HashSet String := {}
  for _ in [:count] do
    let kind ← c.tag
    require (['q','c','a'].contains kind) "invalid QPY register"
    discard <| c.num 1
    let len ← c.num 4
    let size ← c.num 2
    let attached ← if c.ver < 4 then pure true else do pure ((← c.num 1) == 1)
    let mode ← if c.ver < 18 then pure 0 else c.num 1
    require (mode <= 1 && len <= OpenQasm.limit) "invalid QPY register size or attachment"
    let name ← c.str size
    let mut cells := #[]
    if mode == 1 then
      let start ← c.num 4
      require (start+len <= (if kind == 'c' then m else n)) "invalid QPY register range"
      cells := (Array.range len).map (start+·)
    else
      for _ in [:len] do
        cells := cells.push (← c.num (if c.ver >= 18 || c.ver < 4 then 4 else 8))
    if kind != 'c' || !attached then continue
    require (!names.contains name) "duplicate QPY classical register"
    names := names.insert name
    for i in cells do
      require (i < m && !taken.contains i) "overlapping classical registers"
      taken := taken.insert i
    registers := registers.push ({name,cells} : Register)
  return registers

def Cursor.header (c : Cursor) : IO Header := do
  let nameLength ← c.num 2
  let mut phase := 0.0
  let mut len := 0
  if c.ver < 2 then phase ← c.float
  else
    require ((← c.tag) == 'f') "expected one bound QPY circuit"
    len ← c.num 2
    require (len == 8) "invalid QPY global phase"
  let n ← c.num 4
  let m ← c.num 4
  require (n+m <= OpenQasm.limit) "QPY circuit width limit exceeded"
  let jsonSize ← c.num 8
  let numRegs ← c.num 4
  let count ← c.num 8
  let variables ← if c.ver >= 12 then c.num 4 else pure 0
  require (variables <= 65536 && numRegs <= 100000 && count <= 1000000) "QPY circuit size limit exceeded"
  discard <| c.str nameLength
  if len > 0 then phase ← c.float
  let metadata ← if jsonSize == 0 then pure (Json.mkObj []) else do ABI.parseStrict (← c.str jsonSize)
  require (metadata.getObj?.isOk || metadata == .null) "invalid QPY metadata"
  let regs ← readRegisters c n m numRegs
  return {n,m,phase,count,variables,metadata,regs}

def Cursor.variables (c : Cursor) (h : Header) (s : Scope) (nested : Bool) : IO (Scope × Array String) := do
  let mut vars := #[]
  let mut bindings := s.bindings
  let mut lines := #[]
  for i in [:h.variables] do
    let uuid ← c.num 16
    let kind ← c.tag
    let size ← c.num 2
    let width ← c.width
    let original ← c.str size
    require s.control "QPY classical variables require --from qpy-ir2"
    let ty := if width == 0 then "bool" else s!"uint[{width}]"
    if nested then
      let some value := s.bindings[uuid]? | fail "unknown QPY variable capture"
      require (kind == 'C' && width == value.bits) "invalid QPY variable capture"
      vars := vars.push value
    else
      require (!bindings.contains uuid && (kind == 'I' || kind == 'L')) "invalid QPY variable declaration"
      let name := s!"var_{i}"
      let value : Variable := {name, bits := width}
      vars := vars.push value
      bindings := bindings.insert uuid value
      let text := s!"{ty} {name};"
      if kind == 'I' then
        let alias := string (field h.metadata "llvqm_inputs") original original
        lines := lines.push ("input " ++ text ++ " // " ++ (Json.str alias).compress)
      else lines := lines.push text
  if c.ver >= 15 then require ((← c.num 4) == 0) "QPY annotations unsupported"
  if c.ver >= 18 then require ((← c.num 2) == 0) "expected one bound QPY circuit"
  require ((← c.num 8) == 0) "unsupported custom QPY instruction"
  return ({s with vars,bindings,regs := h.regs}, lines)

def Cursor.trailer (c : Cursor) : IO Unit := do
  if c.ver >= 5 && c.ver < 18 then require ((← c.num 2) == 0) "unsupported QPY calibrations"
  if c.ver >= 8 then
    require ((← c.num 1) == 0) "unsupported physical QPY layout"
    discard <| c.reserve (if c.ver >= 10 then 20 else 16)
  c.done

def root (h : Header) (control : Bool) : IO (Scope × Array String × Option Json) := do
  let mut lines := #["OPENQASM 3.0;", "include \"stdgates.inc\";"]
  if h.n > 0 then lines := lines.push s!"qubit[{h.n}] q;"
  let wires := (Array.range h.n).map fun i => s!"q[{i}]"
  let memory := (h.regs.find? (·.name == Qasm.temporary)).map (·.cells) |>.getD #[]
  let privateBits := Std.HashSet.ofArray memory
  let width := h.m - memory.size
  if !memory.isEmpty then lines := lines.push s!"bit[{memory.size}] {Qasm.temporary};"
  if width != 0 then lines := lines.push s!"bit[{width}] {Qasm.output};"
  let mut cells := #[]
  let mut temp := 0
  let mut out := 0
  for i in [:h.m] do
    if privateBits.contains i then
      cells := cells.push s!"{Qasm.temporary}[{temp}]"
      temp := temp+1
    else
      cells := cells.push s!"{Qasm.output}[{out}]"
      out := out+1
  let mut regs := (h.metadata.getObjVal? "llvqm_registers").toOption.filter (· != .null)
  if control && regs.isNone then
    regs := some (.arr ((h.regs.filter (·.name != Qasm.temporary)).map fun r =>
      Json.mkObj [("name",.str r.name),("width",toJson r.cells.size)]))
  if let some layout := regs then
    let .ok rows := layout.getArr? | fail "invalid QPY output layout"
    require (rows.foldl (fun n row => n + number row "width") 0 == width) "stale QPY output layout"
    lines := lines.push ("// llvqm.registers " ++ layout.compress)
  return ({wires,cells,control},lines,regs)

end LLVQM.CLI.Qpy
