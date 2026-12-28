import Driver.QasmGate

namespace LLVQM.CLI.OpenQasm
open Lean

structure Layout where
  defs : Definitions := {}
  qs : Bank := {}
  cs : Bank := {}
  qcount : Nat := 0
  ccount : Nat := 0
  bits : Array Nat := #[]
  params : Array String := #[]
  aliases : Json := .null
  registers : Json := .null
  code : Array Node := #[]
  deriving Inhabited

private def aliasesFor (text : String) (params : Array String) : IO (Array String × Json) := do
  let some table ← metadata text "params" | return (params,.null)
  let .ok obj := table.getObj? | fail "invalid parameter metadata"
  require (obj.toList.all fun (_,x) => x.getStr?.isOk) "invalid parameter metadata"
  let names := params.map fun k => string table k k
  let expected := Json.mkObj ((Qasm.names names).toList.map fun (old,alias) => (alias,.str old))
  require (table == expected && (Std.HashSet.ofArray names).size == names.size &&
    names.all fun k => !["","pi","π"].contains k && !k.toList.any ("+*/-".toList.contains ·))
    "inconsistent parameter metadata"
  return (names,table)

def layout (text : String) (nodes : Array Node) (fromQpy := false) : IO Layout := do
  let mut defs : Definitions := {fromQpy}
  let mut qs : Bank := {}
  let mut cs : Bank := {}
  let mut nq := 0
  let mut nc := 0
  let mut names := #[]
  let mut outputs := #[]
  let mut params := #[]
  let mut code := #[]
  for s in nodes do
    let h := s.head
    if ← includeStd h then continue
    if s.kind == "gate" then
      let d ← call (h.extract 1 h.size)
      require (!defs.gates.contains d.name) "duplicate gate definition"
      let mut used := #[]
      for w in d.args ++ d.wires do
        let #[param] := w | fail invalid
        require (!used.contains param) "duplicate gate parameter"
        used := used.push (← nameOf param)
      defs := {defs with gates := defs.gates.insert d.name s}
    else if ["qubit","bit","const","input","output"].contains s.kind then
      let decl ← declaration h
      let name := decl.name
      if decl.mode == "const" && ["int","uint"].contains decl.kind then
        let k ← integer defs.constants decl.init
        defs := {defs with constants := defs.constants.insert name (.int k)}
      else if decl.kind == "qubit" || decl.kind == "bit" then
        let n ← if decl.width.isEmpty then pure 1 else integer defs.constants decl.width
        let width := n.toNat
        require (nq+nc+width <= limit) "OpenQASM total declared width limit exceeded"
        if decl.kind == "qubit" then
          require (width > 0 && decl.mode.isEmpty && decl.init.isEmpty && !qs.contains name) "invalid qubit declaration"
          qs := qs.insert name ((Array.range width).map (nq + ·))
          nq := nq + width
        else
          require (width > 0 && !cs.contains name) "invalid bit declaration"
          names := names.push name
          cs := cs.insert name ((Array.range width).map (nc + ·))
          nc := nc + width
          if !decl.mode.isEmpty then
            require (decl.mode == "output" && decl.init.isEmpty) "runtime classical inputs unsupported"
            outputs := outputs.push name
          else if !decl.init.isEmpty then
            require (get decl.init 0 == "measure") "expected a measurement initializer"
            code := code.push (Node.mk s.line (#[name,"="] ++ decl.init) #[] #[])
      else if ["angle","float"].contains decl.kind then
        require (decl.mode == "input" && decl.init.isEmpty) "expected an input angle"
        params := params.push name
      else fail s!"unsupported OpenQASM declaration {decl.kind}"
    else code := code.push s
  let registers ← metadata text "registers"
  let (_,memory,out) := Qasm.storage params
  let memory := if registers.isNone && !cs.contains out then Qasm.temporary else memory
  names := if outputs.isEmpty then names.filter (· != memory) else outputs
  let bits := names.flatMap (cs[·]!)
  let regs := registers.getD (.arr (names.map fun name =>
    Json.mkObj [("name",.str name),("width",toJson cs[name]!.size)]))
  let .ok rows := regs.getArr? | fail "inconsistent public output metadata"
  require ((rows.foldl (fun n row => n + number row "width") 0) == bits.size)
    "inconsistent public output metadata"
  let (originals,aliases) ← aliasesFor text params
  return {defs, qs, cs, qcount := nq, ccount := nc, bits, params := originals, aliases, registers := regs, code}

inductive Bit where
  | lit (value : Bool)
  | cell (index : Nat)
  deriving Inhabited

inductive Step where
  | gate (op : Json)
  | measure (wires cells : Array Nat)
  | assign (dest : Nat) (src : Bit)
  | branch (cond : Bit) (yes no : Array Step)
  deriving Inhabited

private def cell (l : Layout) (env : Env) (line : Nat) (w : Words) : IO Nat := do
  let #[k] ← refs l.cs env w | fail s!"line {line}: expected a one-bit comparison or assignment"
  return k

private def bit (l : Layout) (env : Env) (line : Nat) (w : Words) : IO Bit := do
  let e ← term w
  if let some b := bitLiteral e then return .lit b
  let .atom addr := e | fail "expected a single classical bit"
  return .cell (← cell l env line addr)

private def indices (env : Env) (h : Words) : IO (String × Array Int) := do
  let i := h.idxOf "in"
  require (i >= 3 && ["int","uint"].contains (get h 1)) "expected a bounded integer loop"
  let name ← nameOf (get h (i-1))
  let group := h.extract (i+2) (h.size-1)
  if get h (i+1) == "{" then return (name, ← (← split group).mapM (integer env))
  let parts ← split group ":"
  require (parts.size == 2 || parts.size == 3) "expected a bounded integer loop"
  let lo ← integer env parts[0]!
  let hi ← integer env parts.back!
  let byStep ← if parts.size == 3 then integer env parts[1]! else pure 1
  require (byStep != 0) "loop step must be nonzero"
  if (byStep > 0 && lo > hi) || (byStep < 0 && hi > lo) then return (name,#[])
  let count := (hi-lo).natAbs / byStep.natAbs + 1
  require (count <= limit) "OpenQASM expansion limit exceeded"
  return (name, (Array.range count).map fun n : Nat => lo + byStep * (n : Int))

partial def expand (l : Layout) (budget : Budget) (env : Env) (code : Array Node) :
    IO (Array Step) := do
  let mut result : Array Step := #[]
  for s in code do
    spend budget 1
    let h := s.head
    if s.kind == "for" then
      let (name,vals) ← indices env h
      for k in vals do
        spend budget 1
        result := result ++ (← expand l budget (env.insert name (.int k)) s.body)
    else if s.kind == "if" then
      let (w,flip) ← oneBit (← term s.condition) s.line
      let cond ← bit l env s.line w
      let yes ← expand l budget env s.body
      let no ← expand l budget env s.alt
      result := result.push (if flip then .branch cond no yes else .branch cond yes no)
    else if s.kind == "while" then fail "unsupported OpenQASM statement WhileLoop"
    else if s.kind == "reset" then
      let wires ← refs l.qs env (h.extract 1 h.size)
      spend budget wires.size
      for q in wires do result := result.push (.gate (instruction "reset" #[q]))
    else if s.kind == "barrier" then
      let mut wires := #[]
      if h.size == 1 then
        spend budget l.qcount
        wires := Array.range l.qcount
      else
        for group in ← split (h.extract 1 h.size) do
          let row ← refs l.qs env group
          spend budget row.size
          wires := wires ++ row
      result := result.push (.gate (instruction "barrier" wires))
    else if h.contains "measure" then
      let (src,dst) ← measurement h
      let wires ← refs l.qs env src
      let cells ← if dst.isEmpty then pure #[] else refs l.cs env dst
      require (cells.isEmpty || cells.size == wires.size) "measurement register size mismatch"
      result := result.push (.measure wires cells)
    else if h.contains "=" then
      let (lhs,rhs) ← assignment h
      result := result.push (.assign (← cell l env s.line lhs) (← bit l env s.line rhs))
    else
      for item in ← gates l.defs budget l.qs env h do result := result.push (.gate (item.json l.aliases))
  return result

end LLVQM.CLI.OpenQasm
