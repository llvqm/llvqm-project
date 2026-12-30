import LLVQM.Control.Export

/-! Specialize finite control directly to the device backends' native block
schedule. The schedule contains no host operations or runtime integer
arithmetic. Measurement values stay symbolic, including on unsampled arms.
Keep the original angles for the exact native templates. -/
namespace LLVQM.Control.Device
open Lean (Json toJson)

/-- Successors first. Check the entire source graph before substituting
inputs or removing statically known branches. -/
private def order (p : Program) : Result (Array Block) := do
  let index := p.blocks.foldl (fun m b => m.insert b.id b) ({} : Std.HashMap Nat Block)
  let mut pending := [(p.entry, p.entry, false)]
  let mut seen : Std.HashSet Nat := {}
  let mut done : Std.HashSet Nat := {}
  let mut sorted := #[]
  for _ in [:3*p.blocks.size + 1] do
    let (id, parent, finish) :: rest := pending | break
    pending := rest
    if done.contains id then continue
    let some b := index[id]? | throw "missing control block"
    if finish then
      done := done.insert id
      sorted := sorted.push b
    else
      if seen.contains id then
        let some prev := index[parent]? | throw "missing predecessor"
        throw s!"block {parent}, instruction {prev.ops.length}: cycle on edge to block {id}. Device output requires acyclic control"
      seen := seen.insert id
      pending := (id, parent, true) :: pending
      for edge in b.term.edges do pending := (edge.target, id, false) :: pending
  unless sorted.size == p.blocks.size do throw "incomplete control schedule"
  for b in p.blocks do
    if let .fail msg := b.term then
      throw s!"block {b.id}, instruction {b.ops.length}: device output cannot encode fail ({msg})"
  return sorted

/- Ordered decision diagrams. A leaf is a checked value, a fork reads one
measurement slot. Children use strictly smaller slot numbers. Interning
and memoization preserve sharing without enumerating measurement paths. -/
private inductive Node where
  | bool (b : Bool)
  | nat (n : Nat)
  | fork (slot yes no : Nat)
  deriving BEq, Hashable

private structure Table where
  nodes : Array Node := #[.bool false, .bool true]
  ids : Std.HashMap Node Nat := Std.HashMap.ofList [(.bool false, 0), (.bool true, 1)]
  cache : Std.HashMap (String × List Nat) Nat := {}
  budget : Nat := 8000000

private abbrev Compute := StateT Table Result

private def charge (n : Nat) : Compute Unit := do
  let left := (← get).budget
  if n > left then throw "device decision work limit exceeded"
  modify fun t => {t with budget := left - n}

private def readNode (id : Nat) : Compute Node := do
  let some n := (← get).nodes[id]? | throw "unknown decision node"
  return n

private def intern (n : Node) : Compute Nat := do
  if let some id := (← get).ids[n]? then return id
  let id := (← get).nodes.size
  if id ≥ 200000 then throw "device decision graph limit exceeded"
  modify fun t => {t with nodes := t.nodes.push n, ids := t.ids.insert n id}
  return id

private def literal : Value → Compute Nat
  | .bool b => pure (if b then 1 else 0)
  | .nat n => intern (.nat n)

private def fork (slot yes no : Nat) : Compute Nat :=
  if yes == no then pure yes else intern (.fork slot yes no)

private def split (ids : List Nat) (slot : Nat) (bit : Bool) : Compute (List Nat) :=
  ids.mapM fun id => do
    if let .fork q y n ← readNode id then
      if q == slot then return if bit then y else n
    return id

private def value (id : Nat) : Compute Value := do
  match ← readNode id with
  | .bool b => return .bool b
  | .nat n => return .nat n
  | .fork .. => throw "expected a constant"

private def applyOp (op : Prim) (key : String) (args : List Nat) : Nat → Compute Nat
  | 0 => throw "device decision depth limit exceeded"
  | fuel+1 => do
    charge 1
    if let some id := (← get).cache[(key, args)]? then return id
    let mut top := 0
    for id in args do
      if let .fork q .. ← readNode id then top := max top (q+1)
    if top == 0 then
      let values ← args.mapM value
      return ← literal (← liftM (op.eval values))
    let q := top-1
    let yes ← applyOp op key (← split args q true) fuel
    let no ← applyOp op key (← split args q false) fuel
    let result ← fork q yes no
    modify fun t => {t with cache := t.cache.insert (key, args) result}
    return result

private def compute (op : Prim) (args : List Nat) : Compute Nat := do
  match op, args with
  | .and, [1, x] | .and, [x, 1] | .or, [0, x] | .or, [x, 0] => return x
  | .and, [0, _] | .and, [_, 0] => return 0
  | .or, [1, _] | .or, [_, 1] => return 1
  | .select, [1, x, _] | .select, [0, _, x] => return x
  | .select, [_, x, y] => if x == y then return x
  | _, _ => pure ()
  return ← applyOp op (toJson op).compress args 256

private abbrev Env := Std.HashMap String Nat

private def read (env : Env) : Operand → Compute Nat
  | .bool b => literal (.bool b)
  | .nat n => literal (.nat n)
  | .ref name => do
    let some id := env[name]? | throw s!"unknown local '{name}'"
    return id

private structure Incoming where
  tickets : List Nat
  args : List Nat
  guard : Nat
  scope : Slots

/-- A common continuation can only read slots defined on every incoming
edge. Arm-local measurement results require distinct continuations. -/
private def defined (args : List Nat) (scope : Slots) : Compute Bool := do
  let mut todo := args
  let mut seen : Std.HashSet Nat := {}
  for _ in [:args.length + 2*(← get).nodes.size] do
    let id :: rest := todo | break
    todo := rest
    if seen.contains id then continue
    charge 1
    seen := seen.insert id
    if let .fork slot yes no ← readNode id then
      unless scope.contains slot do return false
      todo := yes :: no :: todo
  return todo.isEmpty

private def join (incoming : List Incoming) : Compute (List Incoming) := do
  let first :: more := incoming | return []
  if more.isEmpty then return incoming
  let mut x := first
  for y in more do
    charge (x.scope.size + x.args.length)
    let scope := x.scope.filter (y.scope.contains ·)
    let args ← (x.args.zip y.args).mapM fun (a, b) => compute .select [y.guard, b, a]
    let pred ← compute .or [y.guard, x.guard]
    x := ⟨y.tickets ++ x.tickets, args, pred, scope⟩
  if ← defined x.args x.scope then return [x]
  return incoming

private inductive Exit where
  | jump (ticket : Nat)
  | branch (test yes no : Nat)
  | output (bits : List Nat)

private structure Part where
  label : Nat
  tickets : List Nat
  ops : List Op
  sites : Array Nat
  exit : Exit

private structure Work where
  incoming : Std.HashMap Nat (List Incoming)
  ticket : Nat := 1
  slots : Nat := 0
  parts : Array Part := #[]

private def forward (w : Work) (env : Env) (scope : Slots) (guard : Nat) (e : Edge) :
    Compute Work := do
  charge (1 + e.args.length)
  let entry : Incoming := ⟨[w.ticket], ← e.args.mapM (read env), guard, scope⟩
  return {w with ticket := w.ticket+1
                 incoming := w.incoming.insert e.target (entry :: w.incoming.getD e.target [])}

private def step (w : Work) (b : Block) (x : Incoming) : Compute Work := do
  charge (b.params.length + b.ops.length + 1)
  let mut env : Env := {}
  for param in b.params, arg in x.args do env := env.insert param.name arg
  let mut scope := x.scope
  let mut slots := w.slots
  let mut ops := #[]
  let mut sites := #[]
  for op in b.ops, j in [:b.ops.length] do
    match op with
    | .compute name prim args =>
      env := env.insert name (← compute prim (← args.mapM (read env)))
      continue
    | .gate g qs args => ops := ops.push (Op.mk g.name qs args 0)
    | .measure name q =>
      env := env.insert name (← fork slots 1 0)
      scope := scope.insert slots
      ops := ops.push (Op.mk "measure" [q] [] slots)
      slots := slots + 1
    | .reset q => ops := ops.push (Op.mk "reset" [q] [] 0)
    | .barrier qs => ops := ops.push (Op.mk "barrier" qs [] 0)
    sites := sites.push j
  let w := {w with slots}
  let (next, term) ← match b.term with
    | .jump edge => do
      pure (← forward w env scope x.guard edge, Exit.jump w.ticket)
    | .br cond yes no => do
      let c ← read env cond
      if c == 1 || c == 0 then
        pure (← forward w env scope x.guard (if c == 1 then yes else no), Exit.jump w.ticket)
      else
        let y ← forward w env scope (← compute .and [x.guard, c]) yes
        let n ← forward y env scope (← compute .and [x.guard, ← compute .not [c]]) no
        pure (n, Exit.branch c w.ticket y.ticket)
    | .ret bits => do
      charge bits.length
      pure (w, Exit.output (← bits.mapM (read env)))
    | .fail _ => throw "unexpected failure exit"
  let part : Part := ⟨b.id, x.tickets, ops.toList, sites.push b.ops.length, term⟩
  return {next with parts := next.parts.push part}

private def maxBlocks := 100000
private def maxScheduleCost := 2000000

/-- Each incoming vector that cannot be joined creates another native
    block. Reserve its terminator and operations before building the part.
    Classical operations are evaluated here and never enter the schedule. -/
private def partCost (b : Block) : Nat := Id.run do
  let mut cost := 1
  for op in b.ops do
    match op with
    | .compute .. => continue
    | .gate _ qs angles =>
      cost := angles.foldl (fun n a => n + a.length) (cost + 1 + qs.length)
    | .measure .. | .reset _ => cost := cost + 2
    | .barrier qs => cost := cost + 1 + qs.length
  return cost

private def collect (p : Program) (sorted : Array Block) (inputs : Env) (budget : Nat) :
    Compute (Array Part × Nat) := do
  let mut remaining := min budget maxScheduleCost
  let args ← p.inputs.mapM fun param => read inputs (.ref param.name)
  let start : Incoming := ⟨[0], args, 1, {}⟩
  let mut work : Work := {incoming := ({} : Std.HashMap Nat _).insert p.entry [start]}
  for b in sorted.reverse do
    let incoming := work.incoming.getD b.id []
    work := {work with incoming := work.incoming.erase b.id}
    let cost := partCost b
    for x in ← join incoming do
      if work.parts.size ≥ maxBlocks || cost > remaining then throw "native schedule limit exceeded"
      remaining := remaining - cost
      work ← step work b x
  return (work.parts, remaining)

/- Commit a successor-first schedule. Each edge ticket belongs to exactly
one incoming value vector. Terminal aliases keep their original order. -/
private structure Schedule where
  blocks : Array LLVQM.Block := #[]
  labels : Array Nat := #[]
  sites : Array (Array Nat) := #[]
  targets : Std.HashMap Nat Nat := {}
  branches : Std.HashMap Nat Nat := {}
  outputs : Std.HashMap (List Nat) Nat := {}
  budget : Nat

private abbrev Write := StateT Schedule Result

private def append (p : Part) (b : LLVQM.Block) (root : Bool) : Write Nat := do
  let s ← get
  let id := s.blocks.size
  -- Collection already paid for the root. Charge additional decision
  -- blocks and all output references against the same remaining budget.
  let cost := b.output.length + (if root then 0 else 1)
  if id ≥ maxBlocks || cost > s.budget then throw "native schedule limit exceeded"
  let ops := if root then p.ops else []
  let sites := if root then p.sites else #[p.sites.back!]
  set {s with blocks := s.blocks.push {b with ops}, labels := s.labels.push p.label,
              sites := s.sites.push sites, budget := s.budget - cost}
  return id

private def target (ticket : Nat) : Write Nat := do
  let some i := (← get).targets[ticket]? | throw "missing continuation"
  return i

private def condition (t : Table) (p : Part) (one other test : Nat) (root : Bool) :
    Nat → Write Nat
  | 0 => throw "device decision depth limit exceeded"
  | fuel+1 => do
    if let some i := (← get).branches[test]? then return i
    let some n := t.nodes[test]? | throw "unknown branch condition"
    match n with
    | .nat _ => throw "expected a Boolean condition"
    | .bool b => return if b then one else other
    | .fork slot y n =>
      let yes ← condition t p one other y false fuel
      let no ← condition t p one other n false fuel
      let id ← append p {test := slot, one := yes, zero := no} root
      modify fun s => {s with branches := s.branches.insert test id}
      return id

private def output (t : Table) (p : Part) (bits : List Nat) (root : Bool) : Nat → Write Nat
  | 0 => throw "device decision depth limit exceeded"
  | fuel+1 => do
    if let some i := (← get).outputs[bits]? then return i
    let mut refs : Array Int := #[]
    let mut top := 0
    for id in bits do
      match t.nodes[id]? with
      | some (.bool b) => refs := refs.push (if b then -2 else -1)
      | some (.fork slot 1 0) => refs := refs.push slot
      | some (.fork slot ..) => top := max top (slot+1)
      | _ => throw "expected a Boolean output"
    let mut b : LLVQM.Block := {output := refs.toList}
    if top != 0 then
      let args (bit : Bool) := bits.map fun id =>
        match t.nodes[id]? with
        | some (.fork _ 1 0) => id
        | some (.fork q y n) => if q == top-1 then (if bit then y else n) else id
        | _ => id
      let yes ← output t p (args true) false fuel
      let no ← output t p (args false) false fuel
      b := {test := top-1, one := yes, zero := no}
    let id ← append p b root
    modify fun s => {s with outputs := s.outputs.insert bits id}
    return id

private def emit (t : Table) (parts : Array Part) : Write Unit := do
  for p in parts.reverse do
    modify fun s => {s with branches := {}, outputs := {}}
    let id ← match p.exit with
      | .jump ticket => do
        let dest ← target ticket
        append p {test := -2, one := dest, zero := dest} true
      | .branch test yes no => do condition t p (← target yes) (← target no) test true 256
      | .output bits => output t p bits true 256
    for ticket in p.tickets do
      modify fun s => {s with targets := s.targets.insert ticket id}
  unless (← target 0) + 1 == (← get).blocks.size do throw "device entry block mismatch"

/-- Resolve the source obligations even for statically disabled arms.
Keep the exact expressions for the native templates. -/
private def checkAngles (p : Program) (bindings : IR.Bindings) : Result Unit := do
  let env ← p.coefficients.numericEnv p.params bindings
  if (← p.coefficients.stage?).isSome then
    let (flow, location) := p.quantumProjection Signature.data
    flow.checkStage (some env) location
  else
    for b in p.blocks do
      for op in b.ops, i in [:b.ops.length] do
        if let .gate _ _ args := op then
          let locate {α : Type} (r : Result α) := r.mapError (s!"block {b.id}, instruction {i}: {·}")
          for angle in args do
            let _ ← locate (IR.coefficients env (← locate (parseAngle p.params angle)))

/-- The range certificate covers every edge before specialization. -/
def schedule (c : Checked) (values : Json) (bindings : IR.Bindings)
    (budget : Nat := maxScheduleCost) : Result Json := do
  let p := c.program
  let sorted ← order p
  let initial ← Export.inputBounds p values none (some "device")
  let table ← Export.ranges p initial
  checkAngles p bindings
  let inputs ← parseInputs values.compress
  let build : Compute (Array Part × Nat) := do
    let mut env : Env := {}
    for (name, val) in inputs do env := env.insert name (← literal val)
    collect p sorted env budget
  let ((parts, remaining), t) ← build.run {}
  let (_, s) ← (emit t parts).run {budget := remaining}
  let schedule : Flow := {qubits := p.qubits, registers := p.registers, coefficients := p.coefficients,
                          params := p.params, blocks := s.blocks}
  let _ ← schedule.validate
  let ranges := p.blocks.map fun b => (b.id, (table.getD b.id {}).caps)
  return Json.mkObj [("blocks", toJson s.blocks), ("labels", toJson s.labels),
                     ("sites", toJson s.sites), ("ranges", toJson ranges)]

def request (text : String) : Result String := do
  let raw ← parseDataJson text
  let c ← readIR (← raw.getObjVal? "program").compress
  let values ← raw.getObjVal? "inputs"
  let bindings ← raw.getObjValAs? IR.Bindings "bindings"
  return (← schedule c values bindings).compress

end LLVQM.Control.Device
