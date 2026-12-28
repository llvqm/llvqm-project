import LLVQM.Control.IR

/-! Structural validation of finite graphs, independent of how long they run. -/
namespace LLVQM.Control

def maxDigits := 4096
private def maxItems := 100000
private def maxOperands := 1000000
private def maxLiteral := 10 ^ maxDigits

private abbrev Blocks (ι : Type) := Std.HashMap Nat (BlockF ι)

namespace LocalTypes

abbrev Locals := Std.HashMap String Ty

def define (env : Locals) (name : String) (ty : Ty) : Result Locals := do
  unless IR.ident name do throw s!"invalid local name '{name}'"
  if env.contains name then throw s!"duplicate local '{name}'"
  return env.insert name ty

def infer (env : Locals) : Operand → Result Ty
  | .bool _ => pure .bool
  | .nat n => do
    if n >= maxLiteral then throw s!"natural literal exceeds {maxDigits} digits"
    return .nat
  | .ref name => do
    let some t := env[name]? | throw s!"undefined local '{name}'"
    return t

def expect (env : Locals) (x : Operand) (ty : Ty) : Result Unit := do
  let actual ← infer env x
  unless actual == ty do throw s!"expected {ty}, got {actual}"

def checkInstruction (env : Locals) : Instruction → Result Locals
  | .compute out op args => do
    if args.length > 3 then throw s!"too many arguments for {repr op}"
    let types ← args.mapM (infer env)
    let some ty := op.infer types
      | throw s!"invalid arguments to {repr op} ({String.intercalate ", " (types.map toString)})"
    define env out ty
  | .measure out _ => define env out .bool
  | .gate .. | .reset .. | .barrier .. => pure env

end LocalTypes

open LocalTypes

private def checkEdge (blocks : Blocks ι) (env : Locals) (e : Edge) : Result Unit := do
  let some dst := blocks[e.target]? | throw s!"unknown target {e.target}"
  unless e.args.length == dst.params.length do
    throw s!"edge to {e.target}: argument count mismatch (expected {dst.params.length}, got {e.args.length})"
  for arg in e.args, param in dst.params do
    (expect env arg param.type).mapError (s!"edge to {e.target}, parameter '{param.name}': {·}")

/-- Project a frontend instruction to portable data or a typed local operation.
    This interface checks signatures only. It cannot construct a Checked IR. -/
inductive Signature where
  | data (op : Instruction)
  | localOp (out : String) (args : List Operand) (types : List Ty) (result : Ty)

private def checkBlock (signature : ι → Signature) (blocks : Blocks ι) (width : Nat) (b : BlockF ι) : Result Unit := do
  let mut env : Locals := {}
  for param in b.params do env ← define env param.name param.type
  for op in b.ops, j in [:b.ops.length] do
    let check : Result Locals := do
      match signature op with
      | .data inst => checkInstruction env inst
      | .localOp out args types result =>
        unless args.length == types.length do throw "argument count mismatch"
        for arg in args, ty in types do expect env arg ty
        define env out result
    env ← check.mapError (s!"instruction {j}: {·}")
  match b.term with
  | .jump e => checkEdge blocks env e
  | .br cond one zero =>
    (expect env cond .bool).mapError (s!"branch condition: {·}")
    (checkEdge blocks env one).mapError (s!"one: {·}")
    (checkEdge blocks env zero).mapError (s!"zero: {·}")
  | .ret bits =>
    unless bits.length == width do throw s!"expected {width} output bits, got {bits.length}"
    for bit in bits, i in [:bits.length] do
      (expect env bit .bool).mapError (s!"output {i}: {·}")
  | .fail msg => if msg.isEmpty then throw "empty failure diagnostic" else pure ()

/-- At most two successors per visited block and one initial item. An
    explicit work list also handles long chains without recursive descent. -/
private def reachable (blocks : Blocks ι) (entry : Nat) : Result Unit := do
  let mut seen : Std.HashSet Nat := {}
  let mut todo := [entry]
  for _ in [:2 * blocks.size + 1] do
    let i :: rest := todo | break
    todo := rest
    if seen.contains i then continue
    seen := seen.insert i
    let some b := blocks[i]? | throw s!"unknown block {i}"
    for e in b.term.edges do todo := e.target :: todo
  for (id, _) in blocks do
    unless seen.contains id do throw s!"unreachable block {id}"

/-- A straight-line projection for the existing static gate, coefficient and
    register checks only. The temporary slots distinguish measurement sites.
    Neither the projection nor its dummy outputs are used for execution. -/
private def quantumOp (slot : Nat) : Instruction → Option Op
  | .compute .. => none
  | .gate g qs angles => some ⟨g.name, qs, angles, 0⟩
  | .measure _ q => some ⟨"measure", [q], [], slot⟩
  | .reset q => some ⟨"reset", [q], [], 0⟩
  | .barrier qs => some ⟨"barrier", qs, [], 0⟩

def instructionSite (block instruction : Nat) := s!"block {block}, instruction {instruction}"

def ProgramF.quantumProjection (p : ProgramF ι) (signature : ι → Signature)
    (describe : Nat → Nat → String := instructionSite) :
    Flow × (Nat → Nat → String) := Id.run do
  let mut sites := #[]
  let mut ops := #[]
  for b in p.blocks do
    for inst in b.ops, j in [:b.ops.length] do
      let .data op := signature inst | continue
      if let some op := quantumOp ops.size op then
        sites := sites.push (b.id, j)
        ops := ops.push op
  let f : Flow := { qubits := p.qubits, params := p.params, coefficients := p.coefficients
                    registers := p.registers
                    blocks := #[{ ops := ops.toList, output := List.replicate p.width (-1) }] }
  return (f, fun _ j =>
    let (id, pos) := sites[j]!
    describe id pos)

private def operandCount (signature : ι → Signature) (b : BlockF ι) : Nat := Id.run do
  let mut n := b.params.length
  for op in b.ops do
    n := n + match signature op with
      | .localOp _ args .. | .data (.compute _ _ args) => args.length
      | .data (.gate _ qs angles) => qs.length + angles.length
      | .data (.barrier qs) => qs.length
      | .data (.measure ..) | .data (.reset _) => 1
  for e in b.term.edges do n := n + e.args.length
  match b.term with
  | .ret bits => return n + bits.length
  | .br .. => return n + 1
  | _ => return n

/-- Collect signatures first. Local checking then needs no ordering of
    predecessors and inspects both arms even for a constant condition. -/
def ProgramF.checkWith (p : ProgramF ι) (signature : ι → Signature)
    (describe : Nat → Nat → String := instructionSite) : Result Unit := do
  let width := p.width
  if width > maxItems || p.qubits > maxItems || p.inputs.length > maxItems then
    throw s!"IR width exceeds {maxItems}"
  if p.params.length + p.registers.length + p.coefficients.symbols.length > 4096 then
    throw "too many parameter, register or coefficient declarations"
  let mut blocks : Blocks ι := {}
  let mut items := p.blocks.size
  let mut operands := p.inputs.length
  for b in p.blocks do
    items := items + b.ops.length
    if items > maxItems then throw s!"more than {maxItems} blocks and instructions"
    operands := operands + operandCount signature b
    if operands > maxOperands then throw s!"more than {maxOperands} parameters and operands"
    if blocks.contains b.id then throw s!"duplicate block {b.id}"
    blocks := blocks.insert b.id b
  let some entry := blocks[p.entry]? | throw s!"missing entry block {p.entry}"
  unless entry.params == p.inputs do throw "entry parameters must match the ordered inputs"
  for b in p.blocks do
    (checkBlock signature blocks width b).mapError (s!"block {b.id}: {·}")
  reachable blocks p.entry
  let (flow, location) := p.quantumProjection signature describe
  flow.checkWith location

def Program.check (p : Program) : Result Unit := p.checkWith .data

structure Checked where
  program : Program
  valid : program.check = .ok ()

def Program.validate (p : Program) : Result Checked :=
  match h : p.check with
  | .ok () => .ok ⟨p, h⟩
  | .error msg => .error msg

theorem Program.validate_sound {p : Program} {c : Checked} (ok : p.validate = .ok c) :
    c.program = p ∧ p.check = .ok () := by
  unfold validate at ok
  split at ok
  · cases ok
    exact ⟨rfl, by assumption⟩
  · contradiction

/-- An LLCIR 2 program retains its LLQIR 2 validation witness. -/
abbrev Classical := { c : Checked // c.program.isClassical = true }

def Checked.classical (c : Checked) : Result Classical :=
  if h : c.program.isClassical then .ok ⟨c, h⟩
  else .error "LLCIR 2: expected a purely classical program with default coefficients"

end LLVQM.Control
