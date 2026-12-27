import LLVQM.Numeric
import LLVQM.Number
import Lean.Data.Json

/-! The portable data layer. Successors always have smaller block numbers.
    A nonnegative output is a measurement ID. -1 and -2 denote 0 and 1. -/
namespace LLVQM
open Lean
abbrev Result := Except String

structure Op where
  name : String
  wires : List Nat
  angles : List String := []
  slot : Nat := 0
  deriving Repr, Inhabited, DecidableEq, Hashable, ToJson, FromJson

/-- test = -1 returns, -2 jumps to one (= zero); other values branch on a result ID. -/
structure Block where
  ops : List Op := []
  test : Int := -1
  one : Nat := 0
  zero : Nat := 0
  output : List Int := []
  deriving Repr, Inhabited, BEq, DecidableEq, Hashable, ToJson, FromJson

structure Register where
  name : String
  width : Nat
  deriving Repr, BEq, DecidableEq, ToJson, FromJson

deriving instance ToJson, FromJson for IR.Equation

structure Coefficients where
  name : Option String := none
  features : List String := []
  symbols : List (String × Nat) := []
  equations : List IR.Equation := []
  hadamard : List String := ["h"]
  deriving Repr, DecidableEq, ToJson, FromJson

structure Flow where
  format : String := "llvqm.ir/1"
  qubits : Nat
  blocks : Array Block
  registers : List Register
  params : List String := []
  coefficients : Coefficients := {}
  deriving Repr, DecidableEq, ToJson, FromJson

def Flow.width (c : Flow) : Nat := (c.registers.map (·.width)).sum

/-- Reserved theory names keep the LLQ IR/1 data schema unchanged. -/
def Coefficients.dyadic (k : Nat) : Coefficients where
  name := some s!"llvqm.dyadic/{k}"
  features := ["phase", "cyclotomic", "half"]
  equations := [⟨0, ["h","star"], ["h"]⟩, ⟨0, ["2","h","*","h","*"], ["1"]⟩]

def Coefficients.stage? (c : Coefficients) : Result (Option Nat) := do
  let some name := c.name | return none
  unless name.startsWith "llvqm.dyadic/" do return none
  let some k := (name.drop "llvqm.dyadic/".length).toString.toNat?
    | throw "invalid dyadic stage index"
  unless k ≥ 3 && name == s!"llvqm.dyadic/{k}" do throw "expected dyadic stage k >= 3"
  unless c.features.contains "half" do throw "dyadic stage requires an inverse of two"
  unless c.features.contains "phase" && c.features.contains "cyclotomic" do
    throw "dyadic stage requires phase and cyclotomic data"
  unless c.symbols.isEmpty && c.hadamard == ["h"] &&
      c.equations == (dyadic k).equations do
    throw "expected the dyadic Hadamard and involution equations"
  return some k

def findGate (s : String) := Gate.all.find? (·.name == s)

def parseAngle (params : List String) (s : String) : Result IR.Angle := do
  if let some a := IR.angle? params s then return a
  let signs := ["(-", "*-", "e-", "E-"]
  let names := (s.map fun c => if "+-*/() ".contains c then ' ' else c).splitOn " "
  let hint := if (IR.angleTerms s).any (fun t =>
      (signs.foldl (fun t sign => t.replace sign (sign.take 1).toString) t.trimAscii.toString).drop 1
        |>.contains '-') then
    "use pi/2+-pi/4 for subtraction"
  else if names.any (fun x => IR.ident x && !("pi" :: "π" :: params).contains x) then
    "declared parameters: " ++ (if params.isEmpty then "none" else String.intercalate ", " params)
  else "write each term as in 2*pi/3, (1/3)*pi, 0.5*pi or 1.5/3"
  throw s!"invalid or undeclared angle '{s}' ({hint})"

def Op.asCall (op : Op) (params : List String) : Result IR.Call := do
  let some g := findGate op.name | throw s!"unknown gate {op.name}"
  unless op.wires.length == g.arity && op.angles.length == g.parameters do
    throw s!"{op.name} requires {g.arity} wires and {g.parameters} angles"
  return ⟨g, ← op.angles.mapM (parseAngle params), op.wires⟩

def Coefficients.model (c : Coefficients) : Result IR.Program := do
  if c.name.isNone && (!c.features.isEmpty || !c.symbols.isEmpty || !c.equations.isEmpty ||
      c.hadamard != ["h"]) then throw "explicit coefficients require a theory name"
  let mut imports := []
  for key in c.features do
    let some f := IR.feature? key | throw s!"unknown coefficient feature {key}"
    imports := f :: imports
  unless (c.symbols.map Prod.fst).Nodup && c.symbols.all (fun p => IR.ident p.1) do
    throw "duplicate or invalid coefficient symbol"
  for e in c.equations do
    if (IR.readTerm c.symbols e.vars e.lhs).isNone || (IR.readTerm c.symbols e.vars e.rhs).isNone then
      throw "malformed coefficient equation"
  if (IR.readTerm c.symbols 0 c.hadamard).isNone then throw "invalid Hadamard coefficient"
  return { theory := c.name, ops := c.symbols, imports, laws := c.equations, hTerm := c.hadamard }

private def maxWidth := 100000

-- Ordinary gates have at most three operands. Keep their small-list check
-- reducible by the kernel, and use a set for register-wide barriers.
private def distinctWires (wires : List Nat) : Bool :=
  if wires.length ≤ 3 then decide wires.Nodup
  else (Std.HashSet.ofList wires).size == wires.length

private def checkOp (c : Flow) (model : IR.Program) (op : Op) : Result Unit := do
  if let some q := op.wires.find? (· >= c.qubits) then
    throw s!"{op.name}: operand {q} out of range for {c.qubits} qubits"
  unless distinctWires op.wires do
    throw s!"{op.name}: repeated operand in {op.wires}"
  if op.name != "measure" && op.slot != 0 then throw "unexpected result slot"
  match op.name with
  | "measure" | "reset" =>
    if op.slot >= maxWidth then throw s!"measurement ID must be below {maxWidth}"
    unless op.angles.isEmpty && op.wires.length == 1 do throw s!"invalid {op.name}"
  | "barrier" =>
    unless op.angles.isEmpty && !op.wires.isEmpty do throw "invalid barrier"
  | _ =>
    let call ← op.asCall c.params
    if model.theory.isSome then
      if let some req := call.needs.find? (fun req => !decide (model.provides req)) then
        throw s!"{op.name}: missing coefficient feature {req.name}"

abbrev Slots := Std.HashSet Nat

/-- Intersect the incoming sets at joins. A slot is readable only if
    it has been initialized on every path to this block. -/
private def arrive (ins : Array (Option Slots)) (dst : Nat) (slots : Slots) :=
  ins.set! dst (some (match ins[dst]! with
    | none => slots
    | some before => before.filter (slots.contains ·)))

private structure BlockState where
  position : Nat
  available : Slots
  written : Slots

private def checkInstruction (c : Flow) (model : IR.Program) (location : Nat → String)
    (s : BlockState) (op : Op) : Result BlockState := do
  if let .error msg := checkOp c model op then throw s!"{location s.position}: {msg}"
  if op.name == "measure" then
    if s.written.contains op.slot then throw s!"{location s.position}: duplicate result ID {op.slot}"
    return ⟨s.position + 1, s.available.insert op.slot, s.written.insert op.slot⟩
  return {s with position := s.position + 1}

private structure GraphState where
  remaining : Nat
  incoming : Array (Option Slots)
  written : Slots

private def checkBlock (c : Flow) (model : IR.Program) (location : Nat → Nat → String)
    (s : GraphState) (b : Block) : Result GraphState := do
  let i := s.remaining - 1
  let some before := s.incoming[i]! | throw s!"unreachable block {i}"
  let checked ← b.ops.foldlM (checkInstruction c model (location i)) ⟨0,before,s.written⟩
  let available := checked.available
  let mut incoming := s.incoming
  if b.test == -1 then
    unless b.one == 0 && b.zero == 0 && b.output.length == c.width do
      throw s!"block {i}: return width or target mismatch"
    for bit in b.output do
      unless bit == -1 || bit == -2 || (bit >= 0 && available.contains bit.toNat) do
        throw s!"block {i}: undefined result {bit}"
  else if b.test == -2 then
    unless b.one == b.zero && b.one < i && b.output.isEmpty do throw s!"block {i}: invalid jump"
    incoming := arrive incoming b.one available
  else
    unless b.test >= 0 && available.contains b.test.toNat do throw s!"block {i}: unmeasured condition"
    unless b.output.isEmpty && b.one < i && b.zero < i do throw s!"block {i}: invalid edge or cycle"
    incoming := arrive (arrive incoming b.one available) b.zero available
  return ⟨i,incoming,checked.written⟩

private def checkStagePhase (k : Nat) (rad turns : Rat) (description : String) : Result Unit := do
  unless rad == 0 && IR.inStage k turns do
    let reason := if rad != 0 then
        s!"a nonzero rational radian term ({rad}) is outside every dyadic stage"
      else if turns.den == 2 ^ turns.den.log2 then
        s!"{turns} turns requires dyadic stage {turns.den.log2} or higher"
      else
        s!"{turns} turns is outside every dyadic stage"
    throw s!"{description}: unsupported angle in dyadic stage {k}. {reason}"

/-- Check closed parameters now and repeat after substitution. A free
    parameter cannot be used by a numerical or device realization. -/
def Flow.checkStage (c : Flow) (env : Option (List (String × (Rat × Rat))) := none)
    (location : Nat → Nat → String := fun i j => s!"block {i}, instruction {j}") :
    Result Unit := do
  let some k ← c.coefficients.stage? | return ()
  for b in c.blocks, bi in [:c.blocks.size] do
    for op in b.ops, oi in [:b.ops.length] do
      let locate {α : Type} (r : Result α) : Result α := r.mapError (s!"{location bi oi}: {·}")
      if !op.angles.isEmpty then
        let call ← locate (op.asCall c.params)
        for a in call.args, i in [:call.args.length] do
          if env.isNone && a.any (fun t => c.params.contains t.symbol) then continue
          let (rad, pi) ← locate (IR.coefficients (env.getD []) a)
          let angle := op.angles[i]?.getD "?"
          checkStagePhase k rad (IR.turnsFor call.gate i pi)
            s!"{location bi oi}: {op.name} argument {i} ({angle})"
        if call.gate == .u3 then
          let sum := call.args.flatten
          unless env.isNone && sum.any (fun t => c.params.contains t.symbol) do
            let (rad, pi) ← locate (IR.coefficients (env.getD []) sum)
            checkStagePhase k (-rad / 2) (-pi / 4) s!"{location bi oi}: u3 combined scalar"

private def Flow.checkHeader (c : Flow) (location : Nat → Nat → String) : Result Unit := do
  unless c.format == "llvqm.ir/1" do throw s!"unknown format {c.format}"
  if c.blocks.isEmpty then throw "missing entry block"
  if c.qubits > maxWidth || c.width > maxWidth then
    throw s!"IR qubit or output width exceeds {maxWidth}"
  unless c.params.Nodup && c.params.all (fun s => IR.ident s && s != "pi" && s != "π") do
    throw "duplicate or invalid parameter"
  unless (c.registers.map (·.name)).Nodup && c.registers.all (fun r => IR.ident r.name) do
    throw "invalid output register"
  c.checkStage none location

/-- Visit blocks from the entry downwards and instructions in source order.
The successful folds are also witnesses for the individual gate checks. -/
def Flow.checkWith (c : Flow) (location : Nat → Nat → String) : Result Unit := do
  c.checkHeader location
  let model ← c.coefficients.model
  let n := c.blocks.size
  let incoming := (Array.replicate n none).set! (n-1) (some {})
  let _ ← c.blocks.toList.reverse.foldlM (checkBlock c model location) ⟨n,incoming,{}⟩
  return ()

def Flow.check (c : Flow) : Result Unit :=
  c.checkWith fun i j => s!"block {i}, instruction {j}"

structure Checked where
  flow : Flow
  valid : flow.check = .ok ()

private theorem check_bind {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

private theorem checked_item {α σ : Type} {f : σ → α → Result σ} {xs : List α}
    {s z : σ} {x : α} (ok : xs.foldlM f s = .ok z) (mem : x ∈ xs) :
    ∃ a b, f a x = .ok b := by
  induction xs generalizing s with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨v,h,tail⟩ := check_bind ok
    rcases List.mem_cons.mp mem with rfl|h'
    · exact ⟨s,v,h⟩
    · exact ih tail h'

private theorem checked_op {p : Checked} {model : IR.Program}
    (coeff : p.flow.coefficients.model = .ok model)
    {b : Block} (block : b ∈ p.flow.blocks.toList) {u : Op} (op : u ∈ b.ops) :
    checkOp p.flow model u = .ok () := by
  have ok := p.valid
  unfold Flow.check Flow.checkWith at ok
  obtain ⟨_,_,h⟩ := check_bind ok
  obtain ⟨m,hm,h⟩ := check_bind h
  rw [coeff] at hm
  cases hm
  obtain ⟨_,blocks,_⟩ := check_bind h
  obtain ⟨before,after,hb⟩ := checked_item blocks (List.mem_reverse.mpr block)
  unfold checkBlock at hb
  dsimp only at hb
  split at hb
  case h_2 => contradiction
  obtain ⟨_,items,_⟩ := check_bind hb
  obtain ⟨_,_,hu⟩ := checked_item items op
  unfold checkInstruction at hu
  cases hc : checkOp p.flow model u with
  | error e => rw [hc] at hu; contradiction
  | ok v => cases v; rfl

/-- Every actual gate of a checked block parses and, for a declared
coefficient theory, the declaration provides all required features. -/
theorem Checked.gate_support (p : Checked) {model : IR.Program}
    (coeff : p.flow.coefficients.model = .ok model)
    {b : Block} (block : b ∈ p.flow.blocks.toList) {u : Op} (op : u ∈ b.ops)
    (gate : u.name ∉ ["measure","reset","barrier"]) :
    ∃ c, u.asCall p.flow.params = .ok c ∧
      (model.theory.isSome → ∀ f ∈ c.needs, model.provides f) := by
  have ok := checked_op coeff block op
  unfold checkOp at ok
  simp at gate
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  case isFalse => contradiction
  split at ok
  · contradiction
  split at ok
  · grind
  · grind
  · grind
  obtain ⟨call,hc,h⟩ := check_bind ok
  refine ⟨call,hc,fun declared => ?_⟩
  rw [ite_eq_left declared] at h
  cases missing : call.needs.find? (fun req => !decide (model.provides req)) with
  | some f => rw [missing] at h; contradiction
  | none => simpa using List.find?_eq_none.mp missing

def Flow.validate (c : Flow) : Result Checked :=
  match h : c.check with
  | .ok () => .ok ⟨c,h⟩
  | .error e => .error e

theorem Flow.validate_sound {c : Flow} {p : Checked} (h : c.validate = .ok p) :
    p.flow = c ∧ c.check = .ok () := by
  unfold Flow.validate at h
  split at h
  · cases h
    exact ⟨rfl, by assumption⟩
  · contradiction

def readIR (text : String) : Result Checked := do
  let c : Flow ← fromJson? (← Json.parse text)
  c.validate

def Checked.render (c : Checked) : String := (toJson c.flow).compress

end LLVQM

namespace LLVQM

def Coefficients.numericEnv (coeff : Coefficients) (params : List String) (bindings : IR.Bindings) :
    Result (List (String × (Rat × Rat))) := do
  let model : IR.Program := { (← coeff.model) with params }
  unless decide model.Standard do throw "cannot realize these coefficient assumptions in the numerical backend"
  IR.environment model bindings

def Op.numeric (op : Op) (params : List String) (env : List (String × (Rat × Rat))) : Result Op := do
  if op.angles.isEmpty then return op
  let call ← op.asCall params
  let mut args := #[]
  for a in call.args, i in [:call.args.length] do
    let (r,k) ← IR.coefficients env a
    let value ← IR.lowerAngle call.gate i r k
    -- A subsequent lowering reads the literal as an exact rational before
    -- reducing angles. Preserve the entire binary64 value at this boundary.
    let some literal := Number.terminatingDecimal (IR.dyadic value)
      | throw "cannot serialize a lowered angle"
    args := args.push literal
  return {op with angles := args.toList}

def Checked.numeric (p : Checked) (bindings : IR.Bindings := []) : Result Checked := do
  let c := p.flow
  let env ← c.coefficients.numericEnv c.params bindings
  c.checkStage (some env)
  let blocks ← c.blocks.mapM fun b => do
    let ops ← b.ops.mapM (·.numeric c.params env)
    return {b with ops}
  -- The rounded literal belongs to the numerical realization, outside A_k.
  let coefficients := if (← c.coefficients.stage?).isSome then {} else c.coefficients
  Flow.validate { c with blocks, params := [], coefficients }

end LLVQM
