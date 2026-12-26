import LLVQM.Target.ForteFile
import LLVQM.Target.Kingston

/-! The Kingston OpenQASM file. The checker writes the expected text itself,
    from the exact target, and compares it with the text of the file. Only the
    decimal for each exact angle is proposed from outside. It is read as an
    exact number and compared with the target angle. No OpenQASM parser is
    involved. -/
namespace LLVQM.Target.Kingston.File
open IR
open Forte.File (value? piLow piHigh)

/-- Statements of the file in order. Each number refers to a block of the
    target. After both arms of a conditional the file continues with `rest`. -/
inductive Plan where
  | stop
  | exit (block : Nat)
  | jump (block : Nat) (rest : Plan)
  | branch (block : Nat) (one zero rest : Plan)
  deriving Inhabited

/-- Follow the plan through the checked branch graph. A position is a node, or
    `none` after a return. Both arms must arrive at the same position. -/
def follow (g : Flow) (ns : Array Routing.Node) : Plan → Option Nat → Option (Option Nat)
  | .stop, here => some here
  | .exit i, some j =>
    match ns[j]? with
    | some u =>
      if u.block = i ∧ u.test = -1 ∧ (g.blocks[i]?.map Block.test) = some (-1) then some none else none
    | none => none
  | .jump i rest, some j =>
    match ns[j]? with
    | some u => if u.block = i ∧ u.test = -2 then follow g ns rest (some u.one) else none
    | none => none
  | .branch i one zero rest, some j =>
    match ns[j]? with
    | some u =>
      if u.block = i ∧ 0 ≤ u.test ∧ u.test = (g.blocks[i]?.getD {}).test then
        match follow g ns one (some u.one), follow g ns zero (some u.zero) with
        | some a, some b => if a = b then follow g ns rest a else none
        | _, _ => none
      else none
    | none => none
  | _, none => none

/-- Every edge of the branch graph and of the target goes to a smaller index. -/
def descending (g : Flow) (ns : Array Routing.Node) : Bool :=
  ns.toList.zipIdx.all (fun (u,j) => u.test == -1 || (u.one < j && u.zero < j)) &&
  g.blocks.toList.zipIdx.all (fun (b,j) => b.test == -1 || (b.one < j && b.zero < j))

/-- The nearest common continuation of two positions. -/
private def join (parent : Array (Option Nat)) : Nat → Option Nat → Option Nat → Option Nat
  | 0, _, _ => none
  | _, none, none => none
  | fuel+1, some a, none => join parent fuel (parent[a]?.join) none
  | fuel+1, none, some b => join parent fuel none (parent[b]?.join)
  | fuel+1, some a, some b =>
    if a = b then some a
    else if a > b then join parent fuel (parent[a]?.join) (some b)
    else join parent fuel (some a) (parent[b]?.join)

private def parents (ns : Array Routing.Node) : Array (Option Nat) :=
  ns.foldl (init := Array.mkEmpty ns.size) fun parent u =>
    parent.push (if u.test == -1 then none
      else join parent (2*parent.size + 2) (some u.one) (some u.zero))

private def arrange (ns : Array Routing.Node) (parent : Array (Option Nat)) :
    Nat → Option Nat → Option Nat → StateT Nat Result Plan
  | 0, _, _ => throw "incomplete structured output"
  | fuel+1, here, last => do
    if here == last then return .stop
    let some j := here | throw "incomplete structured output"
    if (← get) == 0 then throw "structured output exceeds 100000 block visits"
    modify (· - 1)
    let u := ns[j]?.getD default
    if u.test == -1 then return .exit u.block
    let next := parent[j]?.join
    if u.test == -2 then return .jump u.block (← arrange ns parent fuel next last)
    let one ← arrange ns parent fuel (some u.one) next
    let no ← arrange ns parent fuel (some u.zero) next
    return .branch u.block one no (← arrange ns parent fuel next last)

/-- End each pair of arms at the nearest common continuation. This is only a
    proposal. The checker accepts it if `follow` arrives at a return. -/
def schedule (ns : Array Routing.Node) : Result Plan := do
  let (plan,_) ← (arrange ns (parents ns) (ns.size+1) (some (ns.size-1)) none).run 100000
  return plan

/-- The classical bits have one address space, first the private register and
    then the public one. `slots` lists the measurement ID at each address.
    A direct layout measures into the public register. -/
structure Layout where
  memory : Nat
  direct : Bool
  slots : List Nat
  deriving Lean.ToJson

/-- The number of declared classical bits that a measurement can use. -/
def Layout.size (l : Layout) (width : Nat) : Nat :=
  l.memory + if l.direct then width else 0

/-- Use the public register directly if all exits publish the same distinct
    measurements in the same order. -/
def layout (g : Flow) : Layout :=
  let count := g.blocks.foldl (init := 0) fun n b => b.ops.foldl (init := n) fun n u =>
    if u.name = "measure" then max n (u.slot+1) else n
  let stored := ⟨count, false, List.range count⟩
  match (g.blocks.toList.filter (·.test == -1)).map (·.output) with
  | [] => stored
  | out :: rest =>
    if rest.all (· == out) && out.all (fun r => 0 ≤ r && r < count) then
      let slots := out.map Int.toNat
      let shown := slots.foldl (init := Array.replicate count false) fun seen s => seen.set! s true
      let hidden := (List.range count).filter fun s => !shown[s]!
      if hidden.length + slots.length = count then ⟨hidden.length, true, hidden ++ slots⟩ else stored
    else stored

/-- The blocks of the target with classical addresses in place of measurement IDs. -/
structure Document where
  layout : Layout
  width : Nat
  blocks : Array Block

def reference (address : Nat → Nat) (r : Int) : Int :=
  if r < 0 then r else Int.ofNat (address r.toNat)

def relabel (address : Nat → Nat) (b : Block) : Block :=
  {b with
    ops := b.ops.map fun u => if u.name = "measure" then {u with slot := address u.slot} else u
    test := reference address b.test
    output := b.output.map (reference address)}

/-- Every result ID in the block has an address in the layout. -/
def located (known : Nat → Bool) (b : Block) : Bool :=
  b.ops.all (fun u => u.name != "measure" || known u.slot) &&
  (b.test == -1 || b.test == -2 || (0 ≤ b.test && known b.test.toNat)) &&
  b.output.all (fun r => r < 0 || known r.toNat)

/-- A return either stores its bits or finds them in place already. -/
def Document.returns (d : Document) (b : Block) : Bool :=
  b.test != -1 || (b.output.length == d.width &&
    (!d.layout.direct || b.output == (List.range d.width).map fun i => Int.ofNat (d.layout.memory+i)))

/-- The address of a measurement ID in the inverse table of `slots`. -/
def address (table : Array Nat) (s : Nat) : Nat := table[s]?.getD 0

def document (g : Flow) : Result Document := do
  let l := layout g
  let slots := l.slots.toArray
  let table := l.slots.zipIdx.foldl (init := Array.replicate slots.size 0) fun t (s,a) => t.set! s a
  let known := fun s => slots[address table s]? == some s
  let d : Document := ⟨l, g.width, g.blocks.map (relabel (address table))⟩
  unless l.slots.zipIdx.all (fun (s,a) => address table s == a) && g.blocks.all (located known) &&
      l.slots.length == l.size d.width && d.blocks.all d.returns do
    throw "invalid classical register layout"
  return d

def Document.bit (d : Document) (a : Nat) : String :=
  if a < d.layout.memory then s!"llvqm_mem[{a}]" else s!"llvqm_out[{a-d.layout.memory}]"

/-- `write` gives the decimal for each exact angle. -/
def Document.statement (d : Document) (write : String → String) (u : Op) : String :=
  let wires := String.intercalate ", " (u.wires.map fun q => s!"${q}")
  if u.name = "measure" then s!"{d.bit u.slot} = measure {wires};"
  else if u.angles.isEmpty then s!"{u.name} {wires};"
  else s!"{u.name}({String.intercalate ", " (u.angles.map write)}) {wires};"

/-- Publish a constant or a private bit. Reading only the private register,
    these assignments have the same effect in any order. -/
def Document.store (d : Document) (r : Int) (i : Nat) : String :=
  let source := if r = -1 then "0" else if r = -2 then "1" else d.bit r.toNat
  s!"llvqm_out[{i}] = {source};"

/-- Append the statements at the indentation `pad` to `out`. -/
def Document.body (d : Document) (write : String → String) : Plan → String → String → String
  | .stop, _, out => out
  | .exit i, pad, out =>
    let b := d.blocks[i]?.getD {}
    let out := b.ops.foldl (fun out u => out ++ pad ++ d.statement write u ++ "\n") out
    if d.layout.direct then out else
      b.output.zipIdx.foldl (fun out (r,i) => out ++ pad ++ d.store r i ++ "\n") out
  | .jump i rest, pad, out =>
    let b := d.blocks[i]?.getD {}
    d.body write rest pad (b.ops.foldl (fun out u => out ++ pad ++ d.statement write u ++ "\n") out)
  | .branch i one zero rest, pad, out =>
    let b := d.blocks[i]?.getD {}
    let out := b.ops.foldl (fun out u => out ++ pad ++ d.statement write u ++ "\n") out
    let out := d.body write one (pad ++ "  ") (out ++ pad ++ s!"if ({d.bit b.test.toNat}) \{\n")
    let out := d.body write zero (pad ++ "  ") (out ++ pad ++ "} else {\n")
    d.body write rest pad (out ++ pad ++ "}\n")

def Document.render (d : Document) (write : String → String) (plan : Plan) : String :=
  let out := "OPENQASM 3.0;\ninclude \"stdgates.inc\";\n"
  let out := if d.layout.memory = 0 then out else out ++ s!"bit[{d.layout.memory}] llvqm_mem;\n"
  let out := if d.width = 0 then out else out ++ s!"bit[{d.width}] llvqm_out;\n"
  d.body write plan "" out

/-- The exact value of a decimal with an optional minus sign. -/
def signed? (text : String) : Option Rat :=
  match text.toList with
  | '-' :: rest => (value? (String.ofList rest)).map (- ·)
  | _ => value? text

/-- Two roundings to binary64, plus the enclosure of π for an angle with the
    rational multiple `k` of π. The last term covers subnormal numbers. -/
def tolerance (k v : Rat) : Rat :=
  (if v < 0 then -v else v)/2^52 + (if k < 0 then -k else k)/10^20 + 1/2^1074

/-- `r + kπ` radians lies between these numbers. -/
def enclosure (r k : Rat) : Rat × Rat :=
  if 0 ≤ k then (r + k*piLow, r + k*piHigh) else (r + k*piHigh, r + k*piLow)

/-- The decimal stands for the exact angle in radians. No whole turn is removed,
    since half of the angle enters the gate. -/
def writes (exact written : String) : Bool :=
  match parseAngle [] exact, signed? written with
  | .ok a, some v =>
    match coefficients [] a with
    | .ok (r,k) =>
      let (low,high) := enclosure r k
      high - v ≤ tolerance k v && v - low ≤ tolerance k v
    | .error _ => false
  | _, _ => false

/-- These names have the same meaning in the file and in the target. -/
def native (name : String) : Bool :=
  ["x","sx","rz","cz","barrier","reset","measure"].contains name

/-- `angles` pairs each exact angle with its decimal. The pairs are untrusted:
    the comparison of the complete text fails if they are not those of the file.
    `rules` is the version of the rules for the branch structure of the file. -/
def check (p : Target.Program) (angles : List (String × String)) (text : String)
    (rules : Nat := Routing.currentRules) : Result Document := do
  unless p.device == "kingston" && p.angleUnit == "radian" && p.flow.params.isEmpty do
    throw "expected a closed Kingston target in radians"
  let ns ← Routing.structuredFlow p.flow rules
  let plan ← schedule ns
  unless descending p.flow ns && follow p.flow ns plan (some (ns.size-1)) == some none do
    throw "invalid nesting of the structured output"
  let d ← document p.flow
  let table := Std.HashMap.ofList angles
  if let some (exact,written) := table.toList.find? fun (a,w) => !writes a w then
    throw s!"angle {written} differs from the target angle {exact}"
  unless p.flow.blocks.all (fun b => b.ops.all fun u =>
      native u.name && u.angles.all fun a => table.contains a) do
    throw "unexpected gate or missing angle in the Kingston target"
  unless d.render (fun a => table[a]?.getD "") plan == text do
    throw "the Kingston file differs from the text of the exact target"
  return d

end LLVQM.Target.Kingston.File
