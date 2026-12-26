import LLVQM.Target.H2
import LLVQM.Target.KingstonFile

/-! The LLVM assembly text behind an H2 file. The checker writes the expected
    module itself, from the exact target, and compares it with the text that
    is assembled into the published bitcode. Only the decimal for each exact
    angle is proposed from outside. No LLVM tool or parser is involved. -/
namespace LLVQM.Target.H2.File
open IR

/-- A call of `@__quantum__qis__key`. The angles are exact. Wires and results
    are static addresses. -/
structure Call where
  key : String
  angles : List String := []
  wires : List Nat := []
  result : Option Nat := none

/-- The end of a block. `record` declares the public bits in order. Its
    negative entries stand for the constants, -1 for zero and -2 for one. -/
inductive Last where
  | jump (to : Nat)
  | test (result yes no : Nat)
  | record (bits : List Int)

/-- The basic block `b` followed by its label. -/
structure Region where
  label : Nat
  calls : List Call
  last : Last

/-- The module, with the blocks in the order of the text. -/
structure Module where
  qubits : Nat
  results : Nat
  width : Nat
  entry : Nat
  regions : List Region

/-! ## From the target to the module -/

def call (u : Op) : Call :=
  let key := match u.name with
    | "cx" => "cnot__body"
    | "sdg" => "s__adj"
    | "tdg" => "t__adj"
    | "measure" => "mz__body"
    | "barrier" => s!"barrier{u.wires.length}__body"
    | name => name ++ "__body"
  ⟨key, u.angles, u.wires, if u.name = "measure" then some u.slot else none⟩

/-- The gates that the intrinsics stand for. -/
def gates : List (String × String) :=
  [("x__body","x"), ("y__body","y"), ("z__body","z"), ("h__body","h"), ("s__body","s"),
   ("s__adj","sdg"), ("t__body","t"), ("t__adj","tdg"), ("rx__body","rx"), ("ry__body","ry"),
   ("rz__body","rz"), ("cnot__body","cx"), ("cz__body","cz"), ("reset__body","reset")]

/-- The operation that a call stands for. This does not use `call`. -/
def Call.meaning (c : Call) : Option Op :=
  match c.result with
  | some r => if c.key = "mz__body" then some ⟨"measure", c.wires, c.angles, r⟩ else none
  | none =>
    if c.key = s!"barrier{c.wires.length}__body" then some ⟨"barrier", c.wires, c.angles, 0⟩
    else (gates.lookup c.key).map fun name => ⟨name, c.wires, c.angles, 0⟩

def last (b : Block) : Last :=
  if b.test = -1 then .record b.output
  else if b.test = -2 then .jump b.one
  else .test b.test.toNat b.one b.zero

def Module.of (g : Flow) : Module where
  qubits := g.qubits
  results := (addresses g).length
  width := g.width
  entry := g.blocks.size-1
  regions := (List.range g.blocks.size).reverse.map fun i =>
    let b := g.blocks[i]?.getD {}
    ⟨i, b.ops.map call, last b⟩

/-! ## From the module to its text -/

/-- One call line. Each argument has a type and a value. -/
structure Line where
  key : String
  args : List (String × String)
  /-- The name of the Boolean that the call returns. -/
  target : Option String := none

def pointer (address : Nat) : String × String :=
  ("ptr", if address = 0 then "null" else s!"inttoptr (i64 {address} to ptr)")

def Line.text (l : Line) : String :=
  let args := String.intercalate ", " (l.args.map fun (type,value) => type ++ " " ++ value)
  match l.target with
  | some name => s!"  {name} = call i1 @__quantum__{l.key}({args})\n"
  | none => s!"  call void @__quantum__{l.key}({args})\n"

def Line.declaration (l : Line) : String :=
  let type := if l.target.isSome then "i1" else "void"
  let mark := if l.key == "qis__mz__body" || l.key == "qis__reset__body" then " #1" else ""
  s!"declare {type} @__quantum__{l.key}({String.intercalate ", " (l.args.map Prod.fst)}){mark}\n"

/-- `write` gives the decimal for each exact angle. -/
def Call.line (write : String → String) (c : Call) : Line where
  key := "qis__" ++ c.key
  args := c.angles.map (fun a => ("double", write a)) ++ c.wires.map pointer ++
    (c.result.map pointer).toList

def Region.lines (write : String → String) (width : Nat) (r : Region) : List Line :=
  r.calls.map (Call.line write) ++ match r.last with
    | .jump _ => []
    | .test s _ _ => [⟨"rt__read_result", [pointer s], some s!"%m{r.label}"⟩]
    | .record bits =>
      ⟨"rt__array_record_output", [("i64", toString width), ("ptr", s!"@exit{r.label}")], none⟩ ::
      bits.zipIdx.map fun (x,j) =>
        let name := ("ptr", s!"@exit{r.label}_{j}")
        if x < 0 then ⟨"rt__bool_record_output", [("i1", if x = -2 then "1" else "0"), name], none⟩
        else ⟨"rt__result_record_output", [pointer x.toNat, name], none⟩

def Region.branch (r : Region) : String :=
  match r.last with
  | .jump to => s!"  br label %b{to}\n"
  | .test _ yes no => s!"  br i1 %m{r.label}, label %b{yes}, label %b{no}\n"
  | .record _ => "  br label %exit\n"

/-- The strings that name the output array of a return and its bits. -/
def Region.names (width : Nat) (r : Region) : List String :=
  match r.last with
  | .record _ => s!"exit{r.label}" :: (List.range width).map fun j => s!"exit{r.label}_{j}"
  | _ => []

def label (name : String) : String :=
  s!"@{name} = internal constant [{name.length+1} x i8] c\"{name}\\00\"\n"

/-- Keep the first of equal lines. -/
def distinct (xs : List String) : List String :=
  (xs.foldl (init := (([] : List String), ({} : Std.HashSet String))) fun (out,seen) x =>
    if seen.contains x then (out,seen) else (x :: out, seen.insert x)).1.reverse

def flags : String :=
  "!llvm.module.flags = !{!0, !1, !2, !3, !4, !5}\n\
   !0 = !{i32 1, !\"qir_major_version\", i32 2}\n\
   !1 = !{i32 7, !\"qir_minor_version\", i32 0}\n\
   !2 = !{i32 1, !\"dynamic_qubit_management\", i1 false}\n\
   !3 = !{i32 1, !\"dynamic_result_management\", i1 false}\n\
   !4 = !{i32 1, !\"backwards_branching\", i2 0}\n\
   !5 = !{i32 1, !\"multiple_return_points\", i1 false}\n"

def Module.render (m : Module) (write : String → String) : String :=
  let start : Line := ⟨"rt__initialize", [("ptr","null")], none⟩
  let out := m.regions.reverse.foldl (init := "") fun out r =>
    (r.names m.width).foldl (fun out name => out ++ label name) out
  let out := out ++ "\ndefine i64 @main() #0 {\nentry:\n" ++ start.text ++ s!"  br label %b{m.entry}\n"
  let out := m.regions.foldl (init := out) fun out r =>
    ((r.lines write m.width).foldl (fun out l => out ++ l.text) (out ++ s!"b{r.label}:\n")) ++ r.branch
  let out := out ++ "exit:\n  ret i64 0\n}\n\n"
  let calls := start :: m.regions.flatMap (Region.lines write m.width)
  let out := (distinct (calls.map Line.declaration)).foldl (· ++ ·) out
  out ++ "\nattributes #0 = { \"entry_point\" \"qir_profiles\"=\"adaptive_profile\" " ++
    "\"output_labeling_schema\"=\"llvqm\" " ++
    s!"\"required_num_qubits\"=\"{m.qubits}\" \"required_num_results\"=\"{m.results}\" }\n" ++
    "attributes #1 = { \"irreversible\" }\n" ++ flags

/-! ## The check -/

/-- There is an entry, each call has the meaning of its operation, and branches
    go to blocks with a smaller label. -/
def supported (g : Flow) : Bool :=
  !g.blocks.isEmpty && g.blocks.toList.zipIdx.all fun (b,i) =>
    b.ops.all (fun u => (call u).meaning == some u) &&
    (b.test == -1 || ((b.test == -2 || 0 ≤ b.test) && b.one < i && b.zero < i))

/-- `angles` pairs each exact angle with its decimal. The pairs are untrusted:
    the comparison of the complete text fails if they are not those of the text. -/
def check (p : Target.Program) (angles : List (String × String)) (text : String) :
    Result Module := do
  unless p.device == "h2" && p.angleUnit == "radian" && p.flow.params.isEmpty do
    throw "expected a closed H2 target in radians"
  p.flow.check
  unless supported p.flow do throw "unexpected gate or edge in the H2 target"
  let m := Module.of p.flow
  unless addresses p.flow == List.range m.results do throw "invalid H2 result allocation"
  let table := Std.HashMap.ofList angles
  if let some (exact,written) := table.toList.find? fun (a,w) => !Kingston.File.writes a w then
    throw s!"angle {written} differs from the target angle {exact}"
  unless p.flow.blocks.all (fun b => b.ops.all fun u => u.angles.all fun a => table.contains a) do
    throw "missing angle in the H2 target"
  unless m.render (fun a => table[a]?.getD "") == text do
    throw "the H2 module differs from the text of the exact target"
  return m

end LLVQM.Target.H2.File
