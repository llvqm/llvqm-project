import Driver.QIR

/-! Adaptive QIR 2 for checked control flow. A distinct edge block for
each arm preserves simultaneous parameter assignment even when both
successors have the same destination. -/
namespace LLVQM.CLI.ControlIR
open Lean

def plan (r : Runtime) (ir : Json) (target : String) (bindings : IR.Bindings) (inputs : Json)
    (inputBits : Option Nat := none) : IO Json := do
  require inputs.getObj?.isOk "expected a JSON object of control inputs"
  require (inputBits.all fun n => n >= 1 && n <= 64) "input bits must be between 1 and 64"
  let request := Json.mkObj [("program",ir), ("inputs",inputs), ("inputBits",toJson inputBits),
    ("target", .str target), ("bindings",toJson bindings)]
  let checked ← r.checker #["--plan2"] request.compress
  require (string checked "format" == target) "control backend format mismatch"
  return checked

structure Locals where
  types : Std.HashMap String Bool := {}
  order : Array String := #[]
  deriving Inhabited

def Locals.isNat (l : Locals) (arg : Json) : Bool :=
  if let .str ref := field arg "ref" then l.types.getD ref false else (arg.getObjVal? "nat").isOk

def Locals.add (l : Locals) (name : String) (nat : Bool) : Locals :=
  {order := l.order.push name, types := l.types.insert name nat}

def locals (block : Json) : Locals := Id.run do
  let mut result : Locals := {}
  for p in array block "params" do result := result.add (string p "name") (string p "type" == "Nat")
  for op in array block "ops" do
    let .str dest := field op "out" | continue
    let kind := string op "op"
    let nat := ["add","mul","guardSub","minSub"].contains kind ||
      (["choose","mux"].contains kind && result.isNat (array op "args")[1]!)
    result := result.add dest nat
  return result

def ids (blocks : Array Json) : Std.HashMap Nat Nat :=
  Std.HashMap.ofArray (blocks.mapIdx fun i b => (number b "id", i))

private def loopFlag (ir : Json) : Nat := if (costOf ir).worst.isSome then 0 else 3

abbrev Names := Std.HashMap String String
abbrev Phi := Array (String × Array String)

private def phi (args : Phi) (i : Nat) :=
  String.intercalate ", " (args.toList.map fun (pred,xs) => s!"[ {xs[i]!}, %{pred} ]")

private def operand (names : Names) (arg : Json) : String :=
  if let .str ref := field arg "ref" then names[ref]!
  else if let .str nat := field arg "nat" then nat
  else if boolean arg "bool" then "1" else "0"

private def instruction (w : QIR.Writer) (scope : Locals) (vars : Names) (op : Json)
    (result : Nat) : IO QIR.Writer := do
  let kind := string op "op"
  if kind == "measure" then
    let w := w.call (QIR.qis "measure") #[QIR.handle (number op "wire"), QIR.handle result]
    return w.call (QIR.rt ++ "read_result") #[QIR.handle result] vars[string op "out"]!
  if !(op.getObjVal? "out").isOk then
    let wires := opWires op
    let name := if kind == "barrier" then s!"barrier_{wires.size}" else opName op
    let args ← (strings op "angles").mapM fun angle => do
      pure ("double " ++ scientific (← doubleValue angle))
    return w.call (QIR.qis name) (args ++ wires.map QIR.handle)
  let dest := vars[string op "out"]!
  let args := array op "args"
  let xs := args.map (operand vars)
  let ty := if scope.isNat args.back! then "i64" else "i1"
  let mut w := w
  let rhs ← match kind with
    | "xorTrue" => pure s!"xor i1 {xs[0]!}, true"
    | "mux" => pure s!"select i1 {xs[0]!}, {ty} {xs[1]!}, {ty} {xs[2]!}"
    | "minSub" => do
      w := w.add s!"  {dest}_lt = icmp ult i64 {xs[0]!}, {xs[1]!}"
      w := w.add s!"  {dest}_min = select i1 {dest}_lt, i64 {xs[0]!}, i64 {xs[1]!}"
      pure s!"sub i64 {xs[0]!}, {dest}_min"
    | _ =>
      let opcode := match kind with
        | "eq" => "icmp eq" | "lt" => "icmp ult" | _ => kind
      pure s!"{opcode} {ty} {xs[0]!}, {xs[1]!}"
  return w.add s!"  {dest} = {rhs}"

private def footer (ir : Json) (slots : Nat) (multi : Bool) : Array String :=
  let base := QIR.footer ir false
  let attrs := base[0]!.replace ("\"required_num_results\"=\"" ++ toString (CLI.slots ir) ++ "\"")
    ("\"required_num_results\"=\"" ++ toString slots ++ "\"")
  #[attrs, base[1]!, "!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}"] ++
    base.extract 3 7 ++ #["!4 = !{i32 5, !\"int_computations\", !9}",
      "!5 = !{i32 1, !\"backwards_branching\", i2 " ++ toString (loopFlag ir) ++ "}",
      "!6 = !{i32 1, !\"multiple_return_points\", i1 " ++ toString multi ++ "}",
      "!7 = !{i32 1, !\"multiple_target_branching\", i1 false}",
      "!8 = !{i32 1, !\"ir_functions\", i1 false}", "!9 = !{!\"i1\", !\"i64\"}"]

def render (ir inputs : Json) (interactive := false) : IO String := do
  let blocks := array ir "blocks"
  let labels := ids blocks
  let entry := labels[number ir "entry"]!
  let scopes := blocks.map locals
  let names : Array Names := scopes.mapIdx fun i scope =>
    Std.HashMap.ofArray (scope.order.mapIdx fun j name => (name,s!"%v{i}_{j}"))
  let count := outputWidth ir
  let initial := (array ir "inputs").map fun p =>
    match field inputs (string p "name") with
    | .str n => n
    | .bool true => "1"
    | _ => "0"
  let mut incoming : Array Phi := (Array.replicate blocks.size #[]).set! entry #[("entry", initial)]
  let mut edges := #[]
  for b in blocks, i in [:blocks.size] do
    for key in ["edge","one","zero"] do
      let some edge := ((field b "term").getObjVal? key).toOption | continue
      let dest := labels[number edge "target"]!
      let label := string edge "via" ++ toString i
      let args := (array edge "args").map (operand names[i]!)
      incoming := incoming.modify dest (·.push (label,args))
      edges := edges ++ #[label ++ ":",s!"  br label %b{dest}"]
  let mut w : QIR.Writer := {lines := #["; llvqm.registers " ++ QIR.registers ir]}
  for k in [:count+1] do
    let label := if k == 0 then "out" else "out" ++ toString (k-1)
    w := w.add s!"@{label} = internal constant [{label.length+1} x i8] c\"{label}\\00\""
  w := ((w.add "").add "define i64 @main() #0 {").add "entry:"
  w := w.call (QIR.rt ++ "initialize") #["ptr null"]
  w := w.add s!"  br label %b{entry}"
  let mut results := 0
  let mut returns : Phi := #[]
  let mut failed := false
  for block in blocks, i in [:blocks.size] do
    w := w.add s!"b{i}:"
    let vars := names[i]!
    for p in array block "params", j in [: (array block "params").size] do
      let ty := if string p "type" == "Nat" then "i64" else "i1"
      w := w.add s!"  {vars[string p "name"]!} = phi {ty} {phi incoming[i]! j}"
    let ops := array block "ops"
    for op in ops, j in [:ops.size] do
      if interactive then w := w.call "llvqm_tick" #[s!"i64 {i}",s!"i64 {j}"]
      w ← instruction w scopes[i]! vars op results
      if string op "op" == "measure" then results := results+1
    let t := field block "term"
    let kind := string t "op"
    if interactive then
      w := w.call "llvqm_tick" #[s!"i64 {i}",s!"i64 {ops.size}"]
      if kind == "br" then w := w.call "llvqm_branch" #["i1 " ++ operand vars (field t "cond")]
    match kind with
    | "jump" => w := w.add s!"  br label %edge{i}"
    | "br" => w := w.add s!"  br i1 {operand vars (field t "cond")}, label %one{i}, label %zero{i}"
    | "return" =>
      returns := returns.push (s!"b{i}",(array t "bits").map (operand vars))
      w := w.add "  br label %success"
    | _ => failed := true; w := w.add "  br label %failure"
  w := {w with lines := w.lines ++ edges}
  if failed then w := (w.add "failure:").add "  ret i64 1"
  if !returns.isEmpty then
    w := w.add "success:"
    for j in [:count] do w := w.add s!"  %bit{j} = phi i1 {phi returns j}"
    w := w.call (QIR.rt ++ "array_record_output") #[s!"i64 {count}","ptr @out"]
    for j in [:count] do w := w.call (QIR.rt ++ "bool_record_output") #[s!"i1 %bit{j}",s!"ptr @out{j}"]
    w := w.add "  ret i64 0"
  let lines := w.lines ++ #["}",""] ++ w.declarations ++ #[""] ++ footer ir results (failed && !returns.isEmpty)
  return String.intercalate "\n" lines.toList ++ "\n"

end LLVQM.CLI.ControlIR
