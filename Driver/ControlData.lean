import Driver.ControlPass
import Driver.ControlQIR

/-! Constructors shared by data-only version 2 readers. Every imported
program is checked at the portable IR boundary before use. -/
namespace LLVQM.CLI.ControlData
open Lean

def ref (name : String) := Json.mkObj [("ref", .str name)]
def bit (b : Bool) := Json.mkObj [("bool", .bool b)]
def nat (n : Nat) : IO Json := do
  require (n < 2^64) "expected a bool or a uint64 literal"
  return Json.mkObj [("nat", .str (toString n))]

def param (name : String) (isNat : Bool) :=
  Json.mkObj [("name",.str name),("type",.str (if isNat then "Nat" else "Bool"))]

def op (kind : String) (fields : List (String × Json) := []) :=
  Json.mkObj (("op",.str kind) :: fields)

def compute (name dest : String) (args : Array Json) :=
  op name [("out",.str dest),("args",.arr args)]

def edge (dst : Nat) (args : Array Json) := Json.mkObj [("target",toJson dst),("args",.arr args)]
def jump (e : Json) := op "jump" [("edge",e)]
def branch (test yes no : Json) := op "br" [("cond",test),("one",yes),("zero",no)]
def done (bits : Array Json) := op "return" [("bits",.arr bits)]
def block (id : Nat) (params ops : Array Json) (term : Json) :=
  Json.mkObj [("id",toJson id),("params",.arr params),("ops",.arr ops),("term",term)]

def program (wires : Nat) (regs : Json) (blocks : Array Json) (inputs : Array Json := #[])
    (angles : Array String := #[]) : Json :=
  updateFields (circuitFlow wires blocks 0 angles) [("format",.str "llvqm.ir/2"),("registers",regs),
    ("inputs",.arr inputs),("entry",toJson 0)]

private def addTest (used : Std.HashSet String) (ops : Array Json) (kind : String)
    (args : Array Json) : Std.HashSet String × Array Json × Json := Id.run do
  let mut i := ops.size
  while used.contains s!"range{i}" do i := i+1
  let x := s!"range{i}"
  return (used.insert x,ops.push (compute kind x args),ref x)

/-- Enforce external unsigned port widths before executing any imported effects. -/
def guardPorts (r : Runtime) (ir : Json) (ports : Array (String × Nat)) : IO Json := do
  if ports.isEmpty then return ir
  let inputs := array ir "inputs"
  let mut used := Std.HashSet.ofArray (inputs.map (string · "name"))
  let mut ops := #[]
  let mut tests := #[]
  for (name,bits) in ports do
    let (names,added,t) := addTest used ops "lt" #[← nat (2^bits-1),ref name]
    used := names
    ops := added
    tests := tests.push t
  let mut bad := tests[0]!
  for x in tests.extract 1 tests.size do
    let (names,added,t) := addTest used ops "or" #[bad,x]
    used := names
    ops := added
    bad := t
  let blocks := array ir "blocks"
  let i := blocks.size
  let args := inputs.map fun p => ref (string p "name")
  let guard := block i inputs ops (branch bad (edge (i+1) #[]) (edge 0 args))
  let failure := block (i+1) #[] #[] (op "fail" [("message",.str "input exceeds port width")])
  r.control (updateFields ir [("entry",toJson i),("blocks",.arr (blocks ++ #[guard,failure]))]).compress false

def checkWidths (r : Runtime) (ir : Json) (width : Nat := 64) : IO Unit := do
  if (array ir "blocks").any fun b => (array b "ops").any (fun x => ["add","mul"].contains (opName x)) then
    discard <| ControlIR.plan r ir "qasm" [] (Json.mkObj []) (some width)

end LLVQM.CLI.ControlData
