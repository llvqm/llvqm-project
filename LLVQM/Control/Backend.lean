import LLVQM.Control.Export

/-! Target control operations, before layout of textual identifiers and Qiskit
    objects. Only this module chooses branch arms and arithmetic expansions. -/
namespace LLVQM.Control.Backend
open Lean (Json toJson)

inductive Format where
  | qasm | qpy | qir | cudaq
  deriving DecidableEq, Repr, Lean.ToJson, Lean.FromJson

inductive ALU where
  | simple (op : Prim)
  | different | xorTrue
  | guardSub | minSub
  | choose | mux
  deriving DecidableEq, Repr

def lowerPrim : Format → Prim → ALU
  | .qir, .not => .xorTrue
  | .qir, .sub => .minSub
  | .qir, .select => .mux
  | .qir, op => .simple op
  | _, .xor => .different
  | _, .sub => .guardSub
  | _, .select => .choose
  | _, op => .simple op

inductive Action where
  | store (name : String) (op : ALU) (args : List Operand)
  | quantum (inst : Instruction)
  deriving DecidableEq, Repr

def action (fmt : Format) : Instruction → Action
  | .compute name op args => .store name (lowerPrim fmt op) args
  | inst => .quantum inst

inductive Arm where
  | edge | one | zero
  deriving DecidableEq, Repr, Lean.ToJson

/-- The QIR label is scoped by the predecessor block. A structured jump
    stages the complete vector before committing the destination frame. -/
inductive Transfer where
  | phi (arm : Arm) (dst : Nat) (columns : List Operand)
  | scratch (dst : Nat) (writes : List Operand)
  deriving DecidableEq, Repr

def transfer (fmt : Format) (arm : Arm) (e : Edge) : Transfer :=
  match fmt with
  | .qir => .phi arm e.target e.args
  | _ => .scratch e.target e.args

inductive Exit where
  | jump (dest : Transfer)
  | test (cond : Operand) (yes no : Transfer)
  | output (bits : List Operand)
  | abort (message : String)
  deriving DecidableEq, Repr

def exit (fmt : Format) : Terminator → Exit
  | .jump e => .jump (transfer fmt .edge e)
  | .br c y n => .test c (transfer fmt .one y) (transfer fmt .zero n)
  | .ret bits => .output bits
  | .fail msg => .abort msg

structure Case where
  id : Nat
  params : List Param
  ops : List Action
  term : Exit
  deriving DecidableEq, Repr

def lowerCase (fmt : Format) (b : Block) : Case :=
  ⟨b.id, b.params, b.ops.map (action fmt), exit fmt b.term⟩

structure Code where
  format : Format
  entry : Nat
  blocks : List Case
  inputs : List Param
  qubits : Nat
  params : List String
  registers : List Register

def compile (fmt : Format) (p : Program) : Code :=
  ⟨fmt, p.entry, p.blocks.toList.map (lowerCase fmt), p.inputs, p.qubits, p.params, p.registers⟩

instance : Lean.ToJson ALU where
  toJson
    | .simple op => toJson op
    | .different => .str "different"
    | .xorTrue => .str "xorTrue"
    | .guardSub => .str "guardSub"
    | .minSub => .str "minSub"
    | .choose => .str "choose"
    | .mux => .str "mux"

instance : Lean.ToJson Action where
  toJson
    | .store name op args => Json.mkObj [
        ("op", toJson op), ("out", .str name), ("args", toJson args)]
    | .quantum inst => toJson inst

instance : Lean.ToJson Transfer where
  toJson
    | .phi arm dst xs => Json.mkObj [
        ("via", toJson arm), ("target", toJson dst), ("args", toJson xs)]
    | .scratch dst xs => Json.mkObj [
        ("via", .str "scratch"), ("target", toJson dst), ("args", toJson xs)]

instance : Lean.ToJson Exit where
  toJson
    | .jump e => Json.mkObj [("op", .str "jump"), ("edge", toJson e)]
    | .test c y n => Json.mkObj [
        ("op", .str "br"), ("cond", toJson c), ("one", toJson y), ("zero", toJson n)]
    | .output bits => Json.mkObj [("op", .str "return"), ("bits", toJson bits)]
    | .abort msg => Json.mkObj [("op", .str "fail"), ("message", .str msg)]

deriving instance Lean.ToJson for Case, Code

def request (text : String) : Result String := do
  let obj ← parseDataJson text
  let fmt ← obj.getObjValAs? Format "target"
  let ready ← Export.readRequest obj
  let code := toJson (compile fmt ready.2.program)
  return (code.setObjVal! "classical" (toJson ready.1.program.isClassical)).compress

end LLVQM.Control.Backend
