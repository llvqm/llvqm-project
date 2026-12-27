import Lean.Elab.BuiltinCommand
import Lean.DeclarationRange
import Lean.AddDecl

/-! Index one translation unit while its source scopes still exist. Only
    declaration names and types cross this interface, never evaluated terms.
    Imported modules do not contribute to the current module's defaults. -/
namespace LLVQM.Object
open Lean Elab Command

/-- Keep records across commands and namespace boundaries as kernel-checked
    string literals. `addDecl` does not generate C for these intermediate
    records, or require a global initializer in the frontend. -/
private def row (env : Environment) (kind : Name) (i : Nat) : Name :=
  .num (`LLVQM.ABI.Rows ++ env.mainModule ++ kind) i

private def nextIndex (env : Environment) (kind : Name) : Nat := Id.run do
  let mut i := 0
  while env.contains (row env kind i) do i := i + 1
  return i

def record (kind : Name) (value : Json) : CommandElabM Unit := do
  let env ← getEnv
  let name := row env kind (nextIndex env kind)
  liftCoreM <| addDecl (.defnDecl {
    name, levelParams := [], type := mkConst ``String, value := mkStrLit value.compress,
    hints := .opaque, safety := .safe })

private def rows (env : Environment) (kind : Name) : CommandElabM (Array Json) := do
  let mut a := #[]
  while let some decl := env.find? (row env kind a.size) do
    let some (.lit (.strVal s)) := decl.value? | throwError "invalid object record"
    let .ok value := Json.parse s | throwError "invalid object record"
    a := a.push value
  return a

def emitting : IO Bool := return (← IO.getEnv "LLVQM_EMIT_OBJECT").isSome

def parts (name : Name) : List String := name.components.map (·.getString!)

private def range (p q : Position) (offset := 0) : Json := Json.mkObj [
  ("line", toJson (p.line-offset)), ("column", toJson (p.column+1)),
  ("endLine", toJson (q.line-offset)), ("endColumn", toJson (q.column+1))]

def site (ref : Syntax) : CommandElabM Json := do
  let map ← getFileMap
  let start := ref.getPos?.getD 0
  let offset := if (← IO.getEnv "LLVQM_EMIT_OBJECT") == some "lean" then 1 else 0
  return range (map.toPosition start) (map.toPosition (ref.getTailPos?.getD start)) offset

def typeText (ty : Expr) : MetaM String := withOptions (pp.fullNames.set · true) do
  return (← Meta.ppExpr ty).pretty 120

private def owner (env : Environment) (id : Name) : Name :=
  if let some idx := env.getModuleIdxFor? id then env.header.moduleNames[idx.toNat]!
  else env.mainModule

/-- Record the resolved Lean constant, including its defining module. A
    source spelling or a function type alone cannot identify a callback. -/
def hostRef (ref : Syntax) (info : ConstantInfo) : CommandElabM Json := do
  return Json.mkObj [
    ("module", toJson (parts (owner (← getEnv) info.name))),
    ("name", toJson info.name.toString), ("type", toJson (← liftTermElabM (typeText info.type))),
    ("label", toJson ref.getId.toString), ("range", ← site ref)]

def nextName (kind : String) : CommandElabM Name := do
  let i := nextIndex (← getEnv) `entry
  return `LLVQM.ABI.Entries ++ (← getMainModule) ++ Name.mkSimple s!"{kind}{i}"

/-- A separate thunk captures private names, local notation, instances and
    configuration in the original scope. Keep even an unused entry lazy. -/
def deferEntry (ref : Syntax) (kind : String) (call : Term)
    (target selection : Option String := none) : CommandElabM Unit := withRef ref do
  let name ← nextName "entry"
  let id := mkIdentFrom ref (`_root_ ++ name)
  elabCommand (← `(def $id (_ : Unit) : IO Unit := $call))
  let entry := Json.mkObj [("kind", toJson kind), ("symbol", toJson name.toString),
    ("range", ← site ref), ("target", toJson target), ("selection", toJson selection)]
  record `entry entry

/-- The preflight reader only accepts the resulting literal string. The
    same data is mirrored outside Lean for readers without the SDK. -/
elab "#llvqm_object_index" : command => do
  let some dialect ← IO.getEnv "LLVQM_EMIT_OBJECT" | throwError "expected an object build"
  let env ← getEnv
  let names := env.constants.foldStage2 (fun ns name _ =>
    if name.isInternal || isPrivateName name || (`LLVQM.ABI).isPrefixOf name then ns
    else ns.push name) (#[] : Array Name)
  let mut decls := #[]
  for name in names.qsort Name.quickLt do
    let some loc ← findDeclarationRanges? name | continue
    let c ← getConstInfo name
    let ty ← liftTermElabM (typeText c.type)
    let used := c.type.getUsedConstants ++ (c.value?.map (·.getUsedConstants)).getD #[]
    let refs := (used.toList.eraseDups.mergeSort Name.quickLt).filterMap fun id =>
      let mod := owner env id
      if [`Init, `Lean, `Std, `LLVQM].contains mod.getRoot then none
      else some (Json.mkObj [("name", toJson id.toString), ("module", toJson (parts mod))])
    decls := decls.push (Json.mkObj [("name", toJson name.toString), ("type", toJson ty),
      ("references", toJson refs),
      ("range", range loc.range.pos loc.range.endPos (if dialect == "lean" then 1 else 0))])
  let mod ← getMainModule
  let doc := Json.mkObj [("module", toJson (parts mod)), ("dialect", toJson dialect),
    ("declarations", .arr decls), ("controls", .arr (← rows env `control)),
    ("entries", .arr (← rows env `entry))]
  let id := mkIdent (`_root_.LLVQM.ABI.Index ++ mod)
  elabCommand (← `(def $id : String := $(quote doc.compress)))

end LLVQM.Object
