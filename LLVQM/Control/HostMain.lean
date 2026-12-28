import LLVQM.Control.Standalone

/-! Link-time specializations of this driver refer to the real, closed Lean
    control definitions. The configuration contains only their arguments
    and the checked plan edits. It cannot supply a callback. -/
open LLVQM.Control

@[extern "llvqm_host_initialize"]
private opaque initializeRoots : IO Unit

builtin_initialize initializeRoots

@[extern "llvqm_host_definitions"]
private opaque definitions (acc : Array Source.Fn) : Array Source.Fn

@[extern "llvqm_host_config"]
private opaque config (_ : Unit) : String

private structure Config where
  classical : Bool
  entry : String
  arguments : List Lean.Json
  limit : Nat
  edits : String
  bindings : LLVQM.IR.Bindings
  size : Nat
  prelude : String
  deriving Lean.FromJson

private def argument : Lean.Json → Except String Source.Argument
  | .bool b => return .constant (.bool b)
  | .str s => do
    let some n := s.toNat? | throw "invalid Nat in host selection"
    return .constant (.nat n)
  | p => return .port (← Lean.fromJson? p)

def main (args : List String) : IO UInt32 := do
  let cfg : Config ← IO.ofExcept (Lean.Json.parse (config ()) >>= Lean.fromJson?)
  let selected := Source.Entry.mk cfg.entry (← IO.ofExcept (cfg.arguments.mapM argument))
  let program := Source.lower cfg.classical (definitions #[]).toList selected
  Standalone.run program args cfg.limit cfg.edits (some cfg.size) cfg.prelude cfg.bindings
