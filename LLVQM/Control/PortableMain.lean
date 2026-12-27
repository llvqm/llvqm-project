import LLVQM.Control.Standalone

/-! The portable driver has no imports from the program being linked.
    Lake generates its C once for the SDK. The linker supplies two UTF-8
    strings in the same translation unit, including for full host LTO. -/

@[extern "llvqm_control_data"]
private opaque embedded (field : UInt32) : String

def main (args : List String) : IO UInt32 := do
  let (bindings, limit) : LLVQM.IR.Bindings × Nat ←
    IO.ofExcept (Lean.Json.parse (embedded 1) >>= Lean.fromJson?)
  LLVQM.Control.Standalone.runData (embedded 0) bindings limit args
