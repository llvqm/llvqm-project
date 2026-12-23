import LLVQM.DSL
import Lean.Elab.SyntheticMVars
import Lean.Compiler.ImplementedByAttr
import Lean.Util.FoldConsts

/-! LLC 1 shares the LLQ circuit type and public bit encoding. A successful
    computation ends in a value; there is no state vector or sample stream. -/
namespace LLVQM.LLC

/-- Value-level check. The source and term frontends also inspect definitions
    before evaluation to catch quantum operations in unselected branches. -/
def evaluate {α} [Readout α] (c : Circuit α) : Result α :=
  match c with
  | .done a => .ok a
  | .fail msg => .error msg
  | _ => .error "LLC 1: quantum operation in classical circuit"

/-- LLCIR 1 is a refinement of an already validated LLQIR 1 value. -/
def checkIR (p : Checked) : Result Checked := do
  let f := p.flow
  unless f.qubits == 0 do throw "LLCIR 1: expected zero qubits"
  unless f.params.isEmpty && f.coefficients == ({} : Coefficients) do
    throw "LLCIR 1: expected no parameters and default coefficients"
  let [b] := f.blocks.toList | throw "LLCIR 1: expected one return block"
  unless b.ops.isEmpty do throw "LLCIR 1: instructions are forbidden"
  -- Flow.validate already checks targets, widths and register names.
  unless b.test == -1 && b.output.all (fun v => v == -1 || v == -2) do
    throw "LLCIR 1: expected constant output"
  return p

def readIR (text : String) : Result Checked := do
  checkIR (← LLVQM.readIR text)

def compile {α} [Readout α] (c : Circuit α) : Result Checked := do
  let a ← evaluate c
  -- Reuse LLQ's constant lowering, including register layout and limits.
  checkIR (← LLVQM.compile (.done a))

open Lean Elab Term

/-- Follow resolved dependencies, including user imports and instance bodies.
    The shared Circuit monad handles quantum constructors internally; it is a
    trusted primitive, as are the library's classical readout operations. -/
def checkConstants (env : Environment) (roots : List Name) : Except String Unit := do
  let mut pending := roots
  let mut seen : NameSet := {}
  while let n :: rest := pending do
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if [`Init, `Lean, `Std].contains mod.getRoot then continue
      if mod.getRoot == `LLVQM then
        if [``Circuit, ``Circuit.done, ``Circuit.fail, ``Circuit.instMonad, ``Circuit.bind,
            ``Result, ``Checked, ``LLVQM.LLC.compile, ``evaluate].contains n ||
            (``Readout).isPrefixOf n then
          continue
        throw s!"LLC 1: quantum or unsupported LLVQM operation '{n}'"
    let some info := env.find? n | throw s!"LLC 1: unknown declaration '{n}'"
    -- Lean generates the tag projection and its implementation for inductives.
    let tag := match n with | .str p "_impl" => p | _ => n
    if let .str parent "ctorIdx" := tag then
      if let some (.inductInfo _) := env.find? parent then continue
    -- Lean marks the executable companion of a total recursive definition
    -- as partial. Traverse it too, without admitting user-written partials.
    let recursiveBody := (Compiler.isUnsafeRecName? n).any fun parent =>
      (env.find? parent).any fun c => c matches .defnInfo { safety := .safe, .. }
    if info.isUnsafe || (info.isPartial && !recursiveBody) || isExtern env n ||
        (Compiler.implementedByAttr.getParam? env n).isSome then
      throw s!"LLC 1: cannot inspect '{n}'"
    let companion := Compiler.mkUnsafeRecName n
    if env.contains companion then pending := companion :: pending
    pending := info.type.getUsedConstants.toList ++ pending
    if let some body := info.value? (allowOpaque := true) then
      pending := body.getUsedConstants.toList ++ pending

/-- Check the argument as an expression, before an if can discard a branch. -/
elab "LLVQM.runClassical " c:term:max : term => do
  let e ← elabTerm (← `(LLVQM.LLC.evaluate $c)) none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if let .error msg := checkConstants (← getEnv) e.getUsedConstants.toList then
    throwErrorAt c msg
  return e

end LLVQM.LLC
