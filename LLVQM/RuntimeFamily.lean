import LLVQM.Family
import Lean.Elab.Command
import Lean.Compiler.ImplementedByAttr

/-! Runtime specialization of an open, trusted family. Only the closed
    checked flow crosses the native boundary. Type indices and decoders
    stay in the Lean host for the whole request. -/
namespace LLVQM.QJIT
open Lean (Json toJson fromJson?)

universe u v w

/-- A finite coefficient domain or the directed union of the dyadic stages. -/
inductive Domain where
  | finite (bound : Nat)
  | limit
  deriving DecidableEq

def Domain.contains : Domain → Nat → Prop
  | .finite j, k => k ≤ j
  | .limit, _ => True

def Domain.label : Domain → String
  | .finite k => s!"R{k}"
  | .limit => "Rinf"

/-- The selected model and the stage of this instance are independent.
    Gate membership in the stage is checked on the actual compiled flow. -/
structure Stage where
  model : Domain
  k : Nat
  lower : 3 ≤ k
  within : model.contains k

def Stage.config (s : Stage) : Config := {coefficients := .dyadic s.k}

/-- Erased evidence cannot supply a runtime value. A concrete value may
    be justified by an equality involving noncomputable objects. -/
inductive Evidence {α : Type u} (P : α → Prop) where
  | supplied (value : α) (valid : P value)
  | existence (h : ∃ x, P x)

def Evidence.require {α : Type u} {P : α → Prop} (what : String) :
    Evidence P → Except String {x // P x}
  | .supplied value ok => .ok ⟨value,ok⟩
  | .existence _ => .error s!"qJIT needs an executable {what}, got only existence evidence"

structure RuntimeFamily (sig : Signature.{u,v,w}) where
  generator : FamilyV1 sig
  realization : Request sig → Stage

variable {sig : Signature.{u,v,w}}

/-- Require the producer's independent ordered reference on this path.
    `prepare` checks allocation, public width, readout, graph and all gates.
    The ordinary FamilyV1 entry point still permits unproved programs. -/
def RuntimeFamily.specialize (f : RuntimeFamily sig) (r : Request sig) :
    Except String (Prepared (sig.Output r.T r.n r.args)) :=
  match f.generator.reference r with
  | none => .error "qJIT requires a measured reference for this instance"
  | some _ => f.generator.prepare r (f.realization r).config

/-- Only the caller chooses the classical input format. A single selection
    fixes the erased type and all dependent arguments, up to final decoding. -/
structure Host (sig : Signature.{u,v,w}) where
  family : RuntimeFamily sig
  select : Json → Except String (Request sig)
  encode : (r : Request sig) → sig.Output r.T r.n r.args → Json

namespace Host

private def send (o : Json) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn ("llvqm.qjit/1 " ++ o.compress)
  out.flush

private def reject (msg : String) : IO Unit :=
  send (Json.mkObj [("error", toJson msg)])

private def runOne (h : Host sig) (r : Request sig) : IO Unit := do
  match h.family.specialize r with
  | .error msg => reject msg
  | .ok p =>
    let s := h.family.realization r
    send (Json.mkObj [
      ("model", toJson s.model.label), ("stage", toJson s.k), ("dataQubits", toJson r.n),
      ("workspace", toJson (h.family.generator.workspace r)),
      ("width", toJson (sig.width r.T r.n r.args)), ("ir", toJson p.program.flow)])
    let line ← (← IO.getStdin).getLine
    if line.isEmpty then return
    match Lean.Json.parse line >>= fromJson? (α := Option (List Bool)) with
    | .error msg => reject msg
    | .ok none => pure ()  -- backend rejected this instance
    | .ok (some bits) =>
      match p.complete bits with
      | .error msg => reject msg
      | .ok value => send (Json.mkObj [("decoded", h.encode r value)])

def serve (h : Host sig) : IO Unit := do
  send (Json.mkObj [("ready", toJson true)])
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match Lean.Json.parse line with
    | .error msg => reject msg
    | .ok input =>
      match h.select input with
      | .error msg => reject msg
      | .ok r => runOne h r

end Host
end LLVQM.QJIT

namespace LLVQM.QJIT
open Lean Elab Command

/-- Check producer definitions, including user imports, before the host
    starts. Lean's compiler checks executability after erasure. The host
    loop, standard library and compiler itself are trusted infrastructure. -/
private def checkProducer (env : Environment) (entry : Name) : CommandElabM Unit := do
  let mut pending := [entry]
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    if let some idx := env.getModuleIdxFor? name then
      let root := env.header.moduleNames[idx.toNat]!.getRoot
      if [`Init,`Lean,`Std].contains root then continue
    let some info := env.find? name | continue
    if info.isTheorem then continue
    -- Lean generates this runtime projection for inductive types.
    if let .str parent "ctorIdx" := name then
      if let some (.inductInfo _) := env.find? parent then continue
    -- A partial function is opaque to the kernel. Its executable
    -- companion carries the partial flag, even for imported definitions.
    let partialBody := (info matches .opaqueInfo _) &&
      (env.find? (Compiler.mkUnsafeRecName name)).any (·.isPartial)
    if info.isPartial || partialBody || info.isUnsafe || isExtern env name ||
        (Compiler.implementedByAttr.getParam? env name).isSome then
      throwError "qJIT needs a total Lean producer, unsupported definition '{name}'"
    if let some body := info.value? (allowOpaque := true) then
      pending := body.getUsedConstants.toList ++ pending

elab "#llvqm_host " host:ident : command => do
  let entry ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo host
  checkProducer (← getEnv) entry
  let main := mkIdent `main
  elabCommand (← `(def $main : IO Unit := LLVQM.QJIT.Host.serve $host))

end LLVQM.QJIT
