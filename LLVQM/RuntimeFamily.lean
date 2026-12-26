import LLVQM.Family
import Lean.Elab.Command
import Lean.Compiler.ImplementedByAttr
import Lean.Util.CollectAxioms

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
    match Lean.Json.parse line >>= fromJson? (α := Option (List (List Bool))) with
    | .error msg => reject msg
    | .ok none => pure ()  -- backend rejected this instance
    | .ok (some shots) =>
      let mut decoded := #[]
      for bits in shots do
        match p.complete bits with
        | .error msg => return ← reject (if shots.length == 1 then msg else s!"shot {decoded.size}: {msg}")
        | .ok value => decoded := decoded.push (h.encode r value)
      send (Json.mkObj [("decoded", toJson decoded)])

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

private def trusted (module : Name) : Bool :=
  [`Init,`Lean,`Std].contains module.getRoot

/-- With `@[csimp]` on a proof of `@f = @g` the compiler calls `g` instead
    of `f`. A local attribute leaves no entry behind, so read every equality
    of two constants outside the trusted modules as such a replacement. -/
private def replacements (env : Environment) : NameMap (List (Name × Name)) := Id.run do
  let add (found : NameMap (List (Name × Name))) (info : ConstantInfo) :=
    match info.type.eq? with
    | some (_, .const f _, .const g _) => found.insert f ((g, info.name) :: (found.find? f).getD [])
    | _ => found
  let mut found := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless trusted name do found := data.constants.foldl add found
  return env.constants.foldStage2 (fun found _ info => add found info) found

/-- Check producer definitions, including user imports, before the host
    starts. Follow the code that the compiler uses, then the axioms behind
    the producer's proofs. Lean's compiler checks executability after erasure.
    The host loop, standard library and compiler itself are trusted. -/
private def checkProducer (env : Environment) (entry : Name) : CommandElabM Unit := do
  let replaced := replacements env
  let mut pending := [entry]
  let mut roots := [entry]
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    for (code, proof) in (replaced.find? name).getD [] do
      pending := code :: proof :: pending
      roots := proof :: roots
    if let some idx := env.getModuleIdxFor? name then
      if trusted env.header.moduleNames[idx.toNat]! then continue
    let some info := env.find? name | continue
    if info.isTheorem then continue
    -- Lean generates this runtime projection for inductive types.
    if let .str parent "ctorIdx" := name then
      if let some (.inductInfo _) := env.find? parent then continue
    -- Lean compiles a recursive function from a generated companion with the
    -- partial flag. A partial function itself is opaque to the kernel. Any
    -- other companion was declared by hand and is unrelated to the kernel term.
    let companion := env.find? (Compiler.mkUnsafeRecName name)
    let otherBody := companion.any fun c => (info matches .opaqueInfo _) || !c.isPartial
    -- An initializer replaces the value at startup with the result of an IO action.
    if info.isPartial || otherBody || info.isUnsafe || isExtern env name || hasInitAttr env name ||
        (Compiler.implementedByAttr.getParam? env name).isSome then
      throwError "qJIT needs a total Lean producer, unsupported definition '{name}'"
    if let some body := (companion.getD info).value? (allowOpaque := true) then
      let used := body.getUsedConstants.map fun c => (Compiler.isUnsafeRecName? c).getD c
      pending := used.toList ++ pending
  for root in roots do
    let extra := (← collectAxioms root).filter fun a =>
      !([``propext, ``Classical.choice, ``Quot.sound].contains a)
    unless extra.isEmpty do
      -- Lean has already reported the error behind a synthetic sorry.
      let body (n : Name) := (env.find? n).bind (·.value? (allowOpaque := true))
      if seen.any fun n => (body n).any (·.hasSyntheticSorry) then throwAbortCommand
      throwError "qJIT needs a producer without sorry, native_decide or axioms of its own, \
        '{root}' depends on {extra.toList}"

elab "#llvqm_host " host:ident : command => do
  let entry ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo host
  checkProducer (← getEnv) entry
  let main := mkIdent `main
  elabCommand (← `(def $main : IO Unit := LLVQM.QJIT.Host.serve $host))

end LLVQM.QJIT
