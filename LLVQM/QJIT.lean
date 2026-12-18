import LLVQM.Simulator
import Lean.Util.Path

/-! Native execution consumes only checked, concrete flows. The Lean side
    owns the input type, dependent frame, decoding function and result type. -/
namespace LLVQM.QJIT

universe u v w

structure Prepared (α : Type w) where
  program : Checked
  decode : Vector Bool program.flow.width → Except String α

def Prepared.complete {α : Type w} (p : Prepared α) (bits : List Bool) : Except String α :=
  if h : bits.length = p.program.flow.width then p.decode ⟨bits.toArray, by simpa using h⟩
  else .error s!"native output width mismatch: {bits.length} bits"

def prepare {α : Type} [Readout α] (body : Circuit α) (cfg : Config := {}) :
    Result (Prepared α) := do
  let p ← compile body cfg
  return ⟨p, fun v => Readout.restore α v.toArray.toList⟩

private def executable : IO String := do
  if let some path ← IO.getEnv "LLVQM_BIN" then return path
  -- Lake places LLVQM.olean in <build>/lib/lean, alongside <build>/bin.
  let modulePath ← try pure (some (← Lean.findOLean `LLVQM)) catch _ => pure none
  if let some build := modulePath.bind (fun p => p.parent >>= (·.parent) >>= (·.parent)) then
    let bin := build / "bin" / "llvqm"
    if ← bin.pathExists then return bin.toString
  throw (IO.userError "cannot locate llvqm, run lake build or set LLVQM_BIN to the executable")

def invoke (p : Checked) (samples : List Float := []) (bindings : IR.Bindings := []) :
    IO (List Bool) := do
  let cmd ← executable
  let p ← IO.ofExcept (p.numeric bindings)
  IO.FS.withTempFile fun file path => do
    file.putStr p.render
    file.flush
    let mut args := #["run", path.toString, "--from", "llqir", "--jit", "--json"]
    if !samples.isEmpty then
      args := args ++ #["--samples", String.intercalate "," (samples.map Number.render)]
    let output ← try IO.Process.output { cmd, args } catch e =>
      throw (IO.userError s!"cannot run {cmd}, check LLVQM_BIN: {e}")
    unless output.exitCode == 0 do throw (IO.userError output.stderr)
    let json ← IO.ofExcept (Lean.Json.parse output.stdout)
    IO.ofExcept (json.getObjValAs? (List Bool) "bits")

def Prepared.run {α : Type} (p : Prepared α) (samples : List Float := [])
    (bindings : IR.Bindings := []) : IO α := do
  IO.ofExcept (p.complete (← invoke p.program samples bindings))

structure Signature where
  Args : Sort u → Nat → Type v
  Output : (T : Sort u) → (n : Nat) → Args T n → Type w
  width : (T : Sort u) → (n : Nat) → Args T n → Nat
  read : (T : Sort u) → (n : Nat) → (a : Args T n) → Vector Qubit n →
    Circuit (Vector Bool (width T n a))
  decode : (T : Sort u) → (n : Nat) → (a : Args T n) → Vector Bool (width T n a) →
    Except String (Output T n a)

structure Family (sig : Signature.{u,v,w}) where
  body : (T : Sort u) → (n : Nat) → sig.Args T n → Vector Qubit n → Circuit Unit

structure Request (sig : Signature.{u,v,w}) where
  T : Sort u
  n : Nat
  args : sig.Args T n

variable {sig : Signature.{u,v,w}}

def Family.link (left right : Family sig) : Family sig where
  body T n a qs := do
    left.body T n a qs
    right.body T n a qs

def Family.transport {dst : Signature.{u,v,w}} (f : Family sig) (h : sig = dst) :
    Family dst := h ▸ f

def Family.specialize (f : Family sig) (r : Request sig) :
    Circuit (Vector Bool (sig.width r.T r.n r.args)) := do
  let qs ← (Vector.range r.n).mapM fun _ => qubit
  f.body r.T r.n r.args qs
  sig.read r.T r.n r.args qs

def Family.prepare (f : Family sig) (r : Request sig) (cfg : Config := {}) :
    Except String (Prepared (sig.Output r.T r.n r.args)) :=
  match compile (f.specialize r) cfg with
  | .error e => .error e
  | .ok p => .ok ⟨p, fun v =>
    if h : p.flow.width = sig.width r.T r.n r.args then
      sig.decode r.T r.n r.args (h ▸ v)
    else .error "signature width mismatch"⟩

end LLVQM.QJIT
