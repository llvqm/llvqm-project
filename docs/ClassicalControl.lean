import LLVQM.Amplitude

/-!
Executable examples for ClassicalControl.md. Run with
`lake env lean docs/ClassicalControl.lean` after `lake build`.
The program counters below specialize two example graphs by hand.
This file is independent of the driver, wire format and proof audit.
-/
namespace LLVQM.ControlSketch

inductive Status (σ α : Type) where
  | running (state : σ)
  | returned (output : α)
  | failed (reason : String) (state : σ)

section
variable {σ α : Type} (step : σ → Status σ α)

/-- Observe at most n machine instructions. Only a running state can step. -/
def advance : Nat → Status σ α → Status σ α
  | 0, r => r
  | n+1, .running s => advance n (step s)
  | _+1, r => r

theorem resume (n m : Nat) (r : Status σ α) :
    advance step (n + m) r = advance step m (advance step n r) := by
  induction n generalizing r with
  | zero => simp [advance]
  | succ n ih =>
    rw [Nat.succ_add]
    cases r with
    | running s => exact ih (step s)
    | returned | failed => cases m <;> rfl

theorem stable (n m : Nat) (r : Status σ α) (out : α)
    (done : advance step n r = .returned out) :
    advance step (n + m) r = .returned out := by
  rw [resume, done]
  cases m <;> rfl

end

/-- A block containing just a jump to itself. -/
def spin (_ : Unit) : Status Unit Bool := .running ()

example (n : Nat) : advance spin n (.running ()) = .running () := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

namespace Parity

-- A classical loop carries a natural number and one bit on its back edge.
inductive PC where
  | test (n : Nat) (odd : Bool)
  | branch (n : Nat) (odd zero : Bool)
  | dec (n : Nat) (odd : Bool)
  | flip (n : Nat) (odd : Bool)
  | jump (n : Nat) (odd : Bool)
  | done (odd : Bool)

def step : PC → Status PC Bool
  | .test n p => .running (.branch n p (n == 0))
  | .branch n p zero => .running (if zero then .done p else .dec n p)
  | .dec n p => .running (.flip (n - 1) p)
  | .flip n p => .running (.jump n (!p))
  | .jump n p => .running (.test n p)
  | .done p => .returned p

theorem correct (n : Nat) (p : Bool) :
    advance step (5 * n + 3) (.running (.test n p)) = .returned (p ^^ (n % 2 == 1)) := by
  induction n generalizing p with
  | zero => cases p <;> rfl
  | succ n ih =>
    rw [show 5 * (n + 1) + 3 = (5 * n + 3) + 5 by omega]
    have toggle : ((n + 1) % 2 == 1) = (!(n % 2 == 1)) := by
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [toggle, Bool.xor_not, ← Bool.not_xor]
    exact ih (!p)

end Parity

namespace FirstHit

-- One live wire. Each visit to the same measure instruction takes a new
-- sample. A return publishes the parity of the number of attempts.
inductive PC where
  | entry (want : Bool)
  | hadamard (want odd : Bool)
  | measure (want odd : Bool)
  | flip (want odd bit : Bool)
  | compare (want now bit : Bool)
  | branch (want now hit : Bool)
  | done (now : Bool)

structure Machine where
  pc : PC
  q : StateVector.State

abbrev Run := Status Machine (Bool × Nat)

def start (want : Bool) : Run := .running ⟨.entry want, StateVector.initial 1⟩

def step (row : Array Float) (s : Machine) : Run :=
  let next (pc : PC) : Run := .running { s with pc }
  match s.pc with
  | .entry w => next (.hadamard w false)
  | .hadamard w p =>
    let amps := StateVector.gate s.q.amplitudes .h [] [0]
    .running ⟨.measure w p, { s.q with amplitudes := amps }⟩
  | .measure w p =>
    match row[s.q.draws]? with
    | none => .failed "missing sample" s
    | some u =>
      if !(u.isFinite && u >= 0 && u < 1) then .failed "invalid sample" s
      else
        let (post, b) := StateVector.measure (fun _ => u) s.q 0
        .running ⟨.flip w p b, post⟩
  | .flip w p b => next (.compare w (!p) b)
  | .compare w p b => next (.branch w p (b == w))
  | .branch w p hit => next (if hit then .done p else .hadamard w p)
  | .done p => .returned (p, s.q.draws)

def observe : Run → String × Option Bool × Nat
  | .running s => ("running", none, s.q.draws)
  | .returned (p, draws) => ("returned", some p, draws)
  | .failed why s => (why, none, s.q.draws)

def samples : Array Float := #[0.75, 0.25, 0.75]

#guard observe (advance (step samples) 0 (start true)) == ("running", none, 0)
#guard observe (advance (step samples) 7 (start false)) == ("returned", some true, 1)
#guard observe (advance (step samples) 7 (start true)) == ("running", none, 1)
#guard observe (advance (step samples) 11 (start true)) == ("running", none, 2)
#guard observe (advance (step samples) 12 (start true)) == ("returned", some false, 2)
#guard observe (advance (step samples) 5 (advance (step samples) 7 (start true))) ==
  ("returned", some false, 2)
#guard observe (advance (step #[0.75]) 12 (start true)) == ("missing sample", none, 1)
#guard observe (advance (step #[1.0]) 12 (start true)) == ("invalid sample", none, 0)

-- A miss with want=false leaves the wire in |1⟩ at the back edge.
#guard match advance (step #[0.25]) 6 (start false) with
  | .running s => s.q.draws == 1 && s.q.probabilityOne 0 > 0.99
  | _ => false

-- The graph has one measurement site regardless of how often it runs.
#guard observe (advance (step ((Array.replicate 1000 0.75).push 0.25)) 5007 (start true)) ==
  ("returned", some true, 1001)

end FirstHit
end LLVQM.ControlSketch
