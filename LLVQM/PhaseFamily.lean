import LLVQM.Family

/-! One generator for the coherence, specialization and backend regressions.
    The payload prepares the input. The operator being certified excludes
    that preparation and the separate readout. -/
namespace LLVQM.PhaseFamily
open QJIT

def signature : Signature.{1,0,0} where
  Args _ n := Vector Bool n
  Output _ n _ := Vector Bool n
  width _ n _ := n
  read _ _ _ qs := measureAll qs
  decode _ _ _ bs := .ok bs

def request (n : Nat) (bits : Vector Bool n) : Request signature := ⟨Bool, n, bits⟩

def triple (i : Nat) : List Op :=
  [⟨"t",[i],[],0⟩, ⟨"t",[i],[],0⟩, ⟨"h",[i],[],0⟩]

def layer (i : Nat) : List Op := triple i ++ triple i ++ triple i
def gates (n : Nat) : List Op := (List.range n).flatMap layer
def preparation {n} (bits : Vector Bool n) : List Op :=
  (List.finRange n).filterMap fun i =>
    if bits.get i then some ⟨"x",[i.val],[],0⟩ else none
def measurements (n : Nat) : List Op :=
  (List.range n).map fun i => ⟨"measure",[i],[],i⟩

def generator : FamilyV1 signature where
  workspace _ := 0
  family.body _ n data qs := do
    let bits : Vector Bool n := data
    for i in [:n] do
      if hi : i < n then
        if bits[i] then gate .x qs[i]
    for q in qs do
      for _ in [:3] do
        gate .t q
        gate .t q
        gate .h q
  reference r := some fun _ =>
    #[{ops := preparation r.args ++ gates r.n ++ measurements r.n,
       output := (List.range r.n).map Int.ofNat}]
  coherentReference r := some fun _ => #[{ops := preparation r.args ++ gates r.n}]

def measured (n : Nat) (bits : Vector Bool n) : EntryV1 n :=
  generator.measured (request n bits)

def coherent (n : Nat) : EntryV1 0 :=
  generator.coherent (request n (Vector.replicate n false))

/-- A relative sign is detected by an X-basis measurement on the control. -/
def controlled (n : Nat) : Circuit Bool := do
  let c ← qubit
  let targets ← (Vector.range n).mapM fun _ => qubit
  gate .h c
  for q in targets do
    for _ in [:3] do
      applyGate .cp [c,q] ["pi/4"]
      applyGate .cp [c,q] ["pi/4"]
      applyGate .ch [c,q]
  gate .h c
  measure c

end LLVQM.PhaseFamily
