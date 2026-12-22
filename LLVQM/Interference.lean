import LLVQM.RuntimeFamily
import LLVQM.PhaseFamily

/-! One open producer. The executable representation of a coefficient is
    supplied by the selected provider. Its interpretation in the finite
    stage and the directed union lives in the proof project. -/
namespace LLVQM.Interference
open QJIT

inductive D where
  | t | pi8 | pi16
  deriving DecidableEq

def D.level : D → Nat
  | .t => 3
  | .pi8 => 4
  | .pi16 => 5

def D.op (q : Nat) : D → Op
  | .t => ⟨"t",[q],[],0⟩
  | .pi8 => ⟨"p",[q],["pi/8"],0⟩
  | .pi16 => ⟨"p",[q],["pi/16"],0⟩

/-- R is the provider's representation of coefficients. The dictionary
    reifies the selected value as a gate and carries its stage witness. -/
structure Provider (R : Type) where
  stage : Stage
  value : R
  reify : R → D
  enough : (reify value).level ≤ stage.k

def Provider.gate {R : Type} (p : Provider R) := p.reify p.value

/-- The supported root coefficients in a model. The limit has a
    different type from every finite stage, even for a shared T gate. -/
structure Root (m : Domain) where
  gate : D
  member : m.contains gate.level

def r3 : Stage := ⟨.finite 3,3,(Nat.le_refl _),(Nat.le_refl _)⟩
def infinity (d : D) : Stage := ⟨.limit,d.level,by cases d <;> decide,trivial⟩

def provider (s : Stage) (d : D) (ok : d.level ≤ s.k) : Provider (Root s.model) where
  stage := s
  value := ⟨d,by
    have h := s.within
    cases m : s.model with
    | finite j => rw [m] at h; exact Nat.le_trans ok h
    | limit => trivial⟩
  reify := Root.gate
  enough := ok

inductive Args (T : Type) (n : Nat) where
  | experiment (p : Provider T) (one : n = 1)
  | fixed (one : n = 1)
  | sized (same : T = Fin n) (bits : Vector Bool n)

def signature : Signature.{1,0,0} where
  Args := Args
  Output _ n _ := Vector Bool n
  width _ n _ := n
  read _ _ _ qs := measureAll qs
  decode _ _ _ bits := .ok bits

def word (d : D) : List Op :=
  [⟨"h",[0],[],0⟩] ++ List.replicate 8 (d.op 0) ++ [⟨"h",[0],[],0⟩]

def body (T : Type) (n : Nat) (args : Args T n) (qs : Vector Qubit n) : Circuit Unit := do
  match args with
  | .experiment p one =>
    let q := qs[0]'(by omega)
    gate .h q
    for _ in [:8] do
      match p.gate with
      | .t => gate .t q
      | .pi8 => applyGate .p [q] ["pi/8"]
      | .pi16 => applyGate .p [q] ["pi/16"]
    gate .h q
  | .fixed one => gate .h (qs.get ⟨0,by omega⟩)
  | .sized _ bits =>
    for i in [:n] do
      if hi : i < n then
        if bits[i] then gate .x qs[i]

def specification {T : Type} {n : Nat} : Args T n → List Op
  | .experiment p _ => word p.gate
  | .fixed _ => [⟨"h",[0],[],0⟩]
  | .sized _ bits => PhaseFamily.preparation bits

def reference (r : Request signature) (_ : Unit) : Array Block :=
  #[{ops := specification r.args ++ PhaseFamily.measurements r.n,
     output := (List.range r.n).map Int.ofNat}]

def family : RuntimeFamily signature where
  generator.family.body := body
  generator.workspace _ := 0
  generator.reference r := some (reference r)
  realization r := match (r.args : Args r.T r.n) with
    | .experiment p _ => p.stage
    | _ => r3

def experiment {R : Type} (p : Provider R) : Request signature := ⟨R,1,Args.experiment p rfl⟩

def choose (model : String) (d : D) : Except String (Request signature) := do
  if model == "R3" then
    if h : d.level ≤ r3.k then return experiment (provider r3 d h)
    throw s!"R3 cannot realize D in A{d.level}. The selected gate exceeds dyadic stage 3"
  if model == "Rinf" then return experiment (provider (infinity d) d (Nat.le_refl _))
  throw "expected model R3 or Rinf"

noncomputable def chosen : Nat := Classical.choose (show ∃ n : Nat, n = 2 from ⟨2,rfl⟩)
def Hidden := Fin chosen

theorem hidden_two : Hidden = Fin 2 :=
  congrArg Fin (Classical.choose_spec (show ∃ n : Nat, n = 2 from ⟨2,rfl⟩))

def fixed : Request signature := ⟨Hidden,1,Args.fixed rfl⟩

def sized (width : Evidence (fun n => Hidden = Fin n)) (bits : Array Bool) :
    Except String (Request signature) :=
  match width.require "width" with
  | .error msg => .error msg
  | .ok ⟨n,h⟩ =>
    if e : bits.size = n then .ok ⟨Hidden,n,Args.sized h ⟨bits,e⟩⟩
    else .error "payload length differs from the supplied width"

inductive Input where
  | experiment (model : String) (gate : D)
  | fixed
  | choice
  | sized (n : Nat) (bits : Array Bool)

def parse (input : Lean.Json) : Except String Input := do
  let mode ← input.getObjValAs? String "model"
  if mode == "fixed" then return .fixed
  if mode == "choice" then return .choice
  if mode == "sized" then
    return .sized (← input.getObjValAs? Nat "width") (← input.getObjValAs? (Array Bool) "bits")
  let name ← match input.getObjVal? "gate" with
    | .ok v => v.getStr?
    | .error _ => .ok (if mode == "R3" then "T" else "pi/8")
  let d ← match name with
    | "T" => pure D.t
    | "pi/8" => pure D.pi8
    | "pi/16" => pure D.pi16
    | _ => throw "expected gate T, pi/8 or pi/16"
  return .experiment mode d

def select : Input → Except String (Request signature)
  | .experiment model d => choose model d
  | .fixed => .ok fixed
  | .choice => sized (.existence ⟨2,hidden_two⟩) #[]
  | .sized n bits =>
    if h : n = 2 then sized (.supplied n (hidden_two.trans (congrArg Fin h.symm))) bits
    else .error "width disagrees with the erased index"

def host : Host signature where
  family := family
  select input := match parse input with
    | .error e => .error e
    | .ok value => select value
  encode r output := Lean.toJson (output : Vector Bool r.n).toArray

end LLVQM.Interference
