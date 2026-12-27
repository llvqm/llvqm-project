import LLVQMProofs.SourceControl

/-! Connect the checked source projection, angle realization and target
    control plans. No equality between rounded and ideal real angles is
    assumed. Both sides use the same realization at quantum events. -/
namespace LLVQM.Control
open Backend

private theorem mapM_image {α β : Type} {f : α → Result β} {g : α → β}
    (image : ∀ x y, f x = .ok y → y = g x) {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys = xs.map g := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases e : f x with
    | error => rw [e] at h; contradiction
    | ok y =>
      rw [e] at h
      cases t : xs.mapM f with
      | error => rw [t] at h; contradiction
      | ok zs =>
        rw [t] at h
        change Except.ok (y :: zs) = Except.ok ys at h
        cases h
        exact congrArg₂ List.cons (image x y e) (ih t)

namespace Export.Angles

/-- Only successful occurrences are used, by the converted witness.
    A failed conversion never reaches a writer. -/
def realize (a : Angles) : Instruction → Instruction
  | .gate g qs args => .gate g qs ((a.convert g qs args).toOption.getD args)
  | inst => inst

def realizeBlock (a : Angles) (b : Block) : Block :=
  {b with ops := b.ops.map a.realize}

theorem instruction_image (a : Angles) (id : Nat) (item : Instruction × Nat)
    (dst : Instruction) (ok : a.instruction id item = .ok dst) :
    dst = a.realize item.1 := by
  rcases item with ⟨i, j⟩
  cases i with
  | gate g qs args =>
    simp only [instruction, realize] at ok ⊢
    cases e : a.convert g qs args <;> rw [e] at ok <;> cases ok
    rfl
  | _ => cases ok; rfl

theorem block_image (a : Angles) (b dst : Block) (h : a.block b = .ok dst) :
    dst = a.realizeBlock b := by
  unfold block at h
  cases e : b.ops.zipIdx.mapM (a.instruction b.id) with
  | error => rw [e] at h; contradiction
  | ok ops =>
    rw [e] at h
    cases h
    have eq : ops = b.ops.zipIdx.map (a.realize ∘ Prod.fst) :=
      mapM_image (a.instruction_image b.id) e
    rw [← List.map_map, List.zipIdx_map_fst] at eq
    rw [eq]; rfl

theorem graph_image {p : Program} (r : Ready p) :
    r.program.blocks.toList = p.blocks.toList.map r.angles.realizeBlock := by
  have h := r.converted
  rw [Array.mapM_eq_mapM_toList] at h
  cases e : p.blocks.toList.mapM r.angles.block with
  | error => rw [e] at h; contradiction
  | ok bs =>
    rw [e] at h
    change Except.ok bs.toArray = Except.ok r.blocks at h
    change r.blocks.toList = _
    rw [← Except.ok.inj h, List.toList_toArray]
    exact mapM_image r.angles.block_image e

variable {σ : Type}

def quantum (a : Angles) (q : QuantumStep σ) : QuantumStep σ := fun i => q (a.realize i)

theorem block_realized (a : Angles) (q : QuantumStep σ) (ops : List Instruction)
    (term : Terminator) (env : Exact.Env) (s : σ) :
    sourceBlock q term (ops.map a.realize) env s =
      sourceBlock (a.quantum q) term ops env s := by
  induction ops generalizing env s with
  | nil => rfl
  | cons i rest ih =>
    have effect : event q s (a.realize i) = event (a.quantum q) s i := by cases i <;> rfl
    have unchanged : ∀ b, Exact.assign env b (a.realize i) = Exact.assign env b i :=
      by intro b; cases i <;> rfl
    simp only [List.map_cons, sourceBlock, effect, unchanged, ih]

theorem execution {p : Program} (r : Ready p) (q : QuantumStep σ) :
    source q r.program = source (r.angles.quantum q) p := by
  funext id vs s
  have lookup : r.program.blocks.toList.find? (·.id == id) =
      (p.blocks.toList.find? (·.id == id)).map r.angles.realizeBlock := by
    rw [graph_image]
    simp [List.find?_map, realizeBlock, Function.comp_def]
  unfold source
  rw [lookup]
  cases p.blocks.toList.find? (·.id == id) with
  | none => rfl
  | some b => exact block_realized _ _ b.ops _ _ _

end Export.Angles

/-- From the complete lexical frame of an elaborated entry, across
    projection and angle binding to the actual backend plan. The quantum
    state may include a history of every gate, measurement and reset. -/
theorem Source.export_sound {σ : Type} {classical : Bool} {functions : List Source.Fn}
    {entry : Source.Entry} {raw lowered : Source.Lowered} {c : Checked}
    (resolved : Source.resolveEntry classical functions entry = .ok raw)
    (compiled : Source.lower classical functions entry = .ok lowered)
    (portable : lowered.portable = .ok c)
    (r : Export.Ready c.program) (fmt : Format) (q : QuantumStep σ)
    {vs : List Value} (len : vs.length = raw.program.inputs.length)
    (domain : Export.Fits vs r.initial) (k : Nat) {s s' : σ} {out : PC}
    (run : observe (Source.runResolved (r.angles.quantum q) raw.program)
      k (.next raw.program.entry vs) s = .ok (out, s')) :
    let code := compile fmt r.program
    observe (target q code) k (.next code.entry vs) s =
      .ok ((Source.liveness raw.program).pc out, s') := by
  have eq := compile_sound fmt r q s domain k
  dsimp only at eq ⊢
  rw [eq, Export.Angles.execution]
  exact Source.lower_sound _ k resolved compiled portable vs len run

end LLVQM.Control
