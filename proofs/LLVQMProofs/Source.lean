import LLVQMProofs.Equations
import LLVQMProofs.Dynamic

/-! The meaning of a source circuit. A run returns one entry for each path of
    outcomes, with its unnormalized state and the returned Lean value. Gates,
    resets and measurements act as in `Dynamic.step`. -/
noncomputable section
namespace LLVQM.Source
open Quantum
variable {n : ℕ} {α β : Type}

/-- A state with the bits observed so far, in order. -/
abbrev Trace (n : ℕ) := Positive (Basis n) × List Bool

/-- One instruction. Only a measurement appends a bit. -/
def perform (θ : String → ℝ) (params : List String) (op : Op) (r : Trace n) : List (Trace n) :=
  (Dynamic.step θ params op ⟨r.1, fun _ => false⟩).map fun p =>
    (p.state, if op.name = "measure" then r.2 ++ [p.bits op.slot] else r.2)

def run (θ : String → ℝ) (params : List String) : List Op → Trace n → List (Trace n)
  | [], r => [r]
  | op :: ops, r => (perform θ params op r).flatMap (run θ params ops)

/-- The next free wire is part of a result, since allocation is dynamic. -/
structure Outcome (n : ℕ) (α : Type) where
  state : Positive (Basis n)
  wires : ℕ
  value : α

def observation (q : Nat) : Op := ⟨"measure",[q],[],0⟩

def denote (θ : String → ℝ) (params : List String) :
    Circuit α → ℕ → Positive (Basis n) → List (Outcome n α)
  | .done v, k, ρ => [⟨ρ,k,v⟩]
  | .alloc f, k, ρ => denote θ params (f ⟨k⟩) (k+1) ρ
  | .step op c _, k, ρ => (perform θ params op (ρ,[])).flatMap fun r => denote θ params c k r.1
  | .sample q f _, k, ρ => [true,false].flatMap fun b =>
    denote θ params (f b) k ((Quantum.measure (bitAt q)).outcome ρ b)
  | .terminal qs layout direct _, k, ρ =>
    (run θ params (qs.toList.map observation) (ρ,[])).map fun r =>
      ⟨r.1, k, cast direct (layout.map fun
        | .measured i => r.2.getD i.val false
        | .fixed b => b)⟩
  | .recorded code padding direct, k, ρ =>
    (run θ params (code.map Prod.fst) (ρ,[])).map fun r =>
      ⟨r.1, k, cast direct (Vector.ofFn fun i => r.2.getD i.val padding)⟩
  | .fail _, _, _ => []

/-- The largest number of wires in use on any path. -/
def allocation : Circuit α → ℕ → ℕ
  | .alloc f, k => allocation (f ⟨k⟩) (k+1)
  | .step _ c _, k => allocation c k
  | .sample _ f _, k => max (allocation (f true) k) (allocation (f false) k)
  | .done _, k | .terminal .., k | .recorded .., k | .fail _, k => k

theorem allocation_le (c : Circuit α) (k : ℕ) : k ≤ allocation c k := by
  induction c generalizing k with
  | alloc f ih => exact (Nat.le_succ k).trans (ih ⟨k⟩ (k+1))
  | step _ _ _ ih => exact ih k
  | sample _ _ _ ih => exact (ih true k).trans (Nat.le_max_left _ _)
  | _ => exact le_refl k

/-- Terminal vectors are published bit by bit, without calling the encoding
    of their type. The encoding must therefore be the vector itself. The
    compiler establishes this with `Compiler.publish`. -/
def Direct [Readout α] : Circuit α → Prop
  | .done _ | .fail _ => True
  | .alloc f => ∀ q, Direct (f q)
  | .step _ c _ => Direct c
  | .sample _ f _ => ∀ b, Direct (f b)
  | .terminal (m := m) _ _ direct _ | .recorded (m := m) _ _ direct =>
    ∀ v : Vector Bool m, Readout.bits (cast direct v) = v.toList

/-- Each measurement in a recorded stream has one operand. -/
def Logged : Circuit α → Prop
  | .done _ | .fail _ | .terminal .. => True
  | .alloc f => ∀ q, Logged (f q)
  | .step _ c _ => Logged c
  | .sample _ f _ => ∀ b, Logged (f b)
  | .recorded code _ _ => ∀ a ∈ code, a.1.name = "measure" → ∃ q, a.1.wires = [q]

section Instructions
variable (θ : String → ℝ) (params : List String)

theorem step_quiet {op : Op} (h : op.name ≠ "measure") :
    ∃ f : Positive (Basis n) → Positive (Basis n), ∀ (slot : ℕ) (p : Dynamic.Path n),
      Dynamic.step θ params {op with slot} p = [{p with state := f p.state}] := by
  by_cases reset : op.name = "reset"
  · exact ⟨(Quantum.reset n (op.wires.headD 0)).evolve, fun slot p => by simp [Dynamic.step, reset]⟩
  · cases hc : op.asCall params with
    | error e =>
      refine ⟨id, fun slot p => ?_⟩
      have : ({op with slot} : Op).asCall params = .error e := hc
      simp [Dynamic.step, h, reset, this]
    | ok c =>
      refine ⟨(Channel.ofUnitary (Quantum.gate n c.gate
        (c.args.map fun a => IR.angleValue θ (IR.normalize a)) c.wires)).evolve, fun slot p => ?_⟩
      have : ({op with slot} : Op).asCall params = .ok c := hc
      simp [Dynamic.step, h, reset, this]

theorem perform_quiet {op : Op} (h : op.name ≠ "measure") :
    ∃ f : Positive (Basis n) → Positive (Basis n), ∀ r : Trace n,
      perform θ params op r = [(f r.1, r.2)] := by
  obtain ⟨f,hf⟩ := step_quiet (n := n) θ params h
  exact ⟨f, fun r => by simpa [perform, h] using congrArg (List.map _) (hf op.slot ⟨r.1, fun _ => false⟩)⟩

theorem perform_measure {op : Op} (h : op.name = "measure") (r : Trace n) :
    perform θ params op r = [true,false].map fun b =>
      ((Quantum.measure (bitAt (op.wires.headD 0))).outcome r.1 b, r.2 ++ [b]) := by
  simp [perform, Dynamic.step, h]

theorem perform_env (op : Op) (ρ : Positive (Basis n)) (e : List Bool) :
    perform θ params op (ρ,e) = (perform θ params op (ρ,[])).map fun r => (r.1, e ++ r.2) := by
  by_cases h : op.name = "measure"
  · simp [perform_measure θ params h]
  · obtain ⟨f,hf⟩ := perform_quiet (n := n) θ params h
    simp [hf]

theorem run_env (ops : List Op) (ρ : Positive (Basis n)) (e : List Bool) :
    run θ params ops (ρ,e) = (run θ params ops (ρ,[])).map fun r => (r.1, e ++ r.2) := by
  induction ops generalizing ρ e with
  | nil => simp [run]
  | cons op ops ih =>
    rw [run, run, perform_env, List.flatMap_map, List.map_flatMap]
    congr 1
    funext r
    rw [ih r.1 (e ++ r.2), ih r.1 r.2, List.map_map]
    simp [Function.comp_def]

theorem run_append (a b : List Op) (r : Trace n) :
    run θ params (a ++ b) r = (run θ params a r).flatMap (run θ params b) := by
  induction a generalizing r with
  | nil => simp [run]
  | cons op a ih =>
    simp only [List.cons_append, run, List.flatMap_assoc]
    exact List.flatMap_congr fun r _ => ih r

def results (ops : List Op) : ℕ := ops.countP fun op => op.name == "measure"

@[simp] theorem results_nil : results [] = 0 := rfl
@[simp] theorem results_append (a b : List Op) : results (a ++ b) = results a + results b :=
  List.countP_append

theorem perform_bits {op : Op} {r t : Trace n} (h : t ∈ perform θ params op r) :
    ∃ e, t.2 = r.2 ++ e ∧ e.length = results [op] := by
  by_cases m : op.name = "measure"
  · rw [perform_measure θ params m] at h
    simp only [List.mem_map] at h
    obtain ⟨b,_,rfl⟩ := h
    exact ⟨[b], rfl, by simp [results, m]⟩
  · obtain ⟨f,hf⟩ := perform_quiet (n := n) θ params m
    rw [hf, List.mem_singleton] at h
    subst h
    exact ⟨[], by simp, by simp [results, m]⟩

theorem run_bits {ops : List Op} {r t : Trace n} (h : t ∈ run θ params ops r) :
    ∃ e, t.2 = r.2 ++ e ∧ e.length = results ops := by
  induction ops generalizing r with
  | nil =>
    rw [run, List.mem_singleton] at h
    exact ⟨[], by simp [h], rfl⟩
  | cons op ops ih =>
    rw [run, List.mem_flatMap] at h
    obtain ⟨u,hu,ht⟩ := h
    obtain ⟨a,ha,la⟩ := perform_bits θ params hu
    obtain ⟨b,hb,lb⟩ := ih ht
    refine ⟨a ++ b, by rw [hb, ha, List.append_assoc], ?_⟩
    rw [List.length_append, la, lb]
    exact (results_append [op] ops).symm

theorem run_length {ops : List Op} {r t : Trace n} (h : t ∈ run θ params ops r) :
    t.2.length = r.2.length + results ops := by
  obtain ⟨e,he,l⟩ := run_bits θ params h
  rw [he, List.length_append, l]

theorem run_getD {ops : List Op} {r t : Trace n} (h : t ∈ run θ params ops r) {i : ℕ}
    (hi : i < r.2.length) (d : Bool) : t.2.getD i d = r.2.getD i d := by
  obtain ⟨e,he,_⟩ := run_bits θ params h
  simp only [he, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

end Instructions

end LLVQM.Source
