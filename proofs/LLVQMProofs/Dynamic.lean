import LLVQMProofs.Semantics
import LLVQM.Optimize

noncomputable section
namespace LLVQM.Dynamic
open Quantum
variable {n : ℕ}

structure Path (n : ℕ) where
  state : Positive (Basis n)
  bits : Nat → Bool

def mass (xs : List (Path n)) : ℝ := (xs.map fun p => p.state.weight).sum

def step (θ : String → ℝ) (params : List String) (op : LLVQM.Op) (p : Path n) :
    List (Path n) :=
  let q := op.wires.headD 0
  if op.name = "measure" then
    [true,false].map fun b =>
      ⟨(Quantum.measure (bitAt q)).outcome p.state b, Function.update p.bits op.slot b⟩
  else if op.name = "reset" then [{p with state := (Quantum.reset n q).evolve p.state}]
  else match op.asCall params with
    | .error _ => [p] -- barrier on validated input
    | .ok c =>
      let args := c.args.map fun a => IR.angleValue θ (IR.normalize a)
      let u := Quantum.gate n c.gate args c.wires
      [{p with state := (Channel.ofUnitary u).evolve p.state}]

theorem step_weight (θ : String → ℝ) (params : List String) (op : LLVQM.Op) (p : Path n) :
    mass (step θ params op p) = p.state.weight := by
  unfold step
  dsimp only
  split
  · have h := (Quantum.measure (bitAt (op.wires.headD 0))).outcome_sum p.state
    simpa [mass, Fintype.sum_bool] using h
  split
  · simp [mass]
  split <;> simp [mass]

theorem mass_bind (xs : List (Path n)) (f : Path n → List (Path n))
    (h : ∀ p, mass (f p) = p.state.weight) : mass (xs.flatMap f) = mass xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simpa only [List.flatMap_cons, mass, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] using congrArg₂ (· + ·) (h p) ih

def code (θ : String → ℝ) (params : List String) (ops : List LLVQM.Op)
    (paths : List (Path n)) :=
  ops.foldl (fun ps op => ps.flatMap (step θ params op)) paths

theorem code_weight (θ : String → ℝ) (params : List String) (ops : List LLVQM.Op)
    (paths : List (Path n)) : mass (code θ params ops paths) = mass paths := by
  unfold code
  induction ops generalizing paths with
  | nil => rfl
  | cons op ops ih =>
    rw [List.foldl_cons, ih, mass_bind _ _ (step_weight θ params op)]

theorem code_append (θ : String → ℝ) (params : List String) (a b : List LLVQM.Op)
    (ps : List (Path n)) :
    code θ params (a ++ b) ps = code θ params b (code θ params a ps) :=
  List.foldl_append

/-- A terminal path exposes only its ordered public bits. -/
def finish (out : List Int) (p : Path n) : Path n :=
  {p with bits := fun i =>
    let r := out[i]?.getD (-1)
    if r < 0 then decide (r = -2) else p.bits r.toNat}

/-- Successors point strictly down the array. A block index supplies sufficient
    fuel. An invalid target is interpreted as a stopped path with no output. -/
def walk (g : Flow) (θ : String → ℝ) : Nat → Nat → Path n → List (Path n)
  | 0, _, p => [finish [] p]
  | fuel+1, i, p =>
    let b := g.blocks[i]?.getD {}
    (code θ g.params b.ops [p]).flatMap fun r =>
      if b.test = -1 then [finish b.output r]
      else walk g θ fuel (if b.test = -2 ∨ r.bits b.test.toNat then b.one else b.zero) r

theorem walk_weight (g : Flow) (θ : String → ℝ) (fuel i : Nat) (p : Path n) :
    mass (walk g θ fuel i p) = p.state.weight := by
  induction fuel generalizing i p with
  | zero => simp [walk, mass, finish]
  | succ fuel ih =>
    rw [walk, mass_bind, code_weight]
    · simp [mass]
    · intro r
      split
      · simp [mass, finish]
      · exact ih _ _

def execute (c : Checked) (θ : String → ℝ) (ρ : Density (Basis c.flow.qubits)) :=
  walk c.flow θ c.flow.blocks.size (c.flow.blocks.size-1) ⟨ρ.toPositive, fun _ => false⟩

theorem normalized (c : Checked) (θ : String → ℝ) (ρ : Density (Basis c.flow.qubits)) :
    mass (execute c θ ρ) = 1 := by
  rw [execute, walk_weight]
  exact ρ.weight_one

def outputState (c : Checked) (θ : String → ℝ) (ρ : Density (Basis c.flow.qubits))
    (word : Vector Bool c.flow.width) :=
  (((execute c θ ρ).filter fun p =>
    (Vector.ofFn fun i : Fin c.flow.width => p.bits i) == word).map (·.state.matrix)).sum

end LLVQM.Dynamic

-- Realize shared equations here so downstream modules import a single declaration.
run_cmd Lean.Elab.Command.liftTermElabM do
  for n in [``LLVQM.Dynamic.step, ``LLVQM.Dynamic.code] do
    discard <| Lean.Meta.getEqnsFor? n
