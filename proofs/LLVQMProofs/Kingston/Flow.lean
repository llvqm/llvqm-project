import LLVQMProofs.Kingston.Realize

/-! Preservation of whole control-flow graphs by the executable Kingston pass. -/
noncomputable section
namespace LLVQM.OpenQASM
open IR LLVQM.Dynamic Kingston
variable {n : ℕ} {barriers : Bool}

private theorem code_distrib (θ : String → ℝ) (ps : List String) (ops : List Op)
    (xs ys : List (Path n)) :
    code θ ps ops (xs ++ ys) = code θ ps ops xs ++ code θ ps ops ys := by
  induction ops generalizing xs ys with
  | nil => rfl
  | cons u us ih =>
    simp only [Dynamic.code, List.foldl_cons, List.flatMap_append]
    exact ih _ _

private theorem chunk_preserves (env : Env) (ps : List String) (op : Op) (ops : List Op)
    (ok : realize n env ps op barriers = .ok ops) (θ : String → ℝ) (paths : List (Path n)) :
    code θ [] ops paths = code (assignment env) ps [op] paths := by
  induction paths with
  | nil =>
    clear ok
    induction ops with
    | nil => rfl
    | cons u us ih => exact ih
  | cons p paths ih =>
    rw [← List.singleton_append, code_distrib, code_distrib (assignment env),
      realize_preserves _ _ _ _ ok, ih]

private theorem mapM_ok_cons {α β : Type} {f : α → Result β} {x : α} {xs : List α} {ys : List β}
    (h : (x :: xs).mapM f = .ok ys) :
    ∃ y zs, f x = .ok y ∧ xs.mapM f = .ok zs ∧ ys = y :: zs := by
  rw [List.mapM_cons] at h
  cases hx : f x with
  | error e => rw [hx] at h; contradiction
  | ok y =>
    cases hs : xs.mapM f with
    | error e => rw [hx, hs] at h; contradiction
    | ok zs =>
      rw [hx, hs] at h
      exact ⟨y, zs, rfl, rfl, (Except.ok.inj h).symm⟩

private theorem chunks_preserve (env : Env) (ps : List String) (ops : List Op)
    (chunks : List (List Op)) (ok : ops.mapM (realize (barriers := barriers) n env ps) = .ok chunks)
    (θ : String → ℝ) (paths : List (Path n)) :
    code θ [] chunks.flatten paths = code (assignment env) ps ops paths := by
  induction ops generalizing chunks paths with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst chunks
    simp only [List.flatten_nil, Dynamic.code, List.foldl_nil]
  | cons u us ih =>
    obtain ⟨ops,rest,hu,hs,rfl⟩ := mapM_ok_cons ok
    rw [List.flatten_cons, code_append, chunk_preserves _ _ _ _ hu, ih rest hs]
    rw [← code_append, List.singleton_append]

private theorem blocks_at (env : Env) (ps : List String) (before after : List Block)
    (h : before.mapM (lowerBlock (barriers := barriers) n env ps) = .ok after) :
    after.length = before.length ∧ ∀ i : ℕ,
      lowerBlock n env ps (before[i]?.getD {}) barriers = .ok (after[i]?.getD {}) := by
  induction before generalizing after with
  | nil =>
    cases h
    exact ⟨rfl, fun i => by simp; rfl⟩
  | cons b bs ih =>
    obtain ⟨c,cs,hb,hs,rfl⟩ := mapM_ok_cons h
    obtain ⟨len, atIndex⟩ := ih cs hs
    refine ⟨by simp [len], ?_⟩
    intro i
    cases i with
    | zero => exact hb
    | succ i => exact atIndex i

private theorem walk_eq (c : Flow) (bs : Array Block) (env : Env)
    (h : ∀ i : ℕ, lowerBlock c.qubits env c.params (c.blocks[i]?.getD {}) barriers =
      .ok (bs[i]?.getD {})) (θ : String → ℝ) (fuel i : ℕ) (p : Path c.qubits) :
    walk {c with blocks := bs, params := [], coefficients := {}} θ fuel i p =
      walk c (assignment env) fuel i p := by
  induction fuel generalizing i p with
  | zero => rfl
  | succ fuel ih =>
    rw [walk, walk]
    dsimp only
    have hi := h i
    unfold lowerBlock at hi
    cases hm : (c.blocks[i]?.getD {}).ops.mapM (realize (barriers := barriers) c.qubits env c.params) with
    | error e => rw [hm] at hi; contradiction
    | ok chunks =>
      rw [hm] at hi
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hi
      rw [← hi]
      simp only [chunks_preserve _ _ _ _ hm, ih]

private theorem array_map_ok {α β : Type} (f : α → Result β) (xs : Array α) (ys : Array β)
    (h : xs.mapM f = .ok ys) : xs.toList.mapM f = .ok ys.toList := by
  rw [← Array.toList_mapM, h]
  rfl

/-- Every successful Kingston export preserves the entire tree of weighted
paths at the supplied parameter bindings. This includes intermediate bits
used by later branches, resets, joins and the public readout. -/
theorem kingston_preserves_walk (p q : Checked) (bindings : Bindings)
    (ok : kingston p bindings barriers = .ok q) :
    q.flow.qubits = p.flow.qubits ∧ q.flow.registers = p.flow.registers ∧
    q.flow.blocks.size = p.flow.blocks.size ∧ q.flow.params = [] ∧
    ∃ env, environment {params := p.flow.params} bindings = .ok env ∧
      ∀ (θ : String → ℝ) (fuel i : ℕ) (path : Path p.flow.qubits),
        walk q.flow θ fuel i path = walk p.flow (assignment env) fuel i path := by
  unfold kingston at ok
  dsimp only at ok
  cases hm : p.flow.coefficients.model with
  | error e => rw [hm] at ok; contradiction
  | ok model =>
    simp only [hm, bind, Except.bind] at ok
    split at ok
    case isFalse => contradiction
    cases he : environment {model with params := p.flow.params} bindings with
    | error e => rw [he] at ok; contradiction
    | ok env =>
      rw [he] at ok
      dsimp only at ok
      cases hd : p.flow.checkStage (some env)
      case error e => rw [hd] at ok; contradiction
      rw [hd] at ok
      dsimp only at ok
      cases hb : p.flow.blocks.mapM (lowerBlock (barriers := barriers) p.flow.qubits env p.flow.params) with
      | error e => rw [hb] at ok; contradiction
      | ok bs =>
        rw [hb] at ok
        have eq := (Flow.validate_sound ok).1
        obtain ⟨len, perBlock⟩ := blocks_at env p.flow.params _ _ (array_map_ok _ _ _ hb)
        simp only [Array.length_toList, Array.getElem?_toList] at len perBlock
        rw [eq]
        exact ⟨rfl, rfl, len, rfl, env, he, walk_eq p.flow bs env perBlock⟩

end LLVQM.OpenQASM
