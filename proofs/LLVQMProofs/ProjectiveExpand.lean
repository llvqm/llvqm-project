import LLVQMProofs.Projective
import LLVQMProofs.Kingston.Flow

/-! Phase-sensitive realization of the bound input. Each generated call
    is read back with its actual closed angles before routing. -/
noncomputable section
namespace LLVQM.Target.Projective
open IR OpenQASM
open LLVQM.OpenQASM.Kingston (Inst decode Env assignment)
variable {n : ℕ}

theorem decoded_action (θ : String → ℝ) {x : Op} {u : Inst} (ok : decode x = .ok u) :
    action n θ [] x = OpenQASM.Kingston.matrix (standard θ) n u := by
  unfold decode at ok
  split at ok
  · rename_i h
    cases ok
    exact fence θ [] x (.inr (.inr h))
  · obtain ⟨c,hc,r⟩ := Exact.bind_ok ok
    cases r
    rw [action,hc]
    rfl

theorem decoded_matrix (θ : String → ℝ) {xs : List Op} {us : List Inst}
    (ok : xs.mapM decode = .ok us) :
    matrix n θ [] xs = OpenQASM.Kingston.product (standard θ) n us := by
  induction xs generalizing us with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨u,hu,h⟩ := Exact.bind_ok ok
    obtain ⟨tail,ht,r⟩ := Exact.bind_ok h
    cases r
    rw [matrix, ih ht, decoded_action θ hu]
    rfl

theorem chunk_matrix (env : Env) (ps : List String) {x : Op} {ys : List Op}
    (ok : realize n env ps x false = .ok ys) (θ : String → ℝ) :
    matrix n θ [] ys = action n (assignment env) ps x := by
  by_cases h : ["measure","barrier","reset"].contains x.name = true
  · unfold realize at ok
    rw [ite_eq_left h] at ok
    cases ok
    have h' : x.name = "measure" ∨ x.name = "reset" ∨ x.name = "barrier" := by
      simp at h
      tauto
    rw [matrix, matrix, fence θ [] x h', fence _ ps x h', Matrix.one_mul]
  obtain ⟨c,us,hc,parsed,eq,_⟩ := realize_matrix env ps x ys h ok θ
  rw [decoded_matrix θ parsed,eq,action,hc]

theorem chunks_matrix (env : Env) (ps : List String) {xs : List Op} {ys : List (List Op)}
    (ok : xs.mapM (realize (barriers:=false) n env ps) = .ok ys) (θ : String → ℝ) :
    matrix n θ [] ys.flatten = matrix n (assignment env) ps xs := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨u,hu,h⟩ := Exact.bind_ok ok
    obtain ⟨tail,ht,r⟩ := Exact.bind_ok h
    cases r
    rw [List.flatten_cons,matrix_append,ih ht,chunk_matrix env ps hu,matrix]

theorem expansion {p q : Checked} {bindings : Bindings}
    (ok : kingston p bindings false = .ok q) (env : Env)
    (bound : environment {params := p.flow.params} bindings = .ok env) (θ : String → ℝ) :
    product p.flow.qubits θ q.flow = product p.flow.qubits (assignment env) p.flow := by
  unfold kingston at ok
  dsimp only at ok
  obtain ⟨model,_,h⟩ := Exact.bind_ok ok
  split at h
  case isFalse => contradiction
  obtain ⟨e,he,h⟩ := Exact.bind_ok h
  change environment {params := p.flow.params} bindings = .ok e at he
  have eq := Except.ok.inj (he.symm.trans bound)
  subst e
  obtain ⟨⟨⟩,_,h⟩ := Exact.bind_ok h
  obtain ⟨bs,hb,r⟩ := Exact.bind_ok h
  have row := (blocks_at env p.flow.params _ _ (array_map_ok _ _ _ hb)).2 0
  simp only [Array.getElem?_toList] at row
  unfold OpenQASM.Kingston.lowerBlock at row
  obtain ⟨chunks,hc,render⟩ := Exact.bind_ok row
  have target := Except.ok.inj render
  rw [(Flow.validate_sound r).1]
  simp only [product,← target]
  exact chunks_matrix _ _ hc θ

end LLVQM.Target.Projective
