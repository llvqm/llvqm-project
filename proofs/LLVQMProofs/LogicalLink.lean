import LLVQMProofs.Grouping

/-! A coherent stage shares the entry's numbered wires. Its empty return
    falls through. The entry block is outside every branch's target set.
    These are equations about checked logical graphs, before rounding. -/
noncomputable section
namespace LLVQM.Dynamic
open LLVQM.Quantum LLVQM.OpenQASM.Kingston IR
variable {n : ℕ} {R : Type} [CommRing R] [StarRing R]

private theorem single_path (θ : String → ℝ) (params : List String) (ops : List Op)
    (coherent : ∀ op ∈ ops, op.name ≠ "measure" ∧ op.name ≠ "reset")
    (p : Path n) : ∃ q, code θ params ops [p] = [q] := by
  induction ops generalizing p with
  | nil => exact ⟨p, rfl⟩
  | cons op ops ih =>
    obtain ⟨m,r⟩ := coherent op (by simp)
    have h : ∃ q, step θ params op p = [q] := by
      simp only [step, m, r, ite_false]
      split <;> exact ⟨_, rfl⟩
    obtain ⟨q,hq⟩ := h
    simpa [code, hq] using ih (fun x hx => coherent x (by simp [hx])) q

/-- A successful optimization trace after concatenation computes exactly
    the same ordered paths as running the coherent part and then the body.
    Every branch, measurement result and unnormalized path state is retained. -/
theorem linked_walk (body joined result : Checked) (start : ℕ) (stage : List Op)
    (coherent : ∀ op ∈ stage, op.name ≠ "measure" ∧ op.name ≠ "reset")
    (params : joined.flow.params = body.flow.params)
    (head : (joined.flow.blocks[start]?.getD {}) =
      {body.flow.blocks[start]?.getD {} with ops := stage ++ (body.flow.blocks[start]?.getD {}).ops})
    (rest : ∀ i, i ≠ start → joined.flow.blocks[i]?.getD {} = body.flow.blocks[i]?.getD {})
    (down : ∀ i : ℕ, let b := body.flow.blocks[i]?.getD {}
      b.test ≠ -1 → b.one ≠ start ∧ b.zero ≠ start)
    (trace : Relation.ReflTransGen OptimizerStep joined result) (θ : String → ℝ)
    (fuel : ℕ) (p : Path n) :
    walk result.flow θ (fuel+1) start p =
      (code θ body.flow.params stage [p]).flatMap (walk body.flow θ (fuel+1) start) := by
  have next (k i : ℕ) (hi : i ≠ start) (q : Path n) :
      walk joined.flow θ k i q = walk body.flow θ k i q := by
    induction k generalizing i q with
    | zero => rfl
    | succ k ih =>
      rw [walk, walk]
      simp only [params, rest i hi]
      congr 1
      funext s
      split
      · rfl
      · rename_i test
        apply ih
        split
        · exact (down i test).1
        · exact (down i test).2
  obtain ⟨q, hq⟩ := single_path θ body.flow.params stage coherent p
  rw [optimizerTrace_preserves_walk joined result trace, hq, List.flatMap_singleton,
      walk, walk]
  simp only [params, head, code_append, hq]
  congr 1
  funext r
  split
  · rfl
  · rename_i test
    apply next
    split
    · exact (down start test).1
    · exact (down start test).2

/-- Equality of the segmented operators (including scalar phase) at the
    actual boundary, for any optimizer trace accepted by the checker. -/
theorem linked_segments (body joined result : Checked) (start : ℕ) (stage : List Op)
    (params : joined.flow.params = body.flow.params)
    (head : (joined.flow.blocks[start]?.getD {}).ops =
      stage ++ (body.flow.blocks[start]?.getD {}).ops)
    (trace : Relation.ReflTransGen OptimizerStep joined result)
    (d : Scalars R) (law : ∀ f, d.supports f) (s : Segments R n) :
    (result.flow.blocks[start]?.getD {}).ops.foldl (segment d result.flow.params) s =
      (body.flow.blocks[start]?.getD {}).ops.foldl (segment d body.flow.params)
        (stage.foldl (segment d body.flow.params) s) := by
  rw [optimizerTrace_preserves_segments joined result trace d law, params, head, List.foldl_append]

end LLVQM.Dynamic
