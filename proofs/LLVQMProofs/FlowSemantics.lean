import LLVQMProofs.Optimization

/-!
Use the checker on the actual Flow and the same operator product as the
optimizer. A segment may begin or end anywhere within a single block.
-/
noncomputable section
namespace LLVQM.Checked
open Quantum Matrix IR

variable {R : Type} [CommRing R] [StarRing R]
variable {p : Checked} {model : IR.Program} {b : Block} {ops : List Op}

/-- The exact product between fences, on all the wires of this Flow. -/
def operator (p : Checked) (d : Scalars R) (ops : List Op) :
    Matrix (Basis p.flow.qubits) (Basis p.flow.qubits) R :=
  (ops.foldl (Dynamic.segment d p.flow.params) (1, [])).1

private theorem fold_unitary (coeff : p.flow.coefficients.model = .ok model)
    (named : model.theory.isSome) (block : b ∈ p.flow.blocks.toList)
    (m : Assignment model R) (inside : ops ⊆ b.ops)
    (gates : ∀ u ∈ ops, u.name ∉ ["measure","reset","barrier"])
    (s : Dynamic.Segments R p.flow.qubits) (init : s.1 ∈ unitaryGroup _ R) :
    (ops.foldl (Dynamic.segment m.data p.flow.params) s).1 ∈ unitaryGroup _ R := by
  induction ops generalizing s with
  | nil => exact init
  | cons u us ih =>
    have hu := gates u (List.mem_cons_self ..)
    obtain ⟨c,read,provided⟩ := p.gate_support coeff block (inside (List.mem_cons_self ..)) hu
    have ok := Exact.unitary m.data p.flow.qubits c
      (fun f hf => m.support (provided named f hf))
    rw [List.foldl_cons]
    apply ih (fun _ hx => inside (List.mem_cons_of_mem _ hx))
      (fun x hx => gates x (List.mem_cons_of_mem _ hx))
    simp at hu
    simpa [Dynamic.segment, hu.1, hu.2.1, hu.2.2, read] using
      (unitaryGroup _ _).mul_mem ok init

/-- A checked, named theory supplies the gate requirements for every
contiguous coherent part of every block, at every satisfying assignment. -/
theorem segment_unitary (coeff : p.flow.coefficients.model = .ok model)
    (named : model.theory.isSome) (block : b ∈ p.flow.blocks.toList)
    (part : ops <:+: b.ops) (gates : ∀ u ∈ ops, u.name ∉ ["measure","reset","barrier"])
    (m : Assignment model R) : p.operator m.data ops ∈ unitaryGroup _ R :=
  fold_unitary coeff named block m part.subset gates (1, []) (unitaryGroup _ _).one_mem

/-- Group the weights of an arbitrary input column by any classical readout.
This concerns one coherent segment. Dynamic.normalized covers entire
branching computations in the standard complex model. -/
theorem segment_probability_sum (coeff : p.flow.coefficients.model = .ok model)
    (named : model.theory.isSome) (block : b ∈ p.flow.blocks.toList)
    (part : ops <:+: b.ops) (gates : ∀ u ∈ ops, u.name ∉ ["measure","reset","barrier"])
    (m : Assignment model R) (P : Probability R) (start : Basis p.flow.qubits)
    (observe : Basis p.flow.qubits → List Bool) :
    ∑ o ∈ Finset.univ.image observe, P.p (∑ i : Basis p.flow.qubits,
      if observe i = o then weight (p.operator m.data ops i start) else 0) = 1 := by
  have e := mem_unitaryGroup_iff'.mp (segment_unitary coeff named block part gates m)
  have col := congrArg (fun v : Matrix _ _ R => v start start) e
  rw [star_eq_conjTranspose] at col
  simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] at col
  have total : ∑ i : Basis p.flow.qubits, weight (p.operator m.data ops i start) = 1 := by
    apply Subtype.ext
    change (W R).subtype (∑ i : Basis p.flow.qubits,
      weight (p.operator m.data ops i start)) = (W R).subtype 1
    rw [map_sum, map_one]
    exact col
  apply P.normalized
  rw [Finset.sum_comm, ← total]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : observe i ∈ Finset.univ.image observe := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  simp [hi]

end LLVQM.Checked
