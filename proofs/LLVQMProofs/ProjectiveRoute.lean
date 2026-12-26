import LLVQMProofs.Projective
import LLVQMProofs.Transport

/-! Exact operator transport on the changing logical interface. Terminal
    reads and barriers contribute the identity to the coherent product.
    Transport.walk_lift treats the actual measurements separately. -/
noncomputable section
namespace LLVQM.Target.Projective
open IR Matrix Routing Routing.Transport
variable {n m : ℕ} {xs : List ℕ} {f : Fin n ↪ Fin m}

theorem lift_action (frame : Frame xs f) (u : Op) (w : ∀ x ∈ u.wires, x ∈ xs)
    (θ : String → ℝ) :
    action m θ [] u * Placement.J f =
      Placement.J f * action n θ [] (Placement.renameOp xs.idxOf u) := by
  unfold action
  rw [asCall_map]
  cases hc : u.asCall [] with
  | error _ => simp [Except.map]
  | ok c =>
    obtain ⟨qs,hw,hl⟩ := frame.wires w
    obtain ⟨cw,len⟩ := arity hc
    have support : qs.length = c.gate.arity := by simpa [cw,hw] using len
    let angles := c.args.map fun a => angleValue θ (normalize a)
    have g := gate_lift f c.gate angles qs support
    rw [← hw,← hl,← cw] at g
    simp only [Except.map, IR.Exact.call_eval_complex]
    exact g

theorem lift_exchange (f : Fin n ↪ Fin m) (a b : Fin m) (ne : a ≠ b)
    (θ : String → ℝ) :
    action m θ [] ⟨"swap",[a,b],[],0⟩ * Placement.J f =
      Placement.J (f.trans (Equiv.swap a b).toEmbedding) := by
  change IR.Exact.denote (standard θ) m ⟨.swap,[],[a,b]⟩ * Placement.J f = _
  rw [IR.Exact.call_eval_complex]
  exact Routing.exchange f a b ne

theorem lift_marks (frame : Frame xs f) (ms : List Mark) (ok : valid m xs ms)
    (θ : String → ℝ) :
    ∃ g : Fin n ↪ Fin m, Frame (decode xs ms).2 g ∧
      matrix m θ [] (ms.map Mark.emit) * Placement.J f =
        Placement.J g * matrix n θ [] (decode xs ms).1 := by
  induction ms generalizing xs f with
  | nil => exact ⟨f,frame,by simp [decode,matrix]⟩
  | cons mark ms ih =>
    rcases mark with ⟨k,e|u⟩
    · simp [valid] at ok
      obtain ⟨⟨⟨ha,hb⟩,ne⟩,tail⟩ := ok
      let a : Fin m := ⟨e.a,ha⟩
      let b : Fin m := ⟨e.b,hb⟩
      obtain ⟨g,hg,next⟩ := ih (frame.move a b) tail
      refine ⟨g,hg,?_⟩
      have swap := lift_exchange f a b (fun h => ne (congrArg Fin.val h)) θ
      rw [List.map_cons, matrix, Matrix.mul_assoc]
      change action m θ [] ⟨"swap",[e.a,e.b],[],0⟩ * Placement.J f = _ at swap
      simp only [Mark.emit,swap]
      exact next
    · simp [valid,List.all_eq_true] at ok
      obtain ⟨⟨w,_⟩,tail⟩ := ok
      obtain ⟨g,hg,next⟩ := ih frame tail
      refine ⟨g,hg,?_⟩
      simp only [List.map_cons,Mark.emit,decode,matrix]
      rw [Matrix.mul_assoc, lift_action frame u w, ← Matrix.mul_assoc, next, Matrix.mul_assoc]

/-- A program with one block has one layout at its entry. -/
theorem single_start {src dst : Flow} {parts : Array Part} (ok : check n m xs src dst parts)
    (size : dst.blocks.size = 1) (i : ℕ) : start xs parts i = xs := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,same,less,first⟩,_⟩,_⟩ := ok
  by_cases hi : i = 0
  · subst i
    rwa [same,size] at first
  · have none : parts[i]? = none := Array.getElem?_eq_none (by omega)
    simp [start,none]

theorem lift_route {src dst : Flow} {parts : Array Part}
    (ok : check n m xs src dst parts) (size : dst.blocks.size = 1) (θ : String → ℝ) :
    ∃ f g : Fin n ↪ Fin m, Frame xs f ∧ Frame (decode xs (marks parts 0)).2 g ∧
      product m θ {dst with params := []} * Placement.J f =
        Placement.J g * product n θ src := by
  have first := single_start ok size
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨params,len,_⟩,base⟩,blocks⟩ := ok
  obtain ⟨f,frame⟩ := placed_frame base
  have h := (blocks 0 (by omega)).2
  rw [first] at h
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,b,_⟩,cert⟩ := h
  obtain ⟨g,last,eq⟩ := lift_marks frame _ cert θ
  refine ⟨f,g,frame,last,?_⟩
  simp only [product,params,a,b]
  exact eq

end LLVQM.Target.Projective
