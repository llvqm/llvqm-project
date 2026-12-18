import LLVQM.Routing
import LLVQMProofs.Placement
import LLVQMProofs.Kingston.Flow

/-! Matrix semantics of inserted exchanges, erasure of the admitted trace
and correctness of specializing repeated tests. -/
noncomputable section
namespace LLVQM.Routing
open Quantum IR.Exact IR.Exact.Kingston Matrix Function
variable {n m : ℕ}

private theorem triple (i : Basis m) (a b : Fin m) (ne : a ≠ b) :
    let j := update i b (i a != i b)
    let k := update j a (j b != j a)
    update k b (k a != k b) = i ∘ Equiv.swap a b := by
  dsimp only
  funext x
  by_cases ha : x = a
  · subst x
    cases h : i a <;> cases k : i b <;> simp [ne, h, k]
  by_cases hb : x = b
  · subst x
    cases h : i a <;> cases k : i b <;> simp [ne, Ne.symm ne, h]
  simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]

theorem swap_entry (a b : Fin m) (ne : a ≠ b) (i j : Basis m) :
    (Gates.swap m [] a b).val i j = if i ∘ Equiv.swap a b = j then 1 else 0 := by
  rw [← IR.Exact.swap_spec, IR.Exact.swap]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_one (wire m [a.val] b.val (x : Mat ℂ))]
  simp only [Matrix.mul_assoc]
  rw [cx_mul ne, Matrix.one_mul, cx_mul ne.symm, cx_mul ne, triple _ _ _ ne, Matrix.one_apply]

private theorem swapped (f : Fin n ↪ Fin m) (a b : Fin m) (i : Basis n) :
    Placement.expand (f.trans (Equiv.swap a b).toEmbedding) i =
      Placement.expand f i ∘ Equiv.swap a b := by
  funext x
  let s := Equiv.swap a b
  by_cases h : ∃ p, f p = s x
  · obtain ⟨p,hp⟩ := h
    have hx : (f.trans s.toEmbedding) p = x := by
      change s (f p) = x
      rw [hp]
      exact Equiv.swap_apply_self _ _ _
    change Placement.expand (f.trans s.toEmbedding) i x = Placement.expand f i (s x)
    rw [← hx, Placement.at_active, hx, ← hp, Placement.at_active]
  · have hx : ¬∃ p, (f.trans s.toEmbedding) p = x := by
      rintro ⟨p,hp⟩
      change s (f p) = x at hp
      apply h
      exact ⟨p, by rw [← hp]; exact (Equiv.swap_apply_self _ _ _).symm⟩
    change Placement.expand (f.trans s.toEmbedding) i x = Placement.expand f i (s x)
    rw [Placement.at_idle _ _ _ hx, Placement.at_idle _ _ _ h]

theorem exchange (f : Fin n ↪ Fin m) (a b : Fin m) (ne : a ≠ b) :
    (Gates.swap m [] a b).val * Placement.J f =
      Placement.J (f.trans (Equiv.swap a b).toEmbedding) := by
  ext i j
  rw [Placement.lift_right, swap_entry a b ne, Placement.J, Matrix.of_apply, swapped]
  have inv (x : Basis m) : x ∘ Equiv.swap a b ∘ Equiv.swap a b = x := by
    funext k
    simp
  have iff : i ∘ Equiv.swap a b = Placement.expand f j ↔
      i = Placement.expand f j ∘ Equiv.swap a b := by
    constructor
    · intro h
      rw [← h]
      exact (inv i).symm
    · intro h
      rw [h]
      exact inv _
  exact if_congr iff rfl rfl


theorem edge_agrees (e : Edge) (ha : e.a < m) (hb : e.b < m) (i : Fin m) :
    e.flip i.val = (Equiv.swap (⟨e.a,ha⟩ : Fin m) ⟨e.b,hb⟩ i).val := by
  simp [Edge.flip, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl

theorem lower_sound {g : Graph} {labels : List ℕ} {node : Block × List Hint} {part : Part}
    (ok : lowerBlock g labels node = .ok part) :
    (∀ mark ∈ part.trace, Mark.supported g labels mark) ∧
    decode labels part.trace = (node.1.ops, part.exit) ∧
    (node.1.test ≠ -1 → part.exit = labels) := by
  unfold lowerBlock at ok
  cases hp : propose labels 0 node.1.ops node.2 with
  | error e => rw [hp] at ok; contradiction
  | ok trace =>
    simp only [hp, bind, Except.bind] at ok
    split at ok
    · contradiction
    split at ok
    case isFalse => contradiction
    rename_i supported
    cases hd : decode labels trace with
    | mk ops final =>
      simp only [hd] at ok
      split at ok
      case isFalse => contradiction
      rename_i same
      split at ok
      case isFalse => contradiction
      rename_i exit
      cases ok
      subst ops
      exact ⟨List.all_eq_true.mp supported, hd, fun nonterminal => exit.resolve_left nonterminal⟩


def recover (r : Routed) : Flow :=
  {r.program.flow with
    qubits := r.program.placement.length
    blocks := r.program.flow.blocks.zipWith (fun b part =>
      {b with ops := (decode r.program.placement part.trace).1}) r.parts}

theorem successful {p : Checked} {d rev : String} {labels : List ℕ} {g : Graph}
    {hints : Array (List Hint)} {r : Routed}
    (ok : route p d rev labels g hints = .ok r) :
    r.program = render p d rev labels r.parts ∧ r.program.flow.check = .ok () ∧
    recover r = p.flow ∧ r.parts.size = p.flow.blocks.size ∧
    ∀ i (hi : i < p.flow.blocks.size) (hj : i < r.parts.size),
      (∀ mark ∈ r.parts[i].trace, Mark.supported g labels mark) ∧
      (p.flow.blocks[i].test ≠ -1 → r.parts[i].exit = labels) := by
  unfold route at ok
  cases hc : Placement.check p.flow labels g.capacity none with
  | error e => rw [hc] at ok; contradiction
  | ok u =>
    simp only [hc, bind, Except.bind] at ok
    split at ok
    case isFalse => contradiction
    rename_i len
    cases hm : (p.flow.blocks.zip hints).mapM (lowerBlock g labels) with
    | error e => rw [hm] at ok; contradiction
    | ok parts =>
      simp only [hm] at ok
      cases hv : (render p d rev labels parts).flow.check with
      | error e => rw [hv] at ok; contradiction
      | ok t =>
        cases t
        rw [hv] at ok
        cases ok
        have width : labels.length = p.flow.qubits := by
          unfold Placement.check at hc
          split at hc
          · contradiction
          · exact Decidable.of_not_not (by assumption)
        obtain ⟨size, each⟩ := Optimize.array_mapM_spec _ _ _ hm
        rw [Array.size_zip, len, min_self] at size
        have atIndex (i : ℕ) (hi : i < p.flow.blocks.size) (hj : i < parts.size) :
            lowerBlock g labels (p.flow.blocks[i], hints[i]'(by omega)) = .ok parts[i] := by
          have h := each i
          rw [Array.getElem?_eq_getElem (by simp [len, hi]), Array.getElem_zip,
            Array.getElem?_eq_getElem hj] at h
          simp only [Option.mapM] at h
          cases hl : lowerBlock g labels (p.flow.blocks[i], hints[i]'(by omega)) with
          | error e => rw [hl] at h; contradiction
          | ok part =>
            rw [hl] at h
            cases h
            rfl
        refine ⟨rfl, hv, ?_, size, ?_⟩
        · have blocks : (p.flow.blocks.zipWith
              (fun b part => {b with ops := part.trace.map Mark.emit}) parts).zipWith
              (fun b part => {b with ops := (decode labels part.trace).1}) parts =
              p.flow.blocks := by
            apply Array.ext
            · simp [size]
            intro i hi hj
            have h := (lower_sound (atIndex i hj (by omega))).2.1
            simp only [Array.getElem_zipWith, h]
          simp only [recover, render, width, blocks]
        · intro i hi hj
          have ha := lower_sound (atIndex i hi hj)
          exact ⟨ha.1, ha.2.2⟩


open LLVQM.Dynamic

def Agrees (known : Facts) (p : Path n) :=
  ∀ q b, (q,b) ∈ known → p.bits q = b

private theorem unchanged {θ : String → ℝ} {ps : List String} {op : LLVQM.Op}
    {p r : Path n} {q : ℕ} (h : r ∈ step θ ps op p)
    (keep : ¬(op.name = "measure" ∧ op.slot = q)) : r.bits q = p.bits q := by
  unfold step at h
  dsimp only at h
  split at h
  · rename_i hm
    have ne : q ≠ op.slot := fun e => keep ⟨hm,e.symm⟩
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact update_of_ne ne _ _
  · split at h
    · cases List.mem_singleton.mp h; rfl
    · split at h <;> cases List.mem_singleton.mp h <;> rfl

private theorem still_true {θ : String → ℝ} {ps : List String} {ops : List LLVQM.Op}
    {p r : Path n} {q : ℕ} (h : r ∈ code θ ps ops [p])
    (keep : ∀ op ∈ ops, ¬(op.name = "measure" ∧ op.slot = q)) : r.bits q = p.bits q := by
  induction ops using List.reverseRecOn generalizing r with
  | nil => cases List.mem_singleton.mp h; rfl
  | append_singleton ops op ih =>
    rw [code_append] at h
    change r ∈ (code θ ps ops [p]).flatMap (step θ ps op) at h
    obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp h
    exact (unchanged hr (keep op (by simp))).trans
      (ih ha (fun op' hm => keep op' (by simp [hm])))

theorem facts_preserved {θ : String → ℝ} {ps : List String} {ops : List LLVQM.Op}
    {p r : Path n} {f : Facts} (known : Agrees f p) (h : r ∈ code θ ps ops [p]) :
    Agrees (remaining f ops) r := by
  intro q b hb
  obtain ⟨mem, keep⟩ := List.mem_filter.mp hb
  exact (still_true h (by simpa using keep)).trans (known q b mem)

def executeTree (c : Flow) (θ : String → ℝ) : Tree → Path n → List (Path n)
  | .stop, p => [finish [] p]
  | .done i, p =>
    let b := c.blocks[i]?.getD {}
    (code θ c.params b.ops [p]).flatMap fun r => [finish b.output r]
  | .next i tail, p =>
    let b := c.blocks[i]?.getD {}
    (code θ c.params b.ops [p]).flatMap (executeTree c θ tail)
  | .branch i slot one zero, p =>
    let b := c.blocks[i]?.getD {}
    (code θ c.params b.ops [p]).flatMap fun r =>
      if r.bits slot then executeTree c θ one r else executeTree c θ zero r


private theorem flat_congr {α β : Type} {xs : List α} {a b : α → List β}
    (h : ∀ x ∈ xs, a x = b x) : xs.flatMap a = xs.flatMap b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem known_edge {f : Facts} {r : Path n} {b : Block} {j : ℕ}
    (facts : Agrees (remaining f b.ops) r) (hd : decideBranch f b = some j) :
    (if b.test = -2 ∨ r.bits b.test.toNat then b.one else b.zero) = j := by
  unfold decideBranch at hd
  split at hd
  · rename_i h
    simpa [h] using hd
  · rename_i h
    split at hd
    · contradiction
    cases hl : (remaining f b.ops).lookup b.test.toNat with
    | none => rw [hl] at hd; contradiction
    | some x =>
      rw [hl] at hd
      obtain ⟨l₁,l₂,hl',_⟩ := List.lookup_eq_some_iff.mp hl
      have hx := facts b.test.toNat x (by rw [hl']; simp)
      simpa [h, hx] using hd

private theorem record {f : Facts} {r : Path n} {q : ℕ} {v : Bool}
    (h : Agrees f r) (bit : r.bits q = v) : Agrees ((q,v) :: f) r := by
  intro i b mem
  rcases List.mem_cons.mp mem with eq | mem
  · cases eq; exact bit
  · exact h i b mem

theorem specialize_preserves (c : Flow) (θ : String → ℝ) (fuel i : ℕ)
    (p : Path n) (f : Facts) (known : Agrees f p) :
    executeTree c θ (specialize c fuel i f) p = walk c θ fuel i p := by
  induction fuel generalizing i p f with
  | zero => rfl
  | succ fuel ih =>
    rw [specialize, walk]
    generalize hb : c.blocks[i]?.getD {} = b
    by_cases ht : b.test = -1
    · simp only [ht, ite_true, executeTree, hb]
    simp only [ht, ite_false]
    cases hd : decideBranch f b with
    | some j =>
      simp only [executeTree, hb]
      apply flat_congr
      intro r hr
      have h := facts_preserved known hr
      rw [known_edge h hd]
      exact ih j r _ h
    | none =>
      have nj : b.test ≠ -2 := by
        intro hj
        simp [decideBranch, hj] at hd
      simp only [executeTree, hb, nj, false_or]
      apply flat_congr
      intro r hr
      have h := facts_preserved known hr
      cases he : r.bits b.test.toNat <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
        exact ih _ r _ (record h he)

theorem preserves_walk {p : Checked} {d rev : String} {labels : List ℕ} {g : Graph}
    {hints : Array (List Hint)} {r : Routed}
    (ok : route p d rev labels g hints = .ok r) (θ : String → ℝ)
    (fuel i : ℕ) (path : Path p.flow.qubits) :
    executeTree (recover r) θ (specialize (recover r) fuel i []) path =
      walk p.flow θ fuel i path := by
  rw [(successful ok).2.2.1]
  exact specialize_preserves _ _ _ _ _ _ (by simp [Agrees])

end LLVQM.Routing
