import LLVQM.Routing
import LLVQMProofs.Placement
import LLVQMProofs.Kingston.Flow

/-! Matrix semantics of inserted exchanges, erasure of the admitted trace
and correctness of specializing repeated tests. -/
noncomputable section
namespace LLVQM.Routing
open Quantum IR.Exact IR.Exact.Kingston Matrix Function
variable {n m : ℕ}

theorem swap_entry (a b : Fin m) (ne : a ≠ b) (i j : Basis m) :
    (Gates.swap m [] a b).val i j = if i ∘ Equiv.swap a b = j then 1 else 0 := by
  rw [← IR.Exact.swap_spec]
  exact IR.Exact.Kingston.swap_entry a b ne i j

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

theorem lower_sound {g : Graph} {labels : List ℕ} {node : Leg} {part : Part}
    (ok : lowerBlock g labels node = .ok part) :
    (∀ mark ∈ part.trace, Mark.supported g labels mark) ∧ part.entry = node.entry ∧
    decode (node.entry.getD labels) part.trace = (node.block.ops, part.exit) := by
  unfold lowerBlock at ok
  dsimp only at ok
  cases hp : propose (node.entry.getD labels) 0 node.block.ops node.hints with
  | error e => rw [hp] at ok; contradiction
  | ok trace =>
    simp only [hp, bind, Except.bind] at ok
    split at ok
    · contradiction
    split at ok
    case isFalse => contradiction
    rename_i supported
    cases hd : decode (node.entry.getD labels) trace with
    | mk ops final =>
      simp only [hd] at ok
      split at ok
      case isFalse => contradiction
      rename_i same
      cases ok
      subst ops
      exact ⟨List.all_eq_true.mp supported, rfl, hd⟩


def recover (r : Routed) : Flow :=
  {r.program.flow with
    qubits := r.program.placement.length
    blocks := r.program.flow.blocks.zipWith (fun b part =>
      {b with ops := (decode (part.entry.getD r.program.placement) part.trace).1}) r.parts}

theorem successful {p : Checked} {d rev : String} {labels : List ℕ} {g : Graph}
    {hints : Array (List Hint)} {r : Routed}
    (ok : route p d rev labels g hints = .ok r) :
    r.program = render p d rev labels r.parts ∧ r.program.flow.check = .ok () ∧
    recover r = p.flow ∧ r.parts.size = p.flow.blocks.size ∧
    ∀ i (hi : i < p.flow.blocks.size) (hj : i < r.parts.size),
      (∀ mark ∈ r.parts[i].trace, Mark.supported g labels mark) ∧
      ∀ k ∈ next p.flow.blocks[i], r.parts[i].exit = start labels r.parts k := by
  unfold route at ok
  cases hc : Placement.check p.flow labels g.capacity none with
  | error e => rw [hc] at ok; contradiction
  | ok u =>
    simp only [hc, bind, Except.bind] at ok
    split at ok
    case isFalse => contradiction
    rename_i len
    generalize hn : (p.flow.blocks.mapIdx fun i b => Leg.mk b (hints[i]?.getD [])
      ((arrange labels (p.flow.blocks.zip hints))[i]?.join)) = nodes at ok
    have blockAt (i : ℕ) (hi : i < p.flow.blocks.size) :
        ∃ hs e, nodes[i]? = some ⟨p.flow.blocks[i],hs,e⟩ := by
      subst nodes
      refine ⟨hints[i]?.getD [],(arrange labels (p.flow.blocks.zip hints))[i]?.join,?_⟩
      simp only [Array.getElem?_mapIdx, Array.getElem?_eq_getElem hi, Option.map_some]
    have count : nodes.size = p.flow.blocks.size := by subst nodes; simp
    cases hm : nodes.mapM (lowerBlock g labels) with
    | error e => rw [hm] at ok; contradiction
    | ok parts =>
      simp only [hm] at ok
      split at ok
      case isFalse => contradiction
      rename_i edges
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
        rw [count] at size
        have atIndex (i : ℕ) (hi : i < p.flow.blocks.size) (hj : i < parts.size) :
            (∀ mark ∈ parts[i].trace, Mark.supported g labels mark) ∧
            decode (parts[i].entry.getD labels) parts[i].trace =
              (p.flow.blocks[i].ops, parts[i].exit) := by
          have h := each i
          obtain ⟨hs,e,node⟩ := blockAt i hi
          rw [node, Array.getElem?_eq_getElem hj] at h
          simp only [Option.mapM] at h
          cases hl : lowerBlock g labels ⟨p.flow.blocks[i],hs,e⟩ with
          | error e => rw [hl] at h; contradiction
          | ok part =>
            rw [hl] at h
            cases h
            obtain ⟨a,b,c⟩ := lower_sound hl
            exact ⟨a, by rw [b]; exact c⟩
        refine ⟨rfl, hv, ?_, size, ?_⟩
        · have blocks : (p.flow.blocks.zipWith
              (fun b part => {b with ops := part.trace.map Mark.emit}) parts).zipWith
              (fun b part => {b with ops := (decode (part.entry.getD labels) part.trace).1}) parts =
              p.flow.blocks := by
            apply Array.ext
            · simp [size]
            intro i hi hj
            have h := (atIndex i hj (by omega)).2
            simp only [Array.getElem_zipWith, h]
          simp only [recover, render, width, blocks]
        · intro i hi hj
          refine ⟨(atIndex i hi hj).1, fun k hk => ?_⟩
          simp only [joined, List.all_eq_true, List.mem_range, beq_iff_eq] at edges
          have h := edges i hi k (by simpa [hi] using hk)
          simpa [hj] using h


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

/-- Execute the array returned by the kernel, starting from a node index. -/
def executeNodes (c : Flow) (ns : Array Node) (θ : String → ℝ) :
    Nat → Nat → Path n → List (Path n)
  | 0, _, p => [finish [] p]
  | fuel+1, j, p =>
    let u := ns[j]?.getD default
    let b := c.blocks[u.block]?.getD {}
    (code θ c.params b.ops [p]).flatMap fun r =>
      if u.test = -1 then [finish b.output r]
      else executeNodes c ns θ fuel
        (if u.test = -2 ∨ r.bits u.test.toNat then u.one else u.zero) r

private theorem forgetFacts {f : Facts} {p : Path n} (h : Agrees f p)
    (keep : Nat × Bool → Bool) : Agrees (f.filter keep) p := by
  intro i b hb
  exact h i b (List.mem_filter.mp hb).1

private theorem memo_sound {c : Flow} {ns : Array Node} {memo : Memo} {live : Live}
    (valid : memo.toList.all (nodeValid c ns memo live) = true)
    (θ : String → ℝ) (fuel : Nat) {i j : Nat} {f : Facts} {p : Path n}
    (link : memo[(i, f)]? = some j) (known : Agrees f p) :
    executeNodes c ns θ fuel j p = walk c θ fuel i p := by
  induction fuel generalizing i j f p with
  | zero => rfl
  | succ fuel ih =>
    have ok := List.all_eq_true.mp valid ((i, f), j)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr link)
    simp only [nodeValid, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨_, block⟩, edge⟩ := ok
    rw [executeNodes, walk]
    simp only [block]
    generalize hb : c.blocks[i]?.getD {} = b at edge ⊢
    by_cases ht : b.test = -1
    · simp only [ht, ↓reduceIte, beq_iff_eq] at edge
      simp only [edge, ht, ↓reduceIte]
    simp only [ht, ↓reduceIte] at edge
    apply flat_congr
    intro r hr
    have hr' := facts_preserved known hr
    cases hd : decideBranch f b with
    | some k =>
      simp only [hd, Bool.and_eq_true, beq_iff_eq] at edge
      obtain ⟨⟨jump, next⟩, _⟩ := edge
      simp only [jump, ht, ↓reduceIte, true_or, known_edge hr' hd]
      exact ih next (forgetFacts hr' _)
    | none =>
      have nj : b.test ≠ -2 := by
        intro hj
        simp [decideBranch, hj] at hd
      simp only [hd, Bool.and_eq_true, beq_iff_eq] at edge
      obtain ⟨⟨test, one⟩, zero⟩ := edge
      simp only [test, ht, nj, false_or, ↓reduceIte]
      cases bit : r.bits b.test.toNat
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih zero (forgetFacts (record hr' bit) _)
      · simp only [↓reduceIte]
        exact ih one (forgetFacts (record hr' bit) _)

/-- Every successful compact view has the source's full ordered path semantics.
    The certificate checks shared suffixes once, independent of path count. -/
theorem structured_preserves {c : Flow} {ns : Array Node} {rules : Nat}
    (ok : structuredFlow c rules = .ok ns) (θ : String → ℝ) (fuel : Nat) (p : Path n) :
    executeNodes c ns θ fuel (ns.size-1) p = walk c θ fuel (c.blocks.size-1) p := by
  unfold structuredFlow at ok
  cases hq : c.validate with
  | error => rw [hq] at ok; contradiction
  | ok q =>
    simp only [hq, bind, Except.bind, structured] at ok
    cases hp : proposeView q rules with
    | error => rw [hp] at ok; contradiction
    | ok view =>
      obtain ⟨nodes, memo, live⟩ := view
      simp only [hp] at ok
      cases hv : validView q.flow nodes memo live with
      | false => rw [hv] at ok; contradiction
      | true =>
        simp only [hv, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
        subst nodes
        rw [← (Flow.validate_sound hq).1]
        simp only [validView, Bool.and_eq_true, beq_iff_eq] at hv
        exact memo_sound hv.2 θ fuel hv.1 (by simp [Agrees])

theorem preserves_walk {p : Checked} {d rev : String} {labels : List ℕ} {g : Graph}
    {hints : Array (List Hint)} {r : Routed}
    (ok : route p d rev labels g hints = .ok r) (θ : String → ℝ)
    (fuel i : ℕ) (path : Path p.flow.qubits) :
    executeTree (recover r) θ (specialize (recover r) fuel i []) path =
      walk p.flow θ fuel i path := by
  rw [(successful ok).2.2.1]
  exact specialize_preserves _ _ _ _ _ _ (by simp [Agrees])

end LLVQM.Routing
