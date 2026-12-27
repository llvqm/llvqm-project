import LLVQM.Flow

/-! The logical -O3 scheduler. Keep the source index with the operation
    so the emitted circuit and the debugger use the same permutation. -/
namespace LLVQM
namespace Grouping

abbrev Item := Op × Nat

structure State where
  last : Std.HashMap Nat Nat := {}
  groups : Array (List Item) := #[]

def movable (x : Op) : Bool :=
  !x.wires.isEmpty && !["measure", "reset", "barrier"].contains x.name

def Independent (x y : Op) : Prop :=
  movable x = true ∧ movable y = true ∧ ∀ q ∈ x.wires, q ∉ y.wires

private def mark (m : Std.HashMap Nat Nat) (qs : List Nat) (g : Nat) :=
  qs.foldl (fun a q => a.insert q g) m

private def destination (s : State) (x : Op) : Option Nat := do
  let g ← s.last[x.wires.headD 0]?
  let group ← s.groups[g]?
  let prev ← group.head?
  guard (x.wires.all (fun q => s.last[q]? == some g) && prev.1.wires.length == x.wires.length)
  return g

/-- A group stores its members in reverse order. Only the last group
    touching every operand may receive a gate. Fences clear the index. -/
def add (s : State) (x : Item) : State :=
  if movable x.1 then
    match destination s x.1 with
    | some g => {s with groups := s.groups.modify g (x :: ·)}
    | none => ⟨mark s.last x.1.wires s.groups.size, s.groups.push [x]⟩
  else ⟨{}, s.groups.push [x]⟩

def State.items (s : State) := s.groups.toList.flatMap List.reverse

def schedule (xs : List Op) : List Item := (xs.zipIdx.foldl add {}).items

def block (b : Block) : Block × Array Nat :=
  let items := schedule b.ops
  ({b with ops := items.map Prod.fst}, (items.map Prod.snd).toArray)

private theorem mark_lookup (m : Std.HashMap Nat Nat) (qs : List Nat) (g q : Nat) :
    (mark m qs g)[q]? = if q ∈ qs then some g else m[q]? := by
  unfold mark
  induction qs generalizing m with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons, ih, Std.HashMap.getElem?_insert]
    simp only [List.mem_cons, beq_iff_eq]
    grind

private theorem destination_ok {s : State} {x : Op} {g : Nat}
    (h : destination s x = some g) : ∀ q ∈ x.wires, s.last[q]? = some g := by
  simp [destination, Option.bind_eq_some_iff, guard] at h
  grind [List.all_eq_true]

/-- Every group after the last use of q is free of fences and of q.
    Clearing last at a fence makes the invariant vacuous there. -/
private def Safe (s : State) : Prop :=
  ∀ q g, s.last[q]? = some g → g < s.groups.size ∧
    ∀ j (hj : j < s.groups.size), g < j →
      ∀ y ∈ s.groups[j], movable y.1 = true ∧ q ∉ y.1.wires

private theorem safe_add (s : State) (x : Item) (safe : Safe s) : Safe (add s x) := by
  unfold add
  split
  · rename_i move
    split
    · rename_i g dest
      intro q k hk
      obtain ⟨lt, rest⟩ := safe q k hk
      refine ⟨by simpa using lt, ?_⟩
      intro j hj after y hy
      simp only [Array.getElem_modify] at hy
      split at hy
      · rename_i eq
        rcases List.mem_cons.mp hy with rfl | old
        · refine ⟨move, fun mem => ?_⟩
          have same := Option.some.inj (hk.symm.trans (destination_ok dest q mem))
          omega
        · exact rest j _ after y old
      · exact rest j _ after y hy
    · intro q k hk
      simp only [mark_lookup] at hk
      simp only [Array.size_push]
      split at hk
      · cases hk
        exact ⟨by omega, fun j hj after => by omega⟩
      · rename_i absent
        obtain ⟨lt, rest⟩ := safe q k hk
        refine ⟨by omega, ?_⟩
        intro j hj after y hy
        simp only [Array.getElem_push] at hy
        split at hy
        · exact rest j _ after y hy
        · obtain rfl := List.mem_singleton.mp hy
          exact ⟨move, absent⟩
  · simp [Safe]

section
variable {σ : Type} (eval : σ → Op → σ)
variable (swap : ∀ x y, Independent x y → ∀ z, eval (eval z x) y = eval (eval z y) x)

include swap

private theorem move_past (x : Op) (ys : List Op)
    (ok : ∀ y ∈ ys, Independent x y) (z : σ) :
    ys.foldl eval (eval z x) = eval (ys.foldl eval z) x := by
  induction ys generalizing z with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons, swap x y (ok y (by simp)), List.foldl_cons]
    exact ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)) _

private theorem eval_add (s : State) (x : Item) (safe : Safe s) (z : σ) :
    ((add s x).items.map Prod.fst).foldl eval z =
      eval ((s.items.map Prod.fst).foldl eval z) x.1 := by
  unfold add
  split
  · rename_i move
    split
    · rename_i g dest
      have all := destination_ok dest
      have nonempty : x.1.wires ≠ [] := by simp [movable] at move; exact move.1
      have head := List.head_mem nonempty
      have lt : g < s.groups.toList.length := by simpa using (safe _ g (all _ head)).1
      have cross : ∀ y ∈ ((s.groups.toList.drop (g+1)).flatMap List.reverse).map Prod.fst,
          Independent x.1 y := by
        intro y hy
        obtain ⟨item, hi, rfl⟩ := List.mem_map.mp hy
        obtain ⟨group, hg, hi⟩ := List.mem_flatMap.mp hi
        obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.mp hg
        rw [Array.getElem_toList, List.mem_reverse] at hi
        have later (q) (hq : q ∈ x.1.wires) :=
          (safe q g (all q hq)).2 _ _ (by omega) item hi
        exact ⟨move, (later _ head).1, fun q hq => (later q hq).2⟩
      simp only [State.items, Array.toList_modify, List.modify_eq_take_cons_drop lt]
      have cut := List.take_append_drop (g+1) s.groups.toList
      rw [List.take_succ_eq_append_getElem lt] at cut
      conv => rhs; rw [← cut]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.reverse_cons,
        List.append_nil, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      exact move_past eval swap x.1 _ cross _
    · simp [State.items]
  · simp [State.items]

private theorem eval_fold (xs : List Item) (s : State) (safe : Safe s) (z : σ) :
    ((xs.foldl add s).items.map Prod.fst).foldl eval z =
      (xs.map Prod.fst).foldl eval ((s.items.map Prod.fst).foldl eval z) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (safe_add s x safe), eval_add eval swap s x safe]
    rfl

/-- Any semantics in which disjoint gates commute is preserved by the
    actual schedule, including the movement of gates into earlier groups. -/
theorem schedule_preserves (xs : List Op) (z : σ) :
    ((schedule xs).map Prod.fst).foldl eval z = xs.foldl eval z := by
  unfold schedule
  rw [eval_fold eval swap _ _ (by simp [Safe]), List.zipIdx_map_fst]
  rfl

end
end Grouping

def Checked.groupWires (p : Checked) : Result (Checked × Array (Array Nat)) := do
  let rows := p.flow.blocks.map Grouping.block
  let grouped ← Flow.validate { p.flow with blocks := rows.map Prod.fst }
  return (grouped, rows.map Prod.snd)

theorem Grouping.successful (p q : Checked) (order : Array (Array Nat))
    (ok : p.groupWires = .ok (q, order)) :
    q.flow = {p.flow with blocks := p.flow.blocks.map (Prod.fst ∘ Grouping.block)} ∧
    order = p.flow.blocks.map (Prod.snd ∘ Grouping.block) := by
  unfold Checked.groupWires at ok
  simp only [Array.map_map] at ok
  cases h : Flow.validate {p.flow with blocks := p.flow.blocks.map (Prod.fst ∘ Grouping.block)} with
  | error msg => rw [h] at ok; contradiction
  | ok result =>
    rw [h] at ok
    cases ok
    exact ⟨(Flow.validate_sound h).1, rfl⟩

end LLVQM
