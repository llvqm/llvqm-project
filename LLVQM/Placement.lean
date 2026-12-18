import LLVQM.Target.Model

/-! Physical labels belong to the quantum operands. Result addresses belong to
the classical store and stay fixed, including at shared successors. -/
namespace LLVQM.Placement

def address (labels : List Nat) (q : Nat) : Nat := labels[q]?.getD labels.length

def renameOp (f : Nat → Nat) (op : Op) : Op := {op with wires := op.wires.map f}

def renameBlock (f : Nat → Nat) (b : Block) : Block := {b with ops := b.ops.map (renameOp f)}

def rename (f : Nat → Nat) (size : Nat) (source : Flow) : Flow :=
  {source with qubits := size, blocks := source.blocks.map (renameBlock f)}

/-- A sparse labeling needs only the prefix ending at the last used wire. -/
def span (labels : List Nat) := labels.foldl (fun n i => max n (i+1)) 0

def covered (source : Flow) (labels : List Nat) : Bool :=
  source.blocks.all fun b => b.ops.all fun op => op.wires.all (· < labels.length)

/-- A proposed entry table, if supplied, must agree at *every* block. This pass
uses a single labeling on all edges. Routing may change it locally and undo the
change before transferring control. -/
def check (source : Flow) (labels : List Nat) (capacity : Nat)
    (entries : Option (List (List Nat))) : Result Unit :=
  if labels.length ≠ source.qubits then .error "placement width mismatch"
  else if ¬labels.Nodup then .error "duplicate physical address"
  else if ¬labels.all (· < capacity) then .error "placement exceeds device capacity"
  else if ¬covered source labels then .error "unmapped logical wire"
  else if entries.getD (List.replicate source.blocks.size labels) ≠
      List.replicate source.blocks.size labels then
    .error "inconsistent block placement at a control-flow join"
  else .ok ()

def place (p : Checked) (device revision : String) (labels : List Nat) (capacity : Nat)
    (entries : Option (List (List Nat)) := none) : Result Target.Program := do
  check p.flow labels capacity entries
  let flow := rename (address labels) (span labels) p.flow
  flow.check
  return {Target.identity p device revision with flow, placement := labels}

/-- Interpret operations on the active wires in logical coordinate order. -/
def logical (p : Target.Program) : Flow :=
  rename p.placement.idxOf p.placement.length p.flow

theorem address_inverse {labels : List Nat} (unique : labels.Nodup)
    {i : Nat} (hi : i < labels.length) :
    labels.idxOf (address labels i) = i := by
  simpa [address, hi] using unique.idxOf_getElem i hi

theorem undo {source : Flow} {labels : List Nat} (len : labels.length = source.qubits)
    (unique : labels.Nodup) (ok : covered source labels) :
    rename labels.idxOf labels.length (rename (address labels) (span labels) source) = source := by
  simp only [covered, Array.all_eq_true_iff_forall_mem, List.all_eq_true, decide_eq_true_eq] at ok
  have blocks : source.blocks.map (renameBlock labels.idxOf ∘ renameBlock (address labels)) =
      source.blocks := by
    refine Eq.trans (Array.map_congr_left (g := id) ?_) (Array.map_id _)
    intro b hb
    have ops : b.ops.map (renameOp labels.idxOf ∘ renameOp (address labels)) = b.ops := by
      refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
      intro op hop
      have wires : op.wires.map (labels.idxOf ∘ address labels) = op.wires := by
        refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
        exact fun i hi => address_inverse unique (ok b hb op hop i hi)
      simp only [Function.comp_apply, renameOp, List.map_map, wires, id_eq]
    simp only [Function.comp_apply, renameBlock, List.map_map, ops, id_eq]
  simp only [rename, Array.map_map, blocks, len]

theorem successful {p : Checked} {device revision : String} {labels : List Nat} {capacity : Nat}
    {entries : Option (List (List Nat))} {q : Target.Program}
    (ok : place p device revision labels capacity entries = .ok q) :
    q.placement = labels ∧ labels.length = p.flow.qubits ∧ labels.Nodup ∧
    (∀ i ∈ labels, i < capacity) ∧
    (∀ table, entries = some table → table = List.replicate p.flow.blocks.size labels) ∧
    q.flow = rename (address labels) (span labels) p.flow ∧
    q.flow.check = .ok () ∧ logical q = p.flow := by
  unfold place at ok
  cases hc : check p.flow labels capacity entries with
  | error e => rw [hc] at ok; contradiction
  | ok u =>
    cases u
    rw [hc] at ok
    cases hv : (rename (address labels) (span labels) p.flow).check with
    | error e => simp [hv, bind, Except.bind] at ok
    | ok v =>
      cases v
      simp only [bind, Except.bind, hv, pure, Except.pure, Except.ok.injEq] at ok
      subst q
      unfold check at hc
      split at hc
      · contradiction
      rename_i len
      split at hc
      · contradiction
      rename_i nodup
      split at hc
      · contradiction
      rename_i cap
      split at hc
      · contradiction
      rename_i cov
      split at hc
      · contradiction
      rename_i joins
      simp only [ne_eq, Decidable.not_not, List.all_eq_true, decide_eq_true_eq] at len nodup cap cov joins
      refine ⟨rfl, len, nodup, cap, ?_, rfl, hv, undo len nodup cov⟩
      intro table ht
      simpa [ht] using joins

end LLVQM.Placement
