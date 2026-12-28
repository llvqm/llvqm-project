import LLVQM.Flow

/-! The target envelope leaves the portable llvqm.ir/1 format unchanged.
    Wire labels and provenance are separate from the logical result slots. -/
namespace LLVQM.Target
open Lean

structure Origin where
  block : Nat
  instruction : Nat
  /-- Sorted indices within this block, including the anchor, for a join. -/
  contributors : List Nat := []
  deriving Repr, BEq

instance : FromJson Origin where
  fromJson? o := do
    let block ← o.getObjValAs? Nat "block"
    let instruction ← o.getObjValAs? Nat "instruction"
    let contributors ← match o.getObjVal? "contributors" with
      | .ok value => fromJson? value
      | .error _ => pure []
    return {block, instruction, contributors}

instance : ToJson Origin where
  toJson o :=
    let base := [("block", toJson o.block), ("instruction", toJson o.instruction)]
    Json.mkObj (if o.contributors.isEmpty then base else ("contributors",toJson o.contributors) :: base)

/-- Each operation has a location in its input block. Native lowering can
    repeat a location for each instruction in a decomposition. -/
structure Program where
  schema : String := "llvqm.target/1"
  device : String
  revision : String
  angleUnit : String := "radian"
  placement : List Nat
  ancilla : Option Nat := none
  flow : Flow
  origins : Array (List Origin)
  deriving Repr, ToJson, FromJson

def identity (p : Checked) (device revision : String) : Program :=
  { device, revision, flow := p.flow, placement := List.range p.flow.qubits
    origins := p.flow.blocks.mapIdx fun i b =>
      b.ops.mapIdx fun j _ => ⟨i,j,[]⟩ }

/-- Equality of the complete flow includes exact angles, control edges,
    private slots, output order, register names and coefficient assumptions. -/
theorem identity_preserves (p : Checked) (device revision : String) :
    let t := identity p device revision
    t.flow = p.flow ∧ t.flow.check = .ok () ∧
      (∀ q, q < p.flow.qubits → t.placement[q]? = some q) ∧
      ∀ (i j : Nat) (b : Block) (op : Op), p.flow.blocks[i]? = some b →
        b.ops[j]? = some op → (t.origins[i]?.bind (·[j]?)) = some ⟨i,j,[]⟩ := by
  refine ⟨rfl, p.valid, ?_, ?_⟩
  · intro q hq
    simp [identity, hq]
  · intro i j b op hi hj
    simp [identity, Array.getElem?_mapIdx, hi, List.getElem?_mapIdx, hj]

end LLVQM.Target
