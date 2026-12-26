import LLVQM.Routing

/-! Check a physical trace against an independent logical block. The
denotational proof uses the actual wire operands at each intermediate layout. -/
namespace LLVQM.Routing.Transport

def valid (m : Nat) (xs : List Nat) : List Mark → Bool
  | [] => true
  | ⟨_,.exchange e⟩ :: ms =>
    e.a < m && e.b < m && e.a != e.b && valid m (e.move xs) ms
  | ⟨_,.execute u⟩ :: ms =>
    u.wires.all xs.contains &&
    ((u.name != "measure" && u.name != "reset") || u.wires.length == 1) && valid m xs ms

/-- `layout` gives the entry layout of each block. -/
def agrees (m : Nat) (layout : Nat → List Nat) (xs : List Nat) (src dst : Block)
    (ms : List Mark) : Bool :=
  let pair := decode xs ms
  decide (src.ops = pair.1 ∧ dst.ops = ms.map Mark.emit ∧ src.test = dst.test ∧
    src.one = dst.one ∧ src.zero = dst.zero ∧ src.output = dst.output ∧
    ∀ k ∈ next src, pair.2 = layout k) && valid m xs ms

def marks (parts : Array Part) (i : Nat) :=
  ((parts[i]?).map Part.trace).getD []

def placed (n m : Nat) (xs : List Nat) : Bool :=
  decide (xs.length = n ∧ xs.Nodup) && xs.all (· < m)

/-- The program starts in its last block, in the initial placement. -/
def check (n m : Nat) (xs : List Nat) (src dst : Flow) (parts : Array Part) :=
  decide (src.params = [] ∧ src.blocks.size = dst.blocks.size ∧ parts.size ≤ src.blocks.size ∧
    start xs parts (src.blocks.size-1) = xs) && placed n m xs &&
  (List.range src.blocks.size).all fun i =>
    placed n m (start xs parts i) &&
    agrees m (start xs parts) (start xs parts i) (src.blocks[i]?.getD {}) (dst.blocks[i]?.getD {})
      (marks parts i)

end LLVQM.Routing.Transport
