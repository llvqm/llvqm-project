import LLVQMProofs.Dynamic
import LLVQMProofs.Fold
import LLVQMProofs.Rules
import LLVQMProofs.Kingston.Realize

noncomputable section
namespace LLVQM.Dynamic
open Quantum Matrix
variable {n : ℕ}

open LLVQM.Optimize LLVQM.OpenQASM.Kingston IR

private def Ordinary (op : Op) : Prop :=
  op.name ≠ "measure" ∧ op.name ≠ "reset" ∧ op.name ≠ "barrier"

private theorem plain_call (op : Op) (ps : List String) (h : plain op = true) :
    Ordinary op ∧ op.asCall ps = op.asCall [] := by
  simp [plain] at h
  obtain ⟨⟨⟨empty, m⟩, r⟩, b⟩ := h
  exact ⟨⟨m,r,b⟩, by simp [Op.asCall, empty]⟩

private theorem cancel_calls (ps passes : List String) (a b : Op)
    (ok : cancellable passes a b = true) :
    Ordinary a ∧ Ordinary b ∧ ∃ x y, a.asCall ps = .ok x ∧ b.asCall ps = .ok y ∧ Inverse x y := by
  simp only [cancellable, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨_,ha⟩,hb⟩,pair⟩ := ok
  obtain ⟨oa,ea⟩ := plain_call a ps ha
  obtain ⟨ob,eb⟩ := plain_call b ps hb
  refine ⟨oa, ob, ?_⟩
  rw [ea,eb]
  split at pair
  · exact ⟨_,_,by assumption,by assumption,of_decide_eq_true pair⟩
  · contradiction

section
variable {R : Type} [CommRing R] [StarRing R]

private theorem turn_inv (d : Scalars R) (a b : Affine) (h : a+b = 0) :
    Exact.turn d a * Exact.turn d b = 1 := by
  simp only [Exact.turn, Exact.phases, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext bit
  unfold Exact.spin
  rw [← d.phase.add]
  cases bit
  · simp [d.phase.zero]
  · simp only [ite_true]
    rw [show a+a+(b+b) = 0 by rw [add_add_add_comm, h, zero_add], d.phase.zero]

omit [StarRing R] in
private theorem x_sq : (Exact.x : Exact.Mat R) * Exact.x = 1 := by
  ext i j
  cases i <;> cases j <;> simp [Exact.x, Exact.twoByTwo, Matrix.mul_apply]

omit [StarRing R] in
private theorem z_sq : (Exact.z : Exact.Mat R) * Exact.z = 1 := by
  ext i j
  cases i <;> cases j <;> simp [Exact.z, Exact.twoByTwo, Matrix.mul_apply]

private theorem h_sq (d : Scalars R) (law : 2*d.h*d.h = 1) :
    Exact.h d.h * Exact.h d.h = 1 := by
  ext i j
  cases i <;> cases j <;> simp [Exact.h, Exact.twoByTwo, Matrix.mul_apply] <;>
    linear_combination law

private theorem y_sq (d : Scalars R) :
    let m := Exact.turn d (piAngle (1/2)) * Exact.x * Exact.turn d (piAngle (-1/2))
    m * m = 1 := by
  let a := piAngle (1/2)
  let b := piAngle (-1/2)
  have inv : a + b = 0 := by norm_num [a,b,piAngle,Prod.mk_add_mk]
  dsimp only
  change Exact.turn d a * Exact.x * Exact.turn d b *
    (Exact.turn d a * Exact.x * Exact.turn d b) = 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Exact.turn d b), ← Matrix.mul_assoc (Exact.turn d b),
    turn_inv d b a (by rw [add_comm,inv]), Matrix.one_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Exact.x, x_sq, Matrix.one_mul, turn_inv d a b inv]

omit [StarRing R] in
private theorem swap_sq (width : ℕ) (controls : List ℕ) (a b : ℕ) :
    Exact.swap (R := R) width controls a b * Exact.swap width controls a b = 1 := by
  unfold Exact.swap
  dsimp only
  generalize ha : Exact.wire (R := R) width (a :: controls) b Exact.x = x
  generalize hb : Exact.wire (R := R) width (b :: controls) a Exact.x = y
  have xx : x * x = 1 := by rw [← ha, Rule.wire_x_mul_x]
  have yy : y * y = 1 := by rw [← hb, Rule.wire_x_mul_x]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc x (x * y), ← Matrix.mul_assoc x x y, xx,
    Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc y, yy, Matrix.one_mul, xx]

set_option maxHeartbeats 800000 in
/-- Only H and CH cancellation use the normalization equation. -/
theorem inverse_using (d : Scalars R) (width : ℕ) (x y : Call) (ok : Inverse x y)
    (law : x.gate = .h ∨ x.gate = .ch → 2*d.h*d.h = 1) :
    Exact.denote d width y * Exact.denote d width x = 1 := by
  rcases x with ⟨g,args,qs⟩
  rcases y with ⟨k,bs,rs⟩
  simp only [Inverse, SameInverse] at ok
  rcases ok with ⟨gates,rfl⟩|⟨rfl,rfl,len,rfl⟩
  · rcases gates with ⟨rfl, tag⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rcases tag with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [Exact.denote, Exact.gate, Exact.wire_mul, x_sq, y_sq d, z_sq,
          Exact.wire_one, swap_sq] <;>
          rw [h_sq d (law (by simp)), Exact.wire_one]
    all_goals
      simp only [Exact.denote, Exact.gate, Exact.wire_mul]
      rw [turn_inv, Exact.wire_one]
      norm_num [piAngle, Prod.mk_add_mk]
  · obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp len
    change Exact.swap (R := R) width [] b a * Exact.swap width [] a b = 1
    rw [Exact.Kingston.swap_comm, swap_sq]

theorem inverse_product (d : Scalars R) (law : HadamardLaw d.h) (width : ℕ)
    (x y : Call) (ok : Inverse x y) :
    Exact.denote d width y * Exact.denote d width x = 1 :=
  inverse_using d width x y ok fun _ => law.norm

/-- Every selected rule receives just its operator hypothesis. Phase
    multiplication is already part of Scalars. -/
def PassLaws (d : Scalars R) (passes : List String) : Prop :=
  ∀ name ∈ passes, Fold.Laws d name

theorem selected_laws (p q : Checked) (passes : List String)
    (ok : p.optimize passes = .ok q) (m : IR.Program)
    (coeff : p.flow.coefficients.model = .ok m) (declared : m.theory.isSome)
    (a : Assignment m R) : PassLaws a.data passes := by
  intro name hn f hf
  have selected := Optimize.selected p q passes ok hn
  simp [Checked.defaultPasses, coeff, available, Option.isNone_iff_eq_none,
    Option.isSome_iff_ne_none.mp declared] at selected
  have provided := selected.2 f hf
  simp only [supplied, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at provided
  rcases provided with h|h
  · exact a.support h
  · rw [h.1.2]
    trivial

private theorem call_name (ps : List String) (op : Op) (x : Call)
    (ok : op.asCall ps = .ok x) : x.gate.name = op.name := by
  unfold Op.asCall at ok
  split at ok
  · rename_i g hg
    split at ok
    · cases args : op.angles.mapM (parseAngle ps) with
      | error e => rw [args] at ok; contradiction
      | ok as =>
        rw [args] at ok
        cases ok
        unfold findGate at hg
        have name := List.find?_some hg
        exact eq_of_beq name
    · contradiction
  · contradiction

private theorem pair_law (d : Scalars R) (ps names : List String) (law : PassLaws d names)
    (x y : Op) (ok : cancellable names x y = true) (a b : Call)
    (ha : x.asCall ps = .ok a) (hb : y.asCall ps = .ok b) (inv : Inverse a b)
    (uses : a.gate = .h ∨ a.gate = .ch) : 2*d.h*d.h = 1 := by
  have same : b.gate = a.gate := by unfold Inverse SameInverse at inv; grind
  have left := call_name ps x a ha
  have right := call_name ps y b hb
  simp only [cancellable, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at ok
  have hn : a.gate.name ∈ names := by
    rcases ok.1.1.1 with h|h
    · exact left.symm ▸ h
    · rw [← same, right]; exact h
  exact (show HadamardLaw d.h from law _ hn .hadamard
    (by rcases uses with h|h <;> rw [h] <;> decide)).norm
end

private theorem empty_acts (θ : String → ℝ) (ps : List String) :
    Acts (n := n) θ ps [] 1 := fun p => ⟨p,rfl,rfl,by simp⟩

private theorem cancelled (θ : String → ℝ) (params passes : List String)
    (a b : Op) (ok : cancellable passes a b = true) (p : Path n) :
    (step θ params a p).flatMap (step θ params b) = [p] := by
  obtain ⟨oa,ob,x,y,hx,hy,pair⟩ := cancel_calls params passes a b ok
  have h := (call_acts (n := n) θ params a x oa.1 oa.2.1 hx).append
    (call_acts θ params b y ob.1 ob.2.1 hy)
  rw [inverse_product _ (standard_supports θ .hadamard) _ _ _ pair] at h
  simpa [code] using h.same (empty_acts θ params) p


theorem simplify_paths (θ : String → ℝ) (params passes : List String)
    (ops : List LLVQM.Op) (paths : List (Path n)) :
    code θ params (simplify passes ops) paths = code θ params ops paths := by
  apply simplify_preserves
  intro a b h ps
  simp only [List.flatMap_assoc, cancelled θ params passes a b h]
  simp

def cancelBlocks (passes : List String) (g : Flow) : Flow :=
  { g with blocks := g.blocks.map fun b => {b with ops := simplify passes b.ops} }

theorem cancel_preserves_walk (θ : String → ℝ) (passes : List String) (g : Flow)
    (fuel i : Nat) (p : Path n) :
    walk (cancelBlocks passes g) θ fuel i p = walk g θ fuel i p := by
  induction fuel generalizing i p with
  | zero => rfl
  | succ k ih =>
    rw [walk, walk]
    simp only [ih]
    cases h : g.blocks[i]? with
    | none => simp [cancelBlocks, h]
    | some b => simp [cancelBlocks, h, simplify_paths]

/-- Lift the algebra of adjacent rewrites to every actual block of a checked result. -/
theorem optimized_block {σ : Type} (p q : Checked) (passes : List String)
    (ok : p.optimize passes = .ok q) (eval : σ → Op → σ)
    (undo : ∀ names, names ⊆ passes → Cancels eval names)
    (join : ∀ (x y z : Op), Joined p.flow.params x y z → ∀ s, eval (eval s x) y = eval s z)
    (identity : ∀ x, zeroRz p.flow.params x = true → ∀ s, eval s x = s)
    (fold : ∀ pass ∈ passes, ∀ xs s, (Fold.run p.flow.params pass xs).foldl eval s = xs.foldl eval s)
    (i : ℕ) :
    let a := p.flow.blocks[i]?.getD {}
    let b := q.flow.blocks[i]?.getD {}
    b.test = a.test ∧ b.one = a.one ∧ b.zero = a.zero ∧ b.output = a.output ∧
      ∀ s, b.ops.foldl eval s = a.ops.foldl eval s := by
  have h := (successful p q passes ok).2.2.2.2.2 i
  dsimp only
  cases ha : p.flow.blocks[i]? with
  | none =>
    rw [ha] at h
    have hb : none = q.flow.blocks[i]? := Except.ok.inj h
    rw [← hb]
    exact ⟨rfl,rfl,rfl,rfl,fun _ => rfl⟩
  | some a =>
    rw [ha] at h
    simp only [Option.mapM, Optimize.block] at h
    cases hv : pipeline p.flow.params passes [] a.ops with
    | error e => rw [hv] at h; contradiction
    | ok ops =>
      rw [hv] at h
      have hb : some {a with ops} = q.flow.blocks[i]? := Except.ok.inj h
      rw [← hb]
      exact ⟨rfl,rfl,rfl,rfl, pipeline_preserves eval p.flow.params join identity passes []
        a.ops ops fold (by simpa using undo) hv⟩

private theorem rz_product {R : Type} [CommRing R] [StarRing R] (d : Scalars R)
    (width q : ℕ) (a b : Angle) :
    Exact.denote d width ⟨.rz, [b], [q]⟩ * Exact.denote d width ⟨.rz, [a], [q]⟩ =
      Exact.denote d width ⟨.rz, [OpenQASM.addAngle a b], [q]⟩ := by
  simpa only [Rule.RzPair.calls, circuit, one_mul] using Rule.collectedRz d width q a b

private theorem rz_acts {ps : List String} {op : Op} {w : ℕ} {a : Angle}
    (θ : String → ℝ) (h : IsRz ps op w a) :
    Acts (n := n) θ ps [op] (Exact.denote (standard θ) n ⟨.rz, [a], [w]⟩) :=
  call_acts _ _ _ _ (by simp [h.1]) (by simp [h.1]) h.2

private theorem joined_paths (θ : String → ℝ) (ps : List String) (x y z : Op)
    (joined : Joined ps x y z) (paths : List (Path n)) :
    (paths.flatMap (step θ ps x)).flatMap (step θ ps y) = paths.flatMap (step θ ps z) := by
  obtain ⟨w,a,b,hx,hy,hz⟩ := joined
  have h := (rz_acts (n := n) θ hx).append (rz_acts θ hy)
  rw [rz_product] at h
  have each (r : Path n) :
      (step θ ps x r).flatMap (step θ ps y) = step θ ps z r := by
    simpa [code] using h.same (rz_acts θ hz) r
  simp only [List.flatMap_assoc, each]

theorem zero_operator {R : Type} [CommRing R] [StarRing R] (d : Scalars R) (width : ℕ)
    (ps : List String) (op : Op) (ok : zeroRz ps op = true) :
    ∃ w a, IsRz ps op w a ∧ Exact.denote d width ⟨.rz, [a], [w]⟩ = 1 := by
  unfold zeroRz at ok
  split at ok
  · contradiction
  cases hr : readRz ps op with
  | error e => simp [hr] at ok
  | ok r =>
    rw [hr] at ok
    have h : OpenQASM.addAngle [] r.val.2 = [⟨0,""⟩] := eq_of_beq ok
    have zero : normalize r.val.2 = 0 := by
      have eq := congrArg normalize h
      rw [normalize_addAngle] at eq
      rw [show IR.normalize [] = 0 by simp [IR.normalize], zero_add] at eq
      rw [eq]
      simp [IR.normalize, part]
    have unit : Exact.rz d 0 = 1 := by
      simp [Exact.rz, Exact.phases, Exact.spin, d.phase.zero]
    refine ⟨_,_,r.property,?_⟩
    simp [Exact.denote, Exact.gate, zero, unit, Exact.wire_one]

private theorem zero_paths (θ : String → ℝ) (ps : List String) (op : Op)
    (ok : zeroRz ps op = true) (paths : List (Path n)) :
    paths.flatMap (step θ ps op) = paths := by
  obtain ⟨w,a,hw,eq⟩ := zero_operator (standard θ) n ps op ok
  have h := rz_acts (n := n) θ hw
  rw [eq] at h
  have each (p : Path n) : step θ ps op p = [p] := by
    simpa [code] using h.same (empty_acts θ ps) p
  rw [show step θ ps op = fun p : Path n => [p] from funext each]
  simp

private theorem fold_acts (θ : String → ℝ) (ps : List String) {x : Op}
    {A : Fold.RegisterOp ℂ n} (e : Fold.Represents (standard θ) n ps x A) :
    Acts θ ps [x] A := by
  obtain ⟨hm,hr,_,c,hc,rfl⟩ := e
  exact call_acts _ _ _ _ hm hr hc

theorem fold_paths (θ : String → ℝ) (ps : List String) (pass : String)
    (ops : List Op) (paths : List (Path n)) :
    code θ ps (Fold.run ps pass ops) paths = code θ ps ops paths := by
  have law : Fold.Laws (standard θ) pass := fun f _ => standard_supports θ f
  refine Fold.preserves (fun xs x => xs.flatMap (step θ ps x)) ps pass ?_ ?_ (fun _ x y h xs => by
    simp only [List.flatMap_assoc, cancelled θ ps _ x y h]
    simp) ops paths
  · intro x ok xs
    have h := fold_acts θ ps (Fold.zero_sound (standard θ) n ps pass law x ok)
    have each (p : Path n) : step θ ps x p = [p] := by
      simpa [code] using h.same (empty_acts θ ps) p
    rw [show step θ ps x = fun p : Path n => [p] from funext each]
    simp
  · intro x y z ok xs
    obtain ⟨A,B,hx,hy,hz⟩ := Fold.join_sound (standard θ) n ps pass law x y z ok
    have h := (fold_acts θ ps hx).append (fold_acts θ ps hy)
    have each (p : Path n) : (step θ ps x p).flatMap (step θ ps y) = step θ ps z p := by
      simpa [code] using h.same (fold_acts θ ps hz) p
    simp only [List.flatMap_assoc, each]

theorem optimize_preserves_walk (p q : Checked) (passes : List String)
    (ok : p.optimize passes = .ok q) (θ : String → ℝ)
    (fuel i : ℕ) (path : Path n) :
    walk q.flow θ fuel i path = walk p.flow θ fuel i path := by
  let eval := fun (ps : List (Path n)) op => ps.flatMap (step θ p.flow.params op)
  have undo (names : List String) (x y : Op) (h : cancellable names x y = true)
      (ps : List (Path n)) : eval (eval ps x) y = ps := by
    simp only [eval, List.flatMap_assoc, cancelled θ p.flow.params names x y h]
    simp
  have params := (successful p q passes ok).2.2.2.1
  induction fuel generalizing i path with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨test,one,zero,out,eq⟩ := optimized_block p q passes ok eval (fun ns _ => undo ns)
      (joined_paths θ p.flow.params) (zero_paths θ p.flow.params)
      (fun name _ => fold_paths θ p.flow.params name) i
    rw [walk, walk]
    simp only [params, test, one, zero, out, ih, code]
    rw [eq]


section
variable {R : Type} [CommRing R] [StarRing R]

/-- Keep the exact product since the last fence and the products at all
    previous fences. This distinguishes different global phases. -/
abbrev Segments (R : Type) (n : ℕ) :=
  Matrix (Basis n) (Basis n) R × List (Op × Matrix (Basis n) (Basis n) R)

def segment (d : Scalars R) (ps : List String) (s : Segments R n) (x : Op) : Segments R n :=
  if x.name = "measure" ∨ x.name = "reset" ∨ x.name = "barrier" then
    (1, (x, s.1) :: s.2)
  else match x.asCall ps with
    | .ok c => (Exact.denote d n c * s.1, s.2)
    | .error _ => s

private theorem inverse_segment (d : Scalars R) (ps names : List String) (law : PassLaws d names)
    (x y : Op) (ok : cancellable names x y = true) (s : Segments R n) :
    segment d ps (segment d ps s x) y = s := by
  obtain ⟨oa,ob,a,b,ha,hb,inverse⟩ := cancel_calls ps names x y ok
  simp [segment, oa.1, oa.2.1, oa.2.2, ob.1, ob.2.1, ob.2.2, ha, hb, ← Matrix.mul_assoc,
    inverse_using d n a b inverse (pair_law d ps names law x y ok a b ha hb inverse)]

private theorem zero_segment (d : Scalars R) (ps : List String) (x : Op)
    (ok : zeroRz ps x = true) (s : Segments R n) : segment d ps s x = s := by
  obtain ⟨_,_,h,eq⟩ := zero_operator d n ps x ok
  simp [segment, h.1, h.2, eq]

private theorem join_segment (d : Scalars R) (ps : List String)
    (x y z : Op) (ok : Joined ps x y z) (s : Segments R n) :
    segment d ps (segment d ps s x) y = segment d ps s z := by
  obtain ⟨w,a,b,hx,hy,hz⟩ := ok
  simp [segment, hx.1, hy.1, hz.1, hx.2, hy.2, hz.2, ← Matrix.mul_assoc, rz_product]

private theorem fold_action (d : Scalars R) (ps : List String) {x : Op}
    {A : Fold.RegisterOp R n} (h : Fold.Represents d n ps x A) (s : Segments R n) :
    segment d ps s x = (A * s.1, s.2) := by
  obtain ⟨hm,hr,hb,c,hc,rfl⟩ := h
  simp [segment, hm, hr, hb, hc]

theorem fold_segments (d : Scalars R) (ps : List String) (pass : String)
    (law : Fold.Laws d pass) (ops : List Op) (s : Segments R n) :
    (Fold.run ps pass ops).foldl (segment d ps) s = ops.foldl (segment d ps) s := by
  have inverses (h : pass = Fold.nested) : PassLaws d Fold.inverses := by
    subst h
    intro name hn f hf
    apply law f
    revert hf
    fin_cases hn <;> cases f <;> decide
  refine Fold.preserves (segment d ps) ps pass ?_ ?_
    (fun h => inverse_segment d ps Fold.inverses (inverses h)) ops s
  · intro x h r
    rw [fold_action d ps (Fold.zero_sound d n ps pass law x h), Matrix.one_mul]
  · intro x y z h r
    obtain ⟨A,B,hx,hy,hz⟩ := Fold.join_sound d n ps pass law x y z h
    rw [fold_action d ps hz, fold_action d ps hy, fold_action d ps hx, Matrix.mul_assoc]

theorem optimize_using (p q : Checked) (passes : List String)
    (ok : p.optimize passes = .ok q) (d : Scalars R) (law : PassLaws d passes)
    (i : ℕ) (s : Segments R n) :
    (q.flow.blocks[i]?.getD {}).ops.foldl (segment d q.flow.params) s =
      (p.flow.blocks[i]?.getD {}).ops.foldl (segment d p.flow.params) s := by
  rw [(successful p q passes ok).2.2.2.1]
  exact (optimized_block p q passes ok (segment d p.flow.params)
    (fun ns sub => inverse_segment d p.flow.params ns (fun name hn => law name (sub hn)))
    (join_segment d p.flow.params)
    (zero_segment d p.flow.params)
    (fun name hn => fold_segments d p.flow.params name (law name hn)) i).2.2.2.2 s

theorem optimize_declared (p q : Checked) (passes : List String)
    (ok : p.optimize passes = .ok q) (m : IR.Program)
    (coeff : p.flow.coefficients.model = .ok m) (declared : m.theory.isSome)
    (a : Assignment m R) (i : ℕ) (s : Segments R n) :
    (q.flow.blocks[i]?.getD {}).ops.foldl (segment a.data q.flow.params) s =
      (p.flow.blocks[i]?.getD {}).ops.foldl (segment a.data p.flow.params) s :=
  optimize_using p q passes ok a.data (selected_laws p q passes ok m coeff declared a) i s

theorem optimize_preserves_segments (p q : Checked) (passes : List String)
    (ok : p.optimize passes = .ok q) (d : Scalars R) (law : ∀ f, d.supports f)
    (i : ℕ) (s : Segments R n) :
    (q.flow.blocks[i]?.getD {}).ops.foldl (segment d q.flow.params) s =
      (p.flow.blocks[i]?.getD {}).ops.foldl (segment d p.flow.params) s :=
  optimize_using p q passes ok d (fun _ _ f _ => law f) i s
end

end LLVQM.Dynamic

namespace LLVQM.IR.Rule

def cancelH : Rule where
  name := "cancel-h"
  wires := ["q"]
  requires := [.hadamard]
  lhs := [⟨.h, [], [0]⟩, ⟨.h, [], [0]⟩]
  rhs := []

theorem cancelH_sound : cancelH.Sound := by
  intro R _ _ d width wire angle
  dsimp only
  intro _ support _
  have law : HadamardLaw d.h := support .hadamard (by exact List.mem_cons_self ..)
  let call : Call := ⟨.h, [], [wire 0]⟩
  change circuit d width [call,call] = circuit d width []
  simp only [circuit, one_mul]
  exact Dynamic.inverse_using d width call call
    (by simp [call,Optimize.Inverse,Optimize.SameInverse]) (fun _ => law.norm)

def certifiedCancelH : Certified := ⟨⟨cancelH, by decide⟩, cancelH_sound⟩

theorem without_normalization :
    let d : Scalars ℤ := ⟨trivialPhase ℤ,0,0⟩
    Dynamic.PassLaws d ["x"] ∧ ¬ Dynamic.PassLaws d ["h"] := by
  dsimp only
  constructor
  · simp [Dynamic.PassLaws, Optimize.Fold.Laws, Optimize.requirements, Optimize.Fold.nested]
  · intro bad
    have eq : (2:ℤ)*0*0 = 1 := (show HadamardLaw (0:ℤ) from bad "h" (by simp) .hadamard (by decide)).norm
    norm_num at eq

end LLVQM.IR.Rule
