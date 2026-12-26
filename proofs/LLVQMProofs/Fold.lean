import LLVQM.Optimize
import LLVQMProofs.Controlled

/-! Exact semantics for the folding decisions on the actual parsed calls.
    The equalities hold on the whole register, including controlled actions. -/
noncomputable section
namespace LLVQM.Optimize.Fold
open IR IR.Exact Matrix Quantum

abbrev RegisterOp (R : Type) (n : ℕ) := Matrix (Basis n) (Basis n) R

variable {R : Type} [CommRing R] [StarRing R] (d : Scalars R)

def Laws (pass : String) : Prop := ∀ f ∈ requirements pass, d.supports f

def act (n : ℕ) (axis : Axis) (qs : List ℕ) (a : Affine) : RegisterOp R n :=
  let lift := wire (R:=R) n qs.dropLast (qs.getLast?.getD 0)
  match axis with
  | .scalar => global d a
  | .phase => lift (turn d a)
  | .x => lift (rx d a)
  | .y => lift (ry d a)
  | .z => lift (rz d a)

private theorem norm_pi (r : ℚ) : IR.normalize (pi r) = piAngle r := by
  simp [IR.normalize, pi, part]

private theorem norm_nil : IR.normalize [] = 0 := by simp [IR.normalize]

private theorem spin_two (hc : d.phase.Cyclotomic) : d.phase.u (piAngle 2) = -1 := by
  have e := i_sq d hc
  rw [spin, ← d.phase.add, show piAngle 1 + piAngle 1 = piAngle 2 by
    norm_num [piAngle, Prod.mk_add_mk]] at e
  exact e

private theorem turn_pi (hc : d.phase.Cyclotomic) : turn d (piAngle 1) = z := by
  ext i j
  cases i <;> cases j <;>
    simp [turn, phases, spin, z, twoByTwo, d.phase.zero,
      show piAngle 1 + piAngle 1 = piAngle 2 by norm_num [piAngle, Prod.mk_add_mk],
      spin_two d hc]

private theorem spin_multiple (hc : d.phase.Cyclotomic) (k : ℤ) :
    d.phase.u (piAngle ((k : ℚ)*4)) = 1 := by
  have four : d.phase.u (piAngle 4) = 1 := by
    rw [show piAngle 4 = piAngle 2 + piAngle 2 by norm_num [piAngle, Prod.mk_add_mk],
      d.phase.add, spin_two d hc]
    simp
  have nat (m : ℕ) : d.phase.u (piAngle ((m : ℚ)*4)) = 1 := by
    rw [show piAngle ((m : ℚ)*4) = m • piAngle 4 by
      rw [← Nat.cast_smul_eq_nsmul ℚ]; simp [piAngle], d.phase.nsmul, four, one_pow]
  cases k with
  | ofNat m => simpa using nat m
  | negSucc m =>
    rw [show piAngle (((Int.negSucc m : ℤ) : ℚ)*4) = -piAngle (((m+1:ℕ) : ℚ)*4) by
      simp [piAngle, Int.negSucc_eq]; ring, d.phase.neg, nat, star_one]

private theorem rx_add (hh : HadamardLaw d.h) (a b : Affine) :
    rx d a * rx d b = rx d (a+b) := by
  simp only [rx, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (h d.h) (h d.h), h_mul_h hh, Matrix.one_mul,
    ← Matrix.mul_assoc (rz d a), rz_mul]

private theorem act_add (n : ℕ) (axis : Axis) (qs : List ℕ) (law : Laws d axis.pass)
    (a b : Affine) : act d n axis qs a * act d n axis qs b = act d n axis qs (a+b) := by
  cases axis with
  | scalar =>
    simp only [act, global, phases, diagonal_mul_diagonal, spin, d.phase.add]
    congr 1
    funext i
    ring
  | phase =>
    simp only [act, wire_mul, turn, phases, diagonal_mul_diagonal]
    congr 2
    funext i
    cases i <;> simp [spin, d.phase.zero, d.phase.add]
    ring
  | x => simp only [act, wire_mul, rx_add d (law .hadamard (by decide))]
  | y => simp only [act, wire_mul, ry_mul d (law .cyclotomic (by decide)) (law .half (by decide))]
  | z => simp only [act, wire_mul, rz_mul]

private theorem act_period (n : ℕ) (axis : Axis) (qs : List ℕ) (law : Laws d axis.pass)
    (k : ℤ) : act d n axis qs (piAngle ((k:ℚ)*axis.period)) = 1 := by
  have four := spin_multiple d (law .cyclotomic (by cases axis <;> decide)) k
  have two : d.phase.u (piAngle ((k:ℚ)*2) + piAngle ((k:ℚ)*2)) = 1 := by
    rw [← four]
    congr 1
    simp [piAngle, Prod.mk_add_mk]
    ring
  have neg : d.phase.u (-piAngle ((k:ℚ)*4)) = 1 := by rw [d.phase.neg, four, star_one]
  have rz4 : rz d (piAngle ((k:ℚ)*4)) = 1 := by
    ext i j
    cases i <;> simp [rz, phases, spin, diagonal_apply, four, neg, Matrix.one_apply]
  cases axis with
  | scalar => simp [act, Axis.period, global, phases, spin, two]
  | phase =>
    have e : turn d (piAngle ((k:ℚ)*2)) = 1 := by
      ext i j
      cases i <;> simp [turn, phases, spin, diagonal_apply, two, d.phase.zero, Matrix.one_apply]
    rw [act, Axis.period, e, wire_one]
  | z => simp only [act, Axis.period, rz4, wire_one]
  | x =>
    simp only [act, Axis.period, rx, rz4, Matrix.mul_one, h_mul_h (law .hadamard (by decide)), wire_one]
  | y =>
    have e : ry d (piAngle ((k:ℚ)*4)) = ry d 0 := by
      simp only [ry, cosine, sine, spin, neg_zero, neg, four, d.phase.zero]
    simp only [act, Axis.period, e, ry_zero d (law .half (by decide)), wire_one]

theorem agrees_sound (n : ℕ) (axis : Axis) (qs : List ℕ) (law : Laws d axis.pass)
    {a b : Angle} (ok : agrees axis a b = true) :
    act d n axis qs (IR.normalize a) = act d n axis qs (IR.normalize b) := by
  unfold agrees at ok
  have eq := congrArg IR.normalize (eq_of_beq ok)
  simp only [normalize_addAngle, norm_nil, zero_add, norm_pi] at eq
  rw [eq, ← act_add d n axis qs law, act_period d n axis qs law, Matrix.mul_one]

def Represents (n : ℕ) (ps : List String) (x : Op) (U : RegisterOp R n) : Prop :=
  x.name ≠ "measure" ∧ x.name ≠ "reset" ∧ x.name ≠ "barrier" ∧
    ∃ c, x.asCall ps = .ok c ∧ Exact.denote d n c = U

private theorem view_sound (n : ℕ) {c : Call} {r : Rotation}
    (law : Laws d r.axis.pass) (h : view c = some r) :
    Exact.denote d n c = act d n r.axis r.wires (IR.normalize r.angle) := by
  have zero : (global d 0 : RegisterOp R n) = 1 := by
    simp [global, phases, spin, d.phase.zero]
  have hc : d.phase.Cyclotomic := law .cyclotomic (by cases r.axis <;> decide)
  rcases c with ⟨g,args,qs⟩
  cases g <;> simp only [view, Option.some.injEq, reduceCtorEq] at h
  all_goals subst r
  all_goals simp only [Exact.denote, Exact.gate, act, norm_pi, norm_nil, turn_pi d hc, zero]
  all_goals cases args <;> simp [norm_nil]

theorem read_sound (n : ℕ) (ps : List String) (pass : String) (law : Laws d pass)
    {x : Op} {r : Rotation} (ok : read ps pass x = some r) :
    Laws d r.axis.pass ∧ Represents d n ps x (act d n r.axis r.wires (IR.normalize r.angle)) := by
  unfold read at ok
  split at ok
  · contradiction
  rename_i hx
  split at ok
  case h_2 => contradiction
  rename_i c hc
  simp only [Option.filter_eq_some_iff] at ok
  have hr : Laws d r.axis.pass := by
    rcases Bool.or_eq_true_iff.mp ok.2 with h|h
    · rw [eq_of_beq h] at law
      intro f hf
      exact law f (by revert hf; cases r.axis <;> cases f <;> decide)
    · exact eq_of_beq h ▸ law
  simp only [not_or] at hx
  exact ⟨hr,hx.1,hx.2.1,hx.2.2,c,hc,view_sound d n hr ok.1⟩

theorem zero_sound (n : ℕ) (ps : List String) (pass : String) (law : Laws d pass)
    (x : Op) (ok : zero ps pass x = true) : Represents d n ps x 1 := by
  unfold zero at ok
  split at ok
  case h_2 => contradiction
  rename_i r hr
  obtain ⟨h,e⟩ := read_sound d n ps pass law hr
  have unit := act_period d n r.axis r.wires h 0
  rw [show piAngle (((0:ℤ):ℚ)*r.axis.period) = 0 by simp [piAngle]] at unit
  rwa [agrees_sound d n r.axis r.wires h ok, norm_nil, unit] at e

theorem join_sound (n : ℕ) (ps : List String) (pass : String) (law : Laws d pass)
    (x y z : Op) (ok : join ps pass x y = some z) :
    ∃ A B : RegisterOp R n, Represents d n ps x A ∧ Represents d n ps y B ∧
      Represents d n ps z (B*A) := by
  unfold join at ok
  split at ok
  case h_2 => contradiction
  rename_i a b ha hb
  split at ok
  case isFalse => contradiction
  rename_i hab
  dsimp only at ok
  split at ok
  case h_2 => contradiction
  rename_i c hc
  split at ok
  case isFalse => contradiction
  rename_i h
  cases ok
  obtain ⟨hl,hx⟩ := read_sound d n ps pass law ha
  obtain ⟨_,hy⟩ := read_sound d n ps pass law hb
  obtain ⟨_,hz⟩ := read_sound d n ps pass law hc
  refine ⟨_,_,hx,hy,?_⟩
  rw [h.1, h.2.1, ← agrees_sound d n a.axis a.wires hl h.2.2] at hz
  rw [← hab.1, ← hab.2, act_add d n a.axis a.wires hl, add_comm]
  simpa only [sum, normalize_addAngle, norm_nil, zero_add] using hz

end LLVQM.Optimize.Fold
