import LLVQM.Target.Forte
import LLVQMProofs.Native

/-! The exact evaluator uses the public equatorial and Ising matrices.
Terminal addresses refer to the physical operands after routing. -/
noncomputable section
namespace LLVQM.Target.Forte
open IR IR.Exact.Kingston Matrix Quantum Function
open Phase (cis)
open scoped Real

def turns (a : Angle) := Exact.value a / (2 * π)

theorem radians (a : Angle) : 2 * π * turns a = Exact.value a := by
  unfold turns
  field_simp

theorem gpi_matrix (a : Angle) : (Exact.gpi a).eval = Phase.gpi (2 * π * turns a) := by
  rw [radians]
  ext i j
  cases i <;> cases j <;>
    simp [Exact.Small.eval, Exact.Small.atBit, Exact.gpi, Exact.scaled, Phase.gpi, IR.Exact.twoByTwo]

private theorem minus_i : cis (Exact.arg 0 (-1/2)) = -Complex.I := by
  unfold Exact.arg Phase.cis
  push_cast
  rw [show ((0:ℂ) + -1 / 2 * π) * Complex.I = -(π/2 * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

theorem gpi2_matrix (a : Angle) :
    (Exact.gpi2 a).eval =
    ((Real.sqrt (1/2) : ℝ) : ℂ) • IR.Exact.twoByTwo 1
      (-Complex.I * cis (-(2 * π * turns a))) (-Complex.I * cis (2 * π * turns a)) 1 := by
  rw [radians, Exact.gpi2, Exact.eval_scale, Exact.eval_halfRoot]
  congr 1
  ext i j
  cases i <;> cases j <;>
    simp [Exact.Small.eval, Exact.Small.atBit, IR.Exact.twoByTwo, minus_i, Exact.scaled]

variable {n : ℕ}

private theorem z_rotation (q : Fin n) (a : Angle) (M : Reg n) (i j : Basis n) :
    (IR.Exact.wire n [] q (IR.Exact.rz (standard Exact.θ) (IR.normalize a)) * M) i j =
      cis (if i q then Exact.value a / 2 else -(Exact.value a) / 2) * M i j := by
  have h := congrFun (congrFun (rows_one q i
    (IR.Exact.rz (standard Exact.θ) (IR.normalize a)) M) (i q)) j
  simp only [rows,Matrix.submatrix_apply,update_eq_self,id_eq] at h
  refine h.trans ?_
  rw [IR.Exact.rz_spec]
  simp only [Gates.rz,Gates.phases,Matrix.diagonal_mul,Matrix.submatrix_apply,update_eq_self,id_eq]
  rfl

theorem zz_matrix (a : Angle) {q r : Fin n} (ne : q ≠ r) (i j : Basis n) :
    Exact.Duo.denote n q r (.zz a) i j =
      if i = j then cis (if i q = i r then -(π * turns a) else π * turns a) else 0 := by
  have half : π * turns a = Exact.value a / 2 := by linarith [radians a]
  rw [← Matrix.mul_one (Exact.Duo.denote n q r (.zz a)), Exact.Duo.denote]
  simp only [Matrix.mul_assoc]
  rw [cx_mul ne,z_rotation,cx_mul ne,update_of_ne ne,update_self,update_idem,half]
  have back : (i q != (i q != i r)) = i r := by cases i q <;> cases i r <;> decide
  rw [back,update_eq_self,Matrix.one_apply]
  cases i q <;> cases i r <;> simp [mul_ite,neg_div]


def logical (bits : ℕ → Bool) (measures : List Op) (ref : ℤ) : Bool :=
  if ref < 0 then decide (ref = -2)
  else ((address measures ref.toNat).map bits).getD false

def physical (bits : ℕ → Bool) (ref : ℤ) : Bool :=
  if ref < 0 then decide (ref = -2) else bits ref.toNat

private theorem address_sound (bits : ℕ → Bool) {measures : List Op} {a b : ℤ}
    (ok : project measures a = .ok b) : physical bits b = logical bits measures a := by
  unfold project at ok
  split at ok
  · rename_i neg
    cases ok
    simp [physical,logical,neg]
  · rename_i nonneg
    split at ok
    · rename_i h
      cases ok
      simp [physical,logical,h,nonneg]
    · contradiction

theorem output_sound (bits : ℕ → Bool) {measures : List Op} {xs ys : List ℤ}
    (ok : xs.mapM (project measures) = .ok ys) :
    ys.map (physical bits) = xs.map (logical bits measures) := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,h,h'⟩ := Exact.bind_ok ok
    obtain ⟨rest,hr,r⟩ := Exact.bind_ok h'
    cases r
    rw [List.map_cons,List.map_cons,address_sound bits h,ih hr]

theorem terminal_sound {p : Target.Program} {t : Tape} (ok : terminal p = .ok t) :
    straight p.flow ∧ t.pulses ++ t.measurements = sequence p.flow ∧
    (∀ op ∈ t.pulses, op.name ∈ ["gpi","gpi2","zz"]) ∧
    (∀ op ∈ t.measurements, op.wires.length = 1 ∧ ∀ q ∈ op.wires,
      q < p.flow.qubits ∧ q ∈ p.placement ∧ p.ancilla ≠ some q) ∧
    (t.measurements.map Op.wires).Nodup ∧ (t.measurements.map Op.slot).Nodup ∧
    ∀ bits, t.output.map (physical bits) = (outputs p.flow).map (logical bits t.measurements) := by
  unfold terminal at ok
  split at ok
  case isFalse => contradiction
  rename_i control
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i order
  split at ok
  case isFalse => contradiction
  rename_i pulses
  split at ok
  case isFalse => contradiction
  rename_i read
  split at ok
  case isFalse => contradiction
  rename_i nd
  obtain ⟨xs,h,r⟩ := Exact.bind_ok ok
  cases r
  refine ⟨control,order,?_,?_,nd.1,nd.2,fun bits => output_sound bits h⟩
  · intro op mem
    simpa using List.all_eq_true.mp pulses op mem
  · intro op mem
    simpa [and_assoc] using List.all_eq_true.mp read op mem

end LLVQM.Target.Forte
