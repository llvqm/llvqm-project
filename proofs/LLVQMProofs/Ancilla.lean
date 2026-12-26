import LLVQM.Target.Phase
import LLVQMProofs.Placement
import LLVQMProofs.Kingston.Flow

/-! A zero auxiliary qubit implements an exact scalar on arbitrary logical
inputs. The zero column proves restoration and separation, including when a
larger circuit conditionally executes the entire corrected operation. -/
noncomputable section
namespace LLVQM.Target.Phase
open IR IR.Exact Matrix
open scoped Real
variable {α : Type} [Fintype α] [DecidableEq α]

def cis (x : ℝ) := Complex.exp (↑x * Complex.I)

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]
theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp [cis, add_mul, Complex.exp_add]

/-- Equatorial π pulse with axis expressed in radians. -/
def gpi (a : ℝ) : Mat ℂ := twoByTwo 0 (cis (-a)) (cis a) 0

def pulseMatrix (θ : String → ℝ) : Pulse → Mat ℂ
  | .gpi a => gpi (angleValue θ (IR.normalize a))
  | .rz a => (Quantum.Gates.rz (angleValue θ (IR.normalize a))).val

def product (θ : String → ℝ) : List Pulse → Mat ℂ
  | [] => 1
  | u :: us => product θ us * pulseMatrix θ u

theorem zero_column (device : Family) (θ : String → ℝ) (a : Angle) (b : Bool)
    (explicit : Bool := false) :
    product θ (pulses device a explicit) b false =
      if b then 0 else cis (angleValue θ (IR.normalize a)) := by
  have z : angleValue θ (IR.normalize zero) = 0 := by
    simp [zero, Angle.closed, normalize_eval]
  by_cases h : a = zero ∧ explicit = false
  · obtain ⟨rfl, rfl⟩ := h
    cases b <;> simp [pulses, product, z, cis]
  unfold pulses
  rw [ite_eq_right h]
  cases device <;> cases b <;>
    simp [product, pulseMatrix, z, gpi, twoByTwo, normalize_scaleAngle,
      Quantum.Gates.rz, Quantum.Gates.phases, Matrix.mul_apply, Matrix.diagonal_apply,
      Rat.smul_def, cis]


/-- Zero extension keeps the classical wire labels separate from the added bit. -/
def J (α : Type) [DecidableEq α] : Matrix (α × Bool) α ℂ :=
  of fun x y => if x = (y,false) then 1 else 0

theorem isometry : (J α)ᴴ * J α = 1 := by
  ext i j
  simp [J, Matrix.mul_apply, Matrix.one_apply, eq_comm]

def paired (a : Matrix α α ℂ) (b : Mat ℂ) : Matrix (α × Bool) (α × Bool) ℂ :=
  of fun i j => a i.1 j.1 * b i.2 j.2

/-- The equality VJ = JU, on every column, fixes both the global phase
and the state of the extra wire after the correction. -/
theorem correct (device : Family) (θ : String → ℝ) (a : Angle) (U : Matrix α α ℂ)
    (explicit : Bool := false) :
    paired U (product θ (pulses device a explicit)) * J α =
      J α * (cis (angleValue θ (IR.normalize a)) • U) := by
  ext ⟨i,b⟩ j
  cases b <;> simp [paired, J, Matrix.mul_apply, zero_column, mul_comm]

/-- One clean wire suffices for composition and for either arm of a join. -/
theorem reuse {V W : Matrix (α × Bool) (α × Bool) ℂ} {A B : Matrix α α ℂ}
    (hv : V * J α = J α * A) (hw : W * J α = J α * B) :
    (W * V) * J α = J α * (B * A) := by
  rw [Matrix.mul_assoc, hv, ← Matrix.mul_assoc, hw, Matrix.mul_assoc]

theorem join {V : Bool → Matrix (α × Bool) (α × Bool) ℂ} {U : Bool → Matrix α α ℂ}
    (arms : ∀ b, V b * J α = J α * U b) (outcome : Bool) :
    V outcome * J α = J α * U outcome := arms outcome

def controlled {β : Type} [DecidableEq β] (A : Matrix β β ℂ) : Matrix (Bool × β) (Bool × β) ℂ :=
  of fun i j => if i.1 = j.1 then (if i.1 then A else 1) i.2 j.2 else 0

def includeControl (α : Type) [DecidableEq α] : Matrix (Bool × α × Bool) (Bool × α) ℂ :=
  of fun i j => if i.1 = j.1 then J α i.2 j.2 else 0

/-- Coherently controlling the corrected operation preserves the *relative*
phase between the two control sectors. -/
theorem relative {V : Matrix (α × Bool) (α × Bool) ℂ} {U : Matrix α α ℂ}
    (ok : V * J α = J α * U) : controlled V * includeControl α =
      includeControl α * controlled U := by
  ext ⟨b,i⟩ ⟨c,j⟩
  have h := congrFun (congrFun ok i) j
  simp only [Matrix.mul_apply] at h
  cases b <;> cases c <;>
    simp [controlled, includeControl, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.one_apply] at h ⊢
  assumption


/-- The exact rational test never mistakes a nonzero rational radian term
for a multiple of π, even when they round to the same binary64 value. -/
theorem possible_of_period (device : Family) (n : ℕ) (r k : ℚ) (z : ℤ)
    (period : ((r : ℝ) + k * π) * 2 ^ exponent device n = (z : ℝ) * π) :
    possible device n r k = true := by
  let d : ℚ := 2 ^ exponent device n
  have h : (↑((z : ℚ) - k*d) : ℝ) * π = ↑(r*d : ℚ) := by
    simp only [d, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_intCast]
    linear_combination -period
  have equal : (z : ℚ) - k*d = 0 := by
    by_contra ne
    exact (irrational_pi.ratCast_mul ne).ne_rat _ h
  rw [equal, Rat.cast_zero, zero_mul] at h
  have zeroProd : r*d = 0 := by exact_mod_cast h.symm
  have hr : r = 0 := (mul_eq_zero.mp zeroProd).resolve_right (by unfold d; positivity)
  have hk : k * 2 ^ exponent device n = (z : ℚ) := (sub_eq_zero.mp equal).symm
  simp [possible, hr, hk, Rat.floor_intCast]

theorem period_obstruction {device : Family} {n : ℕ} {a : Angle}
    (h : obstructed device n a = .ok true) :
    cis (angleValue (OpenQASM.Kingston.assignment []) (IR.normalize a)) ^
      (2 ^ (exponent device n + 1) : ℕ) ≠ 1 := by
  unfold obstructed at h
  cases he : coefficients [] a with
  | error e => rw [he] at h; contradiction
  | ok pair =>
    obtain ⟨r,k⟩ := pair
    simp only [he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    rw [OpenQASM.Kingston.coefficients_eval _ _ _ he, cis, ← Complex.exp_nat_mul]
    intro heq
    obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp heq
    have hi := congrArg Complex.im hz
    simp [OpenQASM.Kingston.value, pow_succ] at hi
    have hr (m : ℕ) : ((2:ℂ)^m).re = (2:ℝ)^m := by
      simpa only [Complex.ofReal_pow, Complex.ofReal_ofNat] using
        Complex.ofReal_re ((2 : ℝ)^m)
    rw [hr] at hi
    have hp := possible_of_period device n r k z (by linear_combination hi / 2)
    simp [hp] at h


private theorem need_source {device : Family} {n : ℕ} {xs : List Angle} {ys : List Bool}
    (h : xs.mapM (obstructed device n) = .ok ys) (needed : true ∈ ys) :
    ∃ a ∈ xs, obstructed device n a = .ok true := by
  induction xs generalizing ys with
  | nil => cases h; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : obstructed device n x with
    | error e => rw [hx] at h; contradiction
    | ok b =>
      cases hs : xs.mapM (obstructed device n) with
      | error e => rw [hx, hs] at h; contradiction
      | ok bs =>
        rw [hx, hs] at h
        cases h
        rcases List.mem_cons.mp needed with eq | rest
        · exact ⟨x, List.mem_cons_self, eq.symm ▸ hx⟩
        · obtain ⟨a,ha,ea⟩ := ih hs rest
          exact ⟨a,List.mem_cons_of_mem _ ha,ea⟩

private theorem firstFree_sound {labels : List ℕ} {start size q : ℕ}
    (h : firstFree labels start size = some q) : q < start + size ∧ q ∉ labels := by
  induction size generalizing start with
  | zero => contradiction
  | succ size ih =>
    rw [firstFree] at h
    split at h
    · obtain ⟨lt,free⟩ := ih h
      exact ⟨by omega, free⟩
    · rename_i unused
      cases h
      exact ⟨by omega, by simpa using unused⟩

private theorem no_obstruction {device : Family} {n : ℕ} {xs : List Angle} {ys : List Bool}
    (h : xs.mapM (obstructed device n) = .ok ys) (absent : true ∉ ys) :
    ∀ a ∈ xs, obstructed device n a = .ok false := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : obstructed device n x with
    | error e => rw [hx] at h; contradiction
    | ok b =>
      cases hs : xs.mapM (obstructed device n) with
      | error e => rw [hx, hs] at h; contradiction
      | ok bs =>
        rw [hx, hs] at h
        cases h
        simp at absent
        exact List.forall_mem_cons.mpr ⟨by simpa [absent.1] using hx, ih hs absent.2⟩

private theorem reserve_sound {labels : List ℕ} {cap q : ℕ} {init restored : Bool}
    {reason : String} {plan : Allocation}
    (ok : reserve labels cap init restored reason = .ok plan) (chosen : plan.wire = some q) :
    q < cap ∧ q ∉ labels ∧ init = true ∧ restored = true := by
  unfold reserve at ok
  cases init <;> cases restored <;> try contradiction
  simp at ok
  cases hw : free labels cap with
  | none => rw [hw] at ok; contradiction
  | some w =>
    rw [hw] at ok
    cases ok
    cases chosen
    have found : q < cap ∧ q ∉ labels := by
      simpa using firstFree_sound (start := 0) (size := cap) hw
    exact ⟨found.1, found.2, rfl, rfl⟩

/-- A mandatory wire has a determinant witness. An optional wire needs
a nonzero debt and every segment must pass the determinant test. -/
def Justified (device : Family) (n : ℕ) (xs : List Angle) (spare : Bool) : Prop :=
  if spare then
    (∃ a ∈ xs, a ≠ zero) ∧ ∀ a ∈ xs, obstructed device n a = .ok false
  else ∃ a ∈ xs, obstructed device n a = .ok true

theorem allocation_sound {device : Family} {labels : List ℕ} {cap q : ℕ}
    {init restored spare : Bool} {xs : List Angle} {plan : Allocation}
    (ok : allocate device labels cap init restored xs spare = .ok plan) (chosen : plan.wire = some q) :
    q < cap ∧ q ∉ labels ∧ init = true ∧ restored = true ∧
      Justified device labels.length xs spare := by
  unfold allocate at ok
  cases hn : xs.mapM (obstructed device labels.length) with
  | error e => rw [hn] at ok; contradiction
  | ok needs =>
    simp only [hn, bind, Except.bind] at ok
    by_cases h : true ∈ needs
    · cases spare <;> simp [h, throw] at ok
      obtain ⟨lt,free,init,restored⟩ := reserve_sound ok chosen
      exact ⟨lt,free,init,restored,need_source hn h⟩
    · cases spare <;> simp [h, throw] at ok
      · cases ok; contradiction
      · split at ok
        · rename_i nonzero
          obtain ⟨lt,free,init,restored⟩ := reserve_sound ok chosen
          exact ⟨lt,free,init,restored,by simpa using nonzero,no_obstruction hn h⟩
        · contradiction

/-- Upper bound on the order of the determinant of a native program on n
wires. A proposed correction violating this bound is impossible for any
product of primitives satisfying the bound. -/
def order (device : Family) (n : ℕ) : ℕ := 2 ^ (exponent device n + 1 - n)

theorem determinant_obstruction {device : Family} {n : ℕ} {a : Angle}
    (h : obstructed device n a = .ok true) (U : Quantum.Op (Quantum.Basis n))
    (native : U.det ^ order device n = 1) :
    (cis (angleValue (OpenQASM.Kingston.assignment []) (IR.normalize a)) • U).det ^
      order device n ≠ 1 := by
  have size : Fintype.card (Quantum.Basis n) * order device n = 2 ^ (exponent device n + 1) := by
    simp only [Quantum.Basis, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, order,
      ← pow_add]
    have bound : n ≤ exponent device n + 1 := by unfold exponent; omega
    rw [Nat.add_sub_of_le bound]
  rw [Matrix.det_smul, mul_pow, native, mul_one, ← pow_mul, size]
  exact period_obstruction h

theorem native_product {d : Family} {n : ℕ} (xs : List (Quantum.Op (Quantum.Basis n)))
    (h : ∀ M ∈ xs, M.det ^ order d n = 1) : xs.prod.det ^ order d n = 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.prod_cons, Matrix.det_mul, mul_pow, h a List.mem_cons_self,
      ih (fun M hm => h M (List.mem_cons_of_mem _ hm)), mul_one]

/-- Decode the exact, independently parsed arguments of a serialized pulse. -/
def readPulse (q : ℕ) (op : LLVQM.Op) : Result Pulse := do
  unless op.wires = [q] && op.slot == 0 do throw "invalid phase wire"
  let [text] := op.angles | throw "invalid pulse arguments"
  let a ← parseAngle [] text
  if op.name == "gpi" then return .gpi a
  if op.name == "rz" then return .rz a
  throw "invalid phase pulse"

theorem read_emit {q : ℕ} {p : Pulse} {op : LLVQM.Op}
    (ok : p.emit q = .ok op) : readPulse q op = .ok p := by
  unfold Pulse.emit at ok
  dsimp only at ok
  cases h : parseAngle [] p.arg.render with
  | error e => rw [h] at ok; contradiction
  | ok a =>
    simp only [h, bind, Except.bind] at ok
    split at ok
    · rename_i eq
      subst a
      cases ok
      cases p <;> simp [readPulse, Pulse.name, Pulse.arg] at h ⊢ <;> rw [h]
    · contradiction

theorem read_correction {device : Family} {a : Angle} {q : ℕ} {ops : List LLVQM.Op}
    {explicit : Bool} (ok : correction device q a explicit = .ok ops) :
    ops.mapM (readPulse q) = .ok (pulses device a explicit) := by
  unfold correction at ok
  generalize pulses device a explicit = ps at *
  induction ps generalizing ops with
  | nil => cases ok; rfl
  | cons p ps ih =>
    rw [List.mapM_cons] at ok
    cases hp : p.emit q with
    | error e => rw [hp] at ok; contradiction
    | ok op =>
      cases hs : ps.mapM (Pulse.emit q) with
      | error e => rw [hp, hs] at ok; contradiction
      | ok rest =>
        rw [hp, hs] at ok
        cases ok
        rw [List.mapM_cons, read_emit hp, ih hs]
        rfl

end LLVQM.Target.Phase
