import LLVQM.Target.Verify
import LLVQMProofs.Exact

/-! Checked local products give equal operators on all registers. -/
noncomputable section
namespace LLVQM.Target.Exact
open IR IR.Exact.Kingston Matrix
open Phase (cis)

variable {n : ℕ}

private theorem norm_pi (k : ℚ) : IR.normalize (Phase.pi k) = piAngle k := by
  by_cases hk : k = 0
  · simp [hk, Phase.pi, Angle.closed, IR.normalize, part, piAngle]
  · simp [Phase.pi, Angle.closed, hk, IR.normalize, part]

private theorem norm_zero : IR.normalize Phase.zero = 0 := by
  exact norm_pi 0

set_option maxHeartbeats 650000 in
theorem basis_eval (n a : ℕ) {g : Gate} {args : List Angle} {v : Small}
    (ok : basis g (args.headD Phase.zero) = .ok v) :
    IR.Exact.gate (standard θ) n g (args.map IR.normalize) [a] =
      IR.Exact.wire n [] a v.eval := by
  cases g <;> simp only [basis, Except.ok.injEq, reduceCtorEq] at ok
  all_goals subst v
  all_goals simp only [IR.Exact.gate, eval_ident, IR.Exact.wire_one, eval_prod, eval_x,
    eval_z, eval_h, eval_p, eval_rz, eval_rx, eval_ry, norm_pi]
  all_goals cases args <;> simp [norm_zero]

def Duo.denote (n a b : ℕ) : Duo → Reg n
  | .cx => IR.Exact.wire n [a] b IR.Exact.x
  | .cz => IR.Exact.wire n [a] b IR.Exact.z
  | .swap => IR.Exact.swap n [] a b
  | .zz t =>
    let cx : Reg n := IR.Exact.wire n [a] b IR.Exact.x
    cx * IR.Exact.wire n [] b (IR.Exact.rz (standard θ) (IR.normalize t)) * cx

theorem duo_eval (n a b : ℕ) (args : List Angle) {g : Gate} {v : Duo}
    (ok : duoBasis g = .ok v) :
    IR.Exact.gate (standard θ) n g (args.map IR.normalize) [a,b] = v.denote n a b := by
  cases g <;> cases ok <;> rfl

theorem duo_acts {a b : Fin n} (ne : a ≠ b) (v : Duo) :
    Pair.Acts a b v.local (v.denote n a b) := by
  have cx := Pair.control_acts ne x
  have rev := (Pair.control_acts ne.symm x).reverse ne.symm
  have cz := Pair.control_acts ne z
  simp only [eval_x, eval_z] at cx rev cz
  cases v with
  | cx => exact cx
  | cz => exact cz
  | swap => exact (cx.prod rev).prod cx
  | zz t =>
    have e := Pair.right_acts a b (rz t)
    rw [eval_rz] at e
    exact (cx.prod e).prod cx

/-- Physical interpretation of the actual pulse stream in the data register.
A failed local parse is rejected by the checker before this total function
is used. Auxiliary pulses have a separate, zero-column interpretation. -/
def action (n : ℕ) (op : Op) : Reg n :=
  match op.wires with
  | [a] => IR.Exact.wire n [] a ((readOne op).toOption.getD ident).eval
  | [a,b] => ((readTwo op).toOption.getD .cx).denote n a b
  | _ => 1

def matrix (n : ℕ) : List Op → Reg n
  | [] => 1
  | op :: ops => matrix n ops * action n op

theorem matrix_append (n : ℕ) (xs ys : List Op) :
    matrix n (xs ++ ys) = matrix n ys * matrix n xs := by
  induction xs with
  | nil => simp [matrix]
  | cons u us ih => rw [List.cons_append, matrix, matrix, ih, Matrix.mul_assoc]

theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

theorem one_action (n a : ℕ) {u : Op} {v : Small} (ws : u.wires = [a])
    (ok : readOne u = .ok v) : action n u = IR.Exact.wire n [] a v.eval := by
  rw [action, ws, ok]
  rfl

theorem one_eval (n a : ℕ) (xs : List Op) {v : Small} (ok : evalOne a xs = .ok v) :
    matrix n xs = IR.Exact.wire n [] a v.eval := by
  induction xs generalizing v with
  | nil =>
    cases ok
    rw [matrix, eval_ident, IR.Exact.wire_one]
  | cons u us ih =>
    rw [evalOne] at ok
    obtain ⟨p,hp,rest⟩ := bind_ok ok
    obtain ⟨q,hq,r⟩ := bind_ok rest
    cases r
    unfold localOne at hp
    split at hp
    · rename_i ws
      rw [matrix, ih hq, one_action n a ws hp, eval_prod, IR.Exact.wire_mul]
    · contradiction

theorem two_action (n a b : ℕ) {u : Op} {v : Duo} (ws : u.wires = [a,b])
    (ok : readTwo u = .ok v) : action n u = v.denote n a b := by
  rw [action, ws, ok]
  rfl

theorem op_acts {a b : Fin n} (ne : a ≠ b) (u : Op) {p : Pair}
    (ok : localPair a b u = .ok p) : Pair.Acts a b p (action n u) := by
  unfold localPair at ok
  split at ok
  · rename_i ws
    obtain ⟨v,h,r⟩ := bind_ok ok
    cases r
    rw [one_action n a ws h]
    exact Pair.left_acts ne v
  split at ok
  · rename_i ws
    obtain ⟨v,h,r⟩ := bind_ok ok
    cases r
    rw [one_action n b ws h]
    exact Pair.right_acts a b v
  split at ok
  · rename_i ws
    obtain ⟨v,h,r⟩ := bind_ok ok
    cases r
    rw [two_action n a b ws h]
    exact duo_acts ne v
  split at ok
  · rename_i ws
    obtain ⟨v,h,r⟩ := bind_ok ok
    cases r
    rw [two_action n b a ws h]
    exact (duo_acts ne.symm v).reverse ne.symm
  · contradiction

theorem pair_acts {a b : Fin n} (ne : a ≠ b) (xs : List Op) {p : Pair}
    (ok : evalPair a b xs = .ok p) : Pair.Acts a b p (matrix n xs) := by
  induction xs generalizing p with
  | nil =>
    cases ok
    simpa [matrix, IR.Exact.wire_one] using Pair.right_acts a b ident
  | cons u us ih =>
    rw [evalPair] at ok
    obtain ⟨v,hv,rest⟩ := bind_ok ok
    obtain ⟨q,hq,r⟩ := bind_ok rest
    cases r
    exact (ih hq).prod (op_acts ne u hv)

theorem wire_scale (a : Fin n) (z : ℂ) (M : IR.Exact.Mat ℂ) :
    IR.Exact.wire n [] a (z • M) = z • IR.Exact.wire n [] a M := by
  apply rows_ext a
  intro i
  have l := rows_one a i (z • M) 1
  have r := rows_one a i M 1
  rw [Matrix.mul_one, Matrix.smul_mul] at l
  rw [Matrix.mul_one] at r
  rw [l, ← r]
  rfl

theorem verifyCall_sound {c : Call} {xs : List Op} {offset : Angle}
    (ok : verifyCall n c xs offset = .ok ()) :
    IR.Exact.denote (standard θ) n c = cis (value offset) • matrix n xs := by
  unfold verifyCall at ok
  unfold IR.Exact.denote
  dsimp only at ok
  split at ok
  · rename_i a ws
    rw [ws]
    by_cases ha : a < n
    · rw [ite_eq_left ha] at ok
      obtain ⟨u,hu,h⟩ := bind_ok ok
      obtain ⟨v,hv,test⟩ := bind_ok h
      split at test
      · rename_i e
        have eq := equal_sound e
        rw [basis_eval n a hu, one_eval n a xs hv, eq, eval_scale, eval_wave]
        exact wire_scale ⟨a,ha⟩ _ _
      · contradiction
    · rw [ite_eq_right ha] at ok
      contradiction
  · rename_i a b ws
    rw [ws]
    by_cases ha : a < n ∧ b < n ∧ a ≠ b
    · rw [ite_eq_left ha] at ok
      obtain ⟨u,hu,h⟩ := bind_ok ok
      obtain ⟨v,hv,test⟩ := bind_ok h
      split at test
      · rename_i e
        have ne : (⟨a,ha.1⟩ : Fin n) ≠ ⟨b,ha.2.1⟩ :=
          fun eq => ha.2.2 (congrArg Fin.val eq)
        have eq := (duo_acts ne u).same ((pair_acts ne xs hv).scale (wave offset)) e
        rw [duo_eval n a b c.args hu, ← eval_wave]
        exact eq
      · contradiction
    · rw [ite_eq_right ha] at ok
      contradiction
  · contradiction

theorem verify_sound {op : Op} {ops : List Op} {offset : Angle}
    (h : verify n op ops offset = .ok ()) :
    ∃ c, op.asCall [] = .ok c ∧
      IR.Exact.denote (standard θ) n c = cis (value offset) • matrix n ops := by
  obtain ⟨c,hc,hv⟩ := bind_ok h
  exact ⟨c,hc,verifyCall_sound hv⟩

end LLVQM.Target.Exact

-- Realize shared equations here so downstream modules import a single declaration.
run_cmd Lean.Elab.Command.liftTermElabM do
  discard <| Lean.Meta.getEqnsFor? ``LLVQM.Target.Exact.readOne
