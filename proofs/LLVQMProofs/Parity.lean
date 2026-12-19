import LLVQM.Target.Parity
import LLVQMProofs.Verify
import LLVQMProofs.Routing

/-! Checked synthesis of dyadic phases without a clean auxiliary. -/
noncomputable section
namespace LLVQM.Target.Native
open IR IR.Exact.Kingston

def ideal (n : ℕ) : List Op → Reg n
  | [] => 1
  | u :: us => ideal n us * match u.asCall [] with
    | .ok call => IR.Exact.denote (standard Exact.θ) n call
    | .error _ => 1

end LLVQM.Target.Native

namespace LLVQM.Target.Parity
open IR IR.Exact.Kingston Quantum Matrix Function
open Phase (cis cis_add cis_zero)
variable {n : ℕ}

def product (n : ℕ) : List Call → Reg n
  | [] => 1
  | u :: us => product n us * IR.Exact.denote (standard Exact.θ) n u

theorem product_append (xs ys : List Call) :
    product n (xs ++ ys) = product n ys * product n xs := by
  induction xs with
  | nil => simp [product]
  | cons u us ih => rw [List.cons_append, product, product, ih, Matrix.mul_assoc]

theorem emitted {xs : List Call} {ops : List Op} (ok : xs.mapM emit = .ok ops) :
    Native.ideal n ops = product n xs := by
  induction xs generalizing ops with
  | nil => cases ok; rfl
  | cons c cs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨op,h,h'⟩ := Exact.bind_ok ok
    obtain ⟨rest,ht,r⟩ := Exact.bind_ok h'
    cases r
    have read : op.asCall [] = .ok c := by
      have he := (OpenQASM.Kingston.emit_acts (n:=n) Exact.θ (.gate c) op h).1
      unfold OpenQASM.Kingston.decode at he
      split at he
      · cases he
      obtain ⟨v,hv,hc⟩ := Exact.bind_ok he
      cases hc
      exact hv
    rw [Native.ideal,read,ih ht,product]

def blank (cs : List (Fin n)) (i : Basis n) : Prop :=
  ∀ x ∈ cs, i x = false

instance (cs : List (Fin n)) (i : Basis n) : Decidable (blank cs i) := by
  unfold blank
  infer_instance

def shift (a : Angle) (cs : List (Fin n)) (i : Basis n) : ℝ :=
  if blank cs i then 2 ^ cs.length * Exact.value a else 0

def sign (b : Bool) (r : ℝ) := if b then r else -r

theorem rotate (a : Angle) (t : Fin n) (M : Reg n) (i j : Basis n) :
    (product n [rz t a] * M) i j = cis (sign (i t) (Exact.value a)) * M i j := by
  rw [product,product,Matrix.one_mul]
  change (IR.Exact.wire n [] t (IR.Exact.rz (standard Exact.θ)
    (IR.normalize (OpenQASM.scaleAngle 2 a))) * M) i j = _
  have h := congrFun (congrFun (rows_one t i
    (IR.Exact.rz (standard Exact.θ) (IR.normalize (OpenQASM.scaleAngle 2 a))) M) (i t)) j
  simp only [rows,Matrix.submatrix_apply,update_eq_self,id_eq] at h
  refine h.trans ?_
  rw [IR.Exact.rz_spec]
  change ((Gates.rz (Exact.value (OpenQASM.scaleAngle 2 a))).val *
    rows t i M) (i t) j = _
  rw [Exact.scaled]
  simp only [Gates.rz,Gates.phases,Matrix.diagonal_mul,rows,Matrix.submatrix_apply,
    update_eq_self,id_eq]
  cases hi : i t <;> simp [sign,Phase.cis]
  left; congr 1; ring

theorem cross (c t : Fin n) (ne : c ≠ t) (M : Reg n) (i j : Basis n) :
    (product n [cx c t] * M) i j = M (update i t (i c != i t)) j := by
  rw [product,product,Matrix.one_mul]
  exact cx_mul ne M i j

theorem exchange (c t : Fin n) (ne : c ≠ t) (M : Reg n) (i j : Basis n) :
    (product n [swap c t] * M) i j = M (i ∘ Equiv.swap c t) j := by
  rw [product,product,Matrix.one_mul]
  change (IR.Exact.swap (R:=ℂ) n [] c t * M) i j = _
  rw [IR.Exact.swap_spec,Matrix.mul_apply]
  simp [Routing.swap_entry c t ne,ite_mul]

theorem shift_update {t : Fin n} {cs : List (Fin n)} (ht : t ∉ cs)
    (a : Angle) (i : Basis n) (v : Bool) :
    shift a cs (update i t v) = shift a cs i := by
  have h : blank cs (update i t v) ↔ blank cs i := by
    unfold blank
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    have ne : x ≠ t := by rintro rfl; contradiction
    rw [update_of_ne ne]
  unfold shift
  exact if_congr h rfl rfl

theorem shift_swap {c t : Fin n} {cs : List (Fin n)} (ht : t ∉ cs) (hc : c ∉ cs)
    (a : Angle) (i : Basis n) :
    shift a cs (i ∘ Equiv.swap t c) = shift a cs i := by
  have h : blank cs (i ∘ Equiv.swap t c) ↔ blank cs i := by
    unfold blank
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    have ne : x ≠ t := by rintro rfl; contradiction
    have ne' : x ≠ c := by rintro rfl; contradiction
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ne ne']
  unfold shift
  exact if_congr h rfl rfl

theorem shift_cons (a : Angle) (c : Fin n) (cs : List (Fin n)) (i : Basis n) :
    shift a (c::cs) i = if i c then 0 else 2 * shift a cs i := by
  have eq : blank (c::cs) i ↔ i c = false ∧ blank cs i := List.forall_mem_cons
  cases hi : i c <;> by_cases h : blank cs i <;>
    simp [shift, eq, hi, h, pow_succ]
  ring

theorem fan_apply (line : Bool) (a : Angle) (t : Fin n) (cs : List (Fin n))
    (valid : (t :: cs).Nodup) (M : Reg n) (i j : Basis n) :
    (product n (fan line a t cs) * M) i j =
    cis (sign (i t) (shift a cs i)) * M i j := by
  induction cs generalizing t M i with
  | nil =>
    rw [fan,rotate]
    simp [shift,blank]
  | cons c cs ih =>
    obtain ⟨ht,hcs⟩ := List.nodup_cons.mp valid
    simp only [List.mem_cons,not_or] at ht
    obtain ⟨hc,nd⟩ := List.nodup_cons.mp hcs
    let sub := if line && !cs.isEmpty then [swap t c] ++ fan line a c cs ++ [swap t c]
               else fan line a t cs
    have aux (B : Reg n) (k : Basis n) : (product n sub * B) k j =
        cis (sign (k t) (shift a cs k)) * B k j := by
      unfold sub
      split
      · simp only [product_append,Matrix.mul_assoc]
        rw [exchange _ _ ht.1, ih c (List.nodup_cons.mpr ⟨hc,nd⟩), exchange _ _ ht.1,
          shift_swap ht.2 hc]
        have e : (k ∘ Equiv.swap t c) ∘ Equiv.swap t c = k := by funext w; simp
        rw [e,Function.comp_apply,Equiv.swap_apply_right]
      · exact ih t (List.nodup_cons.mpr ⟨ht.2,nd⟩) B k
    change (product n (sub ++ [cx c t] ++ sub ++ [cx c t]) * M) i j = _
    simp only [product_append,Matrix.mul_assoc]
    rw [cross _ _ (Ne.symm ht.1),aux,cross _ _ (Ne.symm ht.1),aux,shift_update ht.2, shift_cons,
      update_of_ne (Ne.symm ht.1),update_self,update_idem,← mul_assoc,← cis_add]
    have back : update i t (i c != (i c != i t)) = i := by
      have : (i c != (i c != i t)) = i t := by cases i c <;> cases i t <;> decide
      rw [this, update_eq_self]
    rw [back]
    congr 2
    cases i c <;> cases i t <;> simp [sign] <;> ring

theorem circuit_apply (line : Bool) (a : Angle) (ts : List (Fin n))
    (valid : ts.Nodup) (M : Reg n) (i j : Basis n) :
    (product n (circuit line a ts) * M) i j =
    cis (Exact.value a - shift a ts i) * M i j := by
  induction ts with
  | nil => simp [circuit, product, shift, blank]
  | cons t ts ih =>
    rw [circuit, product_append, Matrix.mul_assoc, fan_apply _ _ _ _ valid,
      ih (List.nodup_cons.mp valid).2, ← mul_assoc, ← cis_add, shift_cons]
    congr 2
    cases i t <;> simp [sign]
    ring

theorem scalar (line : Bool) (a : Angle) (ts : List (Fin n))
    (valid : ts.Nodup) (per : period a ts.length) :
    product n (circuit line a ts) = cis (Exact.value a) • (1 : Reg n) := by
  have eq := Exact.equal_sound per
  rw [Exact.eval_scale,Exact.eval_ident,Exact.eval_wave,Exact.scaled] at eq
  have he : cis (2^ts.length * Exact.value a) = 1 := by
    simpa using congrFun (congrFun eq false) false
  ext i j
  have cancel : cis (Exact.value a - shift a ts i) = cis (Exact.value a) := by
    have h : cis (shift a ts i) = 1 := by unfold shift; split <;> simp [he]
    conv => rhs; rw [← sub_add_cancel (Exact.value a) (shift a ts i),cis_add,h,mul_one]
  have h := circuit_apply line a ts valid 1 i j
  rw [Matrix.mul_one,cancel] at h
  exact h

theorem synthesize_sound {g : Routing.Graph} {line : Bool} {labels : List ℕ} {a : Angle} {ops : List Op}
    (ok : synthesize n labels line g a = .ok ops) :
    Native.ideal n ops = cis (Exact.value a) • (1 : Reg n) := by
  unfold synthesize at ok
  split at ok
  · dsimp only at ok
    obtain ⟨_,_,h⟩ := Exact.bind_ok ok
    obtain ⟨used,_,h⟩ := Exact.bind_ok h
    split at h
    · rename_i valid
      rw [emitted h]
      exact scalar line a used valid.1 valid.2
    · contradiction
  · contradiction

end LLVQM.Target.Parity
