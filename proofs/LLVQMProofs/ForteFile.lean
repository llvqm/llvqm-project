import LLVQM.Target.ForteFile
import LLVQMProofs.Forte
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! An accepted IonQ file is the rendering of the checked pulse sequence.
    Each written decimal agrees with its exact angle up to a stated bound. -/
noncomputable section
namespace LLVQM.Target.Forte.File
open IR
open Phase (cis)
open scoped Real

/-- The written angle, in turns, matches the exact angle in radians. Only an
    axis may differ by whole turns. -/
def Near (name : String) (a : Angle) (v : ℚ) : Prop :=
  ∃ r k, coefficients [] a = .ok (r,k) ∧ ∃ m : ℤ, (name = "zz" → m = 0) ∧
    |(v : ℝ) + m - turns a| ≤ (tolerance r : ℚ)

/-- What an accepted file says about one pulse of the target. -/
structure Encodes (qubits : ℕ) (op : Op) (u : Pulse) : Prop where
  name : u.name = op.name
  wires : u.wires = op.wires
  shape : (op.name ∈ ["gpi","gpi2"] ∧ ∃ q, op.wires = [q]) ∨
    op.name = "zz" ∧ ∃ a b, op.wires = [a,b] ∧ a ≠ b
  range : ∀ q ∈ op.wires, q < qubits
  angle : ∃ text a v, op.angles = [text] ∧ parseAngle [] text = .ok a ∧ value? u.angle = some v ∧
    0 ≤ v ∧ v ≤ limit op.name ∧ Near op.name a v

theorem pi_bounds : (piLow : ℝ) < π ∧ π < (piHigh : ℝ) := by
  constructor
  · refine lt_of_eq_of_lt ?_ Real.pi_gt_d20
    norm_num [piLow]
  · refine lt_of_lt_of_eq Real.pi_lt_d20 ?_
    norm_num [piHigh]

/-- The rational enclosure contains the number of turns of the exact angle. -/
theorem enclosure_sound {a : Angle} {r k : ℚ} (h : coefficients [] a = .ok (r,k)) :
    ((enclosure r k).1 : ℝ) ≤ turns a ∧ turns a ≤ ((enclosure r k).2 : ℝ) := by
  have value : turns a = r/(2*π) + k/2 := by
    unfold turns
    rw [show Exact.value a = _ from OpenQASM.Kingston.coefficients_eval [] a _ h]
    unfold OpenQASM.Kingston.value
    field_simp
  obtain ⟨lo,hi⟩ := pi_bounds
  have pos : (0 : ℝ) < piLow := by norm_num [piLow]
  have inv1 : 1/(2*(piHigh:ℝ)) ≤ 1/(2*π) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have inv2 : 1/(2*π) ≤ 1/(2*(piLow:ℝ)) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have rl : (r:ℝ)/(2*piLow) = r*(1/(2*piLow)) := by ring
  have rh : (r:ℝ)/(2*piHigh) = r*(1/(2*piHigh)) := by ring
  have rp : (r:ℝ)/(2*π) = r*(1/(2*π)) := by ring
  have key : min ((r:ℝ)/(2*piLow)) (r/(2*piHigh)) ≤ r/(2*π) ∧
      (r:ℝ)/(2*π) ≤ max ((r:ℝ)/(2*piLow)) (r/(2*piHigh)) := by
    rw [rl, rh, rp]
    rcases le_total 0 (r:ℝ) with s|s
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonneg_left inv1 s),
        (mul_le_mul_of_nonneg_left inv2 s).trans (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonpos_left inv2 s),
        (mul_le_mul_of_nonpos_left inv1 s).trans (le_max_right _ _)⟩
  rw [value]
  unfold enclosure
  dsimp only
  split <;> rename_i c
  · have c' : (r:ℝ)/(2*piLow) ≤ r/(2*piHigh) := by exact_mod_cast c
    rw [min_eq_left c', max_eq_right c'] at key
    push_cast
    exact ⟨by linarith [key.1], by linarith [key.2]⟩
  · have c' : (r:ℝ)/(2*piHigh) ≤ r/(2*piLow) := by exact_mod_cast (le_of_not_ge c)
    rw [min_eq_right c', max_eq_left c'] at key
    push_cast
    exact ⟨by linarith [key.1], by linarith [key.2]⟩

theorem near_sound {name : String} {a : Angle} {r k v : ℚ} (h : coefficients [] a = .ok (r,k))
    (ok : near (name == "zz") r k v = true) : Near name a v := by
  obtain ⟨low,high⟩ := enclosure_sound h
  simp only [near, Bool.and_eq_true, decide_eq_true_eq] at ok
  generalize hm : (if (name == "zz") = true then (0:ℤ) else _) = m at ok
  obtain ⟨c1,c2⟩ := ok
  refine ⟨r,k,h,m,fun e => ?_,?_⟩
  · rw [← hm, ite_eq_left (by simp [e])]
  · have c1' : ((v + m - (enclosure r k).1 : ℚ) : ℝ) ≤ (tolerance r : ℚ) := by exact_mod_cast c1
    have c2' : (((enclosure r k).2 - (v + m) : ℚ) : ℝ) ≤ (tolerance r : ℚ) := by exact_mod_cast c2
    push_cast at c1' c2'
    rw [abs_le]
    constructor <;> linarith

theorem pulse_sound {n : ℕ} {op : Op} {written : String} {u : Pulse} (ok : pulse n op written = .ok u) :
    Encodes n op u ∧ u.angle = written := by
  unfold pulse at ok
  by_cases shape : (shaped op && op.wires.all (· < n)) = true
  case neg => rw [ite_eq_right shape] at ok; cases ok
  rw [ite_eq_left shape] at ok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at shape
  split at ok
  case h_2 => contradiction
  rename_i text angles
  obtain ⟨a,ha,ok⟩ := Exact.bind_ok ok
  obtain ⟨⟨r,k⟩,hc,ok⟩ := Exact.bind_ok ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  rename_i v hv
  split at ok
  case isFalse => contradiction
  rename_i range
  split at ok
  case isFalse => contradiction
  rename_i close
  cases ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at range
  refine ⟨⟨rfl,rfl,?_,shape.2,text,a,v,angles,ha,hv,range.1,range.2,near_sound hc close⟩,rfl⟩
  · have := shape.1
    unfold shaped at this
    split at this
    · rename_i e w; exact .inl ⟨by simp [e],_,w⟩
    · rename_i e w; exact .inl ⟨by simp [e],_,w⟩
    · rename_i e w; exact .inr ⟨e,_,_,w,by simpa using this⟩
    · contradiction

theorem zip_sound {n : ℕ} : ∀ {ops : List Op} {angles : List String} {us : List Pulse},
    ops.length = angles.length →
    (ops.zip angles).mapM (fun (op,written) => pulse n op written) = (.ok us : Result _) →
    List.Forall₂ (Encodes n) ops us ∧ us.map Pulse.angle = angles
  | [], [], _, _, ok => by cases ok; exact ⟨.nil,rfl⟩
  | [], _::_, _, l, _ | _::_, [], _, l, _ => by simp at l
  | op::ops, w::ws, us, l, ok => by
    rw [List.zip_cons_cons, List.mapM_cons] at ok
    obtain ⟨u,hu,ok⟩ := Exact.bind_ok ok
    obtain ⟨rest,hr,r⟩ := Exact.bind_ok ok
    cases r
    obtain ⟨e,a⟩ := pulse_sound hu
    obtain ⟨es,as⟩ := zip_sound (by simpa using l) hr
    exact ⟨.cons e es, by simp [a,as]⟩

/-- An accepted file has no other content than the checked pulses in order. -/
theorem check_sound {p : Target.Program} {angles : List String} {text : String} {t : Tape}
    (ok : check p angles text = .ok t) :
    terminal p = .ok t ∧ ∃ us, text = render p.flow.qubits us ∧ us.map Pulse.angle = angles ∧
      List.Forall₂ (Encodes p.flow.qubits) t.pulses us := by
  unfold check at ok
  split at ok
  case isFalse => contradiction
  obtain ⟨t',ht,ok⟩ := Exact.bind_ok ok
  split at ok
  case isFalse => contradiction
  rename_i len
  obtain ⟨us,hu,ok⟩ := Exact.bind_ok ok
  split at ok
  case isFalse => contradiction
  rename_i same
  cases ok
  obtain ⟨e,a⟩ := zip_sound (by simpa using len) hu
  exact ⟨ht,us,(beq_iff_eq.mp same).symm,a,e⟩

/-- The error of the phase that a written angle stands for. Whole turns of an
    axis have no effect. -/
theorem phase_error {name : String} {a : Angle} {v : ℚ} (h : Near name a v) :
    ∃ r k, coefficients [] a = .ok (r,k) ∧
      ‖cis (2 * π * v) - cis (2 * π * turns a)‖ ≤ 2 * π * (tolerance r : ℚ) := by
  obtain ⟨r,k,hc,m,_,close⟩ := h
  refine ⟨r,k,hc,?_⟩
  have whole : cis (2 * π * v) = cis (2 * π * turns a) * Complex.exp (Complex.I *
      ((2 * π * (v + m - turns a) : ℝ) : ℂ)) := by
    unfold Phase.cis
    rw [← Complex.exp_add, ← mul_one (Complex.exp (((2 * π * v : ℝ) : ℂ) * Complex.I)),
      ← Complex.exp_int_mul_two_pi_mul_I m, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have unit : ‖cis (2 * π * turns a)‖ = 1 := by
    unfold Phase.cis
    exact Complex.norm_exp_ofReal_mul_I _
  rw [whole, ← mul_sub_one, norm_mul, unit, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
  exact mul_le_mul_of_nonneg_left close Real.two_pi_pos.le

end LLVQM.Target.Forte.File
