import LLVQMProofs.Equations
import LLVQM.Interference
import LLVQMProofs.RuntimeFamily

/-! The specialization theorem refers to the exact operations emitted by
    the executable producer, with measurement order and workspace fixed. -/
noncomputable section
namespace LLVQM.Interference
open IR IR.FiniteStage PhaseFamily QJIT Matrix
open Target.Projective (action matrix matrix_append)

def D.angle : D → ℚ
  | .t => 1/4
  | .pi8 => 1/8
  | .pi16 => 1/16

def D.call : D → Call
  | .t => ⟨.t,[],[0]⟩
  | .pi8 => ⟨.p,[[⟨1/8,"pi"⟩]],[0]⟩
  | .pi16 => ⟨.p,[[⟨1/16,"pi"⟩]],[0]⟩

def D.local (d : D) := Exact.turn (standard 0) (piAngle d.angle)
def H := Exact.h (standard 0).h
def unitary (d : D) := H * d.local ^ 8 * H

theorem D.parse (d : D) : (d.op 0).asCall [] = .ok d.call := by
  cases d <;> cbv

theorem D.denote (d : D) : Exact.denote (standard 0) 1 d.call = Exact.wire 1 [] 0 d.local := by
  cases d <;> simp [Exact.denote, D.call, Exact.gate, IR.normalize, part, D.local, D.angle]

theorem D.stage (d : D) (k : ℕ) (h : d.level ≤ k) : inStage k (d.angle / 2) := by
  have den : (d.angle / 2).den = 2 ^ d.level := by cases d <;> cbv
  have log : (2 ^ d.level : ℕ).log2 = d.level := by cases d <;> decide
  simp [inStage, den, log, h]

variable {R : Type}

theorem individual (p : Provider R) :
    Admits p.stage.k (Exact.denote (standard 0) 1 ⟨.h,[],[0]⟩) ∧
    Admits p.stage.k (Exact.denote (standard 0) 1 p.gate.call) := by
  refine ⟨(admit_H p.stage.lower 0).wire [] 0, ?_⟩
  rw [D.denote]
  exact (admit_turn 0 _ (p.gate.stage _ p.enough)).wire [] 0

private theorem power (d : D) (count : ℕ) :
    matrix 1 0 [] (List.replicate count (d.op 0)) = Exact.wire 1 [] 0 (d.local ^ count) := by
  induction count with
  | zero => simp [matrix, Exact.wire_one]
  | succ n ih =>
    rw [List.replicate_succ, matrix, ih, action, d.parse]
    change _ * Exact.denote (standard 0) 1 d.call = _
    rw [d.denote, Exact.wire_mul, pow_succ]

theorem emitted_word (d : D) : matrix 1 0 [] (word d) = Exact.wire 1 [] 0 (unitary d) := by
  have hh : matrix 1 0 [] [⟨"h",[0],[],0⟩] = Exact.wire 1 [] 0 H := by
    rw [matrix, matrix, Matrix.one_mul]
    rfl
  rw [word, matrix_append, matrix_append, hh, power, Exact.wire_mul, Exact.wire_mul,
    unitary, Matrix.mul_assoc]

theorem specialization (p : Provider R) (out : Prepared (Vector Bool 1))
    (ok : family.specialize (experiment p) = .ok out) :
    out.program.flow.qubits = 1 ∧ out.program.flow.width = 1 ∧
    out.program.flow.coefficients = .dyadic p.stage.k ∧
    out.program.flow.registers = [⟨"out",1⟩] ∧
    out.program.flow.blocks = #[{ops := word p.gate ++ [⟨"measure",[0],[],0⟩], output := [0]}] ∧
    Target.Projective.product 1 0 out.program.flow = Exact.wire 1 [] 0 (unitary p.gate) ∧
    ∀ bit : Bool, out.complete [bit] = .ok #v[bit] := by
  obtain ⟨ref,hr,e,w,c,params,b,readout⟩ := family.success (experiment p) out ok
  change some (reference (experiment p)) = some ref at hr
  cases hr
  have blocks : out.program.flow.blocks =
      #[{ops := word p.gate ++ [⟨"measure",[0],[],0⟩], output := [0]}] := by rw [e]; rfl
  refine ⟨w,b,c,by rw [e]; rfl,blocks,?_,fun bit => readout #v[bit]⟩
  have reads := Target.Projective.matrix_reads (n:=1) 0 [] [⟨"measure",[0],[],0⟩] (by decide)
  simp [Target.Projective.product, blocks, params, matrix_append, emitted_word, reads]

private theorem eighth (d : D) :
    d.local ^ 8 = Tmat ((standardPhase 0).u (piAngle (16*d.angle))) := by
  unfold D.local Exact.turn Exact.phases Tmat
  rw [Matrix.diagonal_pow]
  congr 1
  funext i
  cases i
  · simp [Exact.spin, standard, (standardPhase 0).zero]
  · simp only [Pi.pow_apply, ite_true, Exact.spin, standard, ← (standardPhase 0).nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    simp [piAngle, Prod.mk_add_mk]
    ring

theorem operators :
    unitary .t = 1 ∧ unitary .pi8 = Exact.x ∧
    unitary .pi16 = H * Tmat ((standardPhase 0).u (piAngle 1)) * H := by
  have two : (standardPhase 0).u (piAngle 2) = -1 := by
    have sq := Exact.i_sq (standard 0) (standard_supports 0 .cyclotomic)
    change (standardPhase 0).u _ * (standardPhase 0).u _ = -1 at sq
    rwa [← (standardPhase 0).add, show piAngle 1 + piAngle 1 = piAngle 2 by
      norm_num [piAngle, Prod.mk_add_mk]] at sq
  have four : (standardPhase 0).u (piAngle 4) = 1 := by
    rw [show piAngle 4 = piAngle 2 + piAngle 2 by norm_num [piAngle, Prod.mk_add_mk],
      (standardPhase 0).add, two]
    simp
  have hh : HadamardLaw (standard 0).h := standard_supports 0 .hadamard
  constructor
  · rw [unitary, eighth, show 16 * D.t.angle = 4 by norm_num [D.angle], four]
    have one : Tmat (1 : ℂ) = 1 := by simp [Tmat]
    rw [one, Matrix.mul_one]
    exact Exact.h_mul_h hh
  constructor
  · rw [unitary, eighth, show 16 * D.pi8.angle = 2 by norm_num [D.angle], two]
    ext i j
    cases i <;> cases j <;>
      simp [H, Exact.h, Exact.x, Exact.twoByTwo, Tmat, Matrix.mul_apply] <;>
      linear_combination hh.norm
  · rw [unitary, eighth, show 16 * D.pi16.angle = 1 by norm_num [D.angle]]

theorem ideal_readout :
    weightOf (unitary .t) false id = 0 ∧ weightOf (unitary .pi8) false id = 1 := by
  rw [operators.1, operators.2.1]
  simp [weightOf, Exact.x, Exact.twoByTwo]

theorem reject_pi8 :
    inStage 3 (D.pi8.angle / 2) = false ∧
      ∃ message, choose "R3" .pi8 = .error message := by
  refine ⟨by cbv, ?_⟩
  exact ⟨_,rfl⟩

/-- This dictionary only occurs under the call-site coverage theorem
    below. Every non-H call in the coherent segment is the selected D. -/
def lifts (p : Provider R) : Dynamic.Gates (A p.stage.k) 1 :=
  fun c => if c.gate = .h then (individual p).1.lift else (individual p).2.lift

theorem covered (p : Provider R) (out : Prepared (Vector Bool 1))
    (ok : family.specialize (experiment p) = .ok out) : Dynamic.Covered 0 (lifts p) out.program := by
  obtain ⟨_,_,_,_,blocks,_⟩ := specialization p out ok
  obtain ⟨_,_,_,_,_,params,_⟩ := family.success (experiment p) out ok
  intro i x hx c hc
  rw [blocks] at hx
  rw [params] at hc
  cases i with
  | succ i => simp at hx
  | zero =>
    change x ∈ word p.gate ++ [⟨"measure",[0],[],0⟩] at hx
    simp [word] at hx
    rcases hx with rfl | hx | rfl | rfl
    · change (Except.ok ⟨.h,[],[0]⟩ : Result Call) = _ at hc
      cases hc
      exact (individual p).1.faithful
    · subst x
      rw [D.parse] at hc
      cases hc
      have ne : p.gate.call.gate ≠ .h := by cases p.gate <;> decide
      rw [lifts, ite_eq_right ne]
      exact (individual p).2.faithful
    · change (Except.ok ⟨.h,[],[0]⟩ : Result Call) = _ at hc
      cases hc
      exact (individual p).1.faithful
    · cases hc

theorem realize_selected (p : Provider R) (out : Prepared (Vector Bool 1))
    (ok : family.specialize (experiment p) = .ok out) :
    (Dynamic.D (Dynamic.realize p.stage.inclusion (lifts p)) out.program).map
        p.stage.model.embedding.map =
      Dynamic.D (Exact.denote (standard 0) 1) out.program := by
  have h := covered p out ok
  exact Dynamic.map_D _ _ _ _ (fun i x hx c hc => h i x hx c hc)

/-- Reuse finite-stage optimization naturality only when the optimized
    calls are covered too. The model is selected by the same provider. -/
theorem optimize_selected (p : Provider R) (out : Prepared (Vector Bool 1))
    (ok : family.specialize (experiment p) = .ok out) (passes : List String)
    (q : Checked) (ho : out.program.optimize passes = .ok q)
    (hq : Dynamic.Covered 0 (lifts p) q) :
    Dynamic.D (Dynamic.realize p.stage.inclusion (lifts p)) q =
      Dynamic.D (Dynamic.realize p.stage.inclusion (lifts p)) out.program := by
  rw [← Dynamic.realize_D, ← Dynamic.realize_D,
    Dynamic.finite_optimize _ _ _ ho _ _ (covered p out ok) hq]

private theorem checked_ok {a : Result Unit} (h : a.isOk = true) : a = .ok () := by
  cases a with
  | ok u => cases u; rfl
  | error e => contradiction

-- Let proof-producing evaluation reduce the dependent validation branch.
@[local cbv_eval] private theorem validate_if (g : Flow) :
    g.validate =
      if h : g.check.isOk then .ok ⟨g,checked_ok h⟩
      else match g.check with
        | .ok _ => .error "unreachable"
        | .error message => .error message := by
  unfold Flow.validate
  split
  · rename_i e
    rw [dite_eq_left (show g.check.isOk = true by rw [e]; rfl)]
  · rename_i e
    rw [dite_eq_right (by rw [e]; exact Bool.false_ne_true), e]

def admitted (q : Input) : Bool :=
  match select q with
  | .ok r => (family.specialize r).isOk
  | .error _ => false

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4800000 in
/-- Non-vacuous specialization at the three stages and with the same
    erased index used before and after supplying data. Checked by reduction
    in Lean, independently of native execution. -/
theorem accepted_instances :
    admitted (.experiment "R3" .t) = true ∧
    admitted (.experiment "Rinf" .pi8) = true ∧
    admitted (.experiment "Rinf" .pi16) = true ∧
    admitted (.experiment "Rinf" .t) = true ∧
    admitted (.experiment "R3" .pi8) = false ∧
    admitted .fixed = true ∧ admitted .choice = false ∧
    admitted (.sized 2 #[true,false]) = true ∧
    admitted (.sized 3 #[true,false,true]) = false := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> cbv

end LLVQM.Interference
