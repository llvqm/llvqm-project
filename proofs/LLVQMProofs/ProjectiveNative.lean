import LLVQM.Target.Standalone
import LLVQMProofs.Projective
import LLVQMProofs.Emission

/-! Verify both the operator and the action on measured paths, directly
    from the emitted pulses. No phase carrier is allocated. -/
noncomputable section
namespace LLVQM.Target.Projective
open IR Matrix Native LLVQM.Dynamic
open Phase (cis cis_zero cis_add)
variable {n : ℕ} {b : Backend}

def phase (a : Angle) := cis (Exact.value a)

theorem phase_norm (a : Angle) : star (phase a) * phase a = 1 := by
  have conj : star (phase a) = cis (-Exact.value a) := by
    unfold phase Phase.cis
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]
  rw [conj, phase, ← cis_add, neg_add_cancel, cis_zero]

@[simp] theorem phase_zero : phase Phase.zero = 1 := by
  simp [phase, Exact.value, Phase.zero, Angle.closed, normalize_eval]

theorem phase_add (a c : Angle) :
    phase (OpenQASM.addAngle a c) = phase a * phase c := by
  unfold phase Exact.value
  rw [IR.normalize_addAngle, map_add, cis_add]

def pulses (n : ℕ) (xs : List Op) :=
  Exact.matrix n (xs.filter fun x => !Phase.fence x)

theorem pulses_append (xs ys : List Op) :
    pulses n (xs ++ ys) = pulses n ys * pulses n xs := by
  rw [pulses,List.filter_append,Exact.matrix_append]
  rfl

def operator (n : ℕ) (f : Flow) :=
  pulses n (f.blocks[0]?.getD ({ops := []} : Block)).ops

theorem run_paths {xs : List Op} {d : Data} (h : Realizes n xs d)
    (ok : ∀ u ∈ d.ops, Phase.fence u = false ∧ (b.family = .forte ∨ standardPulse u = true))
    (ps : List (Path n)) :
    readCode b.family d.ops ps = Dynamic.code Exact.θ [] xs ps := by
  obtain ⟨eq,acts⟩ := h
  rw [pulse_code _ ok, ← distribute]
  have each (p : Path n) :
      Dynamic.code Exact.θ [] xs [p] = [evolve (Exact.matrix n d.ops) p] := by
    obtain ⟨⟨⟨M,_⟩,bits⟩,out,hb,hM⟩ := acts p
    rw [out, ← evolve_cis (Exact.value d.amount), ← eq]
    change bits = p.bits at hb
    change M = _ at hM
    subst M bits
    rfl
  simp only [each, ← List.map_eq_flatMap]

theorem emit_sound {merge : Bool} {g : Group} {s : Segment} (ok : emit b n merge g = .ok s) :
    s.group = g ∧ s.extra = [] ∧
    matrix n Exact.θ [] g.inputs = phase s.data.amount • pulses n s.emit ∧
    ∀ ps : List (Path n), readCode b.family s.emit ps = Dynamic.code Exact.θ [] g.inputs ps := by
  cases g with
  | event u =>
    rw [emit] at ok
    split at ok
    case isFalse => contradiction
    rename_i h
    cases ok
    refine ⟨rfl,rfl,?_,?_⟩
    · have names : u.name = "measure" ∨ u.name = "reset" ∨ u.name = "barrier" := by
        simp [Phase.fence] at h
        tauto
      simp [Segment.emit,Group.inputs,matrix,pulses,h,Exact.matrix,fence Exact.θ [] u names]
    · intro ps
      have evt : readStep (n:=n) b.family u = step Exact.θ [] u := by
        funext x
        simp [readStep,h]
      simp [Segment.emit,Group.inputs,readCode,Dynamic.code,evt]
  | run xs =>
    rw [emit] at ok
    obtain ⟨plain,hp,r⟩ := Exact.bind_ok ok
    have start : Realizes n xs plain := raw_sound hp
    have hd : Realizes n xs ((if merge then Native.shorten b n plain else none).getD plain) := by
      cases h : (if merge then Native.shorten b n plain else none) with
      | none => exact start
      | some s =>
        split at h
        · exact start.shorten h
        · contradiction
    dsimp only at r
    generalize (if merge then Native.shorten b n plain else none).getD plain = d at hd r
    split at r
    case isFalse => contradiction
    rename_i read
    cases r
    simp only [List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,
      decide_eq_true_eq] at read
    have keep : (d.ops.filter fun x => !Phase.fence x) = d.ops :=
      List.filter_eq_self.mpr fun u mem => by simp [(read u mem).1]
    refine ⟨rfl,rfl,?_,?_⟩
    · simp only [Group.inputs, Segment.emit, List.append_nil, matrix_ideal, pulses, keep]
      exact hd.1
    · simpa only [Group.inputs, Segment.emit, List.append_nil] using run_paths hd read

theorem segments_sound {merge : Bool} {gs : List Group} {ss : List Segment}
    (ok : gs.mapM (emit b n merge) = .ok ss) :
    (∀ s ∈ ss, s.extra = []) ∧
    matrix n Exact.θ [] (ss.flatMap (·.group.inputs)) =
      phase (amount ss) • pulses n (ss.flatMap Segment.emit) ∧
    ∀ ps : List (Path n), readCode b.family (ss.flatMap Segment.emit) ps =
      Dynamic.code Exact.θ [] (ss.flatMap (·.group.inputs)) ps := by
  induction gs generalizing ss with
  | nil =>
    cases ok
    simp [matrix,pulses,Exact.matrix,amount,readCode,Dynamic.code]
  | cons g gs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨s,hs,h⟩ := Exact.bind_ok ok
    obtain ⟨tail,ht,r⟩ := Exact.bind_ok h
    cases r
    obtain ⟨hg,extra,head,paths⟩ := emit_sound hs
    obtain ⟨none,rest,after⟩ := ih ht
    refine ⟨List.forall_mem_cons.mpr ⟨extra,none⟩,?_,?_⟩
    · simp only [List.flatMap_cons,hg,matrix_append,pulses_append,head,rest]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
      simp only [amount, List.foldr_cons,phase_add]
    · intro ps
      rw [List.flatMap_cons,List.flatMap_cons,code_append]
      have append (a c : List Op) : readCode b.family (a ++ c) ps =
          readCode b.family c (readCode b.family a ps) := List.foldl_append
      rw [append]
      rw [after,paths,hg]

theorem lower_sound {p : Target.Program} {g : Routing.Graph} {rules : ℕ} {o : Native.Output}
    (ok : lower b g p rules = .ok o) :
    p.flow.blocks.size = 1 ∧ o.ctx.n = p.flow.qubits ∧ o.ctx.backend = b ∧
    o.program.placement = p.placement ∧ o.program.ancilla = none ∧
    (∀ t ∈ o.traces, ∀ s ∈ t.segments, s.extra = []) ∧
    Rel (phase (nativeAngle o)) (product o.ctx.n Exact.θ {p.flow with params := []})
      (operator o.ctx.n o.program.flow) ∧
    ∀ (fuel i : ℕ) (a : Path o.ctx.n),
      readWalk b.family o.program.flow fuel i a =
        walk {p.flow with params := []} Exact.θ fuel i a := by
  unfold lower at ok
  obtain ⟨s,hs,h⟩ := Exact.bind_ok ok
  obtain ⟨ss,ht,h⟩ := Exact.bind_ok h
  split at h
  case isFalse => contradiction
  rename_i same
  cases h
  have eq := (eligible_sound hs).1
  obtain ⟨none,op,paths⟩ := segments_sound ht
  rw [same] at op paths
  refine ⟨by simp [eq],rfl,rfl,rfl,rfl,?_,⟨phase_norm _,?_⟩,?_⟩
  · simpa using none
  · simpa [product,operator,eq,Native.Output.program,Trace.emit,nativeAngle] using op
  · intro fuel i a
    cases fuel with
    | zero => rfl
    | succ fuel =>
      rw [readWalk,walk]
      cases i with
      | zero =>
        simp [eq,Native.Output.program,Trace.emit,paths,Slice.block]
      | succ i => simp [eq,Native.Output.program,readCode,Dynamic.code]

end LLVQM.Target.Projective
