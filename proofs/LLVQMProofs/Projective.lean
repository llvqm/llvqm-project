import LLVQM.Target.Projective
import LLVQMProofs.PhaseRoutes
import LLVQMProofs.Parity

/-! Phase-sensitive and projective contracts. A witness compares the
    complete operators, including embeddings for rectangular interfaces.
    The readout theorem uses the complex density-matrix interpretation. -/
noncomputable section
namespace LLVQM.Target.Projective
open IR IR.FiniteStage Matrix PhaseFamily LLVQM.Dynamic
open LLVQM.OpenQASM.Kingston (Acts call_acts)

variable {R S α β : Type} [CommRing R] [StarRing R] [CommRing S] [StarRing S]

def ExactEq (U V : Matrix α β R) : Prop := U = V

def Rel (u : R) (U V : Matrix α β R) : Prop :=
  star u * u = 1 ∧ U = u • V

theorem exact_iff (U V : Matrix α β R) : ExactEq U V ↔ Rel 1 U V := by
  simp [ExactEq, Rel]

theorem Rel.unit {u : R} {U V : Matrix α β R} (h : Rel u U V) : IsUnit u :=
  ⟨⟨u, star u, (mul_comm ..).trans h.1, h.1⟩, rfl⟩

theorem Rel.restore {u : R} {U V : Matrix α β R} (h : Rel u U V) :
    ExactEq U (u • V) ∧ ExactEq V (star u • U) := by
  refine ⟨h.2, ?_⟩
  rw [ExactEq, h.2, smul_smul, h.1, one_smul]

theorem Rel.transport {u : R} {U V : Matrix α β R} (h : Rel u U V) (f : Morphism R S) :
    Rel (f.map u) (U.map f.map) (V.map f.map) := by
  constructor
  · rw [← f.adjoint, ← map_mul, h.1, map_one]
  · rw [h.2]
    ext i j
    exact map_mul f.map u (V i j)

theorem norm_mul {u v : R} (hu : star u * u = 1) (hv : star v * v = 1) :
    star (u*v) * (u*v) = 1 := by
  rw [star_mul, ← mul_assoc, mul_assoc (star v), hu, mul_one, hv]

theorem Rel.trans {u v : R} {U V W : Matrix α β R} (h : Rel u U V) (k : Rel v V W) :
    Rel (u*v) U W :=
  ⟨norm_mul h.1 k.1, by rw [h.2, k.2, smul_smul]⟩

theorem Rel.density [Fintype β] {u : ℂ} {U V : Matrix α β ℂ} (h : Rel u U V)
    (ρ : Matrix β β ℂ) : U * ρ * Uᴴ = V * ρ * Vᴴ := by
  rw [h.2, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, h.1, one_smul]

theorem Rel.readout [Fintype α] {u : ℂ} {U V : Matrix α α ℂ} (h : Rel u U V)
    (b : α) (event : α → Bool) : weightOf U b event = weightOf V b event := by
  unfold weightOf
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [h.2, Matrix.smul_apply, smul_eq_mul, star_mul, ← mul_assoc, mul_assoc (star (V i b)),
      h.1, mul_one]
  · rfl

variable {n : ℕ}

def action (n : ℕ) (θ : String → ℝ) (ps : List String) (x : Op) : Operator ℂ n :=
  match x.asCall ps with
  | .ok c => IR.Exact.denote (standard θ) n c
  | .error _ => 1

/-- Coherent product in execution order. Fences have identity action here.
    Use only with a separate shape check for the terminal measurements. -/
def matrix (n : ℕ) (θ : String → ℝ) (ps : List String) : List Op → Operator ℂ n
  | [] => 1
  | x :: xs => matrix n θ ps xs * action n θ ps x

theorem matrix_append (θ : String → ℝ) (ps : List String) (xs ys : List Op) :
    matrix n θ ps (xs ++ ys) = matrix n θ ps ys * matrix n θ ps xs := by
  induction xs <;> simp_all [matrix, Matrix.mul_assoc]

theorem matrix_ideal (xs : List Op) :
    matrix n Exact.θ [] xs = Native.ideal n xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [matrix, ih, Native.ideal, action]
    cases x.asCall [] <;> rfl

theorem fence (θ : String → ℝ) (ps : List String) (x : Op)
    (h : x.name = "measure" ∨ x.name = "reset" ∨ x.name = "barrier") :
    action n θ ps x = 1 := by
  rcases x with ⟨g,qs,as,i⟩
  change g = _ ∨ g = _ ∨ g = _ at h
  rcases h with rfl|rfl|rfl <;> rfl

theorem matrix_reads (θ : String → ℝ) (ps : List String) (xs : List Op)
    (reads : xs.all (·.name == "measure") = true) : matrix n θ ps xs = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at reads
    rw [matrix, ih reads.2, fence θ ps x (.inl reads.1), Matrix.one_mul]

def collapse (s : Segments ℂ n) : Operator ℂ n := s.1 * (s.2.map Prod.snd).prod

theorem collapse_fold (θ : String → ℝ) (ps : List String) (xs : List Op) (s : Segments ℂ n) :
    collapse (xs.foldl (segment (standard θ) ps) s) = matrix n θ ps xs * collapse s := by
  induction xs generalizing s with
  | nil => simp [matrix]
  | cons x xs ih =>
    rw [List.foldl_cons, ih, matrix, Matrix.mul_assoc]
    congr 1
    unfold Dynamic.segment
    split
    · rename_i h
      rw [fence θ ps x h]
      simp [collapse]
    · unfold action
      cases x.asCall ps <;> simp [collapse, Matrix.mul_assoc]

def product (n : ℕ) (θ : String → ℝ) (f : Flow) : Operator ℂ n :=
  matrix n θ f.params (f.blocks[0]?.getD ({ops := []} : Block)).ops

theorem optimized (p q : Checked) (passes : List String) (ok : p.optimize passes = .ok q)
    (θ : String → ℝ) : product n θ q.flow = product n θ p.flow := by
  have steps := optimize_preserves_segments p q passes ok (standard θ)
    (standard_supports θ) 0 ((1,[]) : Segments ℂ n)
  have h := congrArg collapse steps
  simp only [collapse_fold] at h
  simpa [product, collapse] using h

def scalar (k : ℕ) := (embed 3 ζ)^k

theorem scalar_norm (k : ℕ) : star (scalar k) * scalar k = 1 := by
  unfold scalar
  rw [star_pow, ← mul_pow, ← t_phase 0, IR.Phase.norm, one_pow]

theorem gates_matrix (θ : String → ℝ) (ps : List String) (n : ℕ) :
    matrix n θ ps (gates n) = scalar n • (1 : Operator ℂ n) := by
  have h := congrArg collapse (gates_step θ ps ((1,[]) : Segments ℂ n) n le_rfl)
  rw [collapse_fold] at h
  simpa [collapse, scalar] using h

theorem eligible_sound {f : Flow} {s : Slice} (ok : eligible f = .ok s) :
    f.blocks = #[s.block] ∧ s.body.all coherent = true ∧
    s.reads.all (·.name == "measure") = true ∧ s.reads ≠ [] ∧
    s.output.any (· >= 0) = true := by
  unfold eligible at ok
  dsimp only at ok
  split at ok
  · cases ok
    assumption
  · contradiction

private theorem fixed_action (n a : ℕ) (θ : String → ℝ) (ps : List String)
    {u : Op} {v : Exact.Small} (ws : u.wires = [a]) (hf : fixed u = true)
    (ok : Exact.readOne u = .ok v) : action n θ ps u = Exact.action n u := by
  have h : ∃ g : Gate, g.parameters = 0 ∧ u.asCall ps = .ok ⟨g,[],[a]⟩ ∧
      Exact.readOne u = Exact.basis g Target.Phase.zero := by
    rcases u with ⟨name,wires,args,slot⟩
    simp only at ws
    subst wires
    simp [fixed] at hf
    rcases hf with ⟨rfl,rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl⟩
    · exact ⟨.id,rfl,rfl,rfl⟩
    · exact ⟨.x,rfl,rfl,rfl⟩
    · exact ⟨.y,rfl,rfl,rfl⟩
    · exact ⟨.z,rfl,rfl,rfl⟩
    · exact ⟨.h,rfl,rfl,rfl⟩
    · exact ⟨.s,rfl,rfl,rfl⟩
    · exact ⟨.sdg,rfl,rfl,rfl⟩
    · exact ⟨.t,rfl,rfl,rfl⟩
    · exact ⟨.tdg,rfl,rfl,rfl⟩
    · exact ⟨.sx,rfl,rfl,rfl⟩
  obtain ⟨g,hg,hc,hr⟩ := h
  have ht (r : ℚ) : IR.Exact.turn (standard θ) (piAngle r) =
      IR.Exact.turn (standard Exact.θ) (piAngle r) := by
    ext i j
    cases i <;> simp [IR.Exact.turn, IR.Exact.phases, IR.Exact.spin, standard, standardPhase, diagonal_apply]
  rw [action, hc, Exact.one_action n a ws ok]
  rw [hr] at ok
  rw [← Exact.basis_eval n a (g:=g) (args:=[]) ok]
  cases g <;> simp only [Gate.parameters, reduceCtorEq] at hg
  all_goals simp only [IR.Exact.denote, IR.Exact.gate, ht]
  all_goals rfl

private theorem fixed_matrix (n a : ℕ) (θ : String → ℝ) (ps : List String)
    {xs : List Op} {v : Exact.Small} (hf : xs.all fixed = true)
    (ok : Exact.evalOne a xs = .ok v) : matrix n θ ps xs = Exact.matrix n xs := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    rw [Exact.evalOne] at ok
    obtain ⟨p,hp,rest⟩ := Exact.bind_ok ok
    obtain ⟨q,hq,_⟩ := Exact.bind_ok rest
    simp only [List.all_cons, Bool.and_eq_true] at hf
    unfold Exact.localOne at hp
    split at hp
    · rename_i ws
      rw [matrix, Exact.matrix, ih hf.2 hq, fixed_action n a θ ps ws hf.1 hp]
    · contradiction

theorem scalar_eval (k : ℕ) : Exact.eval (Exact.phase 0 ((k : ℚ)/4)) = scalar k := by
  rw [Exact.eval_phase, scalar, ← t_phase Exact.θ, ← (standardPhase Exact.θ).nsmul,
    ← Nat.cast_smul_eq_nsmul ℚ]
  have a : (k : ℚ) • (piAngle (1/4) + piAngle (1/4)) = piAngle (k/2) := by
    simp [piAngle, Prod.mk_add_mk]
    ring
  rw [a]
  change Target.Phase.cis _ = IR.Exact.spin (standard Exact.θ) _
  rw [Exact.spin_pi]
  congr 1
  simp [Exact.arg]
  ring

theorem certify_sound (n a : ℕ) (θ : String → ℝ) (ps : List String)
    (xs : List Op) {k : ℕ} (ok : certify n a xs = some k) :
    matrix n θ ps xs = scalar k • (1 : Operator ℂ n) := by
  unfold certify at ok
  split at ok
  case isFalse => contradiction
  rename_i h
  split at ok
  case h_2 => contradiction
  rename_i m hm
  have hfind := List.find?_some ok
  have e := Exact.equal_sound hfind
  rw [fixed_matrix n a θ ps h.2 hm, Exact.one_eval n a xs hm, e, Exact.eval_scale,
    Exact.eval_ident, scalar_eval, Exact.wire_scale ⟨a,h.1⟩, IR.Exact.wire_one]

theorem search_sound (n a : ℕ) (xs : List Op) (width : ℕ) {d k : ℕ}
    (ok : search n a xs width = some (d,k)) : certify n a (xs.take d) = some k := by
  induction width with
  | zero => contradiction
  | succ i ih =>
    rw [search] at ok
    split at ok
    · cases ok
      assumption
    · exact ih ok

private theorem shortenAux_sound (n : ℕ) (θ : String → ℝ) (ps : List String)
    (fuel : ℕ) (xs : List Op) (ok : xs.all coherent = true) :
    (shortenAux n fuel xs).1.all coherent = true ∧
    matrix n θ ps xs = scalar (shortenAux n fuel xs).2 • matrix n θ ps (shortenAux n fuel xs).1 := by
  induction fuel generalizing xs with
  | zero => simp [shortenAux, ok, scalar]
  | succ fuel ih =>
    cases xs with
    | nil => simp [shortenAux, scalar]
    | cons x xs =>
      rw [shortenAux]
      dsimp only
      split
      · rename_i d k h
        have hcert := certify_sound n _ θ ps _ (search_sound _ _ _ _ h)
        have hrest := ih ((x::xs).drop d) (List.all_eq_true.mpr fun y hy =>
          List.all_eq_true.mp ok y (List.mem_of_mem_drop hy))
        refine ⟨hrest.1, ?_⟩
        dsimp only
        conv => lhs; rw [← List.take_append_drop d (x::xs), matrix_append, hcert, hrest.2]
        rw [Matrix.mul_smul, Matrix.mul_one, smul_smul]
        simp only [scalar, pow_add]
      · simp only [List.all_cons, Bool.and_eq_true] at ok
        obtain ⟨h1,h2⟩ := ih xs ok.2
        refine ⟨by simp [ok.1, h1], ?_⟩
        dsimp only
        rw [matrix, matrix, h2, Matrix.smul_mul]

theorem shorten_sound (n : ℕ) (θ : String → ℝ) (ps : List String) (xs : List Op)
    (ok : xs.all coherent = true) (keep : ℕ := 0) :
    (shorten n xs keep).1.all coherent = true ∧
    Rel (scalar (shorten n xs keep).2) (matrix n θ ps xs) (matrix n θ ps (shorten n xs keep).1) := by
  have both : (xs.take keep ++ xs.drop keep).all coherent = true := by simpa using ok
  simp only [List.all_append, Bool.and_eq_true] at both
  obtain ⟨h,r⟩ := shortenAux_sound n θ ps (xs.drop keep).length (xs.drop keep) both.2
  refine ⟨?_, scalar_norm _, ?_⟩
  · simp only [shorten, List.all_append, Bool.and_eq_true]
    exact ⟨both.1,h⟩
  dsimp only [shorten]
  conv => lhs; rw [← List.take_append_drop keep xs, matrix_append, r]
  rw [matrix_append, Matrix.smul_mul]

theorem body_acts (θ : String → ℝ) (ps : List String) (xs : List Op)
    (h : xs.all coherent = true) : Acts θ ps xs (matrix n θ ps xs) := by
  induction xs with
  | nil =>
    intro p
    exact ⟨p, rfl, rfl, by simp [matrix]⟩
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, coherent, bne_iff_ne] at h
    have head : Acts θ ps [x] (action n θ ps x) := by
      unfold action
      cases hc : x.asCall ps with
      | ok c => exact call_acts θ ps x c h.1.1 h.1.2 hc
      | error e =>
        intro p
        simp [Dynamic.code, step, h.1.1, h.1.2, hc]
    exact head.append (ih h.2)

theorem same_paths {u : ℂ} {θ : String → ℝ} {ps : List String} {xs ys : List Op}
    (hx : xs.all coherent = true) (hy : ys.all coherent = true)
    (rel : Rel u (matrix n θ ps xs) (matrix n θ ps ys)) (p : Path n) :
    Dynamic.code θ ps xs [p] = Dynamic.code θ ps ys [p] := by
  have left : Acts θ ps xs (matrix n θ ps ys) := by
    intro a
    obtain ⟨b,h,k,w⟩ := body_acts (n:=n) θ ps xs hx a
    exact ⟨b,h,k,w.trans (rel.density _)⟩
  exact left.same (body_acts θ ps ys hy) p

theorem reduced_shape {p : Checked} {r : Reduction} {keep : ℕ} (ok : reduce p keep = .ok r) :
    eligible p.flow = .ok r.source ∧
    shorten p.flow.qubits r.source.body keep = (r.retained,r.exponent) ∧
    r.reduced.flow = replaceBody p.flow r.source r.retained := by
  unfold reduce at ok
  obtain ⟨s,hs,h⟩ := Exact.bind_ok ok
  obtain ⟨q,hq,e⟩ := Exact.bind_ok h
  cases e
  exact ⟨hs,rfl,(Flow.validate_sound hq).1⟩

theorem reduce_sound {p : Checked} {r : Reduction} {keep : ℕ} (ok : reduce p keep = .ok r)
    (θ : String → ℝ) :
    Rel (scalar r.exponent) (product p.flow.qubits θ p.flow)
      (product p.flow.qubits θ r.reduced.flow) ∧
    ∀ (fuel i : ℕ) (a : Path p.flow.qubits),
      walk p.flow θ fuel i a = walk r.reduced.flow θ fuel i a := by
  obtain ⟨hs,hq,hr⟩ := reduced_shape ok
  obtain ⟨blocks,body,reads,_,_⟩ := eligible_sound hs
  have h := shorten_sound p.flow.qubits θ p.flow.params r.source.body body keep
  rw [hq] at h
  constructor
  · rw [hr]
    simpa [product, blocks, replaceBody, Slice.block, matrix_append, matrix_reads _ _ _ reads]
      using h.2
  · intro fuel i a
    cases fuel with
    | zero => rfl
    | succ fuel =>
      rw [walk, walk, hr]
      cases i with
      | zero =>
        simp [blocks, replaceBody, Slice.block, code_append, same_paths body h.1 h.2 a]
      | succ i => simp [blocks, replaceBody]

/-- Group complete measured paths by any event on the public bits. -/
def readout (event : (ℕ → Bool) → Bool) (paths : List (Path n)) : ℝ :=
  mass (paths.filter fun p => event p.bits)

theorem distribution {p : Checked} {r : Reduction} {keep : ℕ} (ok : reduce p keep = .ok r)
    (θ : String → ℝ) (a : Path p.flow.qubits) (event : (ℕ → Bool) → Bool) :
    readout event (walk p.flow θ 1 0 a) = readout event (walk r.reduced.flow θ 1 0 a) := by
  rw [(reduce_sound ok θ).2]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
/-- Concrete checked instance. Even when the whole body disappears, the
    sign is part of the witness and the output order remains unchanged. -/
theorem four :
    ∃ r, reduce PhaseFamily.after = .ok r ∧ scalar r.exponent = -1 ∧
      r.reduced.flow.blocks = #[{ops := measurements 4, output := [0,1,2,3]}] := by
  let s : Slice := ⟨gates 4,measurements 4,[0,1,2,3]⟩
  let g := replaceBody PhaseFamily.after.flow s []
  let q : Checked := ⟨g,by cbv⟩
  have hs : eligible PhaseFamily.after.flow = .ok s := by cbv
  have hb : shorten PhaseFamily.after.flow.qubits s.body = ([],4) := by cbv
  have hq : g.validate = .ok q := by
    unfold Flow.validate
    split
    · rfl
    · rename_i h
      have hv : g.check = .ok () := q.valid
      rw [hv] at h
      contradiction
  refine ⟨⟨s,[],4,q⟩,?_,?_,rfl⟩
  · simp only [reduce,hs,bind,Except.bind,hb]
    change (g.validate >>= fun x => .ok (Reduction.mk s [] 4 x) : Result Reduction) = _
    rw [hq]
    rfl
  · change (embed 3 ζ)^4 = -1
    rw [← map_pow, fourth, map_neg, map_one]

/-- A sign on just the control-one branch of controlled C₄ cannot be
    removed by any scalar on the entire interface. -/
theorem relative_minus :
    ¬ ∃ u : ℂ, Rel u (diagonal fun b : Bool => if b then scalar 4 else 1) 1 := by
  have sign : scalar 4 = -1 := by rw [scalar, ← map_pow, fourth, map_neg, map_one]
  rintro ⟨u, _, h⟩
  have off := congrArg (fun M => M false false) h
  have on' := congrArg (fun M => M true true) h
  simp [sign] at off on'
  have h' : (-1 : ℂ) = 1 := on'.trans off.symm
  norm_num at h'

end LLVQM.Target.Projective
