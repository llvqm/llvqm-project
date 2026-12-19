import LLVQMProofs.Native

/-! Execute the published operations directly. In the presence of a clean
phase carrier this is the induced density-matrix action on the data. The
separate exact operator witness in Sound includes the carrier and proves
restoration at every boundary. -/
noncomputable section
namespace LLVQM.Target.Native
open IR IR.Exact.Kingston Matrix Quantum LLVQM.Dynamic
open scoped ComplexOrder

variable {n : ℕ} {c : Context}

/-- Read the data operations by physical address only, without consulting
the internal segments or their recorded input operations. -/
def dataBlock (aux : Option ℕ) (b : Block) : Block :=
  {b with ops := b.ops.filter (onRegister aux)}

def dataFlow (p : Target.Program) : Flow :=
  {p.flow with blocks := p.flow.blocks.map (dataBlock p.ancilla)}

theorem dataFlow_none {p : Target.Program} (h : p.ancilla = none) :
    dataFlow p = p.flow := by
  have keep : dataBlock none = id := by
    funext b
    have h' : b.ops.filter (onRegister none) = b.ops := List.filter_eq_self.mpr fun _ _ => rfl
    simp [dataBlock, h']
  simp [dataFlow, h, keep]

def evolve (U : Reg n) (p : Path n) : Path n :=
  ⟨⟨U * p.state.matrix * Uᴴ, p.state.positive.mul_mul_conjTranspose_same _⟩, p.bits⟩

private theorem evolve_mul (U V : Reg n) (p : Path n) :
    evolve U (evolve V p) = evolve (U * V) p := by
  simp [evolve, Matrix.mul_assoc]

private theorem evolve_cis (a : ℝ) (U : Reg n) (p : Path n) :
    evolve (Phase.cis a • U) p = evolve U p := by
  have norm : star (Phase.cis a) * Phase.cis a = 1 := by
    have conj : star (Phase.cis a) = Phase.cis (-a) := by
      unfold Phase.cis
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]
    rw [conj, ← Phase.cis_add, neg_add_cancel, Phase.cis_zero]
  simp only [evolve, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, norm, one_smul]

/-- Only Forte needs a native gate vocabulary beyond Flow. Measurement,
reset and barriers have the same interpretation on every device. -/
def readStep (family : Phase.Family) (u : Op) (p : Path n) : List (Path n) :=
  if family = .forte ∧ Phase.fence u = false then [evolve (Exact.action n u) p]
  else step Exact.θ [] u p

def readCode (family : Phase.Family) (ops : List Op) (paths : List (Path n)) :=
  ops.foldl (fun ps u => ps.flatMap (readStep family u)) paths

def readWalk (family : Phase.Family) (g : Flow) : ℕ → ℕ → Path n → List (Path n)
  | 0, _, p => [finish [] p]
  | fuel+1, i, p =>
    let b := g.blocks[i]?.getD {}
    (readCode family b.ops [p]).flatMap fun r =>
      if b.test = -1 then [finish b.output r]
      else readWalk family g fuel (if b.test = -2 ∨ r.bits b.test.toNat then b.one else b.zero) r

theorem readWalk_standard {family : Phase.Family} (regular : family ≠ .forte)
    (g : Flow) (closed : g.params = []) (fuel i : ℕ) (p : Path n) :
    readWalk family g fuel i p = walk g Exact.θ fuel i p := by
  induction fuel generalizing i p with
  | zero => rfl
  | succ fuel ih =>
    rw [readWalk, walk]
    have same (u : Op) : readStep (n := n) family u = step Exact.θ [] u := by
      funext x
      simp [readStep, regular]
    simp only [closed, readCode, Dynamic.code, same, ih]

private theorem same_wires {u : Op} {call : Call} (ok : u.asCall [] = .ok call) :
    call.wires = u.wires := by
  unfold Op.asCall at ok
  split at ok
  case h_2 => contradiction
  split at ok
  · obtain ⟨_,_,h⟩ := Exact.bind_ok ok
    cases h
    rfl
  · contradiction

private theorem present {α : Type} {x : Result α} (ok : x.toOption.isSome = true) :
    ∃ a, x = .ok a := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl⟩

private theorem standard_action (n : ℕ) (u : Op) (h : standardPulse u = true) :
    ∃ call, u.asCall [] = .ok call ∧ Exact.action n u = IR.Exact.denote (standard Exact.θ) n call := by
  simp only [standardPulse, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨gpi,gpi2⟩,zz⟩,ok⟩ := h
  split at ok
  · rename_i a wires
    obtain ⟨v,hv⟩ := present ok
    rw [Exact.one_action n a wires hv]
    rw [Exact.readOne, ite_eq_right gpi, ite_eq_right gpi2] at hv
    obtain ⟨call,hc,hb⟩ := Exact.bind_ok hv
    refine ⟨call,hc,?_⟩
    rw [IR.Exact.denote, same_wires hc, wires, Exact.basis_eval n a hb]
  · rename_i a b wires
    obtain ⟨v,hv⟩ := present ok
    rw [Exact.two_action n a b wires hv]
    rw [Exact.readTwo, ite_eq_right zz] at hv
    obtain ⟨call,hc,hb⟩ := Exact.bind_ok hv
    refine ⟨call,hc,?_⟩
    rw [IR.Exact.denote, same_wires hc, wires, Exact.duo_eval n a b _ hb]
  · contradiction

private theorem pulse_step {family : Phase.Family} {u : Op}
    (ok : Phase.fence u = false ∧ (family = .forte ∨ standardPulse u = true)) (p : Path n) :
    readStep family u p = [evolve (Exact.action n u) p] := by
  unfold readStep
  split
  · rfl
  rename_i h
  obtain ⟨call,hc,eq⟩ := standard_action n u (ok.2.resolve_left fun f => h ⟨f,ok.1⟩)
  have clean := ok.1
  simp [Phase.fence] at clean
  obtain ⟨⟨⟨M,_⟩,bits⟩,out,hb,hM⟩ :=
    OpenQASM.Kingston.call_acts (n := n) Exact.θ [] u call clean.1 clean.2.1 hc p
  change bits = p.bits at hb
  change M = _ at hM
  subst bits M
  simpa [Dynamic.code,evolve,eq] using out

private theorem pulse_code {family : Phase.Family} (ops : List Op)
    (ok : ∀ u ∈ ops, Phase.fence u = false ∧ (family = .forte ∨ standardPulse u = true))
    (ps : List (Path n)) :
    readCode family ops ps = ps.map (evolve (Exact.matrix n ops)) := by
  induction ops generalizing ps with
  | nil =>
    have eq : evolve (1 : Reg n) = id := by funext p; simp [evolve]
    simp [readCode, Exact.matrix, eq]
  | cons u us ih =>
    obtain ⟨hu,tail⟩ := List.forall_mem_cons.mp ok
    change readCode family us (ps.flatMap (readStep family u)) = _
    rw [ih tail, funext (pulse_step hu)]
    rw [← List.map_eq_flatMap]
    simp [List.map_map, Function.comp_def, evolve_mul, Exact.matrix]

private theorem segment_code (s : Segment) (sound : Sound c s)
    (ok : readable c s = true) (ps : List (Path c.n)) :
    readCode c.backend.family (s.emit.filter (onRegister c.aux)) ps = ps.flatMap (advance c s) := by
  unfold readable at ok
  dsimp only at ok
  unfold Sound at sound
  cases hg : s.group with
  | event op =>
    rw [hg] at ok sound
    obtain ⟨fence,emit⟩ := sound
    have keep := of_decide_eq_true ok
    have same : advance c s = step Exact.θ [] op := by
      funext p
      simp [advance, hg, emit, Dynamic.code]
    have one : readStep c.backend.family (n := c.n) op = step Exact.θ [] op := by
      funext p
      simp [readStep, fence]
    rw [keep, emit, same]
    simp [readCode, one]
  | run xs =>
    rw [hg] at ok sound
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      decide_eq_true_eq] at ok
    rw [pulse_code _ ok.2]
    have each (p : Path c.n) :
        advance c s p = [evolve (Exact.matrix c.n (s.emit.filter (onRegister c.aux))) p] := by
      unfold advance
      rw [hg]
      change [evolve (projected c s) p] = _
      cases aux : c.aux with
      | none =>
        have keep : s.emit.filter (onRegister none) = s.emit :=
          List.filter_eq_self.mpr (fun _ _ => rfl)
        rw [keep, projected, aux]
      | some q =>
        have kept := ok.1
        rw [aux] at kept
        rw [kept.resolve_left (by simp), sound.1, sound.2.2.2, evolve_cis]
    rw [funext each, ← List.map_eq_flatMap]

private theorem block_code (t : Trace)
    (ok : ∀ s ∈ t.segments, Sound c s ∧ readable c s)
    (ps : List (Path c.n)) :
    readCode c.backend.family (dataBlock c.aux t.emit).ops ps = stream c t.segments ps := by
  simp only [dataBlock, Trace.emit, List.filter_flatMap]
  generalize t.segments = ss at ok ⊢
  induction ss generalizing ps with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨⟨hs,hr⟩,rest⟩ := List.forall_mem_cons.mp ok
    rw [List.flatMap_cons, readCode, List.foldl_append]
    exact (congrArg (readCode c.backend.family (ss.flatMap fun s =>
      s.emit.filter (onRegister c.aux))) (segment_code s hs hr ps)).trans (ih _ rest)

/-- Both the block contents and the control fields come from the actual
program. Only the proof uses the trace to factor them into coherent runs. -/
theorem emitted_walk {o : Output} (ok : Covered o) (fuel i : ℕ) (p : Path o.ctx.n) :
    readWalk o.ctx.backend.family (dataFlow o.program) fuel i p = execute o fuel i p := by
  induction fuel generalizing i p with
  | zero => rfl
  | succ fuel ih =>
    have get : (dataFlow o.program).blocks[i]?.getD {} =
        dataBlock o.ctx.aux (atBlock o i).emit := by
      simp only [dataFlow, ok.1, Array.getElem?_map, atBlock]
      change (((o.traces.map Trace.emit)[i]?).map (dataBlock o.ctx.aux)).getD {} = _
      rw [Array.getElem?_map]
      cases o.traces[i]? <;> rfl
    rw [readWalk, execute]
    rw [get]
    simp only [block_code _ (ok.2 i).2, ih]
    rfl

end LLVQM.Target.Native
