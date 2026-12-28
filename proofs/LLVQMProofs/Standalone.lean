import LLVQMProofs.ProjectiveExpand
import LLVQMProofs.ProjectiveRoute
import LLVQMProofs.ProjectiveNative
import LLVQMProofs.Pipeline

/-! Standalone reconstruction. Program refers to the checked target IR,
    before file-specific rounding and independent artifact readback. -/
noncomputable section
namespace LLVQM.Target.Projective
open IR Matrix LLVQM.Dynamic
open Routing.Transport (Frame Matches marks)
variable {n m : ℕ} {p : Checked} {s : Check.Proposal} {o : Output} {keep : ℕ}

theorem rebuilt (ok : rebuild p s keep = .ok o) :
    Check.checkSource p s.bindings = .ok () ∧
    (∃ a, eligible p.flow = .ok a) ∧
    p.optimize s.passes = .ok o.result.optimized ∧
    parseAngle [] o.angle.render = .ok o.angle ∧
    ∃ f r, Phase.family s.device = .ok f ∧
      reduce o.result.optimized keep = .ok r ∧ r.exponent = o.exponent ∧
      OpenQASM.kingston r.reduced s.bindings false = .ok o.result.candidate.expanded ∧
      Routing.route o.result.candidate.expanded s.device s.revision s.placement s.graph s.hints =
        .ok o.result.candidate.routed ∧
      lower (Check.backend s.alternate f s.rules) s.graph o.result.candidate.routed.program s.rules =
        .ok o.result.candidate.native ∧
      Routing.Transport.check p.flow.qubits o.result.candidate.native.ctx.n s.placement
        o.result.candidate.expanded.flow o.result.candidate.routed.program.flow
        o.result.candidate.routed.parts ∧
      Check.project o.result.candidate.native.program s.rules f = .ok o.result.view := by
  unfold rebuild at ok
  obtain ⟨f,hf,h⟩ := Exact.bind_ok ok
  obtain ⟨⟨⟩,source,h⟩ := Exact.bind_ok h
  obtain ⟨a,ha,h⟩ := Exact.bind_ok h
  obtain ⟨q,hq,h⟩ := Exact.bind_ok h
  obtain ⟨r,hr,h⟩ := Exact.bind_ok h
  obtain ⟨e,he,h⟩ := Exact.bind_ok h
  obtain ⟨d,hd,h⟩ := Exact.bind_ok h
  obtain ⟨out,ho,h⟩ := Exact.bind_ok h
  split at h
  case isFalse => contradiction
  rename_i transport
  obtain ⟨v,hv,h⟩ := Exact.bind_ok h
  obtain ⟨z,hz,h⟩ := Exact.bind_ok h
  split at h
  case isFalse => contradiction
  rename_i eq
  subst z
  cases h
  exact ⟨source,⟨a,ha⟩,hq,hz,f,r,hf,hr,rfl,he,hd,ho,transport,hv⟩

theorem rebuild_segments {R : Type} [CommRing R] [StarRing R]
    (ok : rebuild p s keep = .ok o) (d : IR.Scalars R) (law : PassLaws d s.passes)
    (i : ℕ) (state : Segments R p.flow.qubits) :
    (o.result.optimized.flow.blocks[i]?.getD {}).ops.foldl
        (Dynamic.segment d o.result.optimized.flow.params) state =
      (p.flow.blocks[i]?.getD {}).ops.foldl (Dynamic.segment d p.flow.params) state :=
  optimize_using p _ s.passes (rebuilt ok).2.2.1 d law i state

theorem h2_matrix (g : Flow) (xs : H2.Addresses) :
    operator n (H2.graph xs g) = operator n g := by
  have kept (ops : List Op) :
      ((ops.map (H2.operation xs)).filter (fun u => !Phase.fence u)) =
        ops.filter fun u => !Phase.fence u := by
    induction ops with
    | nil => rfl
    | cons u us ih =>
      rw [List.map_cons,List.filter_cons,List.filter_cons,ih]
      by_cases h : u.name = "measure"
      · simp [H2.operation,h,Phase.fence]
      · simp [H2.operation,h]
  simp only [operator,H2.graph,Array.getElem?_map]
  cases g.blocks[0]? with
  | none => rfl
  | some b => simp [H2.region,pulses,kept]

theorem view_sound {r : Check.Output} {rules : ℕ} {f : Phase.Family}
    (ok : Check.project r.candidate.native.program rules f = .ok r.view)
    (aux : r.candidate.native.program.ancilla = none) :
    r.program.placement = r.candidate.native.program.placement ∧
    r.program.ancilla = none ∧
    operator n r.program.flow = operator n r.candidate.native.program.flow ∧
    ∀ (fuel i : ℕ) (path : Path n), Check.executeProgram r fuel i path =
      Native.readWalk f r.candidate.native.program.flow fuel i path := by
  rcases r with ⟨q,c,v⟩
  change Check.project c.native.program rules f = .ok v at ok
  change c.native.program.ancilla = none at aux
  cases f with
  | kingston =>
    obtain ⟨_, _, e⟩ := Exact.bind_ok ok
    cases e
    refine ⟨rfl,aux,rfl,fun fuel i p => ?_⟩
    simp only [Check.executeProgram,Check.Output.program,Native.dataFlow_none aux]
    exact (Native.readWalk_standard (family:=.kingston) (by decide) _ rfl _ _ _).symm
  | forte =>
    obtain ⟨_,_,e⟩ := Exact.bind_ok ok
    cases e
    refine ⟨rfl,aux,rfl,fun fuel i p => ?_⟩
    simp only [Check.executeProgram,Check.Output.program,Native.dataFlow_none aux]
  | h2 =>
    obtain ⟨im,h,e⟩ := Exact.bind_ok ok
    cases e
    have pub := Check.project_sound (p:=c.native.program) (rules:=rules) (v:=.h2 im) (f:=.h2)
      (by simp only [Check.project,h]; rfl)
    simp only [Check.Published] at pub
    have none : im.program.ancilla = none := by rw [pub.1]; exact aux
    refine ⟨?_,none,?_,fun fuel i p => ?_⟩
    · simp only [Check.Output.program,pub.1]
    · simp only [Check.Output.program,pub.1,h2_matrix]
    · have packed := Check.packed_data_walk h fuel i p
      rw [Native.dataFlow_none none,Native.dataFlow_none aux] at packed
      simp only [Check.executeProgram,Check.Output.program,Native.dataFlow_none none]
      exact packed.trans
        (Native.readWalk_standard (family:=.h2) (by decide) _ rfl _ _ _).symm

set_option maxHeartbeats 2000000 in
theorem program_json (o : Output) :
    o.json.getObjVal? "program" = .ok (Lean.toJson o.result.program) ∧
    o.json.getObjVal? "residual" = .ok (Lean.Json.mkObj [
      ("zeta8Exponent",Lean.toJson o.exponent), ("nativeAngle",.str o.angle.render)]) := by
  rcases o with ⟨⟨q,c,v⟩,z⟩
  cases v <;> exact ⟨rfl,rfl⟩

/-- The optimization and expansion stages both preserve the exact
    operator. Only the explicit boundary reduction contributes ζ₈ᵏ. -/
theorem logical {q e : Checked} {r : Reduction}
    (opt : p.optimize s.passes = .ok q) (reduceOk : reduce q keep = .ok r)
    (expanded : OpenQASM.kingston r.reduced s.bindings false = .ok e) :
    ∃ env, environment {params := p.flow.params} s.bindings = .ok env ∧
      Rel (scalar r.exponent)
        (product p.flow.qubits (OpenQASM.Kingston.assignment env) p.flow)
        (product p.flow.qubits Exact.θ e.flow) ∧
      ∀ (fuel i : ℕ) (path : Path p.flow.qubits),
        walk e.flow Exact.θ fuel i path =
          walk p.flow (OpenQASM.Kingston.assignment env) fuel i path := by
  obtain ⟨width,_,_,params,_⟩ := Optimize.successful p q _ opt
  obtain ⟨_,_,hr⟩ := reduced_shape reduceOk
  have w : r.reduced.flow.qubits = p.flow.qubits := by rw [hr]; exact width
  have ps : r.reduced.flow.params = p.flow.params := by rw [hr]; exact params
  obtain ⟨_,_,_,_,env,bound,paths⟩ :=
    OpenQASM.kingston_preserves_walk _ _ _ expanded
  let θ := OpenQASM.Kingston.assignment env
  have matrixEq := expansion expanded env bound Exact.θ
  rw [w] at matrixEq paths
  rw [ps] at bound
  obtain ⟨rel,same⟩ := reduce_sound reduceOk θ
  rw [width] at rel same
  refine ⟨env,bound,?_,?_⟩
  · rw [matrixEq,← optimized p q _ opt]
    exact rel
  · intro fuel i path
    rw [paths, ← same, optimize_preserves_walk p q _ opt]

theorem combine {u v : ℂ} {U V : PhaseFamily.Operator ℂ n} {W X : PhaseFamily.Operator ℂ m}
    {f g : Fin n ↪ Fin m} (logicalEq : Rel u U V)
    (routing : W * Placement.J f = Placement.J g * V) (physicalEq : Rel v W X) :
    Rel (u*v) (Placement.J g * U) (X * Placement.J f) := by
  refine ⟨norm_mul logicalEq.1 physicalEq.1, ?_⟩
  rw [logicalEq.2, Matrix.mul_smul, ← routing,physicalEq.2,Matrix.smul_mul,smul_smul]

theorem matched_readout {xs : List (Path n)} {ys : List (Path m)}
    (h : List.Forall₂ Matches xs ys) (event : (ℕ → Bool) → Bool) :
    readout event xs = readout event ys := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨bits,weight⟩ := Routing.Transport.observes h
    unfold readout mass at *
    simp only [List.filter_cons,bits]
    split <;> simp [weight,ih]

def Output.witness (o : Output) := scalar o.exponent * phase o.angle

theorem rebuild_sound (ok : rebuild p s keep = .ok o) :
    (∃ a, eligible p.flow = .ok a) ∧
    p.optimize s.passes = .ok o.result.optimized ∧
    parseAngle [] o.angle.render = .ok o.angle ∧
    o.result.program.placement = s.placement ∧ o.result.program.ancilla = none ∧
    (∀ t ∈ o.result.candidate.native.traces, ∀ seg ∈ t.segments, seg.extra = []) ∧
    (∃ f, Phase.family s.device = .ok f ∧
      Check.Published o.result.candidate.native.program f o.result.view) ∧
    ∃ env, environment {params := p.flow.params} s.bindings = .ok env ∧
    ∃ entry exit : Fin p.flow.qubits ↪ Fin o.result.candidate.native.ctx.n,
      Frame s.placement entry ∧
      Frame (Routing.decode s.placement (marks o.result.candidate.routed.parts 0)).2 exit ∧
      Rel o.witness
        (Placement.J exit * product p.flow.qubits (OpenQASM.Kingston.assignment env) p.flow)
        (operator o.result.candidate.native.ctx.n o.result.program.flow * Placement.J entry) ∧
      ∀ (fuel i : ℕ) (path : Path p.flow.qubits),
        let intended := walk p.flow (OpenQASM.Kingston.assignment env) fuel i path
        let emitted := Check.executeProgram o.result fuel i (Routing.Transport.embed entry path)
        List.Forall₂ Matches intended emitted ∧
        ∀ event, readout event intended = readout event emitted := by
  obtain ⟨_,scope,opt,angle,f,r,hf,red,power,exp,route,lo,tr,proj⟩ := rebuilt ok
  obtain ⟨size,_,_,pl,aux,extra,rel,exec⟩ := lower_sound lo
  obtain ⟨placement,none,device,run⟩ := view_sound (n:=o.result.candidate.native.ctx.n) proj aux
  have layout : o.result.candidate.routed.program.placement = s.placement := by
    rw [(Routing.successful route).1]
    rfl
  obtain ⟨env,bound,logicalEq,paths⟩ := logical (s:=s) opt red exp
  obtain ⟨entry,exit,start,finish,routeEq⟩ := lift_route tr size Exact.θ
  refine ⟨scope,opt,angle,placement.trans (pl.trans layout),none,extra,
    ⟨f,hf,Check.project_sound proj⟩,env,bound,entry,exit,start,finish,?_,?_⟩
  · rw [device,Output.witness,← power]
    exact combine logicalEq routeEq rel
  · intro fuel i path
    have family : (Check.backend s.alternate f s.rules).family = f := by cases f <;> rfl
    rw [family] at exec
    dsimp only
    rw [run,exec,← paths]
    have matched := Routing.Transport.walk_lift (entry := fun _ => entry)
      (fun j => by rw [single_start tr size j]; exact start) tr Exact.θ fuel i path
    exact ⟨matched, matched_readout matched⟩

end LLVQM.Target.Projective
