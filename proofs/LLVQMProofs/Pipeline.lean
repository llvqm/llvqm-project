import LLVQM.Target.Check
import LLVQMProofs.H2
import LLVQMProofs.Forte
import LLVQMProofs.Optimization
import LLVQMProofs.Transport

/-! Compose optimization, binding, lowering and device projection for
a successful proposal. No minimization or search heuristic is trusted. -/
noncomputable section
namespace LLVQM.Target.Check
open IR LLVQM.Dynamic

def Published (p : Program) : Phase.Family → View → Prop
  | .kingston, .kingston =>
    ∀ (θ : String → ℝ) (fuel i : ℕ) (path : Path p.flow.qubits),
      Routing.executeTree p.flow θ (Routing.specialize p.flow fuel i []) path =
        walk p.flow θ fuel i path
  | .forte, .forte t =>
    Forte.straight p.flow ∧ t.pulses ++ t.measurements = Forte.sequence p.flow ∧
    (t.measurements.map Op.wires).Nodup ∧ (t.measurements.map Op.slot).Nodup ∧
    ∀ bits, t.output.map (Forte.physical bits) =
      (Forte.outputs p.flow).map (Forte.logical bits t.measurements)
  | .h2, .h2 im =>
    im.program = {p with flow := H2.graph im.results p.flow} ∧
    im.major = 2 ∧ im.minor = 0 ∧ im.results = H2.addresses p.flow ∧
    im.results.Nodup ∧ im.program.flow.check = .ok () ∧
    ∀ (θ : String → ℝ) (fuel i : ℕ) (path : Path p.flow.qubits),
      walk im.program.flow θ fuel i (H2.remap im.results path) =
        walk p.flow θ fuel i path
  | _, _ => False

theorem image_eq {p : Program} {im : H2.Image} (ok : H2.pack p = .ok im) :
    im.program = {p with flow := H2.graph im.results p.flow} := by
  unfold H2.pack at ok
  obtain ⟨_,_,h⟩ := Exact.bind_ok ok
  dsimp only at h
  split at h
  case isFalse => contradiction
  obtain ⟨⟨⟩,_,r⟩ := Exact.bind_ok h
  cases r
  rfl

theorem project_sound {p : Program} {f : Phase.Family} {v : View}
    (ok : project p f = .ok v) : Published p f v := by
  cases f with
  | kingston =>
    cases ok
    intro θ fuel i path
    exact Routing.specialize_preserves _ _ _ _ _ _ (by simp [Routing.Agrees])
  | forte =>
    obtain ⟨t,h,r⟩ := Exact.bind_ok ok
    cases r
    obtain ⟨a,b,_,_,c,d,e⟩ := Forte.terminal_sound h
    exact ⟨a,b,c,d,e⟩
  | h2 =>
    obtain ⟨im,h,r⟩ := Exact.bind_ok ok
    cases r
    obtain ⟨a,b,c,d,e,_,_,z⟩ := H2.pack_sound h
    exact ⟨image_eq h,a,b,c,d,e,z⟩

/-- The certificate ties the published view, phase condition, emitted
operator products and decoded execution to one concrete reconstruction. -/
theorem rebuild_sound {p : Checked} {s : Proposal} {r : Output}
    (ok : rebuild p s = .ok r) :
    ∃ f, Phase.family s.device = .ok f ∧
    p.optimize s.passes = .ok r.optimized ∧
    r.candidate.native.source = r.candidate.routed.program ∧
    r.candidate.native.program.placement = s.placement ∧
    Native.Covered r.candidate.native ∧
    Published r.candidate.native.program f r.view ∧
    r.program.placement = s.placement ∧
    r.program.ancilla = r.candidate.native.program.ancilla ∧
    (∀ wire, r.program.ancilla = some wire →
      Native.Necessary (backend s.alternate f) r.candidate.routed.program s.graph.capacity
        s.initialZero wire) ∧
    (∀ fuel i (path : Path r.candidate.native.ctx.n),
      Native.execute r.candidate.native fuel i path =
        walk {r.candidate.routed.program.flow with params := []} Exact.θ fuel i path) ∧
    Routing.recover r.candidate.routed = r.candidate.expanded.flow ∧
    (∀ (d : IR.Scalars ℂ) (_ : IR.HadamardLaw d.h) (i : ℕ) (state : Segments ℂ p.flow.qubits),
      (r.optimized.flow.blocks[i]?.getD {}).ops.foldl (segment d r.optimized.flow.params) state =
        (p.flow.blocks[i]?.getD {}).ops.foldl (segment d p.flow.params) state) ∧
    ∃ env, environment {params := p.flow.params} s.bindings = .ok env ∧
      (∀ (fuel i : ℕ) (path : Path p.flow.qubits),
        walk (Routing.recover r.candidate.routed) Exact.θ fuel i path =
        walk p.flow (OpenQASM.Kingston.assignment env) fuel i path) ∧
      ∃ entry : Fin p.flow.qubits ↪ Fin r.candidate.native.ctx.n,
        Routing.Transport.Frame s.placement entry ∧
        ∀ (fuel i : ℕ) (path : Path p.flow.qubits),
          List.Forall₂ Routing.Transport.Matches
            (walk p.flow (OpenQASM.Kingston.assignment env) fuel i path)
            (Native.execute r.candidate.native fuel i (Routing.Transport.embed entry path)) := by
  unfold rebuild at ok
  obtain ⟨f,hf,h⟩ := Exact.bind_ok ok
  obtain ⟨q,hq,h⟩ := Exact.bind_ok h
  obtain ⟨c,hc,h⟩ := Exact.bind_ok h
  split at h
  case isFalse => contradiction
  rename_i transport
  obtain ⟨v,hv,rfl'⟩ := Exact.bind_ok h
  cases rfl'
  obtain ⟨src,pl,covered,aux,native,recover,env,henv,paths⟩ := Native.compile_sound hc
  obtain ⟨width,_,_,params,_⟩ := Optimize.successful p q s.passes hq
  rw [width] at paths
  rw [params] at henv
  have shape : (Output.mk q c v).program.placement = s.placement ∧
      (Output.mk q c v).program.ancilla = c.native.program.ancilla := by
    have published := project_sound hv
    cases f <;> cases v <;> simp only [Published] at published
    · exact ⟨pl,rfl⟩
    · exact ⟨pl,rfl⟩
    · simp only [Output.program,published.1,pl,and_self]
  have same (fuel i : ℕ) (path : Path p.flow.qubits) :
      walk (Routing.recover c.routed) Exact.θ fuel i path =
        walk p.flow (OpenQASM.Kingston.assignment env) fuel i path :=
    (paths fuel i path).trans (optimize_preserves_walk p q s.passes hq _ _ _ path)
  refine ⟨f,hf,hq,src,pl,covered,project_sound hv,shape.1,shape.2,?_,native,recover,?_,env,henv,same,?_⟩
  · intro wire hwire
    exact aux wire (shape.2.symm.trans hwire)
  · exact fun d law i state => optimize_preserves_segments p q s.passes hq d law i state
  · have props := transport
    simp only [Routing.Transport.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at props
    obtain ⟨⟨⟨width,unique,_⟩,bound⟩,_⟩ := props
    obtain ⟨entry,frame⟩ := Routing.Transport.initial width unique bound
    refine ⟨entry,frame,?_⟩
    intro fuel i path
    dsimp only
    rw [native,← same,recover]
    exact Routing.Transport.walk_lift frame transport _ _ _ _

end LLVQM.Target.Check
