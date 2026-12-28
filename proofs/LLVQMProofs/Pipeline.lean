import LLVQM.Target.Check
import LLVQMProofs.H2
import LLVQMProofs.Emission
import LLVQMProofs.Forte
import LLVQMProofs.Optimization
import LLVQMProofs.Naturality
import LLVQMProofs.Transport

/-! Compose optimization, binding, lowering and device projection for
a successful proposal. No minimization or search heuristic is trusted. -/
noncomputable section
namespace LLVQM.Target.Check
open IR LLVQM.Dynamic

def Published (p : Program) : Phase.Family → View → Prop
  | .kingston, .kingston =>
    ∃ rules ns, Routing.structuredFlow p.flow rules = .ok ns ∧
      ∀ (θ : String → ℝ) (fuel : ℕ) (path : Path p.flow.qubits),
        Routing.executeNodes p.flow ns θ fuel (ns.size-1) path =
          walk p.flow θ fuel (p.flow.blocks.size-1) path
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

theorem project_sound {p : Program} {rules : Nat} {f : Phase.Family} {v : View}
    (ok : project p rules f = .ok v) : Published p f v := by
  cases f with
  | kingston =>
    obtain ⟨ns, h, e⟩ := Exact.bind_ok ok
    cases e
    exact ⟨rules, ns, h, Routing.structured_preserves h⟩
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

/-- H2 reindexes results, but preserves the physical addresses used to
identify the clean carrier. Projecting onto the data commutes with packing. -/
private theorem data_graph (p : Program) (xs : H2.Addresses) :
    Native.dataFlow {p with flow := H2.graph xs p.flow} =
    H2.graph xs (Native.dataFlow p) := by
  have same : Native.onRegister p.ancilla ∘ H2.operation xs = Native.onRegister p.ancilla := by
    funext u
    unfold Function.comp H2.operation
    split <;> rfl
  have commute : Native.dataBlock p.ancilla ∘ H2.region xs =
      H2.region xs ∘ Native.dataBlock p.ancilla := by
    funext b
    simp only [Function.comp_apply, Native.dataBlock, H2.region, List.filter_map, same]
  simp only [Native.dataFlow, H2.graph, Array.map_map, commute]

theorem packed_data_walk {p : Program} {im : H2.Image} (ok : H2.pack p = .ok im)
    {n : ℕ} (fuel i : ℕ) (path : Path n) :
    walk (Native.dataFlow im.program) Exact.θ fuel i (H2.remap im.results path) =
      walk (Native.dataFlow p) Exact.θ fuel i path := by
  rw [image_eq ok, data_graph]
  unfold H2.pack at ok
  obtain ⟨_,_,h⟩ := Exact.bind_ok ok
  dsimp only at h
  split at h
  case isFalse => contradiction
  rename_i valid
  obtain ⟨⟨⟩,_,r⟩ := Exact.bind_ok h
  cases r
  apply H2.walk_sound _ valid.1
  apply Array.all_eq_true.mpr
  intro j hj
  have hi : j < p.flow.blocks.size := by simpa [Native.dataFlow] using hj
  have before := Array.all_eq_true.mp valid.2 j hi
  simp [Native.dataFlow, Native.dataBlock, H2.covered, List.all_eq_true] at before ⊢
  exact ⟨⟨fun u mem => Or.inr (before.1.1 u mem), before.1.2⟩, before.2⟩

/-- Read only the published operations and result-address image. Kingston
and H2 use the standard Flow walk. Forte uses the physical pulse matrices. -/
def executeProgram (r : Output) {n : ℕ} (fuel i : ℕ) (path : Path n) : List (Path n) :=
  let g := Native.dataFlow r.program
  match r.view with
  | .kingston => walk g Exact.θ fuel i path
  | .forte _ => Native.readWalk .forte g fuel i path
  | .h2 im => walk g Exact.θ fuel i (H2.remap im.results path)

def emittedBlocks (o : Native.Output) (v : View) : Array Block :=
  let blocks := o.traces.map fun t =>
    {t.input with ops := t.segments.flatMap fun s => s.data.ops ++ s.extra}
  match v with
  | .h2 im => blocks.map (H2.region im.results)
  | _ => blocks

set_option maxHeartbeats 1000000 in
theorem program_json (r : Output) :
    r.json.getObjVal? "program" = .ok (Lean.toJson r.program) := by
  rcases r with ⟨q,c,v⟩
  cases v <;> rfl

theorem program_sound {c : Native.Candidate} {v : View} {rules : Nat} {f : Phase.Family} (q : Checked)
    (ok : project c.native.program rules f = .ok v) (same : c.native.ctx.backend.family = f)
    (covered : Native.Covered c.native) :
    let r := Output.mk q c v
    r.program.flow.blocks = emittedBlocks c.native v ∧
    ∀ (fuel i : ℕ) (path : Path c.native.ctx.n),
      executeProgram r fuel i path = Native.execute c.native fuel i path := by
  have emitted := Native.emitted_walk covered
  rw [same] at emitted
  dsimp only
  cases f with
  | kingston =>
    obtain ⟨_, _, e⟩ := Exact.bind_ok ok
    cases e
    refine ⟨rfl, fun fuel i path => ?_⟩
    exact (Native.readWalk_standard (family := .kingston) (by decide)
      (Native.dataFlow c.native.program) rfl fuel i path).symm.trans (emitted _ _ _)
  | forte =>
    obtain ⟨_,_,h⟩ := Exact.bind_ok ok
    cases h
    exact ⟨rfl,emitted⟩
  | h2 =>
    obtain ⟨im,h,r⟩ := Exact.bind_ok ok
    cases r
    constructor
    · simp only [Output.program, image_eq h, H2.graph]
      rfl
    · intro fuel i path
      exact (packed_data_walk h fuel i path).trans
        ((Native.readWalk_standard (family := .h2) (by decide)
          (Native.dataFlow c.native.program) rfl fuel i path).symm.trans (emitted _ _ _))

theorem rebuilt {p : Checked} {s : Proposal} {r : Output} (ok : rebuild p s = .ok r) :
    checkSource p s.bindings = .ok () ∧ p.optimize s.passes = .ok r.optimized := by
  unfold rebuild at ok
  obtain ⟨_,_,h⟩ := Exact.bind_ok ok
  obtain ⟨⟨⟩,checked,h⟩ := Exact.bind_ok h
  obtain ⟨_,pass,h⟩ := Exact.bind_ok h
  obtain ⟨_,_,h⟩ := Exact.bind_ok h
  split at h
  case isFalse => contradiction
  obtain ⟨_,_,rfl'⟩ := Exact.bind_ok h
  cases rfl'
  exact ⟨checked,pass⟩

/-- The algebraic clause refers to the actual result and requires no
    physical interpretation of the coefficient ring. -/
theorem rebuild_segments {R : Type} [CommRing R] [StarRing R]
    {p : Checked} {s : Proposal} {r : Output} (ok : rebuild p s = .ok r)
    (d : IR.Scalars R) (law : PassLaws d s.passes) (i : ℕ) (state : Segments R p.flow.qubits) :
    (r.optimized.flow.blocks[i]?.getD {}).ops.foldl (segment d r.optimized.flow.params) state =
      (p.flow.blocks[i]?.getD {}).ops.foldl (segment d p.flow.params) state :=
  optimize_using p r.optimized s.passes (rebuilt ok).2 d law i state

theorem rebuild_finite {R S : Type} [CommRing R] [StarRing R] [CommRing S] [StarRing S]
    {k : ℕ} {p : Checked} {s t : Proposal} {r u : Output} (ok : rebuild p s = .ok r)
    (other : rebuild p t = .ok u) (θ : String → ℝ) (g : Gates (FiniteStage.A k) p.flow.qubits)
    (src : Covered θ g p) (left : Covered θ g r.optimized) (right : Covered θ g u.optimized)
    (m : FiniteStage.Model k R) (f : FiniteStage.Morphism R S) :
    (D (realize m g) r.optimized).map f.map = D (realize (f.comp m) g) p ∧
    D (realize (f.comp m) g) p = D (realize (f.comp m) g) u.optimized :=
  finite_natural p _ _ _ _ (rebuilt ok).2 (rebuilt other).2 θ g src left right m f

/-- The certificate ties the published view, phase condition, emitted
operator products and decoded execution to one concrete reconstruction. -/
theorem rebuild_sound {p : Checked} {s : Proposal} {r : Output}
    (ok : rebuild p s = .ok r) :
    ∃ f, Phase.family s.device = .ok f ∧
    p.optimize s.passes = .ok r.optimized ∧
    r.candidate.native.source = r.candidate.routed.program ∧
    r.candidate.native.program.placement = s.placement ∧
    Native.Covered r.candidate.native ∧
    r.json.getObjVal? "program" = .ok (Lean.toJson r.program) ∧
    r.program.flow.blocks = emittedBlocks r.candidate.native r.view ∧
    (∀ (fuel i : ℕ) (path : Path r.candidate.native.ctx.n),
      executeProgram r fuel i path = Native.execute r.candidate.native fuel i path) ∧
    Published r.candidate.native.program f r.view ∧
    r.program.placement = s.placement ∧
    r.program.ancilla = r.candidate.native.program.ancilla ∧
    (∀ wire, r.program.ancilla = some wire →
      Native.Authorized (backend s.alternate f s.rules) r.candidate.routed.program s.graph.capacity
        s.initialZero s.phaseSpare s.rules wire) ∧
    (∀ fuel i (path : Path r.candidate.native.ctx.n),
      Native.execute r.candidate.native fuel i path =
        walk {r.candidate.routed.program.flow with params := []} Exact.θ fuel i path) ∧
    Routing.recover r.candidate.routed = r.candidate.expanded.flow ∧
    (∀ (d : IR.Scalars ℂ) (_ : PassLaws d s.passes) (i : ℕ) (state : Segments ℂ p.flow.qubits),
      (r.optimized.flow.blocks[i]?.getD {}).ops.foldl (segment d r.optimized.flow.params) state =
        (p.flow.blocks[i]?.getD {}).ops.foldl (segment d p.flow.params) state) ∧
    ∃ env, environment {params := p.flow.params} s.bindings = .ok env ∧
      (∀ (fuel i : ℕ) (path : Path p.flow.qubits),
        walk (Routing.recover r.candidate.routed) Exact.θ fuel i path =
        walk p.flow (OpenQASM.Kingston.assignment env) fuel i path) ∧
      ∃ entry : ℕ → (Fin p.flow.qubits ↪ Fin r.candidate.native.ctx.n),
        Routing.Transport.Frame s.placement (entry (p.flow.blocks.size-1)) ∧
        ∀ (fuel i : ℕ) (path : Path p.flow.qubits),
          List.Forall₂ Routing.Transport.Matches
            (walk p.flow (OpenQASM.Kingston.assignment env) fuel i path)
            (executeProgram r fuel i (Routing.Transport.embed (entry i) path)) := by
  have alg := rebuild_segments (R:=ℂ) ok
  unfold rebuild at ok
  obtain ⟨f,hf,h⟩ := Exact.bind_ok ok
  obtain ⟨⟨⟩,_,h⟩ := Exact.bind_ok h
  obtain ⟨q,hq,h⟩ := Exact.bind_ok h
  obtain ⟨c,hc,h⟩ := Exact.bind_ok h
  split at h
  case isFalse => contradiction
  rename_i transport
  obtain ⟨v,hv,rfl'⟩ := Exact.bind_ok h
  cases rfl'
  obtain ⟨src,backend_eq,pl,covered,aux,native,recover,count,env,henv,paths⟩ := Native.compile_sound hc
  obtain ⟨width,_,sizes,params,_⟩ := Optimize.successful p q s.passes hq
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
  have device : c.native.ctx.backend.family = f := by rw [backend_eq]; cases f <;> rfl
  obtain ⟨blocks,program⟩ := program_sound (c := c) q hv device covered
  refine ⟨f,hf,hq,src,pl,covered,program_json _,blocks,program,project_sound hv,shape.1,shape.2,
    ?_,native,recover,?_,env,henv,same,?_⟩
  · intro wire hwire
    exact aux wire (shape.2.symm.trans hwire)
  · exact alg
  · obtain ⟨first,entry,frame⟩ := Routing.Transport.layouts transport
    have size : c.expanded.flow.blocks.size = p.flow.blocks.size := count.trans sizes
    refine ⟨entry,by rw [← size]; exact first ▸ frame _,?_⟩
    intro fuel i path
    dsimp only
    rw [program,native,← same,recover]
    exact Routing.Transport.walk_lift frame transport _ _ _ _

end LLVQM.Target.Check
