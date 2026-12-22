import LLVQM.Target.Native
import LLVQMProofs.Parity
import LLVQMProofs.Kingston.Flow
import LLVQMProofs.Routing

/-! A certificate covers the realized phase *before* converting a unitary
to a channel. A barrier, measurement or reset must be preserved verbatim. -/
noncomputable section
namespace LLVQM.Target.Native
open IR IR.Exact.Kingston Matrix Quantum
open Phase (cis)

variable {n : ℕ} {b : Backend} {c : Context}

theorem raw_sound {xs : List Op} {d : Data} (ok : raw b n xs = .ok d) :
    ideal n xs = cis (Exact.value d.amount) • Exact.matrix n d.ops ∧
    OpenQASM.Kingston.Acts Exact.θ [] xs (ideal n xs) := by
  induction xs generalizing d with
  | nil =>
    cases ok
    constructor
    · simp [ideal, Exact.matrix, Exact.value, Phase.zero, Angle.closed, normalize_eval]
    · intro p
      exact ⟨p,rfl,rfl,by simp [ideal]⟩
  | cons u us ih =>
    rw [raw] at ok
    split at ok
    · contradiction
    rename_i clean
    obtain ⟨ops,_,h⟩ := Exact.bind_ok ok
    obtain ⟨offset,_,h⟩ := Exact.bind_ok h
    obtain ⟨⟨⟩,hv,h⟩ := Exact.bind_ok h
    obtain ⟨rest,hs,r⟩ := Exact.bind_ok h
    cases r
    obtain ⟨call,hc,eq⟩ := Exact.verify_sound hv
    obtain ⟨tail,acts⟩ := ih hs
    constructor
    · rw [ideal,hc]
      dsimp only
      rw [tail,eq,Exact.matrix_append, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      unfold Exact.value
      rw [IR.normalize_addAngle, map_add, Phase.cis_add, mul_comm]
    · have hm : u.name ≠ "measure" := by intro e; simp [Phase.fence,e] at clean
      have hr : u.name ≠ "reset" := by intro e; simp [Phase.fence,e] at clean
      rw [ideal, hc]
      exact (OpenQASM.Kingston.call_acts _ _ _ _ hm hr hc).append acts

theorem scalar_sound {q : ℕ} {a : Angle} {ops : List Op}
    (ok : scalar b n q a = .ok ops) :
    Exact.matrix n ops = cis (Exact.value a) • (1 : Reg n) := by
  unfold scalar at ok
  split at ok
  · rename_i hq
    obtain ⟨xs,_,h⟩ := Exact.bind_ok ok
    obtain ⟨v,hv,h⟩ := Exact.bind_ok h
    split at h
    · rename_i test
      cases h
      rw [Exact.one_eval n q _ hv, ← Exact.equal_sound test, Exact.eval_scale,
        Exact.eval_wave, Exact.eval_ident]
      simpa only [IR.Exact.wire_one] using
        Exact.wire_scale (n:=n) ⟨q,hq⟩ (cis (Exact.value a)) 1
    · contradiction
  · contradiction

theorem onData_sound {a : Angle} {ops : List Op} (ok : onData c a = .ok ops) :
    Exact.matrix c.n ops = cis (Exact.value a) • (1 : Reg c.n) := by
  unfold onData at ok
  dsimp only at ok
  split at ok
  · rename_i h
    cases ok
    exact scalar_sound h
  · obtain ⟨xs,hx,h⟩ := Exact.bind_ok ok
    obtain ⟨d,hd,h⟩ := Exact.bind_ok h
    obtain ⟨tail,ht,r⟩ := Exact.bind_ok h
    cases r
    rw [Exact.matrix_append,scalar_sound ht,Matrix.smul_mul,Matrix.one_mul,
        ← (raw_sound hd).1,Parity.synthesize_sound hx]

/-- Both correction strategies implement the same operator, including its
scalar, on every input. The decoded spare pulses also return the wire to zero.
No assumption about which candidate wins the cost comparison is needed. -/
theorem corrections_agree {a : Angle} {q : ℕ} {ops extra : List Op}
    (data : onData c a = .ok ops) (spare : Phase.correction c.backend.family q a = .ok extra)
    (U : Reg c.n) :
    ∃ ps, extra.mapM (Phase.readPulse q) = .ok ps ∧
      Phase.paired U (Phase.product Exact.θ ps) * Phase.J (Basis c.n) =
        Phase.J (Basis c.n) * (Exact.matrix c.n ops * U) := by
  refine ⟨_, Phase.read_correction spare, ?_⟩
  rw [onData_sound data, Matrix.smul_mul, Matrix.one_mul]
  exact Phase.correct c.backend.family Exact.θ a U

/-- The physical matrix for a coherent run on the initialized subspace.
The auxiliary product is decoded from the emitted operations at its actual
address. No auxiliary action is assumed when there is no extra wire. -/
def projected (c : Context) (s : Segment) : Reg c.n :=
  match c.aux with
  | none => Exact.matrix c.n s.emit
  | some q =>
    let ps := (s.extra.mapM (Phase.readPulse q)).toOption.getD []
    let V := Phase.paired (Exact.matrix c.n s.data.ops) (Phase.product Exact.θ ps)
    (Phase.J (Basis c.n))ᴴ * (V * Phase.J (Basis c.n))

def ReturnsZero (c : Context) (s : Segment) (U : Reg c.n) : Prop :=
  ∀ q, c.aux = some q → ∃ ps, s.extra.mapM (Phase.readPulse q) = .ok ps ∧
    Phase.paired (Exact.matrix c.n s.data.ops) (Phase.product Exact.θ ps) *
      Phase.J (Basis c.n) = Phase.J (Basis c.n) * U

def Sound (c : Context) (s : Segment) : Prop :=
  match s.group with
  | .event op => Phase.fence op ∧ s.emit = [op]
  | .run xs =>
    projected c s = ideal c.n xs ∧ ReturnsZero c s (ideal c.n xs) ∧
    OpenQASM.Kingston.Acts Exact.θ [] xs (projected c s) ∧
    ideal c.n xs = cis (Exact.value s.data.amount) • Exact.matrix c.n s.data.ops

theorem lower_sound {g : Group} {s : Segment} (ok : lower c g = .ok s) :
    Sound c s := by
  cases g with
  | event op =>
    rw [lower] at ok
    split at ok
    · rename_i h
      cases ok
      exact ⟨h,rfl⟩
    · contradiction
  | run xs =>
    rw [lower] at ok
    obtain ⟨d,hd,h⟩ := Exact.bind_ok ok
    obtain ⟨ops,he,r⟩ := Exact.bind_ok h
    cases r
    obtain ⟨eq,acts⟩ := raw_sound hd
    simp only [Sound]
    suffices projected c ⟨.run xs,d,ops⟩ = ideal c.n xs ∧
        ReturnsZero c ⟨.run xs,d,ops⟩ (ideal c.n xs) from
      ⟨this.1,this.2,by rw [this.1]; exact acts, eq⟩
    cases hw : c.aux with
    | none =>
      rw [fixup,hw] at he
      constructor
      · simp only [projected,hw,Segment.emit,Exact.matrix_append,onData_sound he,
          Matrix.smul_mul,Matrix.one_mul,eq]
      · intro q hq
        rw [hw] at hq
        contradiction
    | some q =>
      rw [fixup,hw] at he
      have read := Phase.read_correction he
      have clean := Phase.correct c.backend.family Exact.θ d.amount (Exact.matrix c.n d.ops)
      unfold Exact.value at eq
      rw [← eq] at clean
      constructor
      · simp only [projected, hw, read, Except.toOption, Option.getD, clean,
          ← Matrix.mul_assoc, Phase.isometry, Matrix.one_mul]
      · intro r hr
        rw [hw] at hr
        cases hr
        exact ⟨_,read,clean⟩

open LLVQM.Dynamic
open scoped ComplexOrder

def advance (c : Context) (s : Segment) (p : Path c.n) : List (Path c.n) :=
  match s.group with
  | .event _ => code Exact.θ [] s.emit [p]
  | .run _ =>
    let U := projected c s
    [⟨⟨U * p.state.matrix * Uᴴ, p.state.positive.mul_mul_conjTranspose_same _⟩,p.bits⟩]

theorem advance_sound {s : Segment} (hs : Sound c s) (p : Path c.n) :
    advance c s p = code Exact.θ [] s.group.inputs [p] := by
  unfold Sound at hs
  unfold advance
  cases hg : s.group with
  | event op =>
    rw [hg] at hs
    simp only [hs.2,Group.inputs]
  | run xs =>
    rw [hg] at hs
    obtain ⟨⟨⟨M,_⟩,bits⟩,out,hb,hM⟩ := hs.2.2.1 p
    rw [Group.inputs,out]
    change bits = p.bits at hb
    change M = _ at hM
    subst M bits
    rfl

theorem mapM_sound {gs : List Group} {ss : List Segment}
    (ok : gs.mapM (lower c) = .ok ss) : ∀ s ∈ ss, Sound c s := by
  induction gs generalizing ss with
  | nil => cases ok; simp
  | cons g gs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨s,hs,h⟩ := Exact.bind_ok ok
    obtain ⟨rest,ht,h⟩ := Exact.bind_ok h
    cases h
    exact List.forall_mem_cons.mpr ⟨lower_sound hs,ih ht⟩

def Trace.recover (t : Trace) := {t.input with ops := t.segments.flatMap (fun s : Segment => s.group.inputs)}

theorem block_sound {src : Block} {t : Trace} (ok : lowerBlock c src = .ok t) :
    t.recover = src ∧ ∀ s ∈ t.segments, Sound c s ∧ readable c s := by
  unfold lowerBlock at ok
  obtain ⟨ss,h,h'⟩ := Exact.bind_ok ok
  dsimp only at h'
  split at h'
  · rename_i same
    split at h'
    · rename_i read
      cases h'
      exact ⟨by simp [Trace.recover,same],
        fun s mem => ⟨mapM_sound h s mem, List.all_eq_true.mp read s mem⟩⟩
    · contradiction
  · contradiction

def stream (c : Context) (ss : List Segment) (paths : List (Path c.n)) :=
  ss.foldl (fun ps s => ps.flatMap (advance c s)) paths

theorem distribute (ops : List Op) (ps : List (Path n)) :
    ps.flatMap (fun p => code Exact.θ [] ops [p]) = code Exact.θ [] ops ps := by
  induction ops generalizing ps with
  | nil => simp [Dynamic.code]
  | cons u us ih =>
    change ps.flatMap (fun p => code Exact.θ [] us ([p].flatMap (step Exact.θ [] u))) = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h := ih (ps.flatMap (step Exact.θ [] u))
    rw [List.flatMap_assoc] at h
    simp only [ih] at h
    exact h

theorem stream_sound (ss : List Segment) (valid : ∀ s ∈ ss, Sound c s)
    (ps : List (Path c.n)) :
    stream c ss ps = code Exact.θ [] (ss.flatMap (fun s : Segment => s.group.inputs)) ps := by
  induction ss generalizing ps with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp valid
    change stream c ss (ps.flatMap (advance c s)) = _
    rw [List.flatMap_cons,code_append, ih t, funext (advance_sound h), distribute]

def atBlock (o : Output) (i : ℕ) : Trace := o.traces[i]?.getD ⟨{},[]⟩

def Covered (o : Output) : Prop :=
  o.program.ancilla = o.ctx.aux ∧ ∀ i,
  (atBlock o i).recover = o.source.flow.blocks[i]?.getD {} ∧
    ∀ s ∈ (atBlock o i).segments, Sound o.ctx s ∧ readable o.ctx s

/-- Evaluate the emitted matrices and the actual branch, measurement,
reset and output fields. A block's source instructions are never run. -/
def execute (o : Output) : ℕ → ℕ → Path o.ctx.n → List (Path o.ctx.n)
  | 0, _, p => [finish [] p]
  | fuel+1, i, p =>
    let t := atBlock o i
    let b := t.emit
    (stream o.ctx t.segments [p]).flatMap fun r =>
      if b.test = -1 then [finish b.output r]
      else execute o fuel (if b.test = -2 ∨ r.bits b.test.toNat then b.one else b.zero) r

theorem execute_sound {o : Output} (covered : Covered o)
    (fuel i : ℕ) (p : Path o.ctx.n) :
    execute o fuel i p = walk {o.source.flow with params := []} Exact.θ fuel i p := by
  induction fuel generalizing i p with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨eq,h⟩ := covered.2 i
    rw [execute, walk]
    dsimp only
    rw [← eq,stream_sound _ (fun s mem => (h s mem).1)]
    simp only [Trace.emit, Trace.recover, ih]
    rfl

def Authorized (b : Backend) (p : Target.Program) (capacity : ℕ) (init spare : Bool)
    (q : ℕ) : Prop :=
  q < capacity ∧ q ∉ p.placement ∧ init = true ∧
    ∃ xs, Phase.amounts b.family p.flow = .ok xs ∧
      Phase.Justified b.family p.placement.length xs spare

theorem successful {p : Target.Program} {graph : Routing.Graph} {init spare : Bool} {o : Output}
    (ok : translate b graph init p spare = .ok o) :
    o.source = p ∧ o.ctx.backend = b ∧ o.ctx.n = p.flow.qubits ∧ o.ctx.aux = o.program.ancilla ∧
    o.program.placement = p.placement ∧ o.program.flow.blocks.size = p.flow.blocks.size ∧
    (∀ q, o.program.ancilla = some q → Authorized b p graph.capacity init spare q) ∧ Covered o := by
  unfold translate at ok
  obtain ⟨debts,hd,h⟩ := Exact.bind_ok ok
  obtain ⟨plan,hp,h⟩ := Exact.bind_ok h
  split at h
  case isFalse => contradiction
  obtain ⟨_,_,h⟩ := Exact.bind_ok h
  obtain ⟨traces,ht,r⟩ := Exact.bind_ok h
  split at r
  case isFalse => contradiction
  cases r
  obtain ⟨size,each⟩ := Optimize.array_mapM_spec _ _ _ ht
  refine ⟨rfl,rfl,rfl,rfl,rfl,by simp [Output.program,size],?_,rfl,?_⟩
  · intro q w
    obtain ⟨a,b',i,_,e⟩ := Phase.allocation_sound hp (q:=q) w
    exact ⟨a,b',i,debts,hd,e⟩
  · intro i
    specialize each i
    simp only [atBlock]
    cases hx : p.flow.blocks[i]? with
    | none =>
      rw [hx] at each
      have eq : traces[i]? = none := (Except.ok.inj each).symm
      simp [eq,Trace.recover]
    | some block =>
      rw [hx] at each
      simp only [Option.mapM] at each
      obtain ⟨t,ok,eq⟩ := Exact.bind_ok each
      have h' : traces[i]? = some t := (Except.ok.inj eq).symm
      rw [h']
      exact block_sound ok

/-- The same successful reconstruction gives both the logical execution
in the routing coordinates and the native execution in physical coordinates.
The full matrices are recorded for each coherent segment in Covered. -/
theorem compile_sound {p : Checked} {args : Bindings} {device rev : String}
    {labels : List ℕ} {g : Routing.Graph} {init spare : Bool} {hints : Array (List Routing.Hint)}
    {r : Candidate} (ok : compile p args b device rev labels g init hints spare = .ok r) :
    r.native.source = r.routed.program ∧ r.native.ctx.backend = b ∧
    r.native.program.placement = labels ∧ Covered r.native ∧
    (∀ q, r.native.program.ancilla = some q → Authorized b r.routed.program g.capacity init spare q) ∧
    (∀ fuel i (path : Path r.native.ctx.n), execute r.native fuel i path =
      walk {r.routed.program.flow with params := []} Exact.θ fuel i path) ∧
    Routing.recover r.routed = r.expanded.flow ∧
    ∃ env, environment {params := p.flow.params} args = .ok env ∧
      ∀ (fuel i : ℕ) (path : Path p.flow.qubits),
        walk (Routing.recover r.routed) Exact.θ fuel i path =
        walk p.flow (OpenQASM.Kingston.assignment env) fuel i path := by
  unfold compile at ok
  obtain ⟨_,_,h⟩ := Exact.bind_ok ok
  split at h
  case isFalse => contradiction
  obtain ⟨src,hs,h⟩ := Exact.bind_ok h
  obtain ⟨routed,hr,h⟩ := Exact.bind_ok h
  obtain ⟨o,ho,h⟩ := Exact.bind_ok h
  cases h
  obtain ⟨source,backend,_,_,place,_,authorized,coverage⟩ := successful ho
  obtain ⟨render,_,recover,_⟩ := Routing.successful hr
  obtain ⟨_,_,_,_,env,henv,walks⟩ := OpenQASM.kingston_preserves_walk _ _ _ hs
  refine ⟨source,backend,?_,coverage,authorized,?_,recover,env,henv,?_⟩
  · dsimp only
    rw [place,render]
    rfl
  · intro fuel i path
    rw [execute_sound coverage, source]
  · intro fuel i path
    dsimp only
    rw [recover]
    exact walks _ _ _ _

end LLVQM.Target.Native
