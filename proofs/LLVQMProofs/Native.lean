import LLVQM.Target.Native
import LLVQMProofs.Merge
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

private theorem toOption_some {α : Type} {x : Result α} {a : α} :
    x.toOption = some a ↔ x = .ok a := by
  cases x <;> simp [Except.toOption]

private theorem guard_some {p : Prop} [Decidable p] {u : Unit} :
    (guard p : Option Unit) = some u ↔ p := by
  by_cases h : p <;> simp [guard, h]

/-- Merged pulses keep the operator of the templates and record its scalar. -/
theorem shorten_sound {d s : Data} (ok : shorten b n d = some s) :
    cis (Exact.value d.amount) • Exact.matrix n d.ops =
      cis (Exact.value s.amount) • Exact.matrix n s.ops := by
  unfold shorten at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, toOption_some, guard_some,
    Option.pure_def, Option.some.injEq] at ok
  obtain ⟨plan,_,_,same,t,ht,u,hu,_,wave,rfl⟩ := ok
  have first := Merge.run_matrix ht
  have second := Merge.run_matrix hu
  rw [Merge.ops, same] at first
  rw [first, second, ← Exact.eval_wave, ← wave, Exact.eval_wave]
  rfl

/-- The pulses of a run realize its operator up to the recorded scalar. -/
def Realizes (n : ℕ) (xs : List Op) (d : Data) : Prop :=
  ideal n xs = cis (Exact.value d.amount) • Exact.matrix n d.ops ∧
    OpenQASM.Kingston.Acts Exact.θ [] xs (ideal n xs)

theorem Realizes.shorten {xs : List Op} {d s : Data} (h : Realizes n xs d)
    (ok : shorten b n d = some s) : Realizes n xs s :=
  ⟨h.1.trans (shorten_sound ok), h.2⟩

/-- Both forms of a draft are valid, so the comparison of costs is free. -/
def Draft.Valid (n : ℕ) (d : Draft) : Prop :=
  match d.group with
  | .event op => Phase.fence op ∧ d.plain.ops = [op]
  | .run xs => Realizes n xs d.plain ∧ ∀ s, d.short = some s → Realizes n xs s

def Choice.Valid (n : ℕ) (d : Choice) : Prop :=
  match d.group with
  | .event op => Phase.fence op ∧ d.data.ops = [op]
  | .run xs => Realizes n xs d.data

theorem draft_valid {merge : Bool} {g : Group} {d : Draft} (ok : draft b n merge g = .ok d) :
    d.Valid n := by
  cases g with
  | event op =>
    rw [draft] at ok
    split at ok
    · rename_i h
      cases ok
      exact ⟨h,rfl⟩
    · contradiction
  | run xs =>
    rw [draft] at ok
    obtain ⟨data,hd,r⟩ := Exact.bind_ok ok
    cases r
    have valid : Realizes n xs data := raw_sound hd
    refine ⟨valid, fun s hs => ?_⟩
    dsimp only at hs
    split at hs
    · exact valid.shorten hs
    · contradiction

theorem select_valid {d : Draft} {s : Choice} (valid : d.Valid n) (ok : select c d = .ok s) :
    s.Valid n := by
  unfold select at ok
  unfold Draft.Valid at valid
  split at ok
  · rename_i op hg
    rw [hg] at valid
    cases ok
    simpa only [Choice.Valid, hg] using valid
  · rename_i xs hg
    rw [hg] at valid
    have plain : ∀ k, Choice.Valid n ⟨d.group,d.plain,k⟩ := fun k => by
      simpa only [Choice.Valid, hg] using valid.1
    dsimp only at ok
    split at ok
    · obtain ⟨_,_,r⟩ := Exact.bind_ok ok
      cases r
      exact plain _
    · rename_i t ht
      have short : ∀ k, Choice.Valid n ⟨d.group,t,k⟩ := fun k => by
        simpa only [Choice.Valid, hg] using valid.2 t ht
      split at ok
      · split at ok <;> cases ok
        · exact short _
        · exact plain _
      · cases ok
        exact short _
      · obtain ⟨_,_,r⟩ := Exact.bind_ok ok
        cases r
        exact plain _

theorem mapM_forall {α β : Type} {f : α → Result β} {P : α → Prop} {Q : β → Prop}
    (step : ∀ x y, P x → f x = .ok y → Q y) {xs : List α} {ys : List β}
    (ok : xs.mapM f = .ok ys) (all : ∀ x ∈ xs, P x) : ∀ y ∈ ys, Q y := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,hy,h⟩ := Exact.bind_ok ok
    obtain ⟨rest,ht,h⟩ := Exact.bind_ok h
    cases h
    obtain ⟨hx,tail⟩ := List.forall_mem_cons.mp all
    exact List.forall_mem_cons.mpr ⟨step x y hx hy, ih ht tail⟩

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
theorem corrections_agree {a : Angle} {q : ℕ} {ops extra : List Op} {explicit : Bool}
    (data : onData c a = .ok ops) (spare : Phase.correction c.backend.family q a explicit = .ok extra)
    (U : Reg c.n) :
    ∃ ps, extra.mapM (Phase.readPulse q) = .ok ps ∧
      Phase.paired U (Phase.product Exact.θ ps) * Phase.J (Basis c.n) =
        Phase.J (Basis c.n) * (Exact.matrix c.n ops * U) := by
  refine ⟨_, Phase.read_correction spare, ?_⟩
  rw [onData_sound data, Matrix.smul_mul, Matrix.one_mul]
  exact Phase.correct c.backend.family Exact.θ a U explicit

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

theorem lower_sound {d : Choice} {s : Segment} (valid : d.Valid c.n) (ok : lower c d = .ok s) :
    Sound c s := by
  rcases d with ⟨g,d,k⟩
  cases g with
  | event op =>
    cases ok
    have eq : d.ops = [op] := valid.2
    exact ⟨valid.1, by simp [Segment.emit, eq]⟩
  | run xs =>
    obtain ⟨ops,he,r⟩ := Exact.bind_ok (show (fixup c d.amount >>= fun x =>
      pure (Segment.mk (.run xs) d x)) = .ok s from ok)
    cases r
    obtain ⟨eq,acts⟩ : Realizes c.n xs d := valid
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
      have clean := Phase.correct c.backend.family Exact.θ d.amount (Exact.matrix c.n d.ops) c.explicitZero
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

def Trace.recover (t : Trace) := {t.input with ops := t.segments.flatMap (fun s : Segment => s.group.inputs)}

theorem block_sound {src : Block × List Choice} {t : Trace} (valid : ∀ d ∈ src.2, d.Valid c.n)
    (ok : lowerBlock c src = .ok t) :
    t.recover = src.1 ∧ ∀ s ∈ t.segments, Sound c s ∧ readable c s := by
  unfold lowerBlock at ok
  obtain ⟨ss,h,h'⟩ := Exact.bind_ok ok
  dsimp only at h'
  split at h'
  · rename_i same
    split at h'
    · rename_i read
      cases h'
      exact ⟨by simp [Trace.recover,same],
        fun s mem => ⟨mapM_forall (fun _ _ v => lower_sound v) h valid s mem,
          List.all_eq_true.mp read s mem⟩⟩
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

/-- The residuals are those of the checked pulses, merged ones from version 3
of the build rules on. -/
def Authorized (b : Backend) (p : Target.Program) (capacity : ℕ) (init spare : Bool)
    (rules q : ℕ) : Prop :=
  q < capacity ∧ q ∉ p.placement ∧ init = true ∧
    ∃ drafts, p.flow.blocks.mapM (draftBlock b p.flow.qubits (rules ≥ 3)) = .ok drafts ∧
      ∃ optional, (optional = true → spare = true) ∧
        Phase.Justified b.family p.placement.length (residuals drafts) optional

private theorem index_ok {α β : Type} {f : α → Result β} {xs : Array α} {ys : Array β}
    (ok : xs.mapM f = .ok ys) (i : ℕ) :
    (∀ x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y) ∧ (xs[i]? = none → ys[i]? = none) := by
  obtain ⟨_,each⟩ := Optimize.array_mapM_spec _ _ _ ok
  specialize each i
  constructor
  · intro x hx
    rw [hx] at each
    simp only [Option.mapM] at each
    obtain ⟨y,ok,eq⟩ := Exact.bind_ok each
    exact ⟨y,(Except.ok.inj eq).symm,ok⟩
  · intro hx
    rw [hx] at each
    exact (Except.ok.inj each).symm

theorem successful {p : Target.Program} {graph : Routing.Graph} {init spare : Bool} {o : Output}
    {rules : ℕ} (ok : translate b graph init p spare rules = .ok o) :
    o.source = p ∧ o.ctx.backend = b ∧ o.ctx.n = p.flow.qubits ∧ o.ctx.aux = o.program.ancilla ∧
    o.program.placement = p.placement ∧ o.program.flow.blocks.size = p.flow.blocks.size ∧
    (∀ q, o.program.ancilla = some q → Authorized b p graph.capacity init spare rules q) ∧ Covered o := by
  unfold translate at ok
  obtain ⟨drafts,hd,h⟩ := Exact.bind_ok ok
  obtain ⟨plan,hp,h⟩ := Exact.bind_ok h
  split at h
  case isFalse => contradiction
  obtain ⟨chosen,hs,h⟩ := Exact.bind_ok h
  obtain ⟨_,_,h⟩ := Exact.bind_ok h
  obtain ⟨traces,ht,r⟩ := Exact.bind_ok h
  split at r
  case isFalse => contradiction
  cases r
  have size : traces.size = p.flow.blocks.size :=
    (Optimize.array_mapM_spec _ _ _ ht).1.trans ((Optimize.array_mapM_spec _ _ _ hs).1.trans
      (Optimize.array_mapM_spec _ _ _ hd).1)
  refine ⟨rfl,rfl,rfl,rfl,rfl,by simp [Output.program,size],?_,rfl,?_⟩
  · intro q w
    obtain ⟨a,b',i,_,e⟩ := Phase.allocation_sound hp (q:=q) w
    exact ⟨a,b',i,drafts,hd,_,fun h => (Bool.and_eq_true_iff.mp h).1,e⟩
  · intro i
    simp only [atBlock]
    cases hx : p.flow.blocks[i]? with
    | none =>
      have eq := (index_ok ht i).2 ((index_ok hs i).2 ((index_ok hd i).2 hx))
      simp [eq,Trace.recover]
    | some block =>
      obtain ⟨d,hi,ok⟩ := (index_ok hd i).1 block hx
      obtain ⟨ds,he,r⟩ := Exact.bind_ok ok
      cases r
      obtain ⟨e,hj,ok⟩ := (index_ok hs i).1 _ hi
      obtain ⟨cs,hc,r⟩ := Exact.bind_ok ok
      cases r
      obtain ⟨t,hk,ok⟩ := (index_ok ht i).1 _ hj
      rw [hk]
      refine block_sound (mapM_forall (fun _ _ => select_valid) hc ?_) ok
      exact mapM_forall (P := fun _ => True) (fun _ _ _ => draft_valid) he fun _ _ => trivial

/-- The same successful reconstruction gives both the logical execution
in the routing coordinates and the native execution in physical coordinates.
The full matrices are recorded for each coherent segment in Covered. -/
theorem compile_sound {p : Checked} {args : Bindings} {device rev : String}
    {labels : List ℕ} {g : Routing.Graph} {init spare : Bool} {hints : Array (List Routing.Hint)}
    {rules : ℕ} {r : Candidate}
    (ok : compile p args b device rev labels g init hints spare rules = .ok r) :
    r.native.source = r.routed.program ∧ r.native.ctx.backend = b ∧
    r.native.program.placement = labels ∧ Covered r.native ∧
    (∀ q, r.native.program.ancilla = some q → Authorized b r.routed.program g.capacity init spare rules q) ∧
    (∀ fuel i (path : Path r.native.ctx.n), execute r.native fuel i path =
      walk {r.routed.program.flow with params := []} Exact.θ fuel i path) ∧
    Routing.recover r.routed = r.expanded.flow ∧
    r.expanded.flow.blocks.size = p.flow.blocks.size ∧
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
  obtain ⟨_,_,size,_,env,henv,walks⟩ := OpenQASM.kingston_preserves_walk _ _ _ hs
  refine ⟨source,backend,?_,coverage,authorized,?_,recover,size,env,henv,?_⟩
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
