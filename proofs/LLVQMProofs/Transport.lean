import LLVQM.Target.Transport
import LLVQMProofs.Routing

/-! State-level transport along a checked route, including measurement
and reset. Logical paths correspond in order, without permutation or loss. -/
noncomputable section
namespace LLVQM.Routing.Transport
open Quantum Matrix LLVQM.Dynamic
open scoped ComplexOrder
variable {n m : ℕ} {xs : List ℕ} {f : Fin n ↪ Fin m}

def Frame (xs : List ℕ) (f : Fin n ↪ Fin m) : Prop :=
  xs.length = n ∧ ∀ i, xs[i.val]? = some (f i).val

theorem initial (width : xs.length = n) (nd : xs.Nodup) (bound : ∀ x ∈ xs, x < m) :
    ∃ f : Fin n ↪ Fin m, Frame xs f := by
  have idx (i : Fin n) : i.val < xs.length := width.symm ▸ i.isLt
  refine ⟨⟨fun i => ⟨xs[i.val]'(idx i), bound _ (List.getElem_mem (idx i))⟩,?_⟩,
    width,fun i => List.getElem?_eq_getElem (idx i)⟩
  intro i j eq
  exact Fin.ext (nd.getElem_inj_iff.mp (congrArg Fin.val eq))

theorem Frame.unique {g : Fin n ↪ Fin m} (a : Frame xs f) (b : Frame xs g) : f = g := by
  ext i
  exact Option.some.inj ((a.2 i).symm.trans (b.2 i))

theorem Frame.locate (frame : Frame xs f) {x : ℕ} (mem : x ∈ xs) :
    ∃ i : Fin n, x = (f i).val ∧ xs.idxOf x = i.val := by
  have h := List.idxOf_lt_length_iff.mpr mem
  let i : Fin n := ⟨xs.idxOf x,frame.1 ▸ h⟩
  exact ⟨i, Option.some.inj ((List.getElem?_idxOf mem).symm.trans (frame.2 i)), rfl⟩

theorem Frame.wires (frame : Frame xs f) {ws : List ℕ} (mem : ∀ x ∈ ws, x ∈ xs) :
    ∃ qs : List (Fin n), ws = (qs.map f).map Fin.val ∧ ws.map xs.idxOf = qs.map Fin.val := by
  induction ws with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x ws ih =>
    obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp mem
    obtain ⟨q,hq,hi⟩ := frame.locate hx
    obtain ⟨qs,he,hl⟩ := ih hw
    refine ⟨q::qs,?_,?_⟩
    · simp only [List.map_cons,hq,he]
    · simp only [List.map_cons,hi,hl]

theorem Frame.move (frame : Frame xs f) (a b : Fin m) :
    Frame ((Edge.mk a b).move xs) (f.trans (Equiv.swap a b).toEmbedding) := by
  refine ⟨by simp [Edge.move,frame.1],?_⟩
  intro i
  simp only [Edge.move, List.getElem?_map, frame.2, Option.map_some, Edge.flip]
  by_cases ha : f i = a
  · simp [Function.Embedding.trans_apply,ha]
  by_cases hb : f i = b
  · simp [Function.Embedding.trans_apply,hb,show b.val ≠ a.val from fun h => ha (hb.trans (Fin.ext h))]
  simp [Function.Embedding.trans_apply,Equiv.swap_apply_of_ne_of_ne ha hb,
    show (f i).val ≠ a.val from fun h => ha (Fin.ext h),
    show (f i).val ≠ b.val from fun h => hb (Fin.ext h)]

def embedState (f : Fin n ↪ Fin m) (ρ : Positive (Basis n)) : Positive (Basis m) :=
  ⟨Placement.J f * ρ.matrix * (Placement.J f)ᴴ, ρ.positive.mul_mul_conjTranspose_same _⟩

def embed (f : Fin n ↪ Fin m) (p : Path n) : Path m := ⟨embedState f p.state,p.bits⟩

theorem weight (f : Fin n ↪ Fin m) (p : Path n) : (embed f p).state.weight = p.state.weight := by
  simp only [embed,embedState,Positive.weight]
  rw [Matrix.trace_mul_cycle, Placement.isometry, Matrix.one_mul]

private theorem extState {p q : Positive (Basis m)} (h : p.matrix = q.matrix) : p = q := by
  cases p; cases q; congr

theorem outcome {ι : Type} [Fintype ι] (A : Channel (Basis m) ι) (B : Channel (Basis n) ι)
    (inter : ∀ i, A.kraus i * Placement.J f = Placement.J f * B.kraus i)
    (ρ : Positive (Basis n)) (i : ι) :
    A.outcome (embedState f ρ) i = embedState f (B.outcome ρ i) := by
  apply extState
  have adj := congrArg Matrix.conjTranspose (inter i)
  simp only [Matrix.conjTranspose_mul] at adj
  simp only [Channel.outcome,embedState,Matrix.mul_assoc,adj]
  rw [← Matrix.mul_assoc, inter,Matrix.mul_assoc]

theorem evolve {ι : Type} [Fintype ι] (A : Channel (Basis m) ι) (B : Channel (Basis n) ι)
    (inter : ∀ i, A.kraus i * Placement.J f = Placement.J f * B.kraus i)
    (ρ : Positive (Basis n)) :
    A.evolve (embedState f ρ) = embedState f (B.evolve ρ) := by
  apply extState
  simp only [Channel.evolve,outcome A B inter]
  simp only [embedState, Matrix.mul_sum, Matrix.sum_mul]

set_option maxHeartbeats 1000000 in
theorem gate_lift (f : Fin n ↪ Fin m) (g : Gate) (args : List ℝ) (qs : List (Fin n))
    (len : qs.length = g.arity) :
    (Quantum.gate m g args ((qs.map f).map Fin.val)).val * Placement.J f =
      Placement.J f * (Quantum.gate n g args (qs.map Fin.val)).val := by
  have single (qs : List (Fin n)) (v : Unitary Bool) (ne : qs ≠ []) :
      let big := (qs.map f).map Fin.val
      let small := qs.map Fin.val
      (Gates.onWire m big.dropLast (big.getLast?.getD 0) v).val * Placement.J f =
        Placement.J f * (Gates.onWire n small.dropLast (small.getLast?.getD 0) v).val := by
    induction qs using List.reverseRecOn with
    | nil => contradiction
    | append_singleton cs t =>
      simpa only [List.map_append,List.map_singleton,List.dropLast_concat,List.getLast?_concat,
        Option.getD_some] using Placement.wire f cs t v
  cases g <;> simp only [Gate.arity] at len
  case id => simp [Quantum.gate]
  case gphase => exact Placement.phase f _
  case swap =>
    rcases qs with _|⟨a,_|⟨b,_|_⟩⟩ <;> simp at len
    exact Placement.exchange f [] a b
  case cswap =>
    rcases qs with _|⟨a,_|⟨b,_|⟨c,_|_⟩⟩⟩ <;> simp at len
    exact Placement.exchange f [a] b c
  all_goals
    simp only [Quantum.gate]
    exact single qs _ (by intro h; simp [h] at len)

theorem asCall_map (u : LLVQM.Op) (fn : ℕ → ℕ) :
    (Placement.renameOp fn u).asCall [] =
      (u.asCall []).map fun c => {c with wires := c.wires.map fn} := by
  simp only [Op.asCall,Placement.renameOp,List.length_map]
  cases h : findGate u.name with
  | none => rfl
  | some g =>
    simp only
    split
    · cases h : u.angles.mapM (parseAngle []) <;> rfl
    · rfl

theorem arity {u : LLVQM.Op} {c : IR.Call} (ok : u.asCall [] = .ok c) :
    c.wires = u.wires ∧ c.wires.length = c.gate.arity := by
  unfold Op.asCall at ok
  cases h : findGate u.name with
  | none => simp [h] at ok
  | some g =>
    simp only [h] at ok
    split at ok
    case isFalse => contradiction
    rename_i test
    simp only [Bool.and_eq_true,beq_iff_eq] at test
    cases ha : u.angles.mapM (parseAngle []) with
    | error e => simp [ha,bind,Except.bind] at ok
    | ok args =>
      rw [ha] at ok
      cases ok
      exact ⟨rfl,test.1⟩

theorem step_lift (frame : Frame xs f) (u : LLVQM.Op)
    (w : ∀ x ∈ u.wires, x ∈ xs)
    (event : (u.name = "measure" ∨ u.name = "reset") → u.wires.length = 1)
    (θ : String → ℝ) (p : Path n) :
    step θ [] u (embed f p) = (step θ [] (Placement.renameOp xs.idxOf u) p).map (embed f) := by
  by_cases hm : u.name = "measure"
  · obtain ⟨q,eq⟩ := List.length_eq_one_iff.mp (event (.inl hm))
    obtain ⟨i,hi,idx⟩ := frame.locate (w q (by simp [eq]))
    simp only [step,Placement.renameOp,hm,↓reduceIte,eq,List.map_singleton,List.headD_cons,idx]
    rw [hi]
    have meas := outcome _ _ (Placement.measurement f i) p.state
    simp only [embed,meas,List.map_map,Function.comp_def]
  by_cases hr : u.name = "reset"
  · obtain ⟨q,eq⟩ := List.length_eq_one_iff.mp (event (.inr hr))
    obtain ⟨i,hi,idx⟩ := frame.locate (w q (by simp [eq]))
    simp only [step,Placement.renameOp,hr,show "reset" ≠ "measure" by decide,↓reduceIte,eq,List.map_singleton,List.headD_cons,idx]
    rw [hi]
    have reset := evolve _ _ (Placement.reset_outcome f i) p.state
    simp only [embed,reset]
  have no : (Placement.renameOp xs.idxOf u).name ≠ "measure" := hm
  have no' : (Placement.renameOp xs.idxOf u).name ≠ "reset" := hr
  simp only [step,hm,hr,no,no',↓reduceIte,asCall_map]
  cases hc : u.asCall [] with
  | error _ => rfl
  | ok c =>
    obtain ⟨qs,hw,hl⟩ := frame.wires w
    obtain ⟨cw,len⟩ := arity hc
    have support : qs.length = c.gate.arity := by simpa [cw,hw] using len
    let angles := c.args.map fun a => IR.angleValue θ (IR.normalize a)
    have g := gate_lift f c.gate angles qs support
    rw [← hw,← hl,← cw] at g
    have h := evolve (f := f) (Channel.ofUnitary (Quantum.gate m c.gate angles c.wires))
      (Channel.ofUnitary (Quantum.gate n c.gate angles (c.wires.map xs.idxOf))) (fun _ => g) p.state
    exact congrArg (fun ρ => [Dynamic.Path.mk ρ p.bits]) h

theorem exchange_lift (f : Fin n ↪ Fin m) (a b : Fin m) (ne : a ≠ b)
    (θ : String → ℝ) (p : Path n) :
    let e := Edge.mk a b
    step θ [] ⟨"swap",[e.a,e.b],[],0⟩ (embed f p) =
      [embed (f.trans (Equiv.swap a b).toEmbedding) p] := by
  let u := Gates.swap m [] a b
  have eq : (Channel.ofUnitary u).evolve (embedState f p.state) =
      embedState (f.trans (Equiv.swap a b).toEmbedding) p.state := by
    apply extState
    rw [unitary_evolve]
    have h := exchange f a b ne
    have adj := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_mul] at adj
    simp only [embedState,u,Matrix.mul_assoc,adj]
    rw [← Matrix.mul_assoc,h]
  exact congrArg (fun ρ => [Dynamic.Path.mk ρ p.bits]) eq

theorem stream_lift (frame : Frame xs f) (ms : List Mark) (ok : valid m xs ms)
    (θ : String → ℝ) :
    ∃ g : Fin n ↪ Fin m, Frame (decode xs ms).2 g ∧ ∀ ps : List (Path n),
      code θ [] (ms.map Mark.emit) (ps.map (embed f)) =
        (code θ [] (decode xs ms).1 ps).map (embed g) := by
  induction ms generalizing xs f with
  | nil => exact ⟨f,frame,fun _ => rfl⟩
  | cons mark ms ih =>
    rcases mark with ⟨k,e|u⟩
    · simp [valid] at ok
      obtain ⟨⟨⟨ha,hb⟩,ne⟩,tail⟩ := ok
      let a : Fin m := ⟨e.a,ha⟩
      let b : Fin m := ⟨e.b,hb⟩
      obtain ⟨g,hg,next⟩ := ih (frame.move a b) tail
      refine ⟨g,hg,?_⟩
      intro ps
      have eq := exchange_lift f a b (fun h => ne (congrArg Fin.val h)) θ
      change (∀ p : Path n, step θ [] ⟨"swap",[e.a,e.b],[],0⟩ (embed f p) =
        [embed (f.trans (Equiv.swap a b).toEmbedding) p]) at eq
      simp only [List.map_cons,Mark.emit,Dynamic.code,List.foldl_cons,List.flatMap_map,eq]
      have single {α β : Type} (fn : α → β) (ps : List α) :
          ps.flatMap (fun x => [fn x]) = ps.map fn := by
        induction ps with
        | nil => rfl
        | cons p ps ih => simp [ih]
      rw [single]
      exact next ps
    · simp [valid,List.all_eq_true] at ok
      obtain ⟨⟨w,evt⟩,tail⟩ := ok
      obtain ⟨g,hg,next⟩ := ih frame tail
      have event : (u.name = "measure" ∨ u.name = "reset") → u.wires.length = 1 := by
        intro e
        exact evt.resolve_left (by tauto)
      refine ⟨g,hg,?_⟩
      intro ps
      simp only [List.map_cons,Mark.emit,decode,Dynamic.code,List.foldl_cons,List.flatMap_map,
        step_lift frame u w event θ,← List.map_flatMap]
      exact next _

def Matches (p : Path n) (q : Path m) : Prop :=
  ∃ f : Fin n ↪ Fin m, q = embed f p

theorem observes {p : Path n} {q : Path m} (h : Matches p q) :
    q.bits = p.bits ∧ q.state.weight = p.state.weight := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨rfl,weight _ _⟩

private theorem matchList (ps : List (Path n)) (a : Path n → List (Path n))
    (b : Path n → List (Path m)) (h : ∀ x, List.Forall₂ Matches (a x) (b x)) :
    List.Forall₂ Matches (ps.flatMap a) (ps.flatMap b) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    have app {xs : List (Path n)} {ys : List (Path m)} (xy : List.Forall₂ Matches xs ys) :
        List.Forall₂ Matches (xs ++ ps.flatMap a) (ys ++ ps.flatMap b) := by
      induction xy with
      | nil => exact ih
      | cons r _ hyp => exact .cons r hyp
    exact app (h p)

theorem placed_frame (ok : placed n m xs) : ∃ f : Fin n ↪ Fin m, Frame xs f := by
  simp only [placed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  exact initial ok.1.1 ok.1.2 ok.2

/-- Each block has one entry layout. The program starts in the placement. -/
theorem layouts {src dst : Flow} {parts : Array Part} (ok : check n m xs src dst parts) :
    start xs parts (src.blocks.size-1) = xs ∧
    ∃ entry : ℕ → (Fin n ↪ Fin m), ∀ i, Frame (start xs parts i) (entry i) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨_,_,less,first⟩,base⟩,blocks⟩ := ok
  refine ⟨first, Classical.axiomOfChoice (r := fun i f => Frame (start xs parts i) f) fun i => ?_⟩
  by_cases hi : i < src.blocks.size
  · exact placed_frame (blocks i hi).1
  · have none : parts[i]? = none := Array.getElem?_eq_none (by omega)
    simpa [start,none] using placed_frame base

theorem walk_lift {src dst : Flow} {parts : Array Part} {entry : ℕ → (Fin n ↪ Fin m)}
    (frame : ∀ i, Frame (start xs parts i) (entry i)) (ok : check n m xs src dst parts)
    (θ : String → ℝ) (fuel i : ℕ) (path : Path n) :
    List.Forall₂ Matches (walk src θ fuel i path)
      (walk {dst with params := []} θ fuel i (embed (entry i) path)) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨params,size,_⟩,_⟩,blocks⟩ := ok
  induction fuel generalizing i path with
  | zero => exact .cons ⟨entry i,rfl⟩ .nil
  | succ fuel ih =>
    let left := src.blocks[i]?.getD {}
    let right := dst.blocks[i]?.getD {}
    obtain ⟨ms,valid⟩ : ∃ ms, agrees m (start xs parts) (start xs parts i) left right ms := by
      by_cases hi : i < src.blocks.size
      · exact ⟨_,(blocks i hi).2⟩
      · have hj : ¬ i < dst.blocks.size := by omega
        exact ⟨[],by simp [left,right,hi,hj,agrees,Transport.valid,decode,next]⟩
    simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨⟨a,b,test,one,zero,out,join⟩,cert⟩ := valid
    obtain ⟨g,fg,body⟩ := stream_lift (frame i) ms cert θ
    have equality : Dynamic.code θ [] right.ops [embed (entry i) path] =
        (Dynamic.code θ [] left.ops [path]).map (embed g) := by
      rw [b,a]
      exact body [path]
    rw [walk,walk]
    simp only [params]
    dsimp only [left,right] at equality test one zero out join
    rw [equality,List.flatMap_map,← test,← one,← zero,← out]
    apply matchList
    intro z
    by_cases endOfPath : left.test = -1
    · dsimp only [left] at endOfPath
      simp only [endOfPath,↓reduceIte]
      exact .cons ⟨g,rfl⟩ .nil
    · dsimp only [left] at endOfPath join
      simp only [endOfPath,↓reduceIte]
      have target : (if left.test = -2 ∨ z.bits left.test.toNat = true then left.one
          else left.zero) ∈ next left := by
        dsimp only [left]
        by_cases jump : (src.blocks[i]?.getD {}).test = -2
        · simp [next,jump]
        · simp only [next,endOfPath,jump,↓reduceIte,false_or]
          split <;> simp
      have fg := join _ target ▸ fg
      have eq := fg.unique (frame _)
      subst g
      exact ih _ z

end LLVQM.Routing.Transport
