import LLVQM.Target.KingstonFile
import LLVQMProofs.ForteFile
import LLVQMProofs.H2
import LLVQMProofs.Routing

/-! An accepted Kingston file is the rendering of the checked branch graph.
    Executing its statements in the order of the text gives the paths and the
    public bits of the target. Each written decimal agrees with its exact angle
    up to a stated bound. -/
noncomputable section
namespace LLVQM.Target.Kingston.File
open IR LLVQM.Dynamic
open Phase (cis)
open Forte.File (piLow piHigh pi_bounds)
open scoped Real
variable {n : ℕ}

/-! ## The meaning of the statements -/

/-- The assignments at a return. They read the state before the first one. -/
def Document.publish (d : Document) (out : List Int) (p : Path n) : Path n :=
  if d.layout.direct then p else
    {p with bits := fun a =>
      if a < d.layout.memory then p.bits a else
        match out[a-d.layout.memory]? with
        | some r => if r < 0 then decide (r = -2) else p.bits r.toNat
        | none => p.bits a}

/-- Run the statements that `Document.body` writes, with the exact angles. A
    path stores the classical bit with address `a` in `bits a`. -/
def Document.run (d : Document) (θ : String → ℝ) : Plan → Path n → List (Path n)
  | .stop, p => [p]
  | .exit i, p =>
    let b := d.blocks[i]?.getD {}
    (code θ [] b.ops [p]).map (d.publish b.output)
  | .jump i rest, p =>
    let b := d.blocks[i]?.getD {}
    (code θ [] b.ops [p]).flatMap (d.run θ rest)
  | .branch i one zero rest, p =>
    let b := d.blocks[i]?.getD {}
    (code θ [] b.ops [p]).flatMap fun r =>
      (if r.bits b.test.toNat then d.run θ one r else d.run θ zero r).flatMap (d.run θ rest)

/-- The contents of the public register, starting at bit zero. -/
def Document.read (d : Document) (p : Path n) : Path n :=
  {p with bits := fun i => decide (i < d.width) && p.bits (d.layout.memory+i)}

/-! ## The classical registers -/

theorem certified {xs : List ℕ} {f : ℕ → ℕ}
    (h : xs.zipIdx.all (fun (s,a) => f s == a) = true) :
    xs.Nodup ∧ ∀ s ∈ xs, f s = xs.idxOf s := by
  have key : ∀ i (hi : i < xs.length), f xs[i] = i := by
    intro i hi
    have := List.all_eq_true.mp h (xs[i],i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]))
    simpa using this
  constructor
  · rw [List.nodup_iff_injective_getElem]
    intro a b e
    have := congrArg f e
    simp only [key] at this
    exact Fin.ext this
  · intro s hs
    have hi := List.idxOf_lt_length_iff.mpr hs
    simpa using key _ hi

/-- What the checked document says about the target. -/
structure Copies (g : Flow) (d : Document) : Prop where
  /-- Same operations and wires, with addresses in place of measurement IDs. -/
  blocks : d.blocks = g.blocks.map (H2.region d.layout.slots)
  /-- Different measurements have different addresses. -/
  nodup : d.layout.slots.Nodup
  /-- Every measurement, test and output has an address. -/
  covered : g.blocks.all (H2.covered d.layout.slots) = true
  width : d.width = g.width
  /-- All addresses lie inside the declared registers. -/
  size : d.layout.slots.length = d.layout.size d.width
  /-- A return publishes the whole register in order. -/
  returns : ∀ b ∈ d.blocks, b.test = -1 → b.output.length = d.width ∧
    (d.layout.direct = true → b.output = (List.range d.width).map fun i => Int.ofNat (d.layout.memory+i))

theorem relabel_eq {xs : List ℕ} {f : ℕ → ℕ} {known : ℕ → Bool} {b : Block}
    (mem : ∀ s, known s = true → s ∈ xs) (agree : ∀ s ∈ xs, f s = xs.idxOf s)
    (ok : located known b = true) :
    relabel f b = H2.region xs b ∧ H2.covered xs b = true := by
  simp only [located, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
    beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨ops,test⟩,out⟩ := ok
  have ref : ∀ r : ℤ, (r < 0 ∨ known r.toNat = true) → reference f r = H2.ref xs r := by
    intro r h
    unfold reference H2.ref
    split
    · rfl
    · rename_i pos
      rw [agree _ (mem _ (h.resolve_left pos))]
  constructor
  · unfold relabel H2.region
    congr 1
    · apply List.map_congr_left
      intro u hu
      unfold H2.operation
      split
      · rename_i name
        rw [agree _ (mem _ ((ops u hu).resolve_left (not_not.mpr name)))]
      · rfl
    · apply ref
      rcases test with (h|h)|h
      · exact .inl (by omega)
      · exact .inl (by omega)
      · exact .inr h.2
    · exact List.map_congr_left fun r hr => ref r (out r hr)
  · simp only [H2.covered, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
      decide_eq_true_eq, List.contains_iff_mem]
    refine ⟨⟨fun u hu => (ops u hu).imp id (mem _), ?_⟩, fun r hr => (out r hr).imp id (mem _)⟩
    exact test.imp id fun h => ⟨h.1,mem _ h.2⟩

theorem document_sound {g : Flow} {d : Document} (ok : document g = .ok d) : Copies g d := by
  unfold document at ok
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i h
  cases ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨cert,locate⟩,size⟩,returns⟩ := h
  obtain ⟨nd,agree⟩ := certified cert
  have all : ∀ b ∈ g.blocks, _ := fun b hb => relabel_eq (xs := (layout g).slots)
    (fun s hs => by
      have := beq_iff_eq.mp hs
      exact List.mem_of_getElem? (by simpa using this)) agree (Array.all_eq_true'.mp locate b hb)
  refine ⟨?_,nd,?_,rfl,size,?_⟩
  · exact Array.map_congr_left fun b hb => (all b hb).1
  · exact Array.all_eq_true'.mpr fun b hb => (all b hb).2
  · intro b hb ht
    have := Array.all_eq_true'.mp returns b hb
    simp only [Document.returns, ht, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      Bool.or_eq_true, Bool.not_eq_true'] at this
    exact ⟨this.1, fun direct => this.2.resolve_left (by simpa using direct)⟩

/-- After a return the public register holds the output of the target. -/
theorem publish_sound {d : Document} {out : List ℤ} (len : out.length = d.width)
    (direct : d.layout.direct = true → out = (List.range d.width).map fun i => Int.ofNat (d.layout.memory+i))
    (p : Path n) : d.read (d.publish out p) = finish out p := by
  unfold Document.read Document.publish finish
  split
  · rename_i h
    congr 1
    funext i
    by_cases hi : i < d.width
    · have : out[i]? = some (Int.ofNat (d.layout.memory+i)) := by
        rw [direct h]; simp [hi]
      simp only [hi, decide_true, Bool.true_and, this, Option.getD_some]
      rw [ite_eq_right (by simp only [Int.ofNat_eq_natCast]; omega)]
      rfl
    · simp [hi, List.getElem?_eq_none (len ▸ not_lt.mp hi)]
  · congr 1
    funext i
    by_cases hi : i < d.width
    · have hi' : i < out.length := len ▸ hi
      simp [hi, hi']
    · simp [hi, List.getElem?_eq_none (len ▸ not_lt.mp hi)]

/-! ## The nesting -/

/-- The remaining execution from a position in the branch graph. -/
def visit (g : Flow) (ns : Array Routing.Node) (θ : String → ℝ) : Option ℕ → Path n → List (Path n)
  | none, p => [p]
  | some j, p => Routing.executeNodes g ns θ (j+1) j p

theorem nodes_stable {g : Flow} {ns : Array Routing.Node} (θ : String → ℝ)
    (down : ∀ j (h : j < ns.size), ns[j].test = -1 ∨ ns[j].one < j ∧ ns[j].zero < j) :
    ∀ j < ns.size, ∀ fuel > j, ∀ p : Path n,
      Routing.executeNodes g ns θ fuel j p = Routing.executeNodes g ns θ (j+1) j p := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj fuel hf p
    obtain ⟨k,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1, by omega⟩
    rw [Routing.executeNodes, Routing.executeNodes]
    simp only [hj, getElem?_pos, Option.getD_some]
    congr 1
    funext r
    split
    · rfl
    · rename_i ht
      have edges := (down j hj).resolve_left ht
      split
      · rw [ih _ edges.1 (by omega) k (by omega), ih _ edges.1 (by omega) j (by omega)]
      · rw [ih _ edges.2 (by omega) k (by omega), ih _ edges.2 (by omega) j (by omega)]

theorem walk_stable {g : Flow} (θ : String → ℝ)
    (down : ∀ j (h : j < g.blocks.size), g.blocks[j].test = -1 ∨ g.blocks[j].one < j ∧ g.blocks[j].zero < j) :
    ∀ j, ∀ fuel > j, ∀ p : Path n, walk g θ fuel j p = walk g θ (j+1) j p := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro fuel hf p
    obtain ⟨k,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1, by omega⟩
    rw [walk, walk]
    by_cases hj : j < g.blocks.size
    · simp only [hj, getElem?_pos, Option.getD_some]
      congr 1
      funext r
      split
      · rfl
      · rename_i ht
        have edges := (down j hj).resolve_left ht
        split
        · rw [ih _ edges.1 k (by omega), ih _ edges.1 j (by omega)]
        · rw [ih _ edges.2 k (by omega), ih _ edges.2 j (by omega)]
    · simp [hj]

theorem descending_sound {g : Flow} {ns : Array Routing.Node} (ok : descending g ns = true) :
    (∀ j (h : j < ns.size), ns[j].test = -1 ∨ ns[j].one < j ∧ ns[j].zero < j) ∧
    ∀ j (h : j < g.blocks.size), g.blocks[j].test = -1 ∨ g.blocks[j].one < j ∧ g.blocks[j].zero < j := by
  simp only [descending, Bool.and_eq_true, List.all_eq_true] at ok
  constructor
  · intro j h
    have := ok.1 (ns[j],j) (List.mem_zipIdx_iff_getElem?.mpr (by simp [h]))
    simpa using this
  · intro j h
    have := ok.2 (g.blocks[j],j) (List.mem_zipIdx_iff_getElem?.mpr (by simp [h]))
    simpa using this

theorem visit_node {g : Flow} {ns : Array Routing.Node} (θ : String → ℝ) (closed : g.params = [])
    (down : ∀ j (h : j < ns.size), ns[j].test = -1 ∨ ns[j].one < j ∧ ns[j].zero < j)
    {j : ℕ} {u : Routing.Node} (hu : ns[j]? = some u) (p : Path n) :
    visit g ns θ (some j) p =
      (code θ [] (g.blocks[u.block]?.getD {}).ops [p]).flatMap fun r =>
        if u.test = -1 then [finish (g.blocks[u.block]?.getD {}).output r]
        else visit g ns θ (some (if u.test = -2 ∨ r.bits u.test.toNat then u.one else u.zero)) r := by
  obtain ⟨hj,rfl⟩ := Array.getElem?_eq_some_iff.mp hu
  change Routing.executeNodes g ns θ (j+1) j p = _
  rw [Routing.executeNodes]
  simp only [hj, getElem?_pos, Option.getD_some, closed]
  congr 1
  funext r
  split
  · rfl
  · rename_i ht
    have edges := (down j hj).resolve_left ht
    split
    · exact nodes_stable θ down _ (by omega) j (by omega) r
    · exact nodes_stable θ down _ (by omega) j (by omega) r

theorem Copies.block {g : Flow} {d : Document} (same : Copies g d) (i : ℕ) :
    d.blocks[i]?.getD {} = H2.region d.layout.slots (g.blocks[i]?.getD {}) ∧
      H2.covered d.layout.slots (g.blocks[i]?.getD {}) = true := by
  rw [same.blocks]
  by_cases hi : i < g.blocks.size
  · simpa [hi] using Array.all_eq_true.mp same.covered i hi
  · simp [hi, H2.region, H2.ref, H2.covered]

theorem Copies.code {g : Flow} {d : Document} (same : Copies g d) (θ : String → ℝ) (i : ℕ) (p : Path n) :
    Dynamic.code θ [] (d.blocks[i]?.getD {}).ops [H2.remap d.layout.slots p] =
      (Dynamic.code θ [] (g.blocks[i]?.getD {}).ops [p]).map (H2.remap d.layout.slots) := by
  obtain ⟨eq,cov⟩ := same.block i
  simp only [H2.covered, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
    List.contains_iff_mem] at cov
  rw [eq]
  exact H2.code_sound same.nodup θ [] _
    (fun u hu h => (cov.1.1 u hu).resolve_left (not_not.mpr h)) [p]

theorem Copies.bit {g : Flow} {d : Document} (same : Copies g d) {i : ℕ}
    (pos : 0 ≤ (g.blocks[i]?.getD {}).test) (p : Path n) :
    (H2.remap d.layout.slots p).bits (d.blocks[i]?.getD {}).test.toNat =
      p.bits (g.blocks[i]?.getD {}).test.toNat := by
  obtain ⟨eq,cov⟩ := same.block i
  simp only [H2.covered, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at cov
  have mem : (g.blocks[i]?.getD {}).test.toNat ∈ d.layout.slots := by
    rcases cov.1.2 with (h|h)|h
    · omega
    · omega
    · exact h.2
  rw [eq]
  simp only [H2.region, H2.ref, not_lt_of_ge pos, ↓reduceIte, Int.ofNat_eq_natCast, Int.toNat_natCast]
  exact H2.at_slot mem p.bits

/-- The statements run like the branch graph between two positions. -/
theorem follow_sound {g : Flow} {ns : Array Routing.Node} {d : Document} (θ : String → ℝ)
    (closed : g.params = []) (same : Copies g d)
    (down : ∀ j (h : j < ns.size), ns[j].test = -1 ∨ ns[j].one < j ∧ ns[j].zero < j) :
    ∀ (plan : Plan) (j : ℕ) (e : Option ℕ), follow g ns plan (some j) = some e →
      match e with
      | none => ∀ p : Path n,
          (d.run θ plan (H2.remap d.layout.slots p)).map d.read = visit g ns θ (some j) p
      | some m => ∃ f : Path n → List (Path n), ∀ p,
          d.run θ plan (H2.remap d.layout.slots p) = (f p).map (H2.remap d.layout.slots) ∧
          (f p).flatMap (visit g ns θ (some m)) = visit g ns θ (some j) p := by
  intro plan
  induction plan with
  | stop =>
    intro j e h
    cases h
    exact ⟨fun p => [p], fun p => by simp [Document.run]⟩
  | exit i =>
    intro j e h
    simp only [follow] at h
    split at h
    case h_2 => contradiction
    rename_i u hu
    split at h
    case isFalse => contradiction
    rename_i ok
    obtain ⟨rfl,ht,hb⟩ := ok
    cases h
    intro p
    obtain ⟨b,get,test⟩ := Option.map_eq_some_iff.mp hb
    have copy : d.blocks[u.block]? = some (H2.region d.layout.slots b) := by
      simp [same.blocks, get]
    have cov := (same.block u.block).2
    have ret := same.returns _ (Array.mem_of_getElem? copy) (by simp [H2.region, H2.ref, test])
    rw [visit_node θ closed down hu]
    simp only [Document.run, same.code, ht, ↓reduceIte, List.map_map]
    rw [← List.map_eq_flatMap]
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply, copy, get, Option.getD_some]
    rw [publish_sound ret.1 ret.2]
    apply H2.finish_sound
    simp only [get, Option.getD_some, H2.covered, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, List.contains_iff_mem] at cov
    exact cov.2
  | jump i rest ih =>
    intro j e h
    simp only [follow] at h
    split at h
    case h_2 => contradiction
    rename_i u hu
    split at h
    case isFalse => contradiction
    rename_i ok
    obtain ⟨rfl,ht⟩ := ok
    have next := ih u.one e h
    have jump (p : Path n) : visit g ns θ (some j) p =
        (code θ [] (g.blocks[u.block]?.getD {}).ops [p]).flatMap (visit g ns θ (some u.one)) := by
      rw [visit_node θ closed down hu]
      simp [ht]
    cases e with
    | none =>
      intro p
      simp only [Document.run, same.code, List.flatMap_map, List.map_flatMap, next, jump]
    | some m =>
      obtain ⟨f,hf⟩ := next
      refine ⟨fun p => (code θ [] (g.blocks[u.block]?.getD {}).ops [p]).flatMap f, fun p => ?_⟩
      simp only [Document.run, same.code, List.flatMap_map, List.map_flatMap, (hf _).1, jump,
        List.flatMap_assoc, (hf _).2, and_self]
  | branch i one zero rest ih1 ih0 ih =>
    intro j e h
    simp only [follow] at h
    split at h
    case h_2 => contradiction
    rename_i u hu
    split at h
    case isFalse => contradiction
    rename_i ok
    obtain ⟨rfl,pos,test⟩ := ok
    split at h
    case h_2 => contradiction
    rename_i a b ha hb
    split at h
    case isFalse => contradiction
    rename_i eq
    subst eq
    have n1 : u.test ≠ -1 := by omega
    have n2 : u.test ≠ -2 := by omega
    have split (p : Path n) : visit g ns θ (some j) p =
        (code θ [] (g.blocks[u.block]?.getD {}).ops [p]).flatMap fun r =>
          if r.bits (g.blocks[u.block]?.getD {}).test.toNat then visit g ns θ (some u.one) r
          else visit g ns θ (some u.zero) r := by
      rw [visit_node θ closed down hu]
      simp only [n1, n2, ↓reduceIte, false_or, ← test]
      congr 1
      funext r
      split <;> rfl
    have one' := ih1 _ _ ha
    have zero' := ih0 _ _ hb
    cases a with
    | none =>
      -- Both arms return, so nothing follows the conditional.
      have : rest = .stop ∧ e = none := by
        cases rest <;> simp_all [follow]
      obtain ⟨rfl,rfl⟩ := this
      intro p
      simp only [Document.run, same.code, List.flatMap_map, same.bit (test ▸ pos), split]
      rw [List.map_flatMap]
      congr 1
      funext r
      rw [show (fun q : Path n => [q]) = fun q => [id q] from rfl, ← List.map_eq_flatMap, List.map_id]
      split
      · exact one' r
      · exact zero' r
    | some m =>
      obtain ⟨f1,h1⟩ := one'
      obtain ⟨f0,h0⟩ := zero'
      have after := ih _ _ h
      cases e with
      | none =>
        intro p
        simp only [Document.run, same.code, List.flatMap_map, same.bit (test ▸ pos), split]
        rw [List.map_flatMap]
        congr 1
        funext r
        split
        · rw [(h1 r).1, List.flatMap_map, List.map_flatMap, ← (h1 r).2]
          simp only [after]
        · rw [(h0 r).1, List.flatMap_map, List.map_flatMap, ← (h0 r).2]
          simp only [after]
      | some m' =>
        obtain ⟨f,hf⟩ := after
        refine ⟨fun p => (code θ [] (g.blocks[u.block]?.getD {}).ops [p]).flatMap fun r =>
          (if r.bits (g.blocks[u.block]?.getD {}).test.toNat then f1 r else f0 r).flatMap f, fun p => ⟨?_,?_⟩⟩
        · simp only [Document.run, same.code, List.flatMap_map, same.bit (test ▸ pos)]
          rw [List.map_flatMap]
          congr 1
          funext r
          split
          · rw [(h1 r).1, List.flatMap_map, List.map_flatMap]
            simp only [(hf _).1]
          · rw [(h0 r).1, List.flatMap_map, List.map_flatMap]
            simp only [(hf _).1]
        · rw [split, List.flatMap_assoc]
          congr 1
          funext r
          rw [List.flatMap_assoc]
          simp only [(hf _).2]
          split
          · exact (h1 r).2
          · exact (h0 r).2

/-! ## The angles -/

/-- The decimal is within the tolerance of the exact angle in radians. -/
def Writes (exact written : String) : Prop :=
  ∃ a r k v, parseAngle [] exact = .ok a ∧ coefficients [] a = .ok (r,k) ∧
    signed? written = some v ∧ |(v : ℝ) - Exact.value a| ≤ (tolerance k v : ℚ)

theorem enclosure_sound {a : Angle} {r k : ℚ} (h : coefficients [] a = .ok (r,k)) :
    ((enclosure r k).1 : ℝ) ≤ Exact.value a ∧ Exact.value a ≤ ((enclosure r k).2 : ℝ) := by
  rw [show Exact.value a = _ from OpenQASM.Kingston.coefficients_eval [] a _ h]
  obtain ⟨lo,hi⟩ := pi_bounds
  unfold enclosure OpenQASM.Kingston.value
  split <;> rename_i s
  · have s' : (0:ℝ) ≤ k := by exact_mod_cast s
    push_cast
    exact ⟨by nlinarith, by nlinarith⟩
  · have s' : (k:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp s).le
    push_cast
    exact ⟨by nlinarith, by nlinarith⟩

theorem writes_sound {exact written : String} (ok : writes exact written = true) :
    Writes exact written := by
  unfold writes at ok
  split at ok
  case h_2 => contradiction
  rename_i a v ha hv
  split at ok
  case h_2 => contradiction
  rename_i r k hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨low,high⟩ := enclosure_sound hc
  have h1 : (((enclosure r k).2 - v : ℚ) : ℝ) ≤ (tolerance k v : ℚ) := by exact_mod_cast ok.1
  have h2 : ((v - (enclosure r k).1 : ℚ) : ℝ) ≤ (tolerance k v : ℚ) := by exact_mod_cast ok.2
  push_cast at h1 h2
  refine ⟨a,r,k,v,ha,hc,hv,?_⟩
  rw [abs_le]
  constructor <;> linarith

/-- The error of the phases ±x/2 in the matrix of RZ(x). -/
theorem phase_error {exact written : String} (h : Writes exact written) :
    ∃ a r k v, parseAngle [] exact = .ok a ∧ coefficients [] a = .ok (r,k) ∧
      signed? written = some v ∧
      ‖cis (v/2) - cis (Exact.value a/2)‖ ≤ (tolerance k v : ℚ)/2 ∧
      ‖cis (-(v/2)) - cis (-(Exact.value a/2))‖ ≤ (tolerance k v : ℚ)/2 := by
  obtain ⟨a,r,k,v,ha,hc,hv,close⟩ := h
  have bound (x y : ℝ) : ‖cis x - cis y‖ ≤ |x-y| := by
    have unit : ‖cis y‖ = 1 := by
      unfold Phase.cis
      exact Complex.norm_exp_ofReal_mul_I _
    have split : cis x = cis y * Complex.exp (Complex.I * ((x-y : ℝ) : ℂ)) := by
      unfold Phase.cis
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [split, ← mul_sub_one, norm_mul, unit, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rw [Real.norm_eq_abs])
  refine ⟨a,r,k,v,ha,hc,hv,(bound _ _).trans ?_,(bound _ _).trans ?_⟩
  · rw [show (v:ℝ)/2 - Exact.value a/2 = (v - Exact.value a)/2 by ring, abs_div, abs_two]
    linarith
  · rw [show -((v:ℝ)/2) - -(Exact.value a/2) = -((v - Exact.value a)/2) by ring, abs_neg, abs_div, abs_two]
    linarith

/-! ## The complete file -/

/-- An accepted text is the rendering of a copy of the target. Its gates and
    wires are those of the target, each angle is written within the stated
    bound, and running the statements gives the same paths, with the public
    bits of the target in the public register. This holds for every version of
    the rules for the branch structure. -/
theorem check_sound {p : Target.Program} {angles : List (String × String)} {text : String} {rules : Nat} {d : Document}
    (ok : check p angles text rules = .ok d) :
    ∃ (plan : Plan) (write : String → String),
      text = d.render write plan ∧ Copies p.flow d ∧
      (∀ b ∈ p.flow.blocks, ∀ u ∈ b.ops, native u.name = true ∧ ∀ a ∈ u.angles, Writes a (write a)) ∧
      ∀ (θ : String → ℝ) (ρ : Quantum.Positive (Quantum.Basis p.flow.qubits)),
        (d.run θ plan ⟨ρ, fun _ => false⟩).map d.read =
          walk p.flow θ p.flow.blocks.size (p.flow.blocks.size-1) ⟨ρ, fun _ => false⟩ := by
  unfold check at ok
  split at ok
  case isFalse => contradiction
  rename_i target
  obtain ⟨ns,hn,ok⟩ := Exact.bind_ok ok
  obtain ⟨plan,_,ok⟩ := Exact.bind_ok ok
  split at ok
  case isFalse => contradiction
  rename_i nesting
  obtain ⟨d',hd,ok⟩ := Exact.bind_ok ok
  dsimp only at ok
  split at ok
  · contradiction
  rename_i close
  split at ok
  case isFalse => contradiction
  rename_i gates
  split at ok
  case isFalse => contradiction
  rename_i same
  cases ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at target nesting
  obtain ⟨nodes,blocks⟩ := descending_sound nesting.1
  have copy := document_sound hd
  refine ⟨plan,_,(beq_iff_eq.mp same).symm,copy,?_,?_⟩
  · intro b hb u hu
    have h := Array.all_eq_true'.mp gates b hb
    have h := List.all_eq_true.mp h u hu
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨h.1,fun a ha => ?_⟩
    have mem := h.2 a ha
    obtain ⟨w,hw⟩ : ∃ w, (Std.HashMap.ofList angles)[a]? = some w :=
      Option.isSome_iff_exists.mp (by simpa using mem)
    rw [hw]
    have entry := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hw
    have := List.find?_eq_none.mp (Option.eq_none_iff_forall_ne_some.mpr fun x h => close x.1 x.2 h) _ entry
    exact writes_sound (by simpa using this)
  · intro θ ρ
    have run := follow_sound (n := p.flow.qubits) (d := d) θ target.2 copy nodes plan (ns.size-1) none nesting.2
    have start : H2.remap d.layout.slots (⟨ρ, fun _ => false⟩ : Path p.flow.qubits) = ⟨ρ, fun _ => false⟩ := by
      unfold H2.remap H2.storage
      congr 1
      funext q
      cases d.layout.slots[q]? <;> rfl
    have h := run ⟨ρ, fun _ => false⟩
    rw [start] at h
    rw [h]
    have hs : ns.size-1 < ns.size := by
      by_contra empty
      have : ns[ns.size-1]? = none := Array.getElem?_eq_none (by omega)
      have f := nesting.2
      cases plan <;> simp [follow, this] at f
    change Routing.executeNodes p.flow ns θ (ns.size-1+1) (ns.size-1) _ = _
    rw [← nodes_stable θ nodes _ hs (max ns.size p.flow.blocks.size) (by omega),
      Routing.structured_preserves hn]
    by_cases empty : p.flow.blocks.size = 0
    · have : ∀ fuel, walk p.flow θ (fuel+1) (p.flow.blocks.size-1) (⟨ρ, fun _ => false⟩ : Path p.flow.qubits) =
          walk p.flow θ 0 (p.flow.blocks.size-1) ⟨ρ, fun _ => false⟩ := by
        intro fuel
        rw [walk, walk]
        simp [empty, Dynamic.code]
      rw [empty, show max ns.size 0 = (ns.size-1)+1 by omega]
      simpa [empty] using this (ns.size-1)
    · rw [walk_stable θ blocks _ (max ns.size p.flow.blocks.size) (by omega),
        walk_stable θ blocks _ p.flow.blocks.size (by omega)]

end LLVQM.Target.Kingston.File
