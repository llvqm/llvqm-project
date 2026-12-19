import LLVQMProofs.StageOperators

/-! Exact ordered semantics of the checked flow. Products at completed
    fences are stored in the same reverse order as Dynamic.segment. -/
noncomputable section
namespace LLVQM.Dynamic
open IR PhaseFamily Quantum Matrix
variable {n k : ℕ} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

abbrev Gates (R : Type) (n : ℕ) := Call → Operator R n

def push (g : Gates R n) (ps : List String) (s : Segments R n) (x : Op) : Segments R n :=
  if x.name = "measure" ∨ x.name = "reset" ∨ x.name = "barrier" then
    (1, (x, s.1) :: s.2)
  else match x.asCall ps with
    | .ok c => (g c * s.1, s.2)
    | .error _ => s

theorem push_exact [StarRing R] (d : Scalars R) (ps : List String) :
    push (IR.Exact.denote d n) ps = segment (n:=n) d ps := rfl

def mapSegments (f : R →+* S) (s : Segments R n) : Segments S n :=
  (f.mapMatrix s.1, s.2.map fun b => (b.1, f.mapMatrix b.2))

def Corresponds (f : R →+* S) (g : Gates R n) (h : Gates S n)
    (ps : List String) (ops : List Op) : Prop :=
  ∀ x ∈ ops, ∀ c, x.asCall ps = .ok c → f.mapMatrix (g c) = h c

theorem mapSegments_fold (f : R →+* S) (g : Gates R n) (h : Gates S n)
    (ps : List String) (ops : List Op) (ok : Corresponds f g h ps ops) (s : Segments R n) :
    mapSegments f (ops.foldl (push g ps) s) =
      ops.foldl (push h ps) (mapSegments f s) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))]
    congr 1
    unfold push
    split
    · simp [mapSegments]
    split
    · rename_i c hc
      simp only [mapSegments, map_mul, ok op (List.mem_cons_self ..) c hc]
    · rfl

/-- Denotations retain the entire CFG and logical interface. A block
    stores its branch predicate, both successors, return slots and
    ordered segment operators. The block count fixes the entry index. -/
structure Ordered (R : Type) (n : ℕ) where
  qubits : ℕ
  registers : List Register
  params : List String
  size : ℕ
  atBlock : ℕ → Int × ℕ × ℕ × List Int × Segments R n

def D (g : Gates R n) (p : Checked) : Ordered R n :=
  ⟨p.flow.qubits,p.flow.registers,p.flow.params,p.flow.blocks.size,fun i =>
    let b := p.flow.blocks[i]?.getD {}
    (b.test,b.one,b.zero,b.output,b.ops.foldl (push g p.flow.params) (1,[]))⟩

def Ordered.map (f : R →+* S) (d : Ordered R n) : Ordered S n :=
  ⟨d.qubits,d.registers,d.params,d.size, fun i =>
    let (t,y,z,o,s) := d.atBlock i
    (t,y,z,o,mapSegments f s)⟩

def Matches (f : R →+* S) (g : Gates R n) (h : Gates S n) (p : Checked) : Prop :=
  ∀ i : ℕ, Corresponds f g h p.flow.params (p.flow.blocks[i]?.getD {}).ops

theorem map_D (f : R →+* S) (g : Gates R n) (h : Gates S n) (p : Checked)
    (matchGates : Matches f g h p) : (D g p).map f = D h p := by
  unfold D Ordered.map
  dsimp only
  congr 1
  funext i
  rw [mapSegments_fold f g h _ _ (matchGates i)]
  simp [mapSegments]

theorem optimize_D [StarRing R] (p q : Checked) (passes : List String)
    (ok : p.optimize passes = .ok q) (d : Scalars R) (law : PassLaws d passes) :
    D (IR.Exact.denote d n) q = D (IR.Exact.denote d n) p := by
  obtain ⟨w,r,b,params,_⟩ := Optimize.successful p q passes ok
  unfold D
  dsimp only
  rw [w,r,b]
  refine congrArg₂ (fun ps f => Ordered.mk _ _ ps _ f) params ?_
  funext i
  obtain ⟨test,one,zero,out,_⟩ := optimized_block p q passes ok
    (fun (_ : Unit) _ => ()) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) i
  rw [test,one,zero,out,push_exact,push_exact,optimize_using p q passes ok d law]

/-- A common source anchors both routes even for different pass lists.
    Correspondence is needed only for the original source gates. -/
theorem natural [StarRing R] [StarRing S] (p q r : Checked) (a b : List String)
    (left : p.optimize a = .ok q) (right : p.optimize b = .ok r)
    (f : FiniteStage.Morphism R S) (d : Scalars R) (e : Scalars S)
    (ha : PassLaws d a) (hb : PassLaws e b)
    (matchGates : Matches f.map (IR.Exact.denote d n) (IR.Exact.denote e n) p) :
    (D (IR.Exact.denote d n) q).map f.map = D (IR.Exact.denote e n) p ∧
    D (IR.Exact.denote e n) p = D (IR.Exact.denote e n) r := by
  rw [optimize_D p q a left d ha, optimize_D p r b right e hb,
    map_D f.map _ _ p matchGates]
  exact ⟨rfl,rfl⟩

theorem scalar_match [StarRing R] [StarRing S] (p : Checked) (f : FiniteStage.Morphism R S)
    (d : Scalars R) (e : Scalars S) (spin : ∀ a, f.map (IR.Exact.spin d a) = IR.Exact.spin e a)
    (h : f.map d.h = e.h) (half : f.map d.half = e.half) :
    Matches f.map (IR.Exact.denote d n) (IR.Exact.denote e n) p :=
  fun _ _ _ c _ => IR.Exact.map_gate f.map d e spin h half n c.gate (c.args.map normalize) c.wires

open FiniteStage

theorem mapSegments_injective (k : ℕ) :
    Function.Injective (mapSegments (n:=n) (embed k)) := by
  rintro ⟨u,x⟩ ⟨v,y⟩ eq
  simp only [mapSegments, Prod.mk.injEq] at eq ⊢
  refine ⟨embed_matrix_injective k eq.1, ?_⟩
  apply List.map_injective_iff.mpr _ eq.2
  rintro ⟨a,s⟩ ⟨b,t⟩ he
  simp only [Prod.mk.injEq] at he ⊢
  exact ⟨he.1, embed_matrix_injective k he.2⟩

theorem map_injective (k : ℕ) :
    Function.Injective (Ordered.map (n:=n) (embed k)) := by
  rintro ⟨u,r,p,l,b⟩ ⟨v,q,z,m,c⟩ eq
  simp only [Ordered.map, Ordered.mk.injEq] at eq ⊢
  refine ⟨eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,?_⟩
  funext i
  have h := congrFun eq.2.2.2.2 i
  rcases he : b i with ⟨t,a,a',o,s⟩
  rcases hf : c i with ⟨t',d,d',o',s'⟩
  rw [he,hf] at h
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,mapSegments_injective k h.2.2.2.2⟩

/-- Coverage is at each actual call site. Neither the flow nor its
    optimized variants are replaced by a Program with an empty code list. -/
def Covered (θ : String → ℝ) (g : Gates (A k) n) (p : Checked) : Prop :=
  Matches (embed k) g (IR.Exact.denote (standard θ) n) p

theorem finite_optimize (p q : Checked) (passes : List String)
    (ok : p.optimize passes = .ok q) (θ : String → ℝ) (g : Gates (A k) n)
    (src : Covered θ g p) (dst : Covered θ g q) : D g q = D g p := by
  apply map_injective k
  rw [map_D _ _ _ _ src, map_D _ _ _ _ dst]
  have norm : HadamardLaw (standard θ).h := standard_supports θ .hadamard
  exact optimize_D p q passes ok _ (fun _ _ _ => norm.norm)

def realize [StarRing R] (m : FiniteStage.Model k R) (g : Gates (A k) n) : Gates R n :=
  fun c => m.map.mapMatrix (g c)

theorem realize_D [StarRing R] (m : FiniteStage.Model k R) (g : Gates (A k) n) (p : Checked) :
    (D g p).map m.map = D (realize m g) p :=
  map_D _ _ _ _ (fun _ _ _ _ _ => rfl)

/-- The target can choose a different successful pass list. Its finite
    character is required only on the concrete source and results. -/
theorem finite_natural [StarRing R] [StarRing S] (p q r : Checked) (a b : List String)
    (left : p.optimize a = .ok q) (right : p.optimize b = .ok r)
    (θ : String → ℝ) (g : Gates (A k) n)
    (src : Covered θ g p) (l : Covered θ g q) (u : Covered θ g r)
    (m : FiniteStage.Model k R) (f : Morphism R S) :
    (D (realize m g) q).map f.map = D (realize (f.comp m) g) p ∧
    D (realize (f.comp m) g) p = D (realize (f.comp m) g) r := by
  rw [← realize_D m, finite_optimize p q a left θ g src l,
    ← realize_D (f.comp m) g r, finite_optimize p r b right θ g src u, realize_D, realize_D]
  exact ⟨map_D _ _ _ _ (fun _ _ _ _ _ => rfl),rfl⟩

end LLVQM.Dynamic
