-- Adapted from the LLVQM mathematical kernel (Apache-2.0).
import LLVQM.Gate
import LLVQM.Number
import LLVQM.IR.Theory
namespace LLVQM.IR
/-- Signed rational multiple of one formal generator. Empty name denotes a radian. -/
structure Piece where
  factor : Rat
  symbol : String
  deriving DecidableEq, Repr

abbrev Angle := List Piece

def ident (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_' || c.toNat ≥ 128) &&
    cs.all fun x => x.isAlphanum || x == '_' || x.toNat ≥ 128

/-- A structural relation on source fields and their denotations. -/
inductive FieldsOf {α β : Type} (rel : α → β → Prop) : List α → List β → Prop where
  | nil : FieldsOf rel [] []
  | cons {a b as bs} : rel a b → FieldsOf rel as bs → FieldsOf rel (a :: as) (b :: bs)

theorem fieldsOf_map {α β : Type} {f : α → Option β} {rel : α → β → Prop}
    (ok : ∀ {a b}, f a = some b → rel a b) {as bs}
    (h : List.mapM f as = some bs) : FieldsOf rel as bs := by
  induction as generalizing bs with
  | nil => cases h; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x <;> cases hy : xs.mapM f <;>
      simp [hx, hy] at h
    subst bs
    exact .cons (ok hx) (ih hy)

/-- The grammar fixes the *value* of each numerator, including its sign.
    Tokenization and decimal conversions are the primitive operations here. -/
inductive Numerator : List String → Int → String → Prop where
  | radian {x k} : x.toInt? = some k → Numerator [x] k ""
  | positive {x : String} : x.startsWith "-" = false → x.toInt? = none → Numerator [x] 1 x
  | negative {x : String} : x.startsWith "-" = true → x.toInt? = none →
      Numerator [x] (-1) (x.drop 1).toString
  | scaled {a : String} {b k} : a.toInt? = some k → Numerator [a,b] k b

inductive Fraction : List String → String → Nat → Prop where
  | whole {s} : Fraction [s] s 1
  | divided {s} {d : String} {n} : d.toNat? = some n → 0 < n → Fraction [s,d] s n

/-- Parse a single signed decimal term exactly, before any binary64 lowering. -/
def decimal? (s : String) : Option Rat := do
  let neg := s.startsWith "-"
  let t := if neg then (s.drop 1).toString else s
  let parser := Number.exactLiteral <* Std.Internal.Parsec.eof
  let .ok (r, _) := parser.run t | none
  return if neg then -r else r

inductive ParsesPiece (params : List String) (s : String) : Piece → Prop where
  | decimal {r} : decimal? s = some r → ParsesPiece params s ⟨r, ""⟩
  | intro {num den k x} : Fraction (s.splitOn "/") num den →
      Numerator (num.splitOn "*") k x →
      (x = "" ∧ num.toInt?.isSome ∨ x = "pi" ∨ x = "π" ∨ x ∈ params) →
      ParsesPiece params s ⟨(k : Rat) / (den : Rat), if x = "π" then "pi" else x⟩

def ParsesAngle (params : List String) (s : String) (a : Angle) : Prop :=
  FieldsOf (ParsesPiece params) (s.splitOn "+") a

private def fraction? : List String → Option (String × Nat)
  | [a] => some (a, 1)
  | [a,b] => do
    let n ← b.toNat?
    guard (0 < n)
    return (a,n)
  | _ => none

private def numerator? : List String → Option (Int × String)
  | [a,b] => do return (← a.toInt?, b)
  | [a] => match a.toInt? with
    | some k => some (k, "")
    | none => if a.startsWith "-" then some (-1, (a.drop 1).toString) else some (1,a)
  | _ => none

private theorem fraction_sound {xs a d} (h : fraction? xs = some (a,d)) :
    Fraction xs a d := by
  unfold fraction? at h
  split at h
  · cases h; exact .whole
  · rename_i x y
    cases e : y.toNat? with
    | none => simp [e] at h
    | some n =>
      by_cases hn : 0 < n
      · simp [e, hn] at h
        obtain ⟨rfl,rfl⟩ := h
        exact .divided e hn
      · simp [e, hn, guard] at h; cases h
  · cases h

private theorem numerator_sound {xs k x} (h : numerator? xs = some (k,x)) :
    Numerator xs k x := by
  unfold numerator? at h
  split at h
  · rename_i a b
    cases e : a.toInt? with
    | none => simp [e] at h
    | some i =>
      simp [e] at h
      obtain ⟨rfl,rfl⟩ := h
      exact .scaled e
  · rename_i a
    cases e : a.toInt? with
    | some i => rw [e] at h; cases h; exact .radian e
    | none =>
      rw [e] at h
      cases s : a.startsWith "-" <;> simp [s] at h <;> obtain ⟨rfl,rfl⟩ := h
      · exact .positive s e
      · exact .negative s e
  · cases h

private def rationalPiece? (params : List String) (s : String) : Option Piece := do
  let (num, den) ← fraction? (s.splitOn "/")
  let (k, x) ← numerator? (num.splitOn "*")
  guard (x = "" ∧ num.toInt?.isSome ∨ x = "pi" ∨ x = "π" ∨ x ∈ params)
  return ⟨(k : Rat) / (den : Rat), if x == "π" then "pi" else x⟩

def piece? (params : List String) (s : String) : Option Piece :=
  rationalPiece? params s <|> (decimal? s).map (fun r => ⟨r, ""⟩)

def angle? (params : List String) (s : String) : Option Angle :=
  (s.splitOn "+").mapM (piece? params)

private theorem rationalPiece_sound {params s p} (h : rationalPiece? params s = some p) :
    ParsesPiece params s p := by
  unfold rationalPiece? at h
  cases f : fraction? (s.splitOn "/") with
  | none => simp [f] at h
  | some v =>
    rcases v with ⟨num, den⟩
    cases g : numerator? (num.splitOn "*") with
    | none => simp [f,g] at h
    | some kv =>
      rcases kv with ⟨k,x⟩
      by_cases hx : x = "" ∧ num.toInt?.isSome ∨ x = "pi" ∨ x = "π" ∨ x ∈ params
      · have orig := hx
        simp at hx
        simp [f,g,hx,guard] at h
        subst p
        exact .intro (fraction_sound f) (numerator_sound g) orig
      · simp only [String.isSome_toInt?] at hx
        simp [f,g,hx,guard] at h; cases h

theorem piece_sound {params s p} (h : piece? params s = some p) : ParsesPiece params s p := by
  cases e : rationalPiece? params s with
  | some q =>
    simp [piece?, e] at h
    exact h ▸ rationalPiece_sound e
  | none =>
    cases d : decimal? s with
    | none => simp [piece?, e, d] at h
    | some r =>
      simp [piece?, e, d] at h
      exact h ▸ ParsesPiece.decimal d

theorem angle_sound {params s a} (h : angle? params s = some a) : ParsesAngle params s a :=
  fieldsOf_map piece_sound h

end LLVQM.IR
