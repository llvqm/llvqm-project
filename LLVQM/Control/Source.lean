import LLVQM.Control.Interpreter

/-! Trusted source values. The Lean frontend builds these once, before any
    runtime input is bound. Only the lowerer's data projection is portable. -/
namespace LLVQM.Control.Source

class Scalar (α : Type) where
  ty : Ty
  wrap : α → Value
  read : Value → Result α

instance : Scalar Nat := ⟨.nat, .nat, fun
  | .nat n => .ok n
  | _ => .error "host expected Nat"⟩
instance : Scalar Bool := ⟨.bool, .bool, fun
  | .bool b => .ok b
  | _ => .error "host expected Bool"⟩

/-- Curried, synchronous Lean calls. There is no instance for IO, wires or
    an opaque result. A function may use richer types internally. -/
class Callable (α : Type) where
  args : List Ty
  result : Ty
  apply : α → List Value → Result Value

instance [Scalar α] : Callable α where
  args := []
  result := Scalar.ty α
  apply x
    | [] => .ok (Scalar.wrap x)
    | _ => .error "extra host arguments"

instance [Scalar α] [Callable β] : Callable (α → β) where
  args := Scalar.ty α :: Callable.args β
  result := Callable.result β
  apply f
    | x :: xs => do Callable.apply (f (← Scalar.read x)) xs
    | _ => .error "missing host argument"

def callback {α} [Callable α] (f : α) : Callback :=
  ⟨Callable.args α, Callable.result α, Callable.apply f⟩

inductive Shape where
  | scalar (ty : Ty)
  | unit
  | pair (left right : Shape)
  | vector (size : Nat)
  | optional (item : Shape)
  | integer (kind : String)
  | array (size : Nat) (item : Shape)
  | field (name : String) (item rest : Shape)
  | sum (left right : Shape)
  deriving DecidableEq, Repr, Inhabited

def Shape.describe : Shape → String
  | .scalar ty => toString ty
  | .unit => "Unit"
  | .pair a b => s!"({a.describe} × {b.describe})"
  | .vector n => s!"Vector Bool {n}"
  | .optional item => s!"Option ({item.describe})"
  | .integer k => k
  | .array n t => s!"Vector ({t.describe}) {n}"
  | .field k t rest => s!"{k} : {t.describe}, {rest.describe}"
  | .sum a b => s!"Sum ({a.describe}) ({b.describe})"

class Layout (α : Type) where
  shape : Shape

instance [Scalar α] : Layout α := ⟨.scalar (Scalar.ty α)⟩
instance : Layout Unit := ⟨.unit⟩
instance : Layout (Vector Bool n) := ⟨.vector n⟩
instance [Layout α] [Layout β] : Layout (α × β) := ⟨.pair (Layout.shape α) (Layout.shape β)⟩
instance [Layout α] : Layout (Option α) := ⟨.optional (Layout.shape α)⟩

def Shape.types : Shape → List Ty
  | .scalar ty => [ty]
  | .unit => []
  | .pair a b => a.types ++ b.types
  | .vector n => List.replicate n .bool
  | .optional a => .bool :: a.types
  | .integer _ => [.nat, .nat]
  | .array n a => (List.replicate n a.types).flatten
  | .field _ a b => a.types ++ b.types
  | .sum a b => .bool :: (a.types ++ b.types)

def Shape.width : Shape → Nat
  | .scalar _ => 1
  | .unit => 0
  | .pair a b => a.width + b.width
  | .vector n => n
  | .optional a => 1 + a.width
  | .integer _ => 2
  | .array n a => n * a.width
  | .field _ a b => a.width + b.width
  | .sum a b => 1 + a.width + b.width

def intLimits : String → Option (Nat × Nat)
  | "UInt8" => some (255, 0)
  | "UInt16" => some (65535, 0)
  | "UInt32" => some (2^32 - 1, 0)
  | "UInt64" => some (2^64 - 1, 0)
  | "Int8" => some (127, 128)
  | "Int16" => some (32767, 32768)
  | "Int32" => some (2^31 - 1, 2^31)
  | "Int64" => some (2^63 - 1, 2^63)
  | _ => none

/-- Canonical portable integer lanes, in positive then negative order. -/
def intLanes (z : Int) : Nat × Nat := (z.toNat, (-z).toNat)

def fitsInteger (kind : String) (p n : Nat) : Bool :=
  match intLimits kind with
  | none => kind == "Int"
  | some (hi,lo) => p ≤ hi && n ≤ lo

inductive Expr where
  | lit (v : Value)
  | localVar (name : String)
  | prim (op : Prim) (args : List Expr)
  | host (name : String) (fn : Callback) (args : List Expr)
  | unit
  | pair (left right : Expr)
  | vector (bits : List Expr)
  | present (item : Expr)
  | absent
  | measure (wire : String)
  | numeral (digits : String)
  | typed (shape : Shape) (value : Expr)
  | array (items : List Expr)
  | field (name : String) (item rest : Expr)
  | project (value : Expr) (name : String)
  | index (items index : Expr)
  | convert (kind : String) (input : Expr)
  | inject (right : Bool) (value : Expr)
  | cases (value : Expr) (optional : Bool) (leftName : String) (left : Expr)
      (rightName : String) (right : Expr)

def literal {α} [Scalar α] (x : α) : Expr := .lit (Scalar.wrap x)

/-- A wire is bound while inlining a helper. It never occupies a runtime port. -/
inductive Formal where
  | scalar (param : Param)
  | data (name : String) (shape : Shape)
  | wire (name : String)

def Formal.name : Formal → String
  | .scalar p => p.name
  | .data n _ => n
  | .wire n => n

inductive StaticDomain where
  | range (start stop : Nat)
  | wires (names : List String)

def StaticDomain.size : StaticDomain → Nat
  | .range start stop => stop - start
  | .wires names => names.length

inductive Stmt where
  | site (location : String) (body : Stmt)
  | bind (name : String) (writable : Bool) (type : Option Shape) (value : Expr)
  | assign (name : String) (value : Expr)
  /-- A tail call has no new binding and inherits the caller's return destination. -/
  | call (name : Option String) (writable : Bool) (type : Option Shape) (callee : String) (args : List Expr)
  | branch (cond : Expr) (yes no : List Stmt)
  /-- A present wire list limits the body of a qwhile or qrepeat. -/
  | loop (cond : Option Expr) (body : List Stmt) (wires : Option (List String) := none)
  | exitLoop
  | next
  | ret (value : Expr)
  | fail (reason : String)
  | alloc (name : String)
  | quantum (name : String) (wires : List String) (angles : List String)
  | staticFor (binder : String) (domain : StaticDomain) (body : List Stmt)
  /-- An angle name belongs to the selected circuit, independent of its runtime ports. -/
  | angleParam (name : String)

structure Fn where
  name : String
  args : List Formal
  result : Shape
  body : List Stmt

inductive Argument where
  | port (param : Param)
  | constant (v : Value)
  | number (digits : String)

def constant {α} [Scalar α] (x : α) : Argument := .constant (Scalar.wrap x)

structure Entry where
  name : String
  args : List Argument

end LLVQM.Control.Source
