import LLVQM.DSL
import Lean.Elab.Do.Switch

/-! Recognize readout-only loops after Lean has resolved all names.
    Only the concrete straight-line fragment below is lowered. A Boolean
    that affects an instruction or control flow keeps its continuation. -/
namespace LLVQM.ReadoutLoop

def observe (q : Qubit) (site : Site) : Circuit Unit :=
  .step ⟨"measure", [q.index], [], 0⟩ (.done ()) site

def discardThen {α} (q : Qubit) (site : Site) (next : Circuit α) : Circuit α :=
  .step ⟨"measure", [q.index], [], 0⟩ next site

/-- Run the original iterator on a log of instructions. It never receives a
    fabricated measurement value. Every source operation retains its site. -/
def record {ρ α : Type} [ForIn Circuit ρ α] (n : Nat) (xs : ρ)
    (body : α → List (Circuit Unit)) (padding : Bool) : Circuit (Vector Bool n) :=
  let program : Circuit (Array (Op × Site)) := ForIn.forIn xs #[] fun x previous => Id.run do
    let mut code := previous
    for action in body x do
      let .step op (.done _) site := action | return .fail "invalid readout loop action"
      code := code.push (op, site)
    return .done (.yield code)
  match program with
  | .done code => .recorded code.toList padding rfl
  | _ => .fail "invalid readout loop iterator"

open Lean Elab Term

private partial def zeta (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ value body _ => zeta (body.instantiate1 value)
  | other => other

private def usesMonad (e : Expr) (projection : Name) : Bool :=
  e.isAppOf projection && e.appArg!.isConstOf ``Circuit.instMonad

private def bind? (e : Expr) : Option (Expr × Expr × Expr) := do
  guard (e.isAppOfArity ``Bind.bind 6)
  let args := e.getAppArgs
  guard (usesMonad args[1]! ``Monad.toBind)
  let .lam _ _ body _ := args[5]!.consumeMData | none
  return (args[3]!, args[4]!.consumeMData, body)

private def pure? (e : Expr) : Option Expr := do
  guard (e.isAppOfArity ``Pure.pure 4)
  let inst := e.getAppArgs[1]!
  guard (inst.isAppOf ``Applicative.toPure && usesMonad inst.appArg! ``Monad.toApplicative)
  return e.appArg!.consumeMData

/-- The only use of the incoming array and measured values must be the
    final yield of exactly those values, in order. Remove the accumulator
    and all binders except the iteration variable from the emitted code. -/
private partial def actions? (e acc : Expr) (depth : Nat) (rev : List Expr) :
    Option (List Expr) := do
  let e := zeta e
  if let some (_, action, tail) := bind? e then
    guard (!(List.range depth).any (action.hasLooseBVar ·))
    let mut next := acc.liftLooseBVars 0 1
    let mut step := action.lowerLooseBVars depth depth
    if action.isAppOfArity ``measure 2 then
      step := mkAppN (mkConst ``observe) step.getAppArgs
      next := mkApp3 (mkConst ``Array.push [.zero]) (mkConst ``Bool) next (mkBVar 0)
    else
      guard ([``gate, ``cx, ``applyGate, ``barrier, ``reset].any (action.isAppOf ·))
    actions? tail next (depth+1) (step :: rev)
  else
    let value ← pure? e
    guard (value.isAppOf ``ForInStep.yield && value.appArg! == acc)
    return rev.reverse

private def standardIterator (inst : Expr) : Bool :=
  inst.isAppOf ``instForInOfForIn' &&
    [``Vector.instForIn'InferInstanceMembershipOfMonad, ``Array.instForIn'InferInstanceMembershipOfMonad,
     ``List.instForIn'InferInstanceMembershipOfMonad, ``Std.Legacy.Range.instForIn'NatInferInstanceMembershipOfMonad].any
      (usesMonad inst.appArg! ·)

private def projection? (body : Expr) : Option Expr := do
  let result ← pure? (zeta body)
  guard (result.isAppOfArity ``Vector.ofFn 3)
  let .lam _ _ get _ := result.appArg!.consumeMData | none
  guard (get.isAppOfArity ``Array.getD 4)
  let args := get.getAppArgs
  guard (args[1]! == mkBVar 1 && args[2]!.isAppOf ``Fin.val && args[2]!.appArg! == mkBVar 0)
  guard (args[3]!.isConstOf ``Bool.false || args[3]!.isConstOf ``Bool.true)
  return args[3]!

private partial def rewrite? (expr : Expr) : Option Expr := do
  let term := match expr with
    | .letE _ _ value body _ =>
      if value.isAppOf ``List.toArray then body.instantiate1 value else expr
    | _ => expr
  let (out, action, tail) ← bind? term.consumeMData
  if action.isAppOfArity ``measure 2 && !tail.hasLooseBVar 0 then
    let args := action.getAppArgs
    let rest := (tail.lowerLooseBVars 1 1).replace rewrite?
    return mkApp4 (mkConst ``discardThen) out args[0]! args[1]! rest
  guard (action.isAppOfArity ``ForIn.forIn 8 && action.getAppFn.constLevels! == [.zero,.zero,.zero,.zero])
  let args := action.getAppArgs
  guard (standardIterator args[3]!)
  guard (args[6]!.isAppOf ``List.toArray && args[6]!.appArg!.isAppOf ``List.nil)
  guard (out.isAppOfArity ``Vector 2 && out.getAppArgs[0]!.isConstOf ``Bool)
  let padding ← projection? tail
  let .lam name ty (.lam _ _ body _) bi := args[7]!.consumeMData | none
  let steps ← actions? body (mkBVar 0) 1 []
  let kind := mkApp (mkConst ``Circuit) (mkConst ``Unit)
  let code := steps.foldr (fun op rest => mkApp3 (mkConst ``List.cons [.zero]) kind op rest)
    (mkApp (mkConst ``List.nil [.zero]) kind)
  return mkAppN (mkConst ``record)
    #[args[1]!, args[2]!, args[3]!, out.appArg!, args[5]!, .lam name ty code bi, padding]

@[term_elab Lean.Parser.Term.«do»] def elabCircuit : TermElab := fun stx expected? => do
  let some expected := expected? | throwUnsupportedSyntax
  unless expected.isAppOf ``Circuit do throwUnsupportedSyntax
  unless (stx.find? (·.isOfKind ``Lean.Parser.Term.doFor)).isSome do throwUnsupportedSyntax
  -- Resolve auto-parameters (notably the source sites) before testing for
  -- dependencies. Leave postponed terms to Lean's normal elaborator.
  let value ← try withoutErrToSorry <| Term.withSynthesize (Term.elabDo stx expected?)
              catch _ => throwUnsupportedSyntax
  let expr ← instantiateMVars value
  let result := expr.replace rewrite?
  if result == expr then throwUnsupportedSyntax
  return result

end LLVQM.ReadoutLoop
