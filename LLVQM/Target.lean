import LLVQM.Optimize

/-! Exact lowering of each basic block for the Kingston Composer profile.
    Gate decompositions adapted from LLVQM's OpenQASM target (Apache-2.0). -/
namespace LLVQM.OpenQASM

private def single (g : String) (q : Nat) : Op := ⟨g, [q], [], 0⟩
private def turn (g : String) (a : IR.Angle) (q : Nat) : Op :=
  ⟨g, [q], [a.render], 0⟩

private def realize (n : Nat) (env : List (String × (Rat × Rat)))
    (params : List String) (op : Op) : Result (List Op) := do
  if ["measure","barrier","reset"].contains op.name then return [op]
  let call ← op.asCall params
  let mut args := #[]
  for a in call.args, i in [:call.args.length] do
    let (rad,k) ← IR.coefficients env a
    args := args.push (IR.Angle.closed rad (IR.reducePi call.gate i k))
  if ["id","x","y","z","h","s","sdg","t","tdg","sx","rx","ry","rz","p","cx","cz","swap"].contains op.name then
    return [{op with angles := args.toList.map IR.Angle.render}]
  let cx := fun a b => [Op.mk "cx" [a,b] [] 0, Op.mk "barrier" (List.range n) [] 0]
  let half := scaleAngle (1/2)
  let neg := scaleAngle (-1/2)
  let phase := fun a => [turn "rz" (scaleAngle (-2) a) 0, turn "p" (scaleAngle 2 a) 0]
  let ccx := fun a b c =>
    [single "h" c] ++ cx b c ++ [single "tdg" c] ++ cx a c ++ [single "t" c] ++
    cx b c ++ [single "tdg" c] ++ cx a c ++ [single "t" b, single "t" c, single "h" c] ++
    cx a b ++ [single "t" a, single "tdg" b] ++ cx a b
  match call.gate, args.toList, op.wires with
  | .cp, [t], [a,b] =>
    return [turn "p" (half t) a,turn "p" (half t) b] ++ cx a b ++ [turn "p" (neg t) b] ++ cx a b
  | .ccx, [], [a,b,c] => return ccx a b c
  | .cswap, [], [c,a,b] => return cx a b ++ ccx c b a ++ cx a b
  | .cy, [], [a,b] => return [single "sdg" b] ++ cx a b ++ [single "s" b]
  | .ch, [], [a,b] =>
    return [turn "ry" (IR.Angle.closed 0 (1/4)) b] ++ cx a b ++ [turn "ry" (IR.Angle.closed 0 (-1/4)) b]
  | .crx, [t], [a,b] | .cry, [t], [a,b] | .crz, [t], [a,b] =>
    let axis := if call.gate == .cry then "ry" else "rz"
    let h := if call.gate == .crx then [single "h" b] else []
    return h ++ [turn axis (half t) b] ++ cx a b ++ [turn axis (neg t) b] ++ cx a b ++ h
  | .cu, [t,f,l,g], [a,b] =>
    return [turn "p" (addAngle (addAngle g (half f)) (half l)) a,
      turn "rz" (addAngle (half l) (neg f)) b] ++ cx a b ++
      [turn "rz" (addAngle (neg l) (neg f)) b, turn "ry" (neg t) b] ++ cx a b ++
      [turn "ry" (half t) b, turn "rz" f b]
  | .gphase, [t], [] =>
    if n == 0 then throw "global phase requires a wire on this target"
    return phase t
  | .u, [t,f,l], [q] | .u3, [t,f,l], [q] =>
    let extra := if call.gate == .u3 then phase (neg (addAngle (addAngle t f) l)) else []
    return extra ++ [turn "p" l q, turn "ry" t q, turn "p" f q]
  | _, _, _ => throw s!"unsupported target operation {op.name}"

def kingston (p : Checked) (bindings : IR.Bindings) : Result Checked := do
  let c := p.flow
  let model : IR.Program := { (← c.coefficients.model) with params := c.params }
  unless decide model.Standard do throw "target requires the standard coefficient model"
  let env ← IR.environment model bindings
  let blocks ← c.blocks.mapM fun b => do
    let chunks ← b.ops.mapM (realize c.qubits env c.params)
    return {b with ops := chunks.flatten}
  Flow.validate {c with blocks, params := [], coefficients := {}}

end LLVQM.OpenQASM
