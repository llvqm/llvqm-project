import LLVQM.Optimize

/-! Exact lowering of each basic block for the Kingston Composer profile.
    Gate decompositions adapted from LLVQM's OpenQASM target (Apache-2.0). -/
namespace LLVQM.OpenQASM

namespace Kingston

/-- Keep exact angles until the entire decomposition has been chosen. -/
inductive Inst where
  | gate (call : IR.Call)
  | barrier (wires : List Nat)

def Inst.emit : Inst → Result Op
  | .barrier wires => .ok ⟨"barrier", wires, [], 0⟩
  | .gate c => do
    let op : Op := ⟨c.gate.name, c.wires, c.args.map IR.Angle.render, 0⟩
    -- The verified operator must be the one read from the serialized IR.
    unless (← op.asCall []) = c do throw "target gate serialization mismatch"
    return op

def single (g : Gate) (q : Nat) : Inst := .gate ⟨g, [], [q]⟩
def rotation (g : Gate) (a : IR.Angle) (q : Nat) : Inst := .gate ⟨g, [a], [q]⟩

def cx (a b : Nat) : List Inst := [.gate ⟨.cx, [], [a,b]⟩, .barrier [a,b]]
def phase (t : IR.Angle) (q : Nat) : List Inst :=
  [rotation .rz (scaleAngle (-2) t) q, rotation .p (scaleAngle 2 t) q]

def ccx (a b c : Nat) : List Inst :=
  [single .h c] ++ cx b c ++ [single .tdg c] ++ cx a c ++ [single .t c] ++
  cx b c ++ [single .tdg c] ++ cx a c ++ [single .t b, single .t c, single .h c] ++
  cx a b ++ [single .t a, single .tdg b] ++ cx a b

def decompose (n : Nat) (g : Gate) (args : List IR.Angle) (wires : List Nat) :
    Result (List Inst) := do
  if [Gate.id,.x,.y,.z,.h,.s,.sdg,.t,.tdg,.sx,.rx,.ry,.rz,.p,.cx,.cz,.swap].contains g then
    return [.gate ⟨g,args,wires⟩]
  let half := scaleAngle (1/2)
  let neg := scaleAngle (-1/2)
  match g, args, wires with
  | .cp, [t], [a,b] =>
    return [rotation .p (half t) a,rotation .p (half t) b] ++ cx a b ++
      [rotation .p (neg t) b] ++ cx a b
  | .ccx, [], [a,b,c] => return ccx a b c
  | .cswap, [], [c,a,b] => return cx a b ++ ccx c b a ++ cx a b
  | .cy, [], [a,b] => return [single .sdg b] ++ cx a b ++ [single .s b]
  | .ch, [], [a,b] =>
    return [rotation .ry (IR.Angle.closed 0 (1/4)) b] ++ cx a b ++
      [rotation .ry (IR.Angle.closed 0 (-1/4)) b]
  | .crx, [t], [a,b] | .cry, [t], [a,b] | .crz, [t], [a,b] =>
    let axis := if g == .cry then Gate.ry else Gate.rz
    let h := if g == .crx then [single .h b] else []
    return h ++ [rotation axis (half t) b] ++ cx a b ++ [rotation axis (neg t) b] ++ cx a b ++ h
  | .cu, [t,f,l,gamma], [a,b] =>
    return [rotation .p (addAngle (addAngle gamma (half f)) (half l)) a,
      rotation .rz (addAngle (half l) (neg f)) b] ++ cx a b ++
      [rotation .rz (addAngle (neg l) (neg f)) b, rotation .ry (neg t) b] ++ cx a b ++
      [rotation .ry (half t) b, rotation .rz f b]
  | .gphase, [t], [] =>
    if n == 0 then throw "global phase requires a wire on this target"
    return phase t 0
  | .u, [t,f,l], [q] | .u3, [t,f,l], [q] =>
    let extra := if g == .u3 then phase (neg (addAngle (addAngle t f) l)) q else []
    return extra ++ [rotation .p l q, rotation .ry t q, rotation .p f q]
  | _, _, _ => throw s!"unsupported target operation {g.name}"

def reduce (g : Gate) (args : List (Rat × Rat)) : List IR.Angle :=
  args.mapIdx fun i x => IR.Angle.closed x.1 (IR.reducePi g i x.2)

/-- Composer exports retain synchronization after a synthesized CX. In a
native build these markers would split a single coherent expansion. Explicit
source barriers bypass this filter in realize. -/
def generated (keep : Bool) (code : List Inst) : List Inst :=
  if keep then code else code.filter fun inst => match inst with
    | .gate _ => true
    | .barrier _ => false

end Kingston

open Kingston

def realize (n : Nat) (env : List (String × (Rat × Rat)))
    (params : List String) (op : Op) (barriers := true) : Result (List Op) := do
  if ["measure","barrier","reset"].contains op.name then return [op]
  let c ← op.asCall params
  unless c.wires.all (· < n) && c.wires.Nodup do throw "invalid target operands"
  let args ← c.args.mapM (IR.coefficients env)
  let code ← decompose n c.gate (reduce c.gate args) c.wires
  (generated barriers code).mapM Inst.emit

def Kingston.lowerBlock (n : Nat) (env : List (String × (Rat × Rat)))
    (params : List String) (b : Block) (barriers := true) : Result Block := do
  let chunks ← b.ops.mapM (realize (barriers := barriers) n env params)
  return {b with ops := chunks.flatten}

def kingston (p : Checked) (bindings : IR.Bindings) (barriers := true) : Result Checked := do
  let c := p.flow
  let model : IR.Program := { (← c.coefficients.model) with params := c.params }
  unless decide model.Standard do throw "target requires the standard coefficient model"
  let env ← IR.environment model bindings
  c.checkStage (some env)
  let blocks ← c.blocks.mapM (lowerBlock (barriers := barriers) c.qubits env c.params)
  Flow.validate {c with blocks, params := [], coefficients := {}}

end LLVQM.OpenQASM
