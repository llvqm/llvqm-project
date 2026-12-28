import Driver.QasmExpr

/-! Finite expansion of OpenQASM gate definitions, broadcast, modifiers
and phase corrections. Keep the global phase when adding controls. -/
namespace LLVQM.CLI.OpenQasm
open Lean

structure Applied where
  name : String
  q : Array Nat
  args : Array Affine := #[]
  deriving Inhabited

def applied (name : String) (wires : Array Nat) (args : Array Affine := #[]) : Applied := ⟨name,wires,args⟩

def Applied.json (a : Applied) (aliases : Json := .null) : Json :=
  instruction a.name a.q (a.args.map (·.render aliases))

def normalize (name : String) (q : Array Nat) (xs : Array Affine) (fromQpy := false) :
    IO (Array Applied) := do
  let g := match name with
    | "u" => "U" | "cnot" | "CX" => "cx" | "phase" | "u1" => "p" | "cphase" => "cp"
    | "u2" => if fromQpy then "U" else "u3"
    | _ => name
  let args := if name == "u2" then #[Affine.pi (1/2)] ++ xs else xs
  let some gate := LLVQM.Gate.all.find? (·.name == g) | fail s!"unsupported gate {g}"
  require (q.size == gate.arity && args.size == gate.parameters) s!"wrong arity or parameter count for {name}"
  if (g == "U" || g == "u3") && !fromQpy then
    let off ← if g == "U" then args[0]!.scale (1/2) else do (← args[1]!.plus args[2]!).scale (-1/2)
    return #[applied "gphase" #[] #[off], applied "U" q args]
  if name == "CX" then return #[applied "p" #[q[0]!] #[.pi (1/2)], applied "cx" q]
  return #[applied g q args]

def inverse (a : Applied) : IO (Array Applied) := do
  if a.name == "sx" then return #[applied "rx" a.q #[.pi (-1/2)], applied "gphase" #[] #[.pi (-1/4)]]
  let g := match a.name with
    | "s" => "sdg" | "sdg" => "s" | "t" => "tdg" | "tdg" => "t" | _ => a.name
  let args ← a.args.mapM (·.scale (-1))
  return #[applied g a.q (if g == "U" || g == "cu" then args.swapIfInBounds 1 2 else args)]

private def phase (qs : Array Nat) (arg : Affine) : IO (Array Applied) := do
  if qs.size <= 2 then return #[applied #["gphase","p","cp"][qs.size]! qs #[arg]]
  require (qs.size <= 13) "controlled phase expansion exceeds budget"
  let mut result := #[]
  for k in [1:qs.size+1] do
    let theta ← arg.scale ((if k%2 == 0 then -1 else 1) / (2:Rat)^(qs.size-1))
    let mut ix := Array.range k
    repeat
      let last := qs[ix.back!]!
      let mut parity := #[]
      for i in ix.pop do parity := parity.push (applied "cx" #[qs[i]!,last])
      result := result ++ parity ++ #[applied "p" #[last] #[theta]] ++ parity.reverse
      let mut i := k
      while i > 0 && ix[i-1]! == qs.size - k + i - 1 do i := i-1
      if i == 0 then break
      let start := ix[i-1]! + 1
      for j in [i-1:k] do ix := ix.set! j (start + j - (i-1))
  return result

partial def controlled (outer : Array Nat) (a : Applied) : IO (Array Applied) := do
  let g := a.name
  let args := a.args
  if g == "id" then return #[]
  if g == "gphase" then return ← phase outer args[0]!
  let qs := outer ++ a.q
  if outer.size == 1 then
    let direct := match g with
      | "cx" => "ccx"
      | "x" | "y" | "z" | "h" | "p" | "rx" | "ry" | "rz" | "swap" => "c" ++ g
      | _ => ""
    if !direct.isEmpty then return #[applied direct qs args]
  if g == "x" && outer.size == 2 then return #[applied "ccx" qs]
  if ["s","sdg","t","tdg","z","cz"].contains g then
    let k : Rat := match g with
      | "s" => 1/2 | "sdg" => -1/2 | "t" => 1/4 | "tdg" => -1/4 | _ => 1
    return ← phase qs (.pi k)
  if g == "p" || g == "cp" then return ← phase qs args[0]!
  let controls := qs.pop
  let target := #[qs.back!]
  let h := #[applied "h" target]
  if ["x","cx","ccx"].contains g then return h ++ (← phase qs (.pi 1)) ++ h
  if ["h","ch"].contains g then
    return (← phase qs (.pi 1)) ++ (← controlled controls (applied "ry" target #[.pi (1/2)]))
  if ["sx","y","cy"].contains g then
    let k : Rat := if g == "sx" then 1/2 else 1
    let op := applied (if g == "sx" then "rx" else "ry") target #[.pi k]
    return (← phase controls (.pi (k/2))) ++ (← controlled controls op)
  if ["swap","cswap"].contains g then
    let ab ← controlled controls (applied "x" target)
    let ba ← controlled (controls.pop.push qs.back!) (applied "x" #[controls.back!])
    return ab ++ ba ++ ab
  if ["U","cu"].contains g then
    let extra ← if g == "cu" then phase controls args[3]! else pure #[]
    return extra ++ (← phase qs args[2]!) ++ (← controlled controls (applied "ry" target #[args[0]!])) ++
      (← phase qs args[1]!)
  if ["rz","crz","rx","crx","ry","cry"].contains g then
    let before := if g.endsWith "z" then #[] else if g.endsWith "x" then h else #[applied "sdg" target] ++ h
    let after := if g.endsWith "z" then #[] else if g.endsWith "x" then h else h ++ #[applied "s" target]
    return before ++ (← phase controls (← args[0]!.scale (-1/2))) ++ (← phase qs args[0]!) ++ after
  fail s!"unsupported controlled gate {g}"

abbrev Bank := Std.HashMap String (Array Nat)
abbrev Budget := IO.Ref Nat

def spend (budget : Budget) (n : Nat) : IO Unit := do
  let left ← budget.get
  require (n <= left) "OpenQASM expansion limit exceeded"
  budget.set (left-n)

def refs (bank : Bank) (env : Env) (w : Words) : IO (Array Nat) := do
  let (name,index) ← address w
  let some group := bank[name]? | fail s!"undeclared register {name}"
  if index.isEmpty then return group
  let i ← integer env index
  require (i >= 0 && i.toNat < group.size) s!"invalid address {name}[{i}]"
  return #[group[i.toNat]!]

structure Definitions where
  gates : Std.HashMap String Node := {}
  constants : Env := {}
  fromQpy : Bool := false
  deriving Inhabited

private def applyModifier (budget : Budget) (ops : Array Applied) (kind : String)
    (count : Int) (wires : Array Nat) : IO (Array Applied) := do
  if kind == "inv" || kind == "pow" then
    let n := if kind == "inv" then -1 else count
    let body ← if n < 0 then ops.reverse.flatMapM inverse else pure ops
    if body.isEmpty then return #[]
    spend budget (body.size * n.natAbs)
    let mut result := #[]
    for _ in [:n.natAbs] do result := result ++ body
    return result
  let flip := if kind == "negctrl" then wires.map fun j => applied "x" #[j] else #[]
  let mut converted := flip
  for item in ops do
    let seq ← controlled wires item
    spend budget seq.size
    converted := converted ++ seq
  return converted ++ flip

partial def gates (defs : Definitions) (budget : Budget) (qs : Bank) (env : Env)
    (h : Words) (active : List String := []) : IO (Array Applied) := do
  spend budget 1
  let pieces ← split h "@"
  require (!pieces.isEmpty) invalid
  let app ← call pieces.back!
  let args ← app.args.mapM (eval env)
  let wires ← app.wires.mapM (refs qs env)
  let size := wires.foldl (fun n ws => max n ws.size) 1
  require (wires.all fun ws => ws.size == 1 || ws.size == size) "incompatible register broadcast"
  let mut result := #[]
  for i in [:size] do
    let mut q := wires.map (fun ws => ws[i%ws.size]!)
    require ((Std.HashSet.ofArray q).size == q.size) "repeated OpenQASM operand"
    let mut mods := #[]
    for m in pieces.pop do
      let kind := get m 0
      require (["inv","pow","ctrl","negctrl"].contains kind) "unsupported gate modifier"
      let mut n : Int := 1
      if m.size > 1 then
        require (kind != "inv" && m[1]! == "(" && (← afterGroup m 1) == m.size) invalid
        n ← integer env (m.extract 2 (m.size-1))
      else require (kind != "pow") "expected an integer power"
      if kind == "ctrl" || kind == "negctrl" then
        require (n >= 1 && n.toNat <= q.size) "invalid control count"
        mods := mods.push (kind, n, q.extract 0 n.toNat)
        q := q.extract n.toNat q.size
      else mods := mods.push (kind,n,#[])
    let mut body := #[]
    if let some d := defs.gates[app.name]? then
      require (!active.contains app.name && active.length < 256) "recursive gate definition"
      let formal ← call (d.head.extract 1 d.head.size)
      require (formal.args.size == args.size && formal.wires.size == q.size) "wrong gate argument count"
      let mut locals : Bank := {}
      let mut values := defs.constants
      for w in formal.wires, j in q do
        let #[name] := w | fail invalid
        locals := locals.insert (← nameOf name) #[j]
      for p in formal.args, arg in args do
        let #[name] := p | fail invalid
        values := values.insert (← nameOf name) {arg with integral := false}
      for inner in d.body do
        require (!["if","for","while","gate","reset","barrier","measure"].contains inner.kind) "unsupported gate body"
        body := body ++ (← gates defs budget locals values inner.head (app.name :: active))
    else body ← normalize app.name q args defs.fromQpy
    for (kind,n,w) in mods.reverse do body ← applyModifier budget body kind n w
    spend budget body.size
    result := result ++ body
  return result

end LLVQM.CLI.OpenQasm
