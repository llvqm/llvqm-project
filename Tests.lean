import LLVQM
import LLVQM.Control.Lower
import LLVQM.Control.Backend
import LLVQM.Control.Device
import LLVQM.Warnings
import LLVQM.Placement
import LLVQM.Target.Phase
import LLVQM.Target.Kingston
import LLVQM.Target.Forte
import LLVQM.Target.H2
import LLVQM.Target.Transport

open LLVQM

-- Keep the gate count used in the verification guide tied to the enumeration.
example : Gate.all.length = 29 ∧ Gate.all.Nodup := by decide
example (g : Gate) : g ∈ Gate.all := by cases g <;> simp [Gate.all]

private def requireTest (b : Bool) (msg : String) : IO Unit := do
  unless b do throw (IO.userError msg)

private inductive Flag where
  | low | high
  deriving BEq

private instance : Readout Flag where
  width := 1
  encode a := #v[a == .high]
  decode v := some (if v[0] then .high else .low)

private def adaptive : Circuit (Option Bool × Bool) := do
  let a ← qubit
  let b ← qubit
  let c ← qubit
  let d ← qubit
  gate h a
  gate h b
  gate h c
  let left ← measure a
  let right ← measure b
  let r : Option Bool ← if left != right then do
    let bit ← measure c
    if bit then gate x d
    pure (some bit)
  else pure none
  return (r, ← measure d)

private def wide (n : Nat) : Circuit (Vector Bool n) := do
  let qs ← (Vector.range n).mapM fun _ => qubit
  measureAll qs

private def collected (n : Nat) : Circuit (Vector Bool n) := do
  let qs ← (Vector.range n).mapM fun _ => qubit
  let mut values := #[]
  for q in qs do
    values := values.push (← measure q)
  return Vector.ofFn fun i => values.getD i.val false

private def syndrome (rounds : Nat) : Circuit (Vector Bool (2 * rounds)) := do
  let a ← qubit
  let b ← qubit
  let mut values := #[]
  for _ in [:rounds] do
    values := values.push (← measure a)
    values := values.push (← measure b)
    reset a
    reset b
  return Vector.ofFn fun i => values.getD i.val false

private def ignored (n : Nat) : Circuit Bool := do
  let qs ← (Vector.range n).mapM fun _ => qubit
  let last ← qubit
  for q in qs do
    let _ ← measure q
  measure last

private def projected : Circuit (Vector Bool 4) := do
  let a ← qubit
  let b ← qubit
  gate h a
  gate h b
  measureWith #v[a, b] fun bits => #v[bits[1], .fixed true, bits[0], bits[1]]

open Lean Elab Command in
/-- Elaborate a definition as `Fast.f`, and as `Slow.f` without looking for recorded blocks. -/
elab "both " c:command : command => do
  for (name, plain) in [(`Fast,false), (`Slow,true)] do
    elabCommand (← `(namespace $(mkIdent name)))
    withScope (fun s => {s with opts := s.opts.setBool ReadoutLoop.inside plain}) (elabCommand c)
    elabCommand (← `(end $(mkIdent name)))

both def parity (a b s : Qubit) : Circuit Unit := do
  cx a s
  cx b s

both def check (a b s : Qubit) : Circuit Bool := do
  parity a b s
  let bit ← measure s
  reset s
  return bit

both def correct (q : Qubit) : Circuit Unit := do
  if ← measure q then gate .x q

both def invert (q : Qubit) : Circuit Bool := do
  return !(← measure q)

both def nested (r d : Nat) : Circuit (Vector Bool (r*(d-1))) := do
  let qs ← (Vector.range d).mapM fun _ => qubit
  let s ← qubit
  let _ ← measure s
  let mut seen : Array Bool := #[]
  let mut k := 0
  for _ in [:r] do
    for i in [:d-1] do
      if h : i + 1 < d then
        cx qs[i] s
        cx qs[i+1] s
        seen := seen.push (← measure s)
        reset s
      k := k + i
    unless k % 2 == 0 do gate .x s
  return Vector.ofFn fun i => seen.getD i.val false

both def consecutive (r d : Nat) : Circuit (Vector Bool (2*r*(d-1)+d)) := do
  let qs ← (Vector.range d).mapM fun _ => qubit
  let mut seen : Array Bool := #[]
  for _ in [:r] do
    let s ← qubit
    for i in [:d-1] do
      if h : i + 1 < d then seen := seen.push (← check qs[i] qs[i+1] s)
  for q in qs do gate .h q
  for i in List.range (r*(d-1)) do
    if h : 0 < d then
      unless i % 3 == 1 do parity qs[0] qs[d-1] ⟨d⟩
    seen := seen.push (← measure ⟨d⟩)
  let data ← measureAll qs
  return Vector.ofFn (n := 2*r*(d-1)) (fun i => seen.getD i.val true) ++ data

both def short (n m : Nat) : Circuit (Vector Bool m) := do
  let q ← qubit
  let mut seen : Array Bool := #[]
  for i in [:n] do
    if i == 9 then break
    gate .h q
    seen := seen.push (← measure q)
  let _ ← measure q
  return Vector.ofFn fun i => seen.getD i.val true

both def last (n : Nat) : Circuit Bool := do
  let q ← qubit
  let mut bit := true
  for _ in [:n] do
    gate .h q
    bit ← measure q
  gate .x q
  return bit

/-! Each of the following uses a measured value. -/

both def condition (n : Nat) : Circuit (Vector Bool n) := do
  let q ← qubit
  let mut seen : Array Bool := #[]
  for _ in [:n] do
    if seen.getD 0 false then gate .x q
    seen := seen.push (← measure q)
  return Vector.ofFn fun i => seen.getD i.val false

both def operand (n : Nat) : Circuit (Vector Bool n) := do
  let qs ← (Vector.range 2).mapM fun _ => qubit
  let mut seen : Array Bool := #[]
  for _ in [:n] do
    let bit ← measure qs[0]
    gate .x (if bit then qs[1] else qs[0])
    seen := seen.push bit
  return Vector.ofFn fun i => seen.getD i.val false

both def angle (n : Nat) : Circuit (Vector Bool n) := do
  let q ← qubit
  let mut seen : Array Bool := #[]
  for _ in [:n] do
    let bit ← measure q
    applyGate .rz [q] [if bit then "pi/2" else "pi/4"]
    seen := seen.push bit
  return Vector.ofFn fun i => seen.getD i.val false

both def bound (n : Nat) : Circuit (Vector Bool n) := do
  let q ← qubit
  let mut seen : Array Bool := #[]
  for _ in [:n] do
    seen := seen.push (← measure q)
    for _ in [:(seen.filter id).size] do gate .x q
  return Vector.ofFn fun i => seen.getD i.val false

both def helper (n : Nat) : Circuit (Vector Bool n) := do
  let q ← qubit
  let mut seen : Array Bool := #[]
  for _ in [:n] do
    correct q
    seen := seen.push (← measure q)
  return Vector.ofFn fun i => seen.getD i.val false

both def negated (n : Nat) (inside : Bool) : Circuit (Vector Bool n) := do
  let q ← qubit
  let mut seen : Array Bool := #[]
  for _ in [:n] do
    seen := seen.push (← if inside then invert q else measure q)
  return Vector.ofFn fun i => !(seen.getD i.val false)

both def conjunction (n : Nat) : Circuit (Vector Bool n) := do
  let q ← qubit
  let mut seen : Array Bool := #[]
  for _ in [:n+1] do seen := seen.push (← measure q)
  return Vector.ofFn fun i => seen.getD i.val false && seen.getD (i.val+1) false

both def reversed (n : Nat) : Circuit (Vector Bool n) := do
  let q ← qubit
  let mut seen : Array Bool := #[]
  for _ in [:n] do seen := seen.push (← measure q)
  return Vector.ofFn fun i => seen.getD (n-1-i.val) false

/-- Recording must not change a program, its source sites or its errors. -/
private def testRecorded : IO Unit := do
  let same {α} [Readout α] (name : String) (fast slow : Circuit α) : IO Unit := do
    let text (c : Circuit α) := match compileWithSites c with
      | .ok (p,sites) => p.render ++ (Lean.toJson sites).compress
      | .error e => e
    requireTest (text fast == text slow) s!"recording changed {name}"
  let recorded {α} [Readout α] (name : String) (c : Circuit α) : IO Unit :=
    requireTest ((Compiler.build c).run {remaining := 0, visits := 2}).isOk s!"{name} is not recorded"
  for (r,d) in [(0,3), (1,1), (2,3), (3,3)] do
    same "nested loops" (Fast.nested r d) (Slow.nested r d)
  for (r,d) in [(0,2), (1,2), (1,3), (2,2)] do
    same "consecutive loops" (Fast.consecutive r d) (Slow.consecutive r d)
  for (n,m) in [(0,0), (0,2), (3,2), (3,5), (10,9)] do
    same "padding" (Fast.short n m) (Slow.short n m)
  for n in [0,1,4] do
    same "last bit" (Fast.last n) (Slow.last n)
    same "condition" (Fast.condition n) (Slow.condition n)
    same "operand" (Fast.operand n) (Slow.operand n)
    same "angle" (Fast.angle n) (Slow.angle n)
    same "loop bound" (Fast.bound n) (Slow.bound n)
    same "helper with feedback" (Fast.helper n) (Slow.helper n)
    same "negated output" (Fast.negated n false) (Slow.negated n false)
    same "negated twice" (Fast.negated n true) (Slow.negated n true)
    same "conjunction" (Fast.conjunction n) (Slow.conjunction n)
    same "reversed output" (Fast.reversed n) (Slow.reversed n)
  let .error message := (Compiler.build (Slow.nested 2 3)).run {remaining := 0, visits := 2}
    | throw (IO.userError "continuation visit limit")
  requireTest ((message.splitOn "visit limit").length == 2 && (message.splitOn "Array Bool").length == 2)
    "the limit must name the form of a readout loop"
  recorded "nested" (Fast.nested 10 20)
  recorded "consecutive" (Fast.consecutive 5 10)
  recorded "last" (Fast.last 100)

section Inverted
/-- A readout of bit vectors that does not publish the vector itself. -/
local instance (priority := high) : Readout (Vector Bool 2) where
  width := 2
  encode v := v.map (!·)
  decode v := some (v.map (!·))

private def prepare : Circuit (Vector Qubit 2) := do
  let a ← qubit
  let b ← qubit
  gate .x a
  return #v[a,b]

private def terminalForms : List (Circuit (Vector Bool 2)) :=
  let direct := do measureAll (← prepare)
  let bound := do
    let qs ← prepare
    let a ← measure qs[0]
    let b ← measure qs[1]
    return #v[a,b]
  let loop := do
    let qs ← prepare
    let mut bits := #[]
    for q in qs do
      bits := bits.push (← measure q)
    return Vector.ofFn fun i => bits.getD i.val false
  [direct, bound, direct >>= pure, loop]

/-! Later measurements are recorded with the vector, but do not belong to it. -/

both def leading (n : Nat) : Circuit (Vector Bool 2) := do
  let q ← qubit
  gate .x q
  let mut seen : Array Bool := #[]
  for _ in [:2] do
    seen := seen.push (← measure q)
    gate .x q
  for _ in [:n] do
    gate .h q
    seen := seen.push (← measure q)
    reset q
  return Vector.ofFn fun i => seen.getD i.val false

both def padded (n : Nat) : Circuit (Vector Bool 2) := do
  let q ← qubit
  let mut seen : Array Bool := #[]
  for _ in [:n] do
    gate .h q
    seen := seen.push (← measure q)
    reset q
  return Vector.ofFn fun i => seen.getD i.val true

private def testEncoding : IO Unit := do
  let reference ← IO.ofExcept (compile terminalForms[1]!)
  for c in terminalForms do
    let p ← IO.ofExcept (compile c)
    requireTest (p.render == reference.render) "a terminal vector skipped its encoding"
    for a in [0.25,0.75] do
      for b in [0.25,0.75] do
        let draw := fun i : Nat => if i == 0 then a else b
        let value ← IO.ofExcept (runTyped c draw)
        let bits := (← IO.ofExcept (p.simulate draw)).bits
        -- X makes the first outcome certain, the second wire stays zero.
        requireTest (value == #v[true,false] && bits == [false,true]) "custom vector readout"
  let layout ← IO.ofExcept (compile (do measureWith (← prepare) fun bits => #v[.fixed true, bits[0]]))
  requireTest ((← IO.ofExcept (layout.simulate fun _ => 0.5)).bits == [false,false]) "fixed bit encoding"
  let same (name : String) (fast slow : Circuit (Vector Bool 2)) : IO Unit := do
    requireTest ((← IO.ofExcept (compile fast)).render == (← IO.ofExcept (compile slow)).render)
      s!"recording changed {name} with a custom readout"
    for r in [0.25,0.75] do
      let value ← IO.ofExcept (runTyped fast fun _ => r)
      let bits := (← IO.ofExcept ((← IO.ofExcept (compile fast)).simulate fun _ => r)).bits
      requireTest (value.toList.map (!·) == bits) s!"{name} with a custom readout"
  for n in [0,1,3] do
    same "leading bits" (Fast.leading n) (Slow.leading n)
    same "padding" (Fast.padded n) (Slow.padded n)
  let long ← IO.ofExcept (compile (Fast.leading 40))
  requireTest ((← IO.ofExcept (long.simulate fun _ => 0.5)).bits == [false,true]) "unpublished measurements"
  let malformed : Circuit (Vector Bool 2) := .recorded [(⟨"measure",[0,1],[],0⟩,nowhere)] false rfl
  requireTest (!(compile (prepare >>= fun _ => malformed)).isOk) "measurement with two operands"
end Inverted

private def testPlacement : IO Unit := do
  let c : Circuit (Vector Bool 2) := do
    let a ← qubit
    let b ← qubit
    gate x a
    cx a b
    gate x a
    measureAll #v[a,b]
  let p ← IO.ofExcept (compile c)
  let q ← IO.ofExcept (Placement.place p "reverse-cx" "1" [1,0] 2)
  requireTest (q.flow.blocks[0]!.ops[1]!.wires == [1,0]) "reverse CX placement"
  let placed ← IO.ofExcept q.flow.validate
  requireTest ((← IO.ofExcept (placed.simulate fun _ => 0.5)).bits == [false,true])
    "placement changed logical output"
  requireTest (!(Placement.place p "reverse-cx" "1" [0,0] 2).isOk) "duplicate placement"
  requireTest (!(Placement.place p "reverse-cx" "1" [0,2] 2).isOk) "placement out of bounds"
  let a ← IO.ofExcept (compile adaptive)
  let layout := [4,2,1,3]
  let table := List.replicate a.flow.blocks.size layout
  requireTest (!(Placement.place a "sparse" "1" layout 5 (some (table.set 0 [1,2,3,4]))).isOk)
    "inconsistent join"
  let b ← IO.ofExcept (Placement.place a "sparse" "1" layout 5 (some table))
  let pp ← IO.ofExcept b.flow.validate
  let aa ← IO.ofExcept (a.simulate fun _ => 0.25)
  let bb ← IO.ofExcept (pp.simulate fun _ => 0.25)
  requireTest (aa.bits == bb.bits && aa.state.draws == bb.state.draws) "sparse adaptive layout"

private def testPath (samples : Array Float) (expected : Option Bool × Bool) : IO Unit := do
  let draw := fun i => samples[i]?.getD (0.0 / 0.0)
  let p ← IO.ofExcept (compile adaptive)
  let q ← IO.ofExcept (readIR p.render)
  let result ← IO.ofExcept (q.simulate draw)
  requireTest (result.state.draws == samples.size) "wrong number of samples"
  requireTest (result.bits == Readout.bits expected) "unexpected raw output"
  let typed ← IO.ofExcept (runTyped adaptive draw)
  requireTest (typed == expected) "typed readout"

private def testPhysical : IO Unit := do
  let check := Target.Exact.verify 2
  let h : Op := ⟨"h",[0],[],0⟩
  let cx : Op := ⟨"cx",[1,0],[],0⟩
  let ops := Target.Kingston.h 0
  discard <| IO.ofExcept (check h ops (Target.Phase.pi (1/4)))
  requireTest (!(check h ops Target.Phase.zero).isOk) "relative phase changed"
  requireTest (!(check h (Target.Kingston.exactH 1) Target.Phase.zero).isOk) "foreign wire"
  requireTest (!(check cx (Target.Kingston.cx false 0 1) Target.Phase.zero).isOk) "reversed CX"
  for alt in [true,false] do
    let b := Target.Kingston.backend alt
    discard <| IO.ofExcept (Target.Native.raw b 2 [h,cx,⟨"swap",[0,1],[],0⟩])
    for i in [:8] do
      discard <| IO.ofExcept (Target.Native.scalar b 2 0 (Target.Phase.pi ((i : Rat) / 4)))

/-- A strategy cannot change the operator, its scalar or the order of
    pulses that do not commute. -/
private def testMerge : IO Unit := do
  let x : Op := ⟨"x",[0],[],0⟩
  let cz : Op := ⟨"cz",[0,1],[],0⟩
  let sx : Op := ⟨"sx",[0],[],0⟩
  let attempt (ops : List Op) (step : Target.Merge.Step) :=
    let last := ops.length - 1
    Target.Merge.run 2 (fun tape _ => if tape.length = last then some step else none) 9
      ⟨[],ops.zipIdx.map (fun (op, i) => ⟨op,i,{i}⟩),Target.Phase.zero⟩
  requireTest (attempt [x,x] ⟨[0],1,[],Target.Phase.zero⟩).isOk "two equal pulses cancel"
  requireTest (!(attempt [sx,sx] ⟨[0],1,[],Target.Phase.zero⟩).isOk) "pulse dropped"
  requireTest (attempt [sx,sx] ⟨[0],1,[x],Target.Phase.zero⟩).isOk "two half pulses"
  requireTest (!(attempt [sx,sx] ⟨[0],1,[x],Target.Phase.pi 1⟩).isOk) "wrong scalar"
  requireTest (!(attempt [x,cz,x] ⟨[0],2,[],Target.Phase.zero⟩).isOk) "pulse moved across a CZ"
  requireTest (attempt [x,⟨"x",[1],[],0⟩,x] ⟨[0],2,[],Target.Phase.zero⟩).isOk "pulse on another wire"
  -- The scalar of a run is recorded between -π and π.
  let b := Target.Forte.backend false
  let d ← IO.ofExcept (Target.Native.raw b 1 [⟨"tdg",[0],[],0⟩])
  let some short := Target.Native.shorten b 1 d | throw (IO.userError "joined pulses")
  requireTest (short.amount.render == "-pi/8") "small scalar"

private def testForte : IO Unit := do
  let b := Target.Forte.backend false
  let u := Op.mk "cx" [0,1] [] 0
  let xs ← IO.ofExcept (b.expand u)
  discard <| IO.ofExcept (Target.Exact.verify 2 u xs (Target.Phase.pi (-1/4)))
  requireTest (!(Target.Exact.verify 2 u xs Target.Phase.zero).isOk) "Forte scalar omitted"
  requireTest (!(Target.Exact.verify 2 u (xs.drop 1) (Target.Phase.pi (-1/4))).isOk)
    "Forte pulse removed"
  let ctx : Target.Native.Context := ⟨b,3,[1,0,2],none,⟨3,none,true⟩,false⟩
  discard <| IO.ofExcept (Target.Native.onData ctx (Target.Phase.pi (1/4)))
  requireTest (!(Target.Native.onData ctx (Target.Phase.pi (1/8))).isOk) "no extra data wire"

private def testH2 : IO Unit := do
  for alt in [true,false] do
    let b := Target.H2.backend alt
    discard <| IO.ofExcept (Target.Native.raw b 2 [⟨"sx",[0],[],0⟩,⟨"swap",[1,0],[],0⟩])
    requireTest (!(b.expand ⟨"unknown",[0],[],0⟩).isOk) "unknown H2 operation"
    for i in [:16] do
      discard <| IO.ofExcept (Target.Native.scalar b 2 0 (Target.Phase.pi ((i : Rat) / 8)))

private def testReadback : IO Unit := do
  let ctx : Target.Native.Context := ⟨Target.Kingston.backend false,2,[0,1],some 2,⟨3,none,true⟩,false⟩
  let gate := Op.mk "x" [0] [] 0
  let pulse := Op.mk "rz" [2] ["pi/4"] 0
  let seg : Target.Native.Segment := ⟨.run [gate],⟨[gate],[1],Target.Phase.zero,none⟩,[pulse]⟩
  requireTest (Target.Native.readable ctx seg) "ordinary data and phase pulses"
  requireTest (!Target.Native.readable ctx {seg with extra := [{pulse with wires := [0]}]})
    "correction address leaks into the data"
  requireTest (!Target.Native.readable ctx {seg with data := {seg.data with ops := [pulse]}})
    "data pulse hidden on the phase wire"
  requireTest (!Target.Native.readable ctx {seg with data := {seg.data with ops := [⟨"gpi",[1],["0"],0⟩]}})
    "Forte pulse silently read as a standard gate"

private def testTransport : IO Unit := do
  let xs := [2,0]
  let physical := Op.mk "x" [0] [] 0
  let a : Routing.Mark := ⟨0,.exchange ⟨2,0⟩⟩
  let b : Routing.Mark := ⟨0,.execute physical⟩
  let path := [a,b]
  let src : Block := { ops := [physical] }
  let dst : Block := { ops := path.map Routing.Mark.emit }
  let ok := Routing.Transport.agrees 3 (fun _ => xs) xs
  requireTest (ok src dst path) "terminal relabeling"
  requireTest (!ok src src path) "missing exchange"
  requireTest (!ok src {dst with one := 1} path) "wrong branch target"
  requireTest (!ok {src with test := -2} {dst with test := -2} path) "layout at join"
  requireTest (ok {src with test := -2} {dst with test := -2, ops := [a,b,a].map Routing.Mark.emit}
    [a,b,a]) "restored layout"
  let moved := Routing.Transport.agrees 3 (fun k => if k = 1 then [0,2] else xs) xs
  let jump := {src with test := -2, one := 1}
  requireTest (moved jump {dst with test := -2, one := 1} path) "layout of the next block"
  requireTest (!moved {jump with test := 0} {dst with test := 0, one := 1} path) "layout of one arm"
  requireTest (!Routing.Transport.valid 3 xs [⟨0,.execute ⟨"x",[1],[],0⟩⟩])
    "unassigned physical operand"

private def testGateSupport : IO Unit := do
  let p : Flow := {
    qubits := 2
    registers := [⟨"out",1⟩]
    coefficients := {name := some "example", features := ["hadamard"]}
    blocks := #[{ops := [⟨"x",[1],[],0⟩, ⟨"h",[0],[],0⟩, ⟨"measure",[0],[],0⟩], output := [0]},
      {ops := [⟨"cx",[0,1],[],0⟩], test := -2}] }
  let c ← IO.ofExcept p.validate
  requireTest (c.flow.blocks[0]!.ops.length == 3) "gate segment missing from checked flow"
  let bad := {p with coefficients := {p.coefficients with features := []}}
  match bad.check with
  | .error msg =>
    requireTest (msg == "block 0, instruction 1: h: missing coefficient feature hadamard")
      "coefficient feature location"
  | .ok _ => throw (IO.userError "accepted h without declared support")

private def testFamily : IO Unit := do
  let sig : QJIT.Signature.{1,0,0} := {
    Args _ n := Vector Bool n
    Output _ n _ := Vector Bool n
    width _ n _ := n
    read _ _ _ qs := measureWith qs Vector.reverse
    decode _ _ _ data := .ok data }
  let e : QJIT.FamilyV1 sig := {
    workspace _ := 1
    family.body _ _ _ _ := do
      let aux ← qubit
      gate .x aux }
  let req : QJIT.Request sig := ⟨Bool, 2, #v[false, true]⟩
  let p ← IO.ofExcept (e.prepare req)
  requireTest (p.program.flow.qubits == 3 && p.program.flow.blocks[0]!.output == [1,0])
    "family allocation and public order"
  let out : Vector Bool 2 ← IO.ofExcept (p.complete [true, false])
  requireTest (out == #v[true, false] && !(p.complete [false]).isOk) "family decoder"
  let stated := {e with
    reference := fun _ => some fun _ => p.program.flow.blocks
    coherentReference := fun _ => some fun _ => #[{ops := [⟨"x",[2],[],0⟩]}]}
  requireTest ((stated.prepare req).isOk && (stated.coherent req).compile.isOk)
    "both family references must propagate"
  let mismatch := {stated with
    reference := fun _ => some fun _ => #[]
    coherentReference := fun _ => some fun _ => #[]}
  requireTest (!(mismatch.prepare req).isOk && !(mismatch.coherent req).compile.isOk)
    "a different declared program must reject compilation"
  let bad := {e with workspace := fun _ => 0}
  requireTest (!(bad.prepare req).isOk) "family workspace mismatch"
  let small := {e with admitRequest := fun r =>
    if r.n ≤ 1 then .ok () else .error "size limit"}
  requireTest (!(small.prepare req).isOk) "family request rejection"
  let effects : List (Qubit → Circuit Unit) :=
    [fun q => measure q >>= fun _ => pure (), fun q => reset q]
  for f in effects do
    let measured : QJIT.FamilyV1 sig := { e with
      family := {body := fun _ _ _ _ => do f (← qubit)} }
    requireTest (!(measured.coherent req).compile.isOk) "coherent family contains observation"

private def testPassLaws : IO Unit := do
  let x : Op := ⟨"x", [0], [], 0⟩
  let m : Op := ⟨"measure", [0], [], 0⟩
  let p ← IO.ofExcept (Flow.validate {
    qubits := 1, registers := [⟨"bit",1⟩], coefficients := {name := some "bare"}
    blocks := #[{ops := [x,x,m], output := [0]}] })
  requireTest (!p.defaultPasses.contains "h" && p.defaultPasses.contains "x")
    "missing law was selected"
  requireTest (!(p.optimize ["ch"]).isOk) "CH needs the H law"
  let q ← IO.ofExcept p.optimize
  requireTest (q.flow.blocks == #[{ops := [m], output := [0]}]) "X cancellation or readout"

private def parity (a b : Bool) : Circuit Bool := do
  return a ^^ b

private def foldParity (xs : List Bool) : Circuit Bool := do
  let mut p := false
  for bit in xs do
    if bit then p := !p
  return p

private def checkClassicalValue {α} [Readout α] [BEq α] (v : α) (bits : List Bool) : IO Unit := do
  let c : Circuit α := pure v
  let typed ← IO.ofExcept (LLVQM.runClassical c)
  requireTest (typed == v && Readout.bits typed == bits) "classical readout"
  let p ← IO.ofExcept (LLC.compile c)
  let ordinary ← IO.ofExcept (compile c)
  requireTest (p.flow == ordinary.flow) "LLC changed constant lowering"
  let checked ← IO.ofExcept (LLC.readIR p.render)
  let q ← IO.ofExcept (readIR p.render)
  requireTest (checked.flow == q.flow && q.flow.registers == [⟨"out", bits.length⟩])
    "LLCIR register layout"
  requireTest (q.flow.blocks[0]!.output == bits.map (fun b => if b then -2 else -1))
    "LLCIR constant encoding"

private def testClassical : IO Unit := do
  for a in [false, true] do
    for b in [false, true] do
      let v ← IO.ofExcept (LLVQM.runClassical (parity a b))
      requireTest (v == (a != b)) "classical XOR"
      checkClassicalValue v [a != b]
  let empty ← IO.ofExcept (LLVQM.runClassical (foldParity []))
  let odd ← IO.ofExcept (LLVQM.runClassical (foldParity [true,false,true,true]))
  requireTest (!empty && odd) "classical loop"
  checkClassicalValue () []
  checkClassicalValue (true, false) [true, false]
  checkClassicalValue #v[true, false, true] [true, false, true]
  checkClassicalValue (none : Option Bool) [false, false]
  checkClassicalValue (some false) [true, false]
  checkClassicalValue (some true) [true, true]
  checkClassicalValue Flag.low [false]
  checkClassicalValue Flag.high [true]
  let .error "failure" := LLVQM.runClassical (Circuit.fail "failure" : Circuit Bool)
    | throw (IO.userError "lost classical error")
  requireTest (!(LLC.compile adaptive).isOk) "accepted a quantum constructor"
  let quantum ← IO.ofExcept (compile adaptive)
  requireTest (!(LLC.readIR quantum.render).isOk) "accepted quantum IR"

private def testControlIR : IO Unit := do
  let ports : List Control.Param := [⟨"a", .nat⟩, ⟨"b", .nat⟩]
  let swap : Control.Program := {
    entry := 7, inputs := ports
    blocks := #[{ id := 7, params := ports, term := .jump ⟨7, [.ref "b", .ref "a"]⟩ }] }
  let c ← IO.ofExcept swap.validate
  let caps ← IO.ofExcept (Control.Export.ranges c.program [1, 17])
  requireTest ((caps.getD 7 {}).caps == [17, 17]) "missing parallel back-edge bounds"
  requireTest (Control.Export.certifies c.program [1, 17] caps) "valid range certificate refused"
  for forged in [[1, 17], [17], [17, 16], [17, 2^64]] do
    requireTest (!Control.Export.certifies c.program [1, 17] (caps.insert 7 {caps.getD 7 {} with caps := forged}))
      "accepted a forged back edge, arity, input limit or width"
  let growing : Control.Program := { swap with blocks := #[{
    id := 7, params := ports, ops := [.compute "next" .add [.ref "a", .nat 1]]
    term := .jump ⟨7, [.ref "next", .ref "b"]⟩ }] }
  let growing ← IO.ofExcept growing.validate
  requireTest (!(Control.Export.ranges growing.program [0, 0]).isOk) "accepted unbounded increment"
  requireTest (!Control.Export.certifies growing.program [0, 0]
    (caps.insert 7 {params := ports, caps := [Control.Export.maxNat, 0]})) "widening hid overflow"
  let counter : Control.Program := {
    entry := 0, inputs := [⟨"n", .nat⟩]
    blocks := #[
      {id := 0, params := [⟨"n", .nat⟩], term := .jump ⟨1, [.nat 0, .ref "n"]⟩},
      {id := 1, params := ports, ops := [.compute "more" .lt [.ref "a", .ref "b"]],
       term := .br (.ref "more") ⟨2, [.ref "b", .ref "a"]⟩ ⟨3, [.ref "a", .ref "b"]⟩},
      {id := 2, params := ports, ops := [.compute "next" .add [.ref "b", .nat 1]],
       term := .jump ⟨1, [.ref "next", .ref "a"]⟩},
      {id := 3, params := ports, term := .ret []}] }
  let _ ← IO.ofExcept counter.validate
  let domain := [Control.Export.maxNat]
  let cert ← IO.ofExcept (Control.Export.ranges counter domain)
  let header := cert.getD 1 {}
  let body := cert.getD 2 {}
  let done := cert.getD 3 {}
  requireTest (header.facts.contains ⟨.ref "a", 0, .ref "b"⟩) "lost loop invariant"
  requireTest (body.facts.contains ⟨.ref "b", 1, .ref "a"⟩) "lost guard on swapped arguments"
  requireTest (done.facts.contains ⟨.ref "b", 0, .ref "a"⟩) "lost exit comparison"
  let forged := cert.insert 1 {header with facts := [⟨.ref "a", 1, .ref "b"⟩]}
  requireTest (!Control.Export.certifies counter domain forged) "accepted strict invariant at zero"
  let corrupt := {counter with blocks := counter.blocks.modify 2 fun b =>
    {b with term := .jump ⟨1, [.ref "next", .nat 0]⟩}}
  requireTest (!Control.Export.certifies corrupt domain cert) "unchecked back edge"
  let classical ← IO.ofExcept (Control.readClassical c.render)
  requireTest (classical.val.program == swap) "cyclic classical graph changed"
  requireTest (!(readIR c.render).isOk) "version 2 accepted as a version 1 flow"
  let gates := Gate.all.map fun g =>
    Control.Instruction.gate g (List.range g.arity) (List.replicate g.parameters "pi/3")
  let q : Control.Program := {
    entry := 9, qubits := 3, registers := [⟨"bits", 2⟩]
    blocks := #[
      { id := 4, params := [⟨"b", .bool⟩], term := .ret [.ref "b", .ref "b"] },
      { id := 9, ops := gates ++ [.barrier [0, 1], .reset 2, .measure "m" 0]
        term := .br (.ref "m") ⟨4, [.ref "m"]⟩ ⟨9, []⟩ }] }
  let checked ← IO.ofExcept q.validate
  for target in ["qasm", "qpy", "qir"] do
    let exported ← IO.ofExcept (Control.Export.prepare checked (Lean.Json.mkObj []) none [] target)
    requireTest (exported.blocks.map (·.term) == q.blocks.map (·.term)) "export changed control flow"
  let joined : Control.Terminator := .br (.bool true) ⟨4, [.bool true]⟩ ⟨4, [.bool false]⟩
  let .test _ (.phi .one 4 [.bool true]) (.phi .zero 4 [.bool false]) :=
    Control.Backend.exit .qir joined | throw (IO.userError "lost phi predecessor")
  for fmt in [Control.Backend.Format.qpy, .qasm] do
    let .test _ (.scratch 4 [.bool true]) (.scratch 4 [.bool false]) :=
      Control.Backend.exit fmt joined | throw (IO.userError "wrong parallel transfer")
  let again ← IO.ofExcept (Control.readIR checked.render)
  requireTest (again.program == q && !again.classical.isOk) "quantum control round trip"
  let invalid : Control.Program := { entry := 1, blocks := #[
    { id := 1, ops := [.compute "b" .not [.nat 1]], term := .ret [] }] }
  requireTest (!invalid.validate.isOk) "type error in a directly constructed program"

private def testDeviceBudget : IO Unit := do
  let p : Control.Program := {
    entry := 0, qubits := 2, registers := [⟨"out", 1⟩]
    blocks := #[
      { id := 0, ops := [.measure "m" 0]
        term := .br (.ref "m") ⟨1, []⟩ ⟨2, [.bool false]⟩ },
      { id := 1, ops := [.measure "b" 1], term := .jump ⟨2, [.ref "b"]⟩ },
      { id := 2, params := [⟨"bit", .bool⟩]
        ops := [.gate .rz [0] ["pi/2"], .barrier [0, 1], .reset 1], term := .ret [.ref "bit"] }] }
  let checked ← IO.ofExcept p.validate
  -- Each measurement block costs 3. The arm-local result requires two
  -- copies of block 2, each costing 1 + 6 + 3 + 2 + 1 (including output).
  let run := fun n => Control.Device.schedule checked (Lean.Json.mkObj []) [] n
  discard <| IO.ofExcept (run 32)
  for limit in [29, 31] do
    let .error "native schedule limit exceeded" := run limit
      | throw (IO.userError "wrong native schedule accounting")

private def testClassicalMachine : IO Unit := do
  let ports : List Control.Param := [⟨"a", .nat⟩, ⟨"b", .nat⟩]
  let p : Control.Program := {
    inputs := ports, entry := 20, registers := [⟨"answer", 1⟩]
    blocks := #[
      { id := 20, params := ports, ops := [.compute "less" .lt [.ref "a", .ref "b"]]
        term := .br (.ref "less") ⟨20, [.ref "b", .ref "a"]⟩ ⟨7, [.ref "a"]⟩ },
      { id := 7, params := [⟨"n", .nat⟩], ops := [.compute "ok" .eq [.ref "n", .nat (2^100)]]
        term := .ret [.ref "ok"] }] }
  let c ← IO.ofExcept <| p.validate >>= Control.Checked.classical
  let inputs := [("b", Control.Value.nat (2^100)), ("a", .nat 0)]
  let initial ← IO.ofExcept (Control.start c inputs)
  let .running s := Control.advance 5 initial | throw (IO.userError "early return")
  requireTest (s.block == 7 && s.instruction == 1 && s.steps == 5) "paused cursor"
  let .returned [true] 6 := Control.advance 1 (.running s) | throw (IO.userError "parallel swap")
  for n in [:7] do
    let r := Control.advance (6 - n) (Control.advance n initial)
    let .returned [true] 6 := r | throw (IO.userError "split observation")
  requireTest (!(Control.start c (inputs ++ inputs)).isOk) "duplicate input"
  requireTest (!(Control.start c inputs (some 100)).isOk) "initial memory budget"
  let limited ← IO.ofExcept (Control.start c inputs (some 102))
  let .returned [true] 6 := Control.advance 7 limited | throw (IO.userError "old frame retained")
  let grow : Control.Program := { entry := 0, blocks := #[
    { id := 0, ops := [.compute "square" .mul [.nat 10, .nat 10]], term := .ret [] }] }
  let machine ← IO.ofExcept <| grow.validate >>= Control.Checked.classical
  let start ← IO.ofExcept (Control.start machine [] (some 6))
  let .failed reason atOp := Control.advance 5 start | throw (IO.userError "memory budget")
  requireTest (reason.startsWith "memory_limit" && atOp.steps == 1 && atOp.instruction == 0)
    "failed instruction location"

private def testControlHost : IO Unit := do
  let divisible := fun (n k : Nat) => k != 0 && n % k == 0
  let fn : Control.Source.Fn := {
    name := "test", args := [.scalar ⟨"n", .nat⟩], result := .scalar .bool
    body := [.ret (.host "divisible" (Control.Source.callback divisible)
      [.localVar "n", .lit (.nat 7)])] }
  let resolved ← IO.ofExcept (Control.Source.resolveEntry true [fn] ⟨"test", [.port ⟨"x", .nat⟩]⟩)
  let l := Control.Source.liveness resolved.program
  requireTest (l.valid resolved.program) "missing live source input"
  requireTest (!({l with live := {}} : Control.Source.Projection).valid resolved.program)
    "accepted a missing input"
  requireTest (!({l with params := {}} : Control.Source.Projection).valid resolved.program)
    "accepted stale destination parameters"
  let lowered ← IO.ofExcept (Control.Source.lower true [fn] ⟨"test", [.port ⟨"x", .nat⟩]⟩)
  requireTest (lowered.hosts == #["test → divisible"]) "host call chain"
  let hidden := {lowered with hosts := #[]}
  requireTest (!hidden.portable.isOk) "host operation escaped through the summary"
  let r ← IO.ofExcept (Control.startHost lowered.program "{\"x\":\"21\"}")
  let .running s := Control.advance 1 r | throw (IO.userError "host prematurely returned")
  requireTest (s.steps == 1 && s.instruction == 1) "host accounting"
  let .returned [true] 2 := Control.advance 1 (.running s) | throw (IO.userError "host resume")
  let bad := {fn with body := [.ret (.host "divisible" (Control.Source.callback divisible)
    [.localVar "n", .lit (.bool false)])]}
  requireTest (!(Control.Source.lower true [bad] ⟨"test", [.constant (.nat 21)]⟩).isOk)
    "unchecked host arguments"

private def testFeedback : IO Unit := do
  let p : Control.Program := {
    entry := 8, qubits := 1, registers := [⟨"out", 1⟩]
    blocks := #[
      { id := 8, ops := [.gate .h [0] [], .measure "m" 0]
        term := .br (.ref "m") ⟨9, [.ref "m"]⟩ ⟨8, []⟩ },
      { id := 9, params := [⟨"hit", .bool⟩], ops := [.reset 0], term := .ret [.ref "hit"] }] }
  let checked ← IO.ofExcept p.validate
  let start ← IO.ofExcept (Control.startShot checked [] (Control.replay #[0.75, 0.25, 0.5]))
  let retry := start.advance 3
  let .running cursor := retry.status | throw (IO.userError "retry not taken")
  requireTest (cursor.block == 8 && cursor.instruction == 0 && retry.draws == 1) "retry cursor"
  let hit := retry.advance 3
  let some v := hit.state? | throw (IO.userError "lost quantum state")
  requireTest (hit.draws == 2 && v.probabilityOne 0 > 0.999) "post-measurement state"
  let done := hit.advance 2
  let .returned [true] 8 := done.status | throw (IO.userError "feedback return")
  let some reset := done.state? | throw (IO.userError "lost reset state")
  requireTest (done.draws == 3 && reset.probabilityOne 0 == 0) "reset draw"
  let short ← IO.ofExcept (Control.startShot checked [] (Control.replay #[0.75]))
  let before := short.advance 4
  let failed := before.advance 100
  let .failed _ atOp := failed.status | throw (IO.userError "missing draw accepted")
  requireTest (atOp.steps == 5 && atOp.instruction == 1 && failed.draws == 1 &&
    (← IO.ofExcept failed.snapshot) == (← IO.ofExcept before.snapshot)) "failure changed state"

private def testWarnings : IO Unit := do
  -- The first result is used only for feedback, the second only in a
  -- shared successor. Constant output bits never count as slot zero.
  let flow : Flow := {
    qubits := 2, registers := [⟨"out", 1⟩]
    blocks := #[
      { output := [1] },
      { test := -2, one := 0, zero := 0 },
      { ops := [⟨"measure", [0], [], 0⟩, ⟨"measure", [1], [], 1⟩], test := 0, one := 1, zero := 0 }] }
  let p ← IO.ofExcept flow.validate
  requireTest (← IO.ofExcept p.warnings).isEmpty "used feedback or output was reported unused"
  let sparse := { flow with qubits := 100000, blocks := #[
    { ops := [⟨"measure", [0], [], 0⟩], output := [-1] }] }
  requireTest ({ sparse with qubits := 2^50 }.validate.isOk == false)
    "oversized warning input bypassed validation"
  let q ← IO.ofExcept sparse.validate
  requireTest ((← IO.ofExcept q.warnings).map (·.code) == #["unused-measurement", "unused-qubit"])
    "unused measurement or sparse qubit width"

def main : IO Unit := do
  testFeedback
  testControlHost
  testClassicalMachine
  testControlIR
  testDeviceBudget
  testClassical
  testWarnings
  testPassLaws
  testFamily
  testGateSupport
  testTransport
  testH2
  testReadback
  testForte
  testMerge
  testPhysical
  testPlacement
  testRecorded
  let failed := Target.Phase.allocate .forte [0] 2 true false [Target.Phase.pi (-1/4)]
  requireTest (!failed.isOk) "unproved auxiliary restoration"
  let cancelled ← IO.ofExcept (Target.Phase.allocate .forte [0] 1 false false [Target.Phase.zero])
  requireTest cancelled.wire.isNone "unnecessary auxiliary"
  let optional := fun cap init restored => Target.Phase.allocate .forte [0,2,3] cap init restored
    [Target.Phase.zero, Target.Phase.pi (1/4)] true
  let spare ← IO.ofExcept (optional 4 true true)
  requireTest (spare.wire == some 1) "optional correction must use a free address"
  requireTest (!(optional 4 false true).isOk && !(optional 4 true false).isOk)
    "optional wire needs zero initialization and restoration"
  requireTest (!(Target.Phase.allocate .forte [0,1,2] 3 true true [Target.Phase.pi (1/4)] true).isOk)
    "optional correction must respect capacity"
  requireTest (!(Target.Phase.allocate .forte [0] 2 true true [Target.Phase.zero] true).isOk)
    "zero phase must not reserve a wire"
  requireTest (!(Target.Phase.allocate .forte [0] 2 true true [Target.Phase.pi (1/4)] true).isOk)
    "a required wire is not an optional candidate"
  testPath #[0.25,0.25,0.25] (none, false)
  testPath #[0.75,0.75,0.25] (none, false)
  testPath #[0.75,0.25,0.75,0.25] (some false, false)
  testPath #[0.25,0.75,0.25,0.75] (some true, true)
  requireTest (Readout.bits (none : Option Bool) == [false,false]) "absent measurement"
  requireTest (Readout.ofBits (α := Option Bool) [false,true] == none) "noncanonical padding"
  requireTest (Readout.ofBits (α := Bool) [] == none) "wrong width"
  for v in [Flag.low, Flag.high] do
    requireTest (Readout.ofBits (α := Flag) (Readout.bits v) == some v) "custom readout"
  for g in [Gate.x, Gate.cx, Gate.ccx] do
    let op := Op.mk g.name (List.range g.arity) [] 0
    requireTest ((simplify [g.name] [op,op]).isEmpty) "adjacent inverse"
    if g.arity > 1 then
      requireTest ((simplify [g.name] [op,{ op with wires := op.wires.reverse }]).length == 2)
        "control and target order"
  testEncoding
  let w ← IO.ofExcept (compile (wide 32))
  requireTest (w.flow.blocks.size == 1 && w.flow.blocks[0]!.ops.length == 32) "terminal enumeration"
  let batch ← IO.ofExcept (compile (collected 64) { maxBranches := 0 })
  requireTest (batch.flow.blocks.size == 1 && batch.flow.blocks[0]!.output == (List.range 64).map Int.ofNat)
    "bound measurements became conditionals"
  let dropped ← IO.ofExcept (compile (ignored 64) { maxBranches := 0 })
  requireTest (dropped.flow.blocks.size == 1 && dropped.flow.blocks[0]!.ops.length == 65 &&
    dropped.flow.blocks[0]!.output == [64]) "discarded measurements changed draw order"
  let rounds ← IO.ofExcept (compile (syndrome 32) { maxBranches := 0 })
  requireTest (rounds.flow.blocks.size == 1 && rounds.flow.blocks[0]!.ops.length == 128 &&
    rounds.flow.blocks[0]!.output == (List.range 64).map Int.ofNat) "repeated readout and reset"
  let p ← IO.ofExcept (compile projected { maxBranches := 0 })
  requireTest (p.flow.blocks.size == 1 && p.flow.blocks[0]!.output == [1,-2,0,1]) "readout layout"
  let draw := fun i : Nat => if i == 0 then 0.25 else 0.75
  let direct ← IO.ofExcept (runTyped projected draw)
  let bound ← IO.ofExcept (runTyped (projected >>= fun v => pure v[2]) draw)
  requireTest (direct == #v[false,true,true,false] && bound == direct[2]) "bound readout layout"
  let (feedback, sites) ← IO.ofExcept (compileWithSites adaptive)
  let (nodes, memo, live) ← IO.ofExcept (Routing.proposeView feedback)
  requireTest (Routing.validView feedback.flow nodes memo live) "structured view certificate"
  let entry := nodes.size - 1
  let forged := nodes.set! entry { nodes[entry]! with one := nodes.size }
  requireTest (!Routing.validView feedback.flow forged memo live) "invalid branch destination"
  requireTest (!Routing.validView feedback.flow nodes {} live) "missing branch certificate"
  requireTest (sites.size == feedback.flow.blocks.size) "source map block count"
  for b in feedback.flow.blocks, rows in sites do
    requireTest (rows.length == b.ops.length && rows.all (fun sites =>
      !sites.isEmpty && sites.all (fun r => r.line > 0 && r.column > 0 &&
        (r.endLine > r.line || (r.endLine == r.line && r.endColumn > r.column)))))
      "source map instructions"
  let draws := #[0.25, 0.75, 0.25, 0.75]
  let observed ← IO.ofExcept (feedback.observe draws [] 4 7 2 0)
  let replayed ← IO.ofExcept (feedback.simulate (fun i => draws[i]!))
  let output ← IO.ofExcept (observed.getObjVal? "result")
  requireTest (output == replayed.json) "debugging changed measurement history"
  requireTest ((compile adaptive { maxBranches := 1 }).isOk == false) "branch budget"
  requireTest ((compile (measure ⟨0⟩)).isOk == false) "bad wire"
  for g in Gate.all do
    let wires := List.range g.arity
    let op : Op := ⟨g.name,wires,List.replicate g.parameters "pi/3",0⟩
    let program : Flow := { qubits := 3, blocks := #[{ops := [op]}], registers := [] }
    let checked ← IO.ofExcept program.validate
    discard <| IO.ofExcept (checked.simulate (fun _ => 0.2))
  IO.println "LLVQM Lean tests passed"
