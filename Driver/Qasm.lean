import Driver.Structured

/-! OpenQASM export. Angles stay exact until an explicit specialization
requests a binary64 realization. Generated declarations never shadow a
parameter, a keyword or an included gate. -/
namespace LLVQM.CLI.Qasm
open Lean

def composer := "ibm-kingston-composer-v1"
def temporary := "llvqm_internal"
def output := "llvqm_out"

def reserved := ("OPENQASM include defcalgrammar def cal defcal gate extern box let break continue " ++
  "if else end return for while in switch case default nop pragma input output " ++
  "const readonly mutable qreg qubit creg bool bit int uint float angle complex " ++
  "array void duration stretch gphase inv pow ctrl negctrl durationof delay " ++
  "reset measure barrier true false im pi π tau τ euler ℇ U " ++
  "p x y z h s sdg t tdg sx rx ry rz cx cy cz cp crx cry crz ch swap ccx cswap " ++
  "cu CX phase cphase id u1 u2 u3 arccos arcsin arctan atan2 ceil cos exp floor log mod popcount pow " ++
  "rotl rotr sin sqrt tan sizeof real imag").splitOn " "

abbrev Aliases := Array (String × String)

def names (params : Array String) : Aliases := Id.run do
  let mut result := #[]
  let mut index := 0
  for name in params do
    if reserved.contains name || name.isEmpty || name.toList.head?.any Char.isDigit ||
        !name.toList.all (fun c => c == '_' || c.isAlphanum || Lean.isLetterLike c) then
      while params.contains s!"llvqm_param_{index}" do index := index + 1
      result := result.push (name, s!"llvqm_param_{index}")
      index := index + 1
  return result

def storage (params : Array String) : String × String × String := Id.run do
  let mut used := Std.HashSet.ofArray params
  let mut result := #[]
  for base in ["q",temporary,output] do
    let mut name := base
    let mut i := 0
    while used.contains name do
      i := i+1
      name := s!"{base}_{i}"
    used := used.insert name
    result := result.push name
  return (result[0]!,result[1]!,result[2]!)

def header (ir : Json) (ver : String) (aliases : Aliases) := Id.run do
  let mut lines := #[s!"OPENQASM {ver};","include \"stdgates.inc\";","// llvqm.registers " ++ QIR.registers ir]
  if !aliases.isEmpty then
    let pairs := aliases.toList.map fun (k,v) => (toJson v).compress ++ ": " ++ (toJson k).compress
    lines := lines.push (asciiJson ("// llvqm.params {" ++ String.intercalate ", " pairs ++ "}"))
  let renameMap := Std.HashMap.ofArray aliases
  for par in strings ir "params" do lines := lines.push s!"input float[64] {renameMap.getD par par};"
  return lines

def maxDigits := 2048
def tooLong := s!"OpenQASM angle needs more than {maxDigits} decimal digits"

private def quotient (n d : Nat) : IO String := do
  let mut rest := d
  let mut twos := 0
  let mut fives := 0
  while rest % 2 == 0 do
    rest := rest/2
    twos := twos+1
  while rest % 5 == 0 do
    rest := rest/5
    fives := fives+1
  let shift := if rest == 1 then max twos fives else (toString d).length - (if n < d then 1 else 0)
  require (shift <= maxDigits) tooLong
  let parts := if rest == 1 then [n * 10^shift / d] else [n,d]
  require (parts.all (fun k => (toString k).length <= maxDigits)) tooLong
  return String.intercalate "/" <| parts.map fun part => s!"{part}e-{shift}"

private def maxFloat : Nat := (2^53-1) * 2^971
private def pi : Rat := 314159265358979323846264338327950288419716939937510582097494 / (10:Rat)^59

def angle (expr : String) (symbols : ControlIR.Names := {}) : IO String := do
  let mut result := #[]
  let mut closed : Rat := 0
  for term in IR.angleTerms expr do
    let raw := (term.dropPrefix "-").copy
    let sign := if raw == term then "" else "-"
    let parts := raw.splitOn "/"
    let numerator := parts.headD ""
    let fraction := parts.getD 1 "1"
    let left := numerator.splitOn "*"
    let head := left.headD ""
    if head.toList.head?.any Char.isDigit && !head.toList.all Char.isDigit then
      result := result.push term
      continue
    let number := if head.toNat?.isSome then head else ""
    let sym := if number.isEmpty then head else left.getD 1 ""
    let sym := if sym == "π" then "pi" else symbols.getD sym sym
    require (max number.length fraction.length <= 2*maxDigits+1) tooLong
    let n := number.toNat?.getD 1
    let d := fraction.toNat?.getD 1
    require (d > 0) "zero denominator"
    let scale := (n : Rat) / d
    let value := if sym == "pi" then pi * scale else scale
    if sym.isEmpty || sym == "pi" then closed := closed + (if sign.isEmpty then value else -value)
    require (value <= maxFloat && closed.num.natAbs <= maxFloat * closed.den)
      "OpenQASM angle is outside the finite binary64 range"
    let mut text := number
    if parts.length == 2 && max (4*scale.num.natAbs) scale.den > maxFloat then
      text ← quotient scale.num.natAbs scale.den
      if !sym.isEmpty then text := text ++ "*" ++ sym
    else if !sym.isEmpty then
      text := (if number.isEmpty then "" else number ++ "*") ++ sym
      if parts.length == 2 then text := text ++ "/" ++ fraction
    else if parts.length == 2 then text := text ++ ".0/" ++ fraction
    result := result.push (sign ++ text)
  return (String.intercalate "+" result.toList).replace "+-" "-"

def emitGate (name : String) (angles operands : Array String) (symbols : ControlIR.Names := {}) :
    IO (Array String) := do
  let args ← angles.mapM (angle · symbols)
  let qs := String.intercalate ", " operands.toList
  let call := fun g v => s!"{g}({v}) {qs};"
  if ["U","u3","cu"].contains name then
    let theta := args[0]!
    let phi := args[1]!
    let lam := args[2]!
    if name == "u3" then
      return #[call "rz" lam,call "ry" theta,call "rz" phi,call "rz" theta,call "p" s!"-({theta})"]
    if name == "cu" then
      return #[s!"p({args[3]!}) {operands[0]!};",call "cp" lam,call "cry" theta,call "cp" phi]
    return #[call "p" lam,call "ry" theta,call "p" phi]
  let params := if args.isEmpty then "" else "(" ++ String.intercalate ", " args.toList ++ ")"
  return #[name ++ params ++ (if qs.isEmpty then "" else " " ++ qs) ++ ";"]

private def direct (ir : Json) : Option (Std.HashMap Nat Nat) := do
  let #[block] := array ir "blocks" | none
  let observed := ((array block "ops").filter (opName · == "measure")).map (number · "slot")
  let bits ← (block.getObjValAs? (Array Nat) "output").toOption
  let mapping := Std.HashMap.ofArray (bits.mapIdx (fun i slot => (slot,i)))
  guard (observed.size == bits.size && mapping.size == bits.size && observed.all mapping.contains)
  return mapping

def render (r : Runtime) (initial : Json) (bindings : IR.Bindings) (ver consumer : String) : IO String := do
  require (["3.0","3.1"].contains ver && ["standard","ibm-composer-v1"].contains consumer)
    "unsupported OpenQASM destination"
  let mut ir := initial
  if !bindings.isEmpty then ir ← r.kernel ir "lower" [("bindings",toJson bindings)]
  else
    if field (field ir "coefficients") "name" != .null then
      let params := strings ir "params"
      require params.isEmpty ("OpenQASM cannot preserve coefficient restrictions, supply --bind for " ++
        String.intercalate ", " params.toList)
      discard (r.kernel ir "lower")
    ir ← r.kernel ir "bind"
  let aliases := names (strings ir "params")
  let symbols := Std.HashMap.ofArray aliases
  let params := (strings ir "params").map fun p => symbols.getD p p
  let (qreg,memory,out) := storage params
  let mut lines := header ir ver aliases
  if number ir "qubits" > 0 then lines := lines.push s!"qubit[{number ir "qubits"}] {qreg};"
  let addresses := if consumer == "ibm-composer-v1" then direct ir else none
  if slots ir > 0 && addresses.isNone then lines := lines.push s!"bit[{slots ir}] {memory};"
  if outputWidth ir > 0 then
    let decl := if consumer == "standard" then "output " else ""
    lines := lines.push s!"{decl}bit[{outputWidth ir}] {out};"
  let blocks := array ir "blocks"
  let mut pad := ""
  for item in Structured.actions (← Structured.schedule r ir) do
    match item with
    | .branch slot =>
      lines := lines.push (pad ++ s!"if ({memory}[{slot}]) " ++ "{")
      pad := pad ++ "  "
    | .otherwise => lines := lines.push ((pad.dropEnd 2).copy ++ "} else {")
    | .finish =>
      pad := (pad.dropEnd 2).copy
      lines := lines.push (pad ++ "}")
    | .block i =>
      require (lines.size <= 1000000) "QASM expansion limit exceeded"
      let block := blocks[i]!
      for op in array block "ops" do
        let operands := (nums op "wires").map fun q => s!"{qreg}[{q}]"
        let wires := String.intercalate ", " operands.toList
        let name := opName op
        if name == "measure" then
          let slot := number op "slot"
          let addr := if let some mapping := addresses then s!"{out}[{mapping[slot]!}]" else s!"{memory}[{slot}]"
          lines := lines.push (pad ++ s!"{addr} = measure {wires};")
        else if ["reset","barrier"].contains name then lines := lines.push (pad ++ s!"{name} {wires};")
        else
          for line in ← emitGate name (strings op "angles") operands symbols do
            lines := lines.push (pad ++ line)
      if (field block "test").compress == "-1" && addresses.isNone then
        let bits := array block "output"
        for x in bits, j in [:bits.size] do
          let expr := match x.compress with
            | "-1" => "false"
            | "-2" => "true"
            | k => s!"{memory}[{k}]"
          lines := lines.push (pad ++ s!"{out}[{j}] = {expr};")
  return String.intercalate "\n" lines.toList ++ "\n"

end LLVQM.CLI.Qasm
