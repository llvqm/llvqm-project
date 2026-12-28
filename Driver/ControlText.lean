import Driver.Cuda
import Driver.Qasm

/-! Shared control-flow emission for OpenQASM and CUDA-Q. Each iteration
dispatches on a frozen program counter. Edges first save all operands in
temporaries so self-edges and permuted arguments keep parallel semantics. -/
namespace LLVQM.CLI.ControlText
open Lean ControlIR

private def literal (cuda : Bool) (value : Json) : String :=
  match value with
  | .bool b => toString b
  | _ =>
    let n := value.getStr?.toOption.getD value.compress
    if cuda then n ++ "ULL" else s!"uint[64]({n})"

private def operand (cuda : Bool) (names : Names) (v : Json) :=
  if let .str ref := field v "ref" then names[ref]!
  else if let .bool val := field v "bool" then toString val
  else literal cuda (field v "nat")

private def binary (name left right : String) : IO String := do
  let op ← match name with
    | "lt" => pure "<"
    | "eq" => pure "=="
    | "and" => pure "&&"
    | "or" => pure "||"
    | "different" => pure "!="
    | "add" => pure "+"
    | "sub" => pure "-"
    | "mul" => pure "*"
    | _ => fail s!"unsupported control operation {name}"
  return s!"{left} {op} {right}"

private def cudaHeader (ir : Json) :=
  #["// LLVQM control/2. One public result vector per shot.","// llvqm.registers " ++ QIR.registers ir,
    "#include <cudaq.h>","#include <charconv>","#include <cmath>","#include <cstdint>","#include <iostream>",
    "#include <map>","#include <stdexcept>","#include <string>","#include <vector>"]

private def cudaSource (head body : Array String) (ports : Array (String × Bool))
    (bits count : Nat) : String := Id.run do
  let mut params := #[]
  let mut args := #[]
  let mut checks := #[]
  let mut parseArgs := #[]
  for (name,nat) in ports, i in [1:ports.size+1] do
    let ty := if nat then "std::uint64_t" else "bool"
    params := params.push (ty ++ " " ++ name)
    args := args.push name
    parseArgs := parseArgs.push s!"  std::string arg{i}(argv[{i}]);"
    if nat then
      parseArgs := parseArgs ++ #[s!"  std::uint64_t {name} = 0;",
        s!"  auto end{i} = arg{i}.data() + arg{i}.size();",
        s!"  auto r{i} = std::from_chars(arg{i}.data(), end{i}, {name});",
        s!"  if (r{i}.ec != std::errc() || r{i}.ptr != end{i} ||",
        s!"      (arg{i}.size() > 1 && arg{i}[0] == '0')) return 2;"]
      if bits < 64 then
        checks := checks.push s!"  if ({name} > {2^bits-1}ULL) throw std::out_of_range(\"{name} exceeds {bits} bits\");"
    else
      parseArgs := parseArgs ++ #[s!"  if (arg{i} != \"true\" && arg{i} != \"false\") return 2;",
        s!"  bool {name} = arg{i} == \"true\";"]
  let join := fun (xs : List String) => String.intercalate ", " xs
  let code := head ++ #["","__qpu__ std::vector<bool> llvqm_control(" ++ join params.toList ++ ") {"] ++
    body ++ #["  return out;","}","","auto llvqm_run(" ++ join ("std::size_t shots" :: params.toList) ++ ") {"] ++
    checks ++ #["  return cudaq::run(" ++ join (["shots","llvqm_control"] ++ args.toList) ++ ");","}","",
      "#ifndef LLVQM_CUDAQ_LIBRARY","int main(int argc, char **argv) try {",
      s!"  if (argc != {args.size+1}) return 2;"] ++ parseArgs ++ #[
      "  std::map<std::string, std::size_t> counts;",
      "  for (const auto &row : llvqm_run(" ++ join ("1024" :: args.toList) ++ ")) {",
      s!"    if (row.size() != {count}) return 1;","    std::string bits;",
      "    for (bool b : row) bits += b ? '1' : '0';","    ++counts[bits.empty() ? \"-\" : bits];","  }",
      "  for (const auto &kv : counts)","    std::cout << \"sample \" << kv.first << \" \" << kv.second << \"\\n\";",
      "} catch (const std::exception &e) {","  std::cerr << e.what() << \"\\n\";","  return 1;","}","#endif"]
  return String.intercalate "\n" code.toList ++ "\n"

private def declare (cuda : Bool) (name : String) (nat : Bool) :=
  if cuda then "  " ++ (if nat then "std::uint64_t " else "bool ") ++ name ++
    (if nat then " = 0ULL;" else " = false;")
  else (if nat then "uint[64] " else "bool ") ++ name ++ ";"

private def jump (cuda : Bool) (blocks : Array Json) (ids : Std.HashMap Nat Nat) (names : Names)
    (frames : Array Names) (edge : Json) : IO (Array String) := do
  require (string edge "via" == "scratch") "expected a staged edge"
  let i := ids[number edge "target"]!
  let args := array edge "args"
  let params := array blocks[i]! "params"
  require (args.size == params.size) "control edge arity mismatch"
  let mut statements := #[]
  for value in args, j in [:args.size] do
    statements := statements.push s!"t{i}_{j} = {operand cuda names value};"
  for param in params, j in [:params.size] do
    let dest := frames[i]![string param "name"]!
    statements := statements.push s!"{dest} = t{i}_{j};"
  return statements.push s!"pc = {literal cuda (toJson i)};"

private def operation (cuda qpy : Bool) (symbols names : Names) (op : Json) : IO (Array String) := do
  let name := string op "op"
  if name == "measure" then
    let q := number op "wire"
    let dest := names[string op "out"]!
    if cuda then return #[s!"{dest} = mz(q[{q}]);"]
    return #[s!"llvqm_internal = measure q[{q}];",s!"{dest} = bool(llvqm_internal);"]
  if !(op.getObjVal? "out").isOk then
    if name == "reset" then
      let q := number op "wire"
      return #[if cuda then s!"reset(q[{q}]);" else s!"reset q[{q}];"]
    if cuda then
      if name == "barrier" then return #[]
      return ← Cuda.gate op true
    let wires := (nums op "wires").map fun q => s!"q[{q}]"
    if name == "barrier" then return #["barrier " ++ String.intercalate ", " wires.toList ++ ";"]
    if qpy then
      let args := strings op "angles"
      let params := if args.isEmpty then "" else "(" ++ String.intercalate ", " args.toList ++ ")"
      return #[string op "name" ++ params ++ " " ++ String.intercalate ", " wires.toList ++ ";"]
    return ← Qasm.emitGate (string op "name") (strings op "angles") wires symbols
  let dest := names[string op "out"]!
  let args := (array op "args").map (operand cuda names)
  if name == "not" then return #[s!"{dest} = !{args[0]!};"]
  if name == "choose" || name == "guardSub" then
    let choose := name == "choose"
    let cond ← if choose then pure args[0]! else binary "lt" args[0]! args[1]!
    let yes := if choose then args[1]! else literal cuda (toJson (0 : Nat))
    let no ← if choose then pure args[2]! else binary "sub" args[0]! args[1]!
    return #["if (" ++ cond ++ ") {",s!"  {dest} = {yes};","}","else {",s!"  {dest} = {no};","}"]
  return #[s!"{dest} = {← binary name args[0]! args[1]!};"]

def render (ir inputs : Json) (bits : Option Nat) (version : String) : IO String := do
  let cuda := string ir "format" == "cudaq"
  require (cuda || ["3.0","3.1"].contains version) "unsupported OpenQASM version"
  let aliases := (strings ir "params").mapIdx fun i name => (name,s!"angle_{i}")
  let symbols := Std.HashMap.ofArray aliases
  let mut head := if cuda then cudaHeader ir else Qasm.header ir version aliases
  let count := outputWidth ir
  let n := number ir "qubits"
  let blocks := array ir "blocks"
  let ids := ControlIR.ids blocks
  let pad := if cuda then "  " else ""
  let mut body := #[]
  if cuda then
    body := body.push s!"  std::vector<bool> out({count});"
    if n > 0 || blocks.any (fun b => (array b "ops").any (opName · == "gphase")) then
      body := body.push s!"  cudaq::qvector q({max n 1});"
  else
    if count > 0 then body := body.push s!"output bit[{count}] llvqm_out;"
    if n > 0 then body := body ++ #[s!"qubit[{n}] q;","bit llvqm_internal;"]
  let mut ports := #[]
  let mut params := #[]
  let roots := array ir "inputs"
  for p in roots, i in [:roots.size] do
    let name := string p "name"
    let nat := string p "type" == "Nat"
    if let .ok value := inputs.getObjVal? name then
      ports := ports.push (literal cuda value)
    else
      let key := s!"port{i}"
      let original := asciiJson (toJson name).compress
      if cuda then
        params := params.push (key,nat)
        head := head.push s!"// {key} {original}"
        ports := ports.push key
      else
        let ty := if nat then s!"uint[{bits.getD 64}]" else "bool"
        head := head.push s!"input {ty} {key}; // {original}"
        ports := ports.push (if nat then s!"uint[64]({key})" else key)
  body := body ++ #[declare cuda "pc" true,declare cuda "at" true]
  let mut frames : Array Names := #[]
  for block in blocks, i in [:blocks.size] do
    let scope := locals block
    let mut names : Names := {}
    for name in scope.order, j in [:scope.order.size] do
      let varName := s!"v{i}_{j}"
      body := body.push (declare cuda varName scope.types[name]!)
      names := names.insert name varName
    frames := frames.push names
    let ps := array block "params"
    for param in ps, j in [:ps.size] do
      body := body.push (declare cuda s!"t{i}_{j}" (string param "type" == "Nat"))
  let entry := ids[number ir "entry"]!
  for root in roots, value in ports do
    let dest := frames[entry]![string root "name"]!
    body := body.push (pad ++ s!"{dest} = {value};")
  let halt := literal cuda (toJson blocks.size)
  body := body ++ #[pad ++ s!"pc = {literal cuda (toJson entry)};",pad ++ "while (pc < " ++ halt ++ ") {",
    pad ++ "  at = pc;"]
  for block in blocks, i in [:blocks.size] do
    let names := frames[i]!
    let indent := pad ++ "    "
    body := body.push (pad ++ "  if (at == " ++ literal cuda (toJson i) ++ ") {")
    for op in array block "ops" do
      for line in ← operation cuda (string ir "format" == "qpy") symbols names op do body := body.push (indent ++ line)
    let term := field block "term"
    let transfer := fun key => jump cuda blocks ids names frames (field term key)
    match string term "op" with
    | "jump" =>
      for line in ← transfer "edge" do body := body.push (indent ++ line)
    | "br" =>
      body := body.push (indent ++ "if (" ++ operand cuda names (field term "cond") ++ ") {")
      for line in ← transfer "one" do body := body.push (indent ++ "  " ++ line)
      body := body ++ #[indent ++ "}",indent ++ "else {"]
      for line in ← transfer "zero" do body := body.push (indent ++ "  " ++ line)
      body := body.push (indent ++ "}")
    | "return" =>
      let values := array term "bits"
      for bit in values, j in [:values.size] do
        let value := operand cuda names bit
        body := body.push (indent ++ (if cuda then s!"out[{j}] = {value};" else s!"llvqm_out[{j}] = bit({value});"))
      body := body.push (indent ++ s!"pc = {halt};")
    | _ => fail s!"block {number block "id"}: unsupported control terminator"
    body := body.push (pad ++ "  }")
  body := body.push (pad ++ "}")
  if cuda then return cudaSource head body params (bits.getD 64) count
  return String.intercalate "\n" (head ++ body).toList ++ "\n"

end LLVQM.CLI.ControlText
