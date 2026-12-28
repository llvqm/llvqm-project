import Driver.Quantize
import Driver.QIR

/-! Explicit CUDA-Q C++ generation. Only generated operands and known
gate names enter the source. The driver never invokes an SDK. -/
namespace LLVQM.CLI.Cuda
open Lean

private def coefficient (v : Rat) : IO String := do
  let d := v.den
  require (d &&& (d-1) == 0 && max v.num.natAbs d <= 2^53)
    "CUDA-Q requires dyadic angle coefficients with operands at most 2^53"
  return if d == 1 then s!"{v.num}.0" else s!"({v.num}.0 / {d}.0)"

private def angle (rad pi : Rat) (realized : Bool) : IO String := do
  if pi == 0 then
    if realized then return scientific (IR.binary64 rad)
    return ← coefficient rad
  require (rad.num.natAbs <= 16 * rad.den) "CUDA-Q cannot accurately combine large radians with a multiple of pi"
  let term := s!"({← coefficient pi} * M_PI)"
  if rad == 0 then return term
  return s!"({← coefficient rad} + {term})"

private def call (name : String) (wires : Array String) (args : Array String := #[]) (ctrl := false) :=
  let suffix := if ctrl then "<cudaq::ctrl>" else ""
  name ++ suffix ++ "(" ++ String.intercalate ", " (args ++ wires).toList ++ ");"

private def scalar (v : String) :=
  let p := call "r1" #["q[0]"] #[v]
  let x := call "x" #["q[0]"]
  #[p,x,p,x]

def gate (op : Json) (realized := false) : IO (Array String) := do
  let g := opName op
  let q := (nums op "wires").map fun i => s!"q[{i}]"
  let pairs ← (strings op "angles").mapM fun s => do
    if realized then return (IR.dyadic (← doubleValue s), (0:Rat))
    Device.coefficients s
  let a ← pairs.mapM (fun (rad,pi) => angle rad pi realized)
  if g == "id" then return #[]
  if ["x","y","z","h","s","t","swap","rx","ry","rz"].contains g then return #[call g q a]
  if ["cx","cy","cz","ch","ccx","crx","cry","crz"].contains g then
    return #[call (g.dropWhile (· == 'c')).copy q a true]
  if g == "sdg" || g == "tdg" then
    return #[call "r1" q #[← angle 0 (if g == "sdg" then -1/2 else -1/4) false]]
  if g == "sx" then return #[call "h" q, call "s" q, call "h" q]
  if g == "cswap" then
    let #[c,u,v] := q | fail "invalid cswap"
    let exchange := call "x" #[c,u,v] #[] true
    return #[exchange,call "x" #[c,v,u] #[] true,exchange]
  if g == "p" || g == "cp" then return #[call "r1" q a (g == "cp")]
  if g == "gphase" then return scalar a[0]!
  if ["U","cu","u3"].contains g then
    let mut result := #[]
    for (name,i) in [("r1",2),("ry",0),("r1",1)] do
      result := result.push (call name q #[a[i]!] (g == "cu"))
    if g == "cu" then result := result.push (call "r1" #[q[0]!] #[a[3]!])
    if g == "u3" then
      for (rad,pi) in pairs do
        result := result ++ scalar (← angle (-rad/2) (-pi/2) realized)
    return result
  fail s!"CUDA-Q does not support {g}"

private def staticProgram (ir : Json) : IO (String × String) := do
  let blocks := array ir "blocks"
  let mut lines := #[]
  let mut slots : Std.HashMap Nat Nat := {}
  for block in blocks.reverse do
    require (!(field block "test").getNat?.isOk) "CUDA-Q does not support classical feedback"
    for op in array block "ops" do
      if opName op == "barrier" then continue
      if opName op == "measure" then slots := slots.insert (number op "slot") (nums op "wires")[0]!
      else
        require slots.isEmpty "CUDA-Q requires terminal measurements"
        for line in ← gate op do lines := lines.push ("  " ++ line)
  let bits ← (array blocks[0]! "output").mapM fun slot => do
    if slot.compress == "-1" then return "'0'"
    if slot.compress == "-2" then return "'1'"
    let some wire := slots[(← IO.ofExcept slot.getNat?)]? | fail "missing measurement"
    return s!"raw.at({wire})"
  return (String.intercalate "\n" lines.toList, String.intercalate ", " bits.toList)

private def template := r##"// LLVQM CUDA-Q export. Exact ideal gates, binary64 simulator angles.
// Profile: @PROFILE@ embedded in C. Global phase: exact.
// q[k] is logical wire k. The caller supplies @WIRES@ distinct wires.
#include <cudaq.h>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

__qpu__ void llvqm_apply(cudaq::qview<> q) {
@GATES@
}

__qpu__ void llvqm_state() {
  cudaq::qvector q(@WIRES@);
  llvqm_apply(q);
}

__qpu__ void llvqm_read() {
  cudaq::qvector q(@WIRES@);
  llvqm_apply(q);
  mz(q);
}

std::string llvqm_public(const std::string &raw) {
  return std::string{@READ@};
}

#ifndef LLVQM_CUDAQ_LIBRARY
int main() {
  auto state = cudaq::get_state(llvqm_state);
  std::cout << std::setprecision(17);
  for (std::size_t i = 0; i < (std::size_t{1} << @WIRES@); ++i) {
    std::vector<int> basis(@WIRES@);
    for (std::size_t k = 0; k < basis.size(); ++k)
      basis[k] = (i >> k) & 1;
    const auto z = state.amplitude(basis);
    std::cout << "amplitude " << i << " " << z.real() << " " << z.imag() << "\n";
  }
  auto counts = cudaq::sample(1024, llvqm_read);
  for (auto [raw, count] : counts) {
    const auto bits = llvqm_public(raw);
    std::cout << "sample " << raw << " " << (bits.empty() ? "-" : bits)
              << " " << count << "\n";
  }
}
#endif
"##

def render (r : Runtime) (ir : Json) (bindings : IR.Bindings) : IO String := do
  let checked ← r.kernel ir "bind" [("bindings",toJson bindings)]
  let params := strings checked "params"
  require params.isEmpty ("CUDA-Q needs bindings for " ++ String.intercalate ", " params.toList)
  let model := field checked "coefficients"
  let name := string model "name" "complex"
  require (field model "name" == .null || name.startsWith "llvqm.dyadic/")
    "CUDA-Q requires the standard complex coefficient profile or a dyadic stage"
  let n := number checked "qubits"
  require (1 <= n && n <= 20) "CUDA-Q state example requires 1 to 20 wires"
  let reduced ← r.kernel checked "reducePeriods"
  discard (staticProgram reduced)
  let optimized ← r.kernel reduced "opt"
  let (body, bits) ← staticProgram (← r.kernel optimized "reducePeriods")
  return (((template.replace "@PROFILE@" name).replace "@WIRES@" (toString n)).replace "@GATES@" body).replace "@READ@" bits

end LLVQM.CLI.Cuda
