"""Explicit CUDA-Q C++ export. Never load an SDK, compile or submit a job."""
from fractions import Fraction

from .artifacts import coefficients
from .core import Error, kernel, optimize

# All gate names and all C++ operands are constructed here. No source
# identifiers, unchecked names or free-form angle strings enter the output.
_DIRECT = {"x", "y", "z", "h", "s", "t", "swap", "rx", "ry", "rz"}
_CONTROLLED = {"cx", "cy", "cz", "ch", "ccx", "crx", "cry", "crz"}


def _number(value):
    n, d = value.numerator, value.denominator
    if d & (d - 1) or max(abs(n), d) > 2**53:
        raise Error("CUDA-Q requires dyadic angle coefficients with operands at most 2^53")
    return f"{n}.0" if d == 1 else f"({n}.0 / {d}.0)"


def _angle(pair):
    rad, pi = pair
    if not pi:
        return _number(rad)
    if abs(rad) > 16:
        raise Error("CUDA-Q cannot accurately combine large radians with a multiple of pi")
    term = f"({_number(pi)} * M_PI)"
    return f"({_number(rad)} + {term})" if rad else term


def _gate(op):
    g = op["name"]
    q = [f"q[{i}]" for i in op["wires"]]
    a = [coefficients(s) for s in op["angles"]]

    def call(name, wires=q, args=(), controlled=False):
        suffix = "<cudaq::ctrl>" if controlled else ""
        operands = ", ".join([*map(_angle, args), *wires])
        return f"  {name}{suffix}({operands});"

    def scalar(pair):
        # X P(a) X P(a) = exp(i a) I. This remains observable when
        # the enclosing kernel is called under coherent control.
        p = call("r1", ["q[0]"], [pair])
        x = call("x", ["q[0]"])
        return [p, x, p, x]

    if g == "id":
        return []
    if g in _DIRECT:
        return [call(g, args=a)]
    if g in _CONTROLLED:
        return [call(g.lstrip("c"), args=a, controlled=True)]
    if g in ("sdg", "tdg"):
        return [call("r1", args=[(0, Fraction(-1, 2 if g == "sdg" else 4))])]
    if g == "sx":
        return [call("h"), call("s"), call("h")]
    if g == "cswap":
        c, u, v = q
        return [call("x", [c, x, y], controlled=True) for x, y in ((u, v), (v, u), (u, v))]
    if g in ("p", "cp"):
        return [call("r1", args=a, controlled=g == "cp")]
    if g == "gphase":
        return scalar(a[0])
    if g in ("U", "cu", "u3"):
        result = [call(name, args=[a[i]], controlled=g == "cu")
                  for name, i in (("r1", 2), ("ry", 0), ("r1", 1))]
        if g == "cu":
            result.append(call("r1", q[:1], [a[3]]))
        if g == "u3":
            for rad, pi in a:
                result.extend(scalar((-rad / 2, -pi / 2)))
        return result
    raise Error(f"CUDA-Q does not support {g}")


def _static(ir):
    lines, slots = [], {}
    for block in reversed(ir["blocks"]):
        if block["test"] >= 0:
            raise Error("CUDA-Q does not support classical feedback")
        for op in block["ops"]:
            if op["name"] == "barrier":
                continue  # Retain the optimization fence until C++ emission.
            if op["name"] == "measure":
                slots[op["slot"]] = op["wires"][0]
            elif slots:
                raise Error("CUDA-Q requires terminal measurements")
            else:
                lines.extend(_gate(op))
    # In a checked static flow all blocks are reachable along the single
    # path of decreasing indices, ending at the return in block zero.
    bits = ["'0'" if s == -1 else "'1'" if s == -2 else f"raw.at({slots[s]})"
            for s in ir["blocks"][0]["output"]]
    return "\n".join(lines), ", ".join(bits)


def render(ir, bindings=()):
    checked = kernel(ir, "bind", bindings=bindings)
    if checked["params"]:
        raise Error("CUDA-Q needs bindings for " + ", ".join(checked["params"]))
    # Flow.validate checks the entire reserved declaration and the bound
    # angles. A user-defined model has no implicit complex realization.
    name = checked["coefficients"]["name"]
    if name is not None and not name.startswith("llvqm.dyadic/"):
        raise Error("CUDA-Q requires the standard complex coefficient profile or a dyadic stage")
    n = checked["qubits"]
    if not 1 <= n <= 20:
        raise Error("CUDA-Q state example requires 1 to 20 wires")
    # Check the original domain too, before optimization can remove operations.
    checked = kernel(checked, "reducePeriods")
    _static(checked)
    body, bits = _static(kernel(optimize(checked), "reducePeriods"))
    return f"""// LLVQM CUDA-Q export. Exact ideal gates, binary64 simulator angles.
// Profile: {name or "complex"} embedded in C. Global phase: exact.
// q[k] is logical wire k. The caller supplies {n} distinct wires.
#include <cudaq.h>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

__qpu__ void llvqm_apply(cudaq::qview<> q) {{
{body}
}}

__qpu__ void llvqm_state() {{
  cudaq::qvector q({n});
  llvqm_apply(q);
}}

__qpu__ void llvqm_read() {{
  cudaq::qvector q({n});
  llvqm_apply(q);
  mz(q);
}}

std::string llvqm_public(const std::string &raw) {{
  return std::string{{{bits}}};
}}

#ifndef LLVQM_CUDAQ_LIBRARY
int main() {{
  auto state = cudaq::get_state(llvqm_state);
  std::cout << std::setprecision(17);
  for (std::size_t i = 0; i < (std::size_t{{1}} << {n}); ++i) {{
    std::vector<int> basis({n});
    for (std::size_t k = 0; k < basis.size(); ++k)
      basis[k] = (i >> k) & 1;
    const auto z = state.amplitude(basis);
    std::cout << "amplitude " << i << " " << z.real() << " " << z.imag() << "\\n";
  }}
  auto counts = cudaq::sample(1024, llvqm_read);
  for (auto [raw, count] : counts) {{
    const auto bits = llvqm_public(raw);
    std::cout << "sample " << raw << " " << (bits.empty() ? "-" : bits)
              << " " << count << "\\n";
  }}
}}
#endif
"""
