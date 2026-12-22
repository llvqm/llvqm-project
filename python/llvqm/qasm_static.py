"""Finite OpenQASM elaboration. Only exact affine angles enter a block."""
import re
from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations
from openqasm3 import ast as a
from .core import Error, instruction


# Leave room for the exact numerator and denominator, including binary64
# subnormal values as written by QPY. Check before constructing powers of ten.
MAX_DECIMAL_DIGITS = 2048
MAX_EXPONENT = 2048
EXPANSION_LIMIT = 100_000
# A decimal can have both a mantissa and an exponent at their limits.
MAX_COMPONENT = 10 ** (MAX_DECIMAL_DIGITS + MAX_EXPONENT)


def bounded(value):
    if abs(value.numerator) >= MAX_COMPONENT or value.denominator > MAX_COMPONENT:
        raise Error("OpenQASM intermediate angle exceeds digit limit")
    return value


def decimal(text):
    text = text.replace("_", "")
    digits, _, exponent = text.lower().partition("e")
    if (len(digits.replace(".", "")) > MAX_DECIMAL_DIGITS or
            (exponent and (len(exponent.lstrip("+-")) > 4 or abs(int(exponent)) > MAX_EXPONENT))):
        raise Error("OpenQASM decimal literal exceeds digit or exponent limit")
    return F(text)


def add(x, y):
    z = x.copy()
    for k,v in y.items():
        z[k] = bounded(z.get(k, 0) + v)
    return z


def scale(k, x):
    return {s: bounded(k*v) for s,v in x.items()}


def pi(k=1):
    return {"pi": F(k)}


def render(x):
    terms = []
    for k,v in x.items():
        if not v:
            continue
        bounded(v)
        p = str(v.numerator)
        if k:
            p = ("" if p == "1" else "-" if p == "-1" else p+"*") + k
        terms.append(p if v.denominator == 1 else p+"/"+str(v.denominator))
    return "+".join(terms) or "0"


def value(x, env, lines=()):
    if isinstance(x,a.Identifier):
        if x.name in env:
            return env[x.name]
        if x.name in ("pi","π","tau","τ"):
            return pi(2 if x.name in ("tau","τ") else 1), False
        return {x.name:F(1)}, False
    if isinstance(x,a.IntegerLiteral):
        return {"":bounded(F(x.value))}, True
    if isinstance(x,a.FloatLiteral):
        s = x.span
        # The parser's end_column may equal the token's start. Scan the
        # numeric token at that offset before Python can round its value.
        text = str(x.value)
        if lines and s:
            chunk = lines[s.start_line-1][s.start_column:]
            token = re.match(r"[\s(]*((?:\d[\d_]*(?:\.[\d_]*)?|\.[\d_]+)(?:[Ee][+-]?[\d_]+)?)",chunk)
            if not token:
                raise Error("unreadable decimal literal")
            text = token[1]
        return {"":decimal(text)}, False
    if isinstance(x,a.UnaryExpression) and x.op.name == "-":
        inner, is_int = value(x.expression,env,lines)
        return scale(-1,inner), is_int
    if isinstance(x,a.BinaryExpression):
        left, li = value(x.lhs,env,lines)
        right, ri = value(x.rhs,env,lines)
        op = x.op.name
        if op in ("+", "-"):
            return add(left,scale(1 if op == "+" else -1,right)), li and ri
        if op == "*" and set(left) == {""}:
            left, right = right, left
        if op in ("*", "/", "%") and set(right) == {""}:
            d = right[""]
            if not d and op != "*":
                raise Error("division by zero")
            if op == "%":
                if not (li and ri):
                    raise Error("expected integer remainder")
                return {"":left[""] % d}, True
            if op == "/" and li and ri:
                return {"":F(left[""] // d)}, True
            return scale(d if op == "*" else F(1)/d, left), li and ri
    raise Error("non-affine OpenQASM expression")


def integer(x,env):
    v, ok = value(x,env)
    if not ok or set(v) != {""}:
        raise Error("expected a constant integer")
    return int(v[""])


def inverse(g, q, args):
    if g == "sx":
        return [("rx",q,[pi(F(-1,2))]), ("gphase",[],[pi(F(-1,4))])]
    g = {"s":"sdg","sdg":"s","t":"tdg","tdg":"t"}.get(g,g)
    angles = [scale(-1,x) for x in args]
    if g in ("U","cu"):
        angles[1], angles[2] = angles[2], angles[1]
    return [(g,q,angles)]


def phase(q, t):
    if len(q) <= 2:
        return [(("gphase","p","cp")[len(q)],q,[t])]
    if len(q) > 13:
        raise Error("controlled phase expansion exceeds budget")
    out = []
    # Product of bits as a sum over nonempty subset parities.
    for k in range(1,len(q)+1):
        arg = scale(F((-1)**(k+1), 2**(len(q)-1)),t)
        for subset in combinations(q,k):
            parity = [("cx",[b,subset[-1]],[]) for b in subset[:-1]]
            out.extend(parity + [("p",[subset[-1]],[arg])] + parity[::-1])
    return out


def controlled(outer,g,q,args):
    if g == "id":
        return []
    if g == "gphase":
        return phase(outer,args[0])
    qs = outer+q
    direct = {"x":"cx","cx":"ccx","y":"cy","z":"cz","h":"ch","p":"cp",
              "rx":"crx","ry":"cry","rz":"crz","swap":"cswap"}
    if len(outer) == 1 and g in direct:
        return [(direct[g],qs,args)]
    if g == "x" and len(outer) == 2:
        return [("ccx",qs,[])]
    fixed = {"s":F(1,2),"sdg":F(-1,2),"t":F(1,4),"tdg":F(-1,4),"z":1,"cz":1}
    if g in fixed:
        return phase(qs,pi(fixed[g]))
    if g in ("p","cp"):
        return phase(qs,args[0])
    controls, target = qs[:-1], qs[-1:]
    if g in ("x","cx","ccx"):
        h = [("h",target,[])]
        return h+phase(qs,pi())+h
    if g in ("h","ch"):
        return phase(qs,pi()) + controlled(controls,"ry",target,[pi(F(1,2))])
    if g in ("sx","y","cy"):
        k = F(1,2) if g == "sx" else F(1)
        return phase(controls,pi(k/2)) + controlled(controls,"rx" if g == "sx" else "ry",target,[pi(k)])
    if g in ("swap","cswap"):
        x,y = qs[-2:]
        ab = controlled(qs[:-2]+[x],"x",[y],[])
        return ab + controlled(qs[:-2]+[y],"x",[x],[]) + ab
    if g in ("U","cu"):
        t,f,l = args[:3]
        extra = phase(controls,args[3]) if g == "cu" else []
        return extra+phase(qs,l)+controlled(controls,"ry",target,[t])+phase(qs,f)
    if g in ("rz","crz","rx","crx","ry","cry"):
        h = [("h",target,[])]
        before = [] if g.endswith("z") else h if g.endswith("x") else [("sdg",target,[])]+h
        after = [] if g.endswith("z") else h if g.endswith("x") else h+[("s",target,[])]
        return before+phase(controls,scale(F(-1,2),args[0]))+phase(qs,args[0])+after
    raise Error(f"unsupported controlled gate {g}")


def normalize(name,q,args,from_qpy):
    g = {"u":"U","cnot":"cx","CX":"cx","phase":"p","u1":"p","cphase":"cp"}.get(name,name)
    if g == "u2":
        # Qiskit's U2 is U(pi/2, phi, lambda) with no additional phase.
        g = "U" if from_qpy else "u3"
        args = [pi(F(1,2)), *args]
    if g in ("U","u3") and len(args)==3 and not from_qpy:
        # QASM U carries exp(i θ/2), stdgates u3 cancels the φ and λ phases.
        off = scale(F(1,2),args[0]) if g=="U" else scale(F(-1,2),add(args[1],args[2]))
        return [("gphase",[],[off]),("U",q,args)]
    if name == "CX":
        return [("p",q[:1],[pi(F(1,2))]),("cx",q,args)]
    return [(g,q,args)]


class Expander:
    def __init__(self,source,from_qpy):
        # ANTLR counts only LF when assigning token spans.
        self.lines = source.split("\n")
        self.from_qpy = from_qpy
        self.defs = {}
        self.constants = {}
        self.remaining = EXPANSION_LIMIT

    def spend(self,n):
        self.remaining -= n
        if self.remaining < 0:
            raise Error("OpenQASM expansion limit exceeded")

    def gates(self,s,qs,env,refs,active=()):
        self.spend(1)
        if getattr(s,"duration",None):
            raise Error("gate durations unsupported")
        is_phase = isinstance(s,a.QuantumPhase)
        name = "gphase" if is_phase else s.name.name
        args = [value(x,env,self.lines)[0] for x in ([s.argument] if is_phase else s.arguments)]
        wires = [refs(b,qs,env) for b in s.qubits]
        size = max(map(len,wires), default=1)
        if any(len(v) not in (1,size) for v in wires):
            raise Error("incompatible register broadcast")
        for i in range(size):
            q = [v[i%len(v)] for v in wires]
            if len(set(q)) != len(q):
                raise Error("repeated OpenQASM operand")
            mods = []
            for m in s.modifiers:
                k = integer(m.argument,env) if m.argument else 1
                kind = m.modifier.name
                if kind in ("ctrl","negctrl"):
                    if not 1 <= k <= len(q):
                        raise Error("invalid control count")
                    mods.append((kind,q[:k]))
                    q = q[k:]
                else:
                    mods.append((kind,k))
            if name in self.defs:
                if name in active:
                    raise Error("recursive gate definition")
                d = self.defs[name]
                local = {x.name:[j] for x,j in zip(d.qubits,q,strict=True)}
                values = {**self.constants, **{x.name:(v,False) for x,v in zip(d.arguments,args,strict=True)}}
                body = []
                for inner in d.body:
                    if not isinstance(inner,(a.QuantumGate,a.QuantumPhase)):
                        raise Error("unsupported gate body")
                    body.extend(self.gates(inner,local,values,refs,active+(name,)))
            else:
                body = normalize(name,q,args,self.from_qpy)
            for kind, arg in reversed(mods):
                if kind in ("inv","pow"):
                    count = -1 if kind=="inv" else arg
                    if count < 0:
                        body = [op for item in body[::-1] for op in inverse(*item)]
                    self.spend(len(body)*abs(count))
                    body = body*abs(count)
                elif kind in ("ctrl","negctrl"):
                    flip = [("x",[j],[]) for j in arg] if kind=="negctrl" else []
                    converted = []
                    for item in body:
                        seq = controlled(arg,*item)
                        self.spend(len(seq))
                        converted.extend(seq)
                    body = flip + converted + flip
                else:
                    raise Error("unsupported gate modifier")
            self.spend(len(body))
            yield from body

    def expand(self,code,qs,refs,env=None):
        if env is None:
            env = dict(self.constants)
        result = []
        for s in code:
            self.spend(1)
            if isinstance(s,a.ForInLoop):
                indices = s.set_declaration
                if isinstance(indices,a.RangeDefinition) and indices.start and indices.end:
                    lo,hi = integer(indices.start,env),integer(indices.end,env)
                    step = integer(indices.step,env) if indices.step else 1
                    vals = range(lo,hi+(1 if step>0 else -1),step)
                elif isinstance(indices,a.DiscreteSet):
                    vals = [integer(x,env) for x in indices.values]
                else:
                    raise Error("expected a bounded integer loop")
                for k in vals:
                    self.spend(1)
                    result.extend(self.expand(s.block,qs,refs,{**env,s.identifier.name:({"":F(k)},True)}))
            elif isinstance(s,a.BranchingStatement):
                result.append((replace(s,if_block=self.expand(s.if_block,qs,refs,env),
                                       else_block=self.expand(s.else_block,qs,refs,env)),env))
            elif isinstance(s,(a.QuantumGate,a.QuantumPhase)):
                result.extend(instruction(g,*q,angles=list(map(render,args)))
                              for g,q,args in self.gates(s,qs,env,refs))
            elif isinstance(s,a.QuantumReset):
                wires = refs(s.qubits,qs,env)
                self.spend(len(wires))
                result.extend(instruction("reset",q) for q in wires)
            elif isinstance(s,a.QuantumBarrier):
                groups = (refs(ref,qs,env) for ref in s.qubits) if s.qubits else qs.values()
                wires = []
                for group in groups:
                    self.spend(len(group))
                    wires.extend(group)
                result.append(instruction("barrier", *wires))
            else:
                result.append((s,env))
        return result
