"""Command-line policy and source diagnostics for checked quantum circuits."""
from .core import Error, kernel
from .debug_info import _points
from .diagnostics import Diagnostic, InvalidOption, emit


GROUPS = {
    "all": ("unused-measurement", "unused-qubit", "unused-parameter"),
    "extra": ("inverse-pair", "zero-rotation", "redundant-reset", "repeated-measurement"),
}
CODES = frozenset(code for group in GROUPS.values() for code in group)


def add_options(parser):
    parser.add_argument("-W", action="append", default=[], dest="warning_flags", metavar="OPTION",
                        help="circuit checks: -Wall, -Wextra, -Werror, -W[no-]NAME, -W[no-]error=NAME. "
                             "Names: " + ", ".join(sorted(CODES)))


class Warnings:
    """Specific flags override groups, and later flags of equal specificity win."""

    def __init__(self, flags):
        enabled, overrides, severity = set(), {}, {}
        fatal = False
        for flag in flags:
            on = not flag.startswith("no-")
            name = flag.removeprefix("no-")
            if name == "error":
                fatal = on
            elif name in GROUPS:
                if on:
                    enabled.update(GROUPS[name])
                else:
                    enabled.difference_update(GROUPS[name])
            elif name in CODES:
                overrides[name] = on
            elif name.startswith("error=") and name[6:] in CODES:
                severity[name[6:]] = on
                if on:
                    overrides[name[6:]] = True
            else:
                raise InvalidOption(f"unknown warning option -W{flag}, see llvqm -S --help")
        self.enabled = {code: severity.get(code, fatal) for code in CODES
                        if overrides.get(code, code in enabled)}
        self.errors = 0

    def __bool__(self):
        return bool(self.enabled)

    def scan(self, ir, origin, locations=None, *, prior_wires=(), prefix=False):
        for issue in kernel(ir, "warnings", priorWires=list(prior_wires)):
            code = issue["code"]
            if code not in self.enabled or (prefix and code == "unused-qubit"):
                continue
            points = []
            context = {"input": str(origin)}
            if issue["site"] is not None:
                i, j = issue["site"]
                points = _points((locations or {}).get((i, j)))
                context.update(block=i, instruction=j)
            fatal = self.enabled[code]
            self.errors += int(fatal)
            kind = "error" if fatal else "warning"
            flag = "-Werror=" if fatal else "-W"
            emit(Diagnostic(f"{issue['message']} [{flag}{code}]", "-W"+code, kind, points, context=context))

    def scan_link(self, programs, labels, locations):
        """Coherent prefixes share the entry's wires. Diagnose unused wires once."""
        prior = set()
        for i, (ir, label, sites) in enumerate(zip(programs, labels, locations, strict=True)):
            if ir["format"] != "llvqm.ir/1":
                raise Error("circuit warnings require version 1")
            prefix = i < len(programs) - 1
            self.scan(ir, label, sites, prefix=prefix, prior_wires=sorted(prior))
            if prefix:
                prior.update(q for b in ir["blocks"] for op in b["ops"]
                             if op["name"] != "barrier" for q in op["wires"])

    def finish(self):
        if self.errors:
            if self.errors == 1:
                raise Error("1 circuit warning treated as an error")
            raise Error(f"{self.errors} circuit warnings treated as errors")
