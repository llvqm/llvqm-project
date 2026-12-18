"""Shortest SWAP proposals. The Lean kernel reconstructs and checks every stream."""
from collections import deque

from .core import Error, kernel
from .profiles import UnknownCapability


class RouteError(Error):
    def __init__(self, code, message, block, instruction, lines=None):
        self.code = code
        self.block = block
        self.instruction = instruction
        self.line = (lines or {}).get((block, instruction))
        location = f"line {self.line}" if self.line else f"block {block}, instruction {instruction}"
        super().__init__(f"{location}: {message}")


def graph(profile):
    edges = profile.get("coupling")
    if edges is None:
        raise UnknownCapability("unknown coupling graph")
    full = edges == "all-to-all"
    if not full and not isinstance(edges, list):
        raise UnknownCapability("invalid coupling graph")
    return dict(edges=None if full else edges, allToAll=full, capacity=profile["qubits"])


class Paths:
    """Search over two ordered endpoints. A move may exchange either endpoint."""
    def __init__(self, topology, labels, reverse=False):
        self.full = topology["allToAll"]
        self.edges = {tuple(edge) for edge in topology["edges"] or []}
        self.moves = {i: [] for i in labels}
        self.reverse = reverse
        for a, b in self.edges:
            if a in self.moves and b in self.moves and (b, a) in self.edges:
                self.moves[a].append(b)
        for neighbors in self.moves.values():
            neighbors.sort(reverse=reverse)
        self.cache = {}

    def path(self, start):
        if self.full or start in self.edges:
            return []
        if start in self.cache:
            return self.cache[start]
        queue = deque([(start, [])])
        seen = {start}
        while queue:
            pair, route = queue.popleft()
            if pair in self.edges:
                self.cache[start] = route
                return route
            for i in ((1, 0) if self.reverse else (0, 1)):
                a = pair[i]
                for b in self.moves[a]:
                    if b in pair:
                        continue
                    changed = (pair[0], b) if i else (b, pair[1])
                    if changed not in seen:
                        seen.add(changed)
                        queue.append((changed, route + [dict(a=a, b=b)]))
        return None


def propose(ir, labels, topology, *, retain=False, reverse=False, lines=None):
    if len(labels) != ir["qubits"] or len(labels) != len(set(labels)):
        raise Error("expected a distinct physical address for every logical wire")
    if any(type(q) is not int or not 0 <= q < topology["capacity"] for q in labels):
        raise Error("placement exceeds device capacity")
    if not topology["allToAll"] and topology["edges"] is None:
        raise UnknownCapability("unknown coupling graph")
    paths = Paths(topology, labels, reverse)
    hints = []
    for i, block in enumerate(ir["blocks"]):
        layout = list(labels)
        row = []
        for j, op in enumerate(block["ops"]):
            moves = []
            if len(op["wires"]) == 2 and op["name"] != "barrier":
                start = tuple(layout[q] for q in op["wires"])
                moves = paths.path(start)
                if moves is None:
                    if start[::-1] in paths.edges:
                        raise RouteError("direction", f"only the reverse edge of {start} exists",
                                         i, j, lines)
                    raise RouteError("disconnected", f"no SWAP path for {start} on these wires",
                                     i, j, lines)
            keep = bool(moves and retain and block["test"] == -1)
            if keep:
                for edge in moves:
                    a, b = layout.index(edge["a"]), layout.index(edge["b"])
                    layout[a], layout[b] = layout[b], layout[a]
            row.append(dict(moves=moves, keep=keep))
        hints.append(row)
    return hints


def route(ir, profile, labels, **options):
    topology = graph(profile)
    hints = propose(ir, labels, topology, **options)
    result = kernel(ir, "route", device=profile["device"], revision=profile["revision"],
                    graph=topology, placement=labels, hints=hints)
    return dict(**result, hints=hints)


def schedule(ir):
    """Use Lean's path specialization. Emit a common suffix once at each join."""
    def visit(tree):
        nodes = []
        while True:
            kind, value = next(iter(tree.items()))
            nodes.append(dict(block=value["block"]))
            if kind == "done":
                return nodes
            if kind == "next":
                tree = value["tail"]
                continue
            if kind != "branch":
                raise Error("incomplete control-flow tree")
            left = visit(value["one"])
            right = visit(value["zero"])
            tail = []
            while left and right and left[-1] == right[-1]:
                tail.append(left.pop())
                right.pop()
            nodes.append(dict(slot=value["slot"], one=left, zero=right))
            return nodes + tail[::-1]
    return visit(kernel(ir, "structure"))


def check_control(ir, profile, lines=None):
    """Verify the actual structured conditions. DAG devices retain their graph."""
    if profile.get("branch") is None or profile.get("mid_measure") is None:
        raise UnknownCapability("feedback capabilities are unknown")
    if profile["device"] == "h2":
        return None
    if not profile["branch"]:
        for i, b in enumerate(ir["blocks"]):
            if b["test"] >= 0:
                raise RouteError("branch", "target has no conditional execution", i, len(b["ops"]), lines)
        measured = set()
        i = len(ir["blocks"])-1
        while True:
            b = ir["blocks"][i]
            for j, op in enumerate(b["ops"]):
                if op["name"] == "measure":
                    q, = op["wires"]
                    if q in measured:
                        raise RouteError("repeat", "repeated readout is unavailable", i, j, lines)
                    measured.add(q)
                elif measured and op["name"] != "barrier":
                    raise RouteError("mid-measure", "only terminal readout is supported", i, j, lines)
            if b["test"] == -1:
                return None
            i = b["one"]

    def visit(nodes, depth):
        last = None
        for item in nodes:
            if "block" in item:
                last = item["block"]
                for j, op in enumerate(ir["blocks"][last]["ops"]):
                    if depth and op["name"] in profile["forbidden_in_branch"]:
                        raise RouteError("conditional-op", f"{op['name']} inside a conditional",
                                         last, j, lines)
            else:
                if depth and "if_else" in profile["forbidden_in_branch"]:
                    raise RouteError("nested", "nested conditionals are unavailable",
                                     last, len(ir["blocks"][last]["ops"]), lines)
                visit(item["one"], depth+1)
                visit(item["zero"], depth+1)

    items = schedule(ir)
    visit(items, 0)
    return items
