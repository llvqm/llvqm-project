"""SWAP proposals with optional bounded lookahead. The Lean kernel reconstructs and checks every stream."""
from collections import deque
from heapq import nsmallest

from .core import Error, kernel
from .profiles import UnknownCapability


class RouteError(Error):
    def __init__(self, code, message, block, instruction, lines=None, *, stage=None, origins=()):
        from .debug_info import _points
        self.code = code
        self.detail = message
        self.locations = []
        self.transformed = None
        if not stage:
            origins = (dict(block=block, instruction=instruction),)
        for origin in origins:
            site = (lines or {}).get((origin["block"], origin["instruction"]))
            if isinstance(site, dict):
                self.locations.extend(_points(site))
        if stage:
            self.transformed = dict(stage=stage, block=block, instruction=instruction)
            self.block = self.instruction = self.line = None
            super().__init__(f"{stage} block {block}, instruction {instruction}: {message}")
            return
        self.block = block
        self.instruction = instruction
        self.line = site if isinstance(site, int) else None
        if len(self.locations) == 1 and not self.locations[0].get("candidate"):
            self.line = self.locations[0]["line"]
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


def interactions(block):
    return [op["wires"] for op in block["ops"]
            if len(op["wires"]) == 2 and op["name"] != "barrier"]


class Lookahead:
    """Bounded beam search on a connected set of bidirectional SWAP edges."""

    @staticmethod
    def eligible(labels, pairs):
        return 1 < len(pairs) <= 128 and len(labels) <= 24

    def __init__(self, paths):
        self.paths = paths
        self.routes = {}
        self.dist = {}
        for source in paths.moves:
            row = {source: 0}
            queue = deque([source])
            while queue:
                a = queue.popleft()
                for b in paths.moves[a]:
                    if b not in row:
                        row[b] = row[a] + 1
                        queue.append(b)
            self.dist[source] = row

    def _choices(self, a, b):
        """Split a shortest path at each possible edge for the actual gate."""
        if (a, b) in self.routes:
            return self.routes[a, b]
        choices = []
        remaining = 3

        def visit(u, edges):
            nonlocal remaining
            if u == b:
                for i in range(len(edges)):
                    choices.append(edges[:i] + edges[i+1:][::-1])
                remaining -= 1
                return
            for v in self.paths.moves[u]:
                if remaining and self.dist[b][v] < self.dist[b][u]:
                    visit(v, edges + ((u, v),))

        visit(a, ())
        if self.paths.reverse:
            choices.reverse()
        self.routes[a, b] = choices
        return choices

    def _penalty(self, layout, cost, ahead):
        return 12 * cost + sum(w * self.dist[layout[u]][layout[v]]
                               for (u, v), w in zip(ahead, (8, 6, 5, 4, 3, 3, 2, 2)))

    def way_back(self, layout, target):
        """Exchanges that turn one layout into the other, on the occupied wires."""
        layout, goal, links = list(layout), list(target), self.paths.moves
        at = {a: q for q, a in enumerate(layout)}
        edges = [(a, b) for a in sorted(links) for b in links[a] if a < b]
        moves = []

        def swap(a, b):
            u, v = at[a], at[b]
            layout[u], layout[v], at[a], at[b] = b, a, v, u
            moves.append((a, b))

        def gain(edge):
            a, b = edge
            u, v = self.dist[goal[at[a]]], self.dist[goal[at[b]]]
            return u.get(a, 0) + v.get(b, 0) - u.get(b, 0) - v.get(a, 0)

        while layout != goal:
            best = max(edges, key=gain)
            if gain(best) <= 0:
                break
            swap(*best)
        # Finish on spanning trees, from the leaves inwards.
        wire = {a: q for q, a in enumerate(goal)}
        parent = {}
        order = []
        for root in sorted(links):
            if root in parent:
                continue
            parent[root] = None
            queue = deque([root])
            while queue:
                a = queue.popleft()
                order.append(a)
                for b in links[a]:
                    if b not in parent:
                        parent[b] = a
                        queue.append(b)

        def ancestors(a):
            row = [a]
            while parent[row[-1]] is not None:
                row.append(parent[row[-1]])
            return row

        for leaf in reversed(order):
            down, up = ancestors(leaf), ancestors(layout[wire[leaf]])
            while len(down) > 1 and len(up) > 1 and down[-2] == up[-2]:
                down.pop()
                up.pop()
            route = up + down[-2::-1]
            for a, b in zip(route, route[1:]):
                swap(a, b)
        return tuple(moves)

    def plan(self, start, pairs, beam=16, *, target=None, tail=()):
        """Keep the cheapest history per layout, then score eight future gates.

        The gates in `tail` follow the planned ones. With a `target` the cost
        of the way back to that layout decides at the end.
        """
        if len(self.dist[start[0]]) != len(start):
            return None
        layouts = {tuple(start): (0, ())}
        for i, (x, y) in enumerate(pairs):
            pool = {}
            for layout, (cost, history) in layouts.items():
                for moves in self._choices(layout[x], layout[y]):
                    updated = list(layout)
                    for a, b in moves:
                        u, v = updated.index(a), updated.index(b)
                        updated[u], updated[v] = b, a
                    key = tuple(updated)
                    score = cost + len(moves)
                    if key not in pool or score < pool[key][0]:
                        pool[key] = score, history + (moves,)
            if len(pool) > beam:
                ahead = [*pairs[i+1:i+9], *tail]
                layouts = {k: pool[k] for k in nsmallest(
                    beam, pool, key=lambda k: self._penalty(k, pool[k][0], ahead))}
            else:
                layouts = pool
        if target is not None:
            best = min(layouts, key=lambda k: layouts[k][0] + len(self.way_back(k, target)))
        else:
            best = min(layouts, key=lambda k: self._penalty(k, layouts[k][0], tail))
        return best, *layouts[best]


def refine_layout(ir, topology, layout, rng, rules=None):
    """Estimate the SWAP cost backwards and forwards before submitting a layout."""
    if topology["allToAll"] or (len(ir["blocks"]) != 1 and rules in (1, 2)):
        return None
    # Successors have lower indices, so this is an execution order.
    pairs = [pair for block in reversed(ir["blocks"]) for pair in interactions(block)]
    if not Lookahead.eligible(layout, pairs):
        return None
    edges = {tuple(edge) for edge in topology["edges"]}
    if all((layout[x], layout[y]) in edges for x, y in pairs):
        return None
    links = Paths(topology, range(topology["capacity"])).moves
    degree = max(map(len, links.values()))
    centers = [q for q in links if len(links[q]) == degree]
    best = None
    # Random connected patches explore different physical subgraphs. Keep
    # the first greedy placement in the comparison and cap estimation work.
    for i in range(min(32, 12000 // (len(layout) * len(pairs)))):
        patch = layout
        if i:
            patch = [rng.choice(centers)]
            while len(patch) < len(layout):
                frontier = [v for u in patch for v in links[u] if v not in patch]
                if not frontier:
                    break
                patch.append(rng.choice(frontier))
            if len(patch) != len(layout):
                continue
            if i % 2:
                rng.shuffle(patch)
        search = Lookahead(Paths(topology, patch))
        backward = search.plan(patch, pairs[::-1], beam=10)
        if backward is None:
            continue
        labels = backward[0]
        _, cost, _ = search.plan(labels, pairs)
        if best is None or cost < best[0]:
            best = cost, list(labels)
    return best[1] if best else None


def successors(block):
    test = block["test"]
    return () if test == -1 else (block["one"],) if test == -2 else (block["one"], block["zero"])


class Joint:
    """Keep layouts across blocks. All edges into a block carry one layout.

    Blocks that every path visits decide the layouts. A block in an arm, or a
    block whose exit is already determined, ends with the way back.
    """

    def __init__(self, blocks, labels, paths, lookahead, lines):
        self.blocks, self.paths, self.lines = blocks, paths, lines
        self.lookahead = lookahead
        self.search = Lookahead(paths)
        self.pairs = [interactions(b) for b in blocks]
        # Exits and entries joined by an edge share one layout.
        self.parent = {}
        for i, block in enumerate(blocks):
            for k in successors(block):
                a, b = self._find(("in", k)), self._find(("out", i))
                if a != b:
                    self.parent[a] = b
        self.layouts = {("in", len(blocks) - 1): tuple(labels)}
        self.join = self._joins()
        self.hints = [None] * len(blocks)

    def _find(self, x):
        root = x
        while root in self.parent:
            root = self.parent[root]
        while x != root:
            self.parent[x], x = root, self.parent[x]
        return root

    def _joins(self):
        """The nearest block on every path to the end, as in schedule()."""
        join = []
        for block in self.blocks:
            ends = successors(block)
            a, b = (ends[0], ends[-1]) if ends else (-1, -1)
            while a != b:
                if a > b:
                    a = join[a]
                else:
                    b = join[b]
            join.append(a)
        return join

    def _group(self, first):
        """Consecutive common blocks that one search can plan together."""
        group, exits, count = [], set(), 0
        i = first
        while i != -1 and self.hints[i] is None:
            count += len(self.pairs[i])
            entry, out = self._find(("in", i)), self._find(("out", i))
            if group and (count > 128 or out in exits or entry in self.layouts
                          or entry in exits and entry != self._find(("out", group[-1]))):
                break
            group.append(i)
            if out in self.layouts:
                break
            exits |= {entry, out}
            i = self.join[i]
        return group

    def _ahead(self, i):
        tail = []
        while i != -1 and len(tail) < 8:
            tail += self.pairs[i]
            i = self.join[i]
        return tail[:8]

    def _moves(self, start, i, j):
        moves = self.paths.path(start)
        if moves is None:
            if start[::-1] in self.paths.edges:
                raise RouteError("direction", f"only the reverse edge of {start} exists",
                                 i, j, self.lines)
            raise RouteError("disconnected", f"no SWAP path for {start} on these wires",
                             i, j, self.lines)
        return [(e["a"], e["b"]) for e in moves]

    def _apply(self, layout, moves):
        layout = list(layout)
        for a, b in moves:
            u, v = layout.index(a), layout.index(b)
            layout[u], layout[v] = b, a
        return tuple(layout)

    def _rows(self, group, layout, planned):
        """Hints that keep each exchange, and the layout after each block."""
        rows, ends = [], []
        for i in group:
            row = []
            for j, op in enumerate(self.blocks[i]["ops"]):
                moves = ()
                if len(op["wires"]) == 2 and op["name"] != "barrier":
                    moves = (next(planned) if planned is not None else
                             self._moves(tuple(layout[q] for q in op["wires"]), i, j))
                    layout = self._apply(layout, moves)
                row.append((moves, bool(moves)))
            rows.append(row)
            ends.append(layout)
        return rows, ends

    def _plan(self, group):
        start = self.layouts[self._find(("in", group[0]))]
        last = group[-1]
        final = self._find(("out", last))
        target = self.layouts.get(final) if self.blocks[last]["test"] != -1 else None
        pairs = [pair for i in group for pair in self.pairs[i]]
        tail = () if target is not None else self._ahead(self.join[last])
        planned = None
        if (self.lookahead and len(start) <= 24 and len(pairs) <= 128
                and (len(pairs) > 1 or pairs and (tail or target is not None))):
            planned = self.search.plan(start, pairs, target=target, tail=tail)
        rows, ends = self._rows(group, start, iter(planned[2]) if planned else None)
        if target is not None:
            back = self.search.way_back(ends[-1], target)
            cost = sum(len(moves) for row in rows for moves, _ in row) + len(back)
            single = None
            if len(group) == 1 and start == target and cost:
                single = [(self._moves(tuple(start[q] for q in op["wires"]), last, j)
                           if len(op["wires"]) == 2 and op["name"] != "barrier" else (), False)
                          for j, op in enumerate(self.blocks[last]["ops"])]
            if single and 2 * sum(len(moves) for moves, _ in single) <= cost:
                rows = [single]
            elif back:
                rows[-1].append((back, True))
            ends[-1] = target
        for i, row, end in zip(group, rows, ends):
            self.hints[i] = [dict(moves=[dict(a=a, b=b) for a, b in moves], keep=keep)
                             for moves, keep in row]
            if self.blocks[i]["test"] != -1:
                self.layouts[self._find(("out", i))] = end
            # The arms in between return to the layout at their entry.
            if i != last:
                self.layouts[self._find(("in", self.join[i]))] = end

    def propose(self):
        # Every predecessor has a higher index, so the entry layout is known.
        for i in reversed(range(len(self.blocks))):
            if self.hints[i] is None:
                self._plan(self._group(i))
        return self.hints


def propose(ir, labels, topology, *, retain=False, reverse=False, lookahead=False, lines=None,
            rules=None):
    if len(labels) != ir["qubits"] or len(labels) != len(set(labels)):
        raise Error("expected a distinct physical address for every logical wire")
    if any(type(q) is not int or not 0 <= q < topology["capacity"] for q in labels):
        raise Error("placement exceeds device capacity")
    if not topology["allToAll"] and topology["edges"] is None:
        raise UnknownCapability("unknown coupling graph")
    paths = Paths(topology, labels, reverse)
    if retain and not paths.full and rules not in (1, 2):
        return Joint(ir["blocks"], labels, paths, lookahead, lines).propose()
    hints = []
    for i, block in enumerate(ir["blocks"]):
        layout = list(labels)
        row = []
        planned = None
        if lookahead and retain and block["test"] == -1 and not paths.full:
            pairs = interactions(block)
            if Lookahead.eligible(labels, pairs):
                result = Lookahead(paths).plan(labels, pairs)
                if result is not None:
                    planned = iter(result[2])
        for j, op in enumerate(block["ops"]):
            moves = []
            if len(op["wires"]) == 2 and op["name"] != "barrier":
                start = tuple(layout[q] for q in op["wires"])
                moves = (paths.path(start) if planned is None else
                         [dict(a=a, b=b) for a, b in next(planned)])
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


def control_graph(ir, rules=None):
    """Obtain the compact specialized DAG, in successor-first order.

    An earlier version of the rules reproduces the graph of an older build.
    """
    try:
        return kernel(ir, "structure", **({} if rules is None else {"rules": rules}))
    except Error as exc:
        if "structured branch view exceeds" in str(exc):
            raise UnknownCapability(str(exc)) from exc
        raise


def schedule(ir, rules=None):
    """End each pair of arms at its nearest common postdominator."""
    graph = control_graph(ir, rules)
    # All edges go to smaller indices. The already computed postdominators
    # form a tree rooted at the virtual exit (-1), even for multiple returns.
    parent = []
    for node in graph:
        if node["test"] == -1:
            parent.append(-1)
            continue
        a, b = node["one"], node["zero"]
        while a != b:
            if a > b:
                a = parent[a]
            else:
                b = parent[b]
        parent.append(a)

    left = 100_000

    def visit(i, stop):
        nonlocal left
        nodes = []
        while i != stop:
            left -= 1
            if left < 0:
                raise UnknownCapability("structured output exceeds 100000 block visits")
            node = graph[i]
            nodes.append(dict(block=node["block"]))
            join = parent[i]
            if node["test"] >= 0:
                nodes.append(dict(slot=node["test"], one=visit(node["one"], join),
                                  zero=visit(node["zero"], join)))
            i = join
        return nodes

    return visit(len(graph)-1, -1)


def check_control(ir, profile, lines=None, rules=None):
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

    items = schedule(ir, rules)
    visit(items, 0)
    return items
