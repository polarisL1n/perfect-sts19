"""Build the matching frontier and serialize all 56 generated Lean files.

The order of the search, packing decisions, and Lean layout are compatibility
requirements for the artifact. The computation does not read a Lean input.
Numbers in the matching tuples are zero based; exported Lean rows are one based.
The Lean declaration templates reproduce the Apache-2.0 Goldbach sources.
"""
from __future__ import annotations

import itertools
from collections import Counter
from dataclasses import dataclass, field

PREFIX = "Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSeven"
LO = range(16)
A, B, C = 16, 17, 18
MISSING = -1
ORDERS = tuple(itertools.permutations((A, B, C)))
Row = tuple[int, ...]
CORE = ((A, B, C),) + tuple((A + i % 2, i, (i+1) % 16) for i in LO)
WIDTH = 48
BATCH = 7


def require(condition: bool, problem: str) -> None:
    if not condition:
        raise ValueError(problem)


def show(row: Row) -> str:
    require(len(row) == 16 and all(x in LO for x in row), "incomplete matching")
    return "".join(format(x, "x") for x in row)


def triples(row: Row):
    yield from CORE
    for i, j in enumerate(row):
        if j > i:
            yield C, i, j


def pack(row: Row) -> tuple[int, int]:
    """Translate exactly the assigned undirected triples into two Lean Nats."""
    occupied = sum(1 << (21*i) for i in range(1, 20))
    table = 0
    for triple in triples(row):
        for x, y, z in itertools.permutations(triple):
            offset = 20*(x+1) + y+1
            table |= (z+1) << (5*offset)
            occupied |= 1 << offset
    return table, occupied


def earlier(row: Row, lookup: list[list[int]]) -> int | None:
    """Find the first known strict improvement, with a known tie prefix.

    The walk can stop early when the current third matching has a hole.
    The index records the first occurrence of each visited point.
    """
    if row[0] == MISSING:
        return None
    for order, (x, y, z) in enumerate(ORDERS):
        for base in LO:
            p = base
            path = []
            index = {}
            for i in LO:
                path.append(p)
                index.setdefault(p, i)
                p = lookup[y if i%2 else x][p]
                if p == MISSING:
                    break
            for i, p in enumerate(path):
                dest = index.get(lookup[z][p])
                old = row[i]
                if old == MISSING or dest is None or dest > old:
                    break
                if dest < old:
                    return order + (base << 3) + (i << 7) + (dest << 11)
    return None


def obstruction(table: list[list[int]], i: int, j: int) -> int | None:
    """Test each orientation of the proposed triple (C,i,j)."""
    for orientation, (x, a, b) in enumerate(((C, i, j), (i, C, j), (j, C, i))):
        for d in range(19):
            if d in (C, i, j):
                continue
            v = a
            for t in range(1, 8):
                v = table[d if t % 2 else x][v]
                if v == MISSING:
                    break
                if t in (3, 5, 7) and v == b:
                    return (orientation * 19) + d
    return None


@dataclass(slots=True)
class Node:
    row: Row
    better: int | None = None
    seed: int | None = None
    cut: int | None = None
    free: int | None = None
    branches: list[int | Node] = field(default_factory=list)
    cost: float = 1.0

    def ref(self) -> str:
        if self.seed is not None:
            return f"dead{self.seed:03d}.weaken"
        require(self.cut is not None, "missing part number")
        return f"up{self.cut:03d}"


@dataclass(slots=True)
class Part:
    top: Node
    refs: list[Node]
    bits: int


class Frontier:
    """Build the proof frontier without a precomputed list of matching rows."""

    def __init__(self) -> None:
        self.tally = Counter()
        self.seeds: list[Row] = []
        self.parts: list[Part] = []
        self.root = self._grow((MISSING,) * 16)
        self._split(self.root, root=True)
        require(self.root.cut == len(self.parts)-1, "root is not last")

    def _grow(self, row: Row) -> Node:
        table = [[MISSING]*19 for _ in range(19)]
        for tri in triples(row):
            for x, y, z in itertools.permutations(tri):
                table[x][y] = z
        result = Node(row, earlier(row, table))
        if result.better is not None:
            self.tally["earlier"] += 1
            result.cost = 2 + 0.6 * (1 + (result.better >> 7 & 15))
            return result
        if MISSING not in row:
            self.tally["complete"] += 1
            result.seed = len(self.seeds)
            self.seeds.append(row)
            return result
        self.tally["pivot"] += 1
        result.free = i = row.index(MISSING)
        for j in LO:
            if j == i or row[j] != MISSING or table[i][j] != MISSING:
                continue
            code = obstruction(table, i, j)
            if code is not None:
                self.tally["cycle"] += 1
                result.branches.append(code)
                result.cost += 0.35
            else:
                nxt = list(row)
                nxt[i], nxt[j] = j, i
                child = self._grow(tuple(nxt))
                self.tally["descend"] += 1
                result.branches.append(child)
                result.cost += child.cost
        return result

    def _split(self, tree: Node, root: bool = False) -> float:
        """Historical chunk sizes use fractional weights, not bit counts."""
        if tree.free is None:
            return tree.cost
        current = tree.cost
        options = []
        for sub in tree.branches:
            if isinstance(sub, Node):
                residual = self._split(sub)
                current += residual - sub.cost
                if sub.cut is None and residual > 10 and sub.free is not None:
                    options.append((residual, sub))
        if current >= 375:
            for size, sub in sorted(options, key=lambda pair: -pair[0]):
                if current < 300:
                    break
                self._emit(sub)
                current -= size - 1
        if current >= 250 or root:
            self._emit(tree)
            return 1
        return current

    def _emit(self, tree: Node) -> None:
        require(tree.cut is None, "cut twice")
        refs: list[Node] = []
        fields: list[tuple[int, int]] = []

        def visit(n: Node) -> None:
            if n.better is not None:
                fields.append((n.better << 2, 17))
            elif n.seed is not None or n.cut is not None:
                fields.append((1 + 4*len(refs), 12))
                refs.append(n)
            else:
                require(n.free is not None, "unlabelled pivot")
                fields.append((2 + 4*n.free, 6))
                for edge in n.branches:
                    if isinstance(edge, int):
                        fields.append((1 + 2*edge, 7))
                    else:
                        fields.append((0, 1))
                        visit(edge)

        visit(tree)
        stream = 1
        for value, size in reversed(fields):
            require(0 <= value < (1 << size), "front field overflow")
            stream = (stream << size) | value
        tree.cut = len(self.parts)
        self.parts.append(Part(tree, refs, stream))


def state(row: Row) -> str:
    t, m = pack(row)
    return f"(0x{t:x}, 0x{m:x})"


def cases(front: Frontier, streams: list[int]) -> dict[str, bytes]:
    require(len(streams) == len(front.seeds), "missing record")
    ordered = sorted(range(len(streams)), key=lambda n: -streams[n].bit_length())
    groups = [[] for _ in range(WIDTH)]
    for ix, n in enumerate(ordered):
        sweep, target = divmod(ix, WIDTH)
        groups[WIDTH-1-target if sweep % 2 else target].append(n)
    modules = {}
    for j, ids in enumerate(groups):
        body = f"import {PREFIX}.Engine\n\nnamespace Sts19\n"
        for n in ids:
            name = format(n, "03d")
            body += f"""
def board{name} : Nat × Nat := {state(front.seeds[n])}

set_option maxRecDepth 200000 in
set_option maxHeartbeats 500000000 in
theorem dead{name} : Dead board{name} :=
  certified 0x{streams[n]:x} (by decide +kernel)
"""
        modules[f"Cases{j:02d}.lean"] = (body + "\nend Sts19\n").encode()
    return modules


def fragments(front: Frontier) -> dict[str, bytes]:
    groups = [f"import {PREFIX}.Relabel\n\nnamespace Sts19\n" for _ in range(BATCH)]
    cat = "".join(f"import {PREFIX}.{name}{j:02d}\n"
                  for name, limit in (("Cases", WIDTH), ("Front", BATCH))
                  for j in range(limit)) + "\nnamespace Sts19\n"
    for j, part in enumerate(front.parts):
        name = format(j, "03d")
        pool = ",\n   ".join(state(x.row) for x in part.refs)
        groups[j%BATCH] += f"""
def node{name} : Nat × Nat := {state(part.top.row)}

def sub{name} : List (Nat × Nat) :=
  [{pool}]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem descend{name} (h : Reduced sub{name}) : PartialDead node{name} :=
  reduced_check sub{name} h 0x{part.bits:x} (by decide +kernel)
"""
        links = "\n    ".join(f"reduced_cons {x.ref()} (" for x in part.refs)
        proof = links + "reduced_nil" + ")" * len(part.refs)
        cat += f"""
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem up{name} : PartialDead node{name} :=
  descend{name} (by
    exact {proof})
"""
    r = format(front.root.cut, "03d")
    cat += f"""
theorem noCanon (G : Table) (hc : Canon G) : False := by
  have h : initRows 16 = node{r} := by decide +kernel
  exact eliminate (h.symm ▸ up{r}) hc

end Sts19
"""
    out = {f"Front{j:02d}.lean": (body + "\nend Sts19\n").encode()
           for j, body in enumerate(groups)}
    out["Catalogue.lean"] = cat.encode()
    return out
