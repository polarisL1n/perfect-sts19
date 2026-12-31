"""Compare the two fixed-row polynomials with a direct count of all coefficients.

Run with Python 3.10+ from the project root.
    python -B scripts/symmetry_check.py
The formulas appear in research/SYMMETRY_RATE.md, equations (7) and (8).
No Lean files, proof certificates or saved numerical answers are read.
"""

from collections import Counter
from itertools import product
import json
from math import comb

from series import symmetric


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def fixed_polynomial(n, rotation):
    """Expand orbit-marking weights, counting an orbit of length two once."""
    result = Counter()
    ends = [(0, 0)] if rotation else product(range(3), repeat=2)
    for i, j in ends:
        free = n if rotation else n - 1 - i - j
        for b in range(free // 3 + 1):
            for c in range((free - 3*b) // 5 + 1):
                r = free - 2*b - 4*c
                placements = comb(r, b) * comb(r-b, c)
                if rotation:
                    placements, rem = divmod(n * placements, r)
                    check(not rem, "nonintegral cyclic placement count")
                # series.symmetric(r) is R_(r+1) in the note.
                poly = Counter({(0, 0): placements * symmetric(r)})
                for step, power in [((1, 0), (i, j).count(1)), ((0, 1), (i, j).count(2)),
                                    ((2, 0), b), ((0, 2), c)]:
                    for _ in range(power):
                        updated = Counter()
                        for (x, y), count in poly.items():
                            updated[x + step[0], y + step[1]] += count
                            updated[x, y] -= count
                        poly = updated
                result.update(poly)
    check(min(result.values()) >= 0, "negative coefficient")
    return +result


def enumerate_invariants(n, rotation):
    """Generate invariant matchings, checking connectivity and neighbourhoods."""
    m = 2*n
    vertices = range(m)
    g = [(i+n if rotation else -i) % m for i in vertices]
    a = [i ^ 1 for i in vertices]
    b = [(i + (1 if i % 2 else -1)) % m for i in vertices]
    row = [-1] * m
    if not rotation:
        row[0], row[n] = n, 0
    profile = Counter()
    total = 0

    def connected(factor):
        vertex = 0
        for k in range(1, n+1):
            vertex = row[factor[vertex]]
            if vertex == 0:
                return k == n
        return False

    def match(free):
        nonlocal total
        if free:
            x, *others = free
            row[x], row[g[x]] = g[x], x
            match(others)
            for pos, site in enumerate(others):
                for y in (site, g[site]):
                    row[x], row[y] = y, x
                    row[g[x]], row[g[y]] = g[y], g[x]
                    match(others[:pos] + others[pos+1:])
            return
        total += 1
        first = connected(a)
        check(first == connected(b), "the two unions disagree")
        if not first:
            return
        neighbours = [frozenset((a[v], b[v], row[v])) for v in vertices]
        triangle_deg = sum(len(neighbours[v] & neighbours[u])
                           for v in vertices for u in neighbours[v])
        check(triangle_deg % 6 == 0, "oriented triangle incidences")
        twins = sum(comb(d, 2) for d in Counter(neighbours).values())
        profile[triangle_deg // 6, twins] += 1

    match([v for v in vertices if v < g[v]])
    return total, profile


def run(max_sites=10):
    cases = []
    for n in range(4, max_sites+2):
        for rotation in (False, True):
            t = n if rotation else n-1
            if t > max_sites or (rotation and n % 2 == 0):
                continue
            total, direct = enumerate_invariants(n, rotation)
            counts = [1, 1]
            for k in range(2, t+1):
                counts.append(counts[-1] + 2*(k-1)*counts[-2])
            check(total == counts[t], "incomplete enumeration")
            check(direct == fixed_polynomial(n, rotation), "polynomial mismatch")
            check(sum(direct.values()) == symmetric(t), "unrestricted total")
            cases.append({
                "m": 2*n,
                "involution": "half-turn" if rotation else "vertex reflection",
                "sites": t,
                "invariant_matchings": total,
                "compatible": sum(direct.values()),
                "admissible": direct[0, 0],
                "by_triangle_and_twin_count": {
                    f"{i},{j}": value for (i, j), value in sorted(direct.items())
                },
            })
    return {"max_sites": max_sites, "cases": cases}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
