#!/usr/bin/env python3
"""Count the 25-block seeds independently, then audit the Lean certificate index.

The counting argument is in research/COLOURED_GRAPH.md. This script is untrusted.
It does not execute Lean or the certificate generator, or verify proof payloads.
Python 3.10+ standard library. The --counts-only mode needs no Lean files.
"""

import argparse
import itertools
import json
import re
from collections import Counter, defaultdict
from functools import cache
from math import comb, prod
from pathlib import Path

SOURCE = (Path(__file__).resolve().parents[1] / "Conjectures" /
          "SteinerFourFiveTwentyOne" / "FirstCycleTypeSeven")
N = 16
VERTICES = range(N)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def canonical(parts):
    """Two matchings whose superposition has the indicated even cycle lengths."""
    a, b = {}, {}
    i = 0
    for m in parts:
        for j in range(i, i + m, 2):
            k = i + (j + 2 - i) % m
            a[j], a[j + 1] = j + 1, j
            b[j + 1], b[k] = k, j + 1
        i += m
    return a, b


def cycle_type(a, b):
    """Shared edges of the residual matchings count as cycles of length 2."""
    left = set(a)
    parts = []
    while left:
        v = min(left)
        n = 0
        while v in left:
            left.remove(v)
            left.remove(a[v])
            v = b[a[v]]
            n += 2
        parts.append(n)
    return tuple(sorted(parts))


def splice(a, x, y):
    """Join two alternating paths using xy and retain only their endpoints."""
    u, v = a[x], a[y]
    result = {k: m for k, m in a.items() if k != x and k != y}
    result[u], result[v] = v, u
    return result


@cache
def completions(parts):
    """Count C with A+C and B+C both connected. Relabel only free positions."""
    if parts == (2,):
        return 1
    a, b = canonical(parts)
    x = 0
    return sum(completions(cycle_type(splice(a, x, y), splice(b, x, y)))
               for y in a if y not in (x, a[x], b[x]))


def edge(i, j):
    return tuple(sorted((i % N, j % N)))


TRIANGLES = [frozenset([edge(i, i + 2)]) for i in VERTICES]
TWINS = [frozenset([edge(i - 1, i + 2), edge(i, i + 3)]) for i in VERTICES]


def exclusion_terms(events):
    """Multiply the factors 1 - 1_{E subset C}, collecting equal monomials."""
    terms = {frozenset(): 1}
    for event in events:
        updated = defaultdict(int, terms)
        for fixed, c in terms.items():
            union = fixed | event
            if len({k for e in union for k in e}) == 2 * len(union):
                updated[union] -= c
        terms = {f: c for f, c in updated.items() if c}
    return terms


@cache
def forced_count(edges):
    """Apply every prescribed chord *before* forgetting vertex labels."""
    a, b = canonical((N,))
    for x, y in sorted(edges):
        if len(a) == 2:
            return 1
        if a[x] == y or b[x] == y:
            return 0
        a, b = splice(a, x, y), splice(b, x, y)
    return completions(cycle_type(a, b))


def inclusion_exclusion():
    report = {}
    for name, events in [("Hamiltonian", []), ("triangle_free", TRIANGLES),
                         ("twin_free", TWINS), ("both_free", TRIANGLES + TWINS)]:
        coeff = exclusion_terms(events)
        signed = [0] * (1 + N // 2)
        for edges, c in coeff.items():
            signed[len(edges)] += c * forced_count(edges)
        report[name] = dict(terms=len(coeff), by_forced_edges=signed, rows=sum(signed))
    return report


def cyclic_count(m):
    """Return the labelled placement counts and binomial moments by (k,l)."""
    placements, moments = {}, {}
    for k in range(m // 3 + 1):
        for l in range((m - 3 * k) // 5 + 1):
            r = m - 2 * k - 4 * l
            n, remainder = divmod(m * comb(r, k) * comb(r - k, l), r)
            check(r >= 2 and not (r % 2) and not remainder, "invalid cyclic placement")
            placements[k, l] = n
            moments[k, l] = n * completions((r,))
    return placements, moments


def expand(moments):
    """Expand sum b[k,l] * (z - 1)^k (w - 1)^l in the ordinary basis."""
    distribution = Counter()
    for (k, l), n in moments.items():
        for i in range(k + 1):
            for j in range(l + 1):
                distribution[i, j] += n * comb(k, i) * comb(l, j) * (-1)**(k + l - i - j)
    check(min(distribution.values()) >= 0, "negative coefficient")
    check(sum(distribution.values()) == moments[0, 0], "total coefficient count")
    return +distribution


def marked_intersections(m):
    """Enumerate simultaneous chord prescriptions, without a spacing rule.

    A prefix survives only if all chords form a matching and neither alternating
    system closes a cycle early. Common edges of two prescriptions are reused.
    A branch ending with two endpoints may close both paths using the last edge.
    """
    events = []
    for x in range(m):
        events.append((1, 0, [(x, (x + 2) % m)]))
        events.append((0, 1, [(x, (x + 3) % m), ((x + 1) % m, (x + 4) % m)]))
    placements, moments = Counter(), Counter()

    def visit(i, k, l, chord, a, b):
        placements[k, l] += 1
        moments[k, l] += completions(cycle_type(a, b)) if a else 1
        for j in range(i, len(events)):
            dk, dl, edges = events[j]
            assigned, u, v = chord.copy(), a, b
            for x, y in edges:
                if assigned.get(x) == y:
                    continue
                if x in assigned or y in assigned:
                    break
                if len(u) == 2:
                    u, v = {}, {}
                else:
                    if u[x] == y or v[x] == y:
                        break
                    u, v = splice(u, x, y), splice(v, x, y)
                assigned[x], assigned[y] = y, x
            else:
                visit(j + 1, k + dk, l + dl, assigned, u, v)

    visit(0, 0, 0, {}, *canonical((m,)))
    return placements, moments


def brute_force(m):
    """Generate all perfect matchings and test neighbourhoods directly."""
    a, b = canonical((m,))
    c = {}
    histogram = Counter()
    all_rows = 0

    def pair(free):
        nonlocal all_rows
        if free:
            x, *others = free
            for j, y in enumerate(others):
                c[x], c[y] = y, x
                pair(others[:j] + others[j+1:])
            return
        all_rows += 1
        if cycle_type(a, c) != (m,) or cycle_type(b, c) != (m,):
            return
        neighbours = [frozenset([a[x], b[x], c[x]]) for x in range(m)]
        tri = sum(len(neighbours[x] & neighbours[c[x]]) for x in range(m)) // 2
        twins = sum(comb(t, 2) for t in Counter(neighbours).values())
        histogram[tri, twins] += 1

    pair(list(range(m)))
    check(all_rows == prod(range(1, m, 2)), "incomplete matching enumeration")
    return histogram


def general_audit(m, validate):
    placements, moments = cyclic_count(m)
    coeff = expand(moments)
    values = dict(compatible=moments[0, 0], admissible=coeff[0, 0],
                  by_triangle_and_twin_count={f"{i},{j}": n for (i, j), n in coeff.items()})
    if validate:
        p, q = marked_intersections(m)
        check(p == placements and q == moments, f"intersection check failed for m={m}")
        values["checked_intersections"] = sum(p.values())
        if m <= 14:
            check(brute_force(m) == coeff, f"brute-force census failed for m={m}")
            values["checked_all_matchings"] = prod(range(1, m, 2))
    return values


A, B = canonical((N,))


def orbit(c):
    """All normalised rows from the six colour orders and sixteen starts."""
    rows = set()
    for a, b, d in itertools.permutations((A, B, c)):
        for r in VERTICES:
            path, inverse = [], {}
            x = r
            for j in VERTICES:
                inverse[x] = j
                path.append(x)
                x = (a if j % 2 == 0 else b)[x]
            check(x == r and len(inverse) == N, "disconnected pair of matchings")
            rows.add(bytes(inverse[d[p]] for p in path))
    return rows


def obstructions(c):
    """Use graph neighbourhoods directly, without the modular chord formulas."""
    neighbours = [frozenset([A[x], B[x], c[x]]) for x in VERTICES]
    check(all(len(s) == 3 for s in neighbours), "repeated edge")
    triangle = any(neighbours[x] & neighbours[y] for x in VERTICES for y in neighbours[x])
    twin = len(set(neighbours)) != N
    return triangle, twin


def enumerate_rows():
    """Expand labelled endpoint states without using symmetry or preselected seeds."""
    matching = bytearray(N)

    def extend(a, b):
        x = min(a)
        if len(a) == 2:
            y = a[x]
            matching[x], matching[y] = y, x
            yield bytes(matching)
            return
        for y in a:
            if y not in (x, a[x], b[x]):
                matching[x], matching[y] = y, x
                yield from extend(splice(a, x, y), splice(b, x, y))

    yield from extend(A, B)


def direct_cycles(c):
    """Build the triples explicitly and scan all 171 partial two-link graphs."""
    colours = range(N, N + 3)
    triples = [tuple(colours)]
    for t, m in zip(colours, [A, B, c]):
        triples.extend((t, x, m[x]) for x in VERTICES if x < m[x])
    links = [[] for _ in range(N + 3)]
    for t, x, y in triples:
        links[t].append((x, y))
        links[x].append((t, y))
        links[y].append((t, x))
    bad = set()
    for p, q in itertools.combinations(range(N + 3), 2):
        graph = defaultdict(list)
        for u, v in links[p] + links[q]:
            if p in (u, v) or q in (u, v):
                continue
            graph[u].append(v)
            graph[v].append(u)
        seen = set()
        for initial in graph:
            if initial in seen:
                continue
            stack = [initial]
            component = set()
            while stack:
                x = stack.pop()
                if x not in component:
                    component.add(x)
                    stack.extend(graph[x])
            seen.update(component)
            if len(component) <= 8 and all(len(graph[x]) == 2 for x in component):
                bad.add(((p in colours) + (q in colours), len(component)))
    return bad


def exhaustive(report):
    """Check link graphs on one representative of every colour-permuting class."""
    rows = set(enumerate_rows())
    check(len(rows) == report["Hamiltonian"]["rows"], "Hamiltonian count")
    tally = defaultdict(Counter)
    by_multiplicity = Counter()
    examples = {}
    minimal = set()
    triangle_total = twin_total = 0
    for c in sorted(rows):
        if c not in rows:
            continue
        family = orbit(c)
        check(c == min(family) and family <= rows, "orbit overlap or missing row")
        rows.difference_update(family)
        tri, twin = obstructions(c)
        neighbours = [frozenset([A[x], B[x], c[x]]) for x in VERTICES]
        triangles = sum(len(neighbours[x] & neighbours[c[x]]) for x in VERTICES) // 2
        twins = sum(comb(t, 2) for t in Counter(neighbours).values())
        by_multiplicity[triangles, twins] += len(family)
        expected = set()
        if tri:
            expected.add((1, 4))
            triangle_total += len(family)
        if twin:
            expected.add((0, 6))
            twin_total += len(family)
        check(direct_cycles(c) == expected, "partial link criterion")
        if not tri and not twin:
            minimal.add(c)
        for m in family:
            chords = {edge(i, m[i]) for i in VERTICES if i < m[i]}
            check(triangles == sum(e <= chords for e in TRIANGLES), "triangle formula")
            check(twins == sum(e <= chords for e in TWINS), "twin formula")
        kind = (("triangles" if tri else "no_triangles") +
                ("_twins" if twin else "_no_twins"))
        tally[kind][len(family)] += 1
        examples.setdefault(kind, list(c))
    n = report["Hamiltonian"]["rows"]
    check(not rows and n - triangle_total == report["triangle_free"]["rows"], "triangle total")
    check(n - twin_total == report["twin_free"]["rows"], "twin total")
    census = {}
    for kind, sizes in sorted(tally.items()):
        census[kind] = dict(classes=sum(sizes.values()), by_orbit_size=dict(sizes),
                            rows=sum(k * v for k, v in sizes.items()), example=examples[kind])
    check(census["no_triangles_no_twins"]["rows"] == report["both_free"]["rows"],
          "intersection count")
    check(by_multiplicity == expand(cyclic_count(N)[1]), "bivariate census")
    return census, minimal


# The rest reads only the supplied generated Lean sources.
PACKED = r"\((0x[0-9a-f]+), (0x[0-9a-f]+)\)"
PAIR = re.compile(PACKED)
STATE = re.compile(r"^def (board|node)(\d{3}) : Nat × Nat := " + PACKED + "$", re.M)
FRONT = re.compile(r"^def sub(\d{3}) : List \(Nat × Nat\) :=\n  \[([^\]]*)\]$", re.M)
CASE_PROOF = re.compile(r"^theorem dead(\d{3}) : Dead board\1 :=\n"
                        r"  certified (0x[0-9a-f]+) \(by decide \+kernel\)$", re.M)
NODE_PROOF = re.compile(r"^theorem descend(\d{3}) \(h : Reduced sub\1\) : PartialDead node\1 :=\n"
                        r"  reduced_check sub\1 h (0x[0-9a-f]+) \(by decide \+kernel\)$", re.M)
JOINS = re.compile(r"^theorem up(\d{3}) : PartialDead node\1 :=\n"
                   r"  descend\1 \(by\n(.*?)\n\n", re.M | re.S)

ROOT = "up116"
INITIAL = {(17, 18, 19)} | {tuple(sorted((17 + i % 2, i + 1, (i + 1) % 16 + 1)))
                           for i in VERTICES}


def store_one(mapping, key, value):
    check(key not in mapping, f"duplicate declaration {key}")
    mapping[key] = value


def read_ledger(directory):
    states, bits, children, refs = {}, {}, {}, {}
    for kind, size in [("Cases", 48), ("Front", 7)]:
        filenames = sorted(directory.glob(f"{kind}*.lean"))
        check([f.stem for f in filenames] == [f"{kind}{i:02}" for i in range(size)], kind)
        for f in filenames:
            text = f.read_text(encoding="utf-8")
            for prefix, code, t, m in STATE.findall(text):
                key = ("dead" if prefix == "board" else "up") + code
                store_one(states, key, (int(t, 16), int(m, 16)))
            for code, payload in CASE_PROOF.findall(text):
                store_one(bits, "dead" + code, int(payload, 16).bit_length())
            for code, payload in NODE_PROOF.findall(text):
                store_one(bits, "up" + code, int(payload, 16).bit_length())
            for code, sub in FRONT.findall(text):
                pairs = PAIR.findall(sub)
                check(",\n   ".join(f"({t}, {m})" for t, m in pairs) == sub,
                      f"unexpected child list syntax in {f.name}")
                store_one(children, "up" + code, [(int(t, 16), int(m, 16)) for t, m in pairs])
    index = (directory / "Catalogue.lean").read_text(encoding="utf-8")
    for code, body in JOINS.findall(index):
        links = re.findall(r"reduced_cons (dead\d{3}|up\d{3})", body)
        store_one(refs, "up" + code, links)
    check("have h : initRows 16 = node116 := by decide +kernel" in index and
          "exact eliminate (h.symm ▸ up116) hc" in index, "unexpected root")
    expected_nodes = {f"up{i:03}" for i in range(117)}
    expected_cases = {f"dead{i:03}" for i in range(498)}
    check(set(children) == set(refs) == expected_nodes, "incomplete frontier declarations")
    check(set(states) == set(bits) == expected_nodes | expected_cases, "incomplete case declarations")
    check(len(set(states.values())) == len(states), "duplicate state")
    return states, bits, children, refs


def decode(state):
    t, m = state
    check(t.bit_length() <= 2000 and m.bit_length() <= 400, "oversized state")
    table = [[(t >> (5 * (20 * i + j))) & 31 for j in range(20)] for i in range(20)]
    blocks = set()
    for i in range(20):
        for j in range(20):
            k = table[i][j]
            check((m >> (20 * i + j)) & 1 == int(bool(k) or (0 < i == j)),
                  "inconsistent occupancy")
            if not k:
                continue
            check(i and j and k <= 19 and len({i, j, k}) == 3 and
                  table[j][i] == k and table[i][k] == j, "inconsistent ordered pair")
            blocks.add(tuple(sorted((i, j, k))))
    check(INITIAL <= blocks and all(19 in q or q in INITIAL for q in blocks),
          "unexpected block in seed")
    return blocks, table


def verify_tree(states, children, refs):
    visited = set()

    def visit(name):
        check(name not in visited, "repeated node or cycle")
        visited.add(name)
        arcs = refs.get(name, [])
        if name in refs:
            check([states[k] for k in arcs] == children[name], "state reference mismatch")
        for k in arcs:
            check(k.startswith("dead") or k < name, "forward reference")
            for v, w in zip(states[name], states[k]):
                check(v != w and v | w == w, "child does not extend parent")
        return 1 + max((visit(k) for k in arcs), default=0)

    height = visit(ROOT)
    check(visited == set(states), "unreachable state")
    return height


def expect_rejected(test, reason):
    try:
        test()
    except ValueError as error:
        check(str(error) == reason, f"unexpected failure {error}")
        return
    raise ValueError(f"negative control accepted, expected {reason}")


def negative_controls(states, children, refs):
    t, m = states[ROOT]
    expect_rejected(lambda: decode((t, m ^ (1 << 21))), "inconsistent occupancy")
    # The root has block {1,2,17}. Setting the low bit off makes the (1,2) entry 16.
    expect_rejected(lambda: decode((t ^ (1 << (5 * 22)), m)), "inconsistent ordered pair")
    swapped = dict(refs)
    swapped[ROOT] = refs[ROOT][::-1]
    expect_rejected(lambda: verify_tree(states, children, swapped), "state reference mismatch")
    missing = dict(states)
    missing["extra"] = t, m
    expect_rejected(lambda: verify_tree(missing, children, refs), "unreachable state")
    return ["occupancy bit", "third-point bit", "reversed references", "unreachable copy"]


def ledger_audit(directory, count, minimal):
    states, bits, children, refs = read_ledger(directory)
    height = verify_tree(states, children, refs)
    by_size, histogram = Counter(), Counter()
    all_blocks = {}
    covered, actual = set(), set()
    for name, state in states.items():
        blocks, table = decode(state)
        all_blocks[name] = blocks
        if name == ROOT:
            check(blocks == INITIAL, "root is not the initial state")
        if name.startswith("up"):
            by_size[len(blocks)] += 1
            continue
        check(len(blocks) == 25 and
              all(table[i][j] for i in range(1, 17) for j in (17, 18, 19)),
              "incomplete seed")
        row = bytes(y - 1 for y in table[19][1:17])
        check(not any(obstructions(row)), "seed contains a short-cycle obstruction")
        family = orbit(row)
        check(min(family) == row and covered.isdisjoint(family), "duplicate or nonminimal seed")
        covered.update(family)
        actual.add(row)
        histogram[len(family)] += 1
    for parent, descendants in refs.items():
        for child in descendants:
            check(all_blocks[parent] < all_blocks[child], "child changed an assigned triple")
    check(len(covered) == count, "counting audit disagrees with catalogue")
    if minimal is not None:
        check(actual == minimal, "independent row enumeration disagrees with catalogue")
    return dict(frontier_by_block_count=dict(by_size), distinct_states=len(states),
                max_children=max(map(len, refs.values())), height_vertices=height,
                reference_count=sum(map(len, refs.values())),
                case_payload_bits=sum(n for k, n in bits.items() if k.startswith("dead")),
                front_payload_bits=sum(n for k, n in bits.items() if k.startswith("up")),
                representatives=len(actual), distinct_rows=len(covered),
                by_orbit_size=dict(histogram), rejected=negative_controls(states, children, refs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=SOURCE,
                        help="directory containing Catalogue.lean")
    parser.add_argument("--counts-only", action="store_true", help="do not read Lean sources")
    parser.add_argument("--exhaustive", action="store_true",
                        help="also enumerate all labelled rows and scan every orbit representative")
    parser.add_argument("--cross-check", action="store_true",
                        help="test the general formula for even sizes 8 through 22")
    args = parser.parse_args()
    report = inclusion_exclusion()
    result = {"inclusion_exclusion": report}
    check(expand(cyclic_count(N)[1])[0, 0] == report["both_free"]["rows"],
          "cyclic formula and raw inclusion-exclusion disagree")
    if args.cross_check:
        result["cyclic_formula"] = {m: general_audit(m, True) for m in range(8, 23, 2)}
    minimal = None
    if args.exhaustive:
        result["independent_census"], minimal = exhaustive(report)
    if not args.counts_only:
        result["ledger"] = ledger_audit(args.source, report["both_free"]["rows"], minimal)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
