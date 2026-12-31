"""Generate Lean obligations for the first-eligible-rank matrix.

Each shard imports the exact input constants of Counted. Only the discovery
of the order uses coverage.json. The Lean checks determine the permutation,
its whole matrix, and the inequalities on the matrix independently.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
import json
from pathlib import Path

from counted import Ledger, WIDTH, write
from replay import BOARD, SOURCE, read_modules, ensure

ROOT = Path(__file__).resolve().parents[1]
ORDER = json.loads((ROOT/"benchmarks/coverage.json").read_bytes())["order"]
ensure(sorted(ORDER) == list(range(57)), "permutation")
RANK = {v:i for i,v in enumerate(ORDER)}


@lru_cache(None)
def ranked(m):
    ranks = [i for w,i in RANK.items() if m & (1 << w)]
    return 1+min(ranks), sum(1 << (WIDTH*i) for i in ranks), len(ranks) == 1


def packet(masks):
    rows = [0]*58
    for m in masks:
        tag,x,alone = ranked(m)
        rows[tag] += x
        if alone:
            rows[0] += x
    return sum(x << (WIDTH*57*i) for i,x in enumerate(rows))


def proof(trees):
    if len(trees) == 1:
        return trees[0]
    mid = len(trees)//2
    return f"(Ranked.Done.pair {proof(trees[:mid])} {proof(trees[mid:])})"


def sections(rec, label, size, lines):
    masks = Ledger("dead"+label, rec).masks
    n = (len(masks)+size-1)//size
    limit = (len(masks)+n-1)//n
    checks = []
    for i in range(0, len(masks), limit):
        checks.append((i, packet(masks[i:i+limit])))
    ensure(len(checks) == n, "chunk count")
    name = "data"+label
    for j, (i, z) in enumerate(checks):
        tail = f"((evaluate {name}).sites.drop {i})"
        goal = f"Ranked.End {name} {i}" if j == n-1 else f"Ranked.matrix ({tail}.take {limit}) ="
        tactic = "unfold Ranked.End; decide +kernel" if j == n-1 else "decide +kernel"
        lines.append(f"theorem part{label}_{j} : {goal} {hex(z)} := by {tactic}")
    rhs = f"part{label}_{n-1}"
    for j in range(n-2, -1, -1):
        rhs = (f"(Ranked.merge (a := {name}) (i := {checks[j][0]}) (k := {limit}) "
               f"part{label}_{j} {rhs})")
    total = sum(z for _, z in checks)
    lines.extend([f"theorem mat{label} : Ranked.Done (.single {name}) {hex(total)} :=",
                  f"  Ranked.fromEnd {rhs}", ""])
    return n, total


def generate(out, size):
    records, _, meta = read_modules(SOURCE)
    digest = meta["sha256_sorted_concatenation_lf"]
    dest = out/"Counted"
    dest.mkdir(exist_ok=False, parents=True)
    reports = {}
    header = ["", "namespace Counted", "", "set_option maxRecDepth 200000",
              "set_option maxHeartbeats 950000000", ""]
    merges = []
    grand = 0
    for i in range(48):
        tag = f"{i:02d}"
        name = "Matrix"+tag
        lines = ["import Counted.RankScan", "import Counted.Shard"+tag] + header
        original = (SOURCE/f"Cases{tag}.lean").read_text(encoding="utf8")
        labels = [m[1] for m in BOARD.finditer(original)]
        n, total = 0, 0
        for label in labels:
            k, val = sections(records["dead"+label], label, size, lines)
            n += k
            total += val
        root = "matrix"+tag
        lines.extend([f"theorem {root} : Ranked.Done group{tag} {hex(total)} :=",
                      "  " + proof(["mat"+label for label in labels]), "",
                      f"#print axioms {root}", "end Counted", ""])
        reports[name] = write(dest/(name+".lean"), lines)
        reports[name].update(cases=labels, slices=n)
        grand += total
        merges.append(root)
        print(name, n, flush=True)
    lines = ["import Counted.Archive"] + ["import Counted."+n for n in reports] + header
    lines.extend([f"theorem archive_matrix : Ranked.Done archive {hex(grand)} :=",
                  "  " + proof(merges), "", "#print axioms archive_matrix", "end Counted", ""])

    row = write(dest/"Matrices.lean", lines)
    cells = [[(grand >> (WIDTH*(57*i+j))) & ((1 << WIDTH)-1)
              for j in range(57)] for i in range(58)]
    ensure(sum(cells[i+1][i] for i in range(57)) == 2037386, "site count")
    ensure(not (grand >> (WIDTH*57*58)), "width")
    return dict(upstream_lf_sha256=digest, slice_limit=size, shards=reports,
                slices=sum(x["slices"] for x in reports.values()),
                archive=row, number=hex(grand), cells=cells, order=ORDER)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--size",type=int,default=850)
    p.add_argument("--out",type=Path,required=True)
    a = p.parse_args()
    if a.out.exists() or a.size < 1:
        p.error("expected a fresh output directory and positive size")
    report = generate(a.out, a.size)
    (a.out/"matrix.json").write_bytes((json.dumps(report,indent=2)+"\n").encode("utf8"))
    print("PASS incidence matrix proposals")


if __name__ == "__main__":
    main()
