"""Histogram on the six disputed labels for the seven-bit code theorem.

Each generated statement imports the source case Input from the first
counting build. This rerun has no opportunity to change the forest.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from counted import Ledger, WIDTH, write
from replay import BOARD, SOURCE, read_modules, ensure


def bin_number(m):
    return ((m >> 16) & 7) + ((m >> 32) & 56)


def proof(trees):
    if len(trees) == 1:
        return trees[0]
    mid = len(trees)//2
    return f"(Small.Done.pair {proof(trees[:mid])} {proof(trees[mid:])})"


def sections(rec, label, size, lines):
    masks = Ledger("dead"+label, rec).masks
    n = (len(masks)+size-1)//size
    limit = (len(masks)+n-1)//n
    checks = []
    for i in range(0, len(masks), limit):
        checks.append((i, sum(1 << (WIDTH*bin_number(m)) for m in masks[i:i+limit])))
    ensure(len(checks) == n, "chunk count")
    name = "data"+label
    for j, (i, z) in enumerate(checks):
        tail = f"((evaluate {name}).sites.drop {i})"
        goal = f"Small.End {name} {i}" if j == n-1 else f"Small.hist ({tail}.take {limit}) ="
        tactic = "unfold Small.End; decide +kernel" if j == n-1 else "decide +kernel"
        lines.append(f"theorem bin{label}_{j} : {goal} {hex(z)} := by {tactic}")
    rhs = f"bin{label}_{n-1}"
    for j in range(n-2, -1, -1):
        rhs = (f"(Small.merge (a := {name}) (i := {checks[j][0]}) (k := {limit}) "
               f"bin{label}_{j} {rhs})")
    total = sum(z for _, z in checks)
    lines.extend([f"theorem hist{label} : Small.Done (.single {name}) {hex(total)} :=",
                  f"  Small.fromEnd {rhs}", ""])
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
        name = "Bins"+tag
        lines = ["import Counted.SmallScan", "import Counted.Shard"+tag] + header
        original = (SOURCE/f"Cases{tag}.lean").read_text(encoding="utf8")
        labels = [m[1] for m in BOARD.finditer(original)]
        n, total = 0, 0
        for label in labels:
            k, val = sections(records["dead"+label], label, size, lines)
            n += k
            total += val
        root = "bins"+tag
        lines.extend([f"theorem {root} : Small.Done group{tag} {hex(total)} :=",
                      "  " + proof(["hist"+label for label in labels]), "",
                      f"#print axioms {root}", "end Counted", ""])
        reports[name] = write(dest/(name+".lean"), lines)
        reports[name].update(cases=labels, slices=n)
        grand += total
        merges.append(root)
        print(name, n, flush=True)
    lines = ["import Counted.Archive"] + ["import Counted."+n for n in reports] + header
    lines.extend([f"theorem archive_bins : Small.Done archive {hex(grand)} :=",
                  "  " + proof(merges), "", "#print axioms archive_bins", "end Counted", ""])
    cells = [(grand >> (WIDTH*i)) & ((1 << WIDTH)-1) for i in range(64)]
    ensure(sum(cells) == 2037386 and grand >> (WIDTH*64) == 0, "total")
    scores = [sum(c for j, c in enumerate(cells) if i & j)-176000*i.bit_count()
              for i in range(64)]
    ensure(max(scores) == 38712 and scores.index(38712) == 21, "maximum")
    # 44,250 at depth seven gives the sharp separation at depth four.
    sharp = [v - 1000*i.bit_count() for i, v in enumerate(scores)]
    ranking = sorted(range(64), key=sharp.__getitem__, reverse=True)
    ensure(ranking[:2] == [21, 37] and [sharp[i] for i in ranking[:3]] ==
           [35712, 34598, 34563], "sharp comparison")
    return dict(upstream_lf_sha256=digest, slice_limit=size, shards=reports,
                slices=sum(x["slices"] for x in reports.values()),
                archive=write(dest/"Histogram.lean", lines),
                number=hex(grand), histogram=cells, prices=scores,
                price_per_label=176000, prices177000=sharp)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--size",type=int,default=3900)
    p.add_argument("--out",type=Path,required=True)
    a = p.parse_args()
    if a.out.exists() or a.size < 1:
        p.error("expected a fresh output directory and positive size")
    report = generate(a.out, a.size)
    (a.out/"histogram.json").write_bytes((json.dumps(report,indent=2)+"\n").encode("utf8"))
    print("PASS six-symbol histogram proposals")


if __name__ == "__main__":
    main()
