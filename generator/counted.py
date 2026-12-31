"""Generate kernel checks of the full witness relation for the recorded trees.

The generator proposes exact scalar sums. Every equality is a separate
decide +kernel theorem, and the cut lemma assembles successive slices.
Inputs are the state pair and bit stream literals of the original cases.
Only the generated Lean is required for checking.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from functools import lru_cache
import re
from typing import NamedTuple

from compact_check import Parallel
from replay import BOARD, SOURCE, Replay, read_modules, ensure

F = frozenset([16, 17, 18, 35, 36, 37])
N = F | {55}
G = F | {56}
J = G | N
H = J | {54}
T = H | set(range(38, 54))
SETS = [F, N, G, J, H, T]
WIDTH = 22
STRIDE = WIDTH * 57


def bitmap(labels):
    return sum(1 << n for n in labels)


@lru_cache(maxsize=None)
def contribution(mask):
    labels = {i for i in range(57) if mask & (1 << i)}
    ensure(labels and mask == bitmap(labels), "missing label")
    within = labels & H
    vectors = [labels, labels if len(labels) == 1 else set(),
               within if len(within) == 1 else set()]
    vectors.extend(labels if labels.isdisjoint(q) else set() for q in [H, T, F])
    scalar = [int(not labels.isdisjoint(q)) for q in SETS] + [1]
    n = sum(1 << (STRIDE*k + WIDTH*i) for k, values in enumerate(vectors) for i in values)
    return n + sum(v << (6*STRIDE + WIDTH*i) for i, v in enumerate(scalar))


class Ledger(Replay):
    def __init__(self, rid, rec):
        super().__init__({rid: rec})
        t, _ = rec.state
        self.rows = [[(t >> (5*(20*i+j))) & 31 for j in range(20)] for i in range(20)]
        self.masks = []
        self.visit(rid, 8)

    def cycle(self, i, j, k, tag):
        mask = Parallel.forward_mask(self, i, j, k)
        ensure(mask & (1 << tag), "legacy action has no witness")
        self.masks.append(mask)
        return super().cycle(i, j, k, tag)


class Entry(NamedTuple):
    batch: str
    proof: str
    values: tuple[int, int, int, int, int]


def numbers(x):
    return " ".join(map(str, x[:4])) + " " + hex(x[4])


def aggregate(entries):
    if len(entries) == 1:
        return entries[0]
    mid = len(entries)//2
    left, right = aggregate(entries[:mid]), aggregate(entries[mid:])
    v = tuple(a+b for a, b in zip(left.values, right.values))
    return Entry(f"(.pair {left.batch} {right.batch})",
                 f"(Checked.pair {left.proof} {right.proof})", v)


def finish(lines, entries, name):
    e = aggregate(entries)
    lines.extend([
        f"def {name} : Batch := {e.batch}",
        f"theorem {name}_checked : Checked {name} {numbers(e.values)} :=",
        "  " + e.proof, "",
        f"#print axioms {name}_checked",
        "end Counted", "",
    ])
    return Entry(name, name+"_checked", e.values)


def part(lines, label, rec, limit):
    rid = "dead"+label
    measurement = Ledger(rid, rec)
    event = measurement.counts[rid]
    n = len(measurement.masks)
    groups = (n + limit - 1)//limit
    size = (n + groups - 1)//groups
    sections = []
    for i in range(0, n, size):
        amount = sum(contribution(m) for m in measurement.masks[i:i+size])
        sections.append((i, amount))
    ensure(len(sections) == groups, "unexpected chunk count")
    p, d = event["pivots"], event["descents"]
    values = (1, p, d, n, sum(y for _, y in sections))
    name = "data"+label
    t, m = rec.state
    lines.extend([f"def {name} : Input := ⟨{hex(t)},{hex(m)},{hex(rec.code)}⟩",
                  f"theorem basic{label} : basic {name} {p} {d} {n} = true := by decide +kernel"])
    for j, (i, z) in enumerate(sections):
        tail = f"((evaluate {name}).sites.drop {i})"
        goal = f"Tail {name} {i}" if j == groups-1 else f"tally ({tail}.take {size}) ="
        tactic = "unfold Tail; decide +kernel" if j == groups-1 else "decide +kernel"
        lines.append(f"theorem step{label}_{j} : {goal} {hex(z)} := by {tactic}")
    proof = f"step{label}_{groups-1}"
    for j in range(groups-2, -1, -1):
        i, _ = sections[j]
        proof = (f"(cut (a := {name}) (i := {i}) (k := {size}) "
                 f"step{label}_{j} {proof})")
    lines.extend([f"theorem counted{label} : Checked (.single {name}) {numbers(values)} :=",
                  f"  single basic{label} {proof}", ""])
    return Entry("(.single "+name+")", "counted"+label, values), groups


def write(path, lines):
    data = "\n".join(lines).encode("utf8")
    with path.open("xb") as f:
        f.write(data)
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def generate(out, size, only=None):
    data, _, meta = read_modules(SOURCE)
    digest = meta["sha256_sorted_concatenation_lf"]
    dest = out / "Counted"
    dest.mkdir(exist_ok=False, parents=True)
    report = {"slices_at_most": size, "upstream_lf_sha256": digest, "shards": {}}
    groups, seen = [], set()
    settings = ["", "namespace Counted", "", "set_option maxRecDepth 200000",
                "set_option maxHeartbeats 950000000", ""]
    for j in range(48):
        src = (SOURCE/f"Cases{j:02d}.lean").read_text(encoding="utf8")
        labels = [m[1] for m in BOARD.finditer(src) if only is None or m[1] in only]
        if not labels:
            continue
        lines = ["import Counted.Scan"] + settings
        entries = []
        slices = 0
        for label in labels:
            ensure(label not in seen, "duplicate ID")
            seen.add(label)
            entry, parts = part(lines, label, data["dead"+label], size)
            entries.append(entry)
            slices += parts
        name = f"Shard{j:02d}"
        e = finish(lines, entries, "group"+str(j).zfill(2))
        groups.append(e)
        meta = write(dest/(name+".lean"), lines)
        meta.update(cases=labels, slices=slices, counts=e.values[:4])
        report["shards"][name] = meta
        print(name, slices, e.values[:4], flush=True)
    if only is not None:
        ensure(seen == only, "missing case")
        return report
    ensure(seen == {f"{i:03d}" for i in range(498)}, "wrong coverage")
    imports = ["import Counted."+name for name in report["shards"]]
    lines = imports + settings
    total = finish(lines, groups, "archive")
    ensure(total.values[:4] == (498, 757602, 757104, 2037386), "global counts")
    report["archive"] = write(dest/"Archive.lean", lines)
    report["counts"] = total.values[:4]
    report["columns"] = hex(total.values[-1])
    report["distinct_masks"] = contribution.cache_info().currsize
    report["slices"] = sum(e["slices"] for e in report["shards"].values())
    report["number_of_kernel_comparisons"] = report["slices"] + 498
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--size", type=int, default=1000)
    p.add_argument("--only", nargs="+", help="pilot on individual zero-padded case IDs")
    a = p.parse_args()
    if a.size < 1 or a.out.exists():
        p.error("expected positive size and a new output directory")
    report = generate(a.out, a.size, None if not a.only else set(a.only))
    text = json.dumps(report, indent=2) + "\n"
    (a.out/"generation.json").write_bytes(text.encode("utf8"))
    print("PASS certificate generation")


if __name__ == "__main__":
    main()
