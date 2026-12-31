"""Exact maximum coverage at all 57 cardinalities, followed by prefix coding.

The input is the frequency of each feasible rejection-label set. A forced
inclusion or exclusion is proved by a strict one-element exchange. All
remaining possibilities are enumerated. No numerical solver is involved.
"""
from __future__ import annotations

import argparse
import csv
from functools import lru_cache
import heapq
from itertools import combinations
import json
from pathlib import Path

from compact_bound import DEFAULT, check

PIVOTS = 757602
DESCENTS = 757104
CONSTANT = 7*PIVOTS + 498
ALL = (1 << 57)-1


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit


def read(path):
    with path.open(encoding="ascii", newline="") as fp:
        pairs = [(int(r["mask_hex"],16), int(r["multiplicity"])) for r in csv.DictReader(fp)]
    check(len(pairs) == len(dict(pairs)) == 47378 and sum(n for _, n in pairs) == 2037386,
          "incomplete or duplicate frequency table")
    check(all(0 < s <= ALL and n > 0 for s, n in pairs), "invalid mask or multiplicity")
    masks = set(dict(pairs))
    check(all((1 << w) in masks for w in range(57)), "missing singleton")
    return pairs


def solve(pairs):
    """Verify that one greedy order realizes every maximum coverage."""
    @lru_cache(None)
    def bounds(chosen, undecided):
        low, high = [0]*57, [0]*57
        for mask, n in pairs:
            if mask & chosen:
                continue
            live = mask & undecided
            if live and not live & (live-1):
                low[live.bit_length()-1] += n
            for w in indices(live):
                high[w] += n
        return low, high

    @lru_cache(None)
    def hit(chosen):
        return sum(n for mask, n in pairs if chosen & mask)

    prefix, order, increments, rows = 0, [], [], []
    for k in range(1,58):
        _, gains = bounds(prefix, ALL ^ prefix)
        first = max(indices(ALL ^ prefix), key=lambda w: (gains[w], -w))
        order.append(first)
        increments.append(gains[first])
        prefix |= (1 << first)
        check(hit(prefix) == sum(increments), "greedy coverage mismatch")

        fixed, undecided = 0, ALL
        reductions = []
        while True:
            remaining = k-fixed.bit_count()
            avail = list(indices(undecided))
            check(0 <= remaining <= len(avail), "inconsistent forced sets")
            if remaining in (0, len(avail)):
                if remaining:
                    fixed |= undecided
                undecided = 0
                remaining = 0
                break
            low, high = bounds(fixed, undecided)
            take = [w for w in avail if sum(high[v] >= low[w] for v in avail) <= remaining]
            drop = [w for w in avail if sum(low[v] > high[w] for v in avail) >= remaining]
            check(not set(take) & set(drop), "contradictory exchanges")
            if not take and not drop:
                break
            fixed |= sum(1 << w for w in take)
            undecided ^= sum(1 << w for w in take+drop)
            reductions.append(dict(include=take, exclude=drop))
        check(undecided.bit_count() <= 6, "unexpected residual problem")
        scores = {fixed | sum(1 << w for w in option): 0
                  for option in combinations(indices(undecided), remaining)}
        for s in scores:
            scores[s] = hit(s)
        optimum = max(scores.values())
        best = sorted(s for s in scores if scores[s] == optimum)
        check(prefix in best, f"greedy prefix fails at {k}")
        rows.append(dict(k=k, prefix_hex=format(prefix, "x"), coverage=optimum,
                         forced_hex=format(fixed, "x"), residual=list(indices(undecided)),
                         choose=remaining, final_candidates=len(scores),
                         maxima_hex=[format(s, "x") for s in best], steps=reductions))
    check(increments == sorted(increments, reverse=True), "unsorted increments")
    return order, increments, rows


def huffman(freq):
    """Node identifiers break ties in heap order. Return all leaf lengths."""
    heap = [(n,i,[i]) for i, n in enumerate(freq)]
    heapq.heapify(heap)
    lengths = [0]*len(freq)
    serial = len(freq)
    while len(heap) > 1:
        a, _, left = heapq.heappop(heap)
        b, _, right = heapq.heappop(heap)
        for i in left+right:
            lengths[i] += 1
        heapq.heappush(heap, (a+b, serial, left+right))
        serial += 1
    return lengths


def price(counts, depths):
    return CONSTANT+sum(n*d for n,d in zip(counts,depths,strict=True))


def shapes(weights, limit):
    """Cheapest two full binary tree depth histograms. Root at depth 0."""
    size = len(weights)
    suffix = [sum(weights[i:]) for i in range(size+1)]

    @lru_cache(None)
    def dp(i, slots, left):
        if i+slots == size:
            return ((0, (slots,)),)
        if not left or i+slots > size or size-i > slots*(1 << left):
            return ()
        choices = []
        for leaves in range(slots):
            for value, hist in dp(i+leaves, 2*(slots-leaves), left-1):
                choices.append((suffix[i+leaves]+value, (leaves,)+hist))
        return tuple(sorted(choices)[:2])

    return [dict(bits=value+CONSTANT, leaves_at_depth=list(hist))
            for value, hist in dp(0, 1, limit)]


def analyze(folder):
    pairs = read(folder/"legal-labels.csv")
    order, inc, rows = solve(pairs)
    greedy = [0]*57 + [DESCENTS]
    for label, n in zip(order, inc, strict=True):
        greedy[label] = n
    best = huffman(greedy)
    value = price(greedy,best)
    check(value == 17370718, "unbounded optimum")
    actual = json.loads((folder/"eight.json").read_bytes())
    code_lengths = [actual["bound"]["unique_depths"][str(w)] for w in range(57)]+[2]
    check(best == code_lengths, "Huffman and price certificates disagree")
    check(DESCENTS > max(inc), "descent dominance")
    fixed = json.loads((folder/"compact.json").read_bytes())
    historical = fixed["witnesses"]["old_by_label"]+[DESCENTS]
    depth7 = fixed["witnesses"]["new_by_label"]+[DESCENTS]
    controls = {}
    for name, source in [("archived",historical),("depth7",depth7),("greedy",greedy)]:
        lengths = huffman(source)
        reassigned = CONSTANT+lengths[57]*DESCENTS+sum(
            n*min(lengths[w] for w in indices(mask)) for mask,n in pairs)
        controls[name] = dict(before=price(source,lengths), after=reassigned, depths=lengths)
    check(controls["greedy"]["after"] == value, "greedy labels not shortest")
    sorted_freq = sorted(greedy, reverse=True)
    dp = {str(h): shapes(sorted_freq,h) for h in (7,57)}
    check(dp["7"][0]["bits"] == 17682430 and dp["57"][0]["bits"] == value,
          "dynamic program disagrees with prices")
    return dict(order=order, increments=inc, by_size=rows, huffman=controls, shapes=dp,
                forced_checks=sum(len(r["steps"]) for r in rows),
                max_candidates=max(r["final_candidates"] for r in rows),
                candidate_total=sum(r["final_candidates"] for r in rows),
                nonunique_sizes=[r["k"] for r in rows if len(r["maxima_hex"]) > 1])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--directory", type=Path, default=DEFAULT)
    p.add_argument("--save", type=Path, help="write a new report instead of comparing the existing one")
    args = p.parse_args()
    data = analyze(args.directory)
    if args.save:
        with args.save.open("x", encoding="utf8", newline="\n") as fp:
            json.dump(data,fp,indent=2)
            fp.write("\n")
    else:
        check(json.loads((args.directory/"coverage.json").read_bytes()) == data,
              "coverage certificate differs")
    print("prefixes",len(data["by_size"]),"remaining candidates",data["candidate_total"],
          "ties",data["nonunique_sizes"])
    for name, control in data["huffman"].items():
        print("Huffman",name, control["before"], control["after"])
    for ceiling, opt in data["shapes"].items():
        print("limit",ceiling,opt)


if __name__ == "__main__":
    main()
