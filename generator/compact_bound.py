"""Check a small coverage bound for the STS(19) case action alphabet.

Only integer arithmetic and the published incidence counts are used. The
full transcoder recomputes those counts from the original proof streams.
"""
from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path

CENTRES = (16, 17, 18, 35, 36, 37, 54, 55, 56)
OUTSIDE = tuple(w for w in range(57) if w not in CENTRES)
PRICE = 44000
DEFAULT = Path(__file__).resolve().parents[1] / "benchmarks"


def check(test, message):
    if not test:
        raise ValueError(message)


def labels(mask):
    return [w for i, w in enumerate(CENTRES) if mask & (1 << i)]


def summarize(frequencies):
    """One row per exact centre intersection, with overlapping low marginals."""
    groups = {}
    index = {w: i for i, w in enumerate(OUTSIDE)}
    low = sum(1 << w for w in OUTSIDE)
    for mask, multiplicity in frequencies.items():
        check(0 < mask < 1 << 57 and multiplicity > 0, "bad witness set")
        key = sum(1 << i for i, w in enumerate(CENTRES) if mask & (1 << w))
        bucket = groups.setdefault(key, [0]*49)
        bucket[0] += multiplicity
        subset = mask & low
        while subset:
            bit = subset & -subset
            bucket[1+index[bit.bit_length()-1]] += multiplicity
            subset -= bit
    return groups


HEADER = ["centre_mask", "sites", *(f"contains_{w}" for w in OUTSIDE)]


def save_incidence(path, groups):
    with path.open("x", encoding="ascii", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(HEADER)
        for key in sorted(groups):
            writer.writerow([key, *groups[key]])


def load_incidence(path):
    with path.open(encoding="ascii", newline="") as f:
        table = csv.reader(f)
        check(next(table) == HEADER, "different incidence format")
        groups = {}
        for line in table:
            key, *bucket = map(int, line)
            check(0 <= key < 512 and key not in groups, "invalid centre subset")
            check(len(bucket) == 49 and bucket[0] > 0 and
                  all(0 <= n <= bucket[0] for n in bucket[1:]), "invalid marginals")
            groups[key] = bucket
    return groups


def bound(groups, singleton, pivots, children, records):
    """Upper-bound savings at each of six levels, then apply the slot budget."""
    check(len(singleton) == 57 and min(singleton) > 0, "not all symbols forced")
    total = sum(bucket[0] for bucket in groups.values())
    check(children + records == pivots, "case forest identity")
    # For E in the 9 distinguished labels, compute C(E) and all
    # C(E union {w}) - C(E) for w outside those nine.
    estimates = []
    for subset in range(512):
        misses = [bucket for mask, bucket in groups.items() if mask & subset == 0]
        hit = total - sum(row[0] for row in misses)
        gains = [sum(row[i] for row in misses) for i in range(1, 49)]
        estimates.append((hit, gains))
    levels = []
    for layer in range(6):
        p = PRICE << layer
        upper = []
        for subset, (hit, gains) in enumerate(estimates):
            extra = sum(max(n-p, 0) for n in gains)
            upper.append((hit-p*subset.bit_count()+extra, subset))
        upper.sort(reverse=True)
        value, best = upper[0]
        hit, gains = estimates[best]
        check(max(gains) < p, "the bound would require additional low labels")
        check(value > upper[1][0], "nonunique centre maximizer")
        levels.append({"layer": layer+1, "price": p, "upper": value,
                       "subset_mask": best, "labels": labels(best),
                       "coverage": hit, "second_upper": upper[1][0],
                       "max_additional_marginal": max(gains)})
    tiers = [entry["labels"] for entry in levels]
    check(tiers == [list(CENTRES), list(CENTRES), [16, 18, 36], [], [], []],
          "unexpected maximizing tiers")
    fixed = sum(entry["upper"] for entry in levels)
    lower = {}
    for child_width in range(1, 8):
        slots = 128 - 57 - (1 << (7-child_width))
        max_saved = fixed + slots*PRICE
        lower[str(child_width)] = 7*pivots + records + child_width*children + 7*total - max_saved
    check(min(lower.values()) == lower["2"] and
          all(v > lower["2"] for k, v in lower.items() if k != "2"),
          "two-bit descent is not uniquely optimal")
    return {"levels": levels, "price": PRICE, "intercept": fixed,
            "subsets_checked_per_level": 512, "nonempty_buckets": len(groups),
            "sites": total, "lower_bits_by_child_length": lower,
            "minimum_bits": lower["2"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=DEFAULT)
    directory = parser.parse_args().directory
    report = json.loads((directory/"compact.json").read_bytes())
    groups = load_incidence(directory/"compact-coverage.csv")
    answer = bound(groups, report["witnesses"]["singleton_by_label"], report["pivots"],
                   report["descents"], report["records"])
    check(answer == report["bound"], "published bound differs")
    check(answer["minimum_bits"] == report["optimized_bits"], "bound is not tight")
    check(answer["sites"] == report["rejections"], "site total")
    print(json.dumps(answer, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
