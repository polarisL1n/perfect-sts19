"""An optimality certificate for arbitrary instantaneous action codes.

Costs below use integers only. The proof and the relation of the prices to
the measured sets are in research/UNBOUNDED.md. No Lean input is generated
by this script. The reported counts can be recomputed using eight.py.
"""
import argparse
import json
from pathlib import Path

from compact_bound import CENTRES, load_incidence, check, DEFAULT

HIGH = tuple(sorted((*CENTRES, *range(38, 54))))
THRESHOLDS = [(230400, 0, 0), (115200, 384728, 7), (57600, 896840, 9),
              (28800, 1156040, 9)]
GAP = 341
PRICE = 3600
TAIL_PRICE = 3700
TOTAL = 2037386
TARGET = 17370718


def measures(freq):
    """Only the sites missed by the 25-label tier need another marginal table."""
    high = sum(1 << w for w in HIGH)
    rest = [(s, n) for s, n in freq.items() if not s & high]
    return dict(coverage=sum(freq.values())-sum(n for s, n in rest),
                additional=[sum(n for s, n in rest if s & (1 << w)) for w in range(57)])


def certify(groups, singletons, tier):
    check(len(singletons) == 57 and min(singletons) > 0, "forced labels")
    check(sum(row[0] for row in groups.values()) == TOTAL, "site count")
    # At each base price all centre sets except one have a strict gap.
    # At the selected set every additional outside label loses the gap too.
    data = []
    for u in range(512):
        missed = [v for k, v in groups.items() if not k & u]
        hit = TOTAL - sum(v[0] for v in missed)
        data.append((u, hit, [sum(row[i] for row in missed) for i in range(1, 49)]))
    envelopes = []
    for (p, intercept, size), champion in zip(THRESHOLDS, (0,319,511,511), strict=True):
        scores = sorted(((hit-p*u.bit_count()+sum(max(x-p, 0) for x in gains), u)
                         for u, hit, gains in data), reverse=True)
        bound, u = scores[0]
        check(u == champion and bound == intercept and u.bit_count() == size, "dual tier bound")
        runner = scores[1][0]
        outside = max(data[u][2])
        shortfall = min(bound-runner, p-outside)
        check(shortfall >= GAP, "strict gap at centre maximum")
        envelopes.append(dict(price=p, upper=bound, centre_mask=u, next_upper=runner,
                              count=size, max_additional=outside, gap=shortfall))
    check(len(tier["additional"]) == 57 and tier["coverage"] == 1724682, "25-label tier")
    floor = min(singletons[w] for w in HIGH)
    ceil = max(tier["additional"])
    check(floor >= 14400+809 and ceil <= 14400-809, "25-label gap")
    check(min(singletons) >= TAIL_PRICE, "tail slope")
    tail = sum(max(0, 2*TAIL_PRICE-n) for n in singletons)
    check(tail == 681, "total tail deficit")
    # Near equality forces b=2. A positive extra slot requirement then
    # comes in multiples of four, or eight if the last tier is unchanged.
    check(8*(TAIL_PRICE-PRICE) >= tail, "same final tier")
    check(809+4*(TAIL_PRICE-PRICE) >= tail+GAP, "changed final tier")
    swapped = 191  # H in sorted order, bits 0..5 and 7, exchanging 55 and 56
    check(data[swapped][1] == 1191128-GAP, "runner-up set")
    # The length of a codeword is unlimited. At depth ten a longer word
    # occupies zero whole slots, which still gives a necessary capacity bound.
    def slots(n):
        return 1 << (10-n) if n <= 10 else 0
    def paid(n):
        return 2*int(n >= 9)+int(n >= 10)+int(n >= 11)
    for n in range(1, 13):  # Both slot expressions are constant after eleven.
        check(slots(n)+paid(n) == 4+sum(1 << (9-k) for k in range(1,8) if n <= k),
              "slot identity")
        for m in singletons:
            check(TAIL_PRICE*paid(n) <= m*max(0, n-8)+max(0, 2*TAIL_PRICE-m), "tail inequality")
    b = [757104*n+PRICE*slots(n) for n in range(1, 5)]
    check(b[1] == 2435808 and min(b[0], b[2], 4*757104) >= b[1]+164496 > b[1]+GAP+tail, "descent gap")
    capacity = 1024-4*57
    fixed = sum(c for _, c, _ in THRESHOLDS) + tier["coverage"]-14400*25
    base = 757602*7 + 498 + 8*TOTAL
    lower = base + b[1] - PRICE*capacity - fixed
    check(lower == TARGET, "minimum bits")
    count_bound = base+2*757104-1191128-2*1415240-tier["coverage"]
    check(count_bound == lower, "equal-cardinality case")
    return dict(envelopes=envelopes, tier_min_forced=floor, tier_max_gain=ceil,
                short_tier_intercept=fixed, slots_net=capacity, gap=GAP, tail=tail,
                descent_price=b, tail_price=TAIL_PRICE, swapped_coverage=data[swapped][1],
                different_lengths_at_least=lower+GAP, runner_up_bits=lower+GAP,
                optimal_bits=lower, unique_depths={str(w): (4 if w in (16,17,18,35,36,37,56) else
                    5 if w in CENTRES else 7 if w in HIGH else 8) for w in range(57)},
                unique_length_histogram={"2": 1, "4": 7, "5": 2,
                                                            "7": 16, "8": 32})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--directory", type=Path, default=DEFAULT)
    args = p.parse_args()
    base = json.loads((args.directory/"compact.json").read_bytes())
    report = json.loads((args.directory/"eight.json").read_bytes())
    bound = certify(load_incidence(args.directory/"compact-coverage.csv"),
                    base["witnesses"]["singleton_by_label"], report["tier"])
    check(bound == report["bound"] and bound["optimal_bits"] == report["optimized_bits"],
          "reported optimizer or data differs")
    print(json.dumps(bound, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
