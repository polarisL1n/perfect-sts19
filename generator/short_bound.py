"""Check the numeric premises of Pricing.Short.Ledger from the incidence CSV.

Read the raw multiplicities once. This path uses neither the 512-subset
envelope nor the maximum-cover or Huffman routines. All data are external
to the Lean theorem. Call from the project root or supply --input.
"""
import argparse
import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALL = set(range(57))
F = {16, 17, 18, 35, 36, 37}
G = F | {56}
H = F | {54, 55, 56}
T = H | set(range(38, 54))
J = F | {55, 56}
OTHER = F | {55}


def measure(path):
    total = 0
    singleton = [0]*57
    marginals = {frozenset(s): [0]*57 for s in [set(), F, H, T]}
    essential = {i: 0 for i in F}
    count = {frozenset(s): 0 for s in [F, OTHER, G, J, H, T]}
    seen = set()
    with path.open(encoding="ascii", newline="") as fp:
        for row in csv.DictReader(fp):
            mask = int(row["mask_hex"], 16)
            n = int(row["multiplicity"])
            if not 0 < mask < (1 << 57) or n <= 0 or mask in seen:
                raise ValueError((mask, n))
            seen.add(mask)
            # Regard a row of multiplicity n as n different sites.
            labels = {i for i in range(57) if mask & (1 << i)}
            total += n
            if len(labels) == 1:
                singleton[next(iter(labels))] += n
            restricted = H.intersection(labels)
            if len(restricted) == 1 and restricted <= F:
                essential[next(iter(restricted))] += n
            for base in count:
                if not labels.isdisjoint(base):
                    count[base] += n
            for base, table in marginals.items():
                if labels.isdisjoint(base):
                    for w in labels:
                        table[w] += n

    def extra(base, subset):
        return max(marginals[frozenset(base)][i] for i in subset)

    return dict(
        masks=len(seen), sites=total, valid=True,
        maximum=extra(set(), ALL), peripheral=extra(set(), ALL-H),
        essential=min(essential.values()), redundant=extra(F, {54}),
        base=count[frozenset(F)], swap=count[frozenset(OTHER)],
        win=count[frozenset(G)], both=count[frozenset(J)],
        middle=count[frozenset(H)], centre=min(singleton[i] for i in H),
        extra=extra(H, ALL-H), short=count[frozenset(T)],
        floor=min(singleton[i] for i in T), ceiling=extra(T, ALL-T),
        single=min(singleton), deficit=sum(max(0, 7400-m) for m in singleton))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--input", type=Path, default=ROOT/"benchmarks/legal-labels.csv")
    p.add_argument("--output", type=Path, help="also write to an unused JSON path")
    a = p.parse_args()
    data = measure(a.input)
    # The theorem needs only 3,700 forced sites per symbol.
    if data != dict(masks=47378, sites=2037386, valid=True,
                    maximum=198363, peripheral=51445, essential=157815, redundant=112176,
                    base=1074346, swap=1190787, win=1191128, both=1305869,
                    middle=1415240, centre=76425, extra=21612, short=1724682,
                    floor=15209, ceiling=13069, single=7046, deficit=681):
        raise ValueError(data)
    sets = [("F", F, "base"), ("F+55", OTHER, "swap"),
            ("F+56", G, "win"), ("F+55+56", J, "both")]
    scores = {name: data[key] - 115200*len(s) for name, s, key in sets}
    if sorted(scores.values(), reverse=True) != [384728, 384387, 384269, 383146]:
        raise ArithmeticError(scores)
    output = json.dumps(dict(ledger=data, critical_values=scores), indent=2)
    if a.output:
        with a.output.open("xb") as f:
            f.write((output+"\n").encode("ascii"))
    print(output)
    print("PASS four-set ledger")


if __name__ == "__main__":
    main()
