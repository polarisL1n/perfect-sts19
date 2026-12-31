"""Replay the old and compact case numerals in lockstep, independently.

No encoder or witness-selection function is imported. The new decoder
uses the reported packed constants. The admissible witness sets are
recomputed with the forward alternating walks from the Lean definition.
"""
from __future__ import annotations

import argparse
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import re

from compact_bound import load_incidence, summarize
from replay import BOARD, SOURCE, Bits, Replay, ensure, read_modules


def read_streams(source, modules, depth=7):
    """Compare every part of the Lean templates except the expected edits."""
    streams = {}
    sha = hashlib.sha256()
    for j in range(48):
        name = f"Cases{j:02d}.lean"
        body = modules[name].replace(b"\r\n", b"\n")
        sha.update(body)
        lean = body.decode("utf8")
        ensure(depth in (7, 8), "unsupported depth")
        module, thm = ("Compact", "compactCertified") if depth == 7 else ("Eight", "eightCertified")
        header = f"import PerfectSTS19.{module}\n"
        ensure(lean.startswith(header), "wrong compact import")
        old = (source/name).read_text(encoding="utf8")
        normal = lean.replace(header, old.splitlines()[0]+"\n", 1)
        ensure(normal.count(thm+" 0x") == old.count("certified 0x"),
               "proof count changed")
        normal = normal.replace(thm+" 0x", "certified 0x")
        numeral = r"certified 0x[a-f0-9]+"
        ensure(re.sub(numeral, "", normal) == re.sub(numeral, "", old),
               f"template changed outside payload: {name}")
        for item in BOARD.finditer(normal):
            name = "dead"+item[1]
            ensure(name not in streams, "duplicate compact proof")
            streams[name] = int(item[4], 16)
    ensure(set(streams) == {f"dead{i:03d}" for i in range(498)}, "missing compact proof")
    return streams, sha.hexdigest()


def unpack(pair_table, action_table, depth=7):
    """Inspect the lookup tables including all possible high-bit suffixes."""
    pairs = [(pair_table >> (8*i)) & 255 for i in range(128)]
    ensure(pairs[:120] == [x+16*y for x in range(1,16) for y in range(x)],
           "unexpected pair indexing")
    ensure(depth in (7, 8), "unsupported depth")
    size = 1 << depth
    bits = 6 + depth.bit_length()
    ensure(not pair_table >> 960 and not action_table >> (bits*size), "oversize table")
    actions = [(action_table >> (bits*i)) & ((1 << bits)-1) for i in range(size)]
    lengths, codes = {}, {}
    for index, entry in enumerate(actions):
        length = entry >> 6
        w = entry & 63
        if index & 3 == 0:
            ensure(entry == 128, "child indicator")
            continue
        ensure(w < 57 and length <= depth and length in (4, 5, 7, 8), "bad action entry")
        label = index & ((1 << length)-1)
        ensure(codes.setdefault(w, label) == label and
               lengths.setdefault(w, length) == length, "nonunique code")
        ensure(all(actions[k] == entry for k in range(label, size, 1 << length)),
               "prefix depends on the following bits")
    ensure(set(lengths) == set(range(57)), "unused witness symbol")
    ensure(sum(1 << (depth-n) for n in lengths.values()) + size//4 == size, "Kraft sum")
    return pairs, actions, lengths


class Parallel:
    def __init__(self, old, new, tables, expected, preserve=False):
        self.old = Bits(old.code)
        self.new = Bits(new)
        self.pairs, self.actions, self.lengths = tables
        self.expected = expected
        self.preserve = preserve
        self.count = Counter()
        self.masks = Counter()
        t, m = old.state
        self.rows = [[(t >> (5*(20*i+j))) & 31 for j in range(20)] for i in range(20)]
        for i in range(1,20):
            for j in range(1,20):
                k = self.rows[i][j]
                ensure(bool((m >> (20*i+j)) & 1) == bool(i == j or k), "wrong start mask")
                if k:
                    ensure(k <= 19 and self.rows[j][i] == k and self.rows[i][k] == j,
                           "bad start triple")
        ensure(all(self.rows[i][j] for i in range(1,17) for j in (17,18,19)),
               "missing start border")

    def forward_mask(self, a, b, c):
        """Try the three anchor orientations and all second colours."""
        mask = 0
        for x, src, goal, offset in ((a,b,c,0), (b,a,c,19), (c,a,b,38)):
            anchor = self.rows[x]
            for d in range(1,20):
                if d == x or d == src or d == goal:
                    continue
                row = self.rows[d]
                first = row[src]
                if not first:
                    continue
                u = row[anchor[first]]
                if u == goal or (u and ((v := row[anchor[u]]) == goal or
                                        (v and row[anchor[v]] == goal))):
                    mask |= 1 << (offset+d-1)
        return mask

    def reject(self, i, j, k, old_tag, new_tag, length):
        mask = self.forward_mask(i,j,k)
        ix = self.count["reject"]
        if self.expected is not None:
            ensure(self.expected[ix] == mask, "two witness enumerations disagree")
        ensure(mask & (1 << old_tag) and mask & (1 << new_tag), "invalid witness")
        if self.preserve:
            ensure(new_tag == old_tag, "original witness changed")
        else:
            choices = mask
            while choices:
                bit = choices & -choices
                if self.lengths[bit.bit_length()-1] < length:
                    raise ValueError("nonminimal witness")
                choices ^= bit
        if old_tag != new_tag:
            ensure(self.lengths[old_tag] > length, "unnecessary relabelling")
            self.count["replacements"] += 1
        size = Replay.cycle(self, i,j,k,new_tag)
        self.count[f"new_cycle{size}"] += 1
        self.count["reject"] += 1
        self.count["original_label_bits"] += self.lengths[old_tag]
        self.count[f"length{length}"] += 1
        self.masks[mask] += 1

    def tree(self, level=1):
        ensure(level <= 34, "verification fuel")
        self.count["pivot"] += 1
        field = self.old.take(8)
        index = self.new.take(7)
        ensure(index < 120 and self.pairs[index] == field, "different pivot")
        i, j = 1+(field & 15), 1+(field >> 4)
        rows = self.rows
        ensure(i > j and not rows[i][j], "bad pivot")
        for k in range(1,17):
            if k in (i,j) or rows[i][k] or rows[j][k]:
                continue
            # Peek into the suffix. Unused high bits may include the marker.
            byte, shift = divmod(self.new.pos, 8)
            look = (self.new.data[byte] + 256*self.new.data[byte+1]) >> shift
            entry = self.actions[look & (len(self.actions)-1)]
            length = entry >> 6
            self.new.take(length)
            if self.old.take(1):
                ensure(look & 3, "changed rejection to a descent")
                self.reject(i,j,k,self.old.take(6),entry & 63,length)
            else:
                ensure(not (look & 3) and length == 2, "changed descent")
                self.count["child"] += 1
                rows[i][j] = rows[j][i] = k
                rows[i][k] = rows[k][i] = j
                rows[k][j] = rows[j][k] = i
                self.tree(level+1)
                rows[i][j] = rows[j][i] = rows[i][k] = rows[k][i] = 0
                rows[k][j] = rows[j][k] = 0

    def run(self):
        self.tree()
        self.old.done()
        self.new.done()
        if self.expected is not None:
            ensure(len(self.expected) == self.count["reject"], "witness count")
        fixed = 7*self.count["pivot"] + 2*self.count["child"] + 1
        self.count["original_label_bits"] += fixed
        self.count["bits"] = self.new.end + 1
        ensure(fixed + sum(n*self.count[f"length{n}"] for n in (4,5,7,8)) ==
               self.count["bits"], "action lengths")
        return self.count


def verify(source, modules, records, pair_table, action_table, expected=None, preserve=False,
           depth=7):
    streams, digest = read_streams(source, modules, depth)
    tables = unpack(pair_table, action_table, depth)
    totals = Counter()
    population = Counter()
    per_record = {}
    for label, data in sorted(streams.items()):
        masks = None if expected is None else expected[label]
        checker = Parallel(records[label], data, tables, masks, preserve)
        per_record[label] = checker.run()
        totals.update(per_record[label])
        population.update(checker.masks)
    return totals, population, digest, per_record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cases", type=Path, required=True)
    parser.add_argument("--eight", action="store_true", help="verify the unbounded optimum")
    parser.add_argument("--unchanged-labels", action="store_true",
                        help="check the control that retains every original witness")
    parser.add_argument("--source", type=Path, default=SOURCE)
    parser.add_argument("--directory", type=Path, default=Path(__file__).resolve().parents[1] /
                        "benchmarks", help="published aggregate report and coverage CSV")
    args = parser.parse_args()
    prefix = "eight" if args.eight else "compact"
    depth = 8 if args.eight else 7
    report = json.loads((args.directory/(prefix+".json")).read_bytes())
    shared = json.loads((args.directory/"compact.json").read_bytes())
    modules = {f.name: f.read_bytes() for f in args.cases.glob("Cases*.lean")}
    records, _, _ = read_modules(args.source)
    totals, masks, digest, by_case = verify(args.source, modules, records,
                                      int(report["pair_table"], 16),
                                      int(report["action_table"], 16),
                                      preserve=args.unchanged_labels, depth=depth)
    if args.unchanged_labels:
        ensure(totals["bits"] == report["unchanged_label_bits"] and
               totals["replacements"] == 0, "positional control differs")
    else:
        ensure(totals == report["parallel_replay"], "different counts")
        ensure(digest == report["module_digest_lf"], "different module digest")
    ensure(summarize(masks) == load_incidence(args.directory/"compact-coverage.csv"),
           "incidence summary")
    ensure([masks[1 << i] for i in range(57)] == shared["witnesses"]["singleton_by_label"],
           "singleton counts")
    if args.eight:
        with (args.directory/"legal-labels.csv").open(encoding="ascii", newline="") as fp:
            rows = [(int(r["mask_hex"],16),int(r["multiplicity"])) for r in csv.DictReader(fp)]
        ensure(rows == sorted(masks.items()), "legal label frequencies")
        hit = 0
        rest = [0]*57
        for s, n in masks.items():
            labels = [w for w in range(57) if (s >> w) & 1]
            if any(w % 19 >= 16 or w // 19 == 2 for w in labels):
                hit += n
            else:
                for w in labels:
                    rest[w] += n
        ensure(report["tier"] == dict(coverage=hit, additional=rest), "25-symbol tier mismatch")
    numerals, _ = read_streams(args.source, modules, depth)
    with (args.directory/(prefix+"-cases.csv")).open(encoding="ascii", newline="") as fp:
        rows = list(csv.DictReader(fp))
    ensure(len(rows) == 498 and {r["id"] for r in rows} == {k[4:] for k in by_case},
           "per-case table coverage")
    for row in rows:
        label = "dead"+row["id"]
        data = by_case[label]
        for col, key in (("pivots", "pivot"), ("descents", "child"),
                         ("rejections", "reject"), ("unchanged_label_bits", "original_label_bits")):
            ensure(int(row[col]) == data[key], f"{label}: {col}")
        ensure(int(row["original_bits"]) == records[label].code.bit_length(), "old size")
        if not args.unchanged_labels:
            ensure(int(row["optimized_bits"]) == data["bits"], "optimized size")
            ensure(int(row["replacements"]) == data["replacements"], "replacements")
            payload = format(numerals[label], "x").encode("ascii")
            ensure(hashlib.sha256(payload).hexdigest() == row["optimized_hex_sha256"],
                   "different payload digest")
    print("Verified 498 identical pivot trees and", totals["bits"], "compact bits.")


if __name__ == "__main__":
    main()
