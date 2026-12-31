"""Fast consistency checks of the published CSVs and timing report.

This uses the stored claims for unselected schedules. Only a fresh run
can independently reproduce their proof streams or measure timings.
"""
from __future__ import annotations

from collections import Counter
import csv
from fractions import Fraction
import hashlib
import json
from math import comb, factorial, prod
from pathlib import Path
import statistics

from replay import SOURCE, read_modules

HERE = Path(__file__).resolve().parent
BENCH = HERE.parent/"benchmarks"
VARIANTS = ("greedy", "slack0", "slack1", "selected")
METRICS = ("pivots", "terminal", "single", "branching", "descents", "cycle4",
           "cycle6", "cycle8", "one_step_trials", "rollout_placements", "max_depth")


def check(ok, label):
    if not ok:
        raise ValueError(label)


def digest(blob):
    return hashlib.sha256(blob.replace(b"\r\n", b"\n")).hexdigest()


def load_table(name, keys, numeric):
    path = BENCH/f"generator-{name}.csv"
    result = {}
    with path.open(encoding="ascii", newline="") as f:
        for row in csv.DictReader(f):
            idx = tuple(row[k] for k in keys)
            check(idx not in result, f"duplicate {idx}")
            for k in numeric:
                row[k] = int(row[k])
                check(row[k] >= 0, f"{idx}: {k}")
            result[idx] = row
    return result


def census_check(c):
    a = sum((-1)**k * Fraction(16, 16-k) * comb(16-k, k) *
            prod(range(15-2*k, 0, -2)) for k in range(9))
    b = 1 + sum((-1)**k * comb(8, k) * 2**(7-k) * factorial(7-k) for k in range(8))
    check(c["all"] == prod(range(1, 16, 2)), "all matchings")
    check(c["disjoint"] == a and c["with_a"] == c["with_b"] == b, "inclusion-exclusion")
    check(c["checked_pairs"] == 171*c["both"], "pair count")
    check(c["good"] == c["both"]-c["triangle"]-c["twins"]+c["simultaneous"],
          "union of events")
    orbit = c["orbit_size_histogram"]
    check(c["good"] == sum(int(k)*v for k, v in orbit.items()), "orbit sum")
    check(c["canonical"] == sum(orbit.values()) == 498, "representatives")


def main():
    report = json.loads((BENCH/"generator.json").read_bytes())
    isolated = json.loads((BENCH/"generator-isolated.json").read_bytes())
    check(not isolated["comparison"], "unexpected input comparison in isolated run")
    for key in ("census", "selection", "replay", "negative", "source_bytes_lf",
                "sha256_sorted_concatenation_lf"):
        check(isolated[key] == report[key], f"isolated {key}")
    for name, entry in isolated["strategy"].items():
        check(entry == report["strategy"][name], f"isolated strategy {name}")
    for name, expected in isolated["code_sha256_lf"].items():
        check(expected == report["code_sha256_lf"][name], f"isolated source {name}")
    census_check(report["census"])
    for name, expected in report["code_sha256_lf"].items():
        check(digest((HERE/name).read_bytes()) == expected, f"changed program {name}")
    timing = report["timing"]
    for name, trials in timing["search"].items():
        check(statistics.median(t["wall_s"] for t in trials) ==
              timing["median_search_wall_s"][name], f"median {name}")
    records, _, metadata = read_modules(SOURCE)
    for key, val in metadata.items():
        check(report[key] == val, key)
    cases = load_table("cases", ("variant", "id"), METRICS+("payload_bits", "bits_including_end"))
    modules = load_table("modules", ("layout", "variant", "module"),
                         ("records", "lf_bytes", "bits_including_end", "pivots", "cycles"))
    ids = [f"{i:03d}" for i in range(498)]
    check(len(cases) == 4*len(ids) and len(modules) == 2*4*48, "row count")
    for sid in ids:
        rec = records["dead"+sid]
        signature = "".join(format(((rec.state[0] >> (5*(380+i))) & 31) - 1, "x")
                            for i in range(1, 17))
        for name in VARIANTS:
            row = cases[name, sid]
            check(signature == row["row_zero_based"], f"matching {name} {sid}")
            n = row["pivots"]
            cycles = sum(row[k] for k in ("cycle4", "cycle6", "cycle8"))
            check(n == row["terminal"]+row["single"]+row["branching"] ==
                  row["descents"]+1, f"pivots {name} {sid}")
            check(row["bits_including_end"] == row["payload_bits"]+1 == 9*n+7*cycles,
                  f"bit identity {name} {sid}")
        selected = cases["selected", sid]
        winner = min(("slack0", "slack1"),
                     key=lambda name: cases[name, sid]["bits_including_end"])
        check(winner == selected["actual_strategy"], f"winner {sid}")
        for k in METRICS+("bits_including_end", "sha256_hex_lower_ascii"):
            check(selected[k] == cases[winner, sid][k], f"choice of {k} {sid}")
        check(rec.code.bit_length() == selected["bits_including_end"] and
              digest(format(rec.code, "x").encode()) == selected["sha256_hex_lower_ascii"],
              f"Lean record {sid}")
    for name in VARIANTS:
        rs = [cases[name, i] for i in ids]
        for key, value in report["strategy"][name].items():
            field = "bits_including_end" if key == "bits" else key
            op = max if key == "max_depth" else sum
            check(op(r[field] for r in rs) == value, f"{name} total {key}")
        for layout in ("fixed", "rebalanced"):
            schedule = "selected" if layout == "fixed" else name
            order = sorted(ids, key=lambda i: -cases[schedule, i]["bits_including_end"])
            batches = [[] for _ in range(48)]
            for t, i in enumerate(order):
                block, j = divmod(t, 48)
                batches[47-j if block % 2 else j].append(i)
            for j, group in enumerate(batches):
                stem = f"Cases{j:02d}"
                m = modules[layout, name, stem]
                check(m["record_ids"].split() == group and m["records"] == len(group),
                      f"order {name} {layout} {stem}")
                local = [cases[name, i] for i in group]
                check(all(r[layout] == stem for r in local), "assignment")
                for k in ("pivots", "bits_including_end"):
                    check(m[k] == sum(r[k] for r in local), k)
                check(m["cycles"] == sum(r[k] for r in local
                                         for k in ("cycle4", "cycle6", "cycle8")), "cycles")
                if name == "selected":
                    raw = (SOURCE/(stem+".lean")).read_bytes().replace(b"\r\n", b"\n")
                    check(m["lf_bytes"] == len(raw) and digest(raw) == m["sha256_lf"], stem)
    chosen = Counter(cases["selected", i]["actual_strategy"] for i in ids)
    check(chosen == report["selection"]["chosen"], "winner counts")
    stages = report["replay"]["stages"]
    nodes = sum(s["pivots"] for s in stages.values()) + stages["front"]["earlier"]
    descents = sum(s["descents"] for s in stages.values())
    rejected = sum(s[k] for s in stages.values() for k in ("cycle4", "cycle6", "cycle8"))
    check(nodes == descents+1, "spliced tree")
    check(rejected+descents == sum(s["candidates"] for s in stages.values()), "actions")
    bits = sum(s["bits"] for s in stages.values())
    fixed = sum(s["same_tree_fixed6_bits"] for s in stages.values())
    greedy = report["strategy"]["greedy"]["bits"]
    print(json.dumps({
        "case_table_rows": len(cases), "module_table_rows": len(modules),
        "selected_streams_checked": len(ids), "chosen": chosen, "total_bits": bits,
        "spliced_state_nodes": nodes, "rejected_candidates": rejected,
        "same_tree_fixed6_bits": fixed,
        "saving_percent_vs_fixed6": round(100*(1-bits/fixed), 6),
        "case_saving_percent_vs_greedy": round(100*(1-stages["cases"]["bits"]/greedy), 6),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
