"""Controlled variants of the 48 case modules for kernel timing.

By default, regenerate all three schedules from scratch. The fixed layout
keeps the selected proof's exact module membership and declaration order,
varying only the 498 certificate numerals. The rebalanced layout applies
the same length-based snake assignment separately to each schedule.
Raw hex streams are written below the new output directory, never imported
by the formal project.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tempfile

from frontier import Frontier, cases, fragments, require, show
from rebuild import FIELDS, MODES, build, parse, run, stats
from replay import BOARD

LEGACY = {0: "test0.txt", 1: "test1.txt", -1: "greedy.txt"}


def get_rows(tree: Frontier, args, temp: Path) -> dict:
    names = list(map(show, tree.seeds))
    input_rows = ("\n".join(names)+"\n").encode("ascii")
    results = {}
    if not args.cached:
        programs, _ = build(temp, args.cc, args.native)
    folder = args.out/"streams"
    folder.mkdir()
    for mode, desc in MODES.items():
        if args.cached:
            source = args.cached/(desc+".txt")
            if not source.exists():
                source = args.cached/LEGACY[mode]
            raw = source.read_bytes()
        else:
            print("Generating", desc, file=sys.stderr, flush=True)
            raw, _ = run([programs["search"], str(mode)], input_rows)
        results[desc] = parse(raw, names, mode)
        (folder/(desc+".txt")).write_bytes(raw.replace(b"\r\n", b"\n"))
    results["selected"] = [min(pair, key=lambda x: x.stream.bit_length()) for pair in
                           zip(results["slack0"], results["slack1"], strict=True)]
    return results


def fix(layout: dict[str, bytes], streams: list[int]) -> dict[str, bytes]:
    def substitute(match):
        a, b = match.span(4)
        start = match.start()
        return match[0][:a-start] + format(streams[int(match[1])], "x") + match[0][b-start:]
    return {name: BOARD.sub(substitute, body.decode("utf8")).encode("utf8")
            for name, body in layout.items()}


def inventory(files, variant, layout, entries, by_module):
    location = {}
    for name, body in sorted(files.items()):
        ids = []
        for hit in BOARD.finditer(body.decode("utf-8")):
            i = int(hit[1])
            require(i not in location, "duplicate case")
            require(int(hit[4], 16) == entries[i].stream, "wrong case value")
            ids.append(i)
            location[i] = name.removesuffix(".lean")
        by_module.append({
            "layout": layout, "variant": variant, "module": name.removesuffix(".lean"),
            "records": len(ids), "lf_bytes": len(body), "sha256_lf": hashlib.sha256(body).hexdigest(),
            "bits_including_end": sum(entries[i].stream.bit_length() for i in ids),
            "pivots": sum(entries[i].metrics["pivots"] for i in ids),
            "cycles": sum(entries[i].metrics[f"cycle{k}"] for i in ids for k in (4, 6, 8)),
            "record_ids": " ".join(f"{i:03d}" for i in ids),
        })
    require(set(location) == set(range(len(entries))), "wrong case set")
    return location


def write_csv(path, rows):
    with path.open("x", encoding="ascii", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True, help="new output directory")
    ap.add_argument("--cc", default=os.environ.get("CC", "cc"))
    ap.add_argument("--native", action="store_true")
    ap.add_argument("--cached", type=Path, help="reuse an earlier output's streams directory")
    ap.add_argument("--full", action="store_true", help="also emit Front and Catalogue modules")
    args = ap.parse_args()
    if args.out.exists():
        ap.error("--out must not already exist")
    args.out.mkdir(parents=True)
    tree = Frontier()
    with tempfile.TemporaryDirectory(prefix="sts19-schedules-") as tmp:
        results = get_rows(tree, args, Path(tmp))
    reference = cases(tree, [r.stream for r in results["selected"]])
    shared = fragments(tree) if args.full else {}
    by_module, by_case, overall = [], [], {}
    for name, entries in results.items():
        streams = [r.stream for r in entries]
        over = stats(entries)
        if name == "selected":
            # Both full searches have already been paid for.
            over.pop("one_step_trials")
            over.pop("rollout_placements")
        overall[name] = over
        locations = {}
        for layout, files in (("fixed", fix(reference, streams)),
                              ("rebalanced", cases(tree, streams))):
            out = args.out/layout/name
            out.mkdir(parents=True)
            locations[layout] = inventory(files, name, layout, entries, by_module)
            for module, body in (files | shared).items():
                (out/module).write_bytes(body)
        for i, entry in enumerate(entries):
            by_case.append({
                "id": f"{i:03d}", "row_zero_based": show(tree.seeds[i]), "variant": name,
                "actual_strategy": MODES[entry.mode], "fixed": locations["fixed"][i],
                "rebalanced": locations["rebalanced"][i],
                "payload_bits": entry.stream.bit_length()-1,
                "bits_including_end": entry.stream.bit_length(),
                **{k: entry.metrics[k] for k in FIELDS},
                "sha256_hex_lower_ascii": hashlib.sha256(format(entry.stream, "x").encode()).hexdigest(),
            })
        print(name, over["pivots"], "pivots,", over["bits"], "bits")
    write_csv(args.out/"by-case.csv", by_case)
    write_csv(args.out/"by-module.csv", by_module)
    (args.out/"overall.json").write_text(json.dumps(overall, indent=2, sort_keys=True)+"\n",
                                         encoding="utf8", newline="\n")


if __name__ == "__main__":
    main()
