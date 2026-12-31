"""Generate the optimal (no prescribed depth) code and verify every action.

Archived records provide the trees. The same event collector as compact.py is
used. An independent forward-walk decoder checks all choices before emission.
"""
import argparse
import csv
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import platform
import re
import time

import compact
import compact_bound
import compact_check
import eight_bound
from replay import SOURCE, ensure, read_modules

ROOT = Path(__file__).resolve().parents[1]
SHORT = (16,17,18,35,36,37,56)


def code(w):
    if w in SHORT:
        return (1,2,5,6,9,10,13)[SHORT.index(w)], 4
    if w in (54,55):
        return (14,30)[w-54], 5
    if 38 <= w <= 53:
        return 3+8*(w-38), 7
    return 7+8*(w if w < 16 else w-3), 8


CODES = tuple(map(code, range(57)))
TIERS = [sum(1 << w for w, (_, n) in enumerate(CODES) if n == k) for k in (4,5,7,8)]


def choose(mask, original):
    for tier in TIERS:
        part = mask & tier
        if part:
            if part & (1 << original):
                return original
            return (part & -part).bit_length()-1
    raise ValueError("empty witness set")


def table():
    entries = [None]*256
    for w, (c, n) in enumerate(CODES):
        ensure(0 <= c < (1 << n), "code size")
        for i in range(c, 256, 1 << n):
            ensure(entries[i] is None, "overlap")
            entries[i] = w + 64*n
    for i in range(0,256,4):
        ensure(entries[i] is None, "child prefix")
        entries[i] = 128
    ensure(None not in entries, "incomplete code")
    return sum(entry << (10*i) for i, entry in enumerate(entries))


ACTIONS = table()


def render(source, codes):
    return compact.render(source, codes, header="import PerfectSTS19.Eight", theorem="eightCertified")


def execute(args):
    start, cpu = time.perf_counter(), time.process_time()
    utc = datetime.now(timezone.utc).isoformat(timespec="seconds")
    text = (ROOT/"PerfectSTS19/Eight.lean").read_text(encoding="utf8")
    ensure(re.search(r"(?m)^def actions : Nat := (0x[a-f0-9]+)$", text)[1] ==
           hex(ACTIONS), "Lean action table differs")
    pair = (ROOT/"PerfectSTS19/Compact.lean").read_text(encoding="utf8")
    ensure(re.search(r"(?m)^def pairs : Nat := (0x[a-f0-9]+)$", pair)[1] ==
           hex(compact.PAIR_TABLE), "Lean pivot table differs")
    records, root, metadata = read_modules(args.source)
    observer = compact.Recorder(records)
    original = observer.run(root)["stages"]["cases"]
    t1 = time.perf_counter()
    keys = sorted(observer.events)
    ensure(len(keys) == 498, "case count")
    def make(opt):
        return {k: compact.encode(observer.events[k], observer.options[k], opt, codes=CODES,
                                  chooser=choose) for k in keys}
    codes = make(True)
    base = make(False)
    modules = render(args.source, codes)
    t2 = time.perf_counter()
    totals, freq, digest, detail = compact_check.verify(
        args.source, modules, records, compact.PAIR_TABLE, ACTIONS, observer.options, depth=8)
    t3 = time.perf_counter()
    ensure(totals["pivot"] == original["pivots"] == 757602 and
           totals["child"] == original["descents"] == 757104 and
           totals["reject"] == 2037386, "changed tree")
    groups = compact_bound.summarize(freq)
    old = json.loads((ROOT/"benchmarks/compact.json").read_bytes())
    singletons = [freq[1 << w] for w in range(57)]
    ensure(groups == compact_bound.load_incidence(ROOT/"benchmarks/compact-coverage.csv")
           and singletons == old["witnesses"]["singleton_by_label"], "changed incidences")
    tier = eight_bound.measures(freq)
    bound = eight_bound.certify(groups, singletons, tier)
    ensure(bound["optimal_bits"] == totals["bits"], "bound fails to meet construction")
    tables = compact_check.unpack(compact.PAIR_TABLE, ACTIONS, 8)
    negative = compact.test_corruptions(records, codes, keys[0], observer.options[keys[0]], tables)
    rows = []
    for k in keys:
        data = detail[k]
        ensure(base[k].bit_length() == data["original_label_bits"], "unchanged coding")
        ensure(codes[k].bit_length() == data["bits"], "recoded size")
        rows.append(dict(id=k[4:], pivots=data["pivot"], descents=data["child"],
                         rejections=data["reject"], replacements=data["replacements"],
                         original_bits=records[k].code.bit_length(),
                         unchanged_label_bits=data["original_label_bits"],
                         optimized_bits=data["bits"],
                         optimized_hex_sha256=hashlib.sha256(format(codes[k],"x").encode()).hexdigest()))
    if args.out:
        compact.save_new(args.out, modules)
    if args.unchanged_out:
        compact.save_new(args.unchanged_out, render(args.source, base))
    t4 = time.perf_counter()
    result = dict(started_utc=utc, python=platform.python_version(), os=platform.platform(),
                  original_56_digest_lf=metadata["sha256_sorted_concatenation_lf"],
                  pair_table=hex(compact.PAIR_TABLE), action_table=hex(ACTIONS),
                  shared_table_bits=960+256*10,
                  module_digest_lf=digest, new_case_source_lf_bytes=sum(map(len,modules.values())),
                  original_bits=original["bits"], unchanged_label_bits=totals["original_label_bits"],
                  optimized_bits=totals["bits"], records=len(rows),
                  aligned_optimized_bytes=sum((n.bit_length()+7)//8 for n in codes.values()),
                  all_rows_shorter=all(r["optimized_bits"] < r["original_bits"] for r in rows),
                  tier=tier, bound=bound, negative=negative, parallel_replay=totals,
                  timing_s=dict(collect=t1-start, encode_both_and_render=t2-t1, replay=t3-t2,
                                total_before_reporting=t4-start, cpu=time.process_time()-cpu))
    if args.report_dir:
        args.report_dir.mkdir(exist_ok=True, parents=True)
        with (args.report_dir/"legal-labels.csv").open("x", encoding="ascii", newline="") as fp:
            writer = csv.writer(fp, lineterminator="\n")
            writer.writerow(("mask_hex", "multiplicity"))
            for mask, n in sorted(freq.items()):
                writer.writerow((format(mask, "x"), n))
        with (args.report_dir/"eight-cases.csv").open("x", encoding="ascii", newline="") as fp:
            writer = csv.DictWriter(fp, fieldnames=list(rows[0]), lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
        with (args.report_dir/"eight.json").open("x", encoding="utf8", newline="\n") as fp:
            json.dump(result, fp, indent=2, sort_keys=True)
            fp.write("\n")
    print(json.dumps({k: result[k] for k in ("original_bits", "unchanged_label_bits",
        "optimized_bits","module_digest_lf","parallel_replay","timing_s")}, indent=2))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, default=SOURCE)
    p.add_argument("--out", type=Path)
    p.add_argument("--unchanged-out", type=Path)
    p.add_argument("--report-dir", type=Path)
    p.add_argument("--show-table", action="store_true")
    args = p.parse_args()
    if args.show_table:
        print(hex(ACTIONS))
        return
    if args.out and args.unchanged_out and args.out.resolve() == args.unchanged_out.resolve():
        p.error("choose distinct output directories")
    for folder in [args.out, args.unchanged_out]:
        if folder and folder.exists():
            p.error(f"refusing to overwrite {folder}")
    if args.report_dir and any((args.report_dir/name).exists() for name in
                               ("eight.json", "eight-cases.csv", "legal-labels.csv")):
        p.error("report already exists")
    execute(args)


if __name__ == "__main__":
    main()
