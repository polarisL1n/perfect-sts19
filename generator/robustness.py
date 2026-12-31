"""Repeat the maximum-cover and Huffman experiment on four search forests.

Use alternatives.py --full --out controls first, then
python -B generator/robustness.py --fixed controls/fixed
The forests share the normalization, the front and the 498 starting rows.
"""
from __future__ import annotations
import argparse
from collections import Counter
from hashlib import sha256
from itertools import chain
import json
from pathlib import Path

from compact import Recorder, read_modules
from compact_bound import check, DEFAULT
from coverage import solve, huffman, shapes, CONSTANT, indices
from eight import CODES


def analyze(source):
    records,root,metadata=read_modules(source)
    observer=Recorder(records)
    info=observer.run(root)["stages"]["cases"]
    freq=Counter(chain.from_iterable(observer.options.values()))
    pairs=sorted(freq.items())
    pivots,descents,rejections=info["pivots"],info["descents"],sum(freq.values())
    check(pivots-descents==len(observer.events)==498, "forest")
    check(9*pivots+7*rejections==info["bits"],"total size")
    check(all((1<<w) in freq for w in range(57)), "missing singleton")
    digest=sha256("".join(f"{m:x},{n}\n" for m,n in pairs).encode()).hexdigest()
    order,inc,rows=solve(pairs)
    counts=[0]*57+[descents]
    for w,n in zip(order,inc,strict=True):
        counts[w]=n
    lengths=huffman(counts)
    best=7*pivots+498+sum(n*d for n,d in zip(counts,lengths,strict=True))
    comparison=shapes(sorted(counts,reverse=True),57)
    check(comparison[0]["bits"]-CONSTANT+7*pivots+498==best, "depth recurrence")
    # Minimize witness length directly on each measured set for the given table.
    def actual(code):
        return 7*pivots+498+descents*code[-1]+sum(
            n*min(code[i] for i in indices(m)) for m,n in pairs)
    check(actual(lengths)==best,"assignment")
    fixed=[n for _,n in CODES]+[2]
    transfer=actual(fixed)
    check(transfer>=best,"shorter fixed code")
    return dict(files_lf=metadata["sha256_sorted_concatenation_lf"],
                pivots=pivots,descents=descents,sites=rejections,distinct_sets=len(freq),
                sorted_sets_sha256=digest,old_bits=info["bits"],optimum_bits=best,
                selected_table_bits=transfer,penalty=transfer-best,depths=lengths,
                greedy=order,increments=inc,greedy_prefixes=len(rows),
                tied_sizes=[r["k"] for r in rows if len(r["maxima_hex"])>1],
                max_undecided=max(len(r["residual"]) for r in rows),
                tested=sum(r["final_candidates"] for r in rows),
                best_leaf_counts=comparison[0]["leaves_at_depth"])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--fixed",type=Path,required=True)
    p.add_argument("--save",type=Path,help="write a new report instead of comparing to the archive")
    o=p.parse_args()
    report={}
    for name in ["selected","slack0","slack1","greedy"]:
        row=analyze(o.fixed/name)
        print(name,row["distinct_sets"],row["tested"],row["optimum_bits"],
              row["penalty"],row["tied_sizes"],row["best_leaf_counts"],flush=True)
        report[name]=row
    check(report["selected"]["optimum_bits"]==17370718,"selected optimum")
    if o.save:
        with o.save.open("x",encoding="utf8",newline="\n") as f:
            json.dump(report,f,indent=2)
            f.write("\n")
    else:
        check(report==json.loads((DEFAULT/"robustness.json").read_bytes()),"changed incidence data")
        print("PASS all four forests")


if __name__=="__main__":
    main()
