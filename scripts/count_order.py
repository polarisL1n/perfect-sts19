"""Check that the seven-bit pivot codebook contains every pivot.

Use the objects owned by count_verify.py. Apart from the new predicate,
the only fresh source is a list of kernel reductions and conjunctions.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import time

from count_bins import get_objects
from count_verify import Builder, ROOT, SHARDS, digest, environment, inputs, need, norm, put


def pair(terms):
    if len(terms) == 1:
        return terms[0]
    i = len(terms)//2
    return f"(Ordered.both {pair(terms[:i])} {pair(terms[i:])})"


def generate(base, dest):
    dest.mkdir(parents=True, exist_ok=False)
    names = []
    meta = {}
    header = ["", "namespace Counted", "", "set_option maxRecDepth 200000",
              "set_option maxHeartbeats 950000000", ""]
    for name in SHARDS:
        k = name[-2:]
        ids = base["shards"][name]["cases"]
        body = ["import Counted.Order", "import Counted."+name, *header]
        for i in ids:
            body += [f"theorem dir{i} : Ordered (.single data{i}) :=",
                     "  Ordered.one (by decide +kernel)"]
        root = "oriented"+k
        names.append(root)
        body += ["", f"theorem {root} : Ordered group{k} :=",
                 "  "+pair(["dir"+i for i in ids]), "", "#print axioms "+root, "end Counted"]
        path = dest/("Order"+k+".lean")
        path.write_bytes(("\n".join(body)+"\n").encode("utf8"))
        meta["Order"+k] = digest(path)
    body = ["import Counted.Archive", *["import Counted."+n for n in meta], *header,
            "theorem archive_order : Ordered archive :=", "  "+pair(names), "",
            "#print axioms archive_order", "end Counted"]
    path = dest/"Directions.lean"
    path.write_bytes(("\n".join(body)+"\n").encode("utf8"))
    meta["Directions"] = digest(path)
    return meta


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--first", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--live", action="store_true")
    a = p.parse_args()
    first = a.first.resolve()
    need(digest(first/"source/Counted/Scan.lean") == digest(ROOT/"Counted/Scan.lean"), "scanner")
    base = inputs(first/"source")
    start = time.perf_counter()
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    environment(out, 1)
    b = Builder(out)
    (b.lib/"Counted").mkdir(parents=True)
    put(b.src/"order.json", generate(base, b.src/"Counted"))
    (b.src/"Counted/Order.lean").write_bytes(norm(ROOT/"Counted/Order.lean"))
    get_objects(first, b, "Scan", a.live)
    b.build("Order")
    for name in SHARDS:
        get_objects(first, b, name, a.live)
        b.build("Order"+name[-2:])
    get_objects(first, b, "Archive", a.live)
    b.build("Directions")
    b.summary(start)
    print("PASS 498 directed streams", out)


if __name__ == "__main__":
    main()
