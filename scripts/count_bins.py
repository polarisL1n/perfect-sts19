"""Optional 64-bin reduction for the seven-bit cap on the same fixed forest.

The first build owns all input declarations. For each completed module,
copy its objects into a new output tree rather than changing the original.
The optional --live mode permits a pipeline with an ongoing first build.
"""
import argparse
import json
from pathlib import Path
import shutil
import time

from count_verify import Builder, ROOT, SHARDS, digest, environment, inputs, need, norm


def get_objects(first, second, module, live):
    start = time.perf_counter()
    while True:
        data = (first/"events.jsonl").read_bytes()
        rows = [json.loads(x) for x in data.split(b"\n")[:-1]]
        need(all(r["exit"] == 0 for r in rows), "earlier failure")
        rec = [r for r in rows if r["module"] == module]
        if rec:
            break
        need(live and time.perf_counter()-start < 3600, "missing prerequisite "+module)
        time.sleep(2)
    path = Path("Counted",module)
    need(len(rec) == 1 and rec[0]["sha256"] == digest(first/"source"/path.with_suffix(".lean")),
         "inconsistent prerequisite "+module)
    obj = path.with_suffix(".olean")
    need((first/"lib"/obj).is_file(), str(obj))
    for p in (first/"lib/Counted").glob(module+".olean*"):
        dest = second.lib/"Counted"/p.name
        need(not dest.exists(), "existing object "+p.name)
        shutil.copyfile(p, dest)
        need(p.read_bytes() == dest.read_bytes(), "copy "+p.name)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--first", type=Path, required=True, help="count_verify.py output")
    p.add_argument("--generated", type=Path, required=True, help="six.py output")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--live", action="store_true", help="wait for the first build's modules")
    a = p.parse_args()
    first = a.first.resolve()
    need(digest(first/"source/Counted/Scan.lean") == digest(ROOT/"Counted/Scan.lean"), "scanner")
    base = inputs(first/"source")
    meta = json.loads((a.generated/"histogram.json").read_bytes())
    need(meta["upstream_lf_sha256"] == base["upstream_lf_sha256"], "input mismatch")
    start = time.perf_counter()
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    environment(out, 1)
    b = Builder(out)
    (b.src/"Counted").mkdir(parents=True)
    (b.lib/"Counted").mkdir(parents=True)
    (b.src/"histogram.json").write_bytes(norm(a.generated/"histogram.json"))
    for name in ["SmallScan", *meta["shards"], "Histogram"]:
        src = Path("Counted",name+".lean")
        data = norm((ROOT if name == "SmallScan" else a.generated)/src)
        path = b.src/src
        path.write_bytes(data)
        if name != "SmallScan":
            detail = meta["archive"] if name == "Histogram" else meta["shards"][name]
            need(digest(path) == detail["sha256"], name)
            if name.startswith("Bins"):
                need(detail["cases"] == base["shards"]["Shard"+name[-2:]]["cases"], name)
                need(data.count(b"decide +kernel") == detail["slices"], name)
    get_objects(first, b, "Scan", a.live)
    b.build("SmallScan")
    for name in SHARDS:
        get_objects(first, b, name, a.live)
        b.build("Bins"+name[-2:])
    get_objects(first, b, "Archive", a.live)
    b.build("Histogram")
    b.summary(start)
    print("PASS", meta["slices"], "six-label slices", out)


if __name__ == "__main__":
    main()
