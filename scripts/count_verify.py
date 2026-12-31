"""Check the measurements on all 498 cases using Lean, first phase.

Generate inputs first with generator/counted.py. This stage imports only
Lean core and the files under test, and can run offline. Every expected
case literal is compared to its source record before the build. No existing
object files enter the project search path. The semantic interpretation
of the resulting equality is checked separately by scripts/count_finish.py.
"""
from __future__ import annotations

import argparse
import concurrent.futures as pools
from collections import Counter
import datetime as dt
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import threading
import time
try:
    import psutil
except ImportError:
    psutil = None

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / "Conjectures/SteinerFourFiveTwentyOne/FirstCycleTypeSeven"
SHARDS = [f"Shard{i:02d}" for i in range(48)]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PINS = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


def need(ok, why):
    if not ok:
        raise ValueError(str(why))


def norm(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


def digest(path):
    return sha256(norm(path)).hexdigest()


def put(path, x):
    with path.open("xb") as f:
        f.write((json.dumps(x, indent=2) + "\n").encode("utf8"))


def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec="milliseconds")


def inputs(src):
    info = json.loads((src/"generation.json").read_bytes())
    need(set(info["shards"]) == set(SHARDS), "incomplete generator manifest")
    digits = r"(0x[0-9a-f]+)"
    source = re.compile(r"def board(\d{3}) : Nat × Nat := \(" + digits + r", " + digits +
                        r"\)\s+set_option maxRecDepth \d+ in\s+set_option maxHeartbeats \d+ in\s+"
                        r"theorem dead\1 : Dead board\1 :=\s+certified " + digits +
                        r" \(by decide \+kernel\)")
    dest = re.compile(r"def data(\d{3}) : Input := ⟨" + ",".join([digits]*3) + "⟩")
    seen = []
    for name in SHARDS:
        original = norm(BASE/("Cases"+name[-2:]+".lean")).decode("utf8")
        generated = norm(src/"Counted"/(name+".lean"))
        meta = info["shards"][name]
        need(sha256(generated).hexdigest() == meta["sha256"], name)
        old = source.findall(original)
        new = dest.findall(generated.decode("utf8"))
        need(old == new and len(old) == original.count("certified 0x"), name)
        need([x[0] for x in new] == meta["cases"], name)
        need(len(new) + meta["slices"] == generated.count(b"decide +kernel"), name)
        seen.extend(x[0] for x in new)
    need(sorted(seen) == [f"{i:03d}" for i in range(498)], "ID coverage")
    need(digest(src/"Counted/Archive.lean") == info["archive"]["sha256"], "archive manifest")
    need(info["counts"] == [498, 757602, 757104, 2037386], "forest totals")
    return info


def inspect(text, src):
    reports = re.findall(r"(?m)^#print axioms\s+([\w.]+)\s*$", src)
    names = re.findall(r"'(Counted\.[^']+)' (?:depends on axioms:|does not depend on any axioms)", text)
    wanted = ["Counted."+s if "." not in s else s for s in reports]
    need(Counter(names) == Counter(wanted), (names, wanted))
    for val in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", text):
        need(set(map(str.strip, val.split(","))) <= ALLOWED, val)
    need(not re.search(r"\b(sorry|admit|sorryAx|ofReduceBool|ofReduceNat)\b", text), "audit")
    return names


class Builder:
    def __init__(self, out, extra=()):
        self.out = out
        self.src = out/"source"
        self.lib = out/"lib"
        self.env = dict(os.environ, LEAN_NUM_THREADS="1",
                        LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in [self.lib, *extra]))
        self.lock = threading.Lock()
        self.active = {}
        self.events = []
        self.peak = 0
        self.failed = threading.Event()

    def build(self, name):
        if self.failed.is_set():
            raise RuntimeError("stopped after earlier failure")
        path = self.src/"Counted"/(name+".lean")
        dest = self.lib/"Counted"/(name+".olean")
        dest.parent.mkdir(exist_ok=True, parents=True)
        src = norm(path).decode("utf8")
        need(not re.search(r"\b(sorry|sorryAx|admit|native_decide|unsafe|axiom|ofReduceBool|"
                           r"ofReduceNat|extern|implemented_by|run_tac|run_elab)\b", src), name)
        snap = digest(path)
        log = self.out/(name+".txt")
        flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name == "nt" else 0
        started = utc()
        start = time.perf_counter()
        peak, private, cpu = None, None, None
        with log.open("xb") as f:
            proc = subprocess.Popen(["lean", "-j1", "-s32768", "-o", str(dest), "Counted/"+name+".lean"],
                                    env=self.env, cwd=self.src, creationflags=flags,
                                    stdout=f, stderr=subprocess.STDOUT)
            if psutil:
                try:
                    p = psutil.Process(proc.pid)
                    while proc.poll() is None:
                        mem = p.memory_info()
                        times = p.cpu_times()
                        peak = max(peak or 0, getattr(mem, "peak_wset", mem.rss))
                        if hasattr(mem, "private"):
                            private = max(private or 0, mem.private)
                        cpu = times.user + times.system
                        with self.lock:
                            self.active[name] = mem.rss
                            self.peak = max(self.peak, sum(self.active.values()))
                        time.sleep(.20)
                except psutil.Error:
                    pass
            status = proc.wait()
        elapsed = round(time.perf_counter()-start, 3)
        text = log.read_text(encoding="utf8", errors="replace")
        if status:
            self.failed.set()
        row = dict(module=name, start=started, end=utc(), seconds=elapsed,
                   cpu_s_sample=cpu, peak_rss_bytes=peak, peak_private_sample=private,
                   exit=status, sha256=snap)
        with self.lock:
            self.active.pop(name, None)
            self.events.append(row)
            with (self.out/"events.jsonl").open("a", encoding="utf8") as f:
                print(json.dumps(row), file=f)
            print(row["end"], name, status, elapsed, flush=True)
        if status:
            raise RuntimeError(name + " failed\n" + text[-1500:])
        need(snap == digest(path), "source changed")
        inspect(text, src)

    def summary(self, start):
        put(self.out/"summary.json", dict(modules=len(self.events),
            wall_s=round(time.perf_counter()-start, 3),
            cpu_s_sample=sum(e["cpu_s_sample"] or 0 for e in self.events) if psutil else None,
            max_process_rss_bytes=max(e["peak_rss_bytes"] or 0 for e in self.events) or None,
            peak_sum_sampled_rss_bytes=self.peak or None, ended=utc()))


def environment(out, jobs):
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    need(PINS in version, version)
    put(out/"environment.json", dict(lean=version, started=utc(), jobs=jobs, lean_threads=1,
        platform=platform.platform(), python=platform.python_version(),
        psutil=psutil.__version__ if psutil else None))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--generated", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--jobs", type=int, default=1)
    a = p.parse_args()
    need(a.jobs > 0, "positive jobs")
    start = time.perf_counter()
    out = a.out.resolve()
    b = Builder(out)
    out.mkdir(parents=True, exist_ok=False)
    environment(out, a.jobs)
    (b.src/"Counted").mkdir(parents=True)
    for name in ["Scan", *SHARDS, "Archive"]:
        path = Path("Counted")/(name+".lean")
        base = ROOT if name == "Scan" else a.generated
        (b.src/path).write_bytes(norm(base/path))
    (b.src/"generation.json").write_bytes(norm(a.generated/"generation.json"))
    report = inputs(b.src)
    print("PASS 498 state pairs and bitstreams agree exactly with the archived literals", flush=True)
    b.build("Scan")
    with pools.ThreadPoolExecutor(max_workers=a.jobs) as pool:
        list(pool.map(b.build, SHARDS))
    b.build("Archive")
    need(report == inputs(b.src), "generation changed")
    b.summary(start)
    print("PASS", report["number_of_kernel_comparisons"], "kernel comparisons", out)


if __name__ == "__main__":
    main()
