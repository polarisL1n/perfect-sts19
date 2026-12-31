"""Rebuild the local dependency closure in a new directory. Requires a pinned Lean
on PATH and Mathlib packages already installed (see README). No search binary.
Optional psutil supplies CPU and memory sampling. Python 3.10+.
"""
import argparse
import concurrent.futures as futures
import datetime as dt
import hashlib
import json
import os
import platform
import re
import subprocess
import sys
import threading
import time
from pathlib import Path

try:
    import psutil
except ImportError:
    psutil = None

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec="milliseconds")

def file_of(mod):
    return Path(*mod.split(".")).with_suffix(".lean")

def graph(target):
    deps = {}
    def visit(m, stack):
        if m in stack:
            raise ValueError("import cycle: " + m)
        if m in deps:
            return
        file = file_of(m)
        src = file.read_text(encoding="utf-8")
        imports = re.findall(r"(?m)^(?:public )?import ([A-Za-z0-9_.]+)\s*$", src)
        local = [x for x in imports if x != "Init" and not x.startswith(("Mathlib.", "Std.", "Lean.", "Init."))]
        for x in local:
            visit(x, stack + (m,))
        deps[m] = local
    visit(target, ())
    return deps

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packages", type=Path, default=Path(".lake/packages"))
    p.add_argument("--out", type=Path, default=None)
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--target", default="PerfectSTS19")
    p.add_argument("--check", type=Path, default=Path("checks/Axioms.lean"))
    p.add_argument("--no-check", action="store_true")
    opt = p.parse_args()
    if opt.jobs < 1: p.error("positive --jobs required")
    start = time.perf_counter()
    tag = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%d-%H%M%S")
    out = opt.out or Path("tmp/build-" + tag)
    out.mkdir(parents=True, exist_ok=False)
    lib = (out / "lib").resolve()
    lib.mkdir()
    packages = opt.packages.resolve()
    vers = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in vers:
        raise SystemExit("unexpected Lean version: " + vers)
    pins = json.loads(Path("lake-manifest.json").read_text())["packages"]
    libs, ph = [lib], {}
    for pkg in pins:
        path = packages / pkg["name"]
        rev = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
        if rev != pkg["rev"]:
            raise SystemExit("package revision mismatch: " + pkg["name"] + " " + rev)
        ph[pkg["name"]] = rev
        libs.append(path / ".lake/build/lib/lean")
    deps = graph(opt.target)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, libs)), "LEAN_NUM_THREADS":"1"}
    base = dict(lean=vers, python=platform.python_version(), platform=platform.platform(),
                packages=ph, jobs=opt.jobs, threads_per_process=1, target=opt.target,
                started=utc(), psutil=psutil.__version__ if psutil else None)
    (out / "environment.json").write_text(json.dumps(base, indent=2)+"\n")
    (out / "dependencies.json").write_text(json.dumps(deps, indent=2)+"\n")
    lock = threading.Lock()
    events = []
    active = {}
    aggregate = [0]
    def build(m, audit=None):
        src = audit if audit else file_of(m)
        dest = (lib / src).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        argv = ["lean", "-j1", "-s32768"]
        if not audit: argv += ["-o", str(dest)]
        argv.append(src.as_posix())
        logfile = out / (m + ".log")
        started, t = utc(), time.perf_counter()
        flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name == "nt" else 0
        rss = cpu = None
        with logfile.open("wb") as f:
            proc = subprocess.Popen(argv, env=env, stdout=f, stderr=subprocess.STDOUT,
                                    creationflags=flags)
            if psutil:
                try:
                    info = psutil.Process(proc.pid)
                    while proc.poll() is None:
                        mem = info.memory_info()
                        times = info.cpu_times()
                        cpu = times.user + times.system
                        rss = max(rss or 0, getattr(mem, "peak_wset", mem.rss))
                        with lock:
                            active[m] = mem.rss
                            aggregate[0] = max(aggregate[0], sum(active.values()))
                        time.sleep(.2)
                except psutil.Error:
                    pass
            status = proc.wait()
        elapsed = time.perf_counter() - t
        row = {"module":m,"start":started,"end":utc(),"exit":status,
               "seconds":round(elapsed,3),"cpu_s_sample":cpu,"peak_rss_bytes":rss,
               "sha256":hashlib.sha256(src.read_bytes()).hexdigest()}
        with lock:
            active.pop(m, None)
            events.append(row)
            with (out/"events.jsonl").open("a",encoding="utf-8") as f:
                print(json.dumps(row),file=f)
            print(row["end"],m, status, round(elapsed,2),flush=True)
        msg = logfile.read_text(encoding="utf-8", errors="replace")
        if status or re.search(r"\b(sorryAx|sorry|admit|ofReduceBool|ofReduceNat)\b",msg):
            raise RuntimeError(m+" failed\n"+msg[-4000:])
        if audit:
            print(msg)
            allowed = {"propext","Classical.choice","Quot.sound"}
            sets = re.findall(r"depends on axioms:\s*\[([^\]]*)\]",msg)
            names = re.findall(r"(?m)^#print axioms\s+([A-Za-z0-9_.]+)\s*$",src.read_text(encoding="utf8"))
            reported = re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",msg)
            if not names or sorted(names)!=sorted(reported):
                raise RuntimeError("unexpected or missing axiom reports: "+str(reported))
            if any(not set(map(str.strip,s.split(","))) <= allowed for s in sets):
                raise RuntimeError("unexpected or missing axiom output")
            if m == "audit" and opt.target in ("PerfectSTS19.Main","PerfectSTS19") and not re.search(
                    r"'no_perfect_steiner_triple_system_19' depends on axioms:",msg):
                raise RuntimeError("missing public theorem")
    done, pending = set(), dict(deps)
    running = {}
    with futures.ThreadPoolExecutor(max_workers=opt.jobs) as pool:
        while pending or running:
            ready = [m for m,v in pending.items() if done.issuperset(v)]
            ready.sort(key=lambda m:(m.split(".")[-1].startswith(("Cases","Front")),m))
            for m in ready[:opt.jobs-len(running)]:
                running[pool.submit(build,m)] = m
                del pending[m]
            if not running:
                raise RuntimeError("dependency cycle")
            for f in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
                f.result()
                done.add(running.pop(f))
    if not opt.no_check:
        build("audit",opt.check)
        if opt.target == "PerfectSTS19":
            build("auxiliary", Path("checks/All.lean"))
    summary = dict(modules=len(deps), wall_s=round(time.perf_counter()-start,3),
                   cpu_s_sample=sum(e["cpu_s_sample"] or 0 for e in events) if psutil else None,
                   max_process_rss_bytes=max(e["peak_rss_bytes"] or 0 for e in events) if psutil else None,
                   peak_sum_sampled_rss_bytes=aggregate[0] or None, ended=utc())
    print(json.dumps(summary))
    (out/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")

if __name__ == "__main__":
    main()
