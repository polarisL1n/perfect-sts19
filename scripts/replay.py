"""Export the transitive proof closure and replay it in separate processes.

This is a local audit of a known build. It does not isolate untrusted plugins,
run a challenge comparator or replace review of the statements. Commands follow
Lean 4.36.0's Lake/CLI/Check.lean. Requires Python 3.10 and the Lean binaries.
"""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time
import sys
from limit import install

try:
    import psutil
except ImportError:
    psutil = None

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
COMMANDS = {
    "lean": ["leanchecker","--from-export"],
    "lean-paranoid": ["leanchecker-paranoid","--from-export"],
    "lean4lean": ["lean4lean","--import"],
    "nanoda": ["nanoda_bin"],
    "con-leche": ["con-leche"],
    "con-ron": ["con-ron"],
}
DEFAULT = ["no_perfect_steiner_triple_system_19", "no_perfect_steiner_triple_system_of_card_19"]

def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec="milliseconds")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lib", action="append", type=Path)
    p.add_argument("--packages", type=Path, default=Path(".lake/packages"))
    p.add_argument("--module",default="PerfectSTS19.Main")
    p.add_argument("--decl",nargs="+",default=DEFAULT)
    p.add_argument("--out",required=True,type=Path)
    p.add_argument("--kernels",nargs="*",choices=list(COMMANDS),
                   default=["lean", "lean-paranoid", "lean4lean", "nanoda"],
                   help="pass no names to export only. The two con readers are opt-in.")
    p.add_argument("--from-file",type=Path)
    p.add_argument("--timeout",type=int,default=None,help="per-process limit in seconds")
    p.add_argument("--threads",type=int,default=1)
    p.add_argument("--progress-stride", type=int, help="optional progress interval for Con readers")
    p.add_argument("--memory-mib", type=int, default=3072,
                   help="hard memory limit when con-ron or con-leche is requested")
    opt=p.parse_args()
    if opt.threads < 1 or opt.memory_mib < 64:
        p.error("expected positive threads and a limit of at least 64 MiB")
    if opt.progress_stride is not None and opt.progress_stride < 1:
        p.error("expected a positive progress interval")
    con = any(k in ("con-ron", "con-leche") for k in opt.kernels)
    cap = install(opt.memory_mib) if con else None
    out=opt.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    libs=[d.resolve() for d in (opt.lib or [Path(".lake/build/lib/lean")])]
    deps=json.loads(Path("lake-manifest.json").read_text())["packages"]
    libs += [(opt.packages/s["name"]/".lake/build/lib/lean").resolve() for s in deps]
    env={**os.environ, "LEAN_PATH": os.pathsep.join(map(str,libs)),
         "LEAN_NUM_THREADS":str(opt.threads),"RAYON_NUM_THREADS":str(opt.threads),
         "LEAN_ABORT_ON_PANIC":"1"}
    export=opt.from_file.resolve() if opt.from_file else out/"proof.ndjson"
    meta={"lean":subprocess.check_output(["lean","--version"],text=True).strip(),
          "module":opt.module if not opt.from_file else None,
          "declarations":opt.decl if not opt.from_file else None,"threads":opt.threads,
          "axioms_allowed":AXIOMS, "hard_limit":cap, "con_jobs":opt.threads if con else None}
    def run(label,argv,write=False):
        print(utc(),label,"started",flush=True)
        start,t=utc(),time.perf_counter()
        log=out/(label+".log")
        flags=subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name=="nt" else 0
        rss=cpu=None
        timed_out=False
        memory_stop=False
        with log.open("wb") as f:
            target=export.open("wb") if write else f
            try:
                proc=subprocess.Popen(argv,stdout=target,stderr=f,env=env,creationflags=flags)
                info=psutil.Process(proc.pid) if psutil else None
                while proc.poll() is None:
                    if info:
                        try:
                            m=info.memory_info()
                            c=info.cpu_times()
                            rss=max(rss or 0,getattr(m,"peak_wset",m.rss))
                            cpu=c.user+c.system
                            if cap and os.name=="nt" and m.private+96*2**20 >= cap[1]:
                                memory_stop=True
                                proc.kill()
                                break
                        except psutil.Error: pass
                    if opt.timeout and time.perf_counter()-t > opt.timeout:
                        proc.kill()
                        timed_out=True
                        break
                    time.sleep(.2)
                rc=proc.wait()
            except FileNotFoundError as ex:
                print(str(ex),file=sys.stderr)
                rc=127
            finally:
                if write: target.close()
        row={"checker":label,"start":start,"end":utc(),"exit":rc,"timed_out":timed_out,
             "seconds":round(time.perf_counter()-t,3),"cpu_s_sample":cpu,"peak_rss_bytes":rss}
        if cap: row["memory_stop"]=memory_stop
        print(json.dumps(row),flush=True)
        with (out/"replay.jsonl").open("a",encoding="utf8") as f:
            print(json.dumps(row),file=f)
        if rc: print(log.read_text(encoding="utf8",errors="replace")[-800:],flush=True)
        return rc == 0 and not timed_out and not memory_stop
    if not opt.from_file and not run("leanexport", ["leanexport",opt.module,"--",*opt.decl],True):
        raise SystemExit("export failed")
    digest=hashlib.sha256()
    with export.open("rb") as f:
        for block in iter(lambda:f.read(1024*1024),b""):digest.update(block)
    meta.update(bytes=export.stat().st_size,sha256=digest.hexdigest())
    print(meta,flush=True)
    (out/"metadata.json").write_text(json.dumps(meta,indent=2)+"\n",encoding="utf8")
    cfg=out/"nanoda.json"
    cfg.write_text(json.dumps(dict(use_stdin=False,export_file_path=str(export),
      permitted_axioms=AXIOMS,unpermitted_axiom_hard_error=True,num_threads=opt.threads,
      nat_extension=True,string_extension=True)),encoding="utf8")
    failures=[]
    for k in opt.kernels:
        flags = ["--verified", "--jobs="+str(opt.threads)] if k.startswith("con-") else []
        if flags and opt.progress_stride:
            flags.append("--progress="+str(opt.progress_stride))
        cmd=COMMANDS[k]+flags+[str(cfg if k=="nanoda" else export)]
        if not run(k,cmd): failures.append(k)
    if failures: raise SystemExit("unsuccessful replays: "+", ".join(failures))

if __name__=="__main__":
    main()
