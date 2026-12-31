"""Compile the public proof as one file per strategy using identical imports.

The compressed variant uses the separate compact certificates from
generator/compact.py. A --variant name=path argument substitutes only CasesNN
from that directory. Everything else comes from this checkout. Use only trusted
local inputs. The compiler executes Lean source. This is an experiment, not the
module-by-module reproduction procedure. Python >=3.10. Optional psutil.
"""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

from verify import ROOT, file_of, graph, psutil, utc

os.chdir(ROOT)
LEAVES = "Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSeven."
BASE = Path(*LEAVES.rstrip(".").split("."))

def render(cases,limit=None,extended=False):
    common = "PerfectSTS19.Eight" if extended else "PerfectSTS19.Compact"
    order = dict.fromkeys([*graph(common), *graph("PerfectSTS19.Main")])
    headers, bodies = set(), []
    count = 0
    for mod in order:
        src = file_of(mod)
        if mod.startswith(LEAVES+"Cases"):
            if limit is not None and int(src.stem[-2:]) >= limit: continue
            src = cases / src.name
            count += 1
        elif limit is not None and (mod.startswith(LEAVES+"Front") or
                mod in (LEAVES+"Catalogue","PerfectSTS19.Internal","PerfectSTS19.Main")):
            continue
        raw = src.read_text(encoding="utf8")
        lines = []
        for line in raw.splitlines():
            if line.startswith("import Mathlib."):
                headers.add(line)
            elif line.startswith("import "):
                if line[7:] not in order:
                    raise ValueError("unexpected import " + line[7:])
            else:
                lines.append(line)
        bodies.append("\nsection\n-- "+mod+"\n"+"\n".join(lines)+"\nend\n")
    if count != (limit if limit is not None else 48):
        raise ValueError("missing case file")
    checks = ["Sts19.Decoder.sound", "Sts19.Decoder.legacy_eq", "Sts19.compactCertified"]
    if limit is None:
        checks += ["no_perfect_steiner_triple_system_19",
                   "no_perfect_steiner_triple_system_of_card_19"]
    return "\n".join(sorted(headers))+"\n"+"\n".join(bodies)+"\n" + \
           "".join("#print axioms "+name+"\n" for name in checks)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--packages",type=Path,default=Path(".lake/packages"))
    parser.add_argument("--variant",action="append",help="label=directory or selected")
    parser.add_argument("--repeat",type=int,default=1)
    parser.add_argument("--limit",type=int,choices=range(1,49),metavar="N",
                        help="pilot only, first N case files and no final theorem")
    parser.add_argument("--emit-only",action="store_true")
    parser.add_argument("--extended",action="store_true",
                        help="include the depth-eight decoder in every variant")
    opt=parser.parse_args()
    if opt.repeat < 1: parser.error("positive --repeat needed")
    variants={}
    for arg in opt.variant or ["selected"]:
        label,sep,where=arg.partition("=")
        if not re.fullmatch("[a-z][a-z0-9_]*",label) or (not sep and label!="selected"):
            parser.error("invalid variant "+arg)
        if label in variants: parser.error("duplicate label")
        variants[label]=Path(where) if sep else BASE
    out=opt.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    digests={}
    for label,src in variants.items():
        data=render(src,opt.limit,opt.extended).encode("utf8")
        (out/(label+".lean")).write_bytes(data)
        digests[label]=hashlib.sha256(data).hexdigest()
    if opt.emit_only: return
    deps=json.loads(Path("lake-manifest.json").read_text())["packages"]
    libs=[(opt.packages/x["name"]/".lake/build/lib/lean").resolve() for x in deps]
    env={**os.environ,"LEAN_NUM_THREADS":"1","LEAN_PATH":os.pathsep.join(map(str,libs))}
    compiler=subprocess.check_output(["lean","--version"],text=True).strip()
    if "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in compiler:
        raise ValueError(compiler)
    metadata=dict(lean=compiler,source_sha256=digests,threads=1,limit=opt.limit,
                  variant_order=list(variants),repeat=opt.repeat,started=utc(),extended=opt.extended,
                  psutil=psutil.__version__ if psutil else None)
    (out/"environment.json").write_text(json.dumps(metadata,indent=2)+"\n")
    for r in range(opt.repeat):
        names=list(variants)
        shift=r%len(names)
        for label in names[shift:]+names[:shift]:
            run=label+"-"+str(r+1)
            print(utc(),run,flush=True)
            log=out/(run+".log")
            path=out/(label+".lean")
            argv=["lean","-j1","-s32768","-o",label+".olean",path.name]
            flags=subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name=="nt" else 0
            cpu=peak=None
            with log.open("wb") as f:
                started,t=utc(),time.perf_counter()
                proc=subprocess.Popen(argv,cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT,
                                      creationflags=flags)
                if psutil:
                    try:
                        q=psutil.Process(proc.pid)
                        while proc.poll() is None:
                            mem=q.memory_info()
                            c=q.cpu_times()
                            cpu=c.system+c.user
                            peak=max(peak or 0, getattr(mem,"peak_wset",mem.rss))
                            time.sleep(.2)
                    except psutil.Error: pass
                rc=proc.wait()
            row=dict(variant=label,round=r+1,start=started,end=utc(),
                     exit=rc,seconds=round(time.perf_counter()-t,3),
                     cpu_s_sample=cpu,peak_rss_bytes=peak)
            print(json.dumps(row),flush=True)
            with (out/"events.jsonl").open("a",encoding="utf8") as f:
                print(json.dumps(row),file=f)
            msg=log.read_text(encoding="utf8",errors="replace")
            sets=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",msg)
            if (rc or len(sets)!=(3 if opt.limit else 5) or
                any(not set(map(str.strip,x.split(","))) <= {"propext","Quot.sound","Classical.choice"}
                    for x in sets) or re.search(r"\b(sorryAx|sorry|admit|ofReduceBool|ofReduceNat)\b",msg)):
                raise SystemExit(msg[-1800:]+"\nUnexpected checker output from "+run)

if __name__=="__main__":
    main()
