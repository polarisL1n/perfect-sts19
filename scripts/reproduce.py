"""One entry point for the full local project and its checks, Python 3.10+.

Requires git, the Lean toolchain named by lean-toolchain, and Lake on PATH.
Unless --prepared is given, Git fetches the locked dependencies and Lake
obtains the selected Mathlib build cache. This never invokes the search writer.
"""
import argparse
import os
from pathlib import Path
import re
import json
import subprocess
import sys
import datetime as dt

from verify import ROOT, graph, file_of
from replay import COMMANDS

os.chdir(ROOT)
def invoke(*cmd):
    print("+",*(str(x) for x in cmd),flush=True)
    flags=subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name=="nt" else 0
    subprocess.run(cmd,check=True,creationflags=flags)

def pin_packages(mirrors):
    """Fetch only the recorded revisions. Never reset an existing checkout."""
    base=Path(".lake/packages")
    base.mkdir(exist_ok=True,parents=True)
    for dep in json.loads(Path("lake-manifest.json").read_text())["packages"]:
        target=base/dep["name"]
        rev=dep["rev"]
        if not target.exists():
            if mirrors:
                source=(mirrors/dep["name"]).resolve()
                if not source.is_dir(): raise FileNotFoundError(source)
                actual=subprocess.check_output(["git","-C",str(source),"rev-parse","HEAD"],
                                               text=True).strip()
                if actual!=rev: raise RuntimeError("mirror revision mismatch "+str(source))
                invoke("git","clone","--quiet","--no-local","--depth=1",
                       "--no-checkout",source.as_uri(),str(target))
                invoke("git","-C",str(target),"remote","set-url","origin",dep["url"])
            else:
                invoke("git","init","--quiet",str(target))
                invoke("git","-C",str(target),"remote","add","origin",dep["url"])
                invoke("git","-C",str(target),"fetch","--no-tags","--depth=1","origin",rev)
            invoke("git","-C",str(target),"config","core.autocrlf","false")
            if os.name=="nt": invoke("git","-C",str(target),"config","core.longpaths","true")
            invoke("git","-C",str(target),"checkout","--quiet","--detach",rev)
        if not (target/".git").exists(): raise RuntimeError("not a Git checkout: "+str(target))
        actual=subprocess.check_output(["git","-C",str(target),"rev-parse","HEAD"],text=True).strip()
        if actual!=rev: raise RuntimeError("use a new checkout, unexpected revision in "+str(target))

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs",type=int,default=2)
    parser.add_argument("--out",type=Path,help="new audit directory")
    parser.add_argument("--prepared",action="store_true",help="skip dependency download")
    parser.add_argument("--mirrors",type=Path,help="optional parent directory with pinned Git sources")
    parser.add_argument("--packages",type=Path,default=Path(".lake/packages"))
    parser.add_argument("--main-only",action="store_true",help="only the public proof and its audit")
    parser.add_argument("--data",action="store_true",help="also run separate Python evidence checks")
    parser.add_argument("--replay",nargs="+",choices=list(COMMANDS),help="also recheck a proof export")
    opts=parser.parse_args()
    tag=dt.datetime.now(dt.timezone.utc).strftime("%Y%m%d-%H%M%S")
    out=(opts.out or Path("tmp")/("reproduce-"+tag)).resolve()
    if out.exists() or opts.jobs<1: parser.error("new output directory and positive job count required")
    if not opts.prepared and opts.packages != Path(".lake/packages"):
        parser.error("use --prepared with custom --packages")
    target="PerfectSTS19.Main" if opts.main_only else "PerfectSTS19"
    project=graph(target)
    before=Path("lake-manifest.json").read_bytes()
    if not opts.prepared:
        pin_packages(opts.mirrors)
        external={imp for name in project for imp in re.findall(
            r"(?m)^import (Mathlib\.[A-Za-z0-9_.]+)\s*$",file_of(name).read_text(encoding="utf8"))}
        os.environ.setdefault("LEAN_NUM_THREADS",str(opts.jobs))
        invoke("lake","exe","cache","get",*sorted(external))
        if Path("lake-manifest.json").read_bytes()!=before:
            raise RuntimeError("the dependency lockfile changed during setup")
    py=[sys.executable,"-B"]
    invoke(*py,"scripts/verify.py","--target",target,"--jobs",str(opts.jobs),
           "--packages",str(opts.packages),"--out",str(out))
    invoke(*py,"scripts/source_audit.py","--out",str(out/"source"))
    if opts.replay:
        proof=out/"public"
        invoke(*py,"scripts/replay.py","--lib",str(out/"lib"),"--packages",str(opts.packages),
               "--out",str(proof),"--kernels",*opts.replay)
        invoke(*py,"scripts/proof_audit.py",str(proof/"proof.ndjson"))
    if opts.data:
        invoke(*py,"generator/check_tables.py")
        invoke(*py,"generator/compact_bound.py")
        invoke(*py,"generator/eight_bound.py")
        invoke(*py,"generator/coverage.py")
        invoke(*py,"generator/replay.py","--negative-tests")
        invoke(*py,"scripts/audit_frontier.py","--exhaustive","--cross-check")
        invoke(*py,"scripts/series.py")
        invoke(*py,"scripts/symmetry_check.py")
        invoke(*py,"scripts/orbits.py")
        invoke(*py,"generator/short_bound.py")
    print("PASS",out)

if __name__=="__main__":
    main()
