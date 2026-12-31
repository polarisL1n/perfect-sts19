"""List the full local Lean import graph, boundary imports and LF byte counts.

All sources in the two library trees plus the umbrella file and test files are
included. Counts include blank lines and comments. The scan is a smoke test.
Use the kernel and an export, not this text search, to audit the actual proof.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
from verify import ROOT, graph

os.chdir(ROOT)
HASH="a6197383764eb2246f2756d5c4d0f464b9fc71ec"
PREFIX="Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSeven."
BAD = re.compile(r"\b(?:sorryAx|sorry|admit|native_decide|ofReduceBool|ofReduceNat|axioms?|unsafe|implemented_by|extern|run_tac|run_elab|elab|macro|syntax|initialize|builtin_initialize)\b")
def classify(m):
    if m.startswith("checks."): return "checks"
    if m.startswith(PREFIX):
        if m.split(".")[-1].startswith(("Cases","Front","Catalogue")):
            return "upstream_generated"
        return "upstream_core"
    return "new_library"

def read_all():
    files=sorted([Path("PerfectSTS19.lean"), *Path("PerfectSTS19").rglob("*.lean"),
                  *Path("Conjectures").rglob("*.lean"), *Path("checks").rglob("*.lean")])
    return {q.with_suffix("").as_posix().replace("/","."):q for q in files}

def module_data(sources):
    rows={}
    for name,f in sources.items():
        data=f.read_bytes().replace(b"\r\n",b"\n")
        txt=data.decode("utf8")
        imports=re.findall(r"(?m)^(?:public )?import ([A-Za-z0-9_.]+)\s*$",txt)
        flags=[]
        for i,line in enumerate(txt.splitlines(),1):
            if line.startswith("#print axioms "): continue
            for match in BAD.finditer(line):
                flags.append([i,match.group()])
        rows[name]=dict(file=f.as_posix(),group=classify(name),lines=len(txt.splitlines()),
            bytes=len(data),sha256=hashlib.sha256(data).hexdigest(),
            imports=imports,flags=flags,kernel_decisions=txt.count("decide +kernel"))
    return rows

def summarize(rows,modules):
    return dict(modules=len(modules),**{key:sum(rows[m][key] for m in modules)
           for key in ("lines","bytes","kernel_decisions")})

def render(rows):
    def label(mod):
        return mod.removeprefix(PREFIX)
    parts=['digraph imports {','  rankdir="LR";',
           '  node [fontname="Helvetica", shape="box", style="rounded,filled"];']
    palette={"new_library":"#cceade","checks":"#ddd7f0","upstream_core":"#f5dfb4",
             "upstream_generated":"#f6eee0"}
    for m,r in rows.items():
        parts.append('  "'+label(m)+'" [fillcolor="'+palette[r["group"]]+'"];')
        for i in r["imports"]:
            if i in rows:
                parts.append('  "'+label(m)+'" -> "'+label(i)+'";')
    return "\n".join(parts+["}"])+"\n"

def sources_check(git,rows):
    prefix="lean/"+PREFIX.rstrip(".").replace(".","/")+"/"
    names=[m for m in rows if m.startswith(PREFIX)]
    blobs=subprocess.check_output(["git","-C",str(git),"ls-tree","-r",HASH,"--",prefix],
                                  text=True)
    ids={l.split("\t")[1]:l.split()[2] for l in blobs.splitlines()}
    for m in names:
        fn=rows[m]["file"]
        b=Path(fn).read_bytes().replace(b"\r\n",b"\n")
        # Standard Git blob identity for the pinned SHA1 repository.
        h=hashlib.sha1(("blob "+str(len(b))+"\0").encode()+b).hexdigest()
        if ids["lean/"+fn]!=h: raise ValueError("different upstream blob "+fn)
    return len(names)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path)
    p.add_argument("--git-base",type=Path,help="optional checkout with the historical commit")
    a=p.parse_args()
    rows=module_data(read_all())
    groups=sorted({r["group"] for r in rows.values()})
    summary={g:summarize(rows,[m for m in rows if rows[m]["group"]==g]) for g in groups}
    summary["all"]=summarize(rows,rows)
    summary["library"]=summarize(rows,[m for m in rows if not m.startswith("checks.")])
    targets=["PerfectSTS19","PerfectSTS19.Main","PerfectSTS19.Internal",
             "PerfectSTS19.Equivalence","PerfectSTS19.Restriction","PerfectSTS19.Examples",
             "PerfectSTS19.Compact", "PerfectSTS19.Pricing", "PerfectSTS19.Eight",
             "PerfectSTS19.Unbounded", "PerfectSTS19.Coverage", "PerfectSTS19.Code",
             "PerfectSTS19.CycleType", "PerfectSTS19.Prefix", "PerfectSTS19.Interval",
             "PerfectSTS19.Short", "checks.Reference"]
    for t in targets:
        if t not in rows: continue
        mods=graph(t)
        summary[t]=summarize(rows,mods)
        if t not in ("PerfectSTS19","PerfectSTS19.Main","PerfectSTS19.Internal") and any(
                classify(m)=="upstream_generated" or m.endswith(".Internal") for m in mods):
            raise ValueError("circularity risk in "+t)
    for m in rows: graph(m)
    boundary=sorted({i for row in rows.values() for i in row["imports"] if i not in rows})
    if any(not i.startswith("Mathlib.") for i in boundary):
        raise ValueError("unexpected boundary import")
    flags={m:r["flags"] for m,r in rows.items() if r["flags"]}
    report=dict(lf_counts=summary,boundary=boundary,flags=flags,upstream_commit=HASH)
    if a.git_base: report["upstream_blobs_equal"]=sources_check(a.git_base,rows)
    print(json.dumps(report,indent=2))
    if a.out:
        a.out.mkdir(exist_ok=False,parents=True)
        for obj,file in [(report,"summary.json"),(rows,"files.json")]:
            (a.out/file).write_bytes((json.dumps(obj,indent=2)+"\n").encode())
        (a.out/"imports.dot").write_bytes(render(rows).encode())
    if flags: raise SystemExit("review flagged lines")

if __name__=="__main__":
    main()
