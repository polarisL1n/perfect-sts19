"""Count orbits of triples by the three conjugacy classes of colour permutations.

Run python -B scripts/orbits.py for the arithmetic checks on the saved counts.
Use --exe path/to/orbits to recompute with generator/orbits.c. No Lean input.
"""
from __future__ import annotations
import argparse
from collections import Counter
from pathlib import Path
import subprocess
import json

from series import admissible, marked, unrestricted
from symmetry_check import fixed_polynomial

BASE=Path(__file__).resolve().parents[1]/"benchmarks"
CELLS=["neither","twins_only","triangles_only","both"]


def require(ok,label):
    if not ok:raise ArithmeticError(label)


def cells(m):
    h=unrestricted(m//2)
    tri_free=sum((-1)**k*marked(m,k,0) for k in range(m//3+1))
    twin_free=sum((-1)**j*marked(m,0,j) for j in range(m//5+1))
    n=admissible(m)
    return (n,tri_free-n,twin_free-n,h-tri_free-twin_free+n)


def fixed_cells(n,rot):
    poly=fixed_polynomial(n,rot)
    tally=Counter()
    for (tri,twin),num in poly.items():tally[2*(tri>0)+(twin>0)]+=num
    return tuple(tally[j] for j in range(4))


def analyze(raw,maximum,audit):
    rows={}
    for line in raw.splitlines():
        m,mode,r,k,w,*values=line.split()
        key=int(m),mode,int(r),int(k)
        values=tuple(map(int,values))
        require(len(values)==4 and min(values)>=0 and key not in rows,line)
        rows[key]=(int(w),values)
    tables={}
    for m in range(8,maximum+1,2):
        n=m//2
        def read(tag,r,k,w=1):
            times,d=rows.pop((m,tag,r,k))
            require(times==w,(m,tag,r,k,w))
            return d
        counts=cells(m)
        fix=[0]*4
        swap=[0]*4
        cycle=[0]*4
        for r in range(2):
            for k in (range(2) if r else range(1,n+1)):
                keeps=(k%2==r)
                weight=n if r else 1 if k==n else 2
                entry=read("keeps" if keeps else "swaps",r,k,weight)
                if not keeps and (r or k==n):
                    require(entry==fixed_cells(n,not r),("marked fixed",m,r,k))
                sums=fix if keeps else swap
                for i,v in enumerate(entry):sums[i]+=weight*v
            for k in range(r,m,2):
                entry=read("cycles",r,k)
                for i,v in enumerate(entry):cycle[i]+=v
        numer=[counts[i]+fix[i]+3*swap[i]+2*cycle[i] for i in range(4)]
        require(all(v%(6*m)==0 for v in numer),("frame divisibility",m))
        classes=[v//(6*m) for v in numer]
        if m<=audit:
            require(read("all",0,0)==counts,("all",m))
            identity=[v+c for v,c in zip(fix,counts)]
            for j,values in enumerate([identity,swap,swap,swap,cycle,cycle]):
                require(list(read("frames",0,j))==values,("direct",m,j))
        if m==16:
            require(classes==[498,71,1481,166] and sum(classes)==2216,"order 19")
        if m==18:require(classes[0]==7116 and sum(classes)==28741,"order 21")
        def pack(i):
            return dict(rows=counts[i],nontrivial_kernel=fix[i],one_transposition=swap[i],
                        one_three_cycle=cycle[i],classes=classes[i])
        groups={label:pack(i) for i,label in enumerate(CELLS)}
        groups["compatible"]={k:sum(row[k] for row in groups.values()) for k in pack(0)}
        tables[str(m)]=groups
    require(not rows,"unexpected extra results")
    return dict(maximum=maximum,direct_through=audit,counts=tables)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--exe",type=Path,help="recompute by running compiled orbits.c")
    p.add_argument("--maximum",type=int,choices=range(8,33,2),metavar="8..32")
    p.add_argument("--audit",type=int,choices=[0,*range(8,19,2)],metavar="0 or 8..18")
    p.add_argument("--save",type=Path,help="write a fresh set of tables rather than checking the saved ones")
    p.add_argument("--raw",type=Path,help="start from supplied C output")
    a=p.parse_args()
    if a.raw and a.exe:p.error("use one data source")
    if not a.save:
        expected=json.loads((BASE/"orbits.json").read_bytes())
        maximum=a.maximum or expected["maximum"]
        audit=expected["direct_through"] if a.audit is None else a.audit
    else:
        maximum=a.maximum or 24
        audit=min(16,maximum) if a.audit is None else a.audit
    if audit>maximum:p.error("direct audit exceeds maximum")
    if a.exe:
        raw=subprocess.check_output([str(a.exe.resolve()),str(maximum),str(audit)],text=True)
    else:
        raw=(a.raw or BASE/"orbits.txt").read_text(encoding="ascii")
    data=analyze(raw,maximum,audit)
    if a.save:
        a.save.mkdir(parents=True,exist_ok=False)
        (a.save/"orbits.json").write_bytes((json.dumps(data,indent=2)+"\n").encode())
        (a.save/"orbits.txt").write_bytes(raw.encode("ascii"))
    else:
        require(data==expected,"archived class counts")
        require(raw==(BASE/"orbits.txt").read_text(encoding="ascii"),"per-symmetry counts")
    print("m   compatible classes   admissible classes")
    for m,record in data["counts"].items():
        print(m.rjust(2),str(record["compatible"]["classes"]).rjust(20),
              str(record["neither"]["classes"]).rjust(20))
    print("PASS finite orbit identities")


if __name__=="__main__":
    main()
