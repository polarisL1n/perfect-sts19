"""Derive and check a prefix certificate from first-hit incidence counts.

One pass through the archived mask histogram suffices. The previous
exchange enumeration is used only for a final comparison. The resulting
numbers are proposals to the separate Lean proof. Ranks start at zero.
"""
from __future__ import annotations

import argparse
import csv
from hashlib import sha256
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
N = 57
SITES = 2037386
ORDER = [16, 36, 18, 37, 17, 35, 56, 55, 54, 44, 47, 53, 48, 38, 41, 45, 39, 43, 46, 52, 40, 42, 50, 51, 49, 1, 3, 33, 0, 2, 31, 28, 32, 29, 34, 19, 27, 25, 30, 6, 26, 5, 4, 7, 15, 23, 24, 8, 21, 9, 10, 13, 12, 20, 11, 22, 14]


def need(test, label):
    if not test:
        raise ValueError(str(label))


def compute():
    need(sorted(ORDER) == list(range(N)), "permutation")
    rows = [[0]*N for _ in range(N+1)]
    hist = [0]*64
    seen = set()
    with (ROOT/"benchmarks/legal-labels.csv").open(encoding="ascii",newline="") as src:
        for x in csv.DictReader(src):
            mask,n = int(x["mask_hex"],16),int(x["multiplicity"])
            need(n>0 and 0<mask<1<<N and mask not in seen,"invalid mask")
            seen.add(mask)
            ranks = [i for i,w in enumerate(ORDER) if (mask>>w)&1]
            for j in ranks:
                rows[1+ranks[0]][j] += n
            if len(ranks)==1:
                rows[0][ranks[0]] += n
            hist[sum(1<<i for i in ranks if i<6)] += n
    need(len(seen)==47378 and sum(hist)==SITES,"frequency coverage")
    return rows,hist


def early(C,hist):
    """Four small optima use the six leaders and raw incidence bounds."""
    counts = [sum(row[j] for row in C) for j in range(N)]
    need(max(counts)==198363 and max(counts[6:])==134498,"raw incidence")
    out=[]
    for k in range(1,5):
        best=sum(C[i][i] for i in range(k))
        scores={sum(1<<i for i in sub):0 for sub in itertools.combinations(range(6),k)}
        for key in scores:
            scores[key]=sum(a for mask,a in enumerate(hist) if mask & key)
        need(scores.pop((1<<k)-1)==best,k)
        outside=198363*(k-1)+134498
        need(max(max(scores.values()),outside)<best,k)
        out.append(dict(k=k,coverage=best,outside_upper=outside,inside_next=max(scores.values())))
    return out


def certificate(S,C,k):
    """Search a single integer threshold. Monotone prefix loss bounds
    make it sufficient to try the values at their breakpoints.
    """
    options = []
    for i in range(k):
        loss=C[i][i]
        lower=[]
        for j,v in enumerate(C[i]):
            if j!=i:
                loss-=v
            lower.append(max(S[i],loss))
        options.append(lower)
    thresholds = {val for row in options for val in row[k-1:] if C[k][k] <= val}
    best=None
    for p in sorted(thresholds):
        if any(row[k-1]<p for row in options):
            continue
        cuts = [max(t+1 for t,v in enumerate(row) if v>=p) for row in options]
        estimates = [sum(C[i][j] for i in range(N) if i>=k or j>=cuts[i])
                     for j in range(k,N)]
        q=max(estimates)
        alt=(p-q,p,q,cuts)
        if best is None or alt>best:
            best=alt
    gap,p,q,cuts=best
    need(gap>=0 and (gap==0)==(k==14),k)
    return dict(k=k,p=p,q=q,cut=cuts,margin=gap)


def verify(S,C,r):
    k,p,q,t=r["k"],r["p"],r["q"],r["cut"]
    need(len(t)==k and all(k<=x<=N for x in t), k)
    low=[max(S[i],C[i][i]-sum(C[i][:t[i]])+C[i][i]) for i in range(k)]
    upper=[sum(C[i][j] for i in range(N)) -
           sum(C[i][j] for i in range(k) if j<t[i]) for j in range(k,N)]
    need(max(upper)<=q<=p<=min(low), k)
    if p==q:
        need([v for v in range(k) if low[v]==p]==[13], "exceptional row")
        need([k+v for v,x in enumerate(upper) if x==q]==[15], "exceptional column")
        need(C[13][13]==C[13][15]+C[14][15]+C[15][15],"tie accounting")


def pack(digits,width):
    result=0
    for i,v in enumerate(digits):
        need(0<=v<1<<width,"field overflow")
        result |= v<<(width*i)
    return result


def analyze():
    rows,hist=compute()
    S,C=rows[0],rows[1:]
    small=early(C,hist)
    proof=[certificate(S,C,k) for k in range(5,N)]
    for r in proof:
        verify(S,C,r)
    prev=json.loads((ROOT/"benchmarks/coverage.json").read_bytes())
    increments=[C[i][i] for i in range(N)]
    need(ORDER==prev["order"] and increments==prev["increments"],"greedy order")
    for k,row in enumerate(prev["by_size"],1):
        mask=sum(1<<i for i in ORDER[:k])
        expected={mask}
        if k==14:
            expected.add(mask^(1<<38)^(1<<45))
        need({int(x,16) for x in row["maxima_hex"]}==expected,"maximum sets")
        need(sum(increments[:k])==row["coverage"],"prefix score")
    need(sum(increments)==SITES,"diagonal")
    return rows,dict(order=ORDER,increments=increments,small=small,certificate=proof,
                     rows=rows,leader_bins=hist,comparison="57 sizes agree")


def literals(body):
    p,q,t = [0]*N,[0]*N,[0]*(N*N)
    for r in body["certificate"]:
        k=r["k"]
        p[k],q[k]=r["p"],r["q"]
        t[k*N:k*N+k]=r["cut"]
    return dict(measured=pack(itertools.chain.from_iterable(body["rows"]),22),
                lowTable=pack(p,18),highTable=pack(q,18),cutTable=pack(t,6))


def lean_file(body):
    lines=["import Counted.RankCheck","","namespace Counted.Ranked",""]
    for key,v in literals(body).items():
        lines.extend([f"def {key} : Nat := {hex(v)}",""])
    lines.extend(["end Counted.Ranked",""])
    return "\n".join(lines).encode("utf8")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--matrix",type=Path,help="output matrix.json of ranked.py")
    p.add_argument("--out",type=Path,help="fresh folder for the numbers and Lean literals")
    a=p.parse_args()
    rows,body=analyze()
    data=lean_file(body)
    if a.matrix:
        meta=json.loads(a.matrix.read_bytes())
        need(meta["cells"]==rows and meta["order"]==ORDER,"matrix")
        need(int(meta["number"],16)==literals(body)["measured"],"packed value")
    if a.out:
        a.out.mkdir(parents=True,exist_ok=False)
        (a.out/"Counted").mkdir()
        (a.out/"Counted/RankNumbers.lean").write_bytes(data)
        (a.out/"bounds.json").write_bytes((json.dumps(body,indent=2)+"\n").encode("utf8"))
    print("PASS joint incidence, singleton counts and unique maxima except the tie at k=14")
    print("RankNumbers.lean",sha256(data).hexdigest())


if __name__=="__main__":
    main()
