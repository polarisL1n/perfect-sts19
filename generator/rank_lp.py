"""Exact small linear-program certificates for the first-rank cover problem.

The 6-bit masks in this file use the *ranked* order. The older capped-code
histogram uses the same labels in numerical order. No LP solver is needed.
The optimal faces are derived in the accompanying ordinary argument.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from rank_bound import ORDER, N, SITES, analyze, need, verify

PAIRS3 = {(1,2):595,(2,4):2500,(2,6):2413,(3,4):1000,(3,5):3000,(3,6):2127,
          (4,5):Fraction(6799,2),(4,6):Fraction(3915,2),(5,6):Fraction(6803,2)}
PAIRS4 = {(3,4):127,(4,5):1316,(4,6):1414,(5,6):2485}
HALF = Fraction(1,2)
SUPPORT = {2:[1,1,0,0,0,0],3:[HALF]*6,4:[1,1]+[HALF]*4}


def bits(j):
    return tuple(i+1 for i in range(6) if j>>i&1)


def dual(k,m,n):
    """Sum of the site multipliers in one ranked six-bit bin."""
    S=bits(m)
    if k==2:
        if m&3==3 or m&15==13:
            return 0
        return n-{5:3093,9:1586,14:31}.get(m,0)
    if len(S)<2:
        return n
    return (PAIRS3 if k==3 else PAIRS4).get(S,0)


def unique(k,inner,price,weighted,hist):
    # Interior bins force x_i + x_j = 1. Propagate through an odd cycle.
    if k==2:
        need(min(inner[:2])>max(inner[2:]),"strict top two")
        return
    free={i+1 for i in range(6) if inner[i]==price}
    need(all(w>=price for w in inner) and free==({1,2,3,4,5,6} if k==3 else {3,4,5,6}),k)
    edges={bits(j) for j in range(64) if 0<weighted[j]<hist[j]}
    need(all(len(e)==2 and set(e)<=free for e in edges),"edges")
    known={4,5,6}
    need(set(combinations(sorted(known),2))<=edges,"triangle")
    for _ in range(6):
        for a,b in edges:
            if a in known or b in known:
                known.update((a,b))
    need(known==free,"uniqueness")


def small(k,hist,upper):
    x=SUPPORT[k]
    need(sum(x)==k and all(0<=v<=1 for v in x),k)
    y=[dual(k,m,n) for m,n in enumerate(hist)]
    need(all(0<=v<=n for v,n in zip(y,hist,strict=True)), "multipliers")
    values=[min(1,sum(x[i-1] for i in bits(m))) for m in range(64)]
    primal=sum(n*v for n,v in zip(hist,values,strict=True))
    coefficients=[sum(y[j] for j in range(64) if j>>i&1) for i in range(6)]
    price=sorted(coefficients,reverse=True)[k-1]
    need(upper<price,"exterior slack")
    bound=SITES-sum(y)+sum(sorted(coefficients,reverse=True)[:k])
    need(bound==primal,k)
    unique(k,coefficients,price,y,hist)
    return dict(k=k,x=list(map(str,x)),weighted_bins=list(map(str,y)),
                top_coefficients=list(map(str,coefficients)),objective=str(primal),unique=True)


def inspect():
    rows,body=analyze()
    C=rows[1:]
    raw=[sum(row[j] for row in C) for j in range(N)]
    need(max(raw)==raw[0] and raw.count(raw[0])==1,"size one")
    old=json.loads((Path(__file__).resolve().parents[1]/"benchmarks/counts/histogram.json").read_bytes())
    order=sorted(ORDER[:6])
    for mask,n in enumerate(body["leader_bins"]):
        index=sum(1<<order.index(ORDER[i-1]) for i in bits(mask))
        need(old["histogram"][index]==n,"histogram order")
    special=[]
    for k in (2,3,4):
        d=small(k,body["leader_bins"],max(raw[6:]))
        d["integral"]=sum(body["increments"][:k])
        d["excess"]=str(Fraction(d["objective"])-d["integral"])
        special.append(d)
    need([r["excess"] for r in special]==["0","12055/2","1774"],"gaps")
    for b in body["certificate"]:
        verify(rows[0],C,b)
    need([b["k"] for b in body["certificate"]]==list(range(5,N)),"range")
    need(all(v>0 for v in rows[0]), "positive singleton counts")
    return dict(special=special,other_optima_match=True,non_unique=[14],
                bit_order=ORDER[:6],outside_upper=max(raw[6:]))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path)
    a=p.parse_args()
    result=inspect()
    if a.out:
        with a.out.open("xb") as f:
            f.write((json.dumps(result,indent=2)+"\n").encode())
    for r in result["special"]:
        print("PASS",r["k"],r["objective"],r["excess"],r["top_coefficients"])
