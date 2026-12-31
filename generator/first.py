"""First exterior block in a three-matching seed.

Check the complete list of forbidden triples in two ways. The first builds
all partial two-link graphs literally from triples, without testing colour
patterns. The second uses the mixed six-cycle criterion. Count the 5- and
6-cycles separately by a direct graph walk. All vertices are zero based.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import csv
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from math import comb

from frontier import pack
from replay import SOURCE, ensure, read_modules

ROOT=Path(__file__).resolve().parents[1]


def archived():
    records,_,_=read_modules(SOURCE)
    with (ROOT/"benchmarks/generator-cases.csv").open(encoding="ascii",newline="") as fp:
        rows=(r for r in csv.DictReader(fp) if r["variant"]=="selected")
        for i,r in enumerate(rows):
            ensure(r["id"]==f"{i:03d}","ordering")
            row=tuple(int(q,16) for q in r["row_zero_based"])
            ensure(pack(row)==records["dead"+r["id"]].state,"case "+r["id"])
            yield row


def matching(row):
    m=len(row)
    A=tuple(i^1 for i in range(m))
    B=tuple((i+1 if i%2 else i-1)%m for i in range(m))
    M=(A,B,row)
    for x in range(m):
        ensure(len({x,*(f[x] for f in M)})==4 and all(f[f[x]]==x for f in M),"factors")
    return M


def admissible(m):
    """Enumerate labelled third matchings, filtering at the end.

    The first two colours alternate on 0,1,...,m-1. Distances one
    and two cannot occur as third-colour edges. Connectivity tests
    and the direct neighbourhood tests require no seed ledger.
    """
    row=[-1]*m

    def connected(f):
        x=0
        for j in range(m//2):
            x=row[f[x]]
            if x==0:
                return j+1==m//2
        return False

    def extend(free):
        if not free:
            a,b,c=matching(tuple(row))
            if connected(a) and connected(b):
                N={frozenset((a[x],b[x],c[x])) for x in range(m)}
                if len(N)==m:
                    yield c
            return
        x,*ys=free
        for k,y in enumerate(ys):
            if 3<=y-x<=m-3:
                row[x],row[y]=y,x
                yield from extend(ys[:k]+ys[k+1:])
    yield from extend(list(range(m)))


def literal_graphs(M):
    """For each pair, record endpoints and sizes of path components.

    An added triple can change only a link of one of its vertices, and
    only at a pair with just one member of the triple. Its single added
    edge creates a short cycle exactly between short-path endpoints.
    """
    m=len(M[0])
    blocks=[(m,m+1,m+2)]
    for i,f in enumerate(M):
        blocks.extend((m+i,x,y) for x,y in enumerate(f) if x<y)
    ends=defaultdict(list)
    for p,q in combinations(range(m+3),2):
        adj=defaultdict(list)
        for t in blocks:
            if (p in t) != (q in t):
                x,y=(a for a in t if a!=p and a!=q)
                adj[x].append(y)
                adj[y].append(x)
        ensure(all(len(xs)==len(set(xs))<=2 for xs in adj.values()),"degree")
        unseen=set(adj)
        while unseen:
            start=unseen.pop()
            todo=[start]
            part=[]
            while todo:
                a=todo.pop()
                part.append(a)
                for w in adj[a]:
                    if w in unseen:
                        unseen.remove(w)
                        todo.append(w)
            tips=sorted(v for v in part if len(adj[v])==1)
            if not tips:
                ensure(len(part)>=m,"old short cycle")
                continue
            ensure(len(tips)==2,"path component")
            if tips[-1]<m and len(part)<m:
                for x,d in [(p,q),(q,p)]:
                    if x<m:
                        ends[x,tips[0],tips[1]].append((d,len(part)))
    return ends


def cycles(M):
    """Enumerate unoriented simple cycles by their minimum vertex."""
    m=len(M[0])
    penta=set()
    hexa=set()
    def walk(xs,colours):
        for j,f in enumerate(M):
            y=f[xs[-1]]
            n=len(xs)
            if y==xs[0] and xs[1]<xs[-1]:
                if n==5:
                    penta.add(xs)
                if n==6 and colours[:3]==colours[3:]+(j,):
                    hexa.add(xs)
            elif n<6 and y>xs[0] and y not in xs:
                walk(xs+(y,),colours+(j,))
    for x in range(m):
        walk((x,),())
    return penta,hexa


def verify(row):
    M=matching(row)
    m=len(row)
    N=[{f[x] for f in M} for x in range(m)]
    ensure(len(set(map(frozenset,N)))==m,"twins")
    ensure(all(not N[x]&N[y] for x in range(m) for y in N[x]),"triangle")
    pairs=[(x,y) for x,y in combinations(range(m),2) if y not in N[x]]
    ind={t for t in combinations(range(m),3) if all(y not in N[x] for x,y in combinations(t,2))}
    ensure(len(ind)==comb(m,3)-3*m//2*(m-2)+3*m,"independent triples")
    flags=defaultdict(set)
    rejected=set()
    for x in range(m):
        for i,A in enumerate(M):
            y,z=sorted(A[B[x]] for j,B in enumerate(M) if i!=j)
            t=tuple(sorted([x,y,z]))
            ensure(len(set(t))==3 and x not in N[y]|N[z],"centred pattern")
            if t in ind:
                flags[t].add((x,i))
            else:
                rejected.add((x,i))
    ends=literal_graphs(M)
    direct=defaultdict(set)
    for t in ind:
        for x in t:
            y,z=(u for u in t if u!=x)
            for d,size in ends.get((x,y,z),()):
                if d not in t:
                    ensure(d>=m and size==6,"unexpected new cycle")
                    direct[t].add((x,d-m))
    ensure(direct==flags,"all mixed witnesses")
    ensure(all(len(fs)==len({x for x,_ in fs}) and len(fs) in (1,3)
               for fs in flags.values()),"multiplicities")
    penta,hexa=cycles(M)
    lost=set()
    for cycle in penta:
        colours=[next(i for i,A in enumerate(M) if A[x]==y)
                 for x,y in zip(cycle,cycle[1:]+cycle[:1],strict=True)]
        single,=(a for a in colours if colours.count(a)==1)
        j=colours.index(single)
        lost.update([(cycle[j],colours[(j+1)%5]),(cycle[(j+1)%5],colours[(j-1)%5])])
        # The forced colour at an endpoint is the colour on the other
        # nonsingleton edge at distance one from the singleton's far end.
    ensure(lost==rejected and len(lost)==2*len(penta),"5-cycle flags")
    triples={tuple(sorted(c[j::2])) for c in hexa for j in (0,1)}
    ensure(triples=={t for t in flags if len(flags[t])==3} and
           len(triples)==2*len(hexa),"6-cycle triples")
    allowed=ind-flags.keys()
    ensure(len(allowed)==m*(m-2)*(m-10)//6+2*len(penta)+4*len(hexa),"total")
    degrees=Counter(p for t in allowed for p in combinations(t,2))
    counts=Counter()
    for x,y in pairs:
        s=len(N[x]&N[y])
        d=degrees[x,y]
        ensure((m-(10 if s==2 else 11))<=d<=(m-(7 if s==1 else 8)),"pair degree")
        counts[s,d]+=1
    return (len(penta),len(hexa),len(flags)-len(triples),len(triples),len(allowed)),counts


def measure(rows):
    total=Counter()
    freq=Counter()
    joint=Counter()
    degrees=Counter()
    ledger=[]
    for row in rows:
        line,d=verify(row)
        total.update(dict(zip(("pentagons","hexagons","single","triple","allowed"),line,strict=True)))
        degrees.update(d)
        joint[line[:2]]+=1
        freq[line[-1]]+=1
        ledger.append(list(line))
    return dict(seeds=len(ledger),totals=dict(total),by_count=sorted(map(list,freq.items())),
                by_cycles=[[a,b,v] for (a,b),v in sorted(joint.items())],
                by_pair=[[s,d,v] for (s,d),v in sorted(degrees.items())],
                columns=["pentagons","hexagons","single","triple","allowed"],ledger=ledger)


def chorded_example():
    """Ten exterior points, opposite chords. Induced hexagons alone give a wrong count."""
    row=tuple((i+5)%10 for i in range(10))
    ensure(row in admissible(10),"opposite chords")
    M=matching(row)
    five,six=cycles(M)
    ensure(not five and len(six)==5,"5- and 6-cycles")
    for h in six:
        ensure(sum(h[i+3]==f[h[i]] for i in range(3) for f in M)==1,"one chord")
    data,domains=verify(row)
    ensure(data==(0,5,0,10,20) and domains==Counter({(j,2):10 for j in range(3)}),
           "ten-point example")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path)
    p.add_argument("--labelled",type=int,nargs="+",choices=[8,10,12,14,16],
                   help="all labelled rows for these sizes, in place of the archive")
    p.add_argument("--compare",type=Path)
    opt=p.parse_args()
    chorded_example()
    if opt.labelled:
        report={}
        for m in opt.labelled:
            row=measure(admissible(m))
            ensure(row["seeds"]=={8:0,10:33,12:237,14:3176,16:43576}[m],"labelled")
            del row["ledger"],row["columns"]
            report[str(m)]=row
            print("PASS",m,row["seeds"],row["totals"],flush=True)
    else:
        report=measure(archived())
        ensure(report["seeds"]==498,"seeds")
        print("PASS",report["seeds"],report["totals"])
    raw=(json.dumps(report,indent=2)+"\n").encode("ascii")
    if opt.out:
        with opt.out.open("xb") as f:
            f.write(raw)
    if opt.compare:
        ensure(raw==opt.compare.read_bytes().replace(b"\r\n",b"\n"),"record mismatch")
    print("Report SHA-256",sha256(raw).hexdigest())


if __name__=="__main__":
    main()
