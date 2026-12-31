"""Show the first pivot in an actual case and the rejection witnesses before descent."""
from pathlib import Path
import argparse
import json
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"generator"))
from replay import read_modules, ensure, SOURCE
from eight import choose, CODES


def trace(record):
    (table,mask),data=record.state,record.code
    def value(i,j):return (table>>(5*(20*i+j)))&31
    def marked(i,j):return (mask>>(20*i+j))&1
    pivot=data&255
    a,b=(pivot&15)+1,(pivot>>4)+1
    ensure(16>=a>b>0 and not marked(a,b),"unexpected first pivot")
    cursor=8
    options=[j for j in range(1,17) if not marked(a,j) and not marked(b,j)]
    triples=[[i,j,value(i,j)] for i in range(1,20) for j in range(i+1,20) if j<value(i,j)]
    ensure(len(triples)==25,"seed")
    def witness(c,tag):
        o,d=divmod(tag,19)
        d+=1
        if d in (a,b,c):return None
        x,start,goal=[(a,b,c),(b,a,c),(c,a,b)][o]
        path=[start]
        for step in range(1,8):
            v=value(d if step%2 else x,path[-1])
            if not v or v in path:return None
            path.append(v)
            if v==goal:
                if step not in (3,5,7):return None
                return dict(x=x,d=d,path=path,length=step+1)
        return None
    actions=[]
    for c in options:
        bits=data>>cursor
        if not bits&1:
            actions.append(dict(bit=cursor,candidate=c,action="descend"))
            break
        tag=(bits>>1)&63
        legal={w:r for w in range(57) if (r:=witness(c,w))}
        ensure(tag in legal,"the archived label should explain the rejection")
        new=choose(sum(1<<w for w in legal),tag)
        actions.append(dict(bit=cursor,candidate=c,action="reject",label=tag,preferred=new,
                            low_bits_first=format(bits&127,"07b")[::-1],
                            recoded=format(CODES[new][0],"0"+str(CODES[new][1])+"b")[::-1],
                            witnesses=legal))
        cursor+=7
    return dict(pivot=[a,b],byte=hex(pivot),low_bits_first=format(pivot,"08b")[::-1],
                rank=(a-1)*(a-2)//2+b-1,candidates=options,actions=actions,
                third_matching=[value(19,i) for i in range(1,17)],triples=triples)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--case",type=int,choices=range(498),metavar="0..497",default=0)
    n=p.parse_args().case
    records=read_modules(SOURCE)[0]
    name=f"dead{n:03d}"
    print(json.dumps(dict(name=name,**trace(records[name])),indent=2))


if __name__=="__main__":
    main()
