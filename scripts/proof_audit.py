"""Describe an uncompressed Lean 4.36 NDJSON export of a trusted local build.

This reader inventories declarations. It is not a type checker.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("proof",type=Path)
    p.add_argument("--expect",nargs="+",default=["no_perfect_steiner_triple_system_19",
                   "no_perfect_steiner_triple_system_of_card_19"])
    a=p.parse_args()
    if hasattr(sys,"set_int_max_str_digits"): sys.set_int_max_str_digits(0)
    names={0:""}
    counts=Counter()
    axioms=[]
    declarations={}
    unsafe=[]
    opaque=[]
    targets={}
    meta={}
    digest=hashlib.sha256()
    with a.proof.open("rb") as f:
        for raw in f:
            digest.update(raw)
            row=json.loads(raw)
            if "meta" in row:
                meta=row["meta"]
            if "in" in row:
                v=row["num"] if "num" in row else row["str"]
                prefix=names[v["pre"]]
                names[row["in"]]=(prefix+"." if prefix else "")+str(v.get("str",v.get("i")))
            if "ie" in row or "il" in row or "in" in row:
                counts["expressions" if "ie" in row else "levels" if "il" in row else "names"]+=1
                continue
            if len(row)!=1: raise ValueError("ambiguous top-level form")
            kind,val=next(iter(row.items()))
            if kind=="meta": continue
            if kind=="inductive":
                counts["inductive_blocks"]+=1
                items=[(k,z) for k in ("types","ctors","recs") for z in val[k]]
            elif kind in ("axiom","def","thm","opaque","quot"):
                items=[(kind,val)]
            else:
                raise ValueError("unknown declaration "+kind)
            for k,v in items:
                counts[k]+=1
                name=names[v["name"]]
                if name in declarations: raise ValueError("duplicate "+name)
                declarations[name]=k
                if k=="axiom": axioms.append(name)
                if k=="opaque": opaque.append(name)
                if v.get("isUnsafe",False) or v.get("safety","safe")!="safe":
                    unsafe.append(name)
                if name in a.expect: targets[name]=k
    info={"format":meta,"sha256":digest.hexdigest(),"bytes":a.proof.stat().st_size,
          "counts":dict(counts),"declarations":len(declarations),"targets":targets,
          "axioms":sorted(axioms),"opaque":sorted(opaque),"non_safe":sorted(unsafe)}
    print(json.dumps(info,indent=2,ensure_ascii=False))
    if (not set(axioms)<= {"propext","Classical.choice","Quot.sound"} or unsafe or
        any(targets.get(n)!="thm" for n in a.expect)):
        raise SystemExit("unexpected assumption, unsafe declaration or missing target")

if __name__=="__main__":
    main()
