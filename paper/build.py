"""Build the manuscript offline using pdfLaTeX and BibTeX from a TeX Live installation."""
import argparse
from pathlib import Path
import os
import re
import subprocess
import sys

base=Path(__file__).resolve().parent
os.chdir(base)
stem="perfect-sts19"
os.environ.setdefault("SOURCE_DATE_EPOCH","1798675200")
os.environ.setdefault("TZ","UTC")
def run(cmd):
    print("+",*cmd,flush=True)
    r=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    txt=r.stdout.decode("utf8",errors="replace")
    if r.returncode:
        print(txt[-2300:])
        raise SystemExit(r.returncode)
    if cmd[0]=="bibtex": print(txt[-1000:])

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--figures",action="store_true",help="regenerate the TikZ sources from the artifact")
    p.add_argument("--strict",action="store_true",help="treat layout issues and unresolved references as errors")
    p.add_argument("--fast",action="store_true",help="one pass for editing only")
    a=p.parse_args()
    if a.figures: run([sys.executable,"-B","figures.py"])
    latex=["pdflatex","-file-line-error","-halt-on-error","-interaction=nonstopmode","-jobname="+stem,"main.tex"]
    run(latex)
    if not a.fast:
        run(["bibtex",stem])
        run(latex)
        run(latex)
        if re.search(r"Rerun to get|Rerun LaTeX", Path(stem+".log").read_text(encoding="utf8",errors="replace")):
            run(latex)
    txt=Path(stem+".log").read_text(encoding="utf8",errors="replace")
    issues=[m for m in txt.splitlines() if re.search(r"Overfull|arning:|Missing character|Undefined control|Rerun to get",m)]
    print("\n".join(issues[:40]))
    print("layout/reference issues:",len(issues))
    print("PDF:",Path(stem+".pdf").resolve())
    if a.strict and issues: raise SystemExit(2)
if __name__=="__main__":
    main()
