"""Clean standalone build of the first exterior block results.

The six optional replays require the exporter, checkers and psutil on PATH
or in the active Python environment as appropriate. See REPRODUCE.md.
"""
import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]



def run(name, *args, **kwargs):
    cmd = [sys.executable, "-B", "scripts/" + name + ".py", *map(str, args)]
    print(subprocess.list2cmdline(cmd), flush=True)
    subprocess.run(cmd, cwd=ROOT, check=True, **kwargs)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packages", type=Path, default=ROOT / ".lake/packages")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--export", action="store_true", help="export all 19 targets")
    p.add_argument("--replay", action="store_true", help="export and run six readers")
    p.add_argument("--sharp", action="store_true", help="include star products and spectrum, using their audit")
    a = p.parse_args()
    pkgs, out = a.packages.resolve(), a.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    target = "Sharp.Result" if a.sharp else "First.Branching"
    audit = ROOT / ("Sharp/Audit.lean" if a.sharp else "First/Audit.lean")
    run("verify", "--target", target, "--packages", pkgs,
        "--jobs", 1, "--check", audit, "--out", out / "build")
    if a.export or a.replay:
        names = re.findall(r"(?m)^#print axioms ([\w.]+)\s*$", audit.read_text(encoding="utf8"))
        exp = out / "export"
        readers = ["lean", "nanoda", "lean4lean", "lean-paranoid", "con-ron", "con-leche"]
        run("replay", "--lib", out / "build/lib", "--packages", pkgs,
            "--module", target, "--decl", *names, "--out", exp,
            "--memory-mib", 3400, "--threads", 1, "--timeout", 720,
            "--kernels", *(readers if a.replay else []))
        with (exp / "inventory.json").open("xb") as out_file:
            run("proof_audit", exp / "proof.ndjson", "--expect", *names, stdout=out_file)


if __name__ == "__main__":
    main()
