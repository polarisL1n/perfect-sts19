"""Verify this snapshot against its manifests and the recorded Lean builds.

Run with Python 3.11+. No network, Lean invocation, or C compiler is used.
These checks detect inconsistencies in the stored evidence. For a fresh
kernel check, use scripts/reproduce.py as described in the README.
"""
from hashlib import sha256
import json
from pathlib import Path
import re

from verify import ROOT, graph, file_of

B = ROOT / "benchmarks"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, what):
    if not ok:
        raise ValueError(str(what))


def read(p):
    return json.loads(p.read_bytes())


def digest(p):
    data = p.read_bytes()
    if p.suffix != ".pdf":
        data = data.replace(b"\r\n", b"\n")
    return sha256(data).hexdigest()


def check_manifest():
    lines = (ROOT / "SHA256SUMS").read_text(encoding="utf8").splitlines()
    seen = set()
    for line in lines:
        expected, name = line.split("  ", 1)
        p = (ROOT / name).resolve()
        require(p.is_relative_to(ROOT) and name not in seen, name)
        require(digest(p) == expected, name)
        seen.add(name)
    print("PASS", len(seen), "snapshot digests (LF for text)")


def check_build(directory, target, size, reports):
    d = B / directory
    deps = graph(target)
    require(len(deps) == size and deps == read(d / "dependencies.json"), target)
    pins = {p["name"]: p["rev"] for p in read(ROOT / "lake-manifest.json")["packages"]}
    environment = read(d / "environment.json")
    require(environment["target"] == target and environment["packages"] == pins, d)
    require("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in environment["lean"], d)
    done = set()
    for line in (d / "events.jsonl").read_bytes().splitlines():
        row = json.loads(line)
        m = row["module"]
        path = ROOT / reports[m][0] if m in reports else file_of(m)
        require(m not in done and row["exit"] == 0 and digest(path) == row["sha256"], m)
        require(done.issuperset(deps[m] if m in deps else [target]), m)
        done.add(m)
    require(done == set(deps) | set(reports), directory)
    for kind, (src, count) in reports.items():
        code = (ROOT / src).read_text(encoding="utf8")
        output = (d / (kind + ".txt")).read_text(encoding="utf8")
        names = re.findall(r"(?m)^#print axioms\s+([\w.]+)\s*$", code)
        rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
        require(len(names) == count and names == [n for n, _ in rows], src)
        require(all(set(map(str.strip, x.split(","))) <= AXIOMS for _, x in rows), src)
    print("PASS", target, size, "modules and", sum(n for _, n in reports.values()), "axiom reports")


def check_supplements():
    holdings = {}
    for directory, root, count in [("counts", "Closed", 164), ("ranked", "RankFinal", 168)]:
        records = read(B / directory / "sources.json")["modules"]
        modules = {m[8:] for m in graph("Counted." + root) if m.startswith("Counted.")}
        require(len(records) == count and modules == set(records), root)
        for m, row in records.items():
            found = digest(ROOT / "Counted" / (m + ".lean"))
            require(found == row["sha256"], m)
            holdings[m] = found
    require(len(holdings) == 227, "supplement union")
    done = set()
    for stage in ("first", "bins", "order", "theory", "close"):
        for line in (B / "counts" / stage / "events.jsonl").read_bytes().splitlines():
            row = json.loads(line)
            k = row["module"]
            require(k not in done and row["exit"] == 0 and holdings[k] == row["sha256"], k)
            done.add(k)
    require(done == set(read(B / "counts/sources.json")["modules"]), "pricing transcript")
    ids = read(B / "counts/closure/correspondence.json")
    require(ids["records"] == 498 and ids["same_integer_arguments"] == 1494, "shared inputs")
    require(ids["public_sha256"] == read(B / "final/export.json")["sha256"], "public export")
    require(ids["counted_sha256"] == read(B / "counts/closure/metadata.json")["sha256"], "pricing export")
    print("PASS 227 supplemental sources and 164 successful price-module build records")
    print("The separate 168-module coverage project has no complete matrix verdict for this version.")


def main():
    check_manifest()
    require(len(graph("PerfectSTS19.Main")) == 69, "public theorem")
    check_build("final", "PerfectSTS19", 85,
                {"audit": ("checks/Axioms.lean", 16), "auxiliary": ("checks/All.lean", 38)})
    check_build("first", "First.Branching", 21, {"audit": ("First/Audit.lean", 19)})
    check_build("spectrum-build", "Sharp.Result", 32, {"audit": ("Sharp/Audit.lean", 28)})
    check_supplements()


if __name__ == "__main__":
    main()
