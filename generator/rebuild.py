"""Recreate the search records and compare 56 generated Lean modules.

A C11 compiler with GCC/Clang bit builtins and Python 3.11+ suffice.
Neither Lean nor a previous output is needed for production or replay.
Suggested commands from the project root:
    python -B generator/rebuild.py
    python -B generator/rebuild.py --benchmark --cc "zig cc" --native
    python -B generator/rebuild.py --no-compare --out fresh-modules
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass, replace
from datetime import datetime, timezone
import hashlib
import io
import json
import os
import platform
from pathlib import Path
import shlex
import statistics
import subprocess
import sys
import tempfile
import time

from frontier import PREFIX, Frontier, cases, fragments, require, show
from replay import SOURCE, Replay, read_modules

BASE = "a6197383764eb2246f2756d5c4d0f464b9fc71ec"
HERE = Path(__file__).resolve().parent
MODES = {0: "slack0", 1: "slack1", -1: "greedy"}
FIELDS = ("pivots", "terminal", "single", "branching", "descents", "cycle4",
          "cycle6", "cycle8", "one_step_trials", "rollout_placements", "max_depth")


def now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="milliseconds")


def cpu() -> str:
    try:
        if os.name == "nt":
            import winreg
            with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE,
                                r"HARDWARE\DESCRIPTION\System\CentralProcessor\0") as k:
                return winreg.QueryValueEx(k, "ProcessorNameString")[0].strip()
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or "unknown"


def windows_usage(proc=None) -> dict:
    """For Windows CPython, query a live or just-exited process by its handle."""
    import ctypes as c
    from ctypes import wintypes as w

    class Counters(c.Structure):
        _fields_ = ([("cb", w.DWORD), ("faults", w.DWORD)] +
                    [(field, c.c_size_t) for field in
                     ("peak", "ws", "qp", "q", "np", "n", "pf", "pfp")])

    kernel = c.WinDLL("kernel32", use_last_error=True)
    psapi = c.WinDLL("psapi", use_last_error=True)
    kernel.GetCurrentProcess.restype = w.HANDLE
    h = w.HANDLE(kernel.GetCurrentProcess() if proc is None else int(proc._handle))
    t = (c.c_uint64 * 4)()
    info = Counters()
    info.cb = c.sizeof(info)
    out = {}
    if kernel.GetProcessTimes(h, *(c.byref(t, 8*i) for i in range(4))):
        out["cpu_s"] = (t[2] + t[3]) / 10_000_000
    if psapi.GetProcessMemoryInfo(h, c.byref(info), c.sizeof(info)):
        out["peak_working_set_bytes"] = info.peak
    return out


def python_usage() -> dict:
    if os.name == "nt":
        return windows_usage()
    import resource
    scale = 1 if sys.platform == "darwin" else 1024
    return {"cpu_s": time.process_time(),
            "peak_rss_bytes": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*scale}


def run(exe: list, data: bytes = b"") -> tuple[bytes, dict]:
    before = os.times()
    start = time.perf_counter()
    with subprocess.Popen(exe, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        raw, _ = proc.communicate(data)
        wall = time.perf_counter() - start
        require(proc.returncode == 0, f"{exe[0]} exited with code {proc.returncode}")
        if os.name == "nt":
            info = windows_usage(proc)
        else:
            after = os.times()
            info = {"cpu_s": (after.children_user - before.children_user +
                              after.children_system - before.children_system)}
    return raw, {"wall_s": round(wall, 6), **info}


def build(tmp: Path, cc: str, native: bool) -> tuple[dict, dict]:
    if Path(cc).is_file():
        command = [cc]
    elif os.name == "nt":
        command = [x.strip('"') for x in shlex.split(cc, posix=False)]
    else:
        command = shlex.split(cc)
    version = subprocess.check_output([*command, "--version"],
                                      stderr=subprocess.STDOUT).decode(errors="replace")
    flags = ["-O3", "-std=c11", "-Wall", "-Wextra"]
    if native:
        flags.append("-march=native")
    files = {}
    start = time.perf_counter()
    for stem in ("search", "census"):
        exe = tmp/(stem + (".exe" if os.name == "nt" else ""))
        subprocess.run([*command, *flags, str(HERE/(stem+".c")), "-o", str(exe)],
                       cwd=tmp, check=True)
        files[stem] = exe
    return files, {"name": Path(command[0]).name, "args": command[1:],
                   "version": version.splitlines()[0], "flags": flags,
                   "wall_s": round(time.perf_counter()-start, 6)}


@dataclass
class Result:
    mode: int
    stream: int
    metrics: dict


def parse(raw: bytes, rows: list[str], mode: int) -> list[Result]:
    values = []
    for i, line in enumerate(raw.splitlines()):
        row, choice, n, code, *counters = line.split()
        require(row.decode("ascii") == rows[i] and int(choice) == mode, "wrong record")
        value = int(code, 16)
        require(value.bit_length() == int(n)+1, "missing sentinel")
        entry = dict(zip(FIELDS, map(int, counters), strict=True))
        require(entry["terminal"]+entry["single"]+entry["branching"] == entry["pivots"],
                "wrong degree counts")
        values.append(Result(mode, value, entry))
    require(len(values) == len(rows), "record count mismatch")
    return values


def stats(items: list[Result]) -> dict:
    counts = Counter()
    for item in items:
        counts.update(item.metrics)
        counts["bits"] += item.stream.bit_length()
    counts["max_depth"] = max(item.metrics["max_depth"] for item in items)
    return dict(counts)


def validate(summary: dict, values: list[Result], counts: dict) -> None:
    """Compare every generated tree with the independently decoded tree."""
    cases_counts = summary["stages"]["cases"]
    totals = stats(values)
    for i, entry in enumerate(values):
        row = counts[f"dead{i:03d}"]
        require(row["bits"] == entry.stream.bit_length(), "inconsistent bit length")
        for key in ("pivots", "descents", "cycle4", "cycle6", "cycle8"):
            require(row[key] == entry.metrics[key], f"case {i}: {key} mismatch")
    hist = summary["child_histogram"]["cases"]
    require(hist[0] == totals["terminal"] and hist[1] == totals["single"],
            "terminal or single counts mismatch")
    require(cases_counts["bits"] == totals["bits"] and
            summary["maxima"]["cases"] == totals["max_depth"], "aggregate mismatch")


def compare_blobs(repo: Path, files: dict[str, bytes]) -> None:
    scope = BASE + ":lean/" + PREFIX.replace(".", "/") + "/"
    lines = "".join(scope + name + "\n" for name in sorted(files))
    data = io.BytesIO(subprocess.check_output(["git", "cat-file", "--batch"],
                                               cwd=repo, input=lines.encode("ascii")))
    for name in sorted(files):
        header = data.readline().split()
        require(len(header) == 3 and header[1] == b"blob", f"absent blob {name}")
        require(data.read(int(header[2])) == files[name] and data.read(1) == b"\n",
                f"different Git blob {name}")


def report(args, tmp: Path) -> dict:
    start = time.perf_counter()
    sizes = {}
    answer = {
        "started_utc": now(),
        "system": {"os": platform.platform(), "arch": platform.machine(),
                   "cpu": cpu(), "logical_cpu_count": os.cpu_count(),
                   "python": platform.python_version(),
                   "writer_threads": 1, "modes_run_in_parallel": False},
        "code_sha256_lf": {f.name: hashlib.sha256(f.read_bytes().replace(
            b"\r\n", b"\n")).hexdigest() for f in sorted(HERE.iterdir())
                           if f.suffix in (".py", ".c")},
        "timing": sizes,
    }
    binaries, answer["compiler"] = build(tmp, args.cc, args.native)

    t = time.perf_counter()
    tree = Frontier()
    signatures = list(map(show, tree.seeds))
    sizes["python_front_wall_s"] = round(time.perf_counter()-t, 6)
    answer["front"] = {"actions": tree.tally, "parts": len(tree.parts),
                       "max_pool": max(len(part.refs) for part in tree.parts),
                       "max_record_bits": max(part.bits.bit_length() for part in tree.parts)}
    raw, sizes["independent_census"] = run([binaries["census"]])
    census = json.loads(raw)
    require(census.pop("rows") == signatures, "census and partial frontier differ")
    answer["census"] = census

    data = ("\n".join(signatures)+"\n").encode("ascii")
    modes = [-1, 0, 1] if args.benchmark else [0, 1]
    results, times = {}, {MODES[k]: [] for k in modes}
    sizes["search"] = times
    sizes["order"] = []
    for rep in range(args.repeat):
        schedule = modes[rep % len(modes):] + modes[:rep % len(modes)]
        sizes["order"].append([MODES[k] for k in schedule])
        for k in schedule:
            name = MODES[k]
            print(f"Generating {name} ({rep+1}/{args.repeat})", file=sys.stderr, flush=True)
            raw, clock = run([binaries["search"], str(k)], data)
            items = parse(raw, signatures, k)
            if name in results:
                require(items == results[name], "nondeterministic run")
            results[name] = items
            times[name].append(clock)
    sizes["median_search_wall_s"] = {
        k: statistics.median(run["wall_s"] for run in elapsed)
        for k, elapsed in times.items()}
    t = time.perf_counter()
    pairs = list(zip(results["slack0"], results["slack1"], strict=True))
    selected = [min(pair, key=lambda v: v.stream.bit_length()) for pair in pairs]
    files = cases(tree, [v.stream for v in selected]) | fragments(tree)
    target = args.out or tmp/"generated"
    target.mkdir(parents=True, exist_ok=False)
    for name, content in files.items():
        (target/name).write_bytes(content)
    sizes["selection_and_emit_wall_s"] = round(time.perf_counter()-t, 6)
    answer["selection"] = {
        "chosen": Counter(MODES[v.mode] for v in selected),
        "ties": sum(a.stream.bit_length() == b.stream.bit_length() for a, b in pairs),
        "max_record_bits": max(v.stream.bit_length() for v in selected),
        "min_record_bits": min(v.stream.bit_length() for v in selected),
    }
    strategies = {name: stats(items) for name, items in results.items()}
    strategies["selected"] = {
        k: v for k, v in stats(selected).items()
        if k not in ("one_step_trials", "rollout_placements")}
    answer["strategy"] = strategies

    comparisons = {}
    if not args.no_compare:
        crlf = 0
        for name, expected in files.items():
            observed = (args.source/name).read_bytes()
            require(observed.replace(b"\r\n", b"\n") == expected, f"different {name}")
            crlf += expected != observed
        comparisons.update({"source_files": len(files), "converted_crlf": crlf})
    if args.git_base:
        compare_blobs(args.git_base, files)
        comparisons.update({"git_commit": BASE, "identical_blobs": len(files)})
    answer["comparison"] = comparisons

    parsed, root, extra = read_modules(target)
    answer.update(extra)
    sizes["independent_replay_wall_s"] = {}
    check = {"selected": selected}
    if args.benchmark:
        check.update(results)
    for label, streams in check.items():
        print(f"Replaying {label}", file=sys.stderr, flush=True)
        t = time.perf_counter()
        records = parsed.copy()
        for i, entry in enumerate(streams):
            name = f"dead{i:03d}"
            if label == "selected":
                require(records[name].code == entry.stream, "serializer changed the code")
            else:
                records[name] = replace(records[name], code=entry.stream)
        decoder = Replay(records)
        summary = decoder.run(root)
        validate(summary, streams, decoder.counts)
        sizes["independent_replay_wall_s"][label] = round(time.perf_counter()-t, 6)
        if label == "selected":
            answer["replay"] = summary
            answer["negative"] = decoder.negative_tests(root)
            # Hold pivots, traversal and front references fixed. Replace the
            # 1/7-bit choice by one 6-bit code from an alphabet of 58 symbols.
            for counts in summary["stages"].values():
                short = counts["cycle4"]+counts["cycle6"]+counts["cycle8"]
                counts["same_tree_fixed6_bits"] = counts["bits"]+5*counts["descents"]-short

    answer["ended_utc"] = now()
    sizes["whole_command_wall_s"] = round(time.perf_counter()-start, 6)
    sizes["python_process"] = python_usage()
    return answer


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"), help="e.g. 'clang' or 'zig cc'")
    p.add_argument("--native", action="store_true", help="also pass -march=native")
    p.add_argument("--out", type=Path, help="create this new directory and keep the 56 files")
    p.add_argument("--source", type=Path, default=SOURCE, help="compare with this Lean directory")
    p.add_argument("--no-compare", action="store_true", help="do not read a source directory")
    p.add_argument("--git-base", type=Path, help="also compare Goldbach Git blobs in this repo")
    p.add_argument("--benchmark", action="store_true",
                   help="run the greedy baseline, then replay every alternate stream as well")
    p.add_argument("--repeat", type=int, default=1, help="repeat each C search, rotating order")
    p.add_argument("--report", type=Path, help="create a new JSON file instead of printing")
    args = p.parse_args()
    if args.repeat < 1:
        p.error("--repeat must be positive")
    for path in (args.out, args.report):
        if path is not None and path.exists():
            p.error(f"refusing to overwrite {path}")
    with tempfile.TemporaryDirectory(prefix="sts19-") as work:
        result = report(args, Path(work))
    text = json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False)
    if args.report:
        with args.report.open("x", encoding="utf-8", newline="\n") as f:
            f.write(text+"\n")
        print("Report written to", args.report)
    else:
        print(text)


if __name__ == "__main__":
    main()
