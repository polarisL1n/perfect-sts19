"""Transcode the 498 archived STS(19) case proofs without changing their trees.

The source proofs are input data. No search for new pivots is performed.
Replaying the generated numerals and comparing their events provides an
independent diagnostic. Only Lean gives the logical verification.
"""
from __future__ import annotations

import argparse
from array import array
from collections import Counter
import csv
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import platform
import sys
import time

import compact_bound
import compact_check
from replay import BOARD, SOURCE, Replay, ensure, read_modules

OLD_IMPORT = "import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSeven.Engine"
NEW_IMPORT = "import PerfectSTS19.Compact"
PIVOTS = tuple(a+16*b for a in range(1, 16) for b in range(a))
PAIR_TABLE = sum(word << (8*k) for k, word in enumerate(PIVOTS))
CHILD = 120                 # Internal event byte, outside the 120 pivot codes.
REJECT = 128                # Internal event byte range 128 .. 184.
SHORT4 = (1 << 16) | (1 << 18) | (1 << 36)
SHORT5 = ((7 << 16) | (7 << 35) | (7 << 54)) ^ SHORT4


def reject_code(witness: int) -> tuple[int, int]:
    """Return an LSB-first code and its length including the action tag."""
    # Exchange two symbols to realize the best three-label coverage.
    witness = {17: 36, 36: 17}.get(witness, witness)
    orientation, d = divmod(witness, 19)
    if d < 16:
        return (d << 3) + 4 + orientation + 1, 7
    colour = d - 15
    if orientation == 0:
        return colour, 4
    return colour + 8 + 16*(orientation-1), 5


REJECT_CODES = tuple(reject_code(w) for w in range(57))


def action_table() -> int:
    entries = [None]*128
    for witness, (code, length) in enumerate(REJECT_CODES):
        ensure(code < (1 << length), "oversize code")
        for index in range(code, 128, 1 << length):
            ensure(entries[index] is None, "overlapping prefix")
            entries[index] = witness + 64*length
    for index in range(0, 128, 4):
        ensure(entries[index] is None, "child prefix reused")
        entries[index] = 64*2
    ensure(None not in entries, "incomplete table")
    return sum(entry << (9*index) for index, entry in enumerate(entries))


ACTION_TABLE = action_table()


def best(mask: int, original: int) -> int:
    """Minimize field width, preserving the original label on ties."""
    choices = mask & SHORT4 or mask & SHORT5 or mask
    if choices & (1 << original):
        return original
    return (choices & -choices).bit_length() - 1


def encode(events: bytearray, masks: array, optimize: bool, *,
           codes=REJECT_CODES, chooser=best) -> int:
    """Serialize one tree, grouping bits into bytes to avoid growing shifts."""
    octets = bytearray()
    pending = length = index = 0
    for event in events:
        if event < CHILD:
            code, width = event, 7
        elif event == CHILD:
            code, width = 0, 2
        else:
            w = event-REJECT
            if optimize:
                w = chooser(masks[index], w)
            index += 1
            code, width = codes[w]
        pending |= code << length
        length += width
        if length >= 8:
            octets.append(pending & 255)
            pending >>= 8
            length -= 8
    ensure(index == len(masks), "extra witness choices")
    octets.append(pending | (1 << length))
    return int.from_bytes(octets, "little")


def render(source: Path, codes: dict[str, int], *, header=NEW_IMPORT,
           theorem="compactCertified") -> dict[str, bytes]:
    """Preserve all board literals, declaration names, file order and budgets."""
    seen = set()

    def convert(m):
        label = "dead" + m[1]
        ensure(label not in seen, "duplicate board")
        seen.add(label)
        text = m[0]
        old = "certified 0x" + m[4]
        ensure(text.count(old) == 1, "unexpected proof layout")
        return text.replace(old, f"{theorem} 0x{codes[label]:x}")

    result = {}
    for k in range(48):
        name = f"Cases{k:02d}.lean"
        text = (source/name).read_text(encoding="utf-8")
        ensure(text.startswith(OLD_IMPORT+"\n"), "unexpected module header")
        text = BOARD.sub(convert, text.replace(OLD_IMPORT, header, 1))
        result[name] = text.encode("utf-8")
    ensure(seen == set(codes), "source module coverage")
    return result


def save_new(target: Path, modules: dict[str, bytes]) -> None:
    target.mkdir(parents=True, exist_ok=False)
    for name, body in modules.items():
        (target/name).write_bytes(body)


class Recorder(Replay):
    """Observe the original checker and compute the full choice set at each exit."""

    def __init__(self, records):
        self.active = None
        self.events = {}
        self.options = {}
        super().__init__(records)

    def visit(self, label, added):
        if label.startswith("dead"):
            self.active = label
            self.events[label] = bytearray()
            self.options[label] = array("Q")
        super().visit(label, added)
        self.active = None

    def scan(self, stage, label, data, x, y, next_node):
        if stage == "cases":
            ensure(x > y, "pair convention changed")
            self.events[label].append((x-1)*(x-2)//2 + y-1)
        super().scan(stage, label, data, x, y, next_node)

    def assign(self, a, b, c, insert):
        if self.active and insert:
            self.events[self.active].append(CHILD)
        super().assign(a, b, c, insert)

    def cycle(self, a, b, c, tag):
        if self.active:
            # Remove the terminal d-edge from the desired path and match
            # the remaining endpoint to d(goal), using involutivity.
            mask = 0
            for x, src, goal, offset in ((a,b,c,0), (b,a,c,19), (c,a,b,38)):
                direct = self.rows[x]
                for d in range(1, 20):
                    other = self.rows[d]
                    end = other[goal]
                    first = other[src]
                    if not end or not first:
                        continue
                    # d cannot be x, src or goal because those rows have
                    # either a blank diagonal or an unfilled candidate pair.
                    p = direct[first]
                    if (p == end or direct[other[p]] == end or
                            direct[other[direct[other[p]]]] == end):
                        mask |= 1 << (offset+d-1)
            ensure(mask & (1 << tag), "original rejection unexplained")
            self.events[self.active].append(REJECT+tag)
            self.options[self.active].append(mask)
        return super().cycle(a, b, c, tag)


def witness_stats(recorder, freq):
    old_counts, new_counts, widths = Counter(), Counter(), Counter()
    for label, events in recorder.events.items():
        labels = (op-REJECT for op in events if op >= REJECT)
        for w, choices in zip(labels, recorder.options[label], strict=True):
            new = best(choices, w)
            old_counts[w] += 1
            new_counts[new] += 1
            if new != w:
                widths[f"{REJECT_CODES[w][1]}_to_{REJECT_CODES[new][1]}"] += 1
    hist = Counter()
    for mask, count in freq.items():
        hist[mask.bit_count()] += count
    return {"distinct_masks": len(freq), "cardinality_histogram": hist,
            "singleton_by_label": [freq[1 << i] for i in range(57)],
            "old_by_label": [old_counts[i] for i in range(57)],
            "new_by_label": [new_counts[i] for i in range(57)],
            "replacements_by_width": widths}


def test_corruptions(old, new, label, masks, tables=None):
    """Use structurally invalid mutations for deterministic rejection tests."""
    if tables is None:
        tables = compact_check.unpack(PAIR_TABLE, ACTION_TABLE)
    code = new[label]
    alternatives = {"pivot": (code & ~127) | 127,
                    "trailing": code | (1 << code.bit_length()),
                    "truncated": code ^ (1 << (code.bit_length()-1))}
    if masks:
        # The first candidate action begins right after the first pivot.
        alternatives["branch"] = (code & ~(3 << 7)) | (int((code >> 7 & 3) == 0) << 7)
    result = {}
    for name, edited in alternatives.items():
        try:
            compact_check.Parallel(old[label], edited, tables, masks).run()
        except ValueError as exc:
            result[name] = str(exc)
        ensure(name in result, "mutation accepted")
    return {"label": label, "rejected": result}


def write_reports(folder, report, groups, detail):
    folder.mkdir(parents=True, exist_ok=True)
    compact_bound.save_incidence(folder/"compact-coverage.csv", groups)
    with (folder/"compact-cases.csv").open("x", encoding="ascii", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(detail[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(detail)
    with (folder/"compact.json").open("x", encoding="utf-8", newline="\n") as f:
        json.dump(report, f, ensure_ascii=False, sort_keys=True, indent=2)
        f.write("\n")


def execute(args):
    begin, cpu = time.perf_counter(), time.process_time()
    started = datetime.now(timezone.utc).isoformat(timespec="seconds")
    timings = {}
    t = time.perf_counter()
    print("Replaying the original records and listing admissible labels", file=sys.stderr)
    records, root, metadata = read_modules(args.source)
    recorder = Recorder(records)
    original = recorder.run(root)["stages"]["cases"]
    timings["collect_wall_s"] = round(time.perf_counter()-t, 6)
    t = time.perf_counter()
    labels = sorted(recorder.events)
    ensure(len(labels) == 498, "different number of boards")
    chosen, unchanged = {}, {}
    for key in labels:
        ev, options = recorder.events[key], recorder.options[key]
        chosen[key] = encode(ev, options, True)
        unchanged[key] = encode(ev, options, False)
    modules = render(args.source, chosen)
    timings["encode_both_variants_and_render_wall_s"] = round(time.perf_counter()-t, 6)
    print("Checking every pivot, descent and witness set in lockstep", file=sys.stderr)
    t = time.perf_counter()
    counts, freq, digest, per_case = compact_check.verify(
        args.source, modules, records, PAIR_TABLE, ACTION_TABLE, recorder.options)
    timings["parallel_replay_wall_s"] = round(time.perf_counter()-t, 6)
    ensure(counts["pivot"] == original["pivots"] and
           counts["child"] == original["descents"], "tree counts")
    detail = []
    for key in labels:
        c = per_case[key]
        old = records[key].code
        ensure(unchanged[key].bit_length() == c["original_label_bits"], "positional size")
        detail.append({
            "id": key[4:], "pivots": c["pivot"], "descents": c["child"],
            "rejections": c["reject"], "replacements": c["replacements"],
            "original_bits": old.bit_length(), "unchanged_label_bits": unchanged[key].bit_length(),
            "optimized_bits": chosen[key].bit_length(),
            "optimized_hex_sha256": hashlib.sha256(format(chosen[key], "x").encode()).hexdigest(),
        })
    print("Checking a slot-price bound over the nine central labels", file=sys.stderr)
    t = time.perf_counter()
    witnesses = witness_stats(recorder, freq)
    incidence = compact_bound.summarize(freq)
    bound = compact_bound.bound(incidence, witnesses["singleton_by_label"],
                                counts["pivot"], counts["child"], len(labels))
    ensure(bound["minimum_bits"] == counts["bits"], "optimality bound mismatch")
    timings["statistics_and_bound_wall_s"] = round(time.perf_counter()-t, 6)
    negative = test_corruptions(records, chosen, labels[0], recorder.options[labels[0]])
    if args.compare_with:
        for name, data in modules.items():
            ensure(data == (args.compare_with/name).read_bytes().replace(b"\r\n", b"\n"),
                   f"different compact file {name}")
    if args.out:
        save_new(args.out, modules)
    if args.unchanged_out:
        save_new(args.unchanged_out, render(args.source, unchanged))
    timings["total_before_reporting_wall_s"] = round(time.perf_counter()-begin, 6)
    timings["python_cpu_s"] = round(time.process_time()-cpu, 6)
    report = {
        "started_utc": started,
        "system": {"python": platform.python_version(), "os": platform.platform(),
                   "architecture": platform.machine(), "threads": 1},
        "timing": timings, "original_56_digest_lf": metadata["sha256_sorted_concatenation_lf"],
        "pair_table": hex(PAIR_TABLE), "action_table": hex(ACTION_TABLE),
        "pair_table_bits": PAIR_TABLE.bit_length(), "action_table_bits": ACTION_TABLE.bit_length(),
        "module_digest_lf": digest, "new_case_source_lf_bytes": sum(map(len, modules.values())),
        "original_case_source_lf_bytes": metadata["source_bytes_lf"]["cases"],
        "records": len(labels), "pivots": counts["pivot"], "descents": counts["child"],
        "rejections": counts["reject"], "original_bits": original["bits"],
        "unchanged_label_bits": counts["original_label_bits"], "optimized_bits": counts["bits"],
        "aligned_optimized_bytes": sum((v.bit_length()+7)//8 for v in chosen.values()),
        "aligned_original_bytes": original["byte_aligned"],
        "logical_saving_percent": round(100*(1-counts["bits"]/original["bits"]), 8),
        "all_rows_shorter": all(row["optimized_bits"] < row["original_bits"] for row in detail),
        "parallel_replay": counts, "witnesses": witnesses,
        "bound": bound, "negative": negative,
    }
    if args.report_dir:
        write_reports(args.report_dir, report, incidence, detail)
    print(json.dumps({k: report[k] for k in
                      ("records", "original_bits", "unchanged_label_bits", "optimized_bits",
                       "logical_saving_percent", "module_digest_lf", "timing")}, indent=2))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, default=SOURCE, help="archived Lean proof directory")
    p.add_argument("--out", type=Path, help="new directory for 48 optimized case files")
    p.add_argument("--unchanged-out", type=Path, help="new directory using the old witness labels")
    p.add_argument("--report-dir", type=Path, help="write three new compact report files")
    p.add_argument("--compare-with", type=Path, help="compare to previously emitted compact files")
    p.add_argument("--show-tables", action="store_true", help="print the two constants and exit")
    args = p.parse_args()
    if args.show_tables:
        print(f"pair_table={PAIR_TABLE:#x}\naction_table={ACTION_TABLE:#x}")
        return
    for output in (args.out, args.unchanged_out):
        if output and output.exists():
            p.error(f"refusing to overwrite {output}")
    if args.out and args.unchanged_out and args.out.resolve() == args.unchanged_out.resolve():
        p.error("choose distinct output directories")
    if args.report_dir and any((args.report_dir/name).exists() for name in
                               ("compact.json", "compact-cases.csv", "compact-coverage.csv")):
        p.error("report file already exists")
    execute(args)


if __name__ == "__main__":
    main()
