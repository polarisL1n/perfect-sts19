"""Independent, untrusted semantic replay of the generated certificate corpus.

This program never calls a search heuristic and never imports the front end.
It reads the numeral fields and the proof wiring in the fixed source layout.
It does not parse arbitrary Lean syntax or verify any Lean proof term.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import itertools
import json
from pathlib import Path
import re

SOURCE = (Path(__file__).resolve().parents[1] / "Conjectures" /
          "SteinerFourFiveTwentyOne" / "FirstCycleTypeSeven")
POINTS = range(1, 20)
OUT = range(1, 17)
PERMS = tuple(itertools.permutations((17, 18, 19)))
PAIR = r"\(0x([a-f0-9]+), 0x([a-f0-9]+)\)"
BOARD = re.compile(
    r"def board(\d{3}) : Nat × Nat := " + PAIR +
    r"\s+set_option maxRecDepth \d+ in\s+set_option maxHeartbeats \d+ in\s+"
    r"theorem dead\1 : Dead board\1 :=\s+certified 0x([a-f0-9]+) \(by decide \+kernel\)")
PART = re.compile(
    r"def node(\d{3}) : Nat × Nat := " + PAIR +
    r"\s+def sub\1 : List \(Nat × Nat\) :=\s+\[([^\]]*)\]"
    r"\s+set_option maxRecDepth \d+ in\s+set_option maxHeartbeats \d+ in\s+"
    r"theorem descend\1 \(h : Reduced sub\1\) : PartialDead node\1 :=\s+"
    r"reduced_check sub\1 h 0x([a-f0-9]+) \(by decide \+kernel\)")
WIRE = re.compile(r"theorem up(\d{3}) : PartialDead node\1 :=\s+descend\1 "
                  r"\(by\s+exact (.*?)reduced_nil(\)+)", re.S)
LINK = re.compile(r"reduced_cons (up\d{3}|dead\d{3}\.weaken) \(\s*")
State = tuple[int, int]


def ensure(condition: bool, why: str) -> None:
    if not condition:
        raise ValueError(why)


@dataclass
class Record:
    state: State
    code: int
    targets: tuple[State, ...] = ()
    links: tuple[str, ...] = ()


def read_modules(path: Path) -> tuple[dict[str, Record], str, dict]:
    seen: dict[str, Record] = {}
    digest = hashlib.sha256()
    size = Counter()
    cat = ""
    names = ([f"Cases{i:02d}.lean" for i in range(48)] +
             [f"Front{i:02d}.lean" for i in range(7)] + ["Catalogue.lean"])
    for name in sorted(names):
        raw = (path/name).read_bytes().replace(b"\r\n", b"\n")
        digest.update(raw)
        text = raw.decode("utf-8")
        if name == "Catalogue.lean":
            cat = text
            size["catalogue"] += len(raw)
            continue
        is_case = name.startswith("Cases")
        size["cases" if is_case else "front"] += len(raw)
        pattern = BOARD if is_case else PART
        matches = list(pattern.finditer(text))
        ensure(matches and len(matches) == text.count("(by decide +kernel)"),
               f"malformed declaration in {name}")
        for m in matches:
            rid = ("dead" if is_case else "up") + m[1]
            ensure(rid not in seen, f"duplicate {rid}")
            targets = []
            if not is_case:
                for item in re.split(r",\s+(?=\()", m[4]) if m[4] else []:
                    hit = re.fullmatch(PAIR, item)
                    ensure(hit is not None, f"bad list entry {rid}")
                    targets.append((int(hit[1], 16), int(hit[2], 16)))
            seen[rid] = Record((int(m[2], 16), int(m[3], 16)),
                               int(m[4 if is_case else 5], 16), tuple(targets))
    expected = ({f"dead{i:03d}" for i in range(498)} |
                {f"up{i:03d}" for i in range(117)})
    ensure(set(seen) == expected, "wrong set of declarations")
    ensure(len({v.state for v in seen.values()}) == len(seen), "duplicate start state")
    wired = set()
    for m in WIRE.finditer(cat):
        rid = "up" + m[1]
        ensure(rid in seen and rid not in wired, "duplicate or missing partial proof")
        wired.add(rid)
        ensure(LINK.sub("", m[2]) == "", f"bad references in {rid}")
        refs = tuple(key.removesuffix(".weaken") for key in LINK.findall(m[2]))
        ensure(len(m[3]) == len(refs)+1, f"unbalanced chain {rid}")
        ensure(all(key in seen and (key.startswith("dead") or key < rid)
                   for key in refs), f"forward or unknown reference {rid}")
        ensure(tuple(seen[k].state for k in refs) == seen[rid].targets,
               f"reference mismatch {rid}")
        seen[rid].links = refs
    ensure(wired == {key for key in seen if key.startswith("up")}, "missing wire")
    match = re.search(r"initRows 16 = node(\d{3}) := by decide \+kernel\s+"
                      r"exact eliminate \(h.symm ▸ up\1\) hc", cat)
    ensure(match is not None, "missing root declaration")
    return seen, "up" + match[1], {
        "source_bytes_lf": dict(size),
        "sha256_sorted_concatenation_lf": digest.hexdigest(),
    }


class Bits:
    """The most significant set bit is an end marker, not data."""
    def __init__(self, n: int) -> None:
        ensure(n > 0, "absent end marker")
        self.end = n.bit_length()-1
        self.pos = 0
        self.data = n.to_bytes((self.end+8)//8, "little") + b"\0\0"

    def take(self, width: int) -> int:
        j, shift = divmod(self.pos, 8)
        self.pos += width
        if self.pos > self.end:
            raise ValueError("read past end marker")
        return ((self.data[j] | self.data[j+1] << 8 |
                 self.data[j+2] << 16) >> shift) & ((1 << width)-1)

    def done(self) -> None:
        ensure(self.pos == self.end, "unconsumed data")


class Replay:
    def __init__(self, records: dict[str, Record]) -> None:
        self.rows = [[0]*20 for _ in range(20)]
        self.assign(17, 18, 19, True)
        for p in OUT:
            self.assign(17 if p%2 else 18, p, p % 16 + 1, True)
        self.data = records
        self.visited = set()
        self.totals = {"front": Counter(), "cases": Counter()}
        self.degree = {"front": Counter(), "cases": Counter()}
        self.arity = {"front": Counter(), "cases": Counter()}
        self.depth = Counter()
        self.counts = {}
        self.sample = {}

    def assign(self, a: int, b: int, c: int, insert: bool) -> None:
        rows = self.rows
        if insert:
            if rows[a][b] or rows[b][c] or rows[c][a] or a == b or b == c or a == c:
                raise ValueError("conflicting triple")
            rows[a][b] = rows[b][a] = c
            rows[b][c] = rows[c][b] = a
            rows[c][a] = rows[a][c] = b
        else:
            rows[a][b] = rows[b][a] = 0
            rows[b][c] = rows[c][b] = 0
            rows[c][a] = rows[a][c] = 0

    def snapshot(self) -> State:
        t = mask = 0
        for a in POINTS:
            for b in POINTS:
                index = 20*a+b
                value = self.rows[a][b]
                if value or a == b:
                    mask += 1 << index
                t += value << (5*index)
        return t, mask

    def cycle(self, a: int, b: int, c: int, tag: int) -> int:
        """Directly construct a simple alternating polygon, with distinct vertices."""
        orientation, raw = divmod(tag, 19)
        d = raw + 1
        if orientation == 0:
            x, start, goal = a, b, c
        elif orientation == 1:
            x, start, goal = b, a, c
        elif orientation == 2:
            x, start, goal = c, a, b
        else:
            raise ValueError("unused cycle code")
        if d in (a, b, c):
            raise ValueError("invalid second colour")
        p = start
        used = (1 << x) | (1 << d) | (1 << p)
        for step in range(1, 8):
            p = self.rows[d if step % 2 else x][p]
            if not p or used & (1 << p):
                raise ValueError("missing or repeated cycle vertex")
            if p == goal:
                if step not in (3, 5, 7):
                    raise ValueError("wrong cycle length")
                return step+1
            used |= 1 << p
        raise ValueError("cycle does not close")

    def compare(self, data: Bits) -> None:
        order, r, i, w = data.take(3), data.take(4)+1, data.take(4), data.take(4)+1
        ensure(order < 6, "unused order code")
        x, y, z = PERMS[order]
        row = self.rows[19]
        ensure(w < row[i+1], "no lexicographic improvement")
        want = row[1:i+1] + [w]
        ensure(min(want) > 0, "unknown tie value")
        seq = [r]
        while len(seq) < max(max(want), i+1):
            nxt = self.rows[x if len(seq)%2 else y][seq[-1]]
            ensure(nxt in OUT, "undefined walk")
            seq.append(nxt)
        for j, old in enumerate(want):
            ensure(self.rows[z][seq[j]] == seq[old-1], "invalid tie or witness")

    def scan(self, stage: str, label: str, data: Bits, x: int, y: int, next_node) -> None:
        rows = self.rows
        if x == y or rows[x][y]:
            raise ValueError("selected an occupied pair")
        cnt = self.totals[stage]
        cnt["pivots"] += 1
        children = options = 0
        for c in OUT:
            if c == x or c == y or rows[x][c] or rows[y][c]:
                continue
            options += 1
            if data.take(1):
                if "cycle" not in self.sample:
                    self.sample["cycle"] = (label, data.pos, 6, x-1)
                size = self.cycle(x, y, c, data.take(6))
                cnt[f"cycle{size}"] += 1
            else:
                children += 1
                self.assign(x, y, c, True)
                next_node()
                self.assign(x, y, c, False)
        ensure(options < 16, "sweep fuel")
        self.degree[stage][children] += 1
        self.arity[stage][options] += 1
        cnt["descents"] += children
        cnt["candidates"] += options

    def visit(self, label: str, added: int) -> None:
        ensure(label not in self.visited, "repeated subproof")
        self.visited.add(label)
        rec = self.data[label]
        ensure(self.snapshot() == rec.state, "literal start state mismatch")
        data = Bits(rec.code)
        is_case = label.startswith("dead")
        stage = "cases" if is_case else "front"
        count = self.totals[stage]
        before = count.copy()
        count["records"] += 1
        count["bits"] += rec.code.bit_length()
        count["byte_aligned"] += (rec.code.bit_length()+7)//8
        count["hex_chars"] += (rec.code.bit_length()+3)//4
        if is_case:
            ensure(added == 8 and all(self.rows[x][y] for x in OUT for y in (17, 18, 19)),
                   "missing border")
            self.sample.setdefault("pivot", (label, 0, 8, 0))
            self.sample.setdefault("trailing", (label, rec.code.bit_length(), 1, 1))
            def case(level: int) -> None:
                if level > 34:
                    raise ValueError("case fuel")
                self.depth["cases"] = max(self.depth["cases"], level)
                x, y = data.take(4)+1, data.take(4)+1
                self.scan("cases", label, data, x, y, lambda: case(level+1))

            case(1)
            self.counts[label] = count - before
        else:
            seen_pool = set()

            def front(level: int, known: int) -> None:
                ensure(level <= 10, "front fuel")
                self.depth["front_per_record"] = max(self.depth["front_per_record"], level)
                self.depth["known_pairs"] = max(self.depth["known_pairs"], known)
                kind = data.take(2)
                if kind == 0:
                    self.sample.setdefault("earlier", (label, data.pos+11, 4, 15))
                    self.compare(data)
                    count["earlier"] += 1
                elif kind == 1:
                    self.sample.setdefault("reference", (label, data.pos, 10, 1023))
                    idx = data.take(10)
                    ensure(idx < len(rec.links) and idx not in seen_pool, "bad pool index")
                    ensure(rec.targets[idx] == self.snapshot(), "bad target state")
                    seen_pool.add(idx)
                    count["references"] += 1
                    self.visit(rec.links[idx], known)
                else:
                    ensure(kind == 2, "unused front tag")
                    x = data.take(4)+1
                    self.scan("front", label, data, 19, x,
                              lambda: front(level+1, known+1))

            front(1, added)
            ensure(len(seen_pool) == len(rec.links), "orphaned pool entry")
        data.done()

    def run(self, root: str) -> dict:
        self.visit(root, 0)
        ensure(set(self.data) == self.visited, "unused records")
        for stage, cnt in self.totals.items():
            cycles = cnt["cycle4"] + cnt["cycle6"] + cnt["cycle8"]
            ensure(cnt["candidates"] == cnt["descents"] + cycles, "edge accounting")
            used = cnt["records"] + cnt["descents"] + 7*cycles
            if stage == "front":
                used += 6*cnt["pivots"] + 17*cnt["earlier"] + 12*cnt["references"]
            else:
                used += 8*cnt["pivots"]
            ensure(used == cnt["bits"], "bit accounting")
            cnt["empty_domain"] = self.arity[stage][0]
            cnt["all_blocked_nonempty"] = self.degree[stage][0]-self.arity[stage][0]
        return {"stages": self.totals, "child_histogram": self.degree,
                "candidate_histogram": self.arity, "maxima": self.depth}

    def negative_tests(self, root: str) -> dict:
        """Reject single-field corruptions before any Lean process is invoked."""
        result = {}
        for kind, (name, offset, width, bad) in self.sample.items():
            code = self.data[name].code
            mask = ((1 << width)-1) << offset
            edited = (code & ~mask) | (bad << offset)
            ensure(code != edited, "unchanged corruption")
            self.data[name].code = edited
            try:
                Replay(self.data).run(root)
            except ValueError as e:
                result[kind] = dict(label=name, bit_offset=offset, reason=str(e))
            finally:
                self.data[name].code = code
            ensure(kind in result, "mutation accepted")
        ensure(set(result) == {"earlier", "reference", "cycle", "pivot", "trailing"},
               "missing mutation")
        return result


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, default=SOURCE)
    p.add_argument("--negative-tests", action="store_true")
    opt = p.parse_args()
    records, root, info = read_modules(opt.source)
    replay = Replay(records)
    info.update(replay.run(root))
    if opt.negative_tests:
        info["negative"] = replay.negative_tests(root)
    print(json.dumps(info, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
