# Reproducing the results

Use a clean checkout, a short path on Windows, Python 3.11 or newer and the [pinned Lean release](lean-toolchain). Run commands from the repository root. Give each invocation a fresh output directory. The small integrity checks below do not start a prover. The kernel builds and optional experiments can be expensive.

## 1. Inspect the snapshot offline

```sh
python -B scripts/check_release.py
python -B scripts/source_audit.py
python -B scripts/measurements.py
python -B generator/check_tables.py
python -B scripts/trace.py --case 3
```

The [manifest](SHA256SUMS) records SHA-256 hashes of the distributed files with LF text endings. The manifest itself is excluded. Verify it from a clean checkout. The first command also compares source digests to the build logs and checks the order and content of the stored axiom reports. For the trace, start with the two endpoint matchings in the certificate. The first rejected candidate would close a six-cycle. The generated records are inputs to the kernel proof, so a reader need not trust the C writer or Python replay.

## 2. Run the kernel

Install Git, Lean 4.36.0 and Lake on PATH. The first command fetches the nine revisions in [lake-manifest.json](lake-manifest.json), obtains Mathlib dependencies, checks the complete primary library and records the 54 axiom reports. No mutable dependency update is required.

```sh
python -B scripts/reproduce.py --out tmp/full --jobs 2 --data
python -B scripts/run_first.py --out tmp/first
python -B scripts/run_first.py --sharp --out tmp/spectrum
```

To reduce work, omit `--data` and pass `--main-only` for the public exclusion only. The two local results use the installed dependencies, with their own clean object directories. The first local build checks 21 modules, including the common six-module seed theory. The second checks 32, including the first 21. It also establishes simultaneous attainment with a common allowed third point at every even exterior size from 20.

[Primary timing](benchmarks/final/summary.json) was 1,192 seconds of wall time with two workers after setup on the reference computer. The largest sampled total resident set was about 2.38 GiB. [First-block](benchmarks/first/summary.json) and [spectrum](benchmarks/spectrum-build/summary.json) timings with one worker were 446 and 867 seconds. Times exclude the optional coding supplements and depend on hardware and load.

The two main theorems use only `propext`, `Classical.choice` and `Quot.sound`. Compare [the reports](benchmarks/final/audit.txt) to [the public interface](PerfectSTS19/Main.lean). For an independent source comparison, `python -B scripts/source_audit.py --git-base PATH` takes a separate Git checkout containing the original Goldbach commit. Its 60 historical files are included here.

## 3. Regenerate the search and the alternative encodings

The first command needs a C11 compiler with GCC or Clang bit builtins. It reconstructs the 56 search modules and compares them to the stored sources. The second command uses an independent Python replay with negative controls.

```sh
python -B generator/rebuild.py --cc clang --out tmp/regenerated
python -B generator/replay.py --negative-tests
python -B generator/compact.py --out tmp/seven --report-dir tmp/seven-data
python -B generator/eight.py --out tmp/eight --report-dir tmp/eight-data
python -B generator/compact_check.py --cases tmp/seven
python -B generator/compact_check.py --eight --cases tmp/eight
```

After step 2, run the following to check all three single-file refutations independently. Adding `--emit-only` writes the source without running Lean. The first two source digests are in [the rotated experiment](benchmarks/compare/rotated/environment.json) and the third is in [the paired experiment](benchmarks/compare/headtohead/environment.json). Importing different versions together is inappropriate because the declarations use the same names.

```sh
python -B scripts/compare.py --out tmp/selected-proof --variant selected
python -B scripts/compare.py --out tmp/seven-proof --variant compact=tmp/seven
python -B scripts/compare.py --extended --out tmp/eight-proof --variant eight=tmp/eight
```

Five reader configurations accepted each public proof export. See the [replay records](benchmarks/replays/) and the paper for the shared implementations. Con-leche gave no verdict on the main export, and its [spectrum attempt](benchmarks/spectrum-build/export/con-leche.log) ran out of memory. Separate proof readers require external installations and are optional.

## 4. Local enumeration and numerical checks

```sh
python -B generator/first.py --compare benchmarks/first-block.json
python -B generator/spectrum.py
python -B generator/spectrum.py --small
python -B scripts/audit_frontier.py --exhaustive --cross-check
python -B scripts/series.py
python -B scripts/symmetry_check.py
python -B scripts/orbits.py
python -B generator/compact_bound.py
python -B generator/eight_bound.py
python -B generator/short_bound.py
python -B generator/coverage.py
python -B generator/rank_bound.py --matrix benchmarks/ranked/matrix.json
python -B generator/rank_lp.py
```

The orbit check uses the recorded fixed-point counts. [orbits.c](generator/orbits.c) gives the census program. The arithmetic checks do not constitute a Lean proof of the asymptotic arguments or of the entire maximum-coverage calculation.

## 5. Optional Lean supplements

After installing the packages in step 2, run the price calculation with one worker. Allow several hours and several GiB. The 164 participating modules, including the original literal inputs, are already present. The [source inventory](benchmarks/counts/sources.json) specifies them precisely. The [correspondence record](benchmarks/counts/closure/correspondence.json) covers all 1,494 integer arguments of the 498 records.

```sh
python -B scripts/verify.py --target Counted.Closed --jobs 1 --check PriceAudit.lean --out tmp/prices
```

The **separate coverage experiment** is supplied for further verification. It has 168 Counted modules, 105 shared with the price proof. At preprint submission the matrix computation was incomplete. The numerical certificates and the manuscript argument do not require this experiment. Neither the exclusion nor the price theorem imports its final target.

```sh
python -B scripts/verify.py --target Counted.RankFinal --jobs 1 --check RankAudit.lean --out tmp/ranks
```

## 6. Typeset the paper

Use a TeX Live installation containing pdfLaTeX and BibTeX. Run `python -B paper/build.py --figures --strict`. See [the manuscript guide](paper/README.md) for packages and the direct TeX commands. The PDF may differ at the byte level with another TeX or font version.
