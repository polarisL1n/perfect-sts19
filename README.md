# Perfect Steiner triple systems of order 19

[Hexagon preprint](https://hexagonmath.org/2612.13171v1) · [PDF](https://hexagonmath.org/pdf/2612.13171v1) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.13171v1) · [Main theorem](PerfectSTS19/Main.lean) · [Definitions](PerfectSTS19/Perfect.lean) · [Reproduction guide](REPRODUCE.md)

**Weilin Qi** · [ORCID 0009-0009-6580-5938](https://orcid.org/0009-0009-6580-5938) · [hexagon:2612.13171v1](https://hexagonmath.org/2612.13171v1) · 31 December 2026

For any two points of a Steiner triple system, remove the block through them. Each of the two points determines a matching on the points left over. A system is *perfect* when the union of those matchings is a single Hamiltonian cycle for every pair. No such system exists on 19 points.

[Kaski reported the computational exclusion in 2005](https://mathe2.uni-bayreuth.de/ALCOMA05/kaski_alcoma.pdf). This companion to *Local configurations and a Lean proof of nonexistence for perfect Steiner triple systems of order 19* gives a Lean 4 proof starting with ordinary blocks. It also studies which third points are locally possible and how to encode rejection witnesses in a finite search.

Use [v1.0.0](https://github.com/polarisL1n/perfect-sts19/tree/v1.0.0) for the modular proof snapshot corresponding to the preprint. The [local paper build](paper/perfect-sts19.pdf) and [TeX sources](paper/) are included. The [Hexagon source browser](https://hexagonmath.org/src/2612.13171v1/files) also provides three self-contained refutations. Its `anc/guide.py` assembles each one from two text files. The checkout here is already organized as Lean modules.

## Check the proof

With Python 3.11+, Git, Lake and Lean 4.36.0 on your path, run these commands in a fresh checkout.

```sh
python -B scripts/check_release.py
python -B scripts/reproduce.py --main-only --out tmp/main --jobs 2
```

The first command checks the files and recorded results offline. The second fetches pinned dependencies, builds the 69-module proof from source and checks the axiom reports. Omit `--main-only` for the 85-module library. Give each run a new output directory. Use `--jobs 1` to reduce peak memory. The proof does not use the generator, a classification database or a Steiner four-design hypothesis.

```lean
import PerfectSTS19.Main

#check no_perfect_steiner_triple_system_of_card_19
-- (V : Type u) → Nat.card V = 19 → ¬ ∃ S : SteinerTripleSystem V, S.Perfect

#print axioms no_perfect_steiner_triple_system_19
-- [propext, Classical.choice, Quot.sound]
```

## Results and evidence

| Question | Where to look | Scope |
|---|---|---|
| How are blocks related to the internal representation? | [Equivalence](PerfectSTS19/Equivalence.lean) and [Internal](PerfectSTS19/Internal.lean) | Both directions of the representation theorem are proved without the final contradiction. |
| How many choices can an uncovered pair have? | [Branching](First/Branching.lean) and [exact ranges](Sharp/Result.lean) | At order 19 there are five to nine possible third points at the first exterior step. For every even exterior size from 12 all twelve local types occur. A single seed realizes all twelve from 18. |
| How many initial configurations survive? | [Enumeration](paper/enumeration.tex) and [integer checks](scripts/audit_frontier.py) | After fixing two alternating matchings there are 43,576 labelled third matchings and 498 classes up to relabelling and colour permutation. The enumeration and asymptotic estimates are ordinary mathematical arguments. |
| How short can the case streams be? | [Price theorems](Counted/Closed.lean) and [input comparison](benchmarks/counts/closure/correspondence.json) | For the archived trees in the stated coding model, Lean checks the optimum of 17,370,718 bits, down from 21,080,120. The length bound makes no claim about faster kernel checking. |
| Why does one greedy order work at every cardinality? | [Proof](paper/coverage.tex), [matrix](benchmarks/ranked/matrix.json) and [rational checks](generator/rank_lp.py) | The manuscript and numerical checks support this additional result. The full Lean matrix run was incomplete at submission. Neither the exclusion nor the price theorem uses it. |

The [guide](REPRODUCE.md) separates proof checking, regeneration of the search, compression experiments and typesetting. The [paper sources](paper/) include the bibliography and figure generator. All generated Lean data needed by the modular verification are checked in.

## Provenance

The author's [earlier Goldbach Proofs submission](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/a6197383764eb2246f2756d5c4d0f464b9fc71ec) as `polarisL1n` already contained a contradiction for normalized internal tables. Its 60 modules are retained under [Conjectures](Conjectures/SteinerFourFiveTwentyOne/FirstCycleTypeSeven/). The project makes no priority claim for the mathematical exclusion or a first formalization.

The author supplied the earlier work and identified the standalone problem. GPT-6 through Codex and four delegated agents carried out the formalization, computations, literature searches and drafting. Two Gemini Neon XHigh reviews through agy addressed first-block statements and symmetry estimates. At submission no human had checked and understood any part of the contribution. See [the full disclosure](paper/discussion.tex). The preprint has not undergone external peer review.

The preprint and its accompanying proof materials are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The historical Goldbach modules retain their [Apache 2.0 license](LICENSE) and [notices](NOTICE).
