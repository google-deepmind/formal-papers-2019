# Formalization of *Cycles of many lengths in digraphs with Meyniel-like condition* (`arXiv:1911.05998`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Samvel Kh. Darbinyan's paper *Cycles of many lengths in digraphs with Meyniel-like condition* (`arXiv:1911.05998`, `main.tex`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

All compiled theorems, propositions, lemmas, claims, and corollaries in the paper are formalized on canonical shared digraph, cycle/path, strong-component, and Meyniel-condition carriers. One minor statement discrepancy in Claim 6(ii) (`main.tex`, line 700) is formally disproved literally, witnessed to be non-vacuous modulo `¬ ∃ C_3` on a `5`-vertex digraph, and repaired with its intended non-wraparound bound so that all downstream results (`tournament_N_contradiction`, Theorem D Statements I–IV, Thomassen's Theorem C, and the minimum-degree Corollary) go through in full (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Cycles of many lengths in digraphs with Meyniel-like condition*
- **Author(s)**: Samvel Kh. Darbinyan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1911.05998 (`arXiv:1911.05998v1`); "Cycles of any length in digraphs with large semi-degrees", Academy Nauk Armyan SSR, Doklady 75(4) (1982) 147-152
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

- **Theorems A, B, and Lemmas 1–3 (`Preliminaries.lean`)**:
  - `Papers.arxiv_1911_05998.ghouilaHouri_hamiltonCycle` (Theorem A)
  - `Papers.arxiv_1911_05998.meyniel_hamiltonCycle` (Theorem B) and `Papers.arxiv_1911_05998.meyniel_hamiltonPath` (Corollary)
  - `Papers.arxiv_1911_05998.cycle_insertion_lemma1` (Lemma 1), `Papers.arxiv_1911_05998.path_insertion_lemma2` (Lemma 2), `Papers.arxiv_1911_05998.longestPath_attachment` (Lemma 3)
- **Case 1, Case 2 Decomposition, and Claims 1–2 (`Structure.lean`, `ClaimOne.lean`, `ClaimTwo.lean`, `StructuralParts.lean`)**:
  - `Papers.arxiv_1911_05998.theoremD_case1`, `Papers.arxiv_1911_05998.theoremD_case1_cycles`
  - `Papers.arxiv_1911_05998.theoremD_claim1`, `Papers.arxiv_1911_05998.theoremD_claim2`, `Papers.arxiv_1911_05998.exists_attachmentDecomp_case2`
  - `Papers.arxiv_1911_05998.theoremD_part1` (Statement I), `Papers.arxiv_1911_05998.theoremD_part2` / `theoremD_part2_exists` (Statement II), `Papers.arxiv_1911_05998.theoremD_part3` / `theoremD_part3_of_isKStronglyConnected` (Statement III)
- **Unit-Interval Analysis, Periodicity, and Claim 6 (`UnitIntervalClaims.lean`, `CycleLengths.lean`, `Periodicity.lean`, `ClaimSix.lean`)**:
  - `Papers.arxiv_1911_05998.proposition1`, `Papers.arxiv_1911_05998.theoremD_claim3`, `Papers.arxiv_1911_05998.theoremD_claim4`
  - `Papers.arxiv_1911_05998.theoremD_part4_of_two_le_card_B`, `Papers.arxiv_1911_05998.unit_interval_eq18`, `unit_interval_eq19`, `unit_interval_eq20`, `Papers.arxiv_1911_05998.theoremD_part4_of_n_eq_one`
  - `Papers.arxiv_1911_05998.missing_cycle_length_eq23`, `Papers.arxiv_1911_05998.theoremD_claim5`, `Papers.arxiv_1911_05998.exists_isDirectedCycle_of_interval`, `Papers.arxiv_1911_05998.periodicity_of_max_first_half`, `Papers.arxiv_1911_05998.nonadj_pair_case_of_unitInterval`
  - `Papers.arxiv_1911_05998.theoremD_claim6_part1`, `Papers.arxiv_1911_05998.theoremD_claim6_part2_literal_false`, `Papers.arxiv_1911_05998.theoremD_claim6_literal_false_nonvacuous`, `Papers.arxiv_1911_05998.theoremD_claim6_part2`, `Papers.arxiv_1911_05998.tournament_N_contradiction`
- **Top-Level Theorems & Non-Vacuity Witnesses (`Main.lean`)**:
  - `Papers.arxiv_1911_05998.theoremD_part4` (Statement IV), `Papers.arxiv_1911_05998.theoremD`, `Papers.arxiv_1911_05998.theoremD_exists_decomposition` (Theorem D, Statements I–IV)
  - `Papers.arxiv_1911_05998.corollary_minTotalDegree` (Minimum-degree Corollary, parts (i)–(ii))
  - `Papers.arxiv_1911_05998.thomassen_theoremC` (Thomassen's Theorem C)
  - `Papers.arxiv_1911_05998.theoremD_case1_nonvacuous`, `Papers.arxiv_1911_05998.theoremD_bipartite_nonvacuous`, `Papers.arxiv_1911_05998.theoremD_case2_cycles_nonvacuous`

## Module Map

| Module | Summary |
|---|---|
| `Papers/arxiv_1911_05998/Notation.lean` | Pancyclicity, `k`-strong connectivity, transitive tournaments, `twoCliqueJoinApex`, `completeBipartiteDigraph`, cyclic subpaths |
| `Papers/arxiv_1911_05998/Preliminaries.lean` | Theorems A & B + Corollary, Lemmas 1–3 |
| `Papers/arxiv_1911_05998/CycleCalculus.lean` | Cyclic distance arithmetic and directed cycle/path surgery |
| `Papers/arxiv_1911_05998/Structure.lean` | SCC anti-ordering on `D⟨V \ V(C)⟩`, Case 1, and `IsAttachmentDecomp` |
| `Papers/arxiv_1911_05998/ClaimOne.lean` | Component paths and Claim 1 |
| `Papers/arxiv_1911_05998/ClaimTwo.lean` | Converse duality, Claim 2, and Case 2 `IsAttachmentDecomp` construction |
| `Papers/arxiv_1911_05998/StructuralParts.lean` | Uniform path cuts and Theorem D Statements I–III |
| `Papers/arxiv_1911_05998/UnitIntervalClaims.lean` | Single-vertex cuts, Proposition 1, Claim 3, and Claim 4 |
| `Papers/arxiv_1911_05998/CycleLengths.lean` | Large attachment intervals, unit-interval `(18)–(20)`, and `n = 1` |
| `Papers/arxiv_1911_05998/Periodicity.lean` | `(23)`, Claim 5, intervals `I_l`, `(24)–(27)`, reversal duality, and non-adjacent `y_i, y_j` bipartite characterization |
| `Papers/arxiv_1911_05998/ClaimSix.lean` | Claim 6(i)–(ii), Claim 6(ii) wraparound discrepancy disproof & `Fin 5` non-vacuity witness, bounded Claim 6(ii), and tournament-`N` contradiction |
| `Papers/arxiv_1911_05998/Main.lean` | Top-level paper entry point: Statement IV, combined Theorem D, Corollary, Theorem C, and `5`-vertex non-vacuity/sharpness witnesses |

*Note*: Problems 3 and 4 in the "Note added in proof" (`main.tex`, lines 747–752) are open research questions with no theorem statements or proofs in the paper and are outside the scope of proven declarations.

## Formalization Notes

All findings below refer exclusively to the compiled source `main.tex` (`arXiv:1911.05998`). Every disproof and repaired statement is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

### 1. Claim 6(ii): Missing Non-Wraparound Bound on `l` (`main.tex`, line 700)

- **Source statement** (`main.tex`, lines 700–701, under subscript-modulo-`n` convention from lines 612–613 and 734):
  > **Claim 6(ii).** *For every integer $l \ge 1$, $y_n y_{lq} \in E(D)$ and $y_n y_{lq}^+ \in E(D)$.*
- **Formalization note**:
  Since the subscripts of $y_i$ are taken modulo $n$ ($y_n = y_0$ under `0`-based indexing `Fin n`), whenever $n \mid l q$ (in particular at $l = n$), $y_{lq} = y_n$, so $y_n y_{lq} \in E(D)$ asserts a self-loop $y_n y_n \in E(D)$, contradicting the standing hypothesis that $D$ is loopless (`main.tex`, lines 63 and 143). In the proof of Claim 6(ii) (`main.tex`, lines 717–731), the author assumes $y_{lq} \in C_m[y_{(l-1)q}^+, y_n^-]$ or $y_{lq} \in C_m[y_n^+, y_{(l-1)q}^-]$, which implicitly requires $y_{sq} \neq y_n$ for $1 \le s \le l$; moreover, in line 735, the downstream contradiction applies Claim 6(ii) only up to $l_0 - 1$, where $l_0 \ge 2$ is the smallest integer with $y_{l_0 q} = y_n$.
- **Disproof & Non-Vacuity Witness (`Papers/arxiv_1911_05998/ClaimSix.lean`)**:
  - **Literal disproof**: `Papers.arxiv_1911_05998.theoremD_claim6_part2_literal_false` proves literally under `D.IsLoopless`, `2 ≤ n`, and `1 ≤ q < n` that `∀ l ≥ 1, D.Adj (y 0) (y ((l * q) % n)) ∧ D.Adj (y 0) (y_succ ((l * q) % n))` is false (evaluated at `l = n`).
  - **Non-vacuity witness**: `Papers.arxiv_1911_05998.claim6CounterexampleDigraph` constructs an explicit `5`-vertex loopless strongly connected non-Hamiltonian `M_0`-digraph (`0 = x`, `C = [1, 2, 3, 4]`, symmetric pairs `0 ↔ 1`, `0 ↔ 3`, `2 ↔ 4`) and `Papers.arxiv_1911_05998.theoremD_claim6_literal_false_nonvacuous` proves that it satisfies every standing Theorem D and Claim 6 hypothesis except `¬ ∃ C_3` (with `n = 2`, `q = 1`, `r = 3`, `(18)–(20)`, and `(27)`), while falsifying literal Claim 6(ii) at `l = 2`. (Adding `¬ ∃ C_r` itself makes the hypotheses vacuously empty, as proved by `tournament_N_contradiction`.)
- **Sharp repair & full downstream completion (`Papers/arxiv_1911_05998/ClaimSix.lean`, `Main.lean`)**:
  - `Papers.arxiv_1911_05998.theoremD_claim6_part2` repairs Claim 6(ii) by adding the sharp non-wraparound bound `∀ s, 1 ≤ s → s ≤ l → (s * q) % n ≠ 0`.
  - `Papers.arxiv_1911_05998.tournament_N_contradiction` applies `theoremD_claim6_part2` at `l₀ - 1` (for the minimal `l₀ ∈ [2, n]` with `(l₀ * q) % n = 0`), completing Theorem D Statement IV, the full `theoremD`, `corollary_minTotalDegree`, and `thomassen_theoremC` unconditionally.

### 2. Minor Notational Slip in Proof Prose (No Statement Impact)

- **`main.tex`, line 726 (`y_{lq}^+` vs `y_{lq}`)**:
  - In the induction step of Claim 6(ii), line 726 writes the first branch condition as `y_{lq}^+ ∈ C_m[y_{(l-1)q}^+, y_n^-]` before concluding that `y_n C_m[y_{(l-1)q}^+, y_{lq}] y_n` has length `r` (whereas the complementary branch on line 728 tests `y_{lq} ∈ C_m[y_n^+, y_{(l-1)q}^-]`). Under Proposition 1 and `1 ≤ q < n`, `y_{lq} ∉ {y_n^-, y_{(l-1)q}}`, so `y_{lq}^+ ∈ C_m[y_{(l-1)q}^+, y_n^-]` is mathematically equivalent to `y_{lq} ∈ C_m[y_{(l-1)q}^+, y_n^-]`. The formal proof in `Papers.arxiv_1911_05998.theoremD_claim6_part2` carries out the cyclic-distance dichotomy directly on `y_{lq}`.
