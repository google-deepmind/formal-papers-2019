# Lower Bounds for DeMorgan Circuits of Bounded Negation Width

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.STACS.2019.41`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Lower Bounds for DeMorgan Circuits of Bounded Negation Width* (STACS 2019).
All results live in `namespace Papers.lipics_stacs_2019_41` and are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Lower Bounds for DeMorgan Circuits of Bounded Negation Width*
- **Author(s)**: Stasys Jukna and Andrzej Lingas
- **Copyright**: Copyright © Stasys Jukna and Andrzej Lingas (retained under CC BY 3.0).
- **Source**: `lipics-stacs-2019-41`; DOI: https://doi.org/10.4230/LIPIcs.STACS.2019.41; LIPIcs STACS 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

| Paper item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definitions 1.1–1.3 (DeMorgan circuits/formulas, produced terms, prime implicants, negation width) | `DeMorganCircuit`, `DeMorganFormula`, `MonotoneCircuit`, `MonotoneFormula`, `producedTerms`, `primeImplicants`, `DeMorganCircuit.HasNegWidth`, `DeMorganFormula.HasNegWidth` | `Defs.lean` |
| Definition 1.7 (Average negation width) | `DeMorganCircuit.piNegWidth`, `DeMorganCircuit.avgNegWidth` | `Defs.lean` |
| Theorem 1.6 (Negation-width reduction for circuit size, depth, and formula size) | `theorem_1_6`, `theorem_1_6_circuit`, `theorem_1_6_formula` | `Reduction.lean` |
| Theorem 1.8 (Average negation-width reduction and `k`-approximation) | `theorem_1_8`, `theorem_1_8_kApprox` | `AvgNegWidth.lean` |
| Theorem 1.9 (Spira-style formula balancing preserving negation width) | `theorem_1_9`, `theorem_1_9_nat` | `FormulaBalancing.lean` |
| Example 2.1 (Random subcircuit extraction example) | `example_2_1` | `RandomSubcircuit.lean` |
| Lemma 2.2 (`Y`-subcircuit soundness, monotonicity, size, and depth bounds) | `lemma_2_2` | `RandomSubcircuit.lean` |
| Lemma 2.3 (Probabilistic preservation of prime implicants under random `Y`-subcircuits) | `lemma_2_3`, `lemma_2_3_min` | `RandomSubcircuit.lean` |
| Lemma 3.1 (Covering-family reduction to monotone OR of subcircuits/subformulas) | `lemma_3_1`, `lemma_3_1_w1`, `lemma_3_1_w0`, `lemma_3_1_formula` | `Reduction.lean` |
| Lemma 5.1 (Balanced monotone subformula lemma) | `lemma_5_1`, `lemma_5_1_nat` | `FormulaBalancing.lean` |
| Corollary 6.1 (Small cliques `CLIQUE(n, k)` lower bound + Strassen `O(n ^ 2.81)` `CLIQUE(n, 3)` upper bound) | `corollary_6_1`, `corollary_6_1_lower` | `FastBMM.lean`, `CliqueSmallMod.lean` |
| Corollary 6.2 (Moderate cliques `CLIQUE(n, k)` exponential lower bound) | `corollary_6_2` | `CliqueSmallMod.lean` |
| Corollary 6.3 (Large cliques `CLIQUE(n, n / 2)` linear depth lower bound) | `corollary_6_3`, `clique_half_monotone_depth_lower_bound` | `CliqueDepth.lean` |
| Corollary 6.4 (Large cliques `CLIQUE(n, n / 2)` exponential formula-size lower bound) | `corollary_6_4` | `CliqueDepth.lean` |
| Corollary 6.5 (Tardos's function: polynomial DeMorgan size vs exponential size at bounded negation width) | `corollary_6_5`, `tardosFunc`, `tardosFunc_monotone`, `tardosFunc_separates`, `tardosFunc_monotone_lower_bound` | `TardosFunction.lean` |
| Lemma 6.7 (Alon–Boppana monotone approximability bound for `CLIQUE(n, k)`) | `lemma_6_7` | `CliqueApprox.lean` |
| Corollary 6.8 (Average-negation-width lower bound for `CLIQUE(n, k)`) | `corollary_6_8` | `CliqueApprox.lean` |
| Example A.1 (`OR-PERM` bounded negation-width circuit) | `example_a_1`, `orPerm` | `UpperBounds.lean` |
| Example A.2 (`OR-TARDOS` bounded negation-width separation) | `example_a_2`, `orTardos` | `TardosFunction.lean` |
| Claim A.3 (Strassen-based fast Boolean matrix multiplication in `O(n ^ 2.81)` size) | `claim_a_3`, `bmm`, `exists_fast_bmm_boolean` | `FastBMM.lean` |
| Claim A.4 (`CLIQUE(n, 3)` DeMorgan circuit of size `O(n ^ 2.81)`) | `claim_a_4` | `FastBMM.lean` |
| Claim A.5 (`s + 2 ^ w` negation-width upper-bound construction) | `claim_a_5` | `UpperBounds.lean` |

## Upstream Libraries Used

- **Cslib / CslibFrontier**: Boolean and monotone circuit/formula carriers (`Cslib.Circuits.Circuit`,
  `Cslib.Circuits.Formula`, `Cslib.Circuits.Monotone`, `Cslib.Circuits.Boolean`), graph and clique
  predicates (`Cslib.BitString.Graph`, `Cslib.Circuits.Clique`), Alon–Boppana monotone clique
  closure bounds (`Cslib.Circuits.Monotone.two_pow_lt_size_of_separates`,
  `Cslib.Circuits.Monotone.Closure.lt_size_of_separates`), Karchmer–Wigderson monotone games
  (`Cslib.Circuits.Monotone.Formula.monotoneKWProtocol`), and public-coin Set Disjointness
  communication complexity (`Cslib.Communication.PublicCoin.le_mul_ecomplexityFun_disjointness_add`).
- **Mathlib**: Finite combinatorics, real/matrix spectral analysis, `BitVec` integer arithmetic,
  and algebraic primitives.

## Formalization Notes

1. **Co-authorship attribution**: The published LIPIcs STACS 2019 proceedings paper credits both
   Stasys Jukna and Andrzej Lingas; both authors are credited in `formalization.yaml`, `README.md`,
   and the Lean source headers.
2. **Lemma 3.1 boundary cases (`w = 1` and `w = 0`)**:
   - In the source text, Lemma 3.1 states the covering factor `8 * min (m ^ w) (w ^ m) * log₂ |PI(f)|`.
     At `w = 1`, `w ^ m = 1`, so `min (m ^ 1) (1 ^ m) = 1`, which is smaller than the true
     `w = 1` covering requirement. We formalize a compiling counterexample
     `Papers.lipics_stacs_2019_41.counterexample_lemma_3_1_w1` on the penultimate threshold
     function `Th_{63}^{64}` (`m = 63`, `|PI| = 64`), constructing an explicit negation-width-`1`
     DeMorgan circuit `C` for `Th_{63}^{64}` such that every family of `k` monotone `Y`-subcircuits
     of `C` whose OR computes `Th_{63}^{64}` satisfies `k ≥ 64 > 48 = 8 * min (63 ^ 1) (1 ^ 63) * log₂ 64`.
   - Accordingly, `lemma_3_1` states the `min (m ^ w) (w ^ m)` bound for `2 ≤ w`, accompanied by
     sharp companion theorems `lemma_3_1_w1` (for `w = 1`, using `m` instead of `min m 1`) and
     `lemma_3_1_w0` (for `w = 0`, where the single monotone subcircuit `monotoneSubcircuit C ∅`
     already computes `f`). All downstream results (`theorem_1_6`, `corollary_6_1`–`corollary_6_5`)
     handle all `w ≥ 0` seamlessly by case-splitting on `w = 0`, `w = 1`, and `w ≥ 2`.
3. **Section 4 average negation width parameter**: Both Theorem 1.8 and Section 4 of the source
   paper already state the approximation factor `K = 8 * min (m ^ (2 * w)) ((2 * w) ^ m)`. In the
   Section 4 proof sketch, Markov's inequality restricts to prime implicants of negation width at
   most `2 * w`, so the minor typographical slip in the proof sketch is calling the random
   subcircuit an `(m, w)`-subcircuit rather than an `(m, 2 * w)`-subcircuit. Additionally,
   `theorem_1_8` and `theorem_1_8_kApprox` include the guards `2 ≤ m` and `1 ≤ w` to avoid the
   `w = 0` degeneracy where `K = 0` would divide by zero. Both theorems prove the exact
   `K = 8 * min (m ^ (2 * w)) ((2 * w) ^ m)` bound, which yields Corollary 6.8 cleanly.
4. **Constructive Tardos function (Corollary 6.5 and Example A.2)**: Rather than postulating an
   external monotone polynomial-size Lovász-theta separator, modules `TardosSpectral.lean`,
   `TardosCircuit.lean`, `TardosBitVec.lean`, `TardosAccuracy.lean`, and `TardosFunction.lean`
   construct an explicit polynomial-size fixed-point projected-gradient-descent Boolean circuit
   (`tardosFunc`) using renormalized matrix squaring and Newton reciprocal iteration, prove its
   monotonicity (`tardosFunc_monotone`) and clique/coloring separation (`tardosFunc_separates`),
   and combine it with the Alon–Boppana closure lower bound to obtain Corollary 6.5 and
   Example A.2 unconditionally under standard Lean axioms.
5. **Constant-free formula convention (`Theorem 1.9`, `Lemma 5.1`, `Corollary 6.4`)**:
   `theorem_1_9`, `theorem_1_9_nat`, `lemma_5_1`, `lemma_5_1_nat`, and `corollary_6_4` require
   `FormulaIsConstFree`, matching the paper's standard convention that DeMorgan and monotone
   formulas have input literals at leaves and binary AND/OR gates (excluding constant `0`/`1`
   leaf gates, which would have `leafSize = 0` and `depth ≥ 1`).
