# A relation between log-likelihood and cross-validation log-scores (`arXiv:1908.08741v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Notation clarification for "ordered $k$-tuples" in Equations (11) and (12)** (`pglpm190808-evidence_vs_scores.tex`, Section 2, lines 1087–1120):
   - In Equations (11) and (12) (lines 1087–1096 and 1112–1120), the summation index is written as "ordered $k$-tuples" (respectively "ordered $k$-tuples, $j$ excluded") alongside the binomial prefactors $\binom{d}{k}^{-1}$ and $\binom{d-1}{k}^{-1}$.
   - In context—Equation (10)'s explicit $i < j$ index ordering, the binomial prefactors $\binom{d}{k}^{-1}$ and $\binom{d-1}{k}^{-1}$, the inner sum over cyclic permutations in Equation (11) (which would be redundant over all $k!$ orderings), and the accompanying prose at lines 1100–1103 and 1106–1110 describing averages over the $\binom{d}{k}$ (respectively $\binom{d-1}{k}$) subsets of cardinality $k$—"ordered $k$-tuples" denotes strictly index-ordered (increasing) $k$-tuples $i_1 < \dots < i_k$, one per $k$-element subset.
   - Both conventions are formalized explicitly: `Papers.arxiv_1908_08741.logLikelihood_eq_sum_avg_looLogScore` and `Papers.arxiv_1908_08741.logLikelihood_eq_datumCentric_subset` formalize the exact $k$-subset averages with prefactors $\binom{\lvert S \rvert}{k}^{-1}$ and $\binom{\lvert S \rvert - 1}{k}^{-1}$, while `Papers.arxiv_1908_08741.logLikelihood_eq_orderedTuple_cyclic` and `Papers.arxiv_1908_08741.logLikelihood_eq_datumCentric_orderedTuple` formalize the corresponding sums over all $\binom{\lvert S \rvert}{k} \cdot k!$ and $\binom{\lvert S \rvert - 1}{k} \cdot k!$ injective $k$-tuples (`injTuples`), which include the $(k!)^{-1}$ factor normalizing over the $k!$ orderings of each subset.
   - **Normalization illustration**: `Papers.arxiv_1908_08741.orderedTuple_unnormalized_counterexample` (`Papers/arxiv_1908_08741/MainEquivalence.lean`) constructs a uniform 4-outcome probability space with $d = 3$ correlated data events and logarithm base $b = 2$ showing that summing over all injective $k$-tuples without the $(k!)^{-1}$ factor differs strictly from $\log_2 \mathrm{P}(D \mid H \cap I)$, confirming that the $\binom{d}{k}^{-1}$ and $\binom{d-1}{k}^{-1}$ prefactors correspond to the increasing-tuple / $k$-subset convention.

## Source & Attribution

- **Title**: *A relation between log-likelihood and cross-validation log-scores*
- **Author(s)**: PierGianLuca Porta Mana
- **Copyright**: Copyright © 2019 PierGianLuca Porta Mana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.08741 (`arXiv:1908.08741v1`); arXiv stat.ME (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes in Lean 4 (inside `namespace Papers.arxiv_1908_08741`) the results and proofs of PierGianLuca Porta Mana's paper *A relation between log-likelihood and cross-validation log-scores* (`arXiv:1908.08741v1`). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`'s measure-theoretic conditional probability (`ProbabilityTheory.cond`).

## Module Map

- **`Papers/arxiv_1908_08741/ProbabilityRules.lean`**: Foundational conditional probability calculus from Section 1, including universal Bayes' theorem (Equation (1a)), law of total probability and exhaustive Bayes' theorem (Equations (1b) and (2)), binary posterior ratios (lines 803–806), and Good's non-relative Bayes factor (Equation (4)).
- **`Papers/arxiv_1908_08741/LogScores.lean`**: Conjunctive data events $D_S = \bigcap_{i \in S} D_i$, arbitrary-base log-likelihood $\log_b \mathrm{P}(D \mid H \cap I)$ (Equation (3)), leave-one-out cross-validation log-score (Equation (5)) and its geometric-mean characterization (lines 885–888), root-product identity (Equation (6)), product rule (Equation (7)), one-step multiplicative and logarithmic expansions (Equation (8)), and the explicit $d = 3$ expansion (Equation (9)).
- **`Papers/arxiv_1908_08741/MainEquivalence.lean`**: Main equivalence identities from Section 2 relating log-likelihood to leave-one-out cross-validation log-scores over all non-empty data subsets (Equations (10) and (11)), the all-injective-$k$-tuple + cyclic-permutation representation with $(k!)^{-1}$ normalization (`logLikelihood_eq_orderedTuple_cyclic`), the datum-centric cross-validation representation (Equation (12): `logLikelihood_eq_datumCentric_subset` and `logLikelihood_eq_datumCentric_orderedTuple`), `Fin d` specializations (`logLikelihood_fin_eq_compact`, `logLikelihood_fin_eq_alternative`), a non-vacuous 3-outcome probability-space instantiation (`threePoint_nonvacuous_instantiation`), and an illustration of the $(k!)^{-1}$ normalization for injective $k$-tuple sums (`orderedTuple_unnormalized_counterexample`; see `## Formalization Notes`).
- **`Papers/arxiv_1908_08741/KFoldGeneralization.lean`**: Generalization from Section 3 (lines 1149–1156) to leave-$r$-out (subset-block) cross-validation log-scores (`leaveROutLogScore`), recursive non-negative weights (`leaveROutWeight`), the weighted equivalence (`logLikelihood_eq_weighted_leaveROutLogScore`), and recovery of the binomial weights $\binom{\lvert S \rvert}{\lvert U \rvert}^{-1}$ at $r = 1$ (`leaveROutWeight_one_eq`).

## Scope & Verification

Every compiled equation and mathematical claim in `arXiv:1908.08741v1` (`pglpm190808-evidence_vs_scores.tex`, Equations (1a)–(12) and Section 3, lines 663–1197) is formalized with zero `sorry`s and proved under standard Lean axioms, with the "ordered $k$-tuples" notation convention in Equations (11) and (12) clarified and illustrated in `## Formalization Notes`. Joint satisfiability of the standing measurability and measure-positivity hypotheses (`0 < μ (H ∩ I) < 1` and `μ (dataEvent D Finset.univ ∩ H ∩ I) ≠ 0`) is explicitly witnessed on a correlated 3-outcome probability space in `Papers.arxiv_1908_08741.threePoint_nonvacuous_instantiation`.
