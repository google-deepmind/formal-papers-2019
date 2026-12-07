# Convergence Rates for Ordinal Embedding (`arXiv:1904.12994v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jordan S. Ellenberg and Lalit Jain, *Convergence rates for ordinal
embedding* (`arXiv:1904.12994v1`). All formalized definitions, lemmas, and theorems are proved
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external
axioms or `sorry`s.

## Formalization Notes

The notes below record verified mathematical discrepancies found during formalization of Jordan S.
Ellenberg and Lalit Jain, *Convergence rates for ordinal embedding* (`arXiv:1904.12994v1`,
[arXiv:1904.12994v1](https://arxiv.org/abs/1904.12994)). All counterexamples and amended statements
below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Implicit Upper Bound on `α` in Section 2 and Sign Typo

* **Source location**: `arXiv:1904.12994v1`, Section 2, Proposition 
  (`main.tex`, lines 280–282) and proof step (line 337).
* **Note**:
  1. The statement of  writes `|x_i - A y_i| < 2 \alpha (\log_2 (1/\alpha) + 3/2)`
     without explicitly stating an upper bound on `\alpha` (such as `\alpha \le 1`, the diameter of
     `[0, 1]`). Whenever `\alpha > 2^{3/2}`, `\log_2(1/\alpha) + 3/2` is strictly negative, so the
     right-hand side `2 \alpha (\log_2(1/\alpha) + 3/2)` is negative while `|x_i - A y_i| \ge 0`.
  2. In the inverted-coordinate step at the end of the proof (line 337),
     `x_i - y_i \le - (a_k + 1)\alpha` has the inequality reversed relative to `(1 - x_i) - (1 - y_i)
     \le (a_k + 1)\alpha`, which gives `y_i - x_i \le (a_k + 1)\alpha`, i.e. `x_i - y_i \ge -(a_k + 1)\alpha`.
* **Counterexample**: [`th_interval_counterexample`](Papers/arxiv_1904_12994/UpperBound.lean#L670-L699)
  takes `x = y = ![0, 1]` in `[0, 1]` and `\alpha = 3`. Both configurations attain `0` and `1`, are
  weakly isotonic, and satisfy `\delta_H(x, [0, 1]) = 1/2 \le 3`, yet
  `2 * 3 * (\log_2(1/3) + 3/2) < 0`, so no similarity `A` can satisfy the bound.
* **Formalized statement**: [`proposition_th_interval`](Papers/arxiv_1904_12994/UpperBound.lean#L624-L648)
  adds the small-gap hypothesis `(hα : α ≤ 1)`, under which the exact bound
  `|x i - A (y i)| < 2 * α * (Real.logb 2 (1 / α) + 3 / 2)` holds. The asymptotic conclusion in
  [`proposition_pr_intervalbound`](Papers/arxiv_1904_12994/UpperBound.lean#L853-L864)
  requires no restriction on `x` or `y`.

### 2. Factor of `2` vs `4` in Simultaneous Perturbations of 3-AP-Free Points (Section 3)

* **Source location**: `arXiv:1904.12994v1`, Section 3, proof of 
  (`main.tex`, lines 371–375).
* **Note**: Line 373 states that for `x \subset (1/M)\mathbb{Z}` arising from a `3`-AP-free
  set `S \subseteq [1, M]`, any simultaneous perturbation `y` satisfying `|y_i - x_i| < 1/(2M)` for
  all `i` is weakly isotonic to `x`. However, for a triple `(x_i, x_j, x_k)` with `x_i` lying
  between `x_j` and `x_k` and `|2 x_i - x_j - x_k| = 1/M`, perturbing all three points
  simultaneously by `< \delta` can shift each pairwise distance by up to `2\delta`, and hence can
  shift `d(x_i, x_j) - d(x_i, x_k)` by up to `4\delta`. Thus `\delta = 1/(2M)` permits a sign
  reversal whenever `4\delta > 1/M`.
* **Counterexample**: [`perturbation_half_inv_counterexample`](Papers/arxiv_1904_12994/LowerBoundAP.lean#L780-L823)
  uses the `3`-AP-free set `S = \{1, 2, 4, 5\} \subseteq [1, 5]` (`M = 5`), `x = ![1/5, 2/5, 4/5, 1]`,
  and `y = ![7/50, 23/50, 37/50, 1]`. Every coordinate satisfies `|y_i - x_i| \le 3/50 < 1/10 = 1/(2M)`,
  yet at triplet `(1, 0, 2)` we have `|x_1 - x_0| = 1/5 < 2/5 = |x_1 - x_2|` while
  `|y_1 - y_0| = 16/50 > 14/50 = |y_1 - y_2|`.
* **Formalized statement**: [`areWeaklyIsotonic_of_perturbation_lt_quarter_inv`](Papers/arxiv_1904_12994/LowerBoundAP.lean#L749-L773)
  proves that tightening the simultaneous bound to `|y i - x i| < 1 / (4 * M)` preserves weak
  isotonicity. Because `1 / (4 * M) = \Omega_\varepsilon(\alpha^{1+\varepsilon})` as well, the
  headline lower bound [`proposition_pr_ap`](Papers/arxiv_1904_12994/LowerBoundAP.lean#L1296-L1309)
  is unaffected.

### 3. Small-`n` and High-Dimensional Scaling in Random Ball Perturbations

* **Source location**: `arXiv:1904.12994v1`, Section 1, Proposition 
  (`main.tex`, lines 263–265) and proof (lines 385–390).
* **Note**: The statement asserts that for any `n`-point subset `x \subset [0, 1]^d` and
  independent uniform perturbations `y_i` in Euclidean balls of radius `\beta > n^{-1}`, the
  probability that `y` is weakly isotonic to `x` is at most `\exp(-cn)` for some constant `c > 0`.
  Two hypotheses are omitted in the stated inequality:
  1. **Point count (`3 \le n`)**: For `n = 1` or `n = 2` (in any dimension `d \ge 1`), two distinct
     points have no nontrivial three-point comparisons, so `y` is weakly isotonic to `x` with
     probability `1 > \exp(-cn)` for every `c > 0` and every `\beta > 0`.
  2. **Cube-diameter scaling (`\sqrt{d} / n < \beta`)**: In dimension `d`, `[0, 1]^d` has diameter
     `\sqrt{d}` rather than `1`. For `d \ge 2`, edge lengths of a three-point configuration in
     `[0, 1]^d` can differ by on the order of `\sqrt{d}`, so `\beta > n^{-1}` alone does not
     preclude deterministic preservation of all triplet comparisons.
* **Counterexamples**:
  * [`not_pr_random_unguarded_n_two`](Papers/arxiv_1904_12994/RandomPerturbation.lean#L1096-L1125)
    instantiates `d = 1`, `n = 2`, `x = ![0, 1] \subset [0, 1]`, and `\beta = 1 > 2^{-1}`, proving
    that the probability of weak isotonicity equals `1`.
  * [`pr_random_counterexample_high_dim`](Papers/arxiv_1904_12994/RandomPerturbation.lean#L1282-L1313)
    places a `(6, 8, 10)` right triangle [`pythagoreanTripleConfig`](Papers/arxiv_1904_12994/RandomPerturbation.lean#L1130-L1133)
    at vertices of `{0, 1}^{100} \subseteq [0, 1]^{100}` (`d = 100`, `n = 3`) with radius
    `\beta = 2/5 > 3^{-1}`. Because every pair of edge lengths differs by at least `2` while
    perturbations alter distances by strictly less than `4 \beta = 8/5 < 2`, every `y` in the
    product of balls is weakly isotonic to `x` with probability `1`.
* **Amended statements**:
  * In `d = 1`, [`proposition_pr_random_dimOne`](Papers/arxiv_1904_12994/RandomPerturbation.lean#L962-L969)
    proves the bound under the exact radius threshold `(n : ℝ)⁻¹ < β` for all `3 ≤ n` with an
    absolute decay constant `c > 0`.
  * In arbitrary dimension `d ≥ 1`, [`proposition_pr_random`](Papers/arxiv_1904_12994/RandomPerturbation.lean#L949-L956)
    proves the bound for all `3 ≤ n` under the diameter-scaled hypothesis `Real.sqrt d / n < β`.

## Source & Attribution

- **Title**: *Convergence rates for ordinal embedding*
- **Author(s)**: Jordan S. Ellenberg, Lalit Jain
- **Copyright**: Copyright © 2019 Jordan S. Ellenberg, Lalit Jain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.12994 (`arXiv:1904.12994v1`); arXiv math.ST (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

This formalization covers all formal definitions, examples, optimization objectives, open geometric
problems, and proved theorems from `arXiv:1904.12994v1`:

1. **Ordinal Embedding Foundations (`Defs.lean`)**:
   - Quadruple and triplet comparison constraints (`SatisfiesQuadrupleConstraints`,
     `SatisfiesTripletConstraints`), weak isotonicity (`IsWeaklyIsotonic`, `AreWeaklyIsotonic`),
     and the canonical equivalence between tuple weak isotonicity and induced subspace maps
     (`areWeaklyIsotonic_iff_exists_isWeaklyIsotonic`).
   - Metric similarities formalized via Mathlib's `DilationEquiv` (`M ≃ᵈ M`), equivalence with
     scaling homeomorphisms on nontrivial metric spaces (`exists_dilationEquiv_of_isSimilarityHomeomorph`),
     and classification of `ℝ`-similarities as nondegenerate affine maps `z ↦ a * z + b`
     (`affineSimilarity`, `exists_affine_of_dilationEquiv_real`).
   - `d_∞`, `L^p`, normalized `L^1` and `L^p` average, and similarity-invariant displacements
     (`maxDisplacement`, `lpDisplacement`, `l1AvgDisplacement`, `lpAvgDisplacement`,
     `similarityDisplacement`), together with the Procrustes `L^2` upper bound
     (`similarityDisplacement_le_iInf_l2Displacement`).
   - Hausdorff distance characterization on `[0, 1]` (`hausdorffDist_range_Icc_le_iff`), positivity
     of finite-set Hausdorff distance to `[0, 1]`, the unit cube `unitCube d`, the isotonic region
     `isotonicRegion` (`P_x`), the two-cluster shift example (`clusterShift`), single-point
     perturbation margin (`areWeaklyIsotonic_of_lt_half_minPosEdgeDiff`), Section 4's triplet hinge
     loss (`tripletHingeLoss`), and `β`-isosceles triangles (`IsBetaIsosceles`) with the Euclidean
     bisector distance formula (`infDist_equidistantSet_euclidean`) and extremal Hausdorff distance
     (`minIsoscelesFreeHausdorffDist`).
2. **One-Dimensional Upper Bounds (`UpperBound.lean`)**:
   - The dyadic midpoint recurrence `dyadicErrorSeq` (`a_0 = 0`, `a_1 = 2`,
     `a_{k+2} = (a_{k+1} + a_k)/2 + 2`), its linear bound `dyadicErrorSeq_le_two_mul`, and exact
     closed form `dyadicErrorSeq_closed_form` (`lim_{k→∞} a_k / k = 4/3`).
   - The logarithmic upper bound `|x i - A (y i)| < 2 * α * (log_2(1 / α) + 3 / 2)` for `α ≤ 1`
     (`proposition_th_interval` and `exists_similarity_logb_bound`), plus the uniform
     `O_ε(α ^ (1 - ε))` convergence rate (`proposition_pr_intervalbound`).
3. **One-Dimensional Lower Bounds (`LowerBoundAP.lean`)**:
   - A self-contained constructive proof of Graham's bounded-gap `3`-AP-free theorem
     (`graham_bounded_gap_threeAPFree`) derived from Behrend's lower bound
     (`Behrend.roth_lower_bound`) via greedy translate covering of `ZMod (2 * N)` and color lifting.
   - Strict `1 / M` midpoint separation, sharp `< 1 / (4 * M)` simultaneous perturbation stability
     (`areWeaklyIsotonic_of_perturbation_lt_quarter_inv`), and the `Ω_ε(α ^ (1 + ε))` lower bounds
     on injective point configurations (`Function.Injective x ∧ Function.Injective y`) for
     `similarityDisplacement`, `lpDisplacement`, `l1AvgDisplacement`, and `lpAvgDisplacement`
     (`proposition_pr_ap`, `proposition_pr_ap_lp`, `proposition_pr_ap_l1Avg`,
     `proposition_pr_ap_lpAvg`).
4. **Random Ball Perturbations (`RandomPerturbation.lean`)**:
   - The independent uniform Euclidean ball product measure `ballPerturbationMeasure`, Borel
     measurability of weak isotonicity, and product factorization across coordinate-disjoint
     triples.
   - Geometric `(1 / 32)^(3 d)` sub-ball reversal probability for nearly isosceles triples and
     greedy extraction of `⌈n / 12⌉` coordinate-disjoint triples.
   - Exponential upper bounds `exp(-c * n)` both in dimension `d = 1` under the exact hypothesis
     `(n : ℝ)⁻¹ < β` for `3 ≤ n` (`proposition_pr_random_dimOne`) and in arbitrary dimension `d ≥ 1`
     under `Real.sqrt d / n < β` for `3 ≤ n` (`proposition_pr_random`).

Section 4's numerical optimization experiments (stochastic gradient descent trajectories, orthogonal
Procrustes solver runs, bootstrap confidence intervals, and Figures 1–3) are empirical simulations
and are outside the scope of formal proof; Section 4's optimization loss (`eq:opt`) and Procrustes
inequality are formalized directly in `Defs.lean`.

## Section-to-Module Mapping

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`s:intro`), definitions | [`Defs.lean`](Papers/arxiv_1904_12994/Defs.lean) | `SatisfiesQuadrupleConstraints`, `SatisfiesTripletConstraints`, `IsWeaklyIsotonic`, `AreWeaklyIsotonic`, `affineSimilarity`, `similarityDisplacement`, `lpAvgDisplacement`, `isotonicRegion` |
| Section 1, Example (`ex:clusters`) | [`Defs.lean`](Papers/arxiv_1904_12994/Defs.lean) | `clusterShift`, `areWeaklyIsotonic_clusterShift_1000`, `maxDisplacement_clusterShift` |
| Section 1, Proposition (`pr:intervalbound`) | [`UpperBound.lean`](Papers/arxiv_1904_12994/UpperBound.lean) | `proposition_pr_intervalbound`, `exists_similarity_maxDisplacement_le_rpow` |
| Section 1, Proposition (`pr:ap`) | [`LowerBoundAP.lean`](Papers/arxiv_1904_12994/LowerBoundAP.lean) | `proposition_pr_ap`, `proposition_pr_ap_choice_uniform` |
| Section 1, Proposition (`pr:random`) | [`RandomPerturbation.lean`](Papers/arxiv_1904_12994/RandomPerturbation.lean) | `proposition_pr_random`, `proposition_pr_random_dimOne`, `ballPerturbationMeasure_isotonicRegion_le` |
| Section 2, Proposition (`th:interval`) | [`UpperBound.lean`](Papers/arxiv_1904_12994/UpperBound.lean) | `dyadicErrorSeq`, `proposition_th_interval`, `exists_similarity_logb_bound`, `th_interval_counterexample` |
| Section 3, Graham input & `pr:ap` proof | [`LowerBoundAP.lean`](Papers/arxiv_1904_12994/LowerBoundAP.lean) | `graham_bounded_gap_threeAPFree`, `areWeaklyIsotonic_of_perturbation_lt_quarter_inv`, `perturbation_half_inv_counterexample`, `proposition_pr_ap_lp`, `proposition_pr_ap_l1Avg`, `proposition_pr_ap_lpAvg` |
| Section 3, `pr:random` proof | [`RandomPerturbation.lean`](Papers/arxiv_1904_12994/RandomPerturbation.lean) | `ballPerturbationMeasure_tripletPreserveEvent_le`, `exists_disjoint_nearly_isosceles_triples`, `not_pr_random_unguarded_n_two`, `pr_random_counterexample_high_dim` |
| Section 4 (`eq:opt`, Procrustes bound, `prob:isosceles`) | [`Defs.lean`](Papers/arxiv_1904_12994/Defs.lean) | `tripletHingeLoss`, `areWeaklyIsotonic_of_tripletHingeLoss_eq_zero`, `similarityDisplacement_le_iInf_l2Displacement`, `IsBetaIsosceles`, `minIsoscelesFreeHausdorffDist` |
| Umbrella re-export | [`Papers/arxiv_1904_12994.lean`](Papers/arxiv_1904_12994/) | Imports `Defs`, `UpperBound`, `LowerBoundAP`, `RandomPerturbation` |
