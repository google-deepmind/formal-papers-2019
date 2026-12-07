# Inverse Problems for Certain Subsequence Sums in Integers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Three statement discrepancies appear in the nonnegative ($0 \in \mathcal{A}$) corollaries of Section 3 in `arXiv:1909.00194v1`.

---

### 1. Nonnegative Uniform-Multiplicity Direct Lower Bound (Corollary 3.2, Eq. `(3.8)`)

- **Source location**: `arXiv:1909.00194v1`, Section 3, Corollary 3.2, Eq. `(3.8)`.
- **Source statement**: For $k \ge 2$, $r \ge 1$, $0 \le \alpha < rk$, and $m \in [1, k]$ with $(m - 1)r \le \alpha < mr$, if $\mathcal{A}$ is a finite sequence of nonnegative integers with $k$ distinct terms each repeating $r$ times and $0 \in \mathcal{A}$, the preprint writes
  $$|\Sigma_\alpha(r, \mathcal{A})| \ge r\left[\frac{k(k+1)}{2} - \frac{m(m+1)}{2}\right] + (m - 1)(mr - \alpha) + 1.$$
- **Note**: Specializing Corollary 3.1, Eq. `(3.4)` to $r_1 = \dots = r_k = r$ yields $\sum_{i=1}^k (i-1)r - \sum_{i=1}^m (i-1)r = r\left[\frac{(k-1)k}{2} - \frac{(m-1)m}{2}\right]$, rather than $r\left[\frac{k(k+1)}{2} - \frac{m(m+1)}{2}\right]$. At $k = 2$, $r = 1$, $\alpha = 0$, $m = 1$, and $\mathcal{A} = \{0, 1\}$, all hypotheses hold, while $|\Sigma_0(1, \{0, 1\})| = |\{0, 1\}| = 2$, whereas the printed right-hand side evaluates to $1 \cdot \left[\frac{2 \cdot 3}{2} - \frac{1 \cdot 2}{2}\right] + 0 \cdot (1 - 0) + 1 = 3 > 2$.
- **Lean formalization**:
  - Counterexample and negation: `Papers.arxiv_1909_00194.Multiset.exists_counterexample_source_eqn_3_8` and `Papers.arxiv_1909_00194.Multiset.not_le_card_subsumSetGe_source_eqn_3_8` in [`SubsequenceDirect.lean`](Papers/arxiv_1909_00194/SubsequenceDirect.lean).
  - Sharp amended bound and equality on $r \cdot [0, k-1]$: `Papers.arxiv_1909_00194.Multiset.le_card_subsumSetGe_of_nonneg_const_mult` and `Papers.arxiv_1909_00194.Multiset.card_subsumSetGe_nsmul_Icc_zero` in [`SubsequenceDirect.lean`](Papers/arxiv_1909_00194/SubsequenceDirect.lean), proving
    $$|\Sigma_\alpha(r, \mathcal{A})| \ge r\left[\frac{(k-1)k}{2} - \frac{(m-1)m}{2}\right] + (m - 1)(mr - \alpha) + 1.$$

---

### 2. Upper Threshold Range in Nonnegative General-Multiplicity Inverse (Corollary 3.4)

- **Source location**: `arXiv:1909.00194v1`, Section 3, Corollary 3.4, Eq. `(3.12)`.
- **Source statement**: For $k \ge 5$, $r_i \ge 1$, $0 \le \alpha \le \sum_{i=1}^k r_i - 1$, and $m \in [1, k]$ with $\sum_{i=1}^{m-1} r_i \le \alpha < \sum_{i=1}^m r_i$, if $\mathcal{A} = (a_1, \dots, a_k)_{\bar{r}}$ has $0 = a_1 < a_2 < \dots < a_k$ and attains equality in Eq. `(3.12)`, the preprint concludes $\mathcal{A} = a_2 * [0, k-1]_{\bar{r}}$.
- **Note**: At $\alpha = \sum_{i=1}^k r_i - 1$ (where $m = k$), every strictly increasing sequence with $a_1 = 0$ satisfies $|\Sigma_{\sum r_i - 1}(\bar{r}, \mathcal{A})| = k = (k - 1)\left(\sum_{i=1}^k r_i - \alpha\right) + 1$, matching Remark 3.4(i) (just as Corollary 2.3 requires $0 \le \alpha \le k - 2$). At $k = 5$, $\bar{r} = (1, 1, 1, 1, 1)$, $\alpha = 4$, and $m = 5$, the non-progression sequence $\mathcal{A} = (0, 1, 2, 3, 5)_{(1,1,1,1,1)}$ satisfies $|\Sigma_4(\bar{r}, \mathcal{A})| = |\{6, 8, 9, 10, 11\}| = 5$, yet $\mathcal{A}$ is not $d * [0, 4]_{\bar{r}}$ for any $d > 0$.
- **Lean formalization**:
  - Counterexample and negation: `Papers.arxiv_1909_00194.Multiset.exists_counterexample_source_cor_3_6` and `Papers.arxiv_1909_00194.Multiset.not_source_cor_3_6` in [`SubsequenceInverse.lean`](Papers/arxiv_1909_00194/SubsequenceInverse.lean).
  - Sharp repaired inverse theorem: `Papers.arxiv_1909_00194.Multiset.eq_map_mul_nonnegIntervalRepSeq_of_card_subsumSetGe_eq` and `Papers.arxiv_1909_00194.Multiset.exists_pos_map_mul_nonnegIntervalRepSeq_of_card_subsumSetGe_eq` in [`SubsequenceInverse.lean`](Papers/arxiv_1909_00194/SubsequenceInverse.lean), proving the characterization under $0 \le \alpha \le \sum_{i=1}^k r_i - 2$.

---

### 3. Nonnegative Uniform-Multiplicity Inverse Characterization (Corollary 3.5, Second Clause)

- **Source location**: `arXiv:1909.00194v1`, Section 3, Corollary 3.5 (second clause).
- **Source statement**: For $k \ge 5$, $r \ge 1$, $0 \le \alpha \le rk - 2$, and $1 \le m \le k$ with $(m - 1)r \le \alpha < mr$, if $\mathcal{A}$ is a finite sequence of nonnegative integers with $k$ distinct terms each repeating $r$ times and $0 \in \mathcal{A}$ such that
  $$|\Sigma_\alpha(r, \mathcal{A})| = r\left[\frac{k(k+1)}{2} - \frac{m(m+1)}{2}\right] + (m - 1)(mr - \alpha) + 1,$$
  the preprint states that $\mathcal{A} = d * [0, k - 1]_r$ for some positive integer $d$.
- **Note**: Propagating the right-hand side of Eq. `(3.8)` sets $|\Sigma_\alpha(r, \mathcal{A})|$ strictly above the true minimum $r\left[\frac{(k-1)k}{2} - \frac{(m-1)m}{2}\right] + (m - 1)(mr - \alpha) + 1$, admitting non-progression solutions. For example, at $k = 5$, $r = 1$, $\alpha = 0$, and $m = 1$, the non-progression set $\mathcal{A} = \{0, 1, 2, 4, 7\}$ has subset sumset $\Sigma_0(1, \mathcal{A}) = \{0, 1, \dots, 14\}$ of cardinality $15 = 1 \cdot \left[\frac{5 \cdot 6}{2} - \frac{1 \cdot 2}{2}\right] + 0 + 1$, yet $\mathcal{A}$ is not of the form $d * [0, 4]_1$ for any $d \in \mathbb{Z}$.
- **Lean formalization**:
  - Counterexample and negation: `Papers.arxiv_1909_00194.Multiset.exists_counterexample_source_cor_3_7_nonneg` and `Papers.arxiv_1909_00194.Multiset.not_source_cor_3_7_nonneg` in [`SubsequenceInverse.lean`](Papers/arxiv_1909_00194/SubsequenceInverse.lean).
  - Sharp repaired inverse theorem: `Papers.arxiv_1909_00194.Multiset.exists_pos_nsmul_Icc_zero_of_card_subsumSetGe_const_mult_eq` in [`SubsequenceInverse.lean`](Papers/arxiv_1909_00194/SubsequenceInverse.lean), proving that equality with the true sharp minimum
    $$|\Sigma_\alpha(r, \mathcal{A})| = r\left[\frac{(k-1)k}{2} - \frac{(m-1)m}{2}\right] + (m - 1)(mr - \alpha) + 1$$
    for $k \ge 5$, $r \ge 1$, and $0 \le \alpha \le rk - 2$ forces $\mathcal{A} = d * [0, k - 1]_r$ for some positive integer $d$.

## Source & Attribution

- **Title**: *Inverse problems for certain subsequence sums in integers*
- **Author(s)**: Jagannath Bhanja, Ram Krishna Pandey
- **Copyright**: Copyright © 2019 Jagannath Bhanja, Ram Krishna Pandey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1909.00194 (`arXiv:1909.00194v1`, submitted 2019-08-31); published in *Discrete Mathematics* (2020), DOI: https://doi.org/10.1016/j.disc.2020.112148
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, direct lower bounds, sharpness constructions, inverse theorems, and boundary/small-cardinality extremal remarks from Sections 1–3 of Jagannath Bhanja and Ram Krishna Pandey, *Inverse problems for certain subsequence sums in integers* (`arXiv:1909.00194v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Every declaration in this package is isolated inside `namespace Papers.arxiv_1909_00194` and stated directly on canonical `Mathlib` `Finset` and `Multiset` carriers (`Finset.subsetSumGe`, `Finset.subsetSumCompl`, `Finset.subsetSumLe`, `Multiset.subsetSumSpan`, `Multiset.subsumSetGe`, `Multiset.subsumSetCompl`, `Multiset.subsumSetLe`). Three statement discrepancies in the nonnegative ($0 \in \mathcal{A}$) corollaries of Section 3 (Corollary 3.2 Eq. `(3.8)`, Corollary 3.4 at $\alpha = \sum_{i=1}^k r_i - 1$, and Corollary 3.5 second clause) are documented in `## Formalization Notes` with compiling counterexamples on genuine multisets of integers and sharp amended theorems.

## Module Structure

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`RestrictedSumsets.lean`](Papers/arxiv_1909_00194/RestrictedSumsets.lean) | Section 1 | Threshold-restricted subset and submultiset sumsets (Definitions 1.1–1.2), monotonicity, homomorphic transport, complementation duality $\Sigma_\alpha = \{\text{total sum}\} - \Sigma^\alpha$, and zero-erasure / zero-multiplicity reduction identities. |
| [`OrderedSubsetSums.lean`](Papers/arxiv_1909_00194/OrderedSubsetSums.lean) | Section 2 (ordered abelian groups) | Direct lower bounds, homogeneous-progression tightness, inverse characterizations, and small-cardinality triple characterizations for threshold-restricted subset sums in linearly ordered abelian groups. |
| [`SubsetSums.lean`](Papers/arxiv_1909_00194/SubsetSums.lean) | Section 2 (integers) | Direct lower bounds and interval sharpness (Theorem 2.1, Corollary 2.1, Corollary 2.2); boundary/small-cardinality extremal classifications (Remark 2.2, Remark 2.4); arithmetic-progression inverse theorems (Theorem 2.3, Corollary 2.3, Corollary 2.4). |
| [`SubsequenceDirect.lean`](Papers/arxiv_1909_00194/SubsequenceDirect.lean) | Sections 1 & 3.1 | Multiplicity-sequence carrier `Multiset.ofRepSeq`; threshold-decrement step inequalities; general-multiplicity direct bounds and sharpness (Theorem 3.1, Corollary 3.1); uniform-multiplicity bounds (Corollary 3.2, Corollary 3.3) with disproof and adjusted formulation of Eq. `(3.8)`. |
| [`SubsequenceInverse.lean`](Papers/arxiv_1909_00194/SubsequenceInverse.lean) | Section 3.2 | Base-case decompositions at $\alpha = \sum r_i - 2$ and positive subsequence-sum inverse theorem (Theorem 3.2); zero-initial inverse theorem (Corollary 3.4) with disproof at $\alpha = \sum r_i - 1$ and adjusted formulation; uniform-multiplicity inverse theorems (Corollary 3.5 with disproof and adjusted formulation, Corollary 3.6). |
| [`SubsequenceRemarks.lean`](Papers/arxiv_1909_00194/SubsequenceRemarks.lean) | Section 3.2 | Boundary and small-cardinality non-progression extremal classifications (Remark 3.3 and Remark 3.4). |

## Mathematical Summary

1. **Restricted Subset Sums (Section 2)**:
   - For a $k$-element set $A \subset \mathbb{Z}$ ($k \ge 1$) of positive integers and $0 \le \alpha \le k$,
     $$|\Sigma_\alpha(A)| \ge \frac{k(k+1)}{2} - \frac{\alpha(\alpha+1)}{2} + 1,$$
     with equality on $d * [1, k]$ (Theorem 2.1). When $k \ge 4$ and $0 \le \alpha \le k - 2$, attaining equality forces $A = d * [1, k]$ with $d = \min A > 0$ (Theorem 2.3), whereas for $\alpha \in \{k - 1, k\}$, $k = 2$, or $k = 3$ ($A = \{a_1, a_2, a_1 + a_2\}$) non-progression extremal sets exist (Remark 2.2).
   - Zero-erasure reduces a $k$-element nonnegative set $A$ containing $0$ to $A \setminus \{0\}$, yielding $|\Sigma_\alpha(A)| \ge \frac{(k-1)k}{2} - \frac{(\alpha-1)\alpha}{2} + 1$ (Corollary 2.1) and rigidity $A = d * [0, k-1]$ for $k \ge 5$ and $0 \le \alpha \le k - 2$ (Corollary 2.3; boundary/small-cardinality families in Remark 2.4), recovering Nathanson's unrestricted subset-sum theorems at $\alpha = 0$ (Corollary 2.2, Corollary 2.4).

2. **Restricted Subsequence Sums (Section 3)**:
   - For a finite sequence $\mathcal{A} = (a_1, \dots, a_k)_{\bar{r}}$ with $0 < a_1 < \dots < a_k$, $r_i \ge 1$, and $\sum_{i=1}^{m-1} r_i \le \alpha < \sum_{i=1}^m r_i$ ($m \in [1, k]$),
     $$|\Sigma_\alpha(\bar{r}, \mathcal{A})| \ge \sum_{i=1}^k i r_i - \sum_{i=1}^m i r_i + m\left(\sum_{i=1}^m r_i - \alpha\right) + 1,$$
     attained on $[1, k]_{\bar{r}}$ (Theorem 3.1), and for $k \ge 4$, $0 \le \alpha \le \sum_{i=1}^k r_i - 2$, equality forces $\mathcal{A} = a_1 * [1, k]_{\bar{r}}$ (Theorem 3.2).
   - Tail reduction at $a_1 = 0$ establishes the corresponding direct bound (Corollary 3.1) and inverse characterization $\mathcal{A} = a_2 * [0, k-1]_{\bar{r}}$ for $k \ge 5$ and $0 \le \alpha \le \sum_{i=1}^k r_i - 2$ (Corollary 3.4), together with the small-cardinality and boundary extremal classifications (Remark 3.3, Remark 3.4) and uniform-multiplicity specializations (Corollary 3.2, Corollary 3.3, Corollary 3.5, Corollary 3.6).
