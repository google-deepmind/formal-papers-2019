# Unique Differences in Symmetric Subsets of $\mathbb{F}_p$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tai Do Duc and Bernhard Schmidt, *Unique Differences in Symmetric Subsets of $\mathbb{F}_p$* (`arXiv:1902.05195v1`; *Combinatorica* 37 (2017), 167–182).

## Formalization Notes

Tai Do Duc, Bernhard Schmidt, *Unique Differences in Symmetric Subsets of $\mathbb{F}_p$* (`arXiv:1902.05195v1`; *Combinatorica* 37 (2017), 167–182).

1. **Corollary 1.3 (Section 1, `main.tex` lines 125–126)**:
   - **Original statement**: "We have $g(p) \ge 2\log_3(p)$ for every prime $p$."
   - **Note**: For $p = 2$, the full field $A = \{0, 1\} = \mathbb{F}_2$ is symmetric and has no unique difference (since $0 = 0 - 0 = 1 - 1$ and $1 = 1 - 0 = 0 - 1$), whereas every singleton $\{a\} \subseteq \mathbb{F}_2$ has a unique difference. Hence $g(2) = 1$, while $2\log_3(2) = \log_3(4) > \log_3(3) = 1$.
   - **Counterexample**: Formalized in `Papers/arxiv_1902_05195/MainTheorem.lean` as `maxSymUniqueDiffCard_two_eq_one`, `maxSymUniqueDiffCard_two_lt_two_mul_logb`, and `not_forall_prime_two_mul_logb_le_maxSymUniqueDiffCard`.
   - **Formalization**: The bound $g(p) \ge 2\log_3(p)$ holds for every **odd** prime $p \ge 3$ (formalized as `two_mul_logb_le_maxSymUniqueDiffCard` and `sharpness_maxSymUniqueDiffCard` in `Papers/arxiv_1902_05195/MainTheorem.lean`). For $p = 3$, direct inspection yields $g(3) = 2 = 2\log_3(3)$ (`maxSymUniqueDiffCard_three_eq_two`). For primes $p \ge 5$, Theorem 1.2 yields the bound immediately when $0 \in A$ (since $|A \setminus \{0\}| = |A| - 1$), and when $0 \notin A$ the case $3^{|A|-1} < p^2 \le 3^{|A|}$ is resolved by noting that every row sum of the coefficient matrix $M$ is even, so $2 \mid \det(M)$ when $M$ has full rank (`two_dvd_det_of_isCoeffMatrix_zero_notMem`, `hasUniqueDifference_of_zero_notMem_of_pow_lt_sq`).

2. **Corollary 5.4 (Section 5, `main.tex` lines 590–600)**:
   - **Original statement**: "Then $\det(BB^T) < 11^t 9^{|I| - t}$."
   - **Note**: When $I = \emptyset$, the path decomposition has $t = 0$ paths and the $0 \times 0$ matrix $BB^T$ satisfies $\det(BB^T) = 1 = 11^0 \cdot 9^0$, so the strict inequality holds with equality at this empty boundary. (There is also a minor cross-reference typo on `main.tex` line 594 referring to the type-1 equation label `type1`, Eq. (8), instead of Lemma 5.1.)
   - **Formalization**: The strict inequality $\det(BB^T) < 11^t 9^{|I| - t}$ holds whenever $I$ is nonempty (giving $1 \le t$) and is formalized with the explicit boundary guard `I.Nonempty` in `det_typeOne_mul_transpose_lt_of_pow_le` and `det_typeOne_mul_transpose_lt` (and `1 ≤ t` in `det_typeOne_mul_transpose_lt_of_pathDecomp`), while the unconditional non-strict counterpart $\det(BB^T) \le 11^t 9^{|I| - t}$ valid for all $I$ (including $I = \emptyset$) is formalized in `det_typeOne_mul_transpose_le_of_pow_le`, `det_typeOne_mul_transpose_le`, and `det_typeOne_mul_transpose_le_of_pathDecomp` in `Papers/arxiv_1902_05195/TypeOneGraph.lean`.

## Source & Attribution

- **Title**: *Unique Differences in Symmetric Subsets of $\mathbb{F}_p$*
- **Author(s)**: Tai Do Duc, Bernhard Schmidt
- **Copyright**: Copyright © 2019 Tai Do Duc, Bernhard Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1902.05195 (`arXiv:1902.05195v1`); Combinatorica 37 (2017), 167–182
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, result, lemma, theorem, corollary, remark, and worked example in `arXiv:1902.05195v1` is formalized inside `namespace Papers.arxiv_1902_05195` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Sharpness corollary boundary (`p = 2`)**: Corollary 1.3 in `arXiv:1902.05195v1` asserts $g(p) \ge 2\log_3(p)$ for every prime $p$. At $p = 2$, $g(2) = 1 < 2\log_3(2) \approx 1.2619$; see `## Formalization Notes`. Both the sharp amended bound for all odd primes (`two_mul_logb_le_maxSymUniqueDiffCard`, `sharpness_maxSymUniqueDiffCard`) and the counterexample at $p = 2$ (`maxSymUniqueDiffCard_two_lt_two_mul_logb`, `not_forall_prime_two_mul_logb_le_maxSymUniqueDiffCard`) are formalized.
- **Type-1 Gram determinant boundary (`I = ∅`)**: Corollary 5.4 states the strict bound $\det(BB^T) < 11^t 9^{|I| - t}$; at $I = \emptyset$ ($t = 0$), $\det(BB^T) = 1 = 11^0 \cdot 9^0$. Both the strict bound for nonempty $I$ (`det_typeOne_mul_transpose_lt_of_pow_le`, `det_typeOne_mul_transpose_lt`) and the unconditional non-strict bound (`det_typeOne_mul_transpose_le_of_pow_le`, `det_typeOne_mul_transpose_le`) are formalized; see `## Formalization Notes`.
- **Straus's upper bound (Eq. (2))**: Cited from Straus (1976, Theorem 2) and proved directly under standard Lean axioms in `StrausBound.lean` so that Corollary 1.3 is completely self-contained.
- **Section 7 Example (`p = 107`, `q = 2`, `n = 8`)**: Formalized both under the exact coprimality hypothesis $\gcd(r, 214) = 1$ (`weil_example_107`) and for every odd prime $r$ verbatim (`weil_example_107_odd_prime`, handling $r = 107$ via the nonexistence of $8$-Weil numbers in $\mathbb{Z}[\zeta_{107^2}]$).

## Module Map

| Module | Paper Section / Content | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_1902_05195/Defs.lean` | Sections 1 & 3 definitions | `HasUniqueDifference`, `HasUniqueSum`, `IsSymmetric`, `maxUniqueDiffCard`, `maxSymUniqueDiffCard`, `IsSymRep`, `IsTypeOneRowAt`, `IsTypeTwoRowAt`, `IsTypeThreeRow`, `IsCoeffMatrix` |
| `Papers/arxiv_1902_05195/GramVolume.lean` | Section 2 (Result 2.1, Result 2.2, Corollary 2.3) | `det_mul_transpose_eq_prod_infDist_sq`, `det_mul_transpose_fromRows_le`, `det_mul_transpose_le_prod_blocks` |
| `Papers/arxiv_1902_05195/LinearSystem.lean` | Sections 3 & 4 (Set-up, Theorem 4.1) | `exists_coeffMatrix_of_not_hasUniqueDifference`, `prime_dvd_minor_of_isCoeffMatrix`, `exists_nonsingular_submatrix_of_rank` |
| `Papers/arxiv_1902_05195/TypeOneGraph.lean` | Section 5 (Lemma 5.1, Remark 5.2, Lemma 5.3, Corollary 5.4) | `typeOneDigraph`, `exists_typeOneDigraph_pathDecomp`, `typeOneDigraph_toSimpleGraphInclusive_isAcyclic`, `det_typeOnePathFinset_mul_transpose`, `det_typeOne_mul_transpose_lt` |
| `Papers/arxiv_1902_05195/StrausBound.lean` | Section 1 (Eqs. (2) and (4)) | `exists_symmetric_not_hasUniqueDifference_card_le`, `maxSymUniqueDiffCard_le_two_add_mul_logb` |
| `Papers/arxiv_1902_05195/MainTheorem.lean` | Sections 1 & 6 (Theorem 1.2, Corollary 1.3, Eq. (19), parity refinement) | `abs_det_submatrix_le_three_pow`, `hasUniqueDifference_of_card_sdiff_zero_le`, `hasUniqueDifference_of_zero_notMem_of_pow_lt_sq`, `sharpness_maxSymUniqueDiffCard`, `not_forall_prime_two_mul_logb_le_maxSymUniqueDiffCard` |
| `Papers/arxiv_1902_05195/CyclotomicMean.lean` | Section 7 (Eq. (26), Result 7.1) | `zeta`, `cyclotomicInt`, `IsWeilNumber`, `meanSqNorm`, `one_le_meanSqNorm`, `cassels_meanSqNorm_eq_sum` |
| `Papers/arxiv_1902_05195/CyclotomicGalois.lean` | Section 7 Galois/ideal fixation & group-ring kernel | `exists_sign_zeta_mul_zeta_of_frob_pow`, `exists_sum_zeta_of_mem_cyclotomicInt_mul`, `groupRingStar`, `evalCyclotomic`, `evalCyclotomic_eq_zero_iff_cyclotomicInt`, `not_isWeilNumber_eight_of_frob_neg_one` |
| `Papers/arxiv_1902_05195/WeilNumbers.lean` | Section 7 (Theorem 7.2, worked example, non-vacuity) | `weil_field_descent`, `weil_example_107`, `weil_example_107_odd_prime`, `weil_field_descent_nonvacuous` |
