# Formalization of `arXiv:1908.11255v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vishesh Jain, *Quantitative invertibility of random matrices: a
combinatorial perspective* (`arXiv:1908.11255v3`, 2021-09-03; published in *Discrete Analysis*
2021:10, `doi:10.19086/da.27994`, published 2021-09-06).

## Source & Attribution

- **Title**: *Quantitative invertibility of random matrices: a combinatorial perspective*
- **Author(s)**: Vishesh Jain
- **Copyright**: Copyright © 2019–2021 Vishesh Jain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.11255 (`arXiv:1908.11255v3`, submitted 2019-08-29, updated
  2021-09-03); published in *Discrete Analysis* 2021:10 (published 2021-09-06),
  https://doi.org/10.19086/da.27994 (`doi:10.19086/da.27994`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying formalization
  notes below are an AI-generated mathematical formalization adapted from the source paper. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source version: `arXiv:1908.11255v3` (`main.tex`, updated 2021-09-03; published in *Discrete
Analysis* 2021:10, `doi:10.19086/da.27994`, published 2021-09-06; Vishesh Jain, *Quantitative
invertibility of random matrices: a combinatorial perspective*). All item numbers below follow the
compiled numbering of `main.tex` (where `remark` shares the `[theorem]` counter and equations are
numbered globally `(1)`–`(13)`).

All notes below concern minor, localized, and repairable statement adjustments or typographical
slips; every downstream claim in the paper holds under the corresponding adjusted formulations.
Items 1–3 are accompanied by formal counterexamples proved under standard Lean axioms in
`Papers/arxiv_1908_11255/ErrataCounterexamples.lean`.

### 1. Missing `+ 1` exponent term (or upper bound on `α`) in Theorem 1.1 and Theorem 3.2

- **Source location**: Theorem 1.1 (`main.tex:270-278`) and Theorem 3.2 (`main.tex:548-555`).
- **Issue**: Both theorems state the upper bound
  $$\eta \le \bigl(C(\|M\| + \sqrt{n})\alpha^{-1} n^2\bigr)^{-300 \log(\alpha^{-1}) / \log n}$$
  for all $\alpha \ge 2^{-n^{0.001}}$ without an upper bound such as $\alpha \le n^{-2}$. When
  $\alpha = (2C)^{-1}$ is constant and $M = 0$, the factor $\log n$ in the denominator cancels
  against $n^{5/2}$, so the right-hand side converges to the positive constant $(2C)^{-750} > 0$
  as $n \to \infty$, allowing $\eta = (2C)^{-751}$ independent of $n$. However, for i.i.d.
  standard real Gaussian entries $\xi \sim \mathcal{N}(0, 1)$ (centered, unit variance,
  $2$-subgaussian), $\Pr(s_n(N_n) \le \eta) \to 1 > 1/2 = C\alpha$ as $n \to \infty$. The gap
  arises because $J(\beta, n) = 100 \log(\beta^{-1}) / \log n$ with $\beta = \alpha / (2n + 1)$
  (or $\alpha / n$) contributes an additive $+100$ even when $\alpha = \Theta(1)$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_1908_11255.not_main_smoothed_analysis_literal`,
  `Papers.arxiv_1908_11255.not_main_subgaussian_literal`, and
  `Papers.arxiv_1908_11255.exists_gaussian_minSingularValue_le_prob_gt_half`
  (with non-vacuity witnesses `stdRealGaussianComplexLaw_isCenteredUnitVar` and
  `stdRealGaussianComplexLaw_isSubgaussian`, providing a counterexample to the literal claim even
  for asymptotic $n \ge \max(N_0, 2)$ and $\alpha, \eta \in (0, 1)$).
- **Adjusted formulations**:
  - Full range $\alpha \ge 2^{-n^{0.001}}$ with the amended exponent
    $-300\bigl(1 + \log(\alpha^{-1}) / \log n\bigr)$:
    `Papers.arxiv_1908_11255.main_smoothed_analysis` and
    `Papers.arxiv_1908_11255.main_subgaussian`.
  - Exact literal exponent $-300 \log(\alpha^{-1}) / \log n$ under the additional upper bound
    $\alpha \le n^{-2}$ (for Theorem 1.1) or $\alpha \le n^{-1}$ (for Theorem 3.2):
    `Papers.arxiv_1908_11255.main_smoothed_analysis_of_le_inv_sq` and
    `Papers.arxiv_1908_11255.main_subgaussian_of_le_inv_sq`.

### 2. Omitted Markov binomial factor in single-vector row-discarding union bounds

- **Source location**: Proposition 3.14 (`main.tex:704-707`, `main.tex:715-719`) and Equation (6)
  (`main.tex:1097-1105`).
- **Issue**: Passing from the event that at least $n - \lfloor n^{0.1} \rfloor$ rows satisfy
  $|X_i \cdot \boldsymbol{v}'| \le 3\|M\|$ (or $3S(\beta)$) to a probability bound omits the
  binomial factor $\binom{n}{\lfloor n^{0.1}\rfloor}$ counting the choice of discarded rows
  (and `main.tex:707` writes $n^{1/10}$ in place of $n^{1/20}$ from `main.tex:700`). Without the
  binomial factor, the single-vector bound $\Pr(\|M_n \boldsymbol{v}'\|_2 \le 3\|M\| n^{1/20}) \le
  \rho_{3\|M\|,\xi}(\boldsymbol{v}')^{n - n^{0.1}}$ is false.
- **Lean 4 counterexample and formalization**:
  `Papers.arxiv_1908_11255.not_single_vector_markov_without_choose` and
  `Papers.arxiv_1908_11255.threePointComplexLaw_markov_without_choose_gt` (using the centered
  unit-variance $4$-subgaussian $3$-point law `threePointComplexLaw` with $n = 2^{41}$, $M = 0$,
  $M_0 = 1/6$, $\boldsymbol{v}' = e_0$).
- **Adjusted formulations**: `Papers.arxiv_1908_11255.union_bound_subgaussian` (Proposition 3.14)
  and `Papers.arxiv_1908_11255.union_bound_heavy` (Equation (6)) include the explicit factor
  $\binom{n}{\lfloor n^{1/10}\rfloor}$. Because $\binom{n}{\lfloor n^{1/10}\rfloor} = \exp(o(n))$,
  Propositions 3.12, 3.8, 4.13, and 4.8 hold unchanged.

### 3. Planar complex disk-doubling constant in Lemma 3.17 and Lemma 4.15

- **Source location**: Lemma 3.17 (`main.tex:763-789`, specifically `main.tex:782-783`) and
  Lemma 4.15 (`main.tex:1108-1136`, specifically `main.tex:1130-1131`).
- **Issue**: When $|D| = f(\beta)$, the rescaled radius $4\|M\||D|^{-1}$ (respectively
  $4S(\beta)|D|^{-1}$) equals $2 \cdot (2\|M\|f(\beta)^{-1})$ (respectively
  $2 \cdot (2S(\beta)f(\beta)^{-1})$), giving twice the step-$j{+}1$ radius $R_{j+1}$.
  `main.tex:782-783` drops this factor of $2$, while `main.tex:1130-1131` applies the
  one-dimensional doubling bound $\rho_{2R} \le 2\rho_R$ in $\mathbb{C}$. In $\mathbb{C}$, a
  ball of radius $2R$ cannot in general be covered by $2$ balls of radius $R$; for the symmetric
  $4$-point complex law $\frac{1}{4}(\delta_1 + \delta_{-1} + \delta_i + \delta_{-i})$,
  $\rho_{2R} = 4\rho_R > 2\rho_R$.
- **Lean 4 counterexample and formalization**:
  `Papers.arxiv_1908_11255.exists_lawLevyConc_two_mul_gt_two_mul` and
  `Papers.arxiv_1908_11255.fourPointComplexLaw_levyConc_doubling_eq_four` (with non-vacuity
  witnesses `fourPointComplexLaw_isCenteredUnitVar` and `fourPointComplexLaw_isSubgaussian`).
- **Adjusted formulations**: Using the planar $7$-disk covering bound $\rho_{2R} \le 7\rho_R$
  (`lawLevyConc_two_mul_le`, `condGoodLevyConc_two_mul_le`),
  `Papers.arxiv_1908_11255.control_sbp_subgaussian` (Lemma 3.17) and
  `Papers.arxiv_1908_11255.control_sbp_heavy` (Lemma 4.15) establish the upper bound
  $\min\{1 - u/2,\, 8 n^{1/100} 2^{-\ell}\}$. Because the constant factor $8$ is absorbed into
  $n^{-0.09 n}$, Propositions 3.12, 3.8, 4.13, and 4.8 hold unchanged.

### 4. Denominator factor `α` in Corollary 5.5

- **Source location**: Corollary 5.5 (`main.tex:1458-1475`, specifically `main.tex:1460` and
  `main.tex:1468`).
- **Issue**: Applying Theorem 5.4 (`main.tex:1448-1456`) to $\boldsymbol{a}|_{[m]} \in
  \mathbf{B}_{k,s,\ge t}^{\alpha}(m)$ yields $|\mathbf{B}_{k,s,\ge t}^{\alpha}(m)| \le
  (\alpha t)^{s-m} p^{m+s} = (\alpha t p)^s (p / (\alpha t))^m$. The intermediate display at
  `main.tex:1468` omits the factor $\alpha$ in the denominator of $(p / (\alpha t))^m$, writing
  $(p / t)^m$ and concluding $(16C / (\rho\sqrt{M}))^n$ at `main.tex:1460`.
- **Adjusted formulation**: `Papers.arxiv_1908_11255.card_ySet_le_choose` and
  `Papers.arxiv_1908_11255.card_ySet_le` (in `SupportBounds.lean`) retain the factor $\alpha$ in
  the denominator, proving $|\boldsymbol{Y}_{k,s,\rho}^{\alpha}(m)| \le (16 C / (\alpha \rho \sqrt{M}))^n$.
  Because $\alpha \in (0, 1/8]$ is a fixed constant in the proof of Theorem 1.3
  (`main.tex:1476-1483`), the factor $\alpha^{-1}$ is absorbed into the constant $C$ of
  Theorem 1.3 (`Papers.arxiv_1908_11255.counting_continuous`), which holds verbatim.

### 5. Typographical alignment of Remark 4.10 with Definition 4.9

- **Source location**: Remark 4.10 (`main.tex:955-958`), compared with Definition 4.9
  (`main.tex:939-953`) and its application in the proof of Proposition 4.7 (`main.tex:1000`).
- **Issue**: Definition 4.9 takes $\delta_1 \in [0, n]$ as a coordinate-count bound
  ($|\mathrm{supp}(\boldsymbol{x})| \le \delta_1$), and the proof of Proposition 4.7
  (`main.tex:1000`) applies Remark 4.10 to $\textbf{Incomp}(2n^{1-\epsilon}, S(\beta)^{-1})$ with
  $|I^c| \le 2n^{1-\epsilon} = \delta_1$. Remark 4.10 (`main.tex:957`) writes $|I| \le \delta_1 n$
  in place of $|I| \le \delta_1$.
- **Adjusted formulation**: `Papers.arxiv_1908_11255.exists_not_mem_of_mem_complexIncompressibleVectors`
  (in `Defs.lean`) uses the consistent hypothesis $|J| \le \delta_1$, matching Definition 4.9 and
  Proposition 4.7 (`Papers.arxiv_1908_11255.eliminate_poor`).

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, and Appendix A claim in
  `main.tex` (`arXiv:1908.11255v3`, *Discrete Analysis* 2021:10, `doi:10.19086/da.27994`) is
  formalized inside `namespace Papers.arxiv_1908_11255` and proved under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero `sorry`s.
- Four localized, repairable statement adjustments (the missing $+1$ exponent term or upper bound
  on $\alpha$ in Theorems 1.1 and 3.2; the omitted Markov binomial factor in Proposition 3.14 and
  Equation (6); the planar complex disk-doubling factor in Lemmas 3.17 and 4.15; and the factor
  $\alpha$ in the denominator of Corollary 5.5) together with the minor typographical alignment in
  Remark 4.10 are documented in `## Formalization Notes`, with formal disproofs for Items 1–3 in
  `Papers/arxiv_1908_11255/ErrataCounterexamples.lean` and adjusted formulations proved in
  `Defs.lean`, `SupportBounds.lean`, `SubgaussianStrata.lean`, `SubgaussianMain.lean`,
  `SmoothedRichCounting.lean`, `SmoothedRichMain.lean`, and `SmoothedMain.lean`.

## Module Map

All declarations live in concrete submodules under `Papers/arxiv_1908_11255/*.lean` inside
`namespace Papers.arxiv_1908_11255`. Item numbers below match the compiled numbering of `main.tex`
(where `remark` shares the `[theorem]` counter and equations are numbered globally).

| Module | Paper correspondence | Key declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Definitions 2.1, 3.1, 4.9; Lemma 2.5; Remark 4.10 | `complexLevyConc`, `vecLevyConc`, `lawLevyConc`, `IsSubgaussianComplexLaw`, `complexSparseVectors`, `complexCompressibleVectors`, `complexIncompressibleVectors`, `minSingularValue_le_iff_exists_unit` |
| `FourierAntiConc.lean` | Definitions 2.6, 2.9; Lemmas 2.7, 2.10, 2.11 | `IsGoodComplexLaw`, `IsCenteredUnitVarComplexLaw`, `xiNormSq`, `fourierEnergy` |
| `AntiConcentration.lean` | Lemmas 2.3, 2.4 | `exists_anticoncentration_of_hasFiniteNonzeroVar`, `exists_invertibility_single_vector` |
| `Diophantine.lean` | Proposition 2.8 | `refined_diophantine_bound` |
| `FourierDiscretization.lean` | Section 5, Steps 1–3 | `latticeLevelSet`, `exists_gridDiff_of_mem_latticeLevelSet` |
| `SignedZeroSums.lean` | Definition 5.2; Lemma 5.3 | `rkCount`, `rkCount_neg_one_le` |
| `CountingLemma.lean` | Theorem 5.4; Appendix A Claims A.1–A.3 | `badVectors`, `card_badVectors_le` |
| `SupportBounds.lean` | Corollary 5.5; Equation (11) | `xSet`, `ySet`, `card_ySet_le`, `card_xSet_le` |
| `CountingContinuous.lean` | Theorem 1.3 | `counting_continuous` |
| `PermConcentration.lean` | Lemmas 4.2, 4.4 | `perm_linearForm_concentration`, `perm_linearForm_tail_le` |
| `SphereNets.lean` | Sections 3.2 & 4.4 helpers | `exists_net_unitSphere_complex`, `exists_net_sparse_unitSphere_complex`, `eliminate_poor_unconditional`, `eliminate_poor_incompressible` |
| `SubgaussianTools.lean` | Lemma 3.3; Proposition 3.4 | `subgaussian_linearForm_concentration`, `vecLevyConc_add_ge_sub_subgaussian`, `lawLevyConc_add_ge_sub_subgaussian` |
| `HeavyRegularization.lean` | Proposition 4.1; Lemmas 4.5, 4.6 | `condGoodLevyConc_add_ge_sub`, `measureReal_compl_regRowsEvent_le`, `measureReal_opNorm_ge_le_inv` |
| `SmoothedDefs.lean` | Sections 3.2, 4.3, 4.5 | `countingContinuousConst`, `exists_odd_prime_Ioc`, `modPrime_injOn_abs_lt_half`, `poorHeavy`, `richHeavy`, `richHeavyJL`, `approxRichHeavyJL` |
| `SubgaussianStrata.lean` | Lemmas 3.6, 3.9, 3.13, 3.17; Definition 3.11; Propositions 3.7, 3.14 | `exists_subgaussian_opNorm_bound`, `eliminate_poor_subgaussian`, `pigeonhole_subgaussian`, `approximate_jl_subgaussian`, `union_bound_subgaussian`, `control_sbp_subgaussian` |
| `SubgaussianMain.lean` | Propositions 3.8, 3.12, 3.15; Theorem 3.2 | `counting_subgaussian`, `jl_subgaussian`, `eliminate_rich_subgaussian`, `main_subgaussian`, `main_subgaussian_of_le_inv_sq` |
| `SmoothedPoor.lean` | Lemma 4.12; Proposition 4.7 | `invertibility_compressible`, `eliminate_poor` |
| `SmoothedRichCounting.lean` | Lemmas 4.14, 4.15; Proposition 4.16 | `approximate_jl`, `control_sbp_heavy`, `counting_heavy` |
| `SmoothedRichMain.lean` | Equation (6); Propositions 4.8, 4.13 | `union_bound_heavy`, `jl_heavy`, `eliminate_rich` |
| `SmoothedMain.lean` | Theorem 1.1 & non-vacuity | `main_smoothed_analysis`, `main_smoothed_analysis_of_le_inv_sq`, `nonvacuity_main_smoothed_and_subgaussian` |
| `ErrataCounterexamples.lean` | Formal counterexamples and non-vacuity witnesses | `not_main_smoothed_analysis_literal`, `not_main_subgaussian_literal`, `not_single_vector_markov_without_choose`, `exists_lawLevyConc_two_mul_gt_two_mul` |
