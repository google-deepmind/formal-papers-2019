# Which principal components are most sensitive to distributional changes?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies and boundary-case clarifications identified during the formalization of Martin Tveten, *Which principal components are most sensitive to distributional changes?* (`arXiv:1905.06318v1`, `2d_theory_arxiv1.tex`).

### 1. Proposition 1: Factor-of-2 Constant and Negative-Correlation Sign Swap

- **Compiled location**: `arXiv:1905.06318v1`, `2d_theory_arxiv1.tex`, Section 3 (Proposition 1, lines 206–215) and Appendix A (lines 363–378).
- **Source statement**: For $a_{11} = a_{22} = a_{12} = 1$ and $(\mu_1, \mu_2) \ne (0, 0)$, Proposition 1 states that
  $$H_2 > H_1 \iff (\mu_1 - \mu_2)^2 > \mu_1 \mu_2 (4/|\rho| - 2),$$
  and deduces that for all $|\rho| \in (0, 1)$, (ii) $H_2 > H_1$ when $\mu_1 = -\mu_2 = \mu \ne 0$, and (iii) $H_2 < H_1$ when $\mu_1 = \mu_2 = \mu \ne 0$.
- **Discrepancies**:
  1. **Factor-of-2 constant ($4/|\rho| - 2$ vs. $2/|\rho| - 2$)**: In Appendix A (lines 373–375), expanding $(1 + |\rho|)(\mu_1 - \mu_2)^2 > (1 - |\rho|)(\mu_1 + \mu_2)^2$ gives $2|\rho|(\mu_1^2 + \mu_2^2) - 4\mu_1\mu_2 > 0$. Dividing both terms by $2$ and substituting $\mu_1^2 + \mu_2^2 = (\mu_1 - \mu_2)^2 + 2\mu_1\mu_2$ yields
     $$|\rho|(\mu_1 - \mu_2)^2 + \mu_1\mu_2(2|\rho| - 2) > 0 \iff (\mu_1 - \mu_2)^2 > \mu_1\mu_2(2/|\rho| - 2).$$
     At line 374, the $-4\mu_1\mu_2$ term was left undivided, producing $4/|\rho| - 2$ instead of $2/|\rho| - 2$.
  2. **Sign of $\rho < 0$**: As noted at Equation (2) (lines 302–320), when $\rho < 0$ the ordered principal and minor eigenvectors swap ($\mathbf{v}_2 = (-1, 1)^\top/\sqrt{2}$ is dominant and $\mathbf{v}_1 = (1, 1)^\top/\sqrt{2}$ is minor). Consequently, for $\rho < 0$ the projected post-change means exchange roles ($m_1^2 = \frac{1}{2}(\mu_1 - \mu_2)^2$ and $m_2^2 = \frac{1}{2}(\mu_1 + \mu_2)^2$), replacing $\mu_2$ with $-\mu_2$ in the equivalence and reversing conclusions (ii) and (iii).
- **Counterexamples and formal repair (`Papers/arxiv_1905_06318/BivariateSensitivity.lean`)**:
  - `Papers.arxiv_1905_06318.prop_mean_pos_rho_counterexample` proves that at $\rho = 1/2$, $\mu_1 = 4$, $\mu_2 = 1$, $a_{11} = a_{22} = a_{12} = 1$, we have $H_2 > H_1$ (since $(4 - 1)^2 = 9 > 8 = 4 \cdot 1 \cdot (2/(1/2) - 2)$), contradicting $(\mu_1 - \mu_2)^2 > \mu_1\mu_2(4/|\rho| - 2)$.
  - `Papers.arxiv_1905_06318.prop_mean_neg_rho_counterexample` proves that at $\rho = -1/2$, $\mu_1 = \mu_2 = 1$, $a_{11} = a_{22} = a_{12} = 1$, all standing assumptions and $\mu_1 = \mu_2 \ne 0$ hold, yet $H_1 = 0 < H_2$.
  - `Papers.arxiv_1905_06318.prop_mean_general_iff` proves the sharp equivalence valid for all $\rho \in (-1, 1) \setminus \{0\}$:
    $$H_2 > H_1 \iff (\mu_1 - \mathrm{sign}(\rho)\mu_2)^2 > \mathrm{sign}(\rho)\mu_1\mu_2(2/|\rho| - 2),$$
    and `prop_mean_iff_of_pos`, `prop_mean_i`, `prop_mean_ii_of_pos`, and `prop_mean_iii_of_pos` establish the corrected positive-$\rho$ equivalence and special cases.

### 2. Proposition 3(ii): Equality Boundary Curve $a = \sqrt{4\rho^2 - 3}$

- **Compiled location**: `arXiv:1905.06318v1`, `2d_theory_arxiv1.tex`, Section 3 (Proposition 3, lines 228–235) and Appendix A (Equation (7), lines 487–495).
- **Source statement**: For $\mu_1 = \mu_2 = 0$, $a_{12} = 1$, and a single standard-deviation decrease $a \in (0, 1)$, Proposition 3(ii) states that $H_2 < H_1$ in most cases, with the only exception being $|\rho| \in (\sqrt{3}/2, 1)$ and $a \in (0, \sqrt{4\rho^2 - 3})$, where $H_2 > H_1$.
- **Boundary clarification**: On the measure-zero boundary curve $|\rho| \in (\sqrt{3}/2, 1)$ and $a = \sqrt{4\rho^2 - 3}$ (the positive root $a_0$ of the quartic in Equation (7), line 491), the left-hand side of Equation (7) vanishes, so $|\log(c_2^2 / o_2^2)| = |\log(c_1^2 / o_1^2)|$ and hence $H_2 = H_1$ rather than $H_2 < H_1$.
- **Formalization (`Papers/arxiv_1905_06318/BivariateSensitivity.lean`)**:
  - `Papers.arxiv_1905_06318.prop_one_var_decrease_boundary` proves exact equality $H_2 = H_1$ whenever $|\rho| \in (\sqrt{3}/2, 1)$ and $a = \sqrt{4\rho^2 - 3}$.
  - `Papers.arxiv_1905_06318.prop_one_var_decrease_most` proves the strict inequality $H_2 < H_1$ for all $a \in (0, 1)$ with $|\rho| \le \sqrt{3}/2$ or $a > \sqrt{4\rho^2 - 3}$, cleanly separating the equality boundary from the strict-inequality regimes `prop_one_var_decrease_exception`, `prop_one_var_increase`, and the sharp equivalence `prop_one_var_iff`.

## Source & Attribution

- **Title**: *Which principal components are most sensitive to distributional changes?*
- **Author(s)**: Martin Tveten
- **Copyright**: Copyright © 2019 Martin Tveten (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.06318 (`arXiv:1905.06318v1`); arXiv math.ST (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Martin Tveten's preprint *Which principal components are most sensitive to distributional changes?* (`arXiv:1905.06318v1`, `2d_theory_arxiv1.tex`) in Lean 4 inside `namespace Papers.arxiv_1905_06318`.

Given a pre-change distribution $P = \mathcal{N}_D(\mu_0, \Sigma_0)$ and a post-change distribution $Q = \mathcal{N}_D(\mu_1, \Sigma_1)$, the sensitivity of the $j$-th principal component direction $v_j$ (an eigenvector of $\Sigma_0$) is measured by the Hellinger distance $H_j = H(p_j, q_j)$ between the one-dimensional projected marginals $p_j = \mathcal{N}(v_j^\top \mu_0, v_j^\top \Sigma_0 v_j)$ and $q_j = \mathcal{N}(v_j^\top \mu_1, v_j^\top \Sigma_1 v_j)$. For bivariate correlation matrices ($D = 2$), the formalization establishes when the minor principal component ($H_2$) is strictly more sensitive than the leading principal component ($H_1$) across changes in mean, equal variance shifts, single-variance shifts, and correlation shifts.

## Module Map

- `Papers/arxiv_1905_06318/Definitions.lean`: Projection marginal distributions, Hellinger projection sensitivity $H_j \in [0, 1]$ (Definition 1), variance-inversion symmetry (Remarks (i)–(ii)), bivariate covariance matrices $\Sigma_0, \Sigma_1$, ordered eigenvectors/eigenvalues, and closed-form projected moments (Equations (1)–(5)).
- `Papers/arxiv_1905_06318/HellingerEquiv.lean`: Lemma 5, characterizing Hellinger distance ordering for zero-mean normal distributions via $|\log(\sigma_{q_j}^2 / \sigma_{p_j}^2)|$.
- `Papers/arxiv_1905_06318/BivariateSensitivity.lean`: Full proofs of Propositions 1–4, together with the adjusted formulation and counterexamples for Proposition 1 and the boundary equality characterization for Proposition 3(ii) (see `## Formalization Notes`).
- `PaperLib.InformationTheory.FisherInformation.Score.GaussianHellinger`: General closed-form squared Hellinger distance formulas for one-dimensional Gaussian measures `ProbabilityTheory.gaussianReal`.

## Source Correspondence

| Source (`arXiv:1905.06318v1`, `2d_theory_arxiv1.tex`) | Lean Declaration (`Papers.arxiv_1905_06318.*`) |
| --- | --- |
| Definition 1 (Section 2, lines 174–182) | `projectionMarginal`, `projectionSensitivitySq`, `projectionSensitivity`, `projectionSensitivity_nonneg`, `projectionSensitivity_le_one`, `projectionSensitivitySq_eq_closed_form` |
| Remarks (i)–(ii) (Section 2, lines 186–200) | `projectionSensitivity_unit_var_inv` |
| Bivariate setup (Equations (1)–(5), lines 151–172, 300–348) | `bivariatePreCov`, `bivariatePostCov`, `bivariatePostMean`, `posDef_bivariatePreCov`, `posDef_bivariatePostCov`, `bivariatePrincipalEigval`, `bivariateMinorEigval`, `bivariatePrincipalEigvec`, `bivariateMinorEigvec`, `inner_principalEigvec_preCov`, `inner_minorEigvec_preCov`, `inner_principalEigvec_postCov`, `inner_minorEigvec_postCov`, `inner_principalEigvec_postMean_sq`, `inner_minorEigvec_postMean_sq` |
| Lemma 5 (Appendix A, lines 382–422) | `hellinger_lt_iff_abs_log_ratio_lt`, `hellinger_eq_iff_abs_log_ratio_eq`, `bivariateMinorSensitivity_gt_principal_iff_abs_log_ratio`, `bivariateMinorSensitivity_eq_principal_iff_abs_log_ratio` |
| Proposition 1 (Section 3, lines 206–215; Appendix A, lines 363–378) | `prop_mean_general_iff`, `prop_mean_iff_of_pos`, `prop_mean_i`, `prop_mean_ii_of_pos`, `prop_mean_iii_of_pos`, `prop_mean_pos_rho_counterexample`, `prop_mean_neg_rho_counterexample` |
| Proposition 2 (Section 3, lines 218–221; Appendix A, lines 430–440) | `prop_two_var` |
| Proposition 3 (Section 3, lines 228–235; Appendix A, lines 451–495) | `prop_one_var_iff`, `prop_one_var_increase`, `prop_one_var_decrease_exception`, `prop_one_var_decrease_boundary`, `prop_one_var_decrease_most` |
| Proposition 4 (Section 3, lines 239–242; Appendix A, lines 502–524) | `prop_cor_gt`, `prop_cor_lt`, `prop_cor_eq` |

## Scope

- Every mathematical definition, remark, lemma, proposition, and proof in Sections 2, 3, and Appendix A of `arXiv:1905.06318v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- As documented in `## Formalization Notes`, Proposition 1 in `arXiv:1905.06318v1` contains an algebraic factor-of-2 slip ($4/|\rho| - 2$ instead of $2/|\rho| - 2$) and omits the sign swap of the ordered eigenvectors for $\rho < 0$ (both demonstrated with formal counterexamples and repaired in `prop_mean_general_iff`), and Proposition 3(ii) yields exact equality $H_2 = H_1$ on the boundary curve $|\rho| \in (\sqrt{3}/2, 1)$, $a = \sqrt{4\rho^2 - 3}$ (formalized in `prop_one_var_decrease_boundary`).
- Section 4 ("Exploring higher dimensions", lines 244–283) presents a Monte Carlo simulation protocol and empirical percentile figures (`hellinger_summary_D20`, `hellinger_summary_D100`) without mathematical theorem statements, and is outside the scope of this formalization.
