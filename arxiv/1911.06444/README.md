# Bounds to the Normal Approximation for Linear Recursions with Two Effects

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mongkhon Tuntapthai, *Bounds to the Normal Approximation for Linear Recursions with Two Effects* (`arXiv:1911.06444v1`, 2019-11-14).

## Formalization Notes

The notes below record two statement discrepancies in Mongkhon Tuntapthai, *Bounds to the Normal Approximation for Linear Recursions with Two Effects* (`arXiv:1911.06444v1`, 2019-11-14), together with their formal counterexamples and repairs.

### 1. Typographical Noise Term in $\Gamma_{Y,\Lambda,n}$ (Section 3, Proof of Theorem 1.4)

- **Source location**: `main.tex`, Section 3 (proof of Theorem 1.4), line 836.
- **Note**: In the decomposition $\widetilde{Z}_{n+1} = r_{X,n} U_{X,n+1} + r_{Y,n} U_{Y,n+1} + \Gamma_n$ with $\Gamma_n = \Gamma_{X,\Delta,n} + \Gamma_{Y,\Lambda,n}$ (lines 820–837), the second perturbation term is printed as
  $$\Gamma_{Y,\Lambda,n} = \frac{\sigma_{Y,n}}{\sigma_{n+1}}\left(\frac{\Delta_n - E\Delta_n}{\sigma_{Y,n}}\right) = \frac{\Delta_n - E\Delta_n}{\sigma_{n+1}},$$
  repeating $\Delta_n - E\Delta_n$ instead of the second-effect perturbation $\Lambda_n - E\Lambda_n$ appearing in line 821.
- **Counterexample and formalization**:
  - `gammaTermYPrinted` and `gammaSumPrinted` in [`Papers/arxiv_1911_06444/ErrataCounterexamples.lean`](Papers/arxiv_1911_06444/ErrataCounterexamples.lean) model the literal formula on line 836.
  - `erratum1_printed_decomposition_iff` proves that the identity on line 824 holds with `gammaSumPrinted` if and only if $\Delta_n - E\Delta_n = \Lambda_n - E\Lambda_n$.
  - `erratum1_counterexample` constructs an explicit two-effect recursion system satisfying all standing hypotheses of Theorem 1.4 for which the decomposition identity fails at $n = 0$ when using `gammaSumPrinted`.
  - `gammaTermY` and `gammaSum` in [`Papers/arxiv_1911_06444/Defs.lean`](Papers/arxiv_1911_06444/Defs.lean) define $\Gamma_{Y,\Lambda,n} = (\Lambda_n - E\Lambda_n)/\sigma_{n+1}$, and `stdize_twoEffectSum_succ_eq` proves the decomposition unconditionally.

### 2. Step-Index Shift in Lemma 2.2 (Section 2)

- **Source location**: `main.tex`, Section 2, Lemma 2.2, lines 537–548.
- **Note**: Lemma 2.2 is printed with the same index $n$ on both sides for all $n \ge 1$:
  $$\|\mathcal{L}(U_n) - \mathcal{L}(U_n^*)\|_1 \le \|\mathcal{L}(\widetilde{X}_n) - \mathcal{L}(\widetilde{X}_n^*)\|_1 + \|\mathcal{L}(\widetilde{Y}_n) - \mathcal{L}(\widetilde{Y}_n^*)\|_1.$$
  By definition (lines 522–533), $U_{n+1} = U_{X,n+1} + U_{Y,n+1}$ is the normalized linear combination of the independent copies $(X_{n,i})_{i=1}^k$ and $(Y_{n,j})_{j=1}^\ell$ of $X_n$ and $Y_n$. Accordingly, the proof in lines 574–659 and the citation in Section 3 (line 759) establish the bound with $U_{n+1}$ on the left-hand side and $(\widetilde{X}_n, \widetilde{Y}_n)$ on the right-hand side for all $n \ge 0$.
- **Counterexample and formalization**:
  - `erratum2_boundLU_counterexample` in [`Papers/arxiv_1911_06444/ErrataCounterexamples.lean`](Papers/arxiv_1911_06444/ErrataCounterexamples.lean) constructs a two-effect linear recursion system satisfying all standing hypotheses of Theorem 1.4 in which $X_0, Y_0$ are symmetric Rademacher ($\pm 1$) and $X_1, Y_1$ are centered Gaussian: at $n = 1$, $\widetilde{X}_1, \widetilde{Y}_1 \sim \mathcal{N}(0,1)$ are fixed points of the zero-bias map (so the printed right-hand side is $0$), whereas $U_1$ is a symmetric discrete sum of four independent Rademacher variables (not Gaussian, so $W_1(\mathcal{L}(U_1), \mathcal{L}(U_1^*)) > 0$).
  - `bound_uNext_zeroBias` in [`Papers/arxiv_1911_06444/MainTheorem.lean`](Papers/arxiv_1911_06444/MainTheorem.lean) proves the intended index-shifted inequality
    $$W_1(\mathcal{L}(U_{n+1}), \mathcal{L}(U_{n+1}^*)) \le W_1(\mathcal{L}(\widetilde{X}_n), \mathcal{L}(\widetilde{X}_n^*)) + W_1(\mathcal{L}(\widetilde{Y}_n), \mathcal{L}(\widetilde{Y}_n^*))$$
    for all $n \ge 0$.

## Source & Attribution

- **Title**: *Bounds to the Normal Approximation for Linear Recursions with Two Effects*
- **Author(s)**: Mongkhon Tuntapthai
- **Copyright**: Copyright © 2019 Mongkhon Tuntapthai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1911.06444 (`arXiv:1911.06444v1`); arXiv math.PR (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, including Goldstein's single-effect normal approximation theorem (Theorem 1.3), the two-effect normal approximation theorem (Theorem 1.4), all auxiliary ratio and moment bounds (Section 2 and Section 3), an explicit non-Gaussian joint non-vacuity construction, and counterexamples and repairs for two statement discrepancies in the preprint (see `## Formalization Notes`). All declarations live in namespace `Papers.arxiv_1911_06444`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_1911_06444/Defs.lean`](Papers/arxiv_1911_06444/Defs.lean) | Hierarchical recursion predicates (`IsApproxLinearRecursion`, `HasLinearLimit`, `LinearRecursionCond1`, `LinearRecursionCond2`, `IndepTwoRecursions`), standardized variables (`stdize`), two-effect ratios (`rRatioX`, `rRatioY`), Stein comparison variables (`uTermX`, `uTermY`, `uNext`, `uSeq`, `gammaTermX`, `gammaTermY`, `gammaSum`, `betaTerm`), and the decomposition of $\widetilde{Z}_{n+1}$. |
| [`Papers/arxiv_1911_06444/SteinZeroBiasBridge.lean`](Papers/arxiv_1911_06444/SteinZeroBiasBridge.lean) | Cubic zero-bias $1$-Wasserstein stability (`wassersteinEDist_one_zeroBiasMeasure_cubic_perturbation`), $1$-Wasserstein zero-bias contraction for normalized independent linear combinations (`wassersteinEDist_one_linear_comb_zeroBiasMeasure_le`), $1$-Wasserstein to $L^1(\mathbb{R})$ CDF distance bound (`integral_abs_cdf_sub_le_of_wassersteinEDist_one_le`), geometric recurrence solver (`geometric_recurrence_bound`), and strict contraction $\varphi_a < 1$ when $a$ has at least two nonzero coordinates (`phiCoeff_lt_one_of_hasLinearLimit`). |
| [`Papers/arxiv_1911_06444/AuxiliaryBounds.lean`](Papers/arxiv_1911_06444/AuxiliaryBounds.lean) | Variance positivity (`variance_pos_of_cond1`, `variance_twoEffectSum_pos_of_cond1`), Lemma 2.1 ratio bounds for $\lvert r_{X,n}^p - 1\rvert$ and $\lvert r_{Y,n}^p - 1\rvert$ (`bound_rRatioX_pow_sub_one`, `bound_rRatioY_pow_sub_one`), ratio bound for $\sigma_{X,n}/\sigma_{X,n+1}$ (`bound_std_X_div_succ`), second and fourth moment bounds for $\Gamma_{X,\Delta,n}$ and $\Gamma_{Y,\Lambda,n}$ (`bound_gammaTermX_sq`, `bound_gammaTermY_sq`, `bound_gammaTermX_fourth`, `bound_gammaTermY_fourth`), and second and fourth moment bounds for $U_{X,n+1}$ and $U_{Y,n+1}$ (`integral_uTermX_sq_le_one`, `integral_uTermY_sq_le_one`, `bound_uTermX_fourth`, `bound_uTermY_fourth`). |
| [`Papers/arxiv_1911_06444/GoldsteinSingle.lean`](Papers/arxiv_1911_06444/GoldsteinSingle.lean) | Single-effect geometric normal approximation (Theorem 1.3, Goldstein 2004) in zero-bias $1$-Wasserstein distance (`goldstein_single_effect_zeroBias`), Gaussian $1$-Wasserstein distance (`goldstein_single_effect_wasserstein`), and $L^1(\mathbb{R})$ CDF distance (`goldstein_single_effect_cdf`). |
| [`Papers/arxiv_1911_06444/MainTheorem.lean`](Papers/arxiv_1911_06444/MainTheorem.lean) | Index-corrected Lemma 2.2 zero-bias $1$-Wasserstein bound for $U_{n+1}$ (`bound_uNext_zeroBias`), exponential decay of the Stein remainder $\beta_n$ (`bound_betaTerm`), and Theorem 1.4 two-effect geometric normal approximation in zero-bias $1$-Wasserstein distance (`two_effect_normal_approx_zeroBias`), Gaussian $1$-Wasserstein distance (`two_effect_normal_approx_wasserstein`), and $L^1(\mathbb{R})$ CDF distance (`two_effect_normal_approx_cdf`). |
| [`Papers/arxiv_1911_06444/NonVacuityWitness.lean`](Papers/arxiv_1911_06444/NonVacuityWitness.lean) | Explicit probability space and non-Gaussian binary-tree recursion system (`exists_nonvacuous_twoEffect_system`) jointly satisfying all standing hypotheses of Theorem 1.4. |
| [`Papers/arxiv_1911_06444/ErrataCounterexamples.lean`](Papers/arxiv_1911_06444/ErrataCounterexamples.lean) | Formal characterization and explicit counterexamples (`erratum1_printed_decomposition_iff`, `erratum1_counterexample`, `erratum2_boundLU_counterexample`) for the two source discrepancies documented in `## Formalization Notes`. |

## Source-to-Lean Correspondence

- **Section 1, Conditions 1.1 and 1.2**: `LinearRecursionCond1` and `LinearRecursionCond2` in [`Papers/arxiv_1911_06444/Defs.lean`](Papers/arxiv_1911_06444/Defs.lean); strict contraction $\varphi_a < 1$ proved in `phiCoeff_lt_one_of_hasLinearLimit` in [`Papers/arxiv_1911_06444/SteinZeroBiasBridge.lean`](Papers/arxiv_1911_06444/SteinZeroBiasBridge.lean).
- **Section 1, Theorem 1.3**: `goldstein_single_effect_zeroBias`, `goldstein_single_effect_wasserstein`, and `goldstein_single_effect_cdf` in [`Papers/arxiv_1911_06444/GoldsteinSingle.lean`](Papers/arxiv_1911_06444/GoldsteinSingle.lean).
- **Section 1, Theorem 1.4**: `two_effect_normal_approx_zeroBias`, `two_effect_normal_approx_wasserstein`, and `two_effect_normal_approx_cdf` in [`Papers/arxiv_1911_06444/MainTheorem.lean`](Papers/arxiv_1911_06444/MainTheorem.lean).
- **Section 2, Lemma 2.1**: `bound_rRatioX_pow_sub_one` and `bound_rRatioY_pow_sub_one` in [`Papers/arxiv_1911_06444/AuxiliaryBounds.lean`](Papers/arxiv_1911_06444/AuxiliaryBounds.lean).
- **Section 2, Lemma 2.2**: `bound_uNext_zeroBias` in [`Papers/arxiv_1911_06444/MainTheorem.lean`](Papers/arxiv_1911_06444/MainTheorem.lean) (see `## Formalization Notes` for the index shift between $U_{n+1}$ and $(\widetilde{X}_n, \widetilde{Y}_n)$).
- **Section 3, Decomposition and Remainder Decay (Equations (3.1)–(3.3))**: `stdize_twoEffectSum_succ_eq` in [`Papers/arxiv_1911_06444/Defs.lean`](Papers/arxiv_1911_06444/Defs.lean), `integral_abs_cdf_sub_le_of_wassersteinEDist_one_le` and `wassersteinEDist_one_zeroBiasMeasure_cubic_perturbation` in [`Papers/arxiv_1911_06444/SteinZeroBiasBridge.lean`](Papers/arxiv_1911_06444/SteinZeroBiasBridge.lean), moment bounds in [`Papers/arxiv_1911_06444/AuxiliaryBounds.lean`](Papers/arxiv_1911_06444/AuxiliaryBounds.lean), and `bound_betaTerm` in [`Papers/arxiv_1911_06444/MainTheorem.lean`](Papers/arxiv_1911_06444/MainTheorem.lean).
