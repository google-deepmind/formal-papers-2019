# Bound on FWER for Correlated Normal Distribution (`arXiv:1908.02193v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nabaneet Das and Subir K. Bhandari, *"Bound on FWER for correlated normal distribution"* (`arXiv:1908.02193v2`, *Statistics & Probability Letters* 168, January 2021, 108943).

## Formalization Notes

The notes below record discrepancies identified during formalization of Nabaneet Das and Subir K. Bhandari, *"Bound on FWER for correlated normal distribution"* (`main.tex`, `arXiv:1908.02193v2`).

### 1. Second-Derivative Prefactor ($n / 2$ vs. $n$) and Sign in $a_n(d)$

- **Location in `arXiv:1908.02193v2`**: Section 3.1 (`lines 128, 131, 138, 140`), Section 4.1 (`lines 204, 206, 209, 225, 235`), and Section 6 (`lines 323, 329, 334`).
- **Printed statement**: Equation (2) (`line 128`) states
  $$H''(\rho) = E\!\left[\frac{n}{2}\,\Phi^{n-2}(d)\,\phi(d)\left(a\,G^2(\rho, Z) + b\,G(\rho, Z) + \frac{c\,\Phi(d)}{4\rho(1-\rho)^{3/2}}\right)\right]$$
  with $a = (n - 1)\phi(d) - d\,\Phi(-d)$ (`line 131`).
- **Mathematical correction**: Differentiating $H'(\rho, c) = \mathbb{E}[n\,\Phi(d)^{n-1}\phi(d)\,G(\rho, Z)]$ (`line 121`) with respect to $\rho \in (0, 1)$ using $\Phi'(d) = \phi(d)$, $\phi'(d) = -d\,\phi(d)$, and $\partial G / \partial \rho = \frac{4\rho - 1}{2\rho(1-\rho)}G + \frac{c}{4\rho(1-\rho)^{3/2}}$ yields the outer prefactor $n$ (rather than $n / 2$) and the coefficient
  $$a_n(d) = (n - 1)\phi(d) - d\,\Phi(d) = (n - 1)\phi(d) - d(1 - \Phi(-d)),$$
  which carries $\Phi(d)$ rather than $\Phi(-d)$. The asymptotic approximation $a_n(d) \approx d(n\,\Phi(-d) - 1)$ (`line 204`) still holds because $(n - 1)\phi(d) \sim n\,d\,\Phi(-d)$ as $d \to +\infty$ while $d\,\Phi(d) \sim d$.
- **Formal counterexample & repair**:
  - `Papers.arxiv_1908_02193.deriv2_equicorrelatedAcceptanceProb_two_one_fourth_zero` proves that at $n = 2$, $\rho = 1/4$, and $c = 0$, the exact second derivative is $H_2''(1/4, 0) = 8 / (15\sqrt{15}\,\pi)$.
  - `Papers.arxiv_1908_02193.not_deriv2_eq_printed_secondDeriv_two_one_fourth_zero` proves that the printed integral formula (`lines 128, 131, 138, 140`) at $n = 2$, $\rho = 1/4$, and $c = 0$ is at least $32 / (15\sqrt{15}\,\pi)$ and therefore disagrees with $H_2''(1/4, 0)$.
  - `Papers.arxiv_1908_02193.deriv2_equicorrelatedAcceptanceProb_eq_add_terms` establishes the corrected identity on $(0, 1)$.

### 2. Missing $\sqrt{\rho}$ Factor in the Critical Latent Shift Coefficient $T(\rho)$

- **Location in `arXiv:1908.02193v2`**: Section 4.1 (`lines 189–190`) and Section 6 (`line 295`).
- **Printed statement**: Lines 189–190 state that $z_0 + c\,T(\rho) \to 0$ as $n \to \infty$ where $T(\rho) = 1 / (1 + \sqrt{1 - \rho})$.
- **Mathematical correction**: By definition of $z_0$ (`line 173`), $(c + \sqrt{\rho}\,z_0) / \sqrt{1 - \rho} = d_0(n)$ where $\Phi(-d_0(n)) = 1/n$, so $z_0 = (\sqrt{1 - \rho}\,d_0(n) - c) / \sqrt{\rho}$. Since $c - d_0(n) \to 0$ as $n \to \infty$ and $(1 - \sqrt{1 - \rho}) / \sqrt{\rho} = \sqrt{\rho} / (1 + \sqrt{1 - \rho})$, the exact shift coefficient is
  $$T(\rho) = \frac{\sqrt{\rho}}{1 + \sqrt{1 - \rho}},$$
  which differs from the printed expression by a factor of $\sqrt{\rho}$ for every $\rho \in (0, 1)$.
- **Formal counterexample & repair**:
  - `Papers.arxiv_1908_02193.tendsto_criticalLatentPoint_add_printed_atTop` and `Papers.arxiv_1908_02193.not_tendsto_criticalLatentPoint_add_printed_zero` prove that for every $\rho \in (0, 1)$, $z_0(\rho, c_n, n) + c_n / (1 + \sqrt{1 - \rho})$ diverges to $+\infty$ and does not converge to $0$.
  - `Papers.arxiv_1908_02193.tendsto_criticalLatentPoint_add_mul_shiftSlope` proves $z_0(\rho, c_n, n) + c_n\,\frac{\sqrt{\rho}}{1 + \sqrt{1 - \rho}} \to 0$.

### 3. Finite-$n$ Boundary Non-Concavity at $\rho \to 1^-$ vs. Global Asymptotic Concavity

- **Location in `arXiv:1908.02193v2`**: Section 3 (`lines 77–79`, Corollary 3.1.1 at `lines 90–92`) and Section 5 (`lines 247–248`, Theorem 5.1 at `lines 249–251`).
- **Printed statement**: Theorem 3.1 (`lines 77–79`) states that "as $n \to \infty$, $H''(\rho) \le 0$ and hence $H(\rho)$ asymptotically is a concave function in $[0, 1]$," and Corollary 3.1.1 / Theorem 5.1 deduce finite-$n$ chord-line dominance for large $n$ from concavity on $[0, 1]$.
- **Mathematical correction**: For any fixed finite $n \ge 2$ and threshold $c \in \mathbb{R}$, the first derivative satisfies $\lim_{\rho \to 1^-} H_n'(\rho, c) = +\infty$. Consequently, at every fixed $n \ge 2$, $H_n''(\rho, c)$ takes strictly positive values near $\rho = 1$, $H_n(\cdot, c)$ is never concave on $[0, 1]$, and $\mathrm{FWER}_n(\rho, c)$ strictly exceeds the chord line $\mathscr{L}_n(\rho, Q(c))$ sufficiently close to $\rho = 1$. The precise asymptotic statements are:
  1. $H_n''(\rho, z_{\alpha_n}) \to 0$ uniformly on every compact subinterval $[a, b] \subset (0, 1)$ (and pointwise on $(0, 1)$);
  2. the pointwise limits $H_\infty(\rho) = \mathbf{1}_{\{\rho = 0\}} e^{-\alpha} + \mathbf{1}_{\{\rho > 0\}} \cdot 1$ and $\mathrm{FWER}_\infty(\rho) = \mathbf{1}_{\{\rho = 0\}}(1 - e^{-\alpha})$ are globally concave and convex on $[0, 1]$, respectively;
  3. $\mathrm{FWER}_n(\rho, z_{\alpha_n}) \le \mathscr{L}_n(\rho, \alpha_n)$ holds eventually uniformly on $[0, b]$ for every $b \in [0, 1)$, eventually pointwise at every $\rho \in [0, 1]$, and eventually up to any $+\varepsilon > 0$ uniformly across all of $[0, 1]$.
- **Formal counterexamples & repairs**:
  - `Papers.arxiv_1908_02193.tendsto_deriv_equicorrelatedAcceptanceProb_nhdsLT_one`, `Papers.arxiv_1908_02193.exists_deriv2_equicorrelatedAcceptanceProb_pos`, `Papers.arxiv_1908_02193.exists_gt_fwerChordLine_Ioo`, `Papers.arxiv_1908_02193.not_concaveOn_equicorrelatedAcceptanceProb_Icc`, and `Papers.arxiv_1908_02193.not_convexOn_equicorrelatedFWER_Icc` formalize the finite-$n$ boundary divergence and non-concavity near $\rho = 1$.
  - `Papers.arxiv_1908_02193.tendsto_deriv2_acceptanceProb_criticalValue_on_Icc`, `Papers.arxiv_1908_02193.tendsto_acceptanceProb_criticalValue_and_concaveOn_limit`, `Papers.arxiv_1908_02193.eventually_fwer_criticalValue_le_chordLine_on_Icc`, `Papers.arxiv_1908_02193.eventually_fwer_criticalValue_le_chordLine`, and `Papers.arxiv_1908_02193.eventually_fwer_criticalValue_le_chordLine_add_eps` establish the repaired asymptotic concavity and chord-line bounds.

## Source & Attribution

- **Title**: Bound on FWER for correlated normal distribution
- **Authors**: Nabaneet Das, Subir K. Bhandari (Indian Statistical Institute, Kolkata)
- **Preprint & Publication**: `arXiv:1908.02193v2` (<https://arxiv.org/abs/1908.02193>), published in *Statistics & Probability Letters* Volume 168, January 2021, 108943 (<https://doi.org/10.1016/j.spl.2020.108943>)
- **Source License**: Public domain dedication under **CC0 1.0 Universal** (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>), provided without warranties of any kind (see CC0 1.0 Section 4).
- **Adaptation Notice**: This package contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the TeX source of `arXiv:1908.02193v2`. No endorsement by the original authors is implied.

## Overview & Module Map

All formal declarations live inside `namespace Papers.arxiv_1908_02193` and build directly on `Mathlib`, `TauCeti`, `PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian` (`Matrix.equicorr`), and `PaperLib.Probability.GaussianTail.MillsRatio` (`ProbabilityTheory.gaussianQ`, `ProbabilityTheory.millsRatio`).

| Module | Paper Section | Summary of Formalized Content |
|:--- |:--- |:--- |
| `Papers.arxiv_1908_02193.Model` | Sections 2–3.1 | Positive semidefiniteness of `Matrix.equicorr (Fin n) ρ` on $[0, 1]$ (`posSemidef_equicorr`), canonical centered equicorrelated Gaussian measure (`equicorrelatedGaussian`), independence at $\rho = 0$ (`iIndepFun_eval_equicorrelatedGaussian_zero`), almost-sure equality at $\rho = 1$ (`ae_eq_coord_equicorrelatedGaussian_one`), acceptance probability $H_n(\rho, c)$ and $\mathrm{FWER}_n(\rho, c)$, chord line $\mathscr{L}_n(\rho, a)$, latent-factor representation, and 1D Gaussian mixture integral formula (`equicorrelatedAcceptanceProb_eq_integral_pdf`). |
| `Papers.arxiv_1908_02193.QuantileScaling` | Section 4 | Exact paper $\Theta(\cdot)$ predicate (`IsAsymptoticTheta`), critical values $z_{\alpha_n}$, $c_n^2 = \Theta(\log n)$ (`isAsymptoticTheta_sq_threshold_log`), unit-rate threshold $d_0(n)$, sharp linear shift coefficient $T(\rho) = \sqrt{\rho} / (1 + \sqrt{1 - \rho})$ (`equicorrelatedShiftSlope`), critical latent conditioning point $z_0$ (`tendsto_criticalLatentPoint_add_mul_shiftSlope`), and uniform Gaussian density bounds (`gaussianPDFReal_latent_div_critical_le`). |
| `Papers.arxiv_1908_02193.Derivatives` | Section 3.1 | Parametric differentiation of $H_n(\rho, c)$ to first and second order on $(0, 1)$ (`hasDerivAt_equicorrelatedAcceptanceProb`, `deriv2_equicorrelatedAcceptanceProb_eq_add_terms`), repaired coefficients $a_n(d), b(\rho, d), c(\rho, c, d)$, Stein–Plackett identity (`deriv_equicorrelatedAcceptanceProb_eq_plackett`), and strict monotonicity of $H_n(\cdot, c)$ and $\mathrm{FWER}_n(\cdot, c)$ on $[0, 1]$ (`strictMonoOn_equicorrelatedAcceptanceProb`, `strictAntiOn_equicorrelatedFWER`). |
| `Papers.arxiv_1908_02193.BoundaryBehavior` | Sections 3, 3.1, 5 | Boundary divergence $\lim_{\rho \to 1^-} H_n'(\rho, c) = +\infty$ for fixed $n \ge 2$ (`tendsto_deriv_equicorrelatedAcceptanceProb_nhdsLT_one`), failure of finite-$n$ concavity on $[0, 1]$ (`not_concaveOn_equicorrelatedAcceptanceProb_Icc`, `exists_gt_fwerChordLine_Ioo`), and exact $n = 2, \rho = 1/4, c = 0$ evaluation (`deriv2_equicorrelatedAcceptanceProb_two_one_fourth_zero`). |
| `Papers.arxiv_1908_02193.BonferroniBound` | Sections 3, 5, 7 | Pointwise limits $H_\infty(\rho)$ and $\mathrm{FWER}_\infty(\rho)$ on $[0, 1]$, global concavity/convexity of the limit functions (`concaveOn_asymptoticAcceptanceProb_Icc`, `convexOn_asymptoticFWER_Icc`), eventual chord-line majorization (`eventually_fwer_criticalValue_le_chordLine`, `eventually_fwer_criticalValue_le_chordLine_add_eps`), linear envelope $\alpha_n[n - (n - 1)\rho]$ (`eventually_fwer_criticalValue_le_linearEnvelope`), finite-sample Bonferroni control (`equicorrelatedFWER_bonferroniThreshold_le`), asymptotic Bonferroni bound $\alpha(1 - \rho)$ (`eventually_equicorrelatedFWER_bonferroniThreshold_lt`, `eventually_equicorrelatedFWER_bonferroniThreshold_le_add_eps`), and Table 1 parameter specializations (`bonferroni_table1_benchmark`). |
| `Papers.arxiv_1908_02193.QuantileJacobian` | Sections 4.1, 6 | Quantile change-of-variables identity $u = n\,Q(d)$ (`integral_Ioi_shift_one_eq_integral_Ioo`) and uniform $L^1$ decay of weighted second-derivative moments on compact subintervals $[a, b] \subset (0, 1)$ (`tendstoUniformlyOn_secondMoment_integral_abs_zero`). |
| `Papers.arxiv_1908_02193.AppendixEstimates` | Section 6 | Lemma 6.1 (`tendsto_equicorrelatedSecondTerm3_on_Icc`, `tendsto_equicorrelatedSecondTerm2_on_Icc`) and Lemma 6.2 (`tendsto_equicorrelatedSecondCoeffA_approx_error_on_Icc`). |
| `Papers.arxiv_1908_02193.Concavity` | Sections 3, 4.1 | Bernstein score kernel $f_n(u) = n(nu - 1)(1 - u)^{n-2}$, Case 1 / Case 2 decomposition, Theorem 3.1 (`tendsto_deriv2_acceptanceProb_criticalValue_on_Icc`, `tendsto_deriv2_acceptanceProb_criticalValue`), and global limit concavity/convexity (`tendsto_acceptanceProb_criticalValue_and_concaveOn_limit`). |

## Scope

- Every theoretical definition, lemma, theorem, and corollary in `main.tex` (`arXiv:1908.02193v2`) is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- Section 7 (`Table 1`) presents empirical Monte Carlo simulation estimates ($\widehat{\mathrm{FWER}}$ from $10{,}000$ replications at $n = 10{,}000$); the deterministic theoretical upper bounds $\alpha(1 - \rho)$ and finite-sample Bonferroni guarantees at the Table 1 parameter values are proved in `bonferroni_table1_benchmark`, whereas the random Monte Carlo empirical numbers themselves are non-theorem simulation outputs and are not formalized.
- Three mathematical discrepancies in the printed preprint (`arXiv:1908.02193v2`) are documented with formal counterexamples and amended theorems in `## Formalization Notes`.
