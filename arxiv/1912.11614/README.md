# Generalized Fourier transform applied to fractional derivatives and Quantum Statistics Distributions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

> **Source Paper Attribution (Adapted Work)**
>
> Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, *"Generalized Fourier transform applied to fractional derivatives and Quantum Statistics Distributions"*, `arXiv:1912.11614` (`v1`), <https://arxiv.org/abs/1912.11614>.
> Original paper copyright © 2019 the author(s), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), provided without warranties (see <https://creativecommons.org/licenses/by/4.0/legalcode>).
> Modifications: mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.

## Summary of Refuted Formulas

Two general formulas stated in `arXiv:1912.11614v1` fail on part of their stated parameter domains; both failures are proved as explicit counterexamples in [`ErrataWitnesses.lean`](Papers/arxiv_1912_11614/ErrataWitnesses.lean), and the sharp repaired statements are proved in the main modules:

1. **Full-line half-integer power Fourier transform for negative frequencies (Section II.C, Eq. (19))**: Under symmetric Abel damping $e^{-\epsilon|x|}$ with the principal branch of $x^{n+1/2}$, the full-line integral converges to $2\Gamma(n+\tfrac{3}{2})(ik)^{-n-3/2}$ for $k > 0$ (`tendsto_integral_halfIntPow_pos_freq`), but vanishes for $k < 0$ (`tendsto_integral_halfIntPow_neg_freq`). [`Papers.arxiv_1912_11614.erratum1_halfIntPow_neg_freq_counterexample`](Papers/arxiv_1912_11614/ErrataWitnesses.lean) proves at $n = 0, k = -1$ that the limit is $0 \neq 2\Gamma(\tfrac{3}{2})(-i)^{-3/2}$.
2. **Half-line sinc-power integral for $m = 1$ and even $n \ge 2$ (Section V.A, Eq. (60) & Appendix A, Eq. (A8))**: The general formula stated under $n \ge m \ge 1$ omits the $2l = n$ term and assigns a finite value (e.g., $\tfrac{1}{2}\ln 2$ at $n = 2, m = 1$), whereas $\int_0^\infty \frac{\sin^n x}{x}\,\mathrm{d}x$ diverges to $+\infty$ whenever $n \ge 2$ is even. [`Papers.arxiv_1912_11614.erratum5_halfLine_sinc_div_self_even_nonintegrable`](Papers/arxiv_1912_11614/ErrataWitnesses.lean) proves non-integrability of $\sin^2(x)/x$ on $(0, \infty)$; the valid cases $2 \le m \le n$ and $m = 1$ with odd $n$ are proved in [`SincPowerIntegrals.lean`](Papers/arxiv_1912_11614/SincPowerIntegrals.lean).

## Overview

- **Title**: *Generalized Fourier transform applied to fractional derivatives and Quantum Statistics Distributions*
- **Author**: Cyril Belardinelli
- **arXiv Reference**: `arXiv:1912.11614v1` (`math.GM`, 25 December 2019; source file `Generalized_Fourier_Fresnel.tex`)
- **Formalization Scope & Axioms**: Formalization of Sections I–V and Appendix A of `arXiv:1912.11614v1` inside `namespace Papers.arxiv_1912_11614`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Where the source preprint omits hypotheses, carries typographical slips, or states a formula that fails on part of its parameter range (see `## Summary of Refuted Formulas` and `## Formalization Notes`), the formalization proves the sharp amended statement alongside explicit counterexample witnesses.

## Module Structure

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_1912_11614/Basic.lean) | Preliminaries (Section I & Section II, Eqs. (1)–(5)) | 1D physics-normalized tempered Fourier transform `TemperedDistribution.fourierPhysCLM ℝ ℂ`, derivative/monomial rules (`fourierPhysCLM_iterated_derivCLM`, `fourierPhysCLM_smul_coord_pow`), reflection $x \mapsto -x$, $\Theta(-x)$ (`heavisideNegReal`), $\mathrm{sgn}(x)$ (`sgnDist`), and odd Cauchy principal value distributions (`pvOddTempered`, `pvInvReal`). |
| [`PowerTransforms.lean`](Papers/arxiv_1912_11614/PowerTransforms.lean) | Section II (II.A–II.C, Eqs. (6)–(19)) & Section IV (Eqs. (46)–(47)) | Distributional Fourier transforms of $\Theta(x)$ (`fourierPhysCLM_heavisideReal`), $x^n \Theta(x)$ (`fourierPhysCLM_pow_mul_heavisideReal`), $x^n$ (`fourierPhysCLM_monomial`), $\mathrm{sgn}(x)$ (`fourierPhysCLM_sgnDist`), $\mathrm{pv}(1/x)$ (`fourierPhysCLM_pvInvReal`), Dirichlet's discontinuous integral (`dirichlet_discontinuous_integral`), $x^{-n}$ (`fourierPhysCLM_invPowDist`), distributional derivatives $\frac{\mathrm{d}^m}{\mathrm{d}x^m} x^{-n}$ (`iterated_derivCLM_invPowDist`, `fourierPhysCLM_iterated_derivCLM_invPowDist`), and half-integer powers $x^{n+1/2}$ under symmetric Abel damping (`tendsto_integral_halfIntPow_pos_freq`, `tendsto_integral_halfIntPow_neg_freq`). |
| [`QuantumStatistics.lean`](Papers/arxiv_1912_11614/QuantumStatistics.lean) | Section III (Eqs. (20)–(29)) | Tempered distributions for Fermi–Dirac (`fermiDiracDist`) and Bose–Einstein (`boseEinsteinPV`) weights at inverse temperature $\beta > 0$, the zero-temperature limit $\beta \to \infty$ (`tendsto_fermiDiracDist_atTop`, `tendsto_fourierPhysCLM_fermiDiracDist_atTop`), Mittag-Leffler partial-fraction series (`hasSum_fermiDirac_series`, `hasSum_boseEinstein_series`), and closed-form Fourier transforms (`fourierPhysCLM_fermiDiracDist_eq_series`, `fourierPhysCLM_fermiDiracDist`, `fourierPhysCLM_boseEinsteinPV`). |
| [`FractionalDerivatives.lean`](Papers/arxiv_1912_11614/FractionalDerivatives.lean) | Section IV (Eqs. (30)–(39)) | Fractional derivative multiplier $m_\alpha(k) = (ik)^\alpha$, continuous linear operators on Lizorkin test functions (`lizorkinFracDerivCLM`) and Lizorkin distributions (`lizorkinDistFracDeriv`), semigroup law (`lizorkinDistFracDeriv_comp`), integer-order compatibility (`lizorkinDistFracDeriv_natCast`), and fractional/half-derivatives of $e^{iax}$, $\cos(ax)$, and $\sin(ax)$. |
| [`FractionalExamples.lean`](Papers/arxiv_1912_11614/FractionalExamples.lean) | Section IV (Eqs. (40)–(45), (47)) | Half-derivatives of $\Theta(x)$ (`lizorkinDistFracDeriv_half_heavisideReal`) and $\delta(x)$ (`lizorkinDistFracDeriv_half_delta_zero`), pointwise and away-from-zero distributional derivative of $(\pi x)^{-1/2}\Theta(x)$ (`hasDerivAt_heavisideHalfDerivPos`, `derivCLM_heavisideHalfDerivDist_apply_of_tsupport_subset_Ioi`), constants (`lizorkinDistFracDeriv_constDist`, `tendsto_fourierPhysCLM_constDist_multiplier_zero`), monomials (`fourierPhysCLM_monomialDist`), and pointwise integer derivatives of $x^n$ and $x^{-n}$. |
| [`FractionalFourierSeries.lean`](Papers/arxiv_1912_11614/FractionalFourierSeries.lean) | Section IV.A (Eqs. (48)–(53)) | Periodic extensions `periodicSawtoothDist` and `periodicAbsDist`, pointwise and weak-* Fourier series convergence (`tendsto_sum_sawtoothFourierTerm`, `abs_sum_sawtoothFourierTerm_le`, `tendsto_sum_sawtoothDist`, `hasSum_abs_fourier_series`, `tendsto_sum_periodicAbsDist`), termwise half-derivative identities (`lizorkinDistFracDeriv_half_sawtoothTerm`, `lizorkinDistFracDeriv_half_absCosTerm`), and full periodic weak-* half-derivatives in $\mathcal{Z}'(\mathbb{R}, \mathbb{C})$ (`tendsto_sum_lizorkinDistFracDeriv_half_sawtooth`, `tendsto_sum_lizorkinDistFracDeriv_half_periodicAbs`). |
| [`SincPowerIntegrals.lean`](Papers/arxiv_1912_11614/SincPowerIntegrals.lean) | Section V (V.A) & Appendix A (Eqs. (54)–(61), (A1)–(A8)) | Full-line integrals $\int_{\mathbb{R}} \frac{\sin^n x}{x^m}\,\mathrm{d}x$ (`integral_sin_pow_div_pow_real`, `integral_sin_pow_div_pow_self_real`), Laplace-damped family $F_{n,m}(k)$ and its $m$-th derivative (`iteratedDeriv_laplaceSincPow_eq_sum`, `laplaceSincPow_eq_sum_log`), half-line integrals $\int_0^\infty \frac{\sin^n x}{x^m}\,\mathrm{d}x$ (`integral_Ioi_sin_pow_div_pow_complex`, `integral_Ioi_sin_pow_div_pow_even`, `integral_Ioi_sin_pow_div_pow_odd`, `tendsto_integral_sin_pow_div_self`), and all concrete evaluations in Eqs. (55), (58), and (61). |
| [`ErrataWitnesses.lean`](Papers/arxiv_1912_11614/ErrataWitnesses.lean) | Discrepancy Witnesses | Compiling counterexamples on genuine carriers for the source discrepancies documented in `## Summary of Refuted Formulas` and `## Formalization Notes`. |

## Formalization Notes

All section and equation numbers below refer to the compiled `revtex4` output of `Generalized_Fourier_Fresnel.tex` in Cyril Belardinelli, *"Generalized Fourier transform applied to fractional derivatives and Quantum Statistics Distributions"*, `arXiv:1912.11614v1` (`math.GM`, 25 December 2019).

### 1. Notation and Derivative Typo in Monomial Fourier Identities (Section II, Eqs. (4)–(5))

- **Note**: Eq. (4) prints $\frac{\mathrm{d}^k}{\mathrm{d}k^n}$ where $\frac{\mathrm{d}^n}{\mathrm{d}k^n}$ is intended (and used consistently in Eq. (5) onward).
- **Formalization**: [`fourierPhysCLM_smul_coord_pow`](Papers/arxiv_1912_11614/Basic.lean) proves the exact $n$-th distributional derivative rule $\mathcal{F}[x^n u] = i^n \frac{\mathrm{d}^n}{\mathrm{d}k^n}\mathcal{F}[u]$.

### 2. Improper Convergence of Dirichlet's Integral (Section II.A, Eq. (13))

- **Note**: Because $\frac{\sin(kx)}{x}$ is not Lebesgue-integrable on $\mathbb{R}$ for $k \neq 0$, Eq. (13) holds as the symmetric improper integral $\lim_{R \to \infty} \int_{-R}^R \frac{\sin(kx)}{x}\,\mathrm{d}x = \pi\,\mathrm{sgn}(k)$.
- **Formalization**: [`dirichlet_discontinuous_integral`](Papers/arxiv_1912_11614/PowerTransforms.lean).

### 3. Sign in $\mathcal{F}[x^{-2}]$ (Section II.B, Eq. (15))

- **Note**: Applying Eq. (14) to Eq. (12) yields $\mathcal{F}[x^{-2}](k) = -\pi k\,\mathrm{sgn}(k)$ (matching Eq. (16) at $n = 2$), whereas Eq. (15) omits the leading minus sign.
- **Formalization**: [`fourierPhysCLM_invPowDist`](Papers/arxiv_1912_11614/PowerTransforms.lean) proves the general formula of Eq. (16) for all $n \ge 1$, giving $-\pi k\,\mathrm{sgn}(k)$ at $n = 2$.

### 4. Full-Line Half-Integer Power Fourier Transform at Negative Frequencies (Section II.C, Eqs. (17)–(19))

- **Note**:
  1. Eqs. (17)–(19) print $\lim_{\epsilon \to \infty}$ where the Abel damping limit $\lim_{\epsilon \to 0^+}$ is meant, and the half-line integral requires $-1 < \mathrm{Re}\,\alpha$ (resp. $n \ge -1$ for $\alpha = n + \tfrac{1}{2}$).
  2. Extending $\int_0^\infty x^{n+1/2} e^{-ikx}\,\mathrm{d}x = \Gamma(n+\frac{3}{2})(ik)^{-n-3/2}$ to $(-\infty, \infty)$ under symmetric Abel damping $e^{-\epsilon|x|}$ (with the principal branch $x^{n+1/2} = (-1)^n i |x|^{n+1/2}$ for $x < 0$) doubles the half-line value for $k > 0$ because $(-1)^n i \cdot (-i)^{-n-3/2} = i^{-n-3/2}$, whereas for $k < 0$ the two half-lines cancel because $(-1)^n i \cdot i^{-n-3/2} = -(-i)^{-n-3/2}$, yielding $0$ rather than $2\Gamma(n+\frac{3}{2})(ik)^{-n-3/2}$.
- **Counterexample**: [`erratum1_halfIntPow_neg_freq_counterexample`](Papers/arxiv_1912_11614/ErrataWitnesses.lean) proves at $n = 0, k = -1$ that
  $$\lim_{\epsilon \to 0^+} \int_{-\infty}^\infty x^{1/2} e^{ix - \epsilon|x|}\,\mathrm{d}x = 0 \neq 2\Gamma\!\left(\tfrac{3}{2}\right)(-i)^{-3/2}.$$
- **Amended Formalization**: [`tendsto_integral_halfIntPow_halfLine`](Papers/arxiv_1912_11614/PowerTransforms.lean), [`tendsto_integral_halfIntPow_pos_freq`](Papers/arxiv_1912_11614/PowerTransforms.lean) ($k > 0$), and [`tendsto_integral_halfIntPow_neg_freq`](Papers/arxiv_1912_11614/PowerTransforms.lean) ($k < 0$).

### 5. Lizorkin Domain and Adjoint Multiplier for Fractional Derivatives (Section IV, Eq. (31))

- **Note**: Because $(ik)^\alpha$ ($\alpha \notin \mathbb{N}$) has a branch singularity at $k = 0$, multiplication by $(ik)^\alpha$ does not preserve $\mathcal{S}(\mathbb{R}, \mathbb{C})$ as written in Eq. (31). It acts continuously on the Fourier-flat space $\Psi(\mathbb{R}, \mathbb{C})$, defining $\partial^\alpha$ as a continuous linear automorphism on the Lizorkin test space $\mathcal{Z}(\mathbb{R}, \mathbb{C})$ and its dual $\mathcal{Z}'(\mathbb{R}, \mathbb{C})$ (`PaperLib.Analysis.Distribution.Lizorkin`), with transpose multiplier $(-ik)^\alpha$ on test functions (agreeing with $(-1)^m \partial^m$ for integer orders $m \ge 1$). Because every $\varphi \in \mathcal{Z}(\mathbb{R}, \mathbb{C})$ has vanishing moments of all orders, polynomials and constants vanish identically in $\mathcal{Z}'(\mathbb{R}, \mathbb{C})$ (`toLizorkin_constDist_eq_zero`); for Eq. (43), the non-vacuous $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ frequency-space mechanism—that $(ik)^\alpha \to 0$ as $k \to 0$ for $\alpha > 0$ (unlike $\alpha = 0$, where $(ik)^0 \to 1$) annihilates $\mathcal{F}[c] = 2\pi c\,\delta_0$—is proved directly in [`tendsto_fourierPhysCLM_constDist_multiplier_zero`](Papers/arxiv_1912_11614/FractionalExamples.lean) alongside [`tendsto_fracDerivMultiplier_zero_order_zero`](Papers/arxiv_1912_11614/FractionalExamples.lean).
- **Formalization**: [`lizorkinFracDerivCLM`](Papers/arxiv_1912_11614/FractionalDerivatives.lean), [`lizorkinDistFracDeriv`](Papers/arxiv_1912_11614/FractionalDerivatives.lean), [`lizorkinDistFracDeriv_comp`](Papers/arxiv_1912_11614/FractionalDerivatives.lean), [`lizorkinDistFracDeriv_natCast`](Papers/arxiv_1912_11614/FractionalDerivatives.lean), [`toLizorkin_constDist_eq_zero`](Papers/arxiv_1912_11614/FractionalExamples.lean), and [`tendsto_fourierPhysCLM_constDist_multiplier_zero`](Papers/arxiv_1912_11614/FractionalExamples.lean).

### 6. Missing Frequency Factor $a$ in Second-Iterate Half-Derivatives of $\cos(ax)$ and $\sin(ax)$ (Section IV, Eq. (39))

- **Note**: Applying $\partial^{1/2}$ twice to $\cos(ax)$ and $\sin(ax)$ ($a > 0$) yields $-a\sin(ax)$ and $+a\cos(ax)$ via $\left(\sqrt{a/2}\right)^2 \cdot 2 = a$. Eq. (39) omits the factor $a$ and writes $-\sin(ax)$ and $+\cos(ax)$.
- **Counterexample**: [`erratum2_half_deriv_cos_counterexample`](Papers/arxiv_1912_11614/ErrataWitnesses.lean) and [`erratum2_half_deriv_sin_counterexample`](Papers/arxiv_1912_11614/ErrataWitnesses.lean) evaluate both sides at $a = 2$ against the non-zero Lizorkin test function [`lizorkinBumpFreqTwo`](Papers/arxiv_1912_11614/ErrataWitnesses.lean) $\in \mathcal{Z}(\mathbb{R})$.
- **Amended Formalization**: [`lizorkinDistFracDeriv_half_half_cosPlaneWave`](Papers/arxiv_1912_11614/FractionalDerivatives.lean) and [`lizorkinDistFracDeriv_half_half_sinPlaneWave`](Papers/arxiv_1912_11614/FractionalDerivatives.lean).

### 7. Coefficient and Origin Singularity in $\partial^{1/2}\delta(x)$ (Section IV, Eq. (41))

- **Note**: Differentiating $\partial^{1/2}\Theta(x) = (\pi x)^{-1/2}\Theta(x)$ for $x > 0$ gives $-\frac{1}{2\sqrt{\pi}} x^{-3/2}$ rather than $-\frac{2}{\sqrt{\pi}} x^{-3/2}$ as printed in Eq. (41). Moreover, $x^{-3/2}\Theta(x)$ is not locally integrable at $x = 0$, so globally $\partial^{1/2}\delta = \partial(\partial^{1/2}\Theta)$ holds in $\mathcal{Z}'(\mathbb{R}, \mathbb{C})$ (as a Hadamard finite-part distribution at $0$), agreeing with $-\frac{1}{2\sqrt{\pi}} x^{-3/2}\Theta(x)$ on test functions supported in $(0, \infty)$.
- **Counterexample**: [`erratum3_heaviside_half_deriv_derivative_counterexample`](Papers/arxiv_1912_11614/ErrataWitnesses.lean) proves at $x = 1$ that $\frac{\mathrm{d}}{\mathrm{d}x}(1/\sqrt{\pi x})\big|_{x=1} = -\frac{1}{2\sqrt{\pi}} \ne -\frac{2}{\sqrt{\pi}}$.
- **Amended Formalization**: [`lizorkinDistFracDeriv_half_heavisideReal`](Papers/arxiv_1912_11614/FractionalExamples.lean), [`lizorkinDistFracDeriv_half_delta_zero`](Papers/arxiv_1912_11614/FractionalExamples.lean), [`hasDerivAt_heavisideHalfDerivPos`](Papers/arxiv_1912_11614/FractionalExamples.lean), and [`derivCLM_heavisideHalfDerivDist_apply_of_tsupport_subset_Ioi`](Papers/arxiv_1912_11614/FractionalExamples.lean).

### 8. Omitted $\mathrm{sgn}(k)$ Factor in $\mathcal{F}\!\left[\frac{\mathrm{d}^m}{\mathrm{d}x^m} x^{-n}\right]$ (Section IV, Eq. (46))

- **Note**: Substituting Eq. (16) into $\mathcal{F}\!\left[\frac{\mathrm{d}^m}{\mathrm{d}x^m} x^{-n}\right] = (ik)^m \mathcal{F}[x^{-n}]$ retains the $\mathrm{sgn}(k)$ factor from Eq. (16), which is inadvertently omitted in Eq. (46) (re-appearing correctly after inverse transformation in Eq. (47)).
- **Formalization**: [`fourierPhysCLM_iterated_derivCLM_invPowDist`](Papers/arxiv_1912_11614/PowerTransforms.lean) and [`iterated_derivCLM_invPowDist`](Papers/arxiv_1912_11614/PowerTransforms.lean).

### 9. Lower Summation Index in the Fourier Series of $|x|$ and $\partial^{1/2}|x|$ (Section IV.A, Eqs. (52)–(53))

- **Note**: The odd-harmonic Fourier cosine series of $g(x) = |x|$ on $[-\pi, \pi]$ begins at $n = 0$ (mode $2n + 1 = 1$, term $-\frac{4}{\pi}\cos x$), whereas Eqs. (52) and (53) write $\sum_{n=1}^\infty$, omitting the $n = 0$ mode.
- **Counterexample**: [`erratum4_abs_fourier_series_lower_index_counterexample`](Papers/arxiv_1912_11614/ErrataWitnesses.lean) proves at $x = 0$ that $\frac{\pi}{2} - \frac{4}{\pi}\sum_{n=1}^\infty \frac{1}{(2n+1)^2} = \frac{4}{\pi} \ne |0| = 0$.
- **Amended Formalization**: [`hasSum_abs_fourier_series`](Papers/arxiv_1912_11614/FractionalFourierSeries.lean), [`tendsto_sum_periodicAbsDist`](Papers/arxiv_1912_11614/FractionalFourierSeries.lean), [`lizorkinDistFracDeriv_half_absCosTerm`](Papers/arxiv_1912_11614/FractionalFourierSeries.lean), and [`tendsto_sum_lizorkinDistFracDeriv_half_periodicAbs`](Papers/arxiv_1912_11614/FractionalFourierSeries.lean).

### 10. Convergence Domain and Printed Example in Sinc-Power Integrals (Section V.A, Eqs. (57)–(61) & Appendix A, Eqs. (A1)–(A8))

- **Note**:
  1. For the full-line integrals in Eqs. (57) and (59), absolute (Lebesgue) integrability holds for $2 \le m \le n$; for $m = 1$ and odd $n \ge 1$, the integral converges as an improper integral (proved on $(0, \infty)$ via `tendsto_integral_sin_pow_div_self`, doubling on $\mathbb{R}$ by evenness).
  2. Eqs. (60) and (A8) state the half-line formula for $\int_0^\infty \frac{\sin^n x}{x^m}\,\mathrm{d}x$ with $2l = n$ omitted under $n \ge m \ge 1$. When $m = 1$ and $n \ge 2$ is even, the $2l = n$ term contributes $\frac{1}{2^n}\binom{n}{n/2}\int_0^\infty \frac{\mathrm{d}x}{x}$ and the integral diverges to $+\infty$, whereas the printed formula gives a finite value (e.g., $\tfrac{1}{2}\ln 2$ at $n = 2, m = 1$).
  3. Eq. (61) typesets $\int_0^\infty \frac{\sin^3 x}{x}\,\mathrm{d}x = \frac{\pi}{4}\pi$ with an extra factor of $\pi$ instead of $\frac{\pi}{4}$.
- **Counterexamples**: [`erratum5_halfLine_sinc_div_self_even_nonintegrable`](Papers/arxiv_1912_11614/ErrataWitnesses.lean) and [`erratum6_sin_cube_div_self_typo`](Papers/arxiv_1912_11614/ErrataWitnesses.lean).
- **Amended Formalization**: [`integral_sin_pow_div_pow_real`](Papers/arxiv_1912_11614/SincPowerIntegrals.lean), [`integral_Ioi_sin_pow_div_pow_complex`](Papers/arxiv_1912_11614/SincPowerIntegrals.lean), [`integral_Ioi_sin_pow_div_pow_even`](Papers/arxiv_1912_11614/SincPowerIntegrals.lean), [`integral_Ioi_sin_pow_div_pow_odd`](Papers/arxiv_1912_11614/SincPowerIntegrals.lean), [`tendsto_integral_sin_pow_div_self`](Papers/arxiv_1912_11614/SincPowerIntegrals.lean), and [`tendsto_integral_sin_cube_div_self`](Papers/arxiv_1912_11614/SincPowerIntegrals.lean).

## Source & Attribution

- **Title**: *Generalized Fourier transform applied to fractional derivatives and Quantum Statistics Distributions*
- **Author(s)**: Cyril Belardinelli
- **Copyright**: Copyright © 2019 Cyril Belardinelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1912.11614 (`arXiv:1912.11614v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
