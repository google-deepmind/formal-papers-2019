# New Laplace-Type Integral Transform for Solving Steady Heat-Transfer Problems (`arXiv:1905.06157v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Boundary derivative order in Theorem 1.5 (eq. 21, line 392 of `main.tex`)**:
   In `arXiv:1905.06157v1`, Theorem 1.5 states that for $\alpha > 0$, $n = 1 + [\alpha]$, and suitable $v$,
   $$\Theta\left[{}^{RL}D_t^{\alpha} v(t)\right] = \left(\frac{s}{u}\right)^\alpha \Theta\left[v(t)\right] - \sum_{k=0}^{n-1}\left(\frac{s}{u}\right)^{n-k-1}\frac{d^{k-1}}{dt^{k-1}}I^{n-\alpha}v(0+).$$
   Applying Theorem 1.4 to $g(t) = I_0^{n-\alpha} v(t)$ yields boundary terms $g_0(k) = \lim_{t \to 0^+} \frac{d^k}{dt^k} I_0^{n-\alpha} v(t)$ ($0 \le k \le n - 1$), rather than $\frac{d^{k-1}}{dt^{k-1}} I_0^{n-\alpha} v(0+)$ (and line 402 in the proof likewise prints $\frac{d^n}{dt^n} v(t)$ where $\frac{d^n}{dt^n} g(t)$ is intended).
   - **Right-hand $0+$ limits**: Because `MeasureTheory.riemannLiouvilleIntegral` vanishes identically on $(-\infty, 0]$, two-sided derivatives at $0$ would vanish; accordingly `Papers.arxiv_1905_06157.nlTransform_riemannLiouvilleDerivOrder` formalizes the boundary values using right-hand limits $\lim_{t \to 0^+} \frac{d^k}{dt^k} I_0^{n-\alpha} v(t) = g_0(k)$ (`Tendsto ... (𝓝[>] 0) (𝓝 (g₀ k))`), which strictly preserves non-zero $0+$ boundary data.
   - **Counterexample**: For $\alpha = 3/2$ ($n = 2$), $s = 1$, $u = 1$, and $v(t) = \sqrt{\max(t, 0)} \in A$, we have $I_0^{1/2} v(t) = \Gamma(3/2)\, t$ for $t > 0$, so ${}^{RL}D_t^{3/2} v(t) = 0$ on $(0, \infty)$ and $\Theta[{}^{RL}D_t^{3/2} v](1, 1) = 0$. Meanwhile, $\Theta[v](1, 1) = \Gamma(3/2) > 0$, while $I_0^{3/2} v(0) = 0$ and $I_0^{1/2} v(0) = 0$, so the literal $k - 1$ sum evaluates to $\Gamma(3/2) \ne 0$, whereas the repaired $k$ sum subtracts $\lim_{t \to 0^+} \frac{d}{dt} I_0^{1/2} v(t) = \Gamma(3/2)$ and equals $0$.
   - **Formalization**: `Papers.arxiv_1905_06157.errata_thm5_riemannLiouville_counterexample` verifies the counterexample on `ExpOrderSet`, and `Papers.arxiv_1905_06157.nlTransform_riemannLiouvilleDerivOrder` proves the amended identity in `Papers/arxiv-1905.06157/Fractional.lean`.

## Source & Attribution

- **Title**: *New Laplace-type integral transform for solving steady heat-transfer problem*
- **Author(s)**: Shehu Maitama, Weidong Zhao
- **Copyright**: Copyright © 2019 Shehu Maitama, Weidong Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.06157 (`arXiv:1905.06157v1`); DOI: https://doi.org/10.2298/TSCI180110160M; arXiv math.GM (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every definition, theorem, operational property, and heat-transfer / fractional porous medium application in Shehu Maitama and Weidong Zhao, *New Laplace-type integral transform for solving steady heat-transfer problem* (`arXiv:1905.06157v1`, `main.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_1905_06157` and are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- `LaplaceTransform.realLaplaceTransform` and `LaplaceTransform.laplaceTransform` (`PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier`),
- unilateral Laplace uniqueness `eq_of_laplace_eq_of_continuousOn` (`PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness`),
- Euler Gamma power-function Laplace integrals `integral_exp_neg_mul_rpow_Ioi` (`PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial`), and
- Riemann–Liouville and Caputo fractional integrals and derivatives `MeasureTheory.riemannLiouvilleIntegral`, `MeasureTheory.riemannLiouvilleDerivOrder`, `MeasureTheory.caputoDerivOrder`, and `MeasureTheory.caputoDeriv` (`PaperLib.Analysis.SpecialFunctions.RiemannLiouville`, `PaperLib.Analysis.SpecialFunctions.FractionalDerivative`).

In Theorem 1.5 (eq. 21), the source preprint prints the boundary derivative index as $k - 1$ rather than $k$; the formalization proves the amended statement using right-hand $0+$ limits of order $k$ and provides a concrete counterexample showing why the literal $k - 1$ index fails (see `## Formalization Notes`).

## Module Map

- `Papers/arxiv-1905.06157/Defs.lean` — Exponential-order function set $A$ (`ExpOrderSet`), integrability guard (`NLTransformIntegrable`), the two-parameter transform $\Theta[v](s, u)$ (`nlTransform`, Definition 1.1, eqs. 1–2) and its scaling equivalence (`nlTransform_eq_scaled_integral`), Bromwich vertical-line inversion integrand (`complexInversionIntegrand`, `re_complexInversionIntegrand_mul_eq_bromwich`, eq. 3), causal convolution (`causalConv`, `causalConv_comm`, eq. 12), He's polynomials (`hePoly`, eq. 62), sufficient existence theorem (Theorem 1.1, eqs. 4–7), uniqueness theorem (Theorem 1.2, eqs. 8–10), linearity (Property 1, eq. 23), and exponential shifting with exact evaluations on $\sin(3t)$, $\sin(3t)e^{-4t}$, and $te^{\alpha t}$ (Property 2, eqs. 24–31).
- `Papers/arxiv-1905.06157/Transforms.lean` — Convolution theorem $\Theta[v * w](s, u) = \Theta[v](s, u)\Theta[w](s, u)$ (Theorem 1.3, eqs. 11–13), integer-order derivative rules for $n = 1, 2, 3$ and general $n$ including right-hand $0+$ limit variants (Theorem 1.4, eqs. 14–20), indefinite-integral transform $\Theta[\int_0^t v(\zeta)\,d\zeta](s, u) = \frac{u}{s}\Theta[v](s, u)$ (Property 3, eqs. 32–34), and multiple-shift formula $\Theta[t^n v(t)](s, u) = (-u)^n \frac{d^n}{ds^n}\Theta[v](s, u)$ (Property 4, eqs. 35–40).
- `Papers/arxiv-1905.06157/Fractional.lean` — Power-function and monomial evaluations (`nlTransform_rpow`, `nlTransform_const`, `nlTransform_pow`), Riemann–Liouville fractional integral transform (`nlTransform_riemannLiouvilleIntegral`), repaired Riemann–Liouville fractional derivative formula (`nlTransform_riemannLiouvilleDerivOrder`, Theorem 1.5, eq. 21) with counterexample (`errata_thm5_riemannLiouville_counterexample`), and Caputo fractional derivative formula (`nlTransform_caputoDerivOrder`, `nlTransform_caputoDeriv`, Theorem 1.6, eq. 22).
- `Papers/arxiv-1905.06157/Applications.lean` — Complete transform derivation, solution verification, and uniqueness for Example 1 (lumped convective cooling ODE $-h M v(t) = \rho \Lambda c_p v'(t)$, $v(0) = \beta$, eqs. 41–45), Example 2 (1D heat equation $v_t = 2 v_{xx}$ on $(0, 5)$ with Dirichlet boundary conditions and sinusoidal initial profile, eqs. 46–56), and Example 3 (time-fractional porous medium equation ${}^{C}D_t^\alpha v = D_x(v D_x v)$, $v(x, 0) = x$, via He's polynomials and direct PDE verification for $0 < \alpha < 1$ and $\alpha = 1$, eqs. 57–64).
- `## Formalization Notes` — Statement discrepancy note and counterexample reference for Theorem 1.5.
