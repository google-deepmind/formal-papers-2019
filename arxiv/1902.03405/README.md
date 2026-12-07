# Formalization of `arXiv:1902.03405`: A New Class of Special Functions for Multiple Proportional-Delay Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Canonical carriers**: Analytic, measure-theoretic, and differential-equation objects use Mathlib's `Complex`, `ContDiff`, `HasDerivAt`, `DifferentiableOn`, `MeasureTheory`, `Polynomial.genLaguerre`, `Real.upperIncompleteGamma`, and reusable `PaperLib` special-function, fractional-calculus, and Laplace/Bromwich/Lerch transform theories.
- **Constructive & analytic proofs**: Spectral-gap bounds for retarded characteristic quasipolynomials, Laplace inversion via right-half-plane Bromwich contours, Lerch uniqueness for Duhamel variation of constants, weighted Banach contraction for time-dependent DDEs, and nonlinear bootstrap stability are proved under standard Lean axioms.
- **Concrete non-degenerate witnesses**: Every major section includes explicit instantiated witnesses (`kummerU_witness`, `genLaguerre_two_kummerM_witness`, `djm_geometric_witness`, `witness_n1_nonlinear_djm_rectangle`, `linear_frozen_witness_n2`, `witness_n2_cor_4_1`, `witness_n1_dde_and_bounds`, `witness_n1_half_fractional_dde_and_bounds`) ensuring hypotheses are jointly inhabited on genuine objects.

The notes below record four statement discrepancies encountered while formalizing J. Patade and S. Bhalekar, *"A new class of special functions arising from the solution of differential equations involving multiple proportional delays"* (`arXiv:1902.03405`, dated `2019-02-09`, source `main.tex`). Each entry records the exact source location, a compiling Lean counterexample satisfying all standing and stated assumptions, and the sharp amended theorem proved in Lean.

---

### 1. Section 3, Theorem 3.1 (`main.tex:143--150`): Missing Rectangle Invariance Hypothesis

- **Source location**: Section 3, Theorem 3.1 (`main.tex:143--150`).
- **Note**: Theorem 3.1 assumes continuity, boundedness $|f| \le M$, and the coordinatewise Lipschitz condition only on the bounded rectangle $R = [0, b] \times \prod_{i=0}^n [-\delta_i, \delta_i]$, without an invariance condition keeping the Daftardar–Gejji–Jafari (DJM) partial sums inside $\prod_{i=0}^n [-\delta_i, \delta_i]$ on $[0, b]$ (and without specifying the initial value $y(0) \in [-\delta_i, \delta_i]$ consistently with $R$; the proof also writes $\sum_{i=0}^n L_i$ in the denominator at `main.tex:186--187`, which vanishes when $L_i = 0$). Without an invariance condition or global strip hypotheses, the DJM partial sums can leave $[-\delta_i, \delta_i]$ at the first step and diverge.
- **Lean counterexamples** ([`NonlinearExistence.lean`](Papers/arxiv_1902_03405/NonlinearExistence.lean)):
  - `thm_3_1_counterexample_blowup` and `not_thm_3_1_uniform_convergence`: for $n = 1$, $q = (1, 1/2)$, $b = 1$, $y(0) = 1/2$, $\delta = (1, 1)$ ($|y(0)| < \delta_i$), $M = 257$, $L = (1/2, 1/2)$ ($L_i > 0$), and $f(x, v) = 256 + (v_0 + v_1) / 2 + (\max(v_0 - 1, 0))^2$, all stated hypotheses hold on $[0, 1] \times [-1, 1]^2$, yet $y_m(x) \ge 2^{2 \cdot 2^m + m + 2} (x - 1/2)^{2^m - 1}$ for all $m \ge 1$ and $x \in [1/2, 1]$, so the DJM series diverges at $x = 1$.
- **Amended theorems** ([`NonlinearExistence.lean`](Papers/arxiv_1902_03405/NonlinearExistence.lean)):
  - `rectInvarianceBound` defines the sharp bound $M b$ (if $\sum L_i = 0$) or $(M / \sum L_i)(e^{(\sum L_i) b} - 1)$ (if $\sum L_i > 0$).
  - Under $|y(0)| + \mathrm{rectInvarianceBound}(M, \sum L_i, b) \le \delta_i$, `djm_rectangle_uniform_convergence` and `existsUnique_proportionalDelaySol_on_rectangle` prove uniform convergence, existence, and Grönwall uniqueness on $[0, b]$ (with standing-delay specializations `djm_rectangle_uniform_convergence_standing`, `existsUnique_proportionalDelaySol_on_rectangle_standing`).
  - Under global strip hypotheses on $[0, b] \times \mathbb{R}^{n+1}$, `djm_global_uniform_convergence` and `existsUnique_proportionalDelaySol_global` establish the same conclusions without external rectangle invariance bounds.

---

### 2. Section 4, Theorem 4.1 (`main.tex:209--221`): Strict Perturbation Inequality and Missing Local Lipschitzness

- **Source location**: Section 4, Theorem 4.1 (`main.tex:209--221`).
- **Note**:
  1. The delay-perturbation hypothesis is written with strict inequality ($<$) on $[x_0, x_0 + c)$, which fails at $x = x_i = x_0$ where both sides equal $0$ (`0 < 0` is false for every system).
  2. Even after replacing $<$ by $\le$, assuming only continuity of $g$ and Lyapunov stability of the frozen equation at $y^*$ without a local Lipschitz (or uniqueness) hypothesis allows non-unique solutions to bifurcate from the equilibrium on $[x_0, \bar x)$, giving a counterexample to Lyapunov stability on every finite interval $[x_0, \bar x)$.
- **Lean counterexamples** ([`Stability.lean`](Papers/arxiv_1902_03405/Stability.lean)):
  - `not_thm_4_1_literal_strict_lt`: evaluating the literal strict-$<$ inequality at $x = x_i = t_0$ yields $0 < 0$, making the literal hypothesis uninhabitable.
  - `thm_4_1_counterexample_non_lipschitz` (with `nonLipschitzG`, `nonLipschitzTau`, `nonLipschitzSol`): taking $g(u_0, u_1) = \sqrt{|u_0 - u_1|}$ and $\tau_1(x) = x$, $g$ is continuous with $g(0, 0) = 0$, the frozen system ($\tau \equiv 0$, i.e. $y' = 0$) is Lyapunov stable (`IsLyapunovStable`) at $0$, and the non-strict ($\le$) perturbation inequality holds universally for every initial value $y_0 \in \mathbb{R}$ and every solution $y$ on $[0, 1)$, yet $u(x) = (x / 2)^2$ ($x > 0$), $u(x) = 0$ ($x \le 0$) solves the time-dependent DDE from $u(0) = 0$, giving a counterexample to `IsLyapunovStableOn` on $[0, \bar x)$ for every $\bar x > 0$.
- **Amended theorems** ([`Stability.lean`](Papers/arxiv_1902_03405/Stability.lean)):
  - `repaired_thm_4_1_comparison`: under local Lipschitzness of $g$ near $y^*$, continuous nonnegative delays $\tau$ on $[t_0, t_0 + c)$, Lyapunov stability of the frozen equation, and the non-strict ($\le$) perturbation bound on $[t_0, \bar x_{\max})$, finite-horizon Lyapunov stability holds in the sense that every tolerance $\delta_\varepsilon > 0$ admits $\bar x > t_0$ and $\delta > 0$ keeping solutions within $\delta_\varepsilon$ on $[t_0, \bar x)$.
  - `repaired_thm_4_1_fixed_horizon`: directly establishes fixed-horizon Lyapunov stability `IsLyapunovStableOn` on $[t_0, t_0 + c / 2)$ from local Lipschitzness of $g$ at equilibrium $y^*$ and continuous nonnegative delays on $[t_0, t_0 + c)$.

---

### 3. Section 4, Corollary 4.1 (`main.tex:223--226`): Index Omission and Missing $C^1$ Regularity

- **Source location**: Section 4, Corollary 4.1 (`main.tex:223--226`).
- **Note**:
  1. The definition $a_i = \partial_i f$, $i = 1, 2, \dots, n$ contains a typographical name $f$ for $g$ and omits $i = 0$ even though the characteristic expression $\lambda - \sum_{i=0}^n a_i e^{-\lambda \tau_i^*}$ sums from $i = 0$ (with $\tau_0^* = 0$). Leaving $a_0$ unconstrained allows the frozen equation to be unstable even when all characteristic roots have negative real part.
  2. Evaluating coordinate partial derivatives $\partial_i g(y^*)$ at equilibrium $y^*$ without $C^1$ (or local Lipschitz) regularity permits non-uniqueness and instability on every $[0, \bar x)$ even when $\tau \equiv 0$.
- **Lean counterexamples** ([`LinearDelayStability.lean`](Papers/arxiv_1902_03405/LinearDelayStability.lean)):
  - `not_cor_4_1_non_c1_axis_partials` (with `corNonC1G`, `corNonC1Sol`): $g(u_0, u_1) = -2 u_0 + \sqrt{\min(|u_0|, |u_1|)}$ is continuous, vanishes at $(0, 0)$, has both coordinate partial derivatives $(-2, 0)$ at $(0, 0)$, and has unique characteristic root $-2 < 0$, yet `corNonC1Sol` ($((1 - e^{-x})/2)^2$ for $x > 0$, $0$ for $x \le 0$) solves the $\tau \equiv 0$ equation from $0$, giving a counterexample to `IsLyapunovStableOn` on $[0, \bar x)$ for every $\bar x > 0$.
  - `not_cor_4_1_missing_zero_index_frozen`: $g(u_0, u_1) = u_0$ ($C^\infty$, $g(0, 0) = 0$) satisfies $a_1 = \partial_1 g(0, 0) = 0$ while unconstrained $a_0 = -1$ places the characteristic root at $-1 < 0$, yet the frozen equation $y' = y$ fails both `IsLyapunovStable` and `IsAsympStable`.
- **Amended theorems** ([`LinearDelayKernel.lean`](Papers/arxiv_1902_03405/LinearDelayKernel.lean), [`LinearDelayStability.lean`](Papers/arxiv_1902_03405/LinearDelayStability.lean)):
  - `isAsympStable_frozen_of_contDiffAt`: proves asymptotic stability (`IsAsympStable`) of the frozen nonlinear equation under $g(y^*, \dots, y^*) = 0$, $C^1$ regularity at $y^*$, $\tau_i(t_0) \ge 0$, and negative real part for all roots of $\lambda - \sum_{i=0}^n \partial_i g(y^*) e^{-\lambda \tau_i^*} = 0$ (with $\tau_0^* = 0$), via spectral-gap bounds, Bromwich kernel decay, Lerch-uniqueness Duhamel representation, and an exponential bootstrap argument.
  - `repaired_cor_4_1_comparison`: establishes finite-horizon comparison stability ($\forall \delta_\varepsilon > 0, \exists \bar x > t_0, \exists \delta > 0$) for the time-dependent system under $g(y^*, \dots, y^*) = 0$, $C^1$ regularity at $y^*$, continuous nonnegative delays, spectral negativity, and the non-strict perturbation bound.
  - `repaired_cor_4_1_fixed_horizon`: directly establishes fixed-horizon Lyapunov stability `IsLyapunovStableOn` on $[t_0, t_0 + c / 2)$ from $g(y^*, \dots, y^*) = 0$, $C^1$ regularity at $y^*$, and continuous nonnegative delays on $[t_0, t_0 + c)$ (without requiring spectral negativity or the perturbation bound).

---

### 4. Section 6, Complex Addition Note & Theorem 6.4 (`main.tex:331--348`): Sign discrepancy and Missing Index Factor

- **Source location**: Section 6, Note after Theorem 6.3 (`main.tex:331--335`) and Theorem 6.4 (`main.tex:338--348`).
- **Note**:
  1. For $z = x + i y \in \mathbb{C}$, the Note states $\mathcal{R}(\bar a; \bar q; z) = \sum_{r=0}^\infty \frac{(-i x)^r}{r!} \mathcal{R}^{(r)}(\bar a; \bar q; i y)$, using $(-i x)^r$ instead of $x^r$. By Theorem 6.3 applied to $x$ and $iy$, the right-hand side sums to $\mathcal{R}(\bar a; \bar q; -i x + i y)$ rather than $\mathcal{R}(\bar a; \bar q; x + i y)$.
  2. For $z = r e^{i\theta} \in \mathbb{C}$, Theorem 6.4 writes $\cos\theta$ and $\sin\theta$ in place of $\cos(m\theta)$ and $\sin(m\theta)$ inside the series for $\mathcal{R}_c$ and $\mathcal{R}_s$ (and states the real/imaginary decomposition without restricting parameters $\bar a, \bar q$ to be real).
- **Lean counterexamples** ([`SpecialFunction.lean`](Papers/arxiv_1902_03405/SpecialFunction.lean)):
  - `not_note_addition_neg_I_formula`: at $n = 1$, $a = (1, 1)$, $q = (1, 1/2)$, $x = 1/2$, $y = 0$, the real part of the left-hand side is at least $2$ whereas the right-hand side evaluates to $\mathcal{R}(a; q; -i/2)$ with real part at most $65/96$.
  - `not_thm_6_4_missing_mul_m`: at $n = 1$, $a = (1, 1)$, $q = (1, 1/2)$, $r = 1/2$, $\theta = \pi / 2$, $\mathrm{Re}\,\mathcal{R}(a; q; i/2) \ge 55/96 > 0$ whereas replacing $\cos(m\theta)$ by $\cos(\pi / 2) = 0$ yields $0$.
- **Amended theorems** ([`SpecialFunction.lean`](Papers/arxiv_1902_03405/SpecialFunction.lean)):
  - `hasSum_specialR_re_add_im_mul_I`: proves $\sum_{r=0}^\infty \frac{x^r}{r!} \mathcal{R}^{(r)}(\bar a; \bar q; i y) = \mathcal{R}(\bar a; \bar q; x + i y)$.
  - `hasSum_specialR_polar_re`, `hasSum_specialR_polar_im`, and `specialR_polar_eq`: prove for real parameters $\bar a, \bar q$ with $|q_i| \le 1$ that $\mathcal{R}(\bar a; \bar q; r e^{i\theta}) = \sum_{m=0}^\infty \frac{r^m \cos(m\theta)}{m!} (\bar a; \bar q)_m + i \sum_{m=0}^\infty \frac{r^m \sin(m\theta)}{m!} (\bar a; \bar q)_m$.

## Source & Attribution

- **Title**: *A new class of special functions arising from the solution of differential equations involving multiple proportional delays*
- **Author(s)**: Jayvant Patade, Sachin Bhalekar
- **Copyright**: Copyright © 2019 Jayvant Patade, Sachin Bhalekar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1902.03405 (`arXiv:1902.03405v1`); arXiv math.DS (2019, dated 2019-02-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This folder contains a complete Lean 4 formalization of `main.tex` (`arXiv:1902.03405`, dated `2019-02-09`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Every section (Sections 2–7), definition, theorem, corollary, and note of the preprint is formalized faithfully inside `namespace Papers.arxiv_1902_03405`. Four statement discrepancies identified during formalization in Sections 3, 4, and 6 are documented in `## Formalization Notes`, backed by compiling Lean counterexamples and amended theorem statements.

## Module Architecture

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_1902_03405/Preliminaries.lean) | Section 2, Subsection 2.1 | Incomplete Gamma `Γ(n, x)`/`γ(n, x)`, Kummer `₁F₁`/`U`, generalized Laguerre polynomials `L_n^{(α)}`, weighted spaces `C_α`/`C_α^m`, Riemann–Liouville integrals and Caputo fractional derivatives with Volterra inversion, Mittag–Leffler `E_α`, and Daftardar–Gejji–Jafari method (DJM) fixed-point convergence. |
| [`NonlinearExistence.lean`](Papers/arxiv_1902_03405/NonlinearExistence.lean) | Section 3 | Nonlinear proportional-delay DJM series, bounded-rectangle counterexample (`thm_3_1_counterexample_blowup`), and repaired local rectangle and global strip uniform convergence, existence, and Grönwall uniqueness theorems. |
| [`TimeDepDelayDef.lean`](Papers/arxiv_1902_03405/TimeDepDelayDef.lean) | Section 4 (Defs) | Delay state vectors (`delayState`), finite-horizon and global time-dependent DDE solution predicates with integral characterizations, and Lyapunov / asymptotic stability definitions. |
| [`TimeDepDelayODE.lean`](Papers/arxiv_1902_03405/TimeDepDelayODE.lean) | Section 4 (Well-posedness) | Grönwall comparison (`gronwall_timeDep_diff_le`), strict exit-ball bounds, and local/global Lipschitz existence and uniqueness via weighted-supremum Banach contraction. |
| [`Stability.lean`](Papers/arxiv_1902_03405/Stability.lean) | Section 4 (Thm. 4.1) | Counterexamples to the literal strict-`<` and non-Lipschitz finite-time stability formulations (`not_thm_4_1_literal_strict_lt`, `thm_4_1_counterexample_non_lipschitz`), and repaired finite-horizon stability theorems. |
| [`LinearDelayKernel.lean`](Papers/arxiv_1902_03405/LinearDelayKernel.lean) | Section 4 (Linear Core) | Characteristic quasipolynomial `delayCharPoly`, spectral-gap theorem (`exists_abscissa_neg_of_roots_re_neg`), Bromwich fundamental kernel and homogeneous linear flow, exponential decay bounds, and Lerch-uniqueness Duhamel representation (`duhamel_rep_of_inhomog_linear`). |
| [`LinearDelayStability.lean`](Papers/arxiv_1902_03405/LinearDelayStability.lean) | Section 4 (Cor. 4.1) | Partial-derivative Fréchet bounds, nonlinear frozen asymptotic stability via Duhamel bootstrap (`isAsympStable_frozen_of_contDiffAt`), repaired finite-horizon linearization corollaries, two counterexamples, and concrete `n = 2` nonlinear witness. |
| [`SpecialFunction.lean`](Papers/arxiv_1902_03405/SpecialFunction.lean) | Sections 5 & 6 | Generalized coefficient product `rCoeff`, special function `R(a; q; z)`, Picard existence/uniqueness, infinite convergence radius, uniform convergence on compacts, higher derivatives, addition theorems, counterexamples and repairs for the complex note and Theorem 6.4, and exponential sandwich bounds. |
| [`FractionalExtension.lean`](Papers/arxiv_1902_03405/FractionalExtension.lean) | Section 7 | Fractional coefficients `rFracCoeff`, fractional special function `R_α(a; q; x)`, global and compact-uniform convergence, `C_{-1}^1` regularity, exact Caputo fractional DDE solution verification and Volterra inversion, Mittag–Leffler sandwich bounds, and `n = 1, α = 1/2` witness. |
| [`../arxiv-1902.03405.lean`](Papers/arxiv_1902_03405/) | Sections 2–7 | Top-level umbrella module re-exporting all nine components. |
