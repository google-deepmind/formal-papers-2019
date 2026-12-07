# Existence of Solution for Hilfer Fractional Differential Problem with Nonlocal Boundary Condition (`arXiv:1909.13679v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Existence of solution for Hilfer fractional differential problem with nonlocal boundary condition*
- **Author(s)**: Hanan A. Wahash, Mohammed S. Abdo, Satish K. Panchal, Sandeep P. Bhairat
- **Copyright**: Copyright © 2019 Hanan A. Wahash, Mohammed S. Abdo, Satish K. Panchal, Sandeep P. Bhairat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1909.13679 (`arXiv:1909.13679v1`); Considered for publication in Studia U B B 2019
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the entire mathematical content of `arXiv:1909.13679v1` (`Hilfer_Nonlocal_BVP_arXiv.tex`), verified strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Fractional calculus and measure-of-noncompactness preliminaries (Section 2)**: Hilfer order parameter $\gamma(\mu, \nu) = \mu + \nu(1 - \mu)$, weighted continuous and differentiable spaces $C_\gamma([a, b]; E)$, $C_{1 - \gamma}^\gamma([a, b]; E)$, and $C_{1 - \gamma}^{\mu, \nu}([a, b]; E)$ on an arbitrary real Banach space $E$, semigroup and left-inverse identities for Riemann–Liouville fractional operators, boundary vanishing $\lim_{t \to a^+} I_{a^+}^\mu g(t) = 0$ for $\gamma < \mu$, Szufla's integral inequality for the Kuratowski measure of noncompactness $\alpha$, and Cauchy–Volterra integral equivalence for Hilfer initial value problems.
- **Nonlocal boundary value problem and fixed-point operator (Section 3, Lemma 3.2)**: formulation of the Hilfer fractional differential equation $D_{a^+}^{\mu, \nu} z(t) = f(t, z(t))$ on $(a, b]$ with nonlocal integral boundary condition $\widetilde{I}_{a^+}^{1 - \gamma}(c z(a^+) + d z(b^-)) = \sum_{k = 1}^m \lambda_k z(\tau_k)$, fixed-point integral operator $\mathcal{T}$, equivalence between solutions and fixed points of $\mathcal{T}$, and isometric correspondence between $C_{1 - \gamma}([a, b]; E)$ and $C([a, b], E)$.
- **Existence via Mönch's fixed point theorem (Section 3, Theorem 3.3)**: Beta-function constants $\Lambda_{q,\mu,\gamma}$ and $\Delta_{q,\mu,\gamma}$, Hölder weighted integral bounds, repaired contraction constant $\mathcal{G}$, closed-ball invariance, continuity, equicontinuity, Mönch's compactness condition, and existence of solutions in $C_{1 - \gamma}^\gamma([a, b]; E) \subseteq C_{1 - \gamma}^{\mu, \nu}([a, b]; E)$ using Mönch's fixed point theorem (`PaperLib.Dynamics.FixedPoints.MonchFixedPoint`).
- **Concrete nonlocal boundary value example (Section 4)**: formalization of eq. (4.1) on the real Banach space $E = \mathbb{R}$ (note: line 928 of the preprint writes $E = \mathbb{R}^+$, which is not a Banach space, whereas $f(t, x) = \frac{1}{16} t \sin |x|$ extends naturally to $E = \mathbb{R}$) with $\mu = 1/3$, $\nu = 1/4$, $\gamma = 1/2$, $c = 1/4$, $d = 3/4$, $\lambda_1 = 2/5$, $\tau_1 = 2/3$, and $f(t, x) = \frac{1}{16} t \sin |x|$ using the valid Hölder conjugate pair $p = 4 > 3 = 1/\mu$ and $q = 4/3$ (with the $C_{1/2}^{1/6}$ regularity required to lift fixed points proved directly at any fixed-point profile via $1/3$-Hölder continuity, since arbitrary non-Hölder $z \in C_{1/2}$ need not satisfy $D_{0^+}^{1/6} f(\cdot, z(\cdot)) \in C_{1/2}$), together with a direct joint-inhabitation witness for the full record `HilferNonlocalHypotheses` (`(H1)`–`(H3)`) at $\mu = 1/2$, $\nu = 0$.

Four statement discrepancies in `arXiv:1909.13679v1` are accompanied by compiling counterexamples and repaired theorems documented in [Formalization Notes](#formalization-notes).

## Module Map

| File | Role |
| :--- | :--- |
| [`Papers/arxiv_1909_13679.lean`](Papers/arxiv_1909_13679/) | Top-level umbrella module re-exporting all 9 paper modules. |
| [`Papers/arxiv_1909_13679/Preliminaries.lean`](Papers/arxiv_1909_13679/Preliminaries.lean) | Section 2 Hilfer fractional operators, weighted spaces, Kuratowski MNC properties, Szufla's inequality, and Cauchy–Volterra equivalence. |
| [`Papers/arxiv_1909_13679/ErrataCounterexamples.lean`](Papers/arxiv_1909_13679/ErrataCounterexamples.lean) | Compiling counterexamples on canonical carriers for the four discrepancies in `arXiv:1909.13679v1`. |
| [`Papers/arxiv_1909_13679/NonlocalBVP.lean`](Papers/arxiv_1909_13679/NonlocalBVP.lean) | Section 3 nonlocal BVP predicate, operator $\mathcal{T}$, Lemma 3.2 equivalence, and weighted profile/lift isometry. |
| [`Papers/arxiv_1909_13679/ContractionBounds.lean`](Papers/arxiv_1909_13679/ContractionBounds.lean) | Beta constants $\Lambda_{q,\mu,\gamma}$ and $\Delta_{q,\mu,\gamma}$, Hölder estimates, repaired contraction bound $\mathcal{G}$, and hypotheses `(H1)`–`(H3)`. |
| [`Papers/arxiv_1909_13679/OperatorContinuity.lean`](Papers/arxiv_1909_13679/OperatorContinuity.lean) | Closed-ball invariance, continuity, and equicontinuity of the profile fixed-point map on $C([a, b], E)$. |
| [`Papers/arxiv_1909_13679/Existence.lean`](Papers/arxiv_1909_13679/Existence.lean) | Mönch compactness verification and Theorem 3.3 existence of solutions in $C_{1 - \gamma}^\gamma([a, b]; E) \subseteq C_{1 - \gamma}^{\mu, \nu}([a, b]; E)$. |
| [`Papers/arxiv_1909_13679/HolderFunctions.lean`](Papers/arxiv_1909_13679/HolderFunctions.lean) | Quantitative $\theta$-Hölder continuity on closed intervals and $1/3$-Hölder regularity for $t^{1/2}$ and $I_{0^+}^{1/3}\varphi$ (Section 4). |
| [`Papers/arxiv_1909_13679/MarchaudDerivative.lean`](Papers/arxiv_1909_13679/MarchaudDerivative.lean) | Marchaud fractional derivative of order $1/6$ and weighted regularity $D_{0^+}^{1/6}\varphi \in C_{1/2}([0, 1]; \mathbb{R})$ (Section 4). |
| [`Papers/arxiv_1909_13679/Example.lean`](Papers/arxiv_1909_13679/Example.lean) | Section 4 nonlocal BVP example on $\mathbb{R}$ with $p = 4, q = 4/3$, elementary Gamma bounds, and joint hypothesis inhabitation witness. |
| [`PaperLib/Dynamics/FixedPoints/MonchFixedPoint.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/FixedPoints/MonchFixedPoint.lean) | Reusable Mönch fixed point theorem in Banach spaces (`Dynamics.exists_fixedPoint_of_monch`) proved under standard Lean axioms. |

## Formalization Notes

This document records four mathematical statement discrepancies identified in the compiled LaTeX source of Hanan A. Wahash, Mohammed S. Abdo, Satish K. Panchal, and Sandeep P. Bhairat, *Existence of solution for Hilfer fractional differential problem with nonlocal boundary condition*, `arXiv:1909.13679v1` (`Hilfer_Nonlocal_BVP_arXiv.tex`), together with machine-checked counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_1909_13679/ErrataCounterexamples.lean) and the exact repaired formulations used in the formalization.

---

### 1. Lemma 2.6 (, line 290) — Left-Inverse Identity with Unequal Orders

- **Source statement (`arXiv:1909.13679v1`, line 290)**: For independent orders $\mu > 0$ and $\nu > 0$, Lemma 2.6 states
  $$\big(D_{a^+}^{\mu} I_{a^+}^{\nu} g\big)(t) = g(t).$$
- **Discrepancy**: The left-inverse identity holds only when the fractional differentiation order equals the fractional integration order ($\mu = \nu$); when $\mu \neq \nu$, $(D_{a^+}^\mu I_{a^+}^\nu g)(t) = (I_{a^+}^{\nu - \mu} g)(t)$ for $\nu > \mu$.
- **Compiling counterexample**: `counterexample_lemma_2_6_unequal_orders` in [`ErrataCounterexamples.lean`](Papers/arxiv_1909_13679/ErrataCounterexamples.lean) takes $a = 0$, $b = 1$, $\mu = 1/2 > 0$, $\nu = 1 > 0$, $g(t) = 1 \in C_0([0, 1]; \mathbb{R})$, and $t = 1/2 \in (0, 1)$, and verifies
  $$\big(D_{0^+}^{1/2} I_{0^+}^1 g\big)(1/2) = \frac{2}{\Gamma(1/2)} \left(\frac{1}{2}\right)^{1/2} = \sqrt{\frac{2}{\pi}} \neq 1 = g(1/2).$$
- **Repaired formalization**: `riemannLiouvilleDeriv_left_inv_integral` in [`Preliminaries.lean`](Papers/arxiv_1909_13679/Preliminaries.lean) states and proves $(D_{a^+}^\mu I_{a^+}^\mu g)(t) = g(t)$ for equal orders $0 < \mu < 1$, $g \in C_\gamma([a, b]; E)$ with $\gamma < 1$, and $t \in (a, b)$.

---

### 2. Lemma 2.10 (, line 338) — Boundary Limit at the Endpoint $\mu = \gamma$

- **Source statement (`arXiv:1909.13679v1`, line 338)**: For $0 \le \gamma < 1$ and $g \in C_\gamma[a, b]$, Lemma 2.10 states
  $$(I_{a^+}^{\mu} g)(a) = \lim_{t \to a^+} I_{a^+}^{\mu} g(t) = 0, \qquad 0 < \mu \le \gamma.$$
- **Discrepancy**: At the upper endpoint $\mu = \gamma$ (with $\gamma > 0$), $g(t) = (t - a)^{-\gamma}$ belongs to $C_\gamma[a, b]$, and $(I_{a^+}^\gamma g)(t) = \Gamma(1 - \gamma)$ is a nonzero constant for every $t > a$. Vanishing at $a^+$ requires the strict inequality $\gamma < \mu$.
- **Compiling counterexample**: `counterexample_lemma_2_10_endpoint` in [`ErrataCounterexamples.lean`](Papers/arxiv_1909_13679/ErrataCounterexamples.lean) takes $a = 0$, $b = 1$, $\gamma = 1/2 \in [0, 1)$, $\mu = 1/2 \in (0, \gamma]$, and $g(t) = t^{-1/2} \in C_{1/2}([0, 1]; \mathbb{R})$, and verifies $(I_{0^+}^{1/2} g)(t) = \Gamma(1/2) \neq 0$ for all $t > 0$, hence $\lim_{t \to 0^+} (I_{0^+}^{1/2} g)(t) = \Gamma(1/2) \neq 0$.
- **Repaired formalization**: `riemannLiouvilleIntegral_tendsto_zero_left` in [`Preliminaries.lean`](Papers/arxiv_1909_13679/Preliminaries.lean) states and proves $\lim_{t \to a^+} (I_{a^+}^\mu g)(t) = 0$ under the sharp condition $0 \le \gamma < \mu$ and $\gamma < 1$.

---

### 3. Hypothesis (H3) and Theorem 3.3 (, lines 612–630 and 706–720) — Missing $-1/p$ Scaling Exponents and $\Gamma(-\gamma + \mu)$ Factor

- **Source statements (`arXiv:1909.13679v1`, eqs. (3.11)–(3.13) and Hypothesis (H3))**:
  1. In eqs. (3.11)–(3.13) (lines 706–720), after applying Hölder's inequality with $1/p + 1/q = 1$ and substituting $s = a + u(x - a)$, the $L^q$ Beta integrals are bounded by $\Lambda_{q,\mu,\gamma}^{1/q}(\tau_k - a)^{\gamma + \mu - 1}$ and $\Delta_{q,\mu,\gamma}^{1/q}(b - a)^\mu$, omitting the factor $(x - a)^{1/q} = (x - a)^{1 - 1/p}$ arising from the Jacobian $ds = (x - a)\,du$ raised to the power $1/q$.
  2. In the contraction parameter $L^*$ of Hypothesis (H3) (lines 628 and 897), the middle term carries the denominator $\Gamma(-\gamma + \mu)$.
- **Discrepancies**:
  1. The exact $L^q$ Beta integrals equal $\Lambda_{q,\mu,\gamma}^{1/q}(\tau_k - a)^{\gamma + \mu - 1 - 1/p}$ and $\Delta_{q,\mu,\gamma}^{1/q}(b - a)^{\mu - 1/p}$. When $0 < x - a < 1$ and $p > 1$, $(x - a)^{\gamma + \mu - 1 - 1/p} > (x - a)^{\gamma + \mu - 1}$, so the stated upper bound fails.
  2. Since $\gamma = \mu + \nu(1 - \mu)$ with $0 < \mu < 1$ and $0 \le \nu \le 1$, we have $-\gamma + \mu = -\nu(1 - \mu) \le 0$: for $\nu > 0$, $\Gamma(-\gamma + \mu) < 0$, and at $\nu = 0$, $-\gamma + \mu = 0$ lies at a pole of $\Gamma$. The true denominator from the fractional integral of order $1 - \gamma + \mu$ is $\Gamma(1 - \gamma + \mu) > 0$.
- **Compiling counterexamples**:
  - `counterexample_holder_exponent_shift` in [`ErrataCounterexamples.lean`](Papers/arxiv_1909_13679/ErrataCounterexamples.lean) verifies for $a = 0$, $t = 1/4$, $\mu = 1/2$, $\gamma = 3/4$, $p = 4$, and $q = 4/3$ that
    $$\left(\int_0^{1/4} \left(\frac{1}{4} - s\right)^{(\mu - 1)q} s^{(\gamma - 1)q}\,ds\right)^{1/q} = \Lambda_{q,\mu,\gamma}^{1/q} \left(\frac{1}{4}\right)^{0} > \Lambda_{q,\mu,\gamma}^{1/q} \left(\frac{1}{4}\right)^{1/4}.$$
  - `counterexample_gamma_sub_order` in [`ErrataCounterexamples.lean`](Papers/arxiv_1909_13679/ErrataCounterexamples.lean) verifies for $\mu = 1/3$ and $\nu = 1/4$ ($\gamma = 1/2$) that $-\gamma + \mu = -1/6$ with $\Gamma(-1/6) = -6\Gamma(5/6) < 0$, while $-\gamma + \mu = 0$ at $\nu = 0$ and $\Gamma(1 - \gamma + \mu) = \Gamma(5/6) > 0$.
- **Repaired formalization**: `holder_rpow_rho_le_betaLambda`, `holder_rpow_rho_le_betaDelta`, and `nonlocalContractionBound` in [`ContractionBounds.lean`](Papers/arxiv_1909_13679/ContractionBounds.lean) incorporate the exact scaling exponents $\gamma + \mu - 1 - 1/p$ and $\mu - 1/p$ together with the positive denominator $\Gamma(1 - \gamma + \mu)$. Working directly on the isometric weighted profile space $C([a, b], E)$ allows Step 4 of Theorem 3.3 (`monch_condition_nonlocalProfileMap` in [`Existence.lean`](Papers/arxiv_1909_13679/Existence.lean)) to use the same repaired contraction bound $\mathcal{G} < 1$ (`hG_lt`) without requiring the paper's flawed $L^* < 1$ bound, while `hf_mnc` explicitly includes Szufla's local Kuratowski measure-of-noncompactness hypothesis from Lemma 2.14 (which Step 4 invokes on arbitrary Banach spaces $E$).

---

### 4. Section 4 Example (, eq. (4.1) , lines 939–943) — Non-Conjugate Exponents

- **Source statement (`arXiv:1909.13679v1`, lines 939–943)**: For $\mu = 1/3$, $\nu = 1/4$, $\gamma = 1/2$, and $\rho(t) = \frac{1}{16} t$ on $(0, 1]$, Section 4 selects $p = 1/2$ and $q = 1/2$.
- **Discrepancy**: Theorem 3.3 requires $p > 1/\mu = 3$, $q > 1$, and $1/p + 1/q = 1$. With $p = q = 1/2$, we have $p = 1/2 < 3 = 1/\mu$ and $1/p + 1/q = 4 \neq 1$.
- **Compiling counterexample**: `counterexample_example_exponents` in [`ErrataCounterexamples.lean`](Papers/arxiv_1909_13679/ErrataCounterexamples.lean) verifies $\neg(1/(1/3) < 1/2)$ and $(1/2)^{-1} + (1/2)^{-1} \neq 1$.
- **Repaired formalization**: [`Example.lean`](Papers/arxiv_1909_13679/Example.lean) verifies eq. (4.1) using the valid conjugate exponent pair $p = 4 > 3 = 1/\mu$ and $q = 4/3$, proving `example_nonlocalContractionBound_lt_one` ($\mathcal{G} < 1$), `example_contractionHypotheses`, and `exists_example_solution`.
