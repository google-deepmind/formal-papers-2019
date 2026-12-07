# Large Deviations of the Estimated Cumulative Hazard Rate

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Niklas Hohmann, *Large Deviations of the Estimated Cumulative Hazard Rate* (`arXiv:1907.02033v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All mathematical statements in Niklas Hohmann, *Large Deviations of the Estimated Cumulative Hazard Rate* (`arXiv:1907.02033v1`), are consistent and formalized faithfully. The following minor domain and convention clarifications are recorded for precision:

1. **Open interior domain $z > \ln(p)$ in Sections 4.1–4.2 (`LDP_of_Cumulative_Hazards.tex`, lines 78, 92, 108–109)**:
   Section 3 introduces $J_p(z)$ for $z \in [\ln(p), +\infty]$. At the left boundary $z = \ln(p)$, one has $p \exp(-z) = 1$, so the logarithmic term $\ln((1 - p \exp(-z))/(1 - p))$ in Equation (10) has a removable singularity ($0 \ln 0 = 0$, giving $J_p(\ln p) = -\ln p$) and the denominator $(1 - p)^2(\exp(z) - p)$ in Equation (12) vanishes. Accordingly, the differentiability, convexity, and power-series results in Sections 4.1–4.2 hold on the open interior $z > \ln(p)$ (equivalently $p \exp(-z) < 1$, as noted in line 109 and on $z \in (0, -\ln p)$ in line 124), and `centeredCumHazardRateFun_lt_of_le` additionally handles the left endpoint $z = \ln(p_2)$ explicitly.

2. **Smooth extension of $J_p(z)$ to $p = 0$ in Section 4.1 (`LDP_of_Cumulative_Hazards.tex`, lines 95–98)**:
   While $J_p(z) = I_p(z - \ln p)$ is initially defined via the shift $y = z - \ln p$ for $p \in (0, 1)$, its closed-form expression $-z p \exp(-z) + (1 - p \exp(-z))\ln((1 - p \exp(-z))/(1 - p))$ extends smoothly in $p$ across $(-\infty, \min(1, \exp(z)))$ for every $z \in \mathbb{R}$, making the evaluation $\frac{d}{dp} J_0(z) = \exp(-z)(-z - 1) + 1$ in Equation (13) completely rigorous.

3. **Extended-real values at $S_n(t) = 0$ in Sections 2–3 (`LDP_of_Cumulative_Hazards.tex`, lines 31, 38, 67–73)**:
   When all $n$ observations satisfy $X_i \le \tilde t$, $S_n(\tilde t) = 0$ and $H_n(\tilde t) = -\ln(0) = +\infty$ in $[0, +\infty]$. To apply the contraction principle continuously across the boundary $x = 0$, `LargeDeviations.lean` pairs the real-valued totalized estimator `empiricalCumHazardFun` (`-Real.log 0 = 0`) with the `ℝ≥0∞`-valued estimator `empiricalCumHazardENN` (`negLogENNReal (empiricalSurvivalFun X n t ω)`, mapping $0 \mapsto \infty$).

## Source & Attribution

- **Title**: *Large Deviations of the Estimated Cumulative Hazard Rate*
- **Author(s)**: Niklas Hohmann
- **Copyright**: Copyright © 2019 Niklas Hohmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.02033 (`arXiv:1907.02033v1`); arXiv math.ST (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All definitions, rate functions, large deviation principles, convexity/monotonicity theorems, series expansions, directional asymmetry bounds, and exponential-distribution examples from Sections 2–6 (Equations (1)–(21) and Figures 1–2) of `arXiv:1907.02033v1` are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` probability and survival-analysis carriers (`MeasureTheory.Measure ℝ`, `ProbabilityTheory.survivalFun`, `ProbabilityTheory.cumHazardFun`, `ProbabilityTheory.expMeasure`, `ProbabilityTheory.bernoulliMeasure`, `InformationTheory.klDiv`, `TauCeti.Probability.HasLDP`, `TauCeti.Probability.IsGoodRateFunction`, and `TauCeti.Probability.contractedRate`) under standard Lean axioms.

## Module Structure

- [`Papers/arxiv_1907_02033.lean`](Papers/arxiv_1907_02033/): root export module.
- [`Papers/arxiv_1907_02033/RateFunctions.lean`](Papers/arxiv_1907_02033/RateFunctions.lean):
  - Bernoulli relative-entropy rate function $\tilde I_p$ (`bernoulliRateFun`, `bernoulliENNRate`) and identification with `ProbabilityTheory.cramerRate` and `InformationTheory.klDiv` (`cramerRate_id_bernoulliMeasure_eq_bernoulliENNRate`, Equation (6)).
  - Continuous extended negative-logarithm contraction map `negLogENNReal : ℝ → ℝ≥0∞` (`continuous_negLogENNReal`, `negLogENNReal_eq_iff`).
  - Cumulative-hazard rate function $I_p$ (`cumHazardRateFun`, `cumHazardENNRate`, Equation (8)) and contraction-principle rate identity (`contractedRate_negLogENNReal_bernoulli`).
  - Centered rate function $J_p(z) = I_p(z - \ln p)$ (`centeredCumHazardRateFun`, Equation (10)), shift identity (`centeredCumHazardRateFun_eq_cumHazardRateFun`), nonnegativity, and unique zero characterization at $z = 0$.
  - Two-parameter rate function $I(y, t) = I_{S_\mu(t)}(y)$ (`twoParamCumHazardRateFun`, Equations (20)–(21)).
- [`Papers/arxiv_1907_02033/LargeDeviations.lean`](Papers/arxiv_1907_02033/LargeDeviations.lean):
  - Empirical survival function $S_n(t)$ (`empiricalSurvivalFun`) and empirical cumulative hazard $H_n(t)$ (`empiricalCumHazardFun`, `empiricalCumHazardENN`, Equations (1)–(2)).
  - Reduction to i.i.d. $\mathrm{Ber}(p(\tilde t))$ threshold indicators $Y_k = \mathbf{1}_{(\tilde t, +\infty)}(X_k)$ (`thresholdIndicator`, `identDistrib_thresholdIndicator_bernoulli`, `iIndepFun_thresholdIndicator`, Equations (3)–(4)).
  - Large deviation principle for $S_n(\tilde t)$ via Cramér's theorem (`hasLDP_empiricalSurvivalFun`, `isGoodRateFunction_bernoulliENNRate`, Equations (5)–(6)).
  - Large deviation principle for $H_n(\tilde t)$ on $[0, \infty]$ via the contraction principle (`hasLDP_empiricalCumHazardENN`, `isGoodRateFunction_cumHazardENNRate`, Equations (7)–(8)).
- [`Papers/arxiv_1907_02033/Monotonicity.lean`](Papers/arxiv_1907_02033/Monotonicity.lean):
  - First and second partial derivatives of $J_p(z)$ in $p$ (`derivCenteredCumHazardP`, `secondDerivCenteredCumHazardP`, `hasDerivAt_centeredCumHazardRateFun_p`, `hasDerivAt_derivCenteredCumHazardP_p`, Equations (11)–(12)).
  - Strict positivity of $\partial_p^2 J_p(z)$ for $z \neq 0$ (`secondDerivCenteredCumHazardP_pos`) and strict convexity of $p \mapsto J_p(z)$ (`strictConvexOn_centeredCumHazardRateFun_p`).
  - Derivative at $p = 0$: $\partial_p J_0(z) = e^{-z}(-z - 1) + 1 > 0$ for $z \neq 0$ (`derivCenteredCumHazardP_zero_eq`, `derivCenteredCumHazardP_zero_pos`, Equation (13)).
  - Strict monotonicity $J_{p_1}(z) < J_{p_2}(z)$ for $0 < p_1 < p_2 < 1$ and $z \ge \ln p_2$ with $z \neq 0$ (`strictMonoOn_centeredCumHazardRateFun_p`, `centeredCumHazardRateFun_lt_of_le`, `centeredCumHazardRateFun_lt_of_lt`).
- [`Papers/arxiv_1907_02033/Asymmetry.lean`](Papers/arxiv_1907_02033/Asymmetry.lean):
  - Power series $(1 - x)\ln(1 - x) = -x + \sum_{k=2}^\infty \frac{x^k}{k^2 - k}$ for $\lvert x \rvert < 1$ (`hasSum_one_sub_mul_log_one_sub`, Equation (14)) and series expansion of $J_p(z)$ for $p e^{-z} < 1$ (`hasSum_centeredCumHazardRateFun`, `centeredCumHazardRateFun_eq_tsum`, Equation (15)).
  - Directional asymmetry $J_p(z) < J_p(-z)$ for $p \in (0, 1)$ and $z \in (0, -\ln p)$ (`centeredCumHazardRateFun_lt_neg`, `centeredCumHazardRateFun_ne_neg`), establishing slower large-deviation convergence from above the true cumulative hazard than from below.
  - Exact series identity for the symmetry defect $\lvert J_p(-z) - J_p(z) \rvert$ (`hasSum_symmetryDefect`, `abs_sub_centeredCumHazardRateFun_eq_tsum`, Equations (16)–(18)) and quantitative remainder bound for its second-order truncation (`symmetryDefectSecondOrderApprox`, `symmetryDefect_sub_secondOrderApprox_bounds`, Equation (19)).
  - Exponential distribution example $\mathrm{Exp}(1/2)$ with mean $1/\lambda = 2$, $S(t) = e^{-t/2}$, $H(t) = t/2$, universal tail-probability reparametrization $I_\mu(y, t) = I_{\mathrm{Exp}(1/2)}(y, -2\ln S_\mu(t))$, and contour asymmetry (`cumHazardFun_expMeasure_half`, `twoParamCumHazardRateFun_expMeasure_half`, `twoParamCumHazardRateFun_eq_expMeasure_half`, `twoParamCumHazardRateFun_expMeasure_half_asymmetry`, Section 5 and Figure 2).
