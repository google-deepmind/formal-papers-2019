# Tails and Probabilities for $p$-Outside Values (`arXiv:1902.03810`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pavlina Jordanova, *Tails and probabilities for $p$-outside values* (`arXiv:1902.03810`, submitted 2019-02-11, updated 2019-07-21, compiled source `May_2019_Tails_and_probabilities_for_p_outliers.tex`).

## Formalization Notes

- **Paper**: Pavlina Jordanova, *Tails and probabilities for $p$-outside values*, `arXiv:1902.03810` (submitted 2019-02-11, updated 2019-07-21, `May_2019_Tails_and_probabilities_for_p_outliers.tex`)

The notes below record statement discrepancies identified in the compiled source of `arXiv:1902.03810` under the paper's standing assumption of absolutely continuous real distributions and each result's stated local hypotheses. Every item below is accompanied by a machine-checked counterexample on genuine absolutely continuous probability measures in `Papers/arxiv_1902_03810/Errata.lean` together with the corresponding amended statement proved in `Papers/arxiv_1902_03810/`.

1. **Section 2, Theorem 2(k) (lines 264–274 — boundary clamping under truncation)**
   - **Compiled statement**: For $l < u$ with $0 < F(u)$, $F(l) < 1$, and $F(l) \neq F(u)$, the formulas for the truncated random variables $X_{RT} = (X \mid X < u)$, $X_{LT} = (X \mid X > l)$, and $X_{DT} = (X \mid l < X < u)$ evaluate $1 - F(R_{RT}) / F(u)$, $(F(L_{LT}) - F(l)) / (1 - F(l))$, $(F(L_{DT}) - F(l)) / (F(u) - F(l))$, and $(F(u) - F(R_{DT})) / (F(u) - F(l))$ directly without clamping to the support $(-\infty, u)$, $(l, \infty)$, or $(l, u)$. When the truncated fence lies outside the truncation interval (for example $R_{RT} \ge u$), the true outside probability vanishes whereas the unclamped expression becomes negative.
   - **Counterexample**: `Papers.arxiv_1902_03810.errata_rightTruncated_rightOutsideProb_ne_unclamped` ($\mu = \mathrm{Exp}(1)$, $l = 0 < u = \log 2$, $p = 1/4$: $p_{R,1/4}(X_{RT}) = 0$, while $1 - F(R_{RT}) / F(u) = -747 / 1372$).
   - **Formalization**: `rightOutsideProb_cond_Iio`, `leftOutsideProb_cond_Ioi`, `leftOutsideProb_cond_Ioo`, and `rightOutsideProb_cond_Ioo` in `Papers/arxiv_1902_03810/Invariance.lean` clamp the cumulative distribution values at the truncation endpoints (`min (cdf μ u) …` and `max (cdf μ l) …`).

2. **Section 2, Theorem 2(m, n) (lines 298, 306, 314, 321 — sign of transformed left fences for $X^\alpha$ and $a^X$)**
   - **Compiled statement**: For $P(X > 0) = 1$, part `m)` writes $p_{L,p}(X^\alpha)$ unconditionally as $F\bigl(\sqrt[\alpha]{\frac{1}{p}F^\leftarrow(p)^\alpha - \frac{1-p}{p}F^\leftarrow(1-p)^\alpha}\bigr)$ for $\alpha > 0$ (line 306) and as $1 - F\bigl(\sqrt[\alpha]{\frac{1}{p}F^\leftarrow(1-p)^\alpha - \frac{1-p}{p}F^\leftarrow(p)^\alpha}\bigr)$ for $\alpha < 0$ (line 298). Similarly, part `n)` writes $p_{L,p}(a^X)$ unconditionally as $F\bigl(\log_a\bigl[\frac{1}{p}a^{F^\leftarrow(p)} - \frac{1-p}{p}a^{F^\leftarrow(1-p)}\bigr]\bigr)$ for $a > 1$ (line 321) and as $1 - F\bigl(\log_a\bigl[\frac{1}{p}a^{F^\leftarrow(1-p)} - \frac{1-p}{p}a^{F^\leftarrow(p)}\bigr]\bigr)$ for $0 < a < 1$ (line 314). Because $X^\alpha > 0$ and $a^X > 0$ almost surely in all four regimes, whenever the transformed left fence $L(X^\alpha, p) \le 0$ or $L(a^X, p) \le 0$, the left outside probability equals $0$ while the real $\alpha$-th root or base-$a$ logarithm argument lies outside $(0, \infty)$ (as Theorem 3(b) itself notes for $X^\alpha$ when $\alpha > 1$ and $(F^\leftarrow(1-p)/F^\leftarrow(p))^\alpha \ge 1/(1-p)$).
   - **Counterexample**: `Papers.arxiv_1902_03810.errata_power_and_exp_leftFence_neg` ($\mu = \mathrm{Exp}(1)$ at $p = 1/4$ with $\alpha = 2$, $a = 2$, and $a = 4$, where the transformed left fences are strictly negative and $p_{L,1/4} = 0$).
   - **Formalization**: `leftOutsideProb_map_rpow_of_pos`, `leftOutsideProb_map_rpow_of_neg`, `leftOutsideProb_map_rpow_base_of_one_lt`, and `leftOutsideProb_map_rpow_base_of_lt_one` in `Papers/arxiv_1902_03810/InvariancePower.lean` return $0$ when the transformed left fence is nonpositive and evaluate the root/logarithm formula when it is strictly positive.

3. **Section 2, Theorem 3(c) (line 369, Eq. (18) — non-vanishing of $p_{R,p}(X^\alpha)$)**
   - **Compiled statement**: Part `c)` asserts that for $p \in (0, 0.5]$, $P(X > 0) = 1$, $\alpha > 1$, and $\frac{1}{1-p} \ge [F^\leftarrow(1-p)/F^\leftarrow(p)]^\alpha$, one has $p_{R,p}(X^\alpha) = 0$ in addition to $p_{L,p}(X^\alpha) \le p_{L,p}(X) \le p_{L,p}(X^{1/\alpha})$. However, the upper-quantile ratio bound restricts the spread $F^\leftarrow(1-p)^\alpha - F^\leftarrow(p)^\alpha$ rather than the upper endpoint of the support of $X$ (and the Appendix proof on lines 1359–1372 proves only the left-tail chain Eq. (18)).
   - **Counterexample**: `Papers.arxiv_1902_03810.errata_power_rightOutsideProb_ne_zero` ($\mu = \mathrm{Unif}(1, 2)$, $\alpha = 2$, $p = 2/5$: $(F^\leftarrow(3/5)/F^\leftarrow(2/5))^2 = 64/49 \le 5/3 = 1/(1-p)$, while $R(X^2, 2/5) = 173/50 < 4$ so $p_{R,2/5}(X^2) > 0$).
   - **Formalization**: `leftOutsideProb_rpow_chain` in `Papers/arxiv_1902_03810/InvariancePower.lean` establishes the chain Eq. (18) for all $\alpha > 1$ without the $p_{R,p}(X^\alpha) = 0$ clause.

4. **Section 3, Exponential distribution (lines 391–396 — missing complement in $p_{L,p}(X)$)**
   - **Compiled statement**: For $X \sim \mathrm{Exp}(\lambda)$ and $p \in [p_0, 1/2)$, $p_{L,p}(X) = P\bigl(X < \log\frac{p^{(1-p)/p}}{(1-p)^{1/p}}\bigr)$ is evaluated as $p \frac{(1-p)^{1/p}}{p^{1/p}} = \exp(-L(X, p))$ instead of $F_X(L(X, p)) = 1 - \exp(-L(X, p)) = 1 - p \frac{(1-p)^{1/p}}{p^{1/p}}$.
   - **Counterexample**: `Papers.arxiv_1902_03810.errata_expMeasure_leftOutsideProb_ne_uncomplemented` ($\lambda = 1$, $p = 4/9 \in [p_0, 1/2)$: $p_{L,4/9}(X) = 1 - \frac{4}{9}(5/4)^{9/4} < 4/9$, whereas $\frac{4}{9}(5/4)^{9/4} > 1/2$).
   - **Formalization**: `leftOutsideProb_expMeasure` in `Papers/arxiv_1902_03810/ParticularLaws1.lean`.

5. **Section 3, Generalized Pareto distribution (Eq. (19), lines 425, 426–436 — left-tail sign regimes)**
   - **Compiled statement**: For $\xi > 0$ (line 425), replacing $(1-p)^{-\xi} > 1$ by $1$ reverses the inequality, leading to the claim $p_{L,p}(X) = 0$ for all $p \in (0, 0.5]$ even though $L(X, p) > 0$ for $p$ near $1/2$. Conversely, for $\xi < 0$ (lines 426–435), $L(X, p)$ is claimed to be strictly positive for all $p \in (0, 0.5]$, whereas $L(X, p) < 0$ for small $p$ (so $p_{L,p}(X) = 0$ rather than $1 - (1 + \xi L(X, p))^{-1/\xi} < 0$).
   - **Counterexample**: `Papers.arxiv_1902_03810.errata_generalizedParetoMeasure_leftOutsideProb` ($\xi = 1, p = 4/9$ gives $p_{L,4/9}(X) = 19/99 \neq 0$; $\xi = -1, p = 1/4$ gives $L = -5/4 < 0$ and $p_{L,1/4}(X) = 0 \neq -5/4$).
   - **Formalization**: `leftOutsideProb_generalizedParetoMeasure_of_pos` and `leftOutsideProb_generalizedParetoMeasure_of_neg` in `Papers/arxiv_1902_03810/ParticularLaws1.lean` characterize the exact positivity threshold $(1-p)^{-\xi} > (1-p) p^{-\xi} + p$ in both regimes.

6. **Section 3, Fréchet distribution (line 521 — missing survival complement in $p_{R,p}(X)$)**
   - **Compiled statement**: Line 521 writes $p_{R,p}(X) = \exp(-R(X, p)^{-\alpha}) = F_X(R(X, p))$ instead of $1 - F_X(R(X, p)) = 1 - \exp(-R(X, p)^{-\alpha})$ (note that Section 5 Example 2, line 1050, and Example 4, line 1063, use the complemented form $1 - \exp(-\dots)$).
   - **Counterexample**: `Papers.arxiv_1902_03810.errata_frechetScaleMeasure_rightOutsideProb_ne_uncomplemented` ($\alpha = 1, c = 1, p = 1/4$: $p_{R,1/4}(X) \le 1/4$, while $\exp(-R(X, 1/4)^{-1}) > 1/2$).
   - **Formalization**: `rightOutsideProb_frechetScaleMeasure` in `Papers/arxiv_1902_03810/ParticularLaws2.lean`.

7. **Section 3, Gumbel distribution (line 567 — base $1 - p$ vs. $p$ in $p_{L,p}(X)$)**
   - **Compiled statement**: Evaluating $\exp(-\exp(-L(X, p)))$ at $L(X, p) = \frac{1-p}{p}\log(-\log(1-p)) - \frac{1}{p}\log(-\log p)$ yields $\exp\bigl(\log(1-p)\cdot (\frac{\log p}{\log(1-p)})^{1/p}\bigr) = (1 - p)^{(\log p / \log(1-p))^{1/p}}$ rather than $p^{(\log p / \log(1-p))^{1/p}}$.
   - **Counterexample**: `Papers.arxiv_1902_03810.errata_gumbelMeasure_leftOutsideProb_ne_base_self` ($p = 1/4$).
   - **Formalization**: `leftOutsideProb_gumbelMeasure` in `Papers/arxiv_1902_03810/ParticularLaws2.lean`.

8. **Section 3, Logistic distribution (line 582 — exponent at $p = 0.25$)**
   - **Compiled statement**: Line 582 specializes $\bigl(1 + (\frac{1-p}{p})^{(2-p)/p}\bigr)^{-1}$ at $p = 0.25$ as $(1 + 3^5)^{-1} = 1/244$, whereas $(2 - 0.25)/0.25 = 7$ gives $(1 + 3^7)^{-1} = 1/2188 \approx 0.000457$ (matching the decimal approximation printed on the same line).
   - **Counterexample**: `Papers.arxiv_1902_03810.errata_logisticMeasure_quarter_rightOutsideProb`.
   - **Formalization**: `rightOutsideProb_logisticMeasure_quarter` in `Papers/arxiv_1902_03810/ParticularLaws2.lean` (together with monotonicity on $(0, 1/4]$).

9. **Section 3, Log-logistic distribution (lines 600–602 — direction of shape threshold for $p_{L,p}(X)$)**
   - **Compiled statement**: Line 600 states that $p_{L,p}(X) > 0$ holds for $0 < \alpha < 2[\log_{1-p}(p) - 1]$ and vanishes otherwise. Since $L(X, p) = \frac{1}{p}(p/(1-p))^{1/\alpha} - \frac{1-p}{p}((1-p)/p)^{1/\alpha} > 0 \iff ((1-p)/p)^{2/\alpha} < 1/(1-p)$, for $p \in (0, 1/2)$ the positivity regime is $\alpha > 2[\log_{1-p}(p) - 1]$ (and at $p = 1/2$, $p_{L,1/2}(X) = 1/2$ for every $\alpha > 0$).
   - **Counterexample**: `Papers.arxiv_1902_03810.errata_logLogisticMeasure_leftOutsideProb_threshold` ($p = 1/4$: $\alpha = 1 < 2(\log_{3/4}(1/4) - 1)$ has $p_{L,1/4}(X) = 0 \neq 23/20$, while $\alpha = 14 > 2(\log_{3/4}(1/4) - 1)$ has $p_{L,1/4}(X) > 0$).
   - **Formalization**: `leftOutsideProb_logLogisticMeasure` in `Papers/arxiv_1902_03810/ParticularLaws2.lean`.

10. **Section 3, Reverse Burr distribution (Eq. (25), lines 661–665 — sign inside $(\dots)^{-\tau}$ for $p_{R,p}(X)$)**
    - **Compiled statement**: Under $(1-p)[(1-p)^{-1/\alpha}-1]^{-1/\tau} < [p^{-1/\alpha}-1]^{-1/\tau}$, the right fence satisfies $R(X, p) < \mu$; substituting $\mu - R(X, p) > 0$ into Eq. (25) requires $[p^{-1/\alpha}-1]^{-1/\tau} - (1-p)[(1-p)^{-1/\alpha}-1]^{-1/\tau} > 0$ inside $(\dots)^{-\tau}$, whereas line 664 writes the negated difference.
    - **Counterexample**: `Papers.arxiv_1902_03810.errata_reverseBurrMeasure_rightOutsideProb` ($\alpha = \tau = \delta = \sigma = 1, \mu = 0, p = 4/9$: $p_{R,4/9}(X) = 19/99$, while the reversed difference gives $-19/61$).
    - **Formalization**: `rightOutsideProb_reverseBurrMeasure` in `Papers/arxiv_1902_03810/ParticularLaws2.lean`.

11. **Section 3, Gompertz distribution (Eq. (26), line 705 — small-$\alpha$ regime at $p = 0.25$)**
    - **Compiled statement**: Line 705 remarks without qualification on $\alpha > 0$ that $p_{L, 0.25}(X) = 0$. From the exact threshold $1 - \alpha^{-1}\log(1-p) > (1 - \alpha^{-1}\log p)^{1-p}$ on line 698, at $p = 1/4$ one has $(1 + \alpha^{-1}\log(4/3)) / (1 + \alpha^{-1}\log 4)^{3/4} \to +\infty$ as $\alpha \to 0^+$, so $p_{L,0.25}(X) > 0$ for sufficiently small $\alpha > 0$ (while $p_{L,0.25}(X) = 0$ holds for all $\alpha \ge 1$).
    - **Counterexample**: `Papers.arxiv_1902_03810.errata_gompertzMeasure_quarter_leftOutsideProb_pos` ($\alpha = 1/1000$: $p_{L,1/4}(X) > 0$).
    - **Formalization**: `leftOutsideProb_gompertzMeasure` and `leftOutsideProb_gompertzMeasure_quarter_of_one_le` in `Papers/arxiv_1902_03810/ParticularLaws3.lean`.

12. **Section 3, $H_4$ distribution (lines 767–775 — sign of $R(X, p) + 1$)**
    - **Compiled statement**: Lines 767–771 claim that $R(X, p) < -1$ for all $\alpha > 0$ and $p \in (0, 1/2)$ (reversing an inequality when multiplying by $-(1-p) < 0$ on line 770). Because $X < -1$ almost surely, whenever $R(X, p) \ge -1$ one has $p_{R,p}(X) = 0$ (and $-R(X, p) \le 1$, outside the support $(-\infty, -1)$ of $F_X$).
    - **Counterexample**: `Papers.arxiv_1902_03810.errata_h4Measure_rightOutsideProb` ($\alpha = 1, p = 1/4$: $R(X, 1/4) = 20/3 > -1$ and $p_{R,1/4}(X) = 0$).
    - **Formalization**: `rightOutsideProb_h4Measure` in `Papers/arxiv_1902_03810/ParticularLaws3.lean`.

13. **Section 4, Lemma 1(iii) (line 894 — order-statistic rank for Fréchet)**
    - **Compiled statement**: For $\xi \sim \mathrm{Beta}(i, j)$, line 894 states that $-1/(c \log \xi) \stackrel{d}{=} \phi_{(j, i+j-1)}$ for i.i.d. $\mathrm{Fr}(1, c)$ variables. Since $u \mapsto -1/(c \log u) = F^\leftarrow(u)$ is strictly increasing on $(0, 1)$, part `iv)` implies $-1/(c \log \xi) \stackrel{d}{=} \phi_{(i, i+j-1)}$, whereas $-1/(c \log(1 - \xi)) \stackrel{d}{=} \phi_{(j, i+j-1)}$.
    - **Counterexample**: `Papers.arxiv_1902_03810.errata_frechet_orderStatistic_index` ($i = 1, j = 2, c = 1$).
    - **Formalization**: `map_betaMeasure_neg_inv_mul_log_eq_orderStatistic_frechet` ($\phi_{(i, i+j-1)}$) and `map_betaMeasure_neg_inv_mul_log_one_sub_eq_orderStatistic_frechet` ($\phi_{(j, i+j-1)}$) in `Papers/arxiv_1902_03810/OrderStatisticLaws.lean`.

14. **Section 4, Lemma 1(vii) (lines 928–946 — within-sample vs. out-of-sample outside-count PMF)**
    - **Compiled statement**: Lines 928–945 express $P\bigl(n_R(\frac{i}{i+j}, i+j-1) = k\bigr)$ and $P\bigl(n_L(\frac{i}{i+j}, i+j-1) = k\bigr)$ for $k = 0, \dots, i+j$ as a Binomial-$(i+j-1)$ mixture over the Beta representation of the empirical fence. Within a single sample of size $n = i + j - 1$ ($1 \le i < j$), the order statistics are coupled to the sample itself, forcing $n_R \le i - 1$ and $n_L \le i - 1$ deterministically (in particular $n_R = n_L = 0$ identically when $i = 1$) and yielding a Binomial-$(i - 1)$ conditional double integral over the $i - 1$ extreme observations; the Binomial-$(i + j - 1)$ double integral is the exact PMF for the number of outside values among $i + j - 1$ independent fresh observations tested against the empirical fence of the first sample.
    - **Counterexample**: `Papers.arxiv_1902_03810.errata_outsideCount_pmf_double_integral` ($i = 1, j = 2, k = 0, \mu = \mathrm{Exp}(1)$: $P(n_R(1/3, 2) = 0) = 1$, while the Binomial-$2$ double integral evaluates to $31/42$).
    - **Formalization**: `rightOutsideCount_div_add_le`, `leftOutsideCount_div_add_le`, `measureReal_outOfSample_rightOutside_eq_double_integral`, `measureReal_outOfSample_leftOutside_eq_double_integral`, `measureReal_rightOutsideCount_eq_double_integral`, and `measureReal_leftOutsideCount_eq_double_integral` in `Papers/arxiv_1902_03810/OrderStatisticCounts.lean`.

15. **Section 4, Theorem 5 (Eqs. (34)–(35), lines 975–986 — signed asymptotic normality and tail integrability for expectations)**
    - **Compiled statement**: (a) Equations (34) and (35) write absolute value bars $\sqrt{(s+1)k-1}\,|L_n - L|$ and $\sqrt{(s+1)k-1}\,|R_n - R|$ while claiming convergence in distribution to the centered Gaussian laws $\mathcal{N}(0, V_{L,F,s})$ and $\mathcal{N}(0, V_{R,F,s})$; both the Appendix delta-method derivation (lines 1391–1450) and the two-sided confidence intervals Eqs. (36)–(37) (lines 1002–1007) pertain to the signed normalized errors $\sqrt{(s+1)k-1}\,(L_n - L)$ and $\sqrt{(s+1)k-1}\,(R_n - R)$. (b) The expectation limits $\lim_{k\to\infty} \mathbb{E}[L_n] = L$ and $\lim_{k\to\infty} \mathbb{E}[R_n] = R$ require a mild tail-moment bound (such as $\mathbb{E}[|X|^r] < \infty$ for some $r > 0$), as positive density at two interior quantiles alone permits super-heavy tails with infinite central order-statistic expectations for every $k \ge 1$.
    - **Counterexample**: `Papers.arxiv_1902_03810.errata_asymptotic_fences_abs_and_expectation` ($s = 2$: absolute errors on $\mathrm{Exp}(1)$ do not converge to $\mathcal{N}(0, 13/2)$ or $\mathcal{N}(0, 14)$, and on $\log\text{-Par}_1$ the empirical right fence $R_{3k-1}$ has infinite expectation for all $k \ge 1$).
    - **Formalization**: `tendsto_integral_empiricalLeftFence` and `tendsto_integral_empiricalRightFence` (with `∃ r : ℝ, 0 < r ∧ Integrable (fun x ↦ |x| ^ r) μ`) in `Papers/arxiv_1902_03810/AsymptoticFences.lean`, and `tendstoInDistribution_empiricalLeftFence`, `tendstoInDistribution_empiricalRightFence`, `tendsto_leftFence_confidenceInterval_prob`, and `tendsto_rightFence_confidenceInterval_prob` in `Papers/arxiv_1902_03810/AsymptoticNormality.lean`.

## Source & Attribution

- **Title**: *Tails and probabilities for $p$-outside values*
- **Author(s)**: Pavlina Jordanova
- **Copyright**: Copyright © 2019 Pavlina Jordanova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1902.03810 (`arXiv:1902.03810v3`, submitted 2019-02-11, updated 2019-07-21); arXiv math.PR (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, propositions, theorems, corollaries, regular-variation classifications, estimator consistency theorems, and counterexamples in this formalization are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

- **Namespace**: Every declaration in `Papers/arxiv_1902_03810/` resides in `namespace Papers.arxiv_1902_03810`.
- **Reusable Distribution Support**: The three-parameter Burr Type XII distribution (`ProbabilityTheory.burrMeasure`) is developed in `PaperLib.Probability.Distributions.Burr` alongside existing `Mathlib`, `TauCeti`, and `PaperLib` probability distributions, quantiles, order statistics, Dirichlet/Beta spacings, multivariate central limit theorems, and regular variation.
- **Statement Discrepancies & Repairs**: Fifteen edge-case and sign discrepancies identified in the compiled preprint are documented in `## Formalization Notes`, disproved on genuine absolutely continuous probability laws in `Papers/arxiv_1902_03810/Errata.lean`, and proved in sharp amended form across the main modules.
- **Numerical Tables and Simulation Plots**: Monte Carlo simulation curves (Figures 1–10) and numerical `R` decimal approximations (Table 1 for $n = 3, \dots, 10$, whereas $n = 1, 2$ are proved symbolically in closed form) are empirical/numerical illustrations outside symbolic theorem proving.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_1902_03810.Defs` | Section 2 (Definition 1, Theorem 1) | Empirical and theoretical $p$-fences $L_n, R_n, L, R$, $p$-outside predicates and counts $n_L, n_R$, probabilities $p_{L,p}, p_{R,p}$, median identities, and monotonicity. |
| `Papers.arxiv_1902_03810.Invariance` | Section 2 (Theorem 2(a)–(k), Eqs. (4)–(11)) | Bounds in $[0, p]$, affine invariance/reversal, general continuous strictly monotone transforms, extremes $X_{(n,n)}, X_{(1,n)}$, exceedances, and clamped truncations $X_{RT}, X_{LT}, X_{DT}$. |
| `Papers.arxiv_1902_03810.InvariancePower` | Section 2 (Theorem 2(l)–(n), Remark 1, Corollaries of (e)–(f), Theorem 3, Eqs. (12)–(18)) | Base-$a$ logarithm, power $X^\alpha$, and exponential $a^X$ formulas (with positivity guards), base independence, reciprocal and log-power comparison chains, and power monotonicity. |
| `Papers.arxiv_1902_03810.ParticularLaws1` | Section 3 (Eqs. (19)–(20)) | Closed-form $p$-outside probabilities and quartile fence variance/expectation asymptotics for Exponential, Generalized Pareto, and Pareto laws. |
| `Papers.arxiv_1902_03810.ParticularLaws2` | Section 3 (Eqs. (21)–(25)) | Closed-form $p$-outside probabilities for Fréchet, Negative Weibull, Gumbel, Logistic, Log-logistic, Burr Type XII, and Reverse Burr laws. |
| `Papers.arxiv_1902_03810.ParticularLaws3` | Section 3 (Eqs. (26)–(29)) | Closed-form $p$-outside probabilities for Gompertz, $H_1$, $H_4$, Log-Pareto, Normal, Student-$t$ (including exact $t(1), t(2)$ values), Gamma, and Hill-horror laws. |
| `Papers.arxiv_1902_03810.OrderStatisticLaws` | Section 4 (Lemma 1(i)–(vi), Eqs. (30)–(31)) | Beta/quantile representations for Exponential, Pareto, Fréchet, and general order statistics, conditional order-statistic laws, and joint Beta stick-breaking laws for empirical $p$-fences. |
| `Papers.arxiv_1902_03810.OrderStatisticCounts` | Section 4 (Lemma 1(vii), Remark 3) | Deterministic sample bounds, double-integral PMFs for within-sample and out-of-sample $p$-outside counts, and order-statistic moments with Pareto asymptotic unbiasedness. |
| `Papers.arxiv_1902_03810.AsymptoticFences` | Section 4 (Theorem 4, Eqs. (32)–(33); Theorem 5 expectation limits; Theorem 6) | Almost sure and in-probability consistency, expectation convergence under moment bounds, and strong consistency of relative $p$-outside frequencies along $n = (s + 1)k - 1$. |
| `Papers.arxiv_1902_03810.AsymptoticNormality` | Section 4 (Theorem 5, Eqs. (34)–(35); Eqs. (36)–(37)) | Joint bivariate CLT for central order statistics, signed asymptotic normality of $\sqrt{(s+1)k-1}(L_n - L)$ and $\sqrt{(s+1)k-1}(R_n - R)$, asymptotic confidence intervals, and heavy-tailed Pareto realization. |
| `Papers.arxiv_1902_03810.TailEstimators` | Section 5 (Eq. (38), Examples 1–5, Eqs. (39)–(43)) | Regular vs. slow variation of right tails and strong consistency of the five quartile tail-index estimators $\hat{\alpha}_{\mathrm{Par}, n}, \hat{\alpha}_{\mathrm{Fr}, n}, \hat{\alpha}_{\mathrm{HH}, n}, \hat{\alpha}_{H_1, n}, \hat{\alpha}_{\mathrm{LL}, n}$. |
| `Papers.arxiv_1902_03810.Errata` | Sections 2–4 | Machine-checked counterexamples on absolutely continuous probability measures for all fifteen statement discrepancies in `## Formalization Notes`. |
