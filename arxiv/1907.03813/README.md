# Statistical Analysis of Nearest Neighbor Methods for Anomaly Detection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the statistical and geometric theory of
nearest-neighbor and Distance-to-a-Measure (DTM) anomaly detection from Xiaoyi Gu, Leman Akoglu,
and Alessandro Rinaldo, *"Statistical Analysis of Nearest Neighbor Methods for Anomaly Detection"*
(`arXiv:1907.03813v1`).

## Source & Attribution

- **Title**: *Statistical Analysis of Nearest Neighbor Methods for Anomaly Detection*
- **Author(s)**: Xiaoyi Gu, Leman Akoglu, Alessandro Rinaldo
- **Copyright**: Copyright © 2019 Xiaoyi Gu, Leman Akoglu, Alessandro Rinaldo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.03813 (`arXiv:1907.03813v1`); NeurIPS 2019 (arXiv stat.ML, 2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Inventory

### Reusable `PaperLib` Foundations

1. [`PaperLib.Statistics.Nonparametric.DistanceToMeasure`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Nonparametric/DistanceToMeasure.lean):
   Population $p$-nearest-neighbor radius `ProbabilityTheory.nnRadius`, DTM reference measure
   `ProbabilityTheory.dtmRefMeasure`, Distance-to-a-Measure `ProbabilityTheory.distanceToMeasure`
   across all orders $q \in [1, \infty]$, spatial $1$-Lipschitz regularity, empirical order-statistic
   formulas, exact bridges to `ProbabilityTheory.knnSet` under distinct sample distances, and the
   non-vacuity witness `ProbabilityTheory.exists_nontrivial_distanceToMeasure_witness`.
2. [`PaperLib.Probability.EmpiricalProcess.RelativeVCConcentration`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/EmpiricalProcess/RelativeVCConcentration.lean):
   Finite-sample relative VC concentration bounds via Rademacher symmetrization (`HasVCDimLe.measureReal_relative_vc_gt_le`),
   exact $1$-dimensional VC-dimension bounds for concentric closed balls (`concentricClosedBalls`,
   `measureReal_relative_concentricClosedBalls_gt_le`) and left half-rays (`measureReal_relative_closedLeftHalfRays_gt_le`),
   and `ProbabilityTheory.exists_nontrivial_relative_vc_witness`.
3. [`PaperLib.Probability.EmpiricalProcess.ClosedBallsVC`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/EmpiricalProcess/ClosedBallsVC.lean):
   VC dimension bound `HasVCDimLe (allClosedBalls (EuclideanSpace ℝ (Fin d))) (d + 1)` via
   Radon/quadratic-lifting linearization, sharpness in $\mathbb{R}^d$, relative uniform deviation
   `measureReal_relative_allClosedBalls_euclidean_gt_le`, and
   `ProbabilityTheory.exists_nontrivial_euclidean_ball_vc_witness`.

### Paper Modules (`Papers.arxiv_1907_03813`)

- [`Papers.arxiv_1907_03813.Defs`](Papers/arxiv_1907_03813/Defs.lean): Empirical $p$-NN radius (`empNnRadius`), empirical DTM
  (`empDtm`), Appendix A anomaly scores (`dtm2Score`, `dtmf2Score`) and bridges to `knnSet`
  (`empDtm_eq_sum_knnSet`, `empDtm_one_eq_sum_knnSet`, `empDtm_top_eq_sup'_knnSet`, `dtm2Score_eq_empDtm`),
  Huber mixture (`IsHuberMixture`), literal and repaired assumptions (`AssumptionA0`, `AssumptionA1AE`,
  `AssumptionA1`, `AssumptionA1AEContinuous`, `AssumptionA1UniformLit`, `AssumptionA1Uniform`,
  `AssumptionA1UniformAE`, `AssumptionA2Lit`, `AssumptionA2`), rate constants (`betaN`, `alphaN`), and
  separation thresholds (`supportDist`, `paperThresholdG0`, `sharpThresholdG0`, `safetyZone`, `safetyZoneLe`).
- [`Papers.arxiv_1907_03813.UniformRadiusBounds`](Papers/arxiv_1907_03813/UniformRadiusBounds.lean): Measurability of empirical
  radii (`measurable_empNnRadius`, `measurable_empNnRadius_eval`, `measurableSet_uniform_nnRadius_le`),
  Theorem 3.3 uniform bound (`probReal_uniform_nnRadius_bound`, `probReal_iSup_nnRadius_bound`), and
  Theorem 3.4 sample-point leave-one-out bound (`probReal_sample_nnRadius_bound`,
  `probReal_sample_nnRadius_bound_of_a1`).
- [`Papers.arxiv_1907_03813.UniformDtmBounds`](Papers/arxiv_1907_03813/UniformDtmBounds.lean): Measurability of empirical DTM
  (`measurable_empDtm`, `measurable_empDtm_eval`, `measurableSet_uniform_dtm_le`), Theorem 3.5 uniform
  and sample-point DTM convergence bounds (`probReal_uniform_dtm_bound`, `probReal_iSup_dtm_bound`,
  `probReal_sample_dtm_bound`, `probReal_sample_dtm_bound_of_uniform`), and the Section 3.2 Remark integral
  rate comparison (`dtm_rate_integral_comparison`).
- [`Papers.arxiv_1907_03813.AnomalySeparation`](Papers/arxiv_1907_03813/AnomalySeparation.lean): Population DTM upper/lower
  bounds (`distanceToMeasure_le_of_huber_a2`, `le_distanceToMeasure_of_mem_support`), Proposition 3.6
  separation theorems (`prop_anomaly_separation_pointwise`, `prop_anomaly_separation_sup_inf`,
  `prop_anomaly_separation_frontier`), Section 3.3 remarks (`full_support_separation_of_a_ge`,
  `dirac_anomalous_dtm_eq_zero_of_le_eps`), Corollary 3.6.1 sample and uniform empirical separation
  (`cor_sample_anomaly_separation`, `cor_uniform_anomaly_separation`), and joint non-vacuity witnesses
  (`exists_nontrivial_anomaly_separation_witness`, `exists_nontrivial_end_to_end_pipeline_witness`).
- [`Papers.arxiv_1907_03813.ErrataAssumptions`](Papers/arxiv_1907_03813/ErrataAssumptions.lean),
  [`Papers.arxiv_1907_03813.ErrataSeparation`](Papers/arxiv_1907_03813/ErrataSeparation.lean),
  [`Papers.arxiv_1907_03813.ErrataFiniteSample`](Papers/arxiv_1907_03813/ErrataFiniteSample.lean): Formal counterexamples
  establishing the exact scope conditions for the repaired formalization.

## Source-to-Lean Theorem Correspondence

| Source Item (`main.tex`, `arXiv:1907.03813v1`) | Lean Declaration(s) |
| --- | --- |
| §3.1 Huber contamination ($P = (1-\varepsilon)P_0 + \varepsilon P_1$, `main.tex:216–219`) | `IsHuberMixture`, `IsHuberMixture.isProbabilityMeasure`, `IsHuberMixture.real_apply` |
| §3.1 Definition 3.1 ($p$-NN radius $r_p(x)$ & $\hat{r}_p(x)$, `main.tex:223–231`) | `ProbabilityTheory.nnRadius`, `empNnRadius`, `le_empSetProb_closedBall_empNnRadius` |
| §3.1 Assumption (A0) (`main.tex:236–237`) | `AssumptionA0` |
| §3.1 Assumption (A1) (`main.tex:238–241`) | `AssumptionA1AE` (literal), `AssumptionA1`, `AssumptionA1AEContinuous`, `AssumptionA1Uniform`, `AssumptionA1UniformAE`, `assumptionA1_of_lower_slope`, `assumptionA1Uniform_of_lower_slope` |
| §3.1 Assumption (A2) (`main.tex:242–244`) | `AssumptionA2Lit` (literal), `AssumptionA2`, `AssumptionA2.to_lit` |
| §3.1 Definition 3.2 (DTM, Eq. (1) & empirical DTM, `main.tex:249–263`) | `ProbabilityTheory.distanceToMeasure`, `empDtm`, `empDtm_eq_sum_knnSet`, `empDtm_one_eq_sum_knnSet`, `empDtm_top_eq_empNnRadius`, `empDtm_top_eq_sup'_knnSet` |
| §3.2 Theorem 3.3 (`main.tex:270–275`) | `betaN`, `probReal_uniform_nnRadius_bound`, `probReal_iSup_nnRadius_bound` |
| §3.2 Theorem 3.4 (`main.tex:279–285`) | `alphaN`, `probReal_sample_nnRadius_bound`, `probReal_sample_nnRadius_bound_of_a1` |
| §3.2 Theorem 3.5 (Eq. (2)–(3), `main.tex:288–298`) | `probReal_uniform_dtm_bound`, `probReal_iSup_dtm_bound`, `probReal_sample_dtm_bound`, `probReal_sample_dtm_bound_of_uniform` |
| §3.2 Remark (integral rate comparison for $1 \le q \le \infty$, `main.tex:300–302`) | `dtm_rate_integral_comparison` |
| §3.3 Proposition 3.6 (Eq. (4)–(7), `main.tex:319–340`) | `supportDist`, `paperThresholdG0`, `sharpThresholdG0`, `safetyZone`, `safetyZoneLe`, `prop_anomaly_separation_pointwise`, `prop_anomaly_separation_sup_inf`, `prop_anomaly_separation_frontier` |
| §3.3 Remark ($m > \varepsilon$ necessity via Dirac mass, `main.tex:345–346`) | `dirac_anomalous_dtm_eq_zero_of_le_eps` |
| §3.3 Remark (full-support condition $A_\eta = S_0$, `main.tex:347–351`) | `full_support_separation_of_a_ge` |
| §3.3 Corollary 3.6.1 (Eq. (8), `main.tex:356–365`) | `cor_sample_anomaly_separation`, `cor_uniform_anomaly_separation` |
| §3.3 Illustrative examples (Figure 2, `main.tex:370–390`) & Joint Witnesses | `unifIntervalMeasure`, `exists_nontrivial_anomaly_separation_witness`, `exists_nontrivial_end_to_end_pipeline_witness` |
| Appendix A Definition ($\mathrm{DTM}_2$ and $\mathrm{DTMF}_2$, `main.tex:403–411`) | `dtm2Score`, `dtm2Score_eq_empDtm`, `dtmf2Score` |

## Formalization Notes

Several statements in `main.tex` (`arXiv:1907.03813v1`) omit
hypotheses or contain algebraic/quantifier slips when checked against literal measure-theoretic
definitions. All original claims are proved in full generality under sharp repairs in the main
modules above, and each discrepancy in the literal text is verified via a zero-`sorry`,
standard-Lean-axioms counterexample theorem:

1. **Empirical DTM formula when $m n \notin \mathbb{N}$ (`main.tex:260–263`)**:
   The display writes $\hat{d}(x) = (k^{-1} \sum_{X_i \in N_k(x)} \|X_i - x\|^q)^{1/q}$ with
   $k = \lceil m n \rceil$. When $m n$ is not an integer, the piecewise-linear quantile integral
   $d_{P_n, m, q}(x)$ gives partial weight $m - (k - 1)/n$ to the $k$-th nearest neighbor and
   weight $1/n$ to the strictly closer neighbors, matching the uniform $k$-NN average only when
   $k = m n$.
   - *Counterexample*: `Papers.arxiv_1907_03813.erratum_empirical_dtm_noninteger_mn`
     ($X = (1, 2, 4)$ in $\mathbb{R}^1$, $m = 1/2$, $q = 1$, $k = \lceil 3/2 \rceil = 2$:
     `empDtm X (1 / 2) 1 0 = 4 / 3 ≠ 3 / 2`).
   - *Repaired theorem*: `Papers.arxiv_1907_03813.empDtm_eq_sum_knnSet`,
     `empDtm_one_eq_sum_knnSet`, `empDtm_top_eq_sup'_knnSet`, and `dtm2Score_eq_empDtm` under
     `(k : ℝ) = m * (n : ℝ)` and pairwise distinct distances from `x`.

2. **Continuity of $r \mapsto P(B(x, r))$ at $r_p(x)$ (`main.tex:240–241`, `502`)**:
   In Assumption `(A1)`, $|P(B(x, r_p(x) + \eta)) - P(B(x, r_p(x)))| \le \varepsilon \implies |\eta| < C \varepsilon$
   for all $0 < \varepsilon < \varepsilon_0$ cannot hold when $0 < p < \varepsilon_0$ under the
   exact-mass condition $P(B(x, r_p(x))) = p$ assumed by the Lean vacuity theorems
   `erratum_a1_vacuous_below_eps0` and `erratum_a1_ae_continuous_vacuous_below_eps0`: choosing any
   $\eta < -\max(r_p(x), C p)$ (such as $\eta = -(r_p(x) + \max(1, C p) + 1)$) makes the closed ball
   empty with mass $0$, so the mass difference equals $P(B(x, r_p(x))) = p < \varepsilon_0$; setting
   $\varepsilon = p$ gives $0 < \varepsilon < \varepsilon_0$ while $|\eta| > C p = C \varepsilon$,
   a contradiction. Even when $p \ge \varepsilon_0$, having a jump $P(B(x, r_p(x))) \ge p + \varepsilon_0$
   would prevent the step in `main.tex:435` and `main.tex:502` from bounding $P(B(x, r_p(x)))$ by $p$.
   - *Counterexamples*: `Papers.arxiv_1907_03813.erratum_a1_vacuous_below_eps0`,
     `Papers.arxiv_1907_03813.erratum_a1_ae_continuous_vacuous_below_eps0`.
   - *Repaired definitions*: `AssumptionA1` and `AssumptionA1AEContinuous` include the exact-mass
     condition $P(B(x, r_p(x))) = p$ (which implies $p \ge \varepsilon_0$), verified for smooth
     distributions in `assumptionA1_of_lower_slope`.

3. **All-$x$ vs. $P$-a.e. Assumption `(A1)` in Theorem 3.3 (`main.tex:241`, `270–275`, `427–441`)**:
   Theorem 3.3 bounds the uniform supremum $\sup_{x \in \mathbb{R}^d} |\hat{r}_p(x) - r_p(x)|$, whose
   proof (`main.tex:427–441`) applies `(A1)` at arbitrary query points $x \in \mathbb{R}^d$, not
   merely on the support of $P$. A distribution can satisfy `AssumptionA1AEContinuous` (and hence
   `AssumptionA1AE`) $P$-almost everywhere while violating `(A1)` at a single point $x_0 \notin \mathrm{supp}(P)$,
   causing the all-$x$ supremum to exceed the bound with probability $1/2$ for arbitrarily large $n$.
   - *Counterexample*: `Papers.arxiv_1907_03813.erratum_a1_ae_insufficient_thm33` (a $6$-segment
     uniform mixture $P_6$ on $\mathbb{R}^2$ where $P_6$-a.e. point satisfies `AssumptionA1AEContinuous`
     with $C = 5, \varepsilon_0 = 1/20$ and $r_{1/2}(0) \le 11/10$, yet with probability $1/2$ at least
     half of an odd sample lies in the outer segments so $\hat{r}_{1/2}(0) \ge 2$).
   - *Repaired theorems*: Theorem 3.3 (`probReal_uniform_nnRadius_bound`,
     `probReal_iSup_nnRadius_bound`) uses global `AssumptionA1`, while Theorem 3.4
     (`probReal_sample_nnRadius_bound`) and sample-point Theorem 3.5 (`probReal_sample_dtm_bound`)
     require only $P$-almost-everywhere `AssumptionA1AEContinuous` / `AssumptionA1UniformAE`.

4. **Small-deviation domain guards in Theorems 3.3, 3.4, 3.5, and Corollary 3.6.1 (`main.tex:270–298`, `356–365`, `417–423`, `437–440`)**:
   Theorem 3.3 invokes `(A1)` with $\varepsilon = \beta_n^2 + \beta_n \sqrt{p}$ and applies relative
   VC concentration (Eq. (9)–(10) in Appendix B.1) at level $p$, which requires
   $\beta_n^2 + \beta_n \sqrt{p} < \varepsilon_0$ and $p + \beta_n^2 + \beta_n \sqrt{p} < 1$.
   Without this small-deviation guard (e.g. for small $n$), well-separated mixtures satisfying
   global `AssumptionA1` violate the bound. Analogously, Theorem 3.4 requires
   $\alpha_n^2 + \alpha_n \sqrt{p'} + 1/n < \varepsilon_0$, Theorem 3.5 Eq. (2) requires
   $\beta_n^2 + \beta_n \sqrt{m} < \varepsilon_0$ and $m + \beta_n^2 + \beta_n \sqrt{m} < 1$,
   and Theorem 3.5 Eq. (3) requires $\alpha_n^2 + \alpha_n \sqrt{m} < \varepsilon_0$ (inherited
   by Corollary 3.6.1 Eq. (8)).
   - *Counterexample*: `Papers.arxiv_1907_03813.erratum_thm33_omits_small_beta_bound`
     ($P = \frac{1}{2}\mathrm{Unif}[0,1] + \frac{1}{2}\mathrm{Unif}[10000,10001]$, $p = 7/10$,
     $C = 3$, $\varepsilon_0 = 1/20$, $n = 2$, $\delta = 1/10$).
   - *Repaired theorems*: `probReal_uniform_nnRadius_bound` and `probReal_uniform_dtm_bound`
     include `betaN d n δ ^ 2 + betaN d n δ * √p < ε₀`, `p + betaN d n δ ^ 2 + betaN d n δ * √p < 1`
     (respectively with `m`), while `probReal_sample_nnRadius_bound`,
     `probReal_sample_nnRadius_bound_of_a1`, `probReal_sample_dtm_bound`, and
     `probReal_sample_dtm_bound_of_uniform` include `alphaN n δ ^ 2 + alphaN n δ * √p' + 1 / n < ε₀`
     and `alphaN n δ ^ 2 + alphaN n δ * √m < ε₀` (likewise inherited by
     `cor_uniform_anomaly_separation` and `cor_sample_anomaly_separation`).

5. **Uniform Assumption `(A1)` across levels $p \in (0, m]$ in Theorem 3.5 (`main.tex:288–298`, `512`)**:
   The proof of Theorem 3.5 integrates the level-$p$ radius deviation over $p \in (0, m)$ using a
   shared pair $(C, \varepsilon_0)$. Applying literal `(A1)` uniformly over all $p \in (0, m]$ with
   fixed $\varepsilon_0 > 0$ fails for every probability measure once $p < \varepsilon_0$ unless `(A1)`
   is restricted to perturbations $\eta$ where the perturbed ball $B(x, r_p(x) + \eta)$ has strictly
   positive probability mass.
   - *Counterexample*: `Papers.arxiv_1907_03813.erratum_uniform_a1_lit_uninhabitable` (proves
     `¬ AssumptionA1UniformLit P m C ε₀` for every probability measure $P$ and $m, C, \varepsilon_0 > 0$).
   - *Repaired definitions & theorems*: `AssumptionA1Uniform` and `AssumptionA1UniformAE` restrict
     the perturbation bound to balls of strictly positive measure (`0 < P.real (Metric.closedBall x (nnRadius P p x + η))`),
     proved in `abs_empNnRadius_sub_nnRadius_le_of_not_vc_support`, `probReal_uniform_dtm_bound`, and
     `probReal_sample_dtm_bound` without needing $\beta_n^2 < p$.

6. **Existential vs. universal radius quantifier in Assumption `(A2)` (`main.tex:243`, `524`)**:
   The literal statement of `(A2)` writes: *"there exists $a = a(x) > 0$, and $r > 0$ such that
   $P_0(B(x, r)) \ge \min\{1, a r^b\}$"*. Holding at a single large radius $r$ provides no local
   lower bound on $P_0(B(x, r))$ for small $r = (t / (a(x)(1 - \varepsilon)))^{1/b}$ as used in
   `main.tex:524`.
   - *Counterexample*: `Papers.arxiv_1907_03813.erratum_prop36_a2_existential` (a two-interval
     mixture $P_0 = \frac{1}{10}\mathrm{Unif}[-10,-9] + \frac{9}{10}\mathrm{Unif}[0,1]$ satisfies
     `AssumptionA2Lit` via $r = 12$, yet violates Proposition 3.6 at $x = -10$).
   - *Repaired definition*: `AssumptionA2` quantifies `∀ r > 0, min 1 (a x * r ^ b) ≤ P₀.real (Metric.closedBall x r)`.

7. **Missing $1/q$ power in threshold formula Eq. (5) (`main.tex:328`, `522`, `537–538`)**:
   In Proposition 3.6, the finite-$q$ threshold formula Eq. (5) writes
   $\frac{m}{1-\varepsilon}(\frac{b+q}{b}(\frac{m-\varepsilon}{m}\eta^q - h))^{-b/q}$, which subtracts
   $h$ directly from the unrooted $q$-th-power integral rather than taking $1/q$-th roots first
   (in `main.tex:522`, Eq. (13) writes $\sup_{x \in A_\eta} d(x)^q < \inf_{y \in S_1} d(y)^q - h$
   instead of $\sup_{x \in A_\eta} d(x) < \inf_{y \in S_1} d(y) - h$, effectively raising
   $d(x) + h < d(y)$ to the $q$-th power without raising $h$ or keeping cross terms, and does not
   match the $q = \infty$ branch $(\eta - h)^{-b}$ as $q \to \infty$).
   - *Counterexample*: `Papers.arxiv_1907_03813.erratum_prop36_literal_g0` ($q = 2$, $\eta = 10$,
     $h = 97$, $m = 1/2$, $\varepsilon = 1/100$, where $d(x) + h > 97 > 12 \ge d(y)$ for all $x \in A_\eta$).
   - *Repaired definition*: `sharpThresholdG0` replaces $(\frac{m-\varepsilon}{m}\eta^q - h)^{-b/q}$ with
     $((\frac{b+q}{b})^{1/q} ((\frac{m-\varepsilon}{m})^{1/q}\eta - h))^{-b}$, matching the $q = \infty$
     formula in the limit and proving `prop_anomaly_separation_pointwise`.

8. **Upper bound $m \le 1 - \varepsilon$ and strict inequality in safety zone `A_η` (`main.tex:324`, `334–339`, `526`)**:
   The integration step $\int_0^m (t / (a(x)(1-\varepsilon)))^{q/b} \, dt = \frac{b}{b+q} m (m/(a(x)(1-\varepsilon)))^{q/b}$
   in `main.tex:526–527` requires $t/(1-\varepsilon) \le 1$ for all $t \le m$ (equivalently $m \le 1 - \varepsilon$, so $\min\{1, a(x) r^b\} = a(x) r^b = t/(1-\varepsilon)$ at $r = (t/(a(x)(1-\varepsilon)))^{1/b}$), which fails when
   $m > 1 - \varepsilon$ because $P_0(B(x, r)) \le 1$. Moreover, on the non-strict set
   $A_\eta = \{x \in S_0 : a(x) \ge g_0\}$, equality $d(x) + h = d(y)$ can hold, whereas strict
   inequality $g_0 < a(x)$ (`safetyZone`) or a strictly smaller sub-zone `A ⊆ safetyZoneLe ... g₁` with
   `g₀ < g₁` (`prop_anomaly_separation_sup_inf`) gives strict separation.
   - *Counterexamples*: `Papers.arxiv_1907_03813.erratum_prop36_requires_m_le_one_sub_eps`
     ($\varepsilon = 1/2, m = 3/4$), `Papers.arxiv_1907_03813.erratum_prop36_nonstrict_safetyZoneLe`
     ($\varepsilon = 0, m = 1/2, q = \infty$, attaining $d(x) + h = d(y)$).
   - *Repaired theorems*: `prop_anomaly_separation_pointwise`, `prop_anomaly_separation_sup_inf`,
     `prop_anomaly_separation_frontier`.

9. **Sign of exponent in full-support remark (`main.tex:349`)**:
   The display writes $\eta > (\frac{m}{m-\varepsilon}(\frac{b}{b+q}(\frac{m}{a_0(1-\varepsilon)})^{q/b} + h))^{-1/q}$
   with a negative exponent $-1/q$ instead of $+1/q$ (and without the $1/q$ DTM root prior to $+ h$).
   - *Counterexample*: `Papers.arxiv_1907_03813.erratum_remark_neg_exponent`.
   - *Repaired theorem*: `full_support_separation_of_a_ge` uses the positive $1/q$ root
     $((m / (m - \varepsilon)) ^ {1/q}) * ((b / (b + q)) ^ {1/q} * (m / (a_0 (1 - \varepsilon))) ^ {1/b} + h) < \eta$.

10. **Nonempty anomalous sample set in Corollary 3.6.1 (`main.tex:357–360`)**:
    In Corollary 3.6.1, $\max_{X_i \in A_\eta} \hat{d}(X_i) < \min_{X_i \in S_1} \hat{d}(X_i)$
    is well-posed when both filtered sample sets $A_\eta \cap \{X_i\}$ and $S_1 \cap \{X_i\}$ are
    nonempty (note that when $\varepsilon = 0$ under `(A0)`, $S_1$ almost surely contains zero sample
    points, where an unguarded $\min_{\emptyset} = +\infty$ or $= 0$ convention would be vacuous or
    false). Under `paperThresholdG0`, empirical separation also fails on positive-probability events.
    - *Counterexample*: `Papers.arxiv_1907_03813.erratum_cor361_sample_literal` (both a $q = 2$,
      $n = 4$ counterexample to literal `paperThresholdG0` and the $\varepsilon = 0$ almost-sure
      emptiness of $S_1 \cap \{X_i\}$).
    - *Repaired theorem*: `cor_sample_anomaly_separation` states both the universal sample-point
      implication `X i ∈ A_η → X j ∈ S₁ → empDtm X m q (X i) < empDtm X m q (X j)` and the
      explicitly guarded `S₀Idx.sup' h₀ ... < S₁Idx.inf' h₁ ...` whenever both filtered index sets
      `S₀Idx` and `S₁Idx` are nonempty.

## Verification

After all source and documentation edits, the following checks passed cleanly:

```bash
lake build --no-ansi -q \
  PaperLib.Statistics.Nonparametric.DistanceToMeasure \
  PaperLib.Probability.EmpiricalProcess.RelativeVCConcentration \
  PaperLib.Probability.EmpiricalProcess.ClosedBallsVC \
  Papers.arxiv_1907_03813.Defs \
  Papers.arxiv_1907_03813.UniformRadiusBounds \
  Papers.arxiv_1907_03813.UniformDtmBounds \
  Papers.arxiv_1907_03813.AnomalySeparation \
  Papers.arxiv_1907_03813.ErrataAssumptions \
  Papers.arxiv_1907_03813.ErrataSeparation \
  Papers.arxiv_1907_03813.ErrataFiniteSample

lean --run scripts/Axioms.lean \
  Papers.arxiv_1907_03813.Defs \
  Papers.arxiv_1907_03813.UniformRadiusBounds \
  Papers.arxiv_1907_03813.UniformDtmBounds \
  Papers.arxiv_1907_03813.AnomalySeparation \
  Papers.arxiv_1907_03813.ErrataAssumptions \
  Papers.arxiv_1907_03813.ErrataSeparation \
  Papers.arxiv_1907_03813.ErrataFiniteSample

lean --run scripts/ModuleSystem.lean \
  Papers.arxiv_1907_03813.Defs \
  Papers.arxiv_1907_03813.UniformRadiusBounds \
  Papers.arxiv_1907_03813.UniformDtmBounds \
  Papers.arxiv_1907_03813.AnomalySeparation \
  Papers.arxiv_1907_03813.ErrataAssumptions \
  Papers.arxiv_1907_03813.ErrataSeparation \
  Papers.arxiv_1907_03813.ErrataFiniteSample

  Papers/arxiv_1907_03813/formalization.yaml
```
