# A Caching Strategy Towards Maximal D2D Assisted Offloading Gain (`arXiv:1908.00786v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yijin Pan, Cunhua Pan, Zhaohui Yang, Ming Chen, and Jiangzhou Wang, *A Caching Strategy Towards Maximal D2D Assisted Offloading Gain* (`arXiv:1908.00786v1`, compiled LaTeX source `2018_07_18_TMC_Version.tex`).

## Scope

All definitions, analytical stochastic-geometry derivations, optimization characterizations, algorithmic convergence/complexity bounds, and formalization-note counterexamples from Sections II–IV of `arXiv:1908.00786v1` are formalized and proved in Lean 4 with zero `sorry`s. Section V (`Numerical Results`, lines 894–1123) consists of Monte Carlo simulation plots (`Figs. 1–12`) rather than mathematical theorems; the parameter configurations of `Fig. 1` (`M = 3`) and `Fig. 5` (`M = 2`) are instantiated as non-vacuity witnesses (`exists_systemParams_fin2`, `exists_systemParams_fin3`, `exists_biased_generalOptimization_fin2`, `exists_biased_p32KKT_fin2`). Intermediate display, sign, and grid-offset discrepancies as well as explicit domain restrictions across Sections III and IV are documented with compiling genuine-carrier counterexamples and exact repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_1908_00786/Model.lean`](Papers/arxiv_1908_00786/Model.lean): System parameter structure `SystemParams`, normalized trust bias (`normalizedTrustBias`), biased received power (`biasedReceivedPower`), received SIR (`receivedSIR`), interference integral constants (`thetaI`, `thetaB`), closed-form performance metrics (`assocProb`, `activeRatio`, `condSuccessProb`, `d2dSuccessProb`, `groupOffloadingGain`, `totalOffloadingGain`), and intended-domain witnesses (`exists_systemParams_fin2`, `exists_systemParams_fin3`).
- [`Papers/arxiv_1908_00786/StochasticGeometry.lean`](Papers/arxiv_1908_00786/StochasticGeometry.lean): Planar 2D homogeneous Poisson point process derivations of Proposition 1 (`assocProb_eq_integral`), Proposition 2 (`activeRatio_eq_voronoi_integral`), Proposition 3 (`laplaceFunctional_d2dInterference_poissonLaw`, `laplaceFunctional_bsInterference_poissonLaw`, `condServingDistPDF`, `condSuccessProb_eq_integral`), improper tail integral (`integral_Ioi_condServingDistPDF`), and Proposition 3 upper-limit counterexample (`errata_condServingDist_upperLimit_counterexample`).
- [`Papers/arxiv_1908_00786/UnbiasedOptimization.lean`](Papers/arxiv_1908_00786/UnbiasedOptimization.lean): Section IV-A unbiased regime (`IsUnbiased`), two-stage decomposition (`unbiased_twoStage_decomposition`), calculus of `successKernel` (`two_mul_successKernelDeriv_add_mul_secondDeriv`, `successKernel_add_mul_deriv`), negative-definite diagonal Hessian (`unbiasedHessian_quadForm_neg`), strict concavity (`strictConcaveOn_unbiasedSubObj`), KKT optimality (`isMax_of_isUnbiasedKKT`), clipped water-filling closed-form allocation (`waterFillCache_isUniqueGlobalMax`, `waterFillLevel_closedForm_dichotomy`), 1D search grid (`unbiasedSearchGrid_card_and_approx`), and Section IV-A display-discrepancy counterexamples (`errata_P22_missing_ur_factor_counterexample`, `errata_diff2rd_exponent_counterexample`, `errata_unbiasedKKT_missing_boxMultipliers_counterexample`, `errata_gradLowerBound_expSign_counterexample`).
- [`Papers/arxiv_1908_00786/GeneralOptimization.lean`](Papers/arxiv_1908_00786/GeneralOptimization.lean): Section IV-B general weighted regime (`generalActiveRatio`, `generalPhiTerm`, `generalSubObj`), negative-definite Hessian and strict concavity (`generalHessianMatrix_negDef`, `strictConcaveOn_generalSubObj`), feasible `y`-interval bounds (`weightedCacheDensity_mem_yBounds`), orthogonal gradient projection (`projMatrix`, `dotProduct_projMatrix_mulVec`), exact box line search (`mem_stepInterval_iff`, `gradProjStep_properties`), Algorithm 1 trajectory stopping and 2D grid (`gradProjTrajectory_invariant_and_stops`, `alg1Grid_bounds_and_card`), floating-point operation count (`gradProj_flop_count_eq`, `gradProj_flop_count_le_bigO`), biased non-vacuity witness (`exists_biased_generalOptimization_fin2`), and Section IV-B display-discrepancy counterexamples (`errata_P3_missing_ur_factor_counterexample`, `errata_alg0_yGrid_missing_offset_counterexample`).
- [`Papers/arxiv_1908_00786/AsymptoticOptimization.lean`](Papers/arxiv_1908_00786/AsymptoticOptimization.lean): Section IV-C large-range (`R → ∞`) limits (`tendsto_assocProb_atTop_maxDist`, `tendsto_activeRatio_atTop_maxDist`, `tendsto_d2dSuccessProb_atTop_maxDist`), LP lower bound `yMinLP` (`exists_isMinOn_yMinLP`), active-ratio upper bound (`asympActiveRatio_le_activeRatioUpperBound`), asymptotic success probability lower bound (`asympSuccessProbLowerBound_le_asympD2DSuccessProb`), epigraph equivalence (`epigraph_P32_equiv_P41`, `epigraph_P41_iff_exists_P32`), Proposition 4 (`proposition4_dinkelbach_kkt_optimality`), Algorithm 2 Armijo damping and KKT optimality (`alg2Armijo_holds_one`, `alg2StoppingPoint_isKKT`), KKT existence and biased non-vacuity witness (`exists_p32KKT`, `exists_biased_p32KKT_fin2`), and Section IV-C display-discrepancy counterexamples (`errata_KT1_missing_activeRatio_counterexample`, `errata_KT1_literal_counterexample`, `errata_KT5_sign_counterexample`).

## Source & Attribution

- **Title**: *A Caching Strategy Towards Maximal D2D Assisted Offloading Gain*
- **Author(s)**: Yijin Pan, Cunhua Pan, Zhaohui Yang, Ming Chen, Jiangzhou Wang
- **Copyright**: Copyright © 2019 Yijin Pan, Cunhua Pan, Zhaohui Yang, Ming Chen, Jiangzhou Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.00786 (`arXiv:1908.00786v1`); arXiv eess.SP (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records algebraic, sign, integration-limit, and grid-offset discrepancies, together with two explicit domain restrictions, identified in the compiled LaTeX source `2018_07_18_TMC_Version.tex` (`arXiv:1908.00786v1`) during formalization. Each discrepancy has a compiling genuine-carrier counterexample and an exact repaired theorem inside `Papers.arxiv_1908_00786`; none undermines the validity of the paper's main propositions or algorithms under the corrected formulas.

### 1. Section III, Proof of Proposition 3 (Eq. (26), lines 422–423): Infinite Upper Integration Limit in $\mathbb{P}[R_m > x]$

- **Compiled text**: In the derivation of the conditional serving distance distribution (Eq. (26), lines 419–424), the outer integral is written with upper limit $\infty$:
  $$\mathbb{P}[R_m > x] = \frac{1}{\mathcal{P}_m} \int_x^{\infty} 2\pi c_m r \exp\left(-\pi \sum_{i=1}^M c_i \left(\frac{B_i}{B_m}\right)^{\frac{2}{\alpha}} r^2\right) \mathrm{d}r.$$
- **Correction**: Because D2D association is restricted to the maximum transmission distance $R$ ($0 < R_m \le R$, Eq. (9), line 307), the upper integration limit is $R$, not $\infty$. Integrating $f_{R_m}(r)$ over $(0, \infty)$ yields $\mathcal{P}_m^{-1} \frac{B_m^{2/\alpha} c_m}{\sum_i B_i^{2/\alpha} c_i} = (1 - \exp(-\pi B_m^{-2/\alpha} (\sum_i c_i B_i^{2/\alpha}) R^2))^{-1} > 1$, and the tail over $(R, \infty)$ remains strictly positive. Proved in `Papers.arxiv_1908_00786.integral_Ioi_condServingDistPDF` and `Papers.arxiv_1908_00786.errata_condServingDist_upperLimit_counterexample` (`StochasticGeometry.lean`), while normalization on $[0, R]$ and Proposition 3 hold cleanly in `integral_condServingDistPDF` and `condSuccessProb_eq_integral`.

### 2. Section IV-A, Eq. (36) (line 523): Omitted $(\lambda_0 - \bar{x})$ Factor in Outer Search Objective

- **Compiled text**: Eq. (36) (line 523) writes
  $$x^* = \arg\max_{\bar{x} \in [0, \lambda_0]} \mathcal{F}^*(\bm{c}^*|\bar{x}).$$
- **Correction**: By the objective of $\mathcal{P}2.2$ (Eq. (35a), line 513), the outer search over $\bar{x} \in [0, \lambda_0]$ maximizes $(\lambda_0 - \bar{x}) \mathcal{F}^*(\bm{c}^*|\bar{x})$ (equivalently $\pi R^2 (\lambda_0 - \bar{x}) \mathcal{F}^*(\bm{c}^*|\bar{x})$). Without $(\lambda_0 - \bar{x})$, $\mathcal{F}^*(\bm{c}^*|\bar{x})$ attains a strictly higher value at the zero-offloading boundary $\bar{x} = \lambda_0$ (`c = \lambda`, `totalOffloadingGain = 0`) than at interior allocations with positive offloading gain. Proved in `Papers.arxiv_1908_00786.errata_P22_missing_ur_factor_counterexample` (`UnbiasedOptimization.lean`), with the exact decomposition proved in `unbiased_twoStage_decomposition`.

### 3. Section IV-A, Eq. (39) (line 550): Exponent Typo in Intermediate Fraction

- **Compiled text**: For $f(t) = (1 - e^{-t})/t$, Eq. (39) (line 550) writes
  $$2 f'(\varphi_m) + \varphi_m f''(\varphi_m) = \frac{-e^{-\varphi_m}\varphi_m^2}{\varphi_m^3} < 0.$$
- **Correction**: Using $f'(t) = e^{-t}(t - e^t + 1)/t^2$ and $f''(t) = e^{-t}(-2 + 2e^t - 2t - t^2)/t^3$,
  $$2 f'(t) + t f''(t) = \frac{e^{-t}(2t - 2e^t + 2 - 2 + 2e^t - 2t - t^2)}{t^2} = -e^{-t} < 0$$
  (or $\frac{-e^{-\varphi_m}\varphi_m^3}{\varphi_m^3}$ if kept over $\varphi_m^3$). Whenever $\varphi_m > 1$, $-e^{-\varphi_m} \neq (-e^{-\varphi_m}\varphi_m^2)/\varphi_m^3$. Proved in `Papers.arxiv_1908_00786.errata_diff2rd_exponent_counterexample`, with exact identity and negativity in `two_mul_successKernelDeriv_add_mul_secondDeriv` and `two_mul_successKernelDeriv_add_mul_secondDeriv_neg` (`UnbiasedOptimization.lean`).

### 4. Section IV-A, Eq. (41) (line 561): Omitted Box-Constraint Multipliers

- **Compiled text**: Eqs. (40)–(42) (lines 556–563) introduce only the equality multiplier $\eta$ and write Eq. (41) as
  $$\frac{\partial \mathcal{L}}{\partial c_m} = -f(\varphi_m) - \theta_I \rho \pi R^2 c_m f'(\varphi_m) + \eta = 0, \quad \forall m \in \mathcal{M}.$$
- **Correction**: Because of the box constraints $0 \le c_m \le \lambda_m$ in $\mathcal{P}2.1$ (Eq. (33c), line 496), stationarity includes complementary lower/upper box multipliers $\mu_m, \nu_m \ge 0$ (`-g(c_m) + \eta - \mu_m + \nu_m = 0`), yielding the clipped water-filling solution $c_m^* = [C_0(\eta)]_0^{\lambda_m}$ (Eq. (45)). Using the paper's 1-based group indexing (where $\lambda_0 = \sum_{m=1}^M \lambda_m$ denotes total interested user density), at an active-box optimum with $c_1^* = \lambda_1 < c_2^*$ (witnessed for $M = 2$ in `exists_unbiased_waterFill_fin2` with $\lambda_1 = 0.01$, $\lambda_2 = 0.03$, $\bar{x} = 0.03$, and $c_1^* = 0.01 < 0.02 = c_2^*$), strict decreasing monotonicity of $g$ yields $g(c_1^*) > g(c_2^*)$, so no single scalar $\eta$ satisfies $-g(c_m^*) + \eta = 0$ simultaneously for both groups. Proved in `Papers.arxiv_1908_00786.errata_unbiasedKKT_missing_boxMultipliers_counterexample`, with full KKT sufficiency and clipped water-filling optimality proved in `isMax_of_isUnbiasedKKT` and `waterFillCache_isUniqueGlobalMax` (`UnbiasedOptimization.lean`).

### 5. Section IV-A, Eq. (44) (line 572): Exponent Sign in $f(\varphi_m) + \varphi_m f'(\varphi_m)$

- **Compiled text**: Eq. (44) (line 572) writes
  $$g(c_m) \ge f(\varphi_m(c_m)) + \varphi_m f'(\varphi_m(c_m)) = e^{\varphi_m} > 0.$$
- **Correction**: Simplifying gives
  $$f(t) + t f'(t) = \frac{1 - e^{-t}}{t} + \frac{e^{-t}(t - e^t + 1)}{t} = e^{-t} > 0.$$
  Thus the right-hand side is $e^{-\varphi_m}$ rather than $e^{\varphi_m}$, and $g(c_m) \le f(\varphi_m) < 1 < e^{\varphi_m}$ for every $\varphi_m > 0$. Proved in `Papers.arxiv_1908_00786.errata_gradLowerBound_expSign_counterexample`, with the exact identity and positivity bound in `successKernel_add_mul_deriv` and `exp_neg_lt_unbiasedGradComponent` (`UnbiasedOptimization.lean`).

### 6. Section IV-B, Eq. (53) (line 670) & Algorithm 1 (line 686): Omitted $(\lambda_0 - \bar{x})$ Factor and Missing $y_d(\bar{x})$ Grid Offset

- **Compiled text**:
  1. Eq. (53) (line 670) writes $(x^*, y^*) = \arg\max_{\{\bar{x}, \bar{y}\}} \mathcal{F}^*(\bm{c}^*|\bar{x}, \bar{y})$.
  2. Algorithm 1 step 2 (line 686) loops over $\bar{y} = y_d(\bar{x}), \delta_y, 2\delta_y, \dots, \lfloor (y_u(\bar{x}) - y_d(\bar{x})) / \delta_y \rfloor \delta_y$.
- **Correction**:
  1. The global objective is $U(\bar{x}, \bar{y}) = \pi R^2 (\lambda_0 - \bar{x}) \mathcal{F}^*(\bm{c}^*|\bar{x}, \bar{y})$ (matching Algorithm 1 step 10, line 694, up to the constant factor $\pi R^2$). Without $(\lambda_0 - \bar{x})$, full caching $\bm{c} = \bm{\lambda}$ (`totalOffloadingGain = 0`) dominates interior allocations with positive offloading gain. Proved in `Papers.arxiv_1908_00786.errata_P3_missing_ur_factor_counterexample` (`GeneralOptimization.lean`).
  2. The $y$-grid over $[y_d(\bar{x}), y_u(\bar{x})]$ must offset each step by $y_d(\bar{x})$, i.e., $\bar{y} = y_d(\bar{x}) + k \delta_y$ for $0 \le k \le \lfloor (y_u(\bar{x}) - y_d(\bar{x})) / \delta_y \rfloor$ (`alg1YGrid`). Without the $y_d(\bar{x})$ offset, points $k \delta_y$ can fall strictly below $y_d(\bar{x})$, admitting no feasible cache vector $\bm{c}$. Proved in `Papers.arxiv_1908_00786.errata_alg0_yGrid_missing_offset_counterexample`, with the corrected 2D grid bounds verified in `alg1Grid_bounds_and_card` (`GeneralOptimization.lean`).

### 7. Section IV-C, Proof of Proposition 4, Eq. (68) (line 813), Eq. (72) (line 817), and line 829

- **Compiled text**: In the KKT system (Eqs. (68)–(74)) for Problem (63):
  1. Eq. (68) (line 813) states $-\sum_{i=1}^M \beta_i^* u_i^* v_i - u_m^* \beta_m^* v_m \theta_I + u_m^* v_m - \zeta^* = 0$, $\forall m \in \mathcal{M}$.
  2. Eq. (72) (line 817) states $c_m^* v_m - \beta_m^* \phi_m(\bm{c}^*) \le 0$, $\forall m \in \mathcal{M}$.
  3. Line 829 cites Eqs. (68), (71), (74), and (74).
- **Correction**:
  1. Because $\phi_i(\bm{c}) = \sum_{k=1}^M c_k v_k + \lambda_B \theta_B v_i + \overline{\rho}_i c_i \theta_I v_i$ (line 766), $\frac{\partial \phi_i}{\partial c_m} = v_m + \delta_{im} \overline{\rho}_m \theta_I v_m$, so differentiating $-\sum_{i=1}^M u_i^* (\beta_i^* \phi_i(\bm{c}) - c_i v_i)$ with respect to $c_m$ gives $-\sum_{i=1}^M \beta_i^* u_i^* v_m - u_m^* \beta_m^* \overline{\rho}_m v_m \theta_I + u_m^* v_m - \zeta^*$ (together with box multipliers for $0 \le c_m^* \le \lambda_m$): Eq. (68) both mismatches $v_i$ for $v_m$ in the sum and omits $\overline{\rho}_m$ in the interference term. Both discrepancies strictly separate the literal display from the true Lagrangian partial derivative on the two-group network of Fig. 5, as proved in `Papers.arxiv_1908_00786.errata_KT1_missing_activeRatio_counterexample` and `Papers.arxiv_1908_00786.errata_KT1_literal_counterexample` (`AsymptoticOptimization.lean`).
  2. Primal feasibility of $\frac{c_m v_m}{\phi_m(\bm{c})} \ge \beta_m$ (Eq. (63b), line 775) is $c_m^* v_m - \beta_m^* \phi_m(\bm{c}^*) \ge 0$ (Eq. (66), line 801), reversing the inequality sign in Eq. (72); see `Papers.arxiv_1908_00786.errata_KT5_sign_counterexample` (`AsymptoticOptimization.lean`).
  3. Line 829 duplicates Eq. (74) in place of Eqs. (73) and (74). Proposition 4 (`proposition4_dinkelbach_kkt_optimality`) holds unconditionally with the exact KKT conditions `IsP32KKT`.

### 8. Sections IV-A & IV-B (Eqs. (37)–(39), lines 531–552; lines 643–644): Interior Condition $\bar{x} < \lambda_0$ for Strict Negative Definiteness of the Hessian

- **Domain restriction**: In both the unbiased regime (Eq. (37), line 536) and the general weighted regime (lines 643–644), the diagonal Hessian entries $h_{m,m} = \theta_I \rho_m \pi R^2 (2f'(\varphi_m) + c_m \theta_I \rho_m \pi R^2 f''(\varphi_m))$ contain the active-transmitter ratio $\rho_m$ as a multiplicative factor. At the boundary $\bar{x} = \lambda_0$ (zero requesting users, $\lambda_0 - \bar{x} = 0$), $\rho = 0$ (respectively $\rho_m = 0$) and the Hessian matrix vanishes identically ($\mathbf{H} = \mathbf{0}$), so the subproblem objective is linear rather than strictly concave on that boundary.
- **Formalization**: Strict negative definiteness and strict concavity require the interior condition $\bar{x} < \lambda_0$ (equivalently $\rho > 0$ / $\rho_m > 0$), as stated explicitly in `unbiasedHessian_quadForm_neg`, `strictConcaveOn_unbiasedSubObj` (`UnbiasedOptimization.lean`), `generalHessianMatrix_negDef`, and `strictConcaveOn_generalSubObj` (`GeneralOptimization.lean`). Weak concavity (`concaveOn_generalSubObj`, `concaveOn_generalSubObj_nonneg`) and unique clipped water-filling optimality (`waterFillCache_isUniqueGlobalMax`) still hold over the full closed interval $\bar{x} \in [0, \lambda_0]$.

### 9. Section IV-B, Eq. (51) (line 654): Non-Uniform Trust Biases for Invertibility of $\bm{N}\bm{N}^T$

- **Domain restriction**: In the gradient projection direction $\bm{p}^{(t)} = [\bm{I}_M - \bm{N}^T (\bm{N}\bm{N}^T)^{-1} \bm{N}] \bm{g}^{(t)}$ (Eq. (51), line 654), the equality-constraint matrix $\bm{N} = [\bm{1}_M, \bm{v}]^T \in \mathbb{R}^{2 \times M}$ has Gram determinant $\det(\bm{N}\bm{N}^T) = \frac{1}{2}\sum_{i=1}^M \sum_{j=1}^M (v_i - v_j)^2$. When all groups share the same trust bias ($B_1 = \dots = B_M$, i.e., the unbiased regime of Section IV-A), the two rows of $\bm{N}$ are collinear and $\det(\bm{N}\bm{N}^T) = 0$, so $(\bm{N}\bm{N}^T)^{-1}$ is undefined.
- **Formalization**: Invertibility of $\bm{N}\bm{N}^T$ is proved under the non-uniform bias hypothesis $\exists m_1, m_2 \in \mathcal{M},\ B_{m_1} \neq B_{m_2}$ (`isUnit_constraintGram_of_trustBias_ne` in `GeneralOptimization.lean`), while the equal-bias case reduces directly to Section IV-A's closed-form water-filling solution.

### Minor Notational Notes

The following typographical details do not affect theorem statements or proofs:

- **Lines 339, 345–346, 359, 362–364 (`Proposition 2` proof)**: Uses $\rho_i$, $\bar{\rho}_m$, and $\tilde{\rho}_m$ interchangeably for the inactive probability, writes $\mathrm{d}x$ instead of $\mathrm{d}s$ in Eq. (18) (line 362), and shadows index $m$ inside $\sum_{m=1}^M (\lambda_m - c_m)$.
- **Lines 439–441 (`Proposition 3` proof)**: Locally omits $\pi R^2$ from $\varphi_m$ relative to line 379 and Eq. (30) (line 450).
- **Eqs. (40)–(41) (lines 556, 561, Section IV-A)**: Writes $\mathcal{L}_0$ on line 556 and $\mathcal{L}$ on line 561.
- **Line 588 & Eq. (46) (lines 591–596, Section IV-A)**: Line 588 omits $\le$ before $\lambda_M$; in Eq. (46) (lines 591–596), uniqueness of $C_0(\eta)$ at the upper boundary $\bar{x} = \lambda_0$ requires restricting $C_0(\eta) \in [0, \lambda_M]$.
- **Eq. (47a) (line 625, Section IV-B)**: Writes summation index $i = 1$ with summand $c_m f(\varphi_m(c_m))$.
- **Line 665 (Section IV-B)**: Describes the objective in line search Eq. (52) as increasing in $s^{(t)}$; being strictly concave on the feasible segment, it is unimodal (increasing up to the optimal step $s^*$ and potentially decreasing thereafter within the box).
- **Algorithm 1 (line 697, Section IV-B)**: Uses $\mathbb{Z}$ to denote the finite two-dimensional search grid.
- **Lines 706–710 (Section IV-B)**: Exact flop count $\frac{2}{3} 2^3 + 8M 2^2 + 8M 2^3 + 2M^2 = 2M^2 + 96M + \frac{16}{3} \le 3M^2 + 192M$ for all $M \ge 1$ (`gradProj_flop_count_eq`, `gradProj_flop_count_le_bigO`).
- **Eq. (67) (lines 805–807, Section IV-C)**: Signature $\mathcal{L}(\bm{c}, \bm{\beta}, \bm{u}, \eta)$ writes $\eta$ while the body uses multiplier $\zeta$.
- **Line 1051 (Section V, Fig. 8 text)**: Prints $\lambda_1 = 0.04, \lambda_1 = 0.02$ instead of $\lambda_1 = 0.04, \lambda_2 = 0.02$.
