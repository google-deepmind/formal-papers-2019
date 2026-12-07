# Simple Smoothness Indicator WENO-Z Scheme for Hyperbolic Conservation Laws (`arXiv:1909.13023v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor formula, coefficient, and hypothesis discrepancies observed in the compiled preprint `Manuscript.tex` (`arXiv:1909.13023v1`, dated 2019-09-28; published in *Applied Numerical Mathematics*, DOI `10.1016/j.apnum.2020.06.006`). Each entry cites the exact compiled source location, states the mathematical discrepancy, points to a compiling Lean counterexample on genuine objects satisfying the standing assumptions of the preprint, and points to the amended Lean theorem.

Note that the qualitative conclusions of Sections 2 and 3 (fourth-order accuracy of WENO-LOC, fifth-order accuracy of WENO-JS5 in smooth monotone regions, fifth-order accuracy of WENO-UD5 in smooth regions and at first-order critical points with $p = 2$, and fifth-order global accuracy at arbitrary critical points with $\epsilon = \Delta x^2, p = 2$) all hold as stated.

---

### 1. Typographical index in the quadratic substencil polynomial $p^1(x)$

- **Source location**: `Manuscript.tex`, Section 2.1, line 193 (`arXiv:1909.13023v1`).
- **Note**: The constant term of $p^1(x)$ is printed as $(-f_{i-1} + 26 f_{i-1} - f_{i+1})$ rather than $(-f_{i-1} + 26 f_i - f_{i+1})$. With the printed index $f_{i-1}$, the polynomial fails to interpolate the cell averages $f_{i-1}, f_i, f_{i+1}$ and does not evaluate at $\eta = 1/2$ to the stated interface flux $\hat{f}^1_{i+1/2} = \frac{1}{6}(-f_{i-1} + 5 f_i + 2 f_{i+1})$ (eq. (2.11), line 202).
- **Counterexample**: `Papers.arxiv_1909_13023.erratum_subPoly1Literal_counterexample` (`Papers/arxiv_1909_13023/ClassicalSchemes.lean`) evaluates the literal expression `weno5SubPoly1Literal` on the unit impulse stencil `![0, 0, 1, 0, 0]`, giving cell average $-1/12 \ne 1$ on $[-1/2, 1/2]$ and interface value $-1/4 \ne 5/6$.
- **Formalized statement**: `NumericalAnalysis.weno5SubPoly 1` (`PaperLib/NumericalAnalysis/FiniteDifference/Weno5.lean`) with `intervalIntegral_weno5SubPoly` and `weno5SubPoly_eval_half`.

---

### 2. Omitted $\mp \frac{2}{3} f'_i f^{(4)}_i \Delta x^5$ term in the WENO-LOC smoothness indicator expansions

- **Source location**: `Manuscript.tex`, Section 2.2, eq. (2.22), lines 293 and 295 (`arXiv:1909.13023v1`).
- **Note**: The $\Delta x^5$ terms of $\beta_0$ and $\beta_2$ are listed as $-\frac{23}{6} f''_i f'''_i \Delta x^5$ and $+\frac{23}{6} f''_i f'''_i \Delta x^5$ (up to $O(\Delta x^6)$), omitting the $-\frac{2}{3} f'_i f^{(4)}_i \Delta x^5$ term in $\beta_0$ and $+\frac{2}{3} f'_i f^{(4)}_i \Delta x^5$ term in $\beta_2$.
- **Counterexample**: `Papers.arxiv_1909_13023.erratum_wenoLocBeta_taylor_dx5_counterexample` (`Papers/arxiv_1909_13023/ClassicalSchemes.lean`) tests the smooth function $f(t) = t + t^4 / 24$ at $x = 0$ ($f'(0) = 1$, $f''(0) = f'''(0) = 0$, $f^{(4)}(0) = 1$) and proves that $\beta_0(h) - h^2$ is not $O(h^6)$ (its leading perturbation is $-\frac{2}{3} h^5$).
- **Formalized statement**: `Papers.arxiv_1909_13023.weno5LocBeta_zero_taylor_isBigO` and `Papers.arxiv_1909_13023.weno5LocBeta_two_taylor_isBigO` (`Papers/arxiv_1909_13023/ClassicalSchemes.lean`).

---

### 3. Leading $O(\Delta x)$ coefficients of the WENO-LOC nonlinear weights

- **Source location**: `Manuscript.tex`, Section 2.2, eq. (2.23), lines 305–307 (`arXiv:1909.13023v1`).
- **Note**: The normalized WENO-LOC weights (for $f'_i \ne 0$, $p = 2$, $\epsilon = 0$) are written as $\omega_0 = \frac{1}{10} + \frac{2 f''_i}{5 f'_i} \Delta x + O(\Delta x^2)$, $\omega_1 = \frac{6}{10} + O(\Delta x^4)$, and $\omega_2 = \frac{3}{10} - \frac{6 f''_i}{5 f'_i} \Delta x + O(\Delta x^2)$. The $O(\Delta x)$ coefficients $\frac{2}{5}, 0, -\frac{6}{5}$ come from expanding $\alpha_k$ without dividing by the $O(\Delta x)$ term of $\sum_l \alpha_l$ (note $\frac{2}{5} + 0 - \frac{6}{5} = -\frac{4}{5} \ne 0$, violating $\sum_k \omega_k = 1$). The exact normalized leading coefficients are $+\frac{12}{25}$, $+\frac{12}{25}$, and $-\frac{24}{25}$, which sum to $0$.
- **Counterexample**: `Papers.arxiv_1909_13023.erratum_wenoLocWeight_WL1_counterexample` (`Papers/arxiv_1909_13023/ClassicalSchemes.lean`) evaluates the WENO-LOC weight $\omega_1$ on the smooth monotone function $f(t) = t + t^2 / 2$ at $x = 0$ ($f'(0) = f''(0) = 1$) and proves that $\omega_1(h) - \frac{6}{10}$ is not $O(h^2)$ (hence not $O(h^4)$).
- **Formalized statement**: `Papers.arxiv_1909_13023.wenoLocWeight_taylor_isBigO` and `Papers.arxiv_1909_13023.wenoLoc_smooth_fourth_order` (`Papers/arxiv_1909_13023/ClassicalSchemes.lean`).

---

### 4. Derivative order in the WENO-JS5 nonlinear weight expansion

- **Source location**: `Manuscript.tex`, Section 2.3, eq. (2.27), lines 339–341 (`arXiv:1909.13023v1`).
- **Note**: The leading $O(\Delta x^2)$ terms of the WENO-JS5 weights are printed with the ratio $f''_i / f'_i$ rather than $f'''_i / f'_i$. The rational coefficients $\frac{3}{25}, -\frac{12}{25}, \frac{9}{25}$ are exact once multiplied by $f'''_i / f'_i$.
- **Counterexample**: `Papers.arxiv_1909_13023.erratum_wenoJSWeight_WJS12_counterexample` (`Papers/arxiv_1909_13023/ClassicalSchemes.lean`) evaluates the WENO-JS5 weights on the smooth monotone quadratic $f(t) = t + t^2 / 2$ at $x = 0$ ($f'(0) = 1$, $f''(0) = 1$, $f'''(0) = 0$), where all three Jiang–Shu indicators are identically $h^2 + \frac{13}{12} h^4$, so $\omega_k(h) = d_k$ identically, giving a counterexample to $\omega_0(h) = \frac{1}{10} + \frac{3}{25} \frac{f''(0)}{f'(0)} h^2 + O(h^3)$.
- **Formalized statement**: `Papers.arxiv_1909_13023.wenoJSWeight_taylor_isBigO` and `Papers.arxiv_1909_13023.wenoJS_smooth_fifth_order` (`Papers/arxiv_1909_13023/ClassicalSchemes.lean`).

---

### 5. Omitted absolute-value bars in the smooth-region WENO-UD5 unnormalized weights

- **Source location**: `Manuscript.tex`, Section 3, lines 369–375 (`arXiv:1909.13023v1`).
- **Note**: Because $\zeta = 2 |f''_i f^{(4)}_i + (f'''_i)^2| \Delta x^6 + O(\Delta x^8)$ is nonnegative, the $O(\Delta x^4)$ coefficient in $\alpha_k$ and $\sum_k \alpha_k$ for $p = 1$ carries the absolute value $|f''_i f^{(4)}_i + (f'''_i)^2| / (f'_i)^2$ rather than the signed expression $(f''_i f^{(4)}_i + (f'''_i)^2) / (f'_i)^2$. (The normalized weights $\omega_k = d_k + O(\Delta x^5)$ in eq. (3.4) are unaffected because the $O(\Delta x^4)$ terms cancel.)
- **Counterexample**: `Papers.arxiv_1909_13023.erratum_wenoUD5_alpha_smooth_counterexample` (`Papers/arxiv_1909_13023/WenoUD5.lean`) tests the smooth monotone function $f(t) = t + t^2 / 2 - t^4 / 24$ at $x = 0$ ($f'(0) = 1$, $f''(0) = 1$, $f'''(0) = 0$, $f^{(4)}(0) = -1$), where $f'' f^{(4)} + (f''')^2 = -1 < 0$ and $\alpha_0(h) = \frac{1}{10} + \frac{1}{5} h^4 + O(h^5) \ne \frac{1}{10} - \frac{1}{5} h^4 + O(h^5)$.
- **Formalized statement**: `Papers.arxiv_1909_13023.wenoUD5Alpha_smooth_p1_taylor` and `Papers.arxiv_1909_13023.sum_wenoUD5Alpha_smooth_p1_taylor` (`Papers/arxiv_1909_13023/WenoUD5.lean`).

---

### 6. Leading $O(\Delta x^2)$ coefficient of $\omega_0$ at first-order critical points for $p = 1$

- **Source location**: `Manuscript.tex`, Section 3, eq. (3.5), lines 386–388 (`arXiv:1909.13023v1`).
- **Note**: At a first-order critical point ($f'_i = 0, f''_i \ne 0$) with $p = 1$, the $\omega_0$ perturbation coefficient is printed as $+\frac{752}{1125}$ (and absolute-value bars around $\frac{f^{(4)}_i}{f''_i} + \frac{(f'''_i)^2}{(f''_i)^2}$ are omitted). The coefficients for $\omega_1$ ($+\frac{64}{375}$) and $\omega_2$ ($-\frac{16}{125}$) are exact once multiplied by $|\frac{f^{(4)}_i}{f''_i} + \frac{(f'''_i)^2}{(f''_i)^2}|$, while the exact coefficient for $\omega_0$ is $-\frac{16}{375}$ (so that $-\frac{16}{375} + \frac{64}{375} - \frac{16}{125} = 0$, whereas $\frac{752}{1125} + \frac{64}{375} - \frac{16}{125} = \frac{32}{45} \ne 0$).
- **Counterexample**: `Papers.arxiv_1909_13023.erratum_wenoUD5_crit1_p1_counterexample` (`Papers/arxiv_1909_13023/WenoUD5.lean`) evaluates $\omega_0$ on $f(t) = t^2 / 2 + t^4 / 24$ at $x = 0$ and refutes $\omega_0(h) = \frac{1}{10} + \frac{752}{1125} h^2 + O(h^3)$.
- **Formalized statement**: `Papers.arxiv_1909_13023.wenoUD5Weight_crit1_p1_taylor` and `Papers.arxiv_1909_13023.wenoUD5Weight_crit1_p1_not_isBigO_cube` (`Papers/arxiv_1909_13023/WenoUD5.lean`).

---

### 7. Leading $O(\Delta x^4)$ coefficients at first-order critical points for $p = 2$

- **Source location**: `Manuscript.tex`, Section 3, lines 396–398 (`arXiv:1909.13023v1`).
- **Note**: At a first-order critical point ($f'_i = 0, f''_i \ne 0$) with $p = 2$, the $O(\Delta x^4)$ weight coefficients are printed as $-\frac{681}{686}$, $+\frac{761}{2369}$, and $-\frac{457}{1995}$ (whose sum is $-\frac{417102289}{463163190} \ne 0$). The exact normalized leading coefficients are $-\frac{1792}{16875}$, $+\frac{7168}{16875}$, and $-\frac{1792}{5625}$ (which sum to $0$).
- **Counterexample**: `Papers.arxiv_1909_13023.erratum_wenoUD5_crit1_p2_counterexample` (`Papers/arxiv_1909_13023/WenoUD5.lean`) evaluates $\omega_0$ on $f(t) = t^2 / 2 + t^4 / 24$ at $x = 0$ and refutes $\omega_0(h) = \frac{1}{10} - \frac{681}{686} h^4 + O(h^5)$.
- **Formalized statement**: `Papers.arxiv_1909_13023.wenoUD5Weight_crit1_p2_taylor` and `Papers.arxiv_1909_13023.wenoUD5_crit1_p2_fifth_order` (`Papers/arxiv_1909_13023/WenoUD5.lean`).

---

### 8. Missing lower bound $3/p \le m$ in Theorem 3.1, Part 2

- **Source location**: `Manuscript.tex`, Section 3.4, Theorem 3.1 (Part 2), lines 678–700 (`arXiv:1909.13023v1`).
- **Note**: Theorem 3.1 assumes $\epsilon = \Delta x^m$ with $m \in \mathbb{R}^+$, $m \le 6 - \frac{3}{p}$, and $p = 2$. While this upper bound ($m \le \frac{9}{2}$) is sufficient for Part 1 (smooth regions and arbitrary critical points), Part 2 (third-order reconstruction $O(\Delta x^3)$ on a discontinuous stencil containing a smooth substencil) also requires the lower bound $\frac{3}{p} \le m$ (i.e. $\frac{3}{2} \le m \le \frac{9}{2}$ for $p = 2$). When $0 < m < \frac{3}{2}$, the regularization $\epsilon = \Delta x^m$ dominates the smooth indicator $\beta_C = O(\Delta x^2)$, so $\omega_D = \Theta(\Delta x^{2m})$ and the reconstruction error degrades to $\Theta(\Delta x^{2m}) \ne O(\Delta x^3)$.
- **Counterexample**: `Papers.arxiv_1909_13023.erratum_thm3_1_part2_counterexample` (`Papers/arxiv_1909_13023/ConsistencyENO.lean`) evaluates the WENO-UD5 cell-average reconstruction with $m = 1, p = 2$ (which satisfies $0 < 1 \le 6 - \frac{3}{2}$) on the unit step function $f(y) = \mathbf{1}_{y > 0}$ at $x_i = -h$ (interface $x_{i+1/2} = -h/2$ strictly inside the smooth region $\{y < 0\}$, where $S_0$ is smooth and $S_1, S_2$ cross the jump at $0$) and proves that the reconstruction error satisfies $|f(-h/2) - \hat{f}(-h/2)| \ge \frac{1}{100} h^2$ for small $h > 0$, hence is not $O(h^3)$.
- **Formalized statement**: `Papers.arxiv_1909_13023.thm3_1_part2_repaired` and `Papers.arxiv_1909_13023.thm3_1_part2_single_jump` (`Papers/arxiv_1909_13023/ConsistencyENO.lean`), which hold for $\frac{3}{p} \le m \le 6 - \frac{3}{p}$ and $3 \le 2 p$ (in particular $\frac{3}{2} \le m \le \frac{9}{2}$ for $p = 2$, including the preprint's recommended choice $\epsilon = \Delta x^2, p = 2$).

---

### 9. Substencil multiplication count in the WENO-UD5 computational-cost table

- **Source location**: `Manuscript.tex`, Section 3.4, computational cost table row 1, line 813 (`arXiv:1909.13023v1`).
- **Note**: Row 1 (*Cost per substencil* $\alpha_k$) lists $\{2\pm, 0\times, 1\div\} + C(\beta_k) + C(p) + C(\zeta)$ for WENO-UD5, omitting the single multiplication by $d_k$ in $\alpha_k = d_k (1 + (\zeta / (\beta_k + \epsilon))^p)$, whereas Row 2 (*Cost per stencil* $\alpha$, line 815) correctly accounts for $3\times$ across the three substencils (`{6±, 3×, 3÷} + 3 C(β_k) + 3 C(p) + C(ζ)`).
- **Counterexample**: `Papers.arxiv_1909_13023.erratum_wenoUD5_substencil_cost` (`Papers/arxiv_1909_13023/WenoUD5.lean`) proves that the arithmetic expression tree `wenoUD5AlphaExpr` realizing $\alpha_k$ has operation count $\{2\pm, 1\times, 1\div\} + C(\beta_k) + C(p) + C(\zeta) \ne \{2\pm, 0\times, 1\div\} + C(\beta_k) + C(p) + C(\zeta)$.
- **Formalized statement**: `Papers.arxiv_1909_13023.wenoUD5AlphaExpr_opCost` and `Papers.arxiv_1909_13023.wenoUD5TotalCost_eq_wenoLOCTotalCost_add` (`Papers/arxiv_1909_13023/WenoUD5.lean`).

## Source & Attribution

- **Title**: *Simple smoothness indicator WENO-Z scheme for hyperbolic conservation laws*
- **Author(s)**: Samala Rathan, G. Naga Raju, Ashlesha A. Bhise
- **Copyright**: Copyright © 2019 Samala Rathan, G. Naga Raju, and Ashlesha A. Bhise (retained under the Creative Commons Attribution 4.0 International license).
- **Source**: [https://arxiv.org/abs/1909.13023](https://arxiv.org/abs/1909.13023) (`arXiv:1909.13023v1`, dated 2019-09-28; published in *Applied Numerical Mathematics*, DOI `10.1016/j.apnum.2020.06.006`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal text: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source preprint is licensed under CC BY 4.0 and provided as-is without warranties (see Section 5 of the CC BY 4.0 Legal Code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules (`Papers/arxiv_1909_13023.lean`, `Papers/arxiv_1909_13023/*.lean`) and this `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint above, translating its definitions, asymptotic analyses, and theorems into machine-checked proofs and documenting minor statement discrepancies found during formalization. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical results in Sections 2–4 of `Manuscript.tex` in Lean 4 (`v4.36.0`) using only standard Lean foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, no open-conjecture assumptions, and no `sorry`s:

- **Fifth-order WENO foundations** (`PaperLib.NumericalAnalysis.FiniteDifference.Weno5` and `PaperLib.NumericalAnalysis.FiniteDifference.Weno`): recursive undivided differences, quadratic cell-average reconstruction polynomials with exact `intervalIntegral` interpolation, candidate and ideal linear fluxes, Liu–Osher–Chan and Jiang–Shu smoothness indicators (including the exact $L^2$ derivative-integral identity), power-weighted and WENO-Z weight families, global Lax–Friedrichs flux splitting, Shu–Osher Lemma 2.1, Taylor expansions, and both branches of the Henrick–Aslam–Powers / Borges–Carmona–Costa–Don sufficient fifth-order condition (Lemma 2.1).
- **WENO-LOC and WENO-JS5 analyses** (`ClassicalSchemes.lean`): exact $O(\Delta x^6)$ smoothness-indicator expansions, leading nonlinear weight asymptotics in smooth monotone regions, fourth-order accuracy of WENO-LOC and fifth-order accuracy of WENO-JS5, and verified counterexamples/repairs for formula discrepancies in Section 2.
- **Proposed WENO-UD5 scheme** (`WenoUD5.lean`): the sixth-order global smoothness indicator $\zeta$ and its $O(\Delta x^8)$ expansion, WENO-UD5 nonlinear weights and convexity, fifth-order convergence in smooth regions ($p \ge 1$), first-order critical-point expansions for $p = 1$ (showing failure of $O(\Delta x^3)$) and $p = 2$ (proving $O(\Delta x^4)$ weight convergence and fifth-order flux-difference accuracy), and arithmetic operation counts comparing WENO-LOC and WENO-UD5.
- **ENO property, discontinuous reconstruction, and Theorem 3.1** (`ConsistencyENO.lean`): asymptotic ENO weight suppression $\omega_D = O(\Delta x^{2p})$ and smooth-stencil $\Theta(1)$ lower bounds, $O(\Delta x^{\min(3, 2p)})$ discontinuous reconstruction bounds, Theorem 3.1 Part 1 (universal $O(\Delta x^3)$ weight convergence, fifth-order cell-average reconstruction with a locally Lipschitz leading coefficient $g = \frac{1}{60} h^{(5)}$, and fifth-order conservative flux-difference accuracy at arbitrary-order critical points for $m \le 6 - 3/p$), Theorem 3.1 Part 2 (counterexample showing the need for $3/p \le m$ at $m = 1, p = 2$, the sharp amended theorem for $3/p \le m \le 6 - 3/p$, and a first-principles single-jump theorem), and concrete instantiations on all benchmark initial profiles.
- **Benchmark profiles and compressible Euler systems** (`Benchmarks.lean`): exact regularity, periodicity, PDE satisfaction, and critical-point classifications for `sin(π x)`, `sin(π x - sin(π x)/π)`, `sin³(π x)`, and the discontinuous test function `x³ + cos x + 1_{x > 1/2}`; exact 1D compressible Euler flux, Fréchet Jacobian $A(U) = \partial F / \partial U$, characteristic polynomial, eigenvalues $u - c, u, u + c$, right eigenvectors, and strict hyperbolicity for Sod, Lax, and Mach 3 Riemann data, plus the 2D polytropic equation of state and 2D Riemann initial data.

**Scope boundary**: The empirical floating-point Runge–Kutta PDE simulation tables and figures (Tables 1–9 and Figures 1–10 in Sections 3.2–3.4 and 4) are numerical experiments rather than mathematical theorems and are not simulated in floating point.

## Module Structure

Root module: [`Papers/arxiv_1909_13023.lean`](Papers/arxiv_1909_13023/) (`Papers.arxiv_1909_13023`, `namespace Papers.arxiv_1909_13023`).

| Module | Source section (`Manuscript.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`ClassicalSchemes.lean`](Papers/arxiv_1909_13023/ClassicalSchemes.lean) | Section 2 (lines 125–344) | `deriv_lfFluxPos_nonneg`, `deriv_lfFluxNeg_nonpos`, `weno5LocBeta_zero_taylor_isBigO`, `wenoLocWeight_taylor_isBigO`, `wenoLoc_smooth_fourth_order`, `weno5JSBeta_zero_taylor_isBigO`, `wenoJSWeight_taylor_isBigO`, `wenoJS_smooth_fifth_order`, `erratum_subPoly1Literal_counterexample`, `erratum_wenoLocBeta_taylor_dx5_counterexample`, `erratum_wenoLocWeight_WL1_counterexample`, `erratum_wenoJSWeight_WJS12_counterexample` |
| [`WenoUD5.lean`](Papers/arxiv_1909_13023/WenoUD5.lean) | Section 3 (lines 345–401, 804–823) | `wenoUD5Zeta`, `wenoUD5Zeta_taylor_isBigO`, `wenoUD5Weight`, `wenoUD5Recon`, `sum_wenoUD5Weight_eq_one`, `wenoUD5Weight_smooth_p1_isBigO`, `wenoUD5_smooth_fifth_order`, `wenoUD5Weight_crit1_p1_taylor`, `wenoUD5Weight_crit1_p1_not_isBigO_cube`, `wenoUD5Weight_crit1_p2_taylor`, `wenoUD5_crit1_p2_fifth_order`, `wenoUD5TotalCost_eq_wenoLOCTotalCost_add`, `erratum_wenoUD5_alpha_smooth_counterexample`, `erratum_wenoUD5_crit1_p1_counterexample`, `erratum_wenoUD5_crit1_p2_counterexample`, `erratum_wenoUD5_substencil_cost` |
| [`ConsistencyENO.lean`](Papers/arxiv_1909_13023/ConsistencyENO.lean) | Sections 3.1, 3.3, 3.4 (lines 402–440, 550–701) | `wenoUD5Alpha_div_eq`, `wenoUD5_eno_alpha_ratio_isBigO`, `wenoUD5_eno_weight_discontinuous`, `wenoUD5_eno_weight_smooth_theta`, `wenoUD5_discontinuous_recon_isBigO`, `thm3_1_part1_weights`, `thm3_1_part1_recon`, `thm3_1_part1_flux_diff`, `erratum_thm3_1_part2_counterexample`, `thm3_1_part2_repaired`, `thm3_1_part2_single_jump`, `wenoUD5_case1_fifth_order`, `wenoUD5_case2_critical_point_fifth_order`, `wenoUD5_sinCube_critical_point_fifth_order`, `wenoUD5_discontinuousTestFn_third_order` |
| [`Benchmarks.lean`](Papers/arxiv_1909_13023/Benchmarks.lean) | Sections 3.2–3.4 & 4 (lines 441–984) | `advectionSolCase1_pde`, `exists_firstOrderCriticalPoint_advectionInitCase2`, `iteratedDeriv_three_advectionInitSinCube_zero`, `deriv_discontinuousTestFn_zero`, `hasFDerivAt_euler1DFlux`, `charpoly_euler1DJacobian_eq_mul`, `euler1DJacobian_mulVec_rightEigvec₁`, `euler1D_strictly_hyperbolic`, `euler1DSoundSpeed_sodInit_pos`, `euler1DSoundSpeed_laxInit_pos`, `euler1DSoundSpeed_mach3Init_pos`, `euler2DPressure_riemann2DInit_pos` |
