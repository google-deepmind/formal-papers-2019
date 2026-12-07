# Analysis of Solution Trajectories of Linear Fractional Order Systems (`arXiv:1904.08715`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Madhuri Patil and Sachin Bhalekar, *Analysis of solution trajectories of linear fractional order systems* (`arXiv:1904.08715`, Pramana 94.1 (2020): 1–14, `1.tex`).

## Formalization Notes

Record of printed formula discrepancies in Madhuri Patil and Sachin Bhalekar, *Analysis of solution trajectories of linear fractional order systems* (`arXiv:1904.08715`, Pramana 94.1 (2020): 1–14, `1.tex`), together with compiling counterexamples on the underlying solution trajectories and amended theorems.

### 1. Statement Discrepancies with Compiling Counterexamples and Repairs

#### Discrepancy 1 — Lower summation index in the derivative of $\frac{t^\alpha}{\alpha} E_{\alpha,\alpha}(\lambda t^\alpha)$ (`1.tex:720–758`)

1. **Source location**: Section 5, Case `(2)` (`1.tex:718–759`, specifically lines `720–721`, `724`, `730`, `734`, and `743–746`).
2. **Note**: For $X_1(t) = c_1 E_\alpha(\lambda t^\alpha) + c_2 \frac{t^\alpha}{\alpha} E_{\alpha,\alpha}(\lambda t^\alpha)$, termwise differentiation of
   $$\frac{t^\alpha}{\alpha} E_{\alpha,\alpha}(\lambda t^\alpha) = \frac{1}{\alpha}\sum_{n=0}^{\infty} \frac{\lambda^n t^{\alpha n + \alpha}}{\Gamma(\alpha n + \alpha)}$$
   for $t > 0$ yields the $n = 0$ leading term $\frac{t^{\alpha - 1}}{\Gamma(\alpha)}$, so the series starts at $n = 0$:
   $$\frac{\mathrm{d}}{\mathrm{d}t}\!\left(\frac{t^\alpha}{\alpha} E_{\alpha,\alpha}(\lambda t^\alpha)\right) = \frac{1}{\alpha}\sum_{n=0}^{\infty} \frac{\lambda^n (\alpha n + \alpha) t^{\alpha n + \alpha - 1}}{\Gamma(\alpha n + \alpha)}.$$
   The displayed expressions for $\nu_1(t)$, $u_2(t)$, $T_1(t)$, $N_1(t)$, and $\nu_2(t)$ print this sum starting at $n = 1$ (matching the lower limit of $\frac{\mathrm{d}}{\mathrm{d}t} E_\alpha(\lambda t^\alpha) = \sum_{n=1}^{\infty} \frac{\lambda^n t^{\alpha n - 1}}{\Gamma(\alpha n)}$, whose $n = 0$ constant term differentiates to $0$). At $\lambda = 0$, $c_1 = 0$, $c_2 = 1$, and $t = 1$, the true speed is $\nu_1(1) = \Gamma(\alpha)^{-1} > 0$, whereas truncating the sum to $n \ge 1$ evaluates to $0$.
3. **Compiling Lean counterexample** (`Papers/arxiv_1904_08715/FrenetJordan.lean`):
   - `Papers.arxiv_1904_08715.frenetJordan_paper_g2_index_counterexample`: proves for every $\alpha > 0$ (in particular $0 < \alpha < 1$) that `curveSpeed (frenetJordanTraj α 0 0 1) 1 = (Real.Gamma α)⁻¹ > 0`, while the $n \ge 1$ truncated formula yields `0`.
4. **Amended definitions and theorems** (`Papers/arxiv_1904_08715/FrenetJordan.lean`):
   - `frenetJordanG2Series` (summing over $n \ge 0$), `hasDerivAt_frenetJordanG2Series`, `frenetJordanU2`, `curveSpeed_frenetJordanTraj`, `planarCurvature_frenetJordanTraj`, `planarUnitTangent_frenetJordanTraj`, `planarUnitNormal_frenetJordanTraj`, and `curveSpeed_frenetJordanRestartTraj`.

#### Discrepancy 2 — Exponent of $E_\alpha(\lambda t_1^\alpha)$ in Jordan restarted curvature (`1.tex:752`)

1. **Source location**: Section 5, Case `(2)` (`1.tex:750–753`, specifically line `752`).
2. **Note**: For $A = \begin{bmatrix} \lambda & 1 \\ 0 & \lambda \end{bmatrix}$, the restarted trajectory satisfies $Y(t) = M X(t)$ where $M = E_\alpha(t_1^\alpha A) = \begin{bmatrix} E_\alpha(\lambda t_1^\alpha) & \frac{t_1^\alpha}{\alpha} E_{\alpha,\alpha}(\lambda t_1^\alpha) \\ 0 & E_\alpha(\lambda t_1^\alpha) \end{bmatrix}$ has determinant $\det M = (E_\alpha(\lambda t_1^\alpha))^2$. Under a planar linear transformation $Y = M X$, signed curvature scales by $\det(M)\,\nu_1(t)^3 / \nu_2(t)^3$, so unsigned curvature satisfies
   $$\kappa_2(t) = \left|\frac{\nu_1(t)^3}{\nu_2(t)^3}\bigl(E_\alpha(\lambda t_1^\alpha)\bigr)^2\right|\kappa_1(t).$$
   Line `752` prints the first power $E_\alpha(\lambda t_1^\alpha)$ instead of $(E_\alpha(\lambda t_1^\alpha))^2$. At $\lambda = 1$, $c_1 = 0$, $c_2 = 1$, and $t_1 = 1$, we have $E_\alpha(1) > 1$ (so $E_\alpha(1)^2 \neq E_\alpha(1)$), and for small $t > 0$ we have $\nu_1(t) > 0$, $\nu_2(t) > 0$, and $\kappa_1(t) > 0$, falsifying the first-power formula.
3. **Compiling Lean counterexample** (`Papers/arxiv_1904_08715/FrenetJordan.lean`):
   - `Papers.arxiv_1904_08715.frenetJordan_paper_kappa2_power_counterexample`: proves for every $\alpha > 0$ (in particular $0 < \alpha < 1$) that there exists $t > 0$ with $\nu_1(t) > 0$, $\nu_2(t) > 0$, and $\kappa_1(t) > 0$ where $\kappa_2(t) \neq \lvert (\nu_1(t)^3 / \nu_2(t)^3) E_\alpha(1)\rvert \kappa_1(t)$.
4. **Amended theorem** (`Papers/arxiv_1904_08715/FrenetJordan.lean`):
   - `Papers.arxiv_1904_08715.planarCurvature_frenetJordanRestartTraj_eq_mul`.

#### Discrepancy 3 — Repeated $\mathrm{Re}[E_\alpha((a+ib)t_1^\alpha)]$ in complex-conjugate restarted unit normal (`1.tex:803`)

1. **Source location**: Section 5, Case `(4)` (`1.tex:800–804`, specifically line `803`).
2. **Note**: With $w_1 = E_\alpha((a+ib)t_1^\alpha)$, line `800` gives the exact restarted unit tangent
   $$T_2(t) = \frac{\mathrm{Re}[w_1]\,\nu_1(t)}{\nu_2(t)} T_1(t) - \frac{\mathrm{Im}[w_1]\,\nu_1(t)}{\nu_2(t)} N_1(t).$$
   Applying the $+90^\circ$ counterclockwise rotation $J(u, v) = (-v, u)$ (which sends $T_1 \mapsto N_1$ and $N_1 \mapsto -T_1$) gives
   $$N_2(t) = J(T_2(t)) = \frac{\mathrm{Re}[w_1]\,\nu_1(t)}{\nu_2(t)} N_1(t) + \frac{\mathrm{Im}[w_1]\,\nu_1(t)}{\nu_2(t)} T_1(t).$$
   Line `803` prints $\mathrm{Re}[E_\alpha((a+ib)t_1^\alpha)]$ again in the second term instead of $\mathrm{Im}[E_\alpha((a+ib)t_1^\alpha)]$. Whenever $\mathrm{Re}[w_1] \neq \mathrm{Im}[w_1]$ and $\nu_1(t), \nu_2(t) > 0$ (for instance at $a = b = c_1 = c_2 = 1$ for sufficiently small $t_1, t > 0$), the two vectors differ by $((\mathrm{Im}[w_1] - \mathrm{Re}[w_1])\nu_1(t)/\nu_2(t)) T_1(t) \neq 0$.
3. **Compiling Lean counterexample** (`Papers/arxiv_1904_08715/FrenetComplex.lean`):
   - `Papers.arxiv_1904_08715.frenetComplex_paper_normal_re_typo_counterexample`: proves for every $0 < \alpha < 1$ on $a = b = c_1 = c_2 = 1$ that there exist $t_1 > 0$ and $t > 0$ with $w_1 \neq 0$, $\nu_1(t) > 0$, and $\nu_2(t) > 0$ at which $N_2(t)$ differs from the printed expression repeating $\mathrm{Re}[w_1]$.
4. **Amended theorems** (`Papers/arxiv_1904_08715/FrenetComplex.lean`):
   - `Papers.arxiv_1904_08715.planarUnitNormal_frenetComplexRestartTraj_eq` and `Papers.arxiv_1904_08715.planarUnitNormal_frenetComplexRestartTraj_eq_div_norm`.

---

### 2. Formalization Conventions and Regularity Notes

- **Unsigned vs. signed planar curvature (`1.tex:111–114` vs. `1.tex:674, 726, 777`)**: Theorem 2.2 (`1.tex:111–114`) writes $k = \det\binom{\dot{x}\ \dot{y}}{\ddot{x}\ \ddot{y}} / (\dot{x}^2 + \dot{y}^2)^{3/2}$ without absolute value (signed curvature `planarSignedCurvature`), whereas Section 5 (`1.tex:674, 726, 777`) takes the absolute value $\kappa_1 = \lvert \cdots \rvert$ (unsigned curvature `planarCurvature`). Both `planarSignedCurvature` and `planarCurvature` are formalized and linked via `planarCurvature_def`.
- **Principal-branch $\cos^{-1}$ sign in Theorem 4.2 (`1.tex:592`)**: Because $\theta = \cos^{-1}(\mathrm{Re}(w)/\lvert w\rvert) \in [0, \pi]$ satisfies $\sin\theta = \lvert\mathrm{Im}(w)\rvert/\lvert w\rvert \ge 0$, the orthogonal rotation block $V$ equals the counterclockwise rotation by $+\theta$ when $\mathrm{Im}(w) \ge 0$ and by $-\theta$ when $\mathrm{Im}(w) \le 0$ (`mittagLefflerOne_smul_rotScaleMat3_eq_mul_of_im_nonneg`, `mittagLefflerOne_smul_rotScaleMat3_eq_mul_of_im_nonpos` in `Papers/arxiv_1904_08715/Bifurcation.lean`).
- **Regularity guards**: Where the text computes derivatives $\dot{x}, \ddot{x}$, unit tangents/normals $T, N$, or curvature $\kappa$, the formalization includes the standard domain guards $t > 0$ and $\nu(t) > 0$ (and $w_1 \neq 0$ when dividing by $\lvert w_1\rvert$).
- **$C^1[0, b]$ hypothesis in Caputo-form uniqueness**: The supplementary theorems `MittagLefflerMatrix.eq_linearFDESol_of_caputoDeriv` and `Examples.eq_mulVec_linearFDESol_of_caputoDeriv` assume `ContDiffOn ℝ 1 Y (Set.Icc 0 b)`, which excludes non-equilibrium solutions (`A.mulVec x₀ ≠ 0`) when `0 < α < 1` and `b > 0` because `linearFDESol` has a $t^{\alpha - 1}$ derivative singularity at $0$. Non-vacuous uniqueness for all continuous solutions is provided independently by `eq_linearFDESol_of_volterra` and `eq_mulVec_linearFDESol_of_volterra` / `eq_mulVec_linearFDESol_of_volterra_Ici`.

## Source & Attribution

- **Title**: *Analysis of solution trajectories of linear fractional order systems*
- **Author(s)**: Madhuri Patil, Sachin Bhalekar
- **Copyright**: Copyright © 2019 Madhuri Patil, Sachin Bhalekar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.08715v1 (`arXiv:1904.08715v1`); DOI: https://doi.org/10.1007/s12043-020-01951-8; Pramana 94.1 (2020): 1–14
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Every mathematical definition, lemma, theorem, example, Frenet apparatus calculation, and conclusion across Sections 2–7 of `1.tex` is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`MeasureTheory.riemannLiouvilleIntegral`, `MeasureTheory.caputoDeriv`, `Complex.mittagLeffler`, `Real.mittagLeffler`, `Matrix`, `EuclideanSpace`, `Isometry`, `planarUnitTangent`, `planarUnitNormal`, `planarCurvature`).
- **Numerical plots & formalization notes**:
  - Empirical trajectory plots (Figs. 1–9) and numerical optimization plots in Section 6 (Figs. 6.1–6.3, including the approximate peak location $\alpha \approx 0.06144$ and the empirical regression line `(3.33)` $b = -0.0066 + 2.9128\,\alpha$) are formalized via exact analytical properties of the underlying solutions and rational parameter configurations rather than numerical plot rendering.
  - Three printed formula discrepancies in Section 5 of `1.tex` are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Core Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_1904_08715/Preliminaries.lean` | Sec. 2 & Sec. 3 Obs. `(1)`–`(2)` (`1.tex:41–155`) | Riemann–Liouville integral, piecewise Caputo derivative `caputoDerivAt`, speed `curveSpeed`, orthogonal maps `IsOrthogonalMap`, congruence `CurvesCongruentOn`, planar Frenet formulas (Theorem 2.2), classical observations `(3.11)`–`(3.12)` |
| `Papers/arxiv_1904_08715/MittagLefflerMatrix.lean` | Sec. 2 Def. 2.3 & Thm. 2.1 (`1.tex:61–104`) | Matrix-variate Mittag–Leffler functions `mittagLeffler` and `mittagLefflerOne`, series convergence, canonical $2 \times 2$ and $3 \times 3$ matrix evaluations (`rotScaleMat2`, `jordanMat2`, `rotScaleMat3`), Caputo FDE solutions `linearFDESol`, Volterra equivalence, uniqueness |
| `Papers/arxiv_1904_08715/Observations.lean` | Sec. 3 Obs. `(3)`–`(5)` (`1.tex:156–204`) | Fractional linear systems `(3.13)` ($\alpha = 7/10$) and `(3.14)` ($\alpha = 1/10$), asymptotic decay, non-semigroup trajectory divergence, self-intersection preservation, loop traversal speed scaling |
| `Papers/arxiv_1904_08715/TrajectoryAnalysis.lean` | Sec. 4 Lemmas 4.1–4.2, Theorems 4.1–4.2, & Sec. 7 (`1.tex:205–598, 840–842`) | Planar and 3D trajectory transformations $Y(t) = T X(t)$, real canonical similarity, scaling-rotation polar decompositions, congruence after inverse scaling, failure of the classical dynamical-system flow semigroup law |
| `Papers/arxiv_1904_08715/Examples.lean` | Sec. 4 Examples 4.1–4.6 (`1.tex:285–641`) | Closed-form solutions, Caputo derivatives, and trajectory transformations for systems `(3.16)`–`(3.17)`, `(3.19)`–`(3.22)`, `(3.24)`–`(3.25)`, and `(3.27)`–`(3.30)` |
| `Papers/arxiv_1904_08715/FrenetDiagonal.lean` | Sec. 5 Case `(1)` (`1.tex:659–708`) | Frenet apparatus ($\nu_1, \nu_2, u_1, \kappa_1, \kappa_2, T_1, T_2, N_1, N_2$), matrix transformation laws, and equal-eigenvalue specialization $\lambda_1 = \lambda_2 = \lambda$ for diagonal $2 \times 2$ fractional systems |
| `Papers/arxiv_1904_08715/FrenetJordan.lean` | Sec. 5 Case `(2)` (`1.tex:710–759`) | Frenet apparatus for repeated-eigenvalue Jordan block systems, repaired derivative series and curvature scaling law, and counterexamples to two printed formulas in `1.tex` |
| `Papers/arxiv_1904_08715/FrenetComplex.lean` | Sec. 5 Case `(4)` (`1.tex:761–805`) | Frenet apparatus for complex-conjugate $2 \times 2$ fractional systems, repaired unit normal transformation law for $Y(t)$, and counterexample to the printed `Re` typo in `1.tex` |
| `Papers/arxiv_1904_08715/Bifurcation.lean` | Sec. 6 (`1.tex:807–839`) | Rotation angle $\theta = \cos^{-1}(\mathrm{Re}(w)/\lvert w\rvert)$, orthogonal rotation-block reconstruction, continuity in $\alpha \in (0, \infty)$, classical limit as $\alpha \to 1$, and Section 6 parameter configurations |
| `Papers/arxiv_1904_08715.lean` | Umbrella | Re-exports all nine formalization modules |
