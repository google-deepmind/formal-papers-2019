# Arc-Length-Based WENO Scheme for Hamilton–Jacobi Equations (`arXiv:1909.13263`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two typographical discrepancies appear in the explicit fifth-order polynomial evaluation formulas in Section 2, Step 1, Eqs. (7) and (9) of Samala Rathan and Biswarup Biswas, *Arc length based WENO scheme for Hamilton-Jacobi Equations* (`document.tex`, `arXiv:1909.13263`). Both concern printed stencil coefficients in Step 1 and do not affect the underlying cell-average definitions in Eqs. (6) and (8) or the quadratic substencil formulas in Steps 2–5. Two minor transcription notes (for Step 2 and Example 3.13) are also recorded below.

### 1. Sign of $\frac{9}{20}\Delta_x^+\phi_i$ in $p_1^-(x_i)$ (Section 2, Step 1, Eq. (7))

- **Compiled source**: `document.tex`, Section 2, Step 1, Eq. (7) (lines 100–104), prints
  \[
    \phi_{x,i}^{-} = p_1^{-}(x_i) = \frac{1}{30}\Delta_x^{+}\phi_{i-3} - \frac{13}{60}\Delta_x^{+}\phi_{i-2} + \frac{47}{60}\Delta_x^{+}\phi_{i-1} - \frac{9}{20}\Delta_x^{+}\phi_{i} - \frac{1}{20}\Delta_x^{+}\phi_{i+1}.
  \]
- **Note**: For the unique fourth-degree polynomial $p_1^-(x)$ satisfying the cell-average conditions $\frac{1}{\Delta x}\int_{x_j}^{x_{j+1}} p_1^-(\xi)\,d\xi = \Delta_x^+\phi_j$ ($j = i-3, \dots, i+1$) stated in Eq. (6) (lines 96–98), the coefficient of $\Delta_x^+\phi_i$ at $x_i$ is $+\frac{9}{20}$ rather than $-\frac{9}{20}$. With the printed minus sign, the stencil weights sum to $\frac{1}{30} - \frac{13}{60} + \frac{47}{60} - \frac{9}{20} - \frac{1}{20} = \frac{1}{10} \ne 1$, violating consistency on affine profiles and disagreeing with the Step 3 linear-weight combination $\sum_{k=0}^2 d_k \phi_{x,i}^{-,k}$ in Eqs. (13)–(14).
- **Counterexample & Repair (`Papers/arxiv_1909_13263/Errata.lean`)**:
  - `Papers.arxiv_1909_13263.printedPolyLeftEval_ne_polyLeft_eval_linear` and `Papers.arxiv_1909_13263.printedPolyLeftEval_ne_step3_linear` evaluate the printed formula on the smooth affine profile $\phi(x) = x$ with uniform mesh spacing $\Delta x = 1$ at $i = 0$ (where every forward difference and $\phi'(0)$ equal $1$), obtaining $1/10 \ne 1$.
  - `Papers.arxiv_1909_13263.repairedPolyLeftEval_eq` and `Papers.arxiv_1909_13263.repairedPolyLeftEval_poly_exact` prove that replacing $-\frac{9}{20}\Delta_x^+\phi_i$ by $+\frac{9}{20}\Delta_x^+\phi_i$ recovers `(hjWeno5PolyLeft dx φ i).eval (uniformGridPoint dx i)`, matches the Step 3 linear combination identically, and reproduces $f'(x_i)$ for every polynomial $f$ of degree at most $5$.

### 2. Left-Hand-Side Label and Sign of $\frac{1}{30}\Delta_x^+\phi_{i+2}$ in $p_1^+(x_i)$ (Section 2, Step 1, Eq. (9))

- **Compiled source**: `document.tex`, Section 2, Step 1, Eq. (9) (lines 110–114), prints
  \[
    \phi_{x,i}^{-} = p_1^{-}(x_i) = \frac{-1}{20}\Delta_x^{+}\phi_{i-2} + \frac{9}{20}\Delta_x^{+}\phi_{i-1} + \frac{47}{60}\Delta_x^{+}\phi_{i} - \frac{13}{60}\Delta_x^{+}\phi_{i+1} - \frac{1}{30}\Delta_x^{+}\phi_{i+2}.
  \]
- **Note**: In addition to mislabeling the left-hand side as $\phi_{x,i}^- = p_1^-(x_i)$ instead of $\phi_{x,i}^+ = p_1^+(x_i)$, the coefficient of $\Delta_x^+\phi_{i+2}$ for the right-biased quartic cell-average polynomial on $\{x_{i-2}, \dots, x_{i+3}\}$ defined in Eq. (8) (lines 106–108) is $+\frac{1}{30}$ rather than $-\frac{1}{30}$. With the printed minus sign, the weights sum to $-\frac{1}{20} + \frac{9}{20} + \frac{47}{60} - \frac{13}{60} - \frac{1}{30} = \frac{14}{15} \ne 1$.
- **Counterexample & Repair (`Papers/arxiv_1909_13263/Errata.lean`)**:
  - `Papers.arxiv_1909_13263.printedPolyRightEval_ne_polyRight_eval_linear` and `Papers.arxiv_1909_13263.printedPolyRightEval_ne_step3_linear` evaluate the printed formula on $\phi(x) = x$ with $\Delta x = 1$ at $i = 0$, obtaining $14/15 \ne 1$.
  - `Papers.arxiv_1909_13263.repairedPolyRightEval_eq` and `Papers.arxiv_1909_13263.repairedPolyRightEval_poly_exact` prove that correcting the left-hand side to $\phi_{x,i}^+ = p_1^+(x_i)$ and replacing $-\frac{1}{30}\Delta_x^+\phi_{i+2}$ by $+\frac{1}{30}\Delta_x^+\phi_{i+2}$ recovers `(hjWeno5PolyRight dx φ i).eval (uniformGridPoint dx i)`, matches the symmetric Step 3 linear combination, and reproduces $f'(x_i)$ for every polynomial $f$ of degree at most $5$.

### 3. Right-Biased Substencil Index Endpoint in $T_k^+$ (Section 2, Step 2)

- In `document.tex`, Section 2, Step 2, line 117, the right-biased substencil index set is written $T_k^+ = \{x_{i-2+k}, \dots, x_{i+k}\}$ rather than $\{x_{i-2+k}, \dots, x_{i+1+k}\}$, whereas the defining cell-average equations immediately below in Eq. (11) (lines 126–132) give the exact intervals $[x_j, x_{j+1}]$ for $j = i-2+k, \dots, i+k$. The formalization uses the exact cell-average definitions in Eq. (11).

### 4. Printed Mean-Curvature Expression in Example 3.13 (Section 3, Eq. (31))

- In `document.tex`, Section 3, Example 3.13, Eq. (31) (unnumbered display line 481), the curvature factor is printed as
  \[
    K = \frac{\phi_{xx}(1 + \phi_y)^2 - 2\phi_{xy}\phi_x\phi_y + \phi_{yy}(1 + \phi_x)^2}{(\phi_x^2 + \phi_y^2 + 1)^{3/2}},
  \]
  using $(1 + \phi_y)^2$ and $(1 + \phi_x)^2$ in place of the standard graph mean-curvature terms $1 + \phi_y^2$ and $1 + \phi_x^2$. `Papers.arxiv_1909_13263.ex13MeanCurvature` in `Papers/arxiv_1909_13263/Benchmarks.lean` transcribes the printed display verbatim, and `Papers.arxiv_1909_13263.ex13MeanCurvature_zero` evaluates it at $(\phi_x, \phi_y) = (0, 0)$, where both expressions reduce to $\phi_{xx} + \phi_{yy}$.

## Source & Attribution

- **Title**: *Arc length based WENO scheme for Hamilton-Jacobi Equations*
- **Author(s)**: Samala Rathan, Biswarup Biswas
- **Copyright**: Copyright © 2019 Samala Rathan, Biswarup Biswas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1909.13263 (`arXiv:1909.13263v1`); DOI: https://doi.org/10.1007/s42967-020-00091-5; Published (`math.NA`, *Communications on Applied Mathematics and Computation*, DOI `10.1007/s42967-020-00091-5`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes the mathematical construction, nonlinear weight asymptotics, fifth-order spatial truncation-error consistency, TVD Runge–Kutta time integration, and analytical benchmark properties of the WENO-$\mathcal{L}$ scheme introduced in `arXiv:1909.13263` (`document.tex`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external axioms.

### What is formalized
- **Section 2 (WENO-$\mathcal{L}$ scheme, Steps 1–5, Eqs. (2)–(21))**:
  - Uniform-grid divided differences, fourth-degree upwind cell-average polynomials $p_1^{\pm}$, and quadratic substencil polynomials $p_{k,1}^{\pm}$ ($k \in \{0,1,2\}$) with exact polynomial reproduction up to degrees $5$ and $3$.
  - Arc-length smoothness indicators $\beta_k^{\mathcal{L}} = \mathcal{L}_{[x_{i-1}, x_i]}(p_{k,1}^-)^2$ and right-biased counterparts $\beta_k^{\mathcal{L},+} = \mathcal{L}_{[x_i, x_{i+1}]}(p_{k,1}^+)^2$, closed-form parabolic antiderivatives $\mathcal{I}[b_i^k, c_i^k, z]$, uniform positivity bounds $\beta_k^{\mathcal{L}} \ge \Delta x^2 > 0$, cubic substencil invariance, and grid symmetries.
  - Nonlinear WENO-$\mathcal{L}$ weights $\omega_k^{\pm}$ (well-defined for all $\Delta x > 0$ and $\varepsilon \ge 0$, including $\varepsilon = 0$ and critical points where $f'(x_0) = 0$ or $f''(x_0) = 0$), mirror-reflection equivalence between left and right reconstructions, kink weight-suppression witness, and second-order convergence $\omega_k^{\pm} = d_k^{\pm} + O(\Delta x^2)$ (Eq. (20)).
  - Fifth-order spatial consistency $O(\Delta x^5)$ of one-sided derivative reconstructions and 1D/2D Lax–Friedrichs semi-discrete operators, plus three-stage third-order TVD Runge–Kutta stepping with strong stability preservation and exact planar-wave propagation (Step 5, Eq. (21)).
- **Section 3 (Analytical PDE benchmarks, Examples 3.1–3.13, Eqs. (22)–(31))**:
  - Exact definitions, initial data, traveling-wave solutions, convexity/non-convexity witnesses, global/local Lipschitz dissipation constants, and Lax–Friedrichs monotonicity for all thirteen test problems (Examples 3.1–3.13).

### Scope boundaries
- Floating-point numerical experiments, convergence-rate tables (Tables 1–4), and contour/surface plots (Figures 1–9) reported in Section 3 are empirical simulations and are not executed numerically; instead, the exact underlying analytical PDEs, Hamiltonians, initial profiles, and mathematical properties for Examples 3.1–3.13 are formalized.

## Module Map

| Source section (`document.tex`) | Lean module | Contents |
|:--- |:--- |:--- |
| Section 2, Steps 1–5, Eqs. (2)–(21) | [`Papers/arxiv_1909_13263/Scheme.lean`](Papers/arxiv_1909_13263/Scheme.lean) | Arc-length indicators $\beta_k^{\mathcal{L}}$, parabolic antiderivative evaluation, nonlinear weights, left/right reconstructions, kink suppression, 1D/2D Lax–Friedrichs operators, TVD-RK3 stepping |
| Section 2, Steps 1–5 (Eqs. (6)–(21)) & Section 3, Example 3.1 (Eq. (22)) | [`Papers/arxiv_1909_13263/Accuracy.lean`](Papers/arxiv_1909_13263/Accuracy.lean) | $O(\Delta x^3)$ substencil and $O(\Delta x^5)$ linear stencil bounds, $O(\Delta x^3)$/$O(\Delta x^4)$ indicator asymptotics, $\omega_k^{\pm} = d_k^{\pm} + O(\Delta x^2)$ (Eq. (20)), $O(\Delta x^5)$ 1D/2D spatial consistency |
| Section 3, Examples 3.1–3.13, Eqs. (22)–(31) | [`Papers/arxiv_1909_13263/Benchmarks.lean`](Papers/arxiv_1909_13263/Benchmarks.lean) | Hamiltonians, initial states, exact solutions, convexity/non-convexity, Lipschitz bounds, and Lax–Friedrichs monotonicity across Examples 3.1–3.13 |
| Section 2, Step 1, Eqs. (7) and (9) | [`Papers/arxiv_1909_13263/Errata.lean`](Papers/arxiv_1909_13263/Errata.lean) | Affine counterexamples and repaired fifth-order formulas for the two Section 2, Step 1 sign discrepancies |

Reusable polynomial graph arc-length primitives, fifth-order Hamilton–Jacobi cell-average polynomial reconstruction infrastructure, and TVD Runge–Kutta stepping are imported from `PaperLib.NumericalAnalysis.FiniteDifference.ArcLength`, `PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.CellAverage`, and `PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta`.
