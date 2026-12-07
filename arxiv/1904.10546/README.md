# Formalization of `arXiv:1904.10546`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *Embedded nonlinear model predictive control for obstacle avoidance using PANOC*
**Authors:** Ajay Sathya, Pantelis Sopasakis, Ruben Van Parys, Andreas Themelis, Goele Pipeleers, and Panagiotis Patrinos
**Source:** [arXiv:1904.10546](https://arxiv.org/abs/1904.10546) (`arXiv:1904.10546v1`)
**Lean module root:** `Papers.arxiv_1904_10546` (`Papers/arxiv_1904_10546/*.lean`)

## Formalization Notes

Paper: Ajay Sathya, Pantelis Sopasakis, Ruben Van Parys, Andreas Themelis, Goele Pipeleers, and
Panagiotis Patrinos, *"Embedded nonlinear model predictive control for obstacle avoidance using
PANOC"*, [arXiv:1904.10546](https://arxiv.org/abs/1904.10546) (`arXiv:1904.10546v1`, 2019;
*European Control Conference (ECC'18)*, pp. 1523–1528, 2018,
DOI: [10.23919/ECC.2018.8550253](https://doi.org/10.23919/ECC.2018.8550253)).

---

### 1. Omitted Adjoint Multiplier in Algorithm 1 (Reverse-Mode Automatic Differentiation)

* **Source location (`arXiv:1904.10546v1`):** `ad.tex`, line 11
  (Algorithm 1, `\input`ed at `obstacle-avoidance.tex` line 212):
  ```latex
  \STATE $p_k {}\leftarrow{} \nabla_{x_k}f_k(x_k, u_k)p_{k+1} + \nabla_{x_k}\tilde\ell_k(x_k, u_k)$
  \STATE $\nabla_{u_k} \ell_k(u) {}\leftarrow{} \nabla_{u_k}f_k(x_k, u_k)+\nabla_{u_k}\tilde\ell_k(x_k, u_k)$
  ```
* **Statement discrepancy:** In line 11, the first term on the right-hand side omits the costate
  (adjoint) vector $p_{k+1}$ that multiplies the transposed control Jacobian
  $\nabla_{u_k} f_k(x_k, u_k)$ (analogous to $\nabla_{x_k} f_k(x_k, u_k) p_{k+1}$ on line 10), and
  the left-hand side writes $\nabla_{u_k} \ell_k(u)$ rather than $\nabla_{u_k} \ell(u)$. When
  $n_x > 1$, $\nabla_{u_k} f_k(x_k, u_k) \in \mathbb{R}^{n_u \times n_x}$ and
  $\nabla_{u_k} \tilde\ell_k(x_k, u_k) \in \mathbb{R}^{n_u}$ do not have matching dimensions
  without multiplying by $p_{k+1} \in \mathbb{R}^{n_x}$; even in scalar dimensions
  $n_x = n_u = 1$, omitting $p_{k+1}$ evaluates to the wrong derivative whenever $p_{k+1} \neq 1$
  and $\nabla_{u_k} f_k(x_k, u_k) \neq 0$.
* **Lean counterexample (`Papers/arxiv_1904_10546/SingleShooting.lean`):**
  `Papers.arxiv_1904_10546.ad_line11_missing_adjoint_counterexample` instantiates $N = 1$, $H_x = H_u = \mathbb{R}$,
  smooth linear dynamics $f_0(x, u) = u$, zero stage cost $\tilde\ell_0(x, u) = 0$, quadratic
  terminal cost $\tilde\ell_1(x) = x^2$, initial state $x_0 = 0$, and control $u = (1)$:
  the single-shooting cost is $\ell(u) = u_0^2$, whose true gradient at $u = (1)$ is $(2)$
  (matching $p_1 = 2$ and $\nabla_{u_0} f_0(0, 1)\, p_1 + 0 = 2$), whereas omitting $p_1$ yields
  $(1) \neq (2)$ and fails `HasGradientAt`.
* **Amended statement (`Papers/arxiv_1904_10546/SingleShooting.lean`):**
  `Papers.arxiv_1904_10546.adjointControlGrad`, `Papers.arxiv_1904_10546.hasFDerivAt_singleShootingCost`, and
  `Papers.arxiv_1904_10546.hasGradientAt_singleShootingCost` establish the exact reverse-mode gradient
  $$(\nabla \ell(u))_k = \bigl(D_{u_k} f_k(F_k(u), u_k)\bigr)^\ast p_{k+1} + \nabla_{u_k} \tilde\ell_k(F_k(u), u_k)$$
  on arbitrary real Hilbert state and control spaces.

---

### Minor Typographical & Indexing Notes

These minor typographical conventions in `arXiv:1904.10546v1` require no extra hypotheses and are
handled directly in the formalization:

* **Branch variable in Equation (10) (`obstacle-avoidance.tex`, line 97):**
  The piecewise formula for $\nabla \psi_O(z)$ writes `if x ∈ O` in the case condition while $z$ is
  the argument of $\nabla \psi_O(z)$ and $h^i(z)$. `Papers.arxiv_1904_10546.obstaclePsiGrad_eq_ite` uses the
  argument $z \in O$.
* **Index ranges and dimension symbol in Section 2 (`obstacle-avoidance.tex`, lines 61, 167, 192, 197):**
  Equation (6f) writes $k \in \mathbb{N}_{[0,N]}$ for $g_k(x_k, u_k) \le 0$
  although $u_k$ is defined for $k \in \mathbb{N}_{[0,N-1]}$ and $g_N(x_N) \le 0$ is given
  separately in Equation (6g); line 167 defines $\tilde\ell_N(x) = \ell_N(x) + \tilde g_N(x)$ without a
  separate $\tilde h_N(z_N)$ term (which can be absorbed into $\ell_N$ when terminal obstacle
  penalties are desired, as illustrated in `Papers.arxiv_1904_10546.experimental_trailer_lbfgs_panoc_witness`);
  line 192 writes $n = N u_u$ for $n = N n_u$; and line 197 introduces $F_k$ for
  $k \in \mathbb{N}_{[0,N-1]}$ while Equation (16) (`obstacle-avoidance.tex`, line 205) evaluates $F_N(u)$
  (`Papers.arxiv_1904_10546.shootingRollout` is indexed over `Fin (N + 1)`).

## Source & Attribution

- **Title**: *Embedded nonlinear model predictive control for obstacle avoidance using PANOC*
- **Author(s)**: Ajay Sathya, Pantelis Sopasakis, Ruben Van Parys, Andreas Themelis, Goele Pipeleers, and Panagiotis Patrinos
- **Source**: [https://arxiv.org/abs/1904.10546](https://arxiv.org/abs/1904.10546) (formalized version: [`arXiv:1904.10546v1`](https://arxiv.org/abs/1904.10546v1), 2019-04-23; published in *European Control Conference (ECC'18)*, pp. 1523–1528, Cyprus, 2018, DOI: [10.23919/ECC.2018.8550253](https://doi.org/10.23919/ECC.2018.8550253))
- **Copyright**: Copyright © 2018–2019 Ajay Sathya, Pantelis Sopasakis, Ruben Van Parys, Andreas Themelis, Goele Pipeleers, and Panagiotis Patrinos (retained by the original authors / copyright holders under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1904_10546/*.lean`) and accompanying `README.md` form a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, algorithms, regularity results, and convergence theorems were translated into Lean 4 declarations with machine-checked proofs (and statement discrepancies recorded in `## Formalization Notes`). Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview & Scope

This directory contains a `sorry`-free Lean 4 formalization of `arXiv:1904.10546v1` in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`; zero custom axioms and zero open
conjecture hypotheses), built over `Mathlib` and `PaperLib.Optimization.Panoc`.

All mathematical definitions, reformulations, algorithms, smoothness results, and convergence
guarantees in Sections 2–5 of `arXiv:1904.10546v1` are formalized:

- **Smooth obstacle-avoidance reformulation (Section 2.3)**: open nonconvex obstacles
  $O = \{z \in \mathbb{R}^{n_d} : h^i(z) > 0\}$, smooth equality encoding
  $\psi_O(z) = \frac{1}{2}\prod_{i=1}^m [h^i(z)]_+^2 = 0$, exact gradient formula vanishing outside
  $O$ and on $\partial O$, global $C^1$ regularity, global $C^{1,1}$ regularity for bounded
  obstacles (with an unbounded counterexample showing boundedness is sharp), vertical
  complementarity equivalence, and ellipsoidal and polyhedral obstacle specializations.
- **Soft-constrained single-shooting NMPC & reverse-mode AD (Sections 2.1, 2.2, 2.4, 2.5 & Algorithm 1)**:
  separable product and box projections onto $U = U_0 \times \cdots \times U_{N-1}$, quadratic soft
  penalties for domain and obstacle constraints, exact equivalence between dynamic-constrained NMPC
  and single shooting, backward adjoint recursion and exact reverse-mode automatic differentiation
  for $\nabla \ell(u)$ (fixing an omitted $p_{k+1}$ factor in line 11 of Algorithm 1; see
  `## Formalization Notes`), quadratic cost smoothness, and forward-backward splitting convergence
  for $\gamma < 2/L_\ell$.
- **Constrained FBE, L-BFGS two-loop recursion, and PANOC (Section 3, Algorithms 2 & 3)**:
  exact attainment and squared-distance formula for the constrained forward-backward envelope
  $\varphi_\gamma$, equivalence of infima and (global, local, strict, strong) minima for
  $\gamma \in (0, 1/L_\ell)$, $C^1$ differentiability with
  $\nabla \varphi_\gamma(u) = (I - \gamma \nabla^2 \ell(u)) R_\gamma(u)$ when $\ell \in C^2$,
  equivalence of the Nocedal–Wright L-BFGS two-loop recursion with rank-two inverse-BFGS operator
  updates, symmetry, hereditary positive definiteness, finite-dimensional invertibility, inverse
  secant condition, instrumented unit-curvature $4\mu n$ multiplication bound (`lbfgsTwoLoopEval`),
  global convergence of fixed-parameter PANOC, finite $\ell_\infty$ residual termination, initial
  Lipschitz perturbation estimation, eventual unit fast-step acceptance ($\tau_\nu = 1$, no Maratos
  effect), and finite termination and preserved global convergence under adaptive Lipschitz constant
  backtracking.
- **Trailer kinematics, discretizations, nonconvex obstacles, and experimental NMPC (Sections 4 & 5)**:
  continuous-time trailer kinematics, zero lateral wheel-slip and hitch-velocity identities, global
  $C^\infty$ smoothness and sharp state-Lipschitz bound, explicit Euler and fourth-order
  Runge–Kutta discretizations, nonconvex parabolic crescent and trigonometric wave obstacles,
  global $C^1$ regularity, exact reverse-mode AD gradients, and existence of optimal feasible
  controls at full horizon $N = 50$ (`exists_isMinOn_expTrailerNMPCCost`), together with the
  end-to-end global $C^{1,1}$ L-BFGS PANOC convergence instantiation of the experimental trailer
  NMPC problem at $N = 1$ (`experimental_trailer_lbfgs_panoc_witness`; for $N \ge 2$ the
  multi-step nonlinear kinematic rollout is globally $C^1$ and locally $C^{1,1}$ on compact boxes
  rather than globally $C^{1,1}$ on all of $\mathbb{R}^{2N}$).

Empirical runtime plots comparing C/MATLAB solver implementations (`simulations.tex` Fig. 4) and
hardware logs from the Odroid XU4 lab-scale platform (`experimental.tex` Figs. 5–6) are physical
and numerical benchmarks outside formal mathematical scope.

## Build

```bash
lake build Papers_arxiv_1904_10546
```

## Module Layout

| File | Scope |
|:--- |:--- |
| `PaperLib/Optimization/Panoc/Envelope.lean` | Projected-gradient step $T_\gamma$, fixed-point residual $R_\gamma$, FBS global convergence ($\gamma < 2/L_\ell$), constrained FBE $\varphi_\gamma$, sandwich and segment-descent bounds, equivalence of minima ($\gamma < 1/L_\ell$), $C^1$ gradient formula for $\ell \in C^2$, and sharpness witnesses. |
| `PaperLib/Optimization/Panoc/LBFGS.lean` | Rank-two inverse-BFGS continuous linear operators, Nocedal–Wright two-loop recursion, symmetry, hereditary positive definiteness, invertibility, inverse secant equations, curvature-guarded memory buffer `lbfgsPush`, and instrumented `4\mu n` evaluator `lbfgsTwoLoopEval`. |
| `PaperLib/Optimization/Panoc/Algorithm.lean` | PANOC trial points, dyadic FBE backtracking line search, stateful PANOC iterator, global square-summable residual convergence, finite $\ell_\infty$ residual stopping termination, cluster-set equality and criticality, and eventual unit fast-step acceptance. |
| `PaperLib/Optimization/Panoc/AdaptiveLipschitz.lean` | Perturbation Lipschitz initializer `lipschitzInitEst`, adaptive Lipschitz constant backtracking (Algorithm 3), parameter invariants, sharp uniform global doubling cap, finite stabilization, finite $\ell_\infty$ stopping termination, and preserved global convergence. |
| `Papers/arxiv_1904_10546/ObstacleAvoidance.lean` | Section 2.3: `posPartSq`, `obstacleSet`, `obstaclePsi`, `obstaclePsiGrad`, $C^1$ and bounded-$O$ $C^{1,1}$ regularity, unbounded counterexample, vertical complementarity equivalence, and ellipsoidal/polyhedral obstacles. |
| `Papers/arxiv_1904_10546/SingleShooting.lean` | Sections 2.1, 2.2, 2.4, 2.5 & Algorithm 1: `stackedControlSet`, `controlBox`, separable Hilbert projections, `ineqPenalty`, `softObstaclePenalty`, `shootingRollout`, `singleShootingCost`, dynamic-to-single-shooting equivalence, reverse-mode AD `adjointControlGrad`, Algorithm 1 line-11 counterexample, quadratic cost smoothness, and FBS convergence. |
| `Papers/arxiv_1904_10546/TrailerKinematics.lean` | Sections 4 & 5: `trailerVectorField` (zero wheel slip, hitch velocity, $C^\infty$ smoothness, state-Lipschitz bound), `trailerEulerStep`, `trailerRK4Step`, `parabolicObstacleSet` (strictly nonconvex), `trigObstacleSet`, and experimental parameters. |
| `Papers/arxiv_1904_10546/LbfgsPanoc.lean` | Section 3 (Algorithms 2 & 3): coupling `lbfgsTwoLoopOp` and `lbfgsPush` with fixed-parameter and adaptive-Lipschitz PANOC, proving memory/curvature invariants, iterative inverse secant equations, instrumented `4\mu n` complexity (`lbfgsPanoc_euclidean_complexity`, `lbfgsPanoc_stacked_complexity`), finite $\ell_\infty$ termination, initial perturbation Lipschitz convergence, operator positive definiteness and bijectivity, global convergence, and eventual unit L-BFGS steps. |
| `Papers/arxiv_1904_10546/PanocNMPC.lean` | End-to-end integration of smooth obstacle penalties with single-shooting reverse-mode AD, global $C^1$ regularity and exact gradients of the Euler (`N = 50`, `10 Hz`) and RK4 trailer NMPC objectives, optimal control existence at $N = 50$, and $N = 1$ global $C^{1,1}$ L-BFGS PANOC capstone witness (re-exporting all four sibling paper modules). |
| `## Formalization Notes` | Formalization notes and counterexample for the omitted adjoint factor $p_{k+1}$ in Algorithm 1 (`ad.tex` line 11). |

## Paper-to-Lean Correspondence

| Paper item (`arXiv:1904.10546v1`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Sec. 2.1–2.2, Control boxes $U_k$, quadratic stage/terminal costs (Eqs. (5), (6a)–(6g)) | `SingleShooting.lean` | `stackedControlSet`, `controlBox`, `hilbertProjection_stackedControlBox_apply`, `quadraticTermCost`, `quadraticStageCost`, `hasLipschitzGrad_quadraticStageCost` |
| Sec. 2.3, Smooth obstacle equality $\psi_O(z) = 0$, $\nabla \psi_O$, $C^1$ & bounded-$O$ $C^{1,1}$ (Eqs. (7), (9), (10)) | `ObstacleAvoidance.lean` | `obstacleSet`, `obstaclePsi`, `obstaclePsi_eq_zero_iff_not_mem`, `obstaclePsiGrad_eq_ite`, `obstaclePsiGrad_frontier_eq_zero`, `hasGradientAt_obstaclePsi`, `contDiff_one_obstaclePsi`, `exists_hasLipschitzGrad_obstaclePsi_of_isBounded`, `not_exists_hasLipschitzGrad_obstaclePsi_unbounded` |
| Sec. 2.3, Ellipsoids, polyhedra & vertical complementarity (Eqs. (11a)–(11b)) | `ObstacleAvoidance.lean` | `ellipsoidObstacleSet`, `exists_hasLipschitzGrad_obstaclePsi_ellipsoid_of_posDef`, `polyhedralObstacleSet`, `exists_hasLipschitzGrad_obstaclePsi_polyhedral_of_isBounded`, `obstaclePsi_eq_zero_iff_exists_min_eq_zero` |
| Sec. 2.4, Soft constraints $\tilde h_k, \tilde g_k, \tilde g_N$ & relaxed NMPC (Eqs. (12), (13a)–(13d)) | `SingleShooting.lean`, `PanocNMPC.lean` | `ineqPenalty`, `softObstaclePenalty`, `softObstaclePenalty_eq_sum_obstaclePsi`, `relaxedStageCost`, `relaxedTermCost`, `totalRelaxedCost_eq_unrelaxed_iff` |
| Sec. 2.5, Single shooting $F_k(u)$, $\ell(u)$, Alg. 1 AD & FBS (Eqs. (14), (15a)–(15b), (16), (17)–(18), Algorithm 1) | `SingleShooting.lean`, `PanocNMPC.lean` | `shootingRollout`, `singleShootingCost`, `isMinOn_singleShootingCost_iff`, `adjointState`, `adjointControlGrad`, `hasGradientAt_singleShootingCost`, `ad_line11_missing_adjoint_counterexample`, `hasGradientAt_relaxedSingleShootingCost`, `isGammaCritical_of_mem_clusterSet_singleShooting` |
| Sec. 3.1, Constrained FBE $\varphi_\gamma$, minima equivalence & $C^1$ gradient (Eqs. (19), (21)–(23), Fig. 1) | `PaperLib/Optimization/Panoc/Envelope.lean` | `quadUpperModel`, `constrainedFBE`, `constrainedFBE_eq_sub_add_infDist_sq`, `sInf_constrainedFBE_eq`, `isMinOn_constrainedFBE_univ_iff`, `isLocalMin_constrainedFBE_iff`, `hasLocalQuadGrowth_constrainedFBE_iff`, `hasGradientAt_constrainedFBE_of_contDiff`, `contDiff_one_constrainedFBE_of_contDiff_two`, `isLocalMin_constrainedFBE_sin_two_mul_iff` |
| Sec. 3.2, L-BFGS inverse secant, two-loop recursion & $4\mu n$ bound (Eq. (20), `algorithm.tex` L10, L53) | `PaperLib/Optimization/Panoc/LBFGS.lean`, `LbfgsPanoc.lean` | `lbfgsOp`, `lbfgsTwoLoopOp`, `lbfgsTwoLoopOp_eq_lbfgsOp`, `lbfgsOp_lbfgsPush_secant`, `lbfgsPanocNextState_secant`, `lbfgsPanoc_secant_of_inner_pos`, `lbfgsAdaptivePanoc_secant_of_inner_pos`, `lbfgsTwoLoopEval`, `lbfgsTwoLoopEval_fst_eq_lbfgsTwoLoopOp`, `lbfgsPanoc_history_invariants`, `lbfgsPanoc_euclidean_complexity`, `lbfgsPanoc_stacked_complexity`, `lbfgsPanoc_operator_properties`, `bijective_lbfgsTwoLoopOp_panocStateIter` |
| Sec. 3.2, Alg. 2 PANOC convergence, $\ell_\infty$ stopping & unit fast steps (Algorithm 2, Eq. (24), `algorithm.tex` L53) | `PaperLib/Optimization/Panoc/Algorithm.lean`, `LbfgsPanoc.lean` | `panocStep`, `panocStateIter`, `piLpInfNorm`, `stackedControlInfNorm`, `lbfgsPanoc_global_convergence`, `lbfgsPanoc_global_convergence_of_isCompact`, `lbfgsPanoc_infNorm_termination`, `lbfgsPanoc_eventually_unit_step` |
| Sec. 3.2, Initial Lipschitz estimate & Alg. 3 backtracking (`algorithm.tex` L58–62, Algorithm 3) | `PaperLib/Optimization/Panoc/AdaptiveLipschitz.lean`, `LbfgsPanoc.lean` | `lipschitzInitEst`, `lipschitzInitEst_le`, `lipschitzInnerBacktrack`, `adaptivePanocStateIter`, `adaptivePanoc_doublings_le`, `exists_adaptivePanoc_eventually_const`, `lbfgsAdaptivePanoc_global_convergence`, `lbfgsAdaptivePanoc_global_convergence_of_lipschitzInitEst`, `lbfgsAdaptivePanoc_infNorm_termination` |
| Sec. 4–5, Trailer kinematics, Euler/RK4, nonconvex obstacles & experimental NMPC (Eqs. (25a)–(25c), Fig. 3) | `TrailerKinematics.lean`, `PanocNMPC.lean` | `trailerVectorField`, `trailerVectorField_zero_slip`, `trailerEulerStep`, `trailerRK4Step`, `parabolicObstacleSet`, `not_convex_parabolicObstacleSet`, `trigObstacleSet`, `expTrailerNMPCCost`, `simTrailerRK4NMPCCost`, `contDiff_one_expTrailerNMPCCost_parabolic`, `hasGradientAt_trailerNMPCCost`, `exists_isMinOn_expTrailerNMPCCost`, `experimental_trailer_lbfgs_panoc_witness` |
