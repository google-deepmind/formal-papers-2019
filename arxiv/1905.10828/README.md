# An Unconditionally Stable First-Order Constraint Solver for Multibody Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Evan M. Drumwright,
*An Unconditionally Stable First-Order Constraint Solver for Multibody Systems*
([arXiv:1905.10828v1](https://arxiv.org/abs/1905.10828v1), 2019-05-26), verified in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s
and zero custom axioms.

## Formalization Notes

The following discrepancies in the compiled source of Evan M. Drumwright,
*An Unconditionally Stable First-Order Constraint Solver for Multibody Systems*
([arXiv:1905.10828v1](https://arxiv.org/abs/1905.10828v1),
`wafr.tex`) were identified and resolved during
formalization. Each entry cites the compiled source location, gives a compiling
Lean counterexample satisfying all standing assumptions of the paper, and points
to the amended theorem proved under standard Lean axioms.

---

### 1. Positive Definiteness and Symmetry of the Bilateral Step Operator (Section 4.3)

- **Source location**: `wafr.tex`, lines 555–559
  (`arXiv:1905.10828v1`).
- **Note**: To show that $Y = (I + \hat{M}^{-1}(h^2 K + h B))^{-1}$ is
  always invertible, the text states that $Y$ must be positive definite because
  $u^\top (I + h(h K + B)) u > 0$ for every nonzero $u$. This omits the
  factor $\hat{M}^{-1} = G M^{-1} G^\top$, and the product of two symmetric
  positive definite matrices need not be symmetric or have positive definite
  symmetric part.
- **Lean counterexample**: `Papers.arxiv_1905_10828.exists_nonPosDef_bilateral_Y_fin2`
  in [`BilateralConstraints.lean`](Papers/arxiv_1905_10828/BilateralConstraints.lean) constructs a
  $2 \times 2$ full-row-rank multibody instance ($M = I_2 \succ 0$,
  $G = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$,
  $\hat{M}^{-1} = \begin{pmatrix} 2 & 3 \\ 3 & 5 \end{pmatrix} \succ 0$,
  $K = \mathrm{diag}(1, 100) \succ 0$, $B = I_2 \succ 0$, $h = 1 > 0$) in which
  both $A = I + \hat{M}^{-1}(h^2 K + h B)$ and $Y = A^{-1}$ are invertible yet
  fail symmetry and attain strictly negative quadratic form values
  ($u^\top A u = -4264 < 0$ at $u = (-30, 1)^\top$ and
  $v^\top Y v = -4264/712 < 0$ at $v = (1, 30)^\top$).
- **Amended formalization**: `Papers.arxiv_1905_10828.isUnit_det_one_add_mul_of_posSemidef`
  and `Papers.arxiv_1905_10828.isUnit_det_bilateral_system` in
  [`BilateralConstraints.lean`](Papers/arxiv_1905_10828/BilateralConstraints.lean) prove unconditional
  invertibility of $A$ and $Y$ for all positive semidefinite
  $\hat{M}^{-1}, K, B$ (including rank-deficient $G$ and $K = B = 0$), and
  `Papers.arxiv_1905_10828.posDef_mul_one_add_mul` proves left-symmetrization
  $S(I + W S) \succ 0$ when $S \succ 0$.

---

### 2. Redundancy of Constraint-Space Dynamics Under Unilateral Constraints (Sections 5.2–5.3 & 6.1–6.2)

- **Source location**: `wafr.tex`,
  Eq. (67) (lines 606, 614, 629; and
  analogously Sections 6.1–6.2, lines 799–800, 822; `arXiv:1905.10828v1`).
- **Note**: The text states that
  $\hat{M}\ddot{\phi} + B\dot{\phi} + K\phi = \hat{f}$ follows from
  $\lambda = \max(0, -K\phi - B\dot{\phi} - \hat{M}\dot{G}v)$ and is
  therefore redundant in the continuous unilateral DAE. When a unilateral
  constraint is inactive ($r_i := (-K\phi - B\dot{\phi} - \hat{M}\dot{G}v)_i < 0$),
  $\lambda_i = 0$ produces a strictly positive constraint-space residual
  $\hat{M}\ddot{\phi} + B\dot{\phi} + K\phi - \hat{f} = \lambda - r = (-r)_+ > 0$
  rather than $0$.
- **Lean counterexample**: `Papers.arxiv_1905_10828.exists_unilateral_constraint_dynamics_inactive_counterexample`
  in [`UnilateralQP.lean`](Papers/arxiv_1905_10828/UnilateralQP.lean) exhibits a 1D particle at rest
  above the unilateral surface ($\phi = (1,) > 0$, $M = G = K = I_1$,
  $B = \dot{G} = 0$, $f = 0$, $v = \dot{v} = \dot{\phi} = \ddot{\phi} = 0$,
  $\lambda = 0$) satisfying every DAE relation yet
  $\hat{M}\ddot{\phi} + B\dot{\phi} + K\phi = (1,) \neq (0,) = \hat{f}$.
- **Amended formalization**: `Papers.arxiv_1905_10828.unilateral_constraint_dynamics_complementarity`
  in [`UnilateralQP.lean`](Papers/arxiv_1905_10828/UnilateralQP.lean) proves the exact complementarity
  identity $\hat{M}\ddot{\phi} + B\dot{\phi} + K\phi - \hat{f} = \lambda - r \ge 0$
  with $\lambda_i (\hat{M}\ddot{\phi} + B\dot{\phi} + K\phi - \hat{f})_i = 0$,
  showing that equality holds if and only if $r_i \ge 0$ for every constraint $i$.

---

### 3. Uniform-Ray Feasibility Remark for the Unilateral QP (Section 5.3)

- **Source location**: `wafr.tex`, line 679
  (`arXiv:1905.10828v1`).
- **Note**: The feasibility remark states that "simply increasing
  $\lambda_1$ until all inequality constraints are satisfied yields a feasible
  point." When constraint rows oppose one another with different norms,
  increasing all coordinates uniformly along $\lambda_1 = t \mathbf{1}$ ($t \ge 0$)
  can drive a row of $(I + (h^2 K + h B) G M^{-1} G^\top)\lambda_1$ negative
  for all $t \ge 0$, even when $G$ has full row rank.
- **Lean counterexample**: `Papers.arxiv_1905_10828.exists_uniform_ray_infeasible_unilateralQP`
  (1-DOF redundant) and
  `Papers.arxiv_1905_10828.exists_uniform_ray_infeasible_fullRank_unilateralQP`
  (2-DOF full-row-rank $G = \begin{pmatrix} 1 & 0 \\ -3 & 1 \end{pmatrix}$,
  $\det G = 1$, $\hat{M}^{-1} \succ 0$, $M = K = I_2$, $B = 0$, $h = 1$,
  $r = (1, 0)^\top$) in [`UnilateralQP.lean`](Papers/arxiv_1905_10828/UnilateralQP.lean) prove that
  every uniform ray $\lambda_1 = t \mathbf{1}$ ($t \ge 0$) has
  $(P \lambda_1)_0 = -t < 1 = r_0$, whereas the non-uniform ray $v = (3, 1)^\top$
  gives $P v = (3, 2)^\top > 0$ and is feasible.
- **Amended formalization**: `Papers.arxiv_1905_10828.exists_nonneg_pos_one_add_diag_mul_posSemidef`
  and `Papers.arxiv_1905_10828.unilateralQP_feasible` in
  [`UnilateralQP.lean`](Papers/arxiv_1905_10828/UnilateralQP.lean) prove unconditional feasibility for
  arbitrary $G$ (redundant or full rank) by Hahn–Banach separation on the
  simplex, finding a non-uniform nonnegative ray $v \ge 0$ with $P v > 0$.

---

### 4. Bilateral Elimination Offsets $d$ and $e$ in the 3D Combined QCQP (Appendix A)

- **Source location**: `wafr.tex`, lines
  1196–1197 and 1262–1263, together with intermediate groupings in
  lines 1168–1181 and 1187–1190 (and intermediate $c$ typos $-\hat{M}_u \dot{G}_u v_0$
  at lines 1133 and 1140, restored to $-\hat{M}_b \dot{G}_b v_0$ at line 1255;
  `arXiv:1905.10828v1`).
- **Note**: After substituting the eliminated bilateral force
  $\lambda_{b_1} = C^{-1}(c + D G^{*\top} \lambda^*_1)$ into the tangential
  equations, the printed formulas for $d$ and $e$ omit the constant bilateral
  contribution $G_b^\top C^{-1} c$ inside
  $(G_r M^{-1})(G_b^\top C^{-1} c + f)$ and $(G_s M^{-1})(G_b^\top C^{-1} c + f)$,
  whereas lines 1157–1162 and the printed vector $q$ at lines 1250–1251
  retain it. Lines 1168–1181 and 1187–1190 also group $(G_b^\top C^{-1} D + I)$
  outside $G_b^\top C^{-1} c + f$ rather than only around $G^{*\top} \lambda^*_1$.
- **Lean counterexample**: `Papers.arxiv_1905_10828.exists_bilateral_d_discrepancy_fin1`
  in [`ContactQCQP.lean`](Papers/arxiv_1905_10828/ContactQCQP.lean) constructs a 1-DOF positive-definite
  system ($M = G_b = G_r = K_b = B_r = I_1$, $B_b = K_r = 0$,
  $\phi_{b_0} = (1,)$, $h = 1$) for which `elimDExact 0 = -1/2 ≠ 0 = elimDPaper 0`,
  changing both the constant objective shift at $x = 0$ ($1/8$ vs $0$) and the
  linear gradient term at $x = 0$ ($-3/4$ vs $0$).
- **Amended formalization**: `Papers.arxiv_1905_10828.combined_lifted_reduction`
  in [`ContactQCQP.lean`](Papers/arxiv_1905_10828/ContactQCQP.lean) establishes the exact reduction of
  the objective, linear gradient, Hessian, and inequality constraints using the
  repaired offset definitions `elimDExact` and `elimEExact`.

---

### 5. Uniform-Ray Initial Iterate Remark for the 3D Combined QCQP (Appendix A)

- **Source location**: `wafr.tex`, line 1268
  (`arXiv:1905.10828v1`).
- **Note**: The concluding feasibility remark states that
  $\lambda_{u_1} = \lambda_{n_1} = \infty$, $\lambda_{r_1} = \lambda_{s_1} = 0$
  provides an initial feasible point. As in Section 5.3, when normal contact
  Jacobians oppose one another with different norms, scaling $\lambda_{n_1}$
  and $\lambda_{u_1}$ uniformly along $t \mathbf{1}$ with zero tangential
  forces can fail a normal inequality for every $t \ge 0$.
- **Lean counterexample**: `Papers.arxiv_1905_10828.exists_uniform_ray_infeasible_combinedQCQP`
  in [`ContactQCQP.lean`](Papers/arxiv_1905_10828/ContactQCQP.lean) constructs a 2-DOF system with
  $M = I_2 \succ 0$, full-row-rank $G_n = \begin{pmatrix} 1 & 0 \\ -3 & 1 \end{pmatrix}$,
  $G_b = G_u = \begin{pmatrix} 0 & 1 \end{pmatrix}$, unit stiffnesses, zero
  damping, $h = 1$, $\mu = (1, 1)^\top$, and $q = (0; 1, 0)^\top$, proving that
  every uniform zero-tangent ray $\lambda_{n_1} = \lambda_{u_1} = t \mathbf{1}$
  ($t \ge 0$) violates the first normal constraint (`(A *ᵥ x) (Sum.inr 0) = -t < 1`),
  while the non-uniform zero-tangent point `mkCombinedVar ![3, 1] 0 0 ![1]` is feasible.
- **Amended formalization**: `Papers.arxiv_1905_10828.combinedQCQP_feasible` in
  [`ContactQCQP.lean`](Papers/arxiv_1905_10828/ContactQCQP.lean) proves unconditional feasibility with
  $\lambda_r = \lambda_s = 0$ for arbitrary constraint Jacobians by applying the
  $P$-matrix cone-positivity theorem to $I + \mathrm{diag}(s) G_{un} \Lambda G_{un}^\top$.

## Source & Attribution

- **Title**: An Unconditionally Stable First-Order Constraint Solver for
  Multibody Systems
- **Author**: Evan M. Drumwright
- **Source**: [arXiv:1905.10828v1](https://arxiv.org/abs/1905.10828v1)
  (`arXiv:1905.10828v1`, 2019-05-26)
- **Source Paper License**: Dedicated to the public domain under Creative
  Commons Zero v1.0 Universal
  ([CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/),
  [legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode)),
  as recorded in the arXiv metadata and `formalization.yaml`.
- **Disclaimer of Warranties**: The source preprint is provided as-is without
  warranties of any kind (see Section 4(b) of the CC0 1.0 legal code).
- **Modifications / Adaptation Notice**: These Lean 4 modules, `README.md`, and
  `## Formalization Notes` are an AI-generated formalization adapted from the source
  preprint. No endorsement by or affiliation with the original author is
  implied.

## Formalization Scope

This formalization covers all mathematical statements, algebraic reductions,
stability criteria, asymptotic truncation bounds, convexity/feasibility/uniqueness
theorems, and physical model specializations in the active compiled text of
`wafr.tex` (`arXiv:1905.10828v1`):

- **Section 3 (Spring–mass–damper & Euler stability)**: exact $2 \times 2$
  Schur–Cohn criterion, continuous ODE/force-form equivalences, stability/instability
  thresholds and Figure 1–3 parameter regimes for explicit, semi-implicit, and
  implicit Euler, and unconditional $L$-stability of implicit Euler.
- **Section 4 (Bilateral holonomic constraints & Taylor truncation)**:
  continuous bilateral DAE redundancy, rank-deficient positive semidefiniteness
  of $\hat{M}^{-1} = G M^{-1} G^\top$, unconditional invertibility of
  $I + \hat{M}^{-1}(h^2 K + h B)$ (including the Section 4.3 counterexample to
  positive definiteness of $Y$), Taylor truncation lemmas (Lemmas 1–2), 3-block
  algebraic elimination, Theorem 1 ($O(h^2)$ local truncation accuracy for
  $\dot{\phi}, \phi, v, q$ and $O(h)$ accuracy for $\lambda$), and the 2D
  absolute-coordinate pendulum specialization (including stiff regimes
  $k = 10^{15}, b = 1$ at $h = 0.1$ and $h = 10^{-4}$).
- **Section 5 (Unilateral constraints & QP solver)**: continuous
  $\lambda = \max(0, r)$ vs. QP equivalence, exact constraint-space
  complementarity (and inactive-constraint counterexample), lifted 3-block to
  reduced QP elimination, Hahn–Banach simplex separation proving unconditional
  feasibility and unique global minimizer for arbitrary Jacobians (with 1-DOF
  and 2-DOF full-rank counterexamples to uniform-ray scaling), 1D soft-limit
  pendulum closed-form optimum ($k = 10^{12}$), and Winkler elastic foundation
  stiffness scaling.
- **Section 6 & Appendix A (3D Coulomb-friction contact QCQP & bilateral elimination)**:
  Schur-complement/Woodbury elimination of bilateral constraints ($\Lambda =
  (M + G_b^\top (h^2 K_b + h B_b) G_b)^{-1} \succ 0$), exact lifted-to-reduced
  QCQP reduction (and amended constant offsets `elimDExact`, `elimEExact`),
  closedness and convexity of the 3D Coulomb friction cone (plus 2D and
  frictionless $\mu = 0$ reductions), strict convexity for $\zeta > 0$,
  $P$-matrix cone-positivity feasibility (and uniform-ray counterexample),
  existence and uniqueness of the global QCQP minimizer, Hertzian contact
  stiffness scaling, and $3m \times 3m$ sphere-stack block-sparsity bounds.

Empirical MATLAB / `RPI-MATLAB-Simulator` numerical simulation plots and wall-clock
timings (Figures 1–10, Tables 1–2) are represented through exact analytical
stability, stiffness, scaling, and sparsity theorems on the paper's parameter
values rather than floating-point simulation traces. Uncompiled `\begin{comment}`
blocks in `wafr.tex` are excluded. The algebraic reductions in
`UnilateralQP.lean` and `ContactQCQP.lean` formalize the exact algebraic steps
after dropping the $O(h)$ and $O(h^2)$ asymptotic remainders (while
`TaylorTruncation.lean` formalizes the asymptotic truncation mechanism
rigorously).

## Module Map

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| [`SpringMassDamper.lean`](Papers/arxiv_1905_10828/SpringMassDamper.lean) | Section 3, Figs. 1–3 | `schurCohn_lt_one_iff`, `explicitEuler_strictlyStable_iff`, `semiImplicitEuler_strictlyStable_iff`, `implicitEuler_strictlyStable`, `tendsto_implicitEulerStabilityFn_zero`, `implicitEulerMatrix_tendsto_zero` |
| [`BilateralConstraints.lean`](Papers/arxiv_1905_10828/BilateralConstraints.lean) | Sections 4.1, 4.3, 4.4, Fig. 4 | `effectiveCompliance`, `effectiveInertia`, `bilateral_constraint_dynamics_of_force`, `isUnit_det_bilateral_system`, `posDef_mul_one_add_mul`, `exists_nonPosDef_bilateral_Y_fin2`, `hasFDerivAt_pendulumConstraint`, `isUnit_det_pendulum_bilateral` |
| [`TaylorTruncation.lean`](Papers/arxiv_1905_10828/TaylorTruncation.lean) | Section 4.2 (Lemmas 1–2, Thm. 1) | `isBigO_sq_sub_firstOrder_of_hasDerivAt_deriv`, `isBigO_sq_sub_euler_comp_shift`, `bilateral_3block_iff`, `bilateral_decoupled_truncation_error_of_hasDerivAt`, `pendulum_decoupled_truncation_error`, `exists_bilateral_dae_trajectory_witness` |
| [`UnilateralQP.lean`](Papers/arxiv_1905_10828/UnilateralQP.lean) | Section 5, Figs. 5–6, Tables 1–2 | `isQPPrimalOpt_unilateralContinuousQP_iff`, `unilateral_constraint_dynamics_complementarity`, `unilateral_lifted_feasible_iff`, `exists_nonneg_pos_one_add_diag_mul_posSemidef`, `unilateralQP_feasible`, `unilateralQP_existsUnique_opt`, `isQPPrimalOpt_unilateral1DOpt`, `winklerElementStiffness_strictAnti` |
| [`ContactQCQP.lean`](Papers/arxiv_1905_10828/ContactQCQP.lean) | Section 6, Appendix A, Figs. 8–10 | `bilateralElimLambda_eq_inv`, `posDef_bilateralElimLambda`, `bilateralElim_lifted_iff`, `combined_lifted_reduction`, `exists_bilateral_d_discrepancy_fin1`, `convex_combinedQCQPFeasibleSet`, `combinedQCQP_feasible`, `existsUnique_combinedQCQPOpt`, `hertzianForce_eq_stiffness_mul_rpow`, `card_nonzero_block3_stack_le` |
