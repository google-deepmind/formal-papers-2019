# Formalization of `arXiv:1905.01587` — *Predictive Accuracy of Dynamic Mode Decomposition*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Hannah Lu and Daniel M. Tartakovsky, *Predictive Accuracy of Dynamic Mode
  Decomposition*, [`arXiv:1905.01587v1`](https://arxiv.org/abs/1905.01587)
- **Modules**: `Papers.arxiv_1905_01587.{DmdAlgorithm, KoopmanObservables, TruncationError, ParabolicExamples}`
  (`Papers/arxiv_1905_01587/*.lean`)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
  `sorry` or custom axioms.

## Formalization Notes

Statement clarifications, repaired hypotheses, and counterexamples documented during the
formalization of Hannah Lu and Daniel M. Tartakovsky, *Predictive Accuracy of Dynamic Mode
Decomposition*, [`arXiv:1905.01587v1`](https://arxiv.org/abs/1905.01587)
(`DMD_error_analysis.tex`). All section, theorem, lemma, remark, and equation numbers below refer
to the compiled numbering of `arXiv:1905.01587v1`.

---

### 1. Non-normal matrices under Assumption 3.1 in Lemma 3.1

- **Source location**: Section 3.1, Assumption 3.1 (Eq. `(3.1)`) and Lemma 3.1
  (Eqs. `(3.2)`–`(3.5)`), `arXiv:1905.01587v1`.
- **Note**: In Eq. `(3.3)` of the proof of Lemma 3.1, the paper equates the Euclidean operator
  norm $\|\mathbf{A}\|_2$ with the spectral radius $\rho(\mathbf{A}) = \max_{1 \le k \le N}
  \lvert \lambda_k(\mathbf{A}) \rvert$ (and writes strict inequality $< 1$ in Eq. `(3.4)` instead
  of $\le 1$). While $\|\mathbf{A}\|_2 = \rho(\mathbf{A})$ holds for normal (e.g., symmetric or
  Hermitian) matrices, Assumption 3.1 alone does not imply $\|\mathbf{A}\|_2 \le 1$ or the
  one-step discrete norm bound $\|\mathbf{u}^{n+1}\|_2 \le \|\mathbf{u}^n\|_2 + \Delta t \max\{\|\mathbf{f}^n\|_2, \|\mathbf{f}^{n+1}\|_2\}$
  for non-normal matrices $\mathbf{A}$. Additionally, passing from the stepwise bound in Eq. `(3.2)`
  to the cumulative bound $\|\mathbf{u}^0\|_2 + \Delta t \max\{\sum_{k=0}^n \|\mathbf{f}^k\|_2,
  \sum_{k=1}^{n+1} \|\mathbf{f}^k\|_2\}$ requires $\mathbf{f}^*$ to satisfy a fixed-parameter
  convex interpolation $\mathbf{f}^*_k = (1 - \theta)\mathbf{f}^k + \theta \mathbf{f}^{k+1}$
  ($\theta \in [0, 1]$) rather than merely $\|\mathbf{f}^*_k\|_2 \le \max\{\|\mathbf{f}^k\|_2, \|\mathbf{f}^{k+1}\|_2\}$.
- **Lean counterexample**: `Papers.arxiv_1905_01587.nonnormal_assumption31_norm_growth_counterexample`
  in [`TruncationError.lean`](Papers/arxiv_1905_01587/TruncationError.lean) constructs the `2 × 2` upper-triangular matrix
  $A = \begin{pmatrix} 1/2 & 2 \\ 0 & 1/2 \end{pmatrix}$ satisfying Assumption 3.1 ($\lambda_1 =
  \lambda_2 = 1/2$), with $\mathbf{f} = 0$, $\Delta t = 1$, and $\mathbf{u}^0 = (0, 1)^\top$, for
  which $\|\mathbf{u}^1\|_2 = \sqrt{17}/2 > 1 = \|\mathbf{u}^0\|_2$.
- **Formalized statement**: Assuming $\|\mathbf{A}\|_2 \le 1$ — which follows from Assumption 3.1
  whenever $\mathbf{A}$ is normal (`l2_opNorm_le_one_of_isStarNormal_of_spectral`) or symmetric
  with eigenvalues in $[-1, 1]$ (`l2_opNorm_le_one_of_isHermitian_of_abs_eigenvalues_le_one`,
  verified explicitly for the FTCS 1D Dirichlet heat matrix under $\Delta t \le h^2/2$ in
  `l2_opNorm_ftcsDiffusionMatrix_le_one`) — the one-step bound holds in
  `Papers.arxiv_1905_01587.norm_linearInhomTrajectory_succ_le`, and the cumulative bound holds for
  convex interpolations $\mathbf{f}^*$ in `Papers.arxiv_1905_01587.norm_linearInhomTrajectory_le_convex_interp`.

---

### 2. One-step Frobenius snapshot residual minimization in Lemma 3.2

- **Source location**: Section 3.1, Lemma 3.2, `arXiv:1905.01587v1`.
- **Note**: Lemma 3.2 states informally (citing Schmid 2010 and Drmač et al. 2018) that DMD
  minimizes the $m$-step trajectory discrepancy $\|\mathbf{u}^m - \mathbf{u}_{\mathrm{DMD}}^m\|_2$.
  The standard algebraic optimality property of DMD is one-step Frobenius snapshot residual
  minimization: over all linear operators for an exact compact SVD, and over POD-subspace
  operators ($\mathbf{B}\mathbf{U}\mathbf{U}^* = \mathbf{B}$), truncated approximants
  $\mathbf{X}_r = \mathbf{U}\boldsymbol{\Sigma}\mathbf{V}^*$, and reduced $r \times r$
  projected coordinates $\mathbf{U}^*\mathbf{X}$ for a rank-truncated SVD ($r \le \mathrm{rank}(\mathbf{X})$).
- **Formalized statement**: Under an exact compact SVD $\mathbf{X} = \mathbf{U}\boldsymbol{\Sigma}\mathbf{V}^*$,
  `Papers.arxiv_1905_01587.frobenius_norm_dmdApproxOp_mul_sub_le` in
  [`DmdAlgorithm.lean`](Papers/arxiv_1905_01587/DmdAlgorithm.lean) proves
  $\|\mathbf{A}_{\mathrm{DMD}}\mathbf{X} - \mathbf{X}'\|_F \le \|\mathbf{B}\mathbf{X} - \mathbf{X}'\|_F$
  for every matrix $\mathbf{B}$. For rank-truncated SVD factors ($r \le \mathrm{rank}(\mathbf{X})$,
  $\mathbf{U}^*\mathbf{X} = \boldsymbol{\Sigma}\mathbf{V}^*$),
  `frobenius_norm_dmdApproxOp_mul_sub_le_truncApprox`,
  `frobenius_norm_dmdApproxOp_mul_sub_le_of_proj`, and
  `frobenius_norm_dmdReducedMatrix_mul_sub_le` (plus the `HasDmdFactorization` corollaries and
  `hasDmdFactorization_trunc_fin_two_witness`) establish the sharp truncated-SVD optimality bounds.

---

### 3. $n$-dependence of $\varepsilon_m$ for nonzero forcing in Theorem 3.1

- **Source location**: Section 3.2, Theorem 3.1 (Eqs. `(3.7)`–`(3.10)`), `arXiv:1905.01587v1`.
- **Note**: Eq. `(3.10)` defines $\varepsilon_m = c_m(\|\mathbf{u}^0\|_2 + \Delta t
  \max\{\sum_{k=0}^{n-1}\|\mathbf{f}^k\|_2, \sum_{k=1}^{n}\|\mathbf{f}^k\|_2\})$, which still
  depends on $n$ when $\mathbf{f} \ne 0$ unless the forcing norms are uniformly summable
  ($\sum_{k=0}^{\infty} \|\mathbf{f}^k\|_2 \le S_f < \infty$). In addition, step `(3.9)` substitutes
  the homogeneous relation $\mathbf{u}^n = \mathbf{K}\mathbf{u}^{n-1}$ while Eq. `(3.10)` imports
  the forcing sum from the inhomogeneous equation `(2.4)`.
- **Formalized statement**: For the unforced system (`linearHomTrajectory K u0`) with $\|\mathbf{K}\|_2 \le 1$,
  `Papers.arxiv_1905_01587.norm_dmdLocalTruncationError_le_of_opNorm_le_one` proves the uniform-in-$n$
  bound $\|\boldsymbol{\tau}^n\|_2 \le \|\mathbf{K} - \Phi \Lambda \Phi^{-1}\|_F \|\mathbf{u}^0\|_2$.
  For the forced system `(2.4)` with uniformly bounded partial sums $\sum_{k < M} \|\mathbf{f}^k\|_2 \le S_f$
  and $\|\mathbf{f}^k\|_2 \le F_{\sup}$, `Papers.arxiv_1905_01587.norm_dmdLocalTruncationError_le_inhom`
  establishes a uniform-in-$n$ local truncation bound.

---

### 4. Norm identity and matrix order in Remark 3.1 (Eq. `(3.11)`)

- **Source location**: Section 3.2, Remark 3.1, Eq. `(3.11)`, `arXiv:1905.01587v1`.
- **Note**: Eq. `(3.11)` equates the Frobenius norm $\|\mathbf{K} - \Phi \Lambda \Phi^{-1}\|_F$
  with the Euclidean $L^2$ operator norm $\sup_{z \ne 0} \|\mathbf{K} z - \Phi \Lambda \Phi^{-1} z\|_2 / \|z\|_2$,
  substitutes $z = \Phi w$ with $w \in \mathbb{R}^N \setminus \{0\}$ (requiring $\Phi$ to be square
  invertible, $r = N$), and writes $\Lambda \Phi w$ in place of $\Phi \Lambda w$.
- **Lean counterexample**: `Papers.arxiv_1905_01587.frobenius_norm_ne_l2_opNorm_counterexample` in
  [`TruncationError.lean`](Papers/arxiv_1905_01587/TruncationError.lean) shows $\|I_2\|_F = \sqrt{2} \ne 1 = \|I_2\|_2$.
- **Formalized statement**: `Papers.arxiv_1905_01587.opNorm_sub_eq_zero_of_mul_modes` proves that for a
  square invertible matrix $\Phi$ (`IsUnit Phi`) satisfying $\mathbf{K}\Phi = \Phi\Lambda$, the
  operator norm (and hence the Frobenius norm) of $\mathbf{K} - \Phi\Lambda\Phi^{-1}$ vanishes.

---

### 5. Dropped $\Phi\Lambda^k$ factors, rank-deficient $k = 0$ term, and order hypotheses in Theorem 3.2

- **Source location**: Section 3.2, Theorem 3.2 (Eqs. `(3.12)`–`(3.15)` and the concluding
  $O(\Delta t^{q-1})$ order-reduction remark), `arXiv:1905.01587v1`.
- **Discrepancies**:
  1. In proof Eq. `(3.14)`, the $k = 0$ term of $\sum_{k=0}^{n-m-1} \Phi\Lambda^k\Phi^{-1}\boldsymbol{\tau}^{n-k}$
     is $\Phi\Phi^{-1}\boldsymbol{\tau}^n$, whereas the preceding recurrence step yields
     $I_N \boldsymbol{\tau}^n$. When $r < N$, $\Phi\Phi^{-1} \ne I_N$.
  2. Passing from Eq. `(3.15)` to the claimed global error bound Eq. `(3.13)`,
     $\|\mathbf{e}^n\|_2 \le \|\Phi^{-1}\|_F [\|\mathbf{e}^m\|_2 + (n - m)\varepsilon_m]$, drops the
     factors $\|\Phi\Lambda^{n-m}\|_F$ and $\max_{0 \le k \le n-m-1} \|\Phi\Lambda^k\|_F$. Even when
     all columns of $\Phi$ have unit norm and $\mathbf{K} = 0$ (satisfying Assumption 3.1 and
     $\|\mathbf{K}\|_2 \le 1$), or when $\mathbf{K}$ is a symmetric contraction with unnormalized
     eigenvector scaling, the literal inequality Eq. `(3.13)` does not hold.
  3. The concluding remark in the proof of Theorem 3.2 deduces $\|\mathbf{e}^n\|_2 = O(\Delta t^{q-1})$
     when $\varepsilon_m = O(\Delta t^q)$; deriving this quantitatively requires an explicit initial
     global error bound $\|\mathbf{e}^m\|_2 \le C_0 \Delta t^{q-1}$, a uniform propagator norm bound
     $\|\Phi\Lambda^k\Phi^{-1}\|_2 \le M_{\mathrm{op}}$, and a finite time horizon $(n - m)\Delta t \le T$.
- **Lean counterexamples** (in [`TruncationError.lean`](Papers/arxiv_1905_01587/TruncationError.lean)):
  - `Papers.arxiv_1905_01587.theorem32_unit_col_zero_matrix_counterexample`: with $N = r = 2$,
    $\mathbf{K} = 0$, unit-column $\Phi = \begin{pmatrix} 1 & 4/5 \\ 0 & 3/5 \end{pmatrix}$,
    $\Lambda = \mathrm{diag}(1, -1)$, $\mathbf{u}^0 = (0, 1)^\top$, $m = 2$, $n = 3$, we have
    $\boldsymbol{\tau}^k = 0$ for all $k \ge 2$ (so $\varepsilon_2 = 0$ bounds all local truncation
    errors for $k \ge 2$), while
    $\|\mathbf{e}^3\|_2 = \sqrt{73}/3 > \sqrt{50}/3 = \|\Phi^{-1}\|_F (\|\mathbf{e}^2\|_2 + (3 - 2) \cdot 0)$.
  - `Papers.arxiv_1905_01587.theorem32_scaled_symmetric_counterexample`: with
    $\mathbf{K} = \frac{9}{10} I_2$, $\Phi = 2 I_2$, $\Phi^{-1} = \frac{1}{2} I_2$,
    $\Lambda = I_2$, $\mathbf{u}^0 = (1, 0)^\top$, $m = 1$, $n = 2$, and the explicit formula
    $\varepsilon_1 = \|\mathbf{K} - \Phi\Lambda\Phi^{-1}\|_F \|\mathbf{u}^0\|_2 = \sqrt{2}/10$
    from Eq. `(3.10)`, we have $\|\mathbf{e}^2\|_2 = 0.19 > \frac{\sqrt{2}}{2}(0.1 + \frac{\sqrt{2}}{10})$.
  - `Papers.arxiv_1905_01587.proof_eq315_rank_deficient_counterexample`: with $N = 2$, $r = 1$,
    $\mathbf{K} = \frac{1}{2} I_2$, $\Phi = (1, 0)^\top$, $\Phi^{-1} = (1, 0)$, $\Lambda = (1)$,
    $\mathbf{u}^0 = (0, 1)^\top$, $m = 1$, $n = 2$, the expansion in Eq. `(3.14)` evaluates to $0$
    in the second coordinate while $\mathbf{e}^2 = (0, 1/4)^\top$.
- **Amended statements**: `Papers.arxiv_1905_01587.dmdGlobalError_eq_sum_of_lt` preserves
  $I_N \boldsymbol{\tau}^n$ explicitly at $k = 0$ alongside
  $\sum_{k=1}^{n-m-1} \Phi\Lambda^k\Phi^{-1}\boldsymbol{\tau}^{n-k}$,
  `Papers.arxiv_1905_01587.norm_dmdGlobalError_le_sharp_op` and
  `Papers.arxiv_1905_01587.norm_dmdGlobalError_le_sharp_frobenius` retain the exact
  operator/Frobenius propagation factors $\|\Phi\Lambda^{n-m}\Phi^{-1}\|_2$ and $\|\Phi\Lambda^k\|_F$,
  and `Papers.arxiv_1905_01587.norm_dmdGlobalError_order_dt_pred` proves the $O(\Delta t^{q-1})$
  bound under explicit initial-error, uniform propagator, and finite-horizon hypotheses.

---

### 6. Kirchhoff lifting operator and one-step state reconstruction in Section 3.3

- **Source location**: Section 3.3, Eqs. `(3.16)`–`(3.23)`, `arXiv:1905.01587v1`.
- **Note**:
  1. Eq. `(3.20)` writes the discretized Kirchhoff step as $\mathbf{u}^{n+1} = \mathbf{u}^n + \Delta t \boldsymbol{\eta}^* + \Delta t \mathbf{F}^*$, omitting the spatial discretization matrix $\boldsymbol{\mathcal{A}}$ from Eq. `(3.18)`. Our definition `IsKirchhoffStep` restores $\boldsymbol{\mathcal{A}}$ ($\mathbf{u}^{n+1} = \mathbf{u}^n + \Delta t(\boldsymbol{\mathcal{A}}\boldsymbol{\eta}^* + \mathbf{F}^*)$).
  2. Containing $\mathbf{u}, \boldsymbol{\eta}(\mathbf{u}), \mathbf{F}(\mathbf{u})$ in the span of a finite observable dictionary $\mathbf{g}(\mathbf{u})$ (Eqs. `(3.19)` and `(3.21)`) implies exact one-step linear state reconstruction $\mathbf{u}^{n+1} = \mathbf{M}\mathbf{y}^n$, whereas full polynomial observable closure $\mathbf{y}^{n+1} = \mathbf{K}\mathbf{y}^n$ (Eq. `(3.22)`) does not follow automatically for polynomial nonlinearities without the stronger Koopman-invariance condition of Assumption 2.1.
- **Formalized statement**: `Papers.arxiv_1905_01587.IsPointwiseKirchhoffDictionary.exists_state_reconstruct_matrix`
  in [`KoopmanObservables.lean`](Papers/arxiv_1905_01587/KoopmanObservables.lean) proves the exact one-step linear state
  reconstruction $\mathbf{u}^{n+1} = \mathbf{M}\mathbf{y}^n$, while full observable evolution
  $\mathbf{y}^{n+1} = \mathbf{K}\mathbf{y}^n$ is formalized under `IsKoopmanInvariantSpan` /
  `HasKoopmanMatrix`.

---

### 7. Notation notes in Sections 2.1–2.2 (`arXiv:1905.01587v1`)

- **Algorithms 1 and 2, Step 1**: Step 1 writes $\mathbf{V} \in \mathbb{C}^{r \times m}$ where
  $\mathbf{V} \in \mathbb{C}^{m \times r}$ (so $\mathbf{V}^* \in \mathbb{C}^{r \times m}$) is
  required for the truncated SVD $\mathbf{X} \approx \mathbf{U}\boldsymbol{\Sigma}\mathbf{V}^*$.
  Our formalization types `V : Matrix (Fin m) (Fin r) 𝕜`.
- **Definition 2.1, Eq. `(2.11)`**: Eq. `(2.11)` defines $\mathcal{K} g(\mathbf{u}) = g(\mathcal{N}(\mathbf{u}))$
  using the ODE vector field $\mathcal{N}$ of Eq. `(2.8)` rather than the flow map $\mathcal{N}_t$
  (used in Eq. `(2.12)`) or the infinitesimal Lie generator $\nabla g \cdot \mathcal{N}$. Our
  formalization uses `Dynamics.Semigroup.discreteKoopmanOp` / `koopmanOp` for the flow-map
  Koopman operator $\mathcal{K}_t$ and `HasKoopmanGenerator` for the continuous-time generator.
- **Algorithm 2, Steps 2 and 4**: Steps 2 and 4 print $\mathbf{X}'$ in
  $\tilde{\mathbf{K}} = \mathbf{U}^* \mathbf{X}' \mathbf{V}\boldsymbol{\Sigma}^{-1}$ and
  $\Phi = \mathbf{X}' \mathbf{V}\boldsymbol{\Sigma}^{-1}\mathbf{W}$ where the shifted observable
  snapshot matrix $\mathbf{Y}'$ (introduced in Step 0, Eq. `(2.14)`) is intended. Our formalization
  applies Algorithm 1 consistently to the observable matrices $\mathbf{Y}$ and $\mathbf{Y}'$.

## Source & Attribution

- **Title**: *Predictive Accuracy of Dynamic Mode Decomposition*
- **Author(s)**: Hannah Lu, Daniel M. Tartakovsky
- **Source**: [https://arxiv.org/abs/1905.01587](https://arxiv.org/abs/1905.01587)
  (`arXiv:1905.01587v1`, 2019-05-05)
- **Copyright**: Copyright © 2019 Hannah Lu and Daniel M. Tartakovsky (retained by the original
  authors under CC BY 4.0).
- **Source Paper License**:
  [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its
  disclaimer of warranties and limitation of liability (Section 5 of
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1905_01587/*.lean`) and
  accompanying `README.md` file are a modified, adapted work generated autonomously by AI from the
  source preprint: informal definitions, algorithms, lemmas, and theorems were translated into Lean 4
  declarations with machine-checked proofs (and statement clarifications, repairs, and
  counterexamples documented in `## Formalization Notes`). Original paper source files are not
  redistributed here. Nothing in this formalization implies endorsement by, or affiliation with,
  the original authors or copyright holders.

## Mathematical Scope

This formalization covers all formalizable mathematical definitions, algorithms, assumptions,
lemmas, theorems, and discretized PDE test setups in Sections 2–4 of `arXiv:1905.01587v1`:

- **Formalized**:
  - State-space and observable-space DMD algorithms (Algorithms 1–2), snapshot matrices
    `X, X', Y, Y'`, SVD-based pseudoinverse regression `dmdApproxOp`, exact modal eigenvector
    recovery, Frobenius column least-squares optimality, analytic prediction `Φ Λ^n b`, and the
    relative singular-value rank threshold `r = max {i : σ_i > ε σ_1}` (Eq. `(4.2)`).
  - Discrete-time Koopman operators (`Dynamics.Semigroup.discreteKoopmanOp`), finite-dimensional
    Koopman-invariant observable spans (Assumption 2.1), and Kirchhoff transform lifting for
    quasilinear reaction-diffusion equations (`kirchhoffDiffusivityPotential`, Eqs. `(3.16)`–`(3.23)`).
  - Spectral stability (Assumption 3.1), repaired discrete maximum principle (Lemma 3.1), local
    and global DMD truncation error bounds (Theorems 3.1–3.2 and Remark 3.1, Eq. `(3.11)`), plus
    explicit `Fin 2` counterexamples to unguarded statements in the preprint.
  - Explicit FTCS 1D Dirichlet heat-diffusion stability under the CFL condition `Δt ≤ h^2 / 2`
    via DST-I spectral diagonalization (`Matrix.dirichletLaplacian1D`, Eq. `(4.1)`), Test 1b
    periodic forcing, Allen–Cahn (Test 2, Eq. `(4.3)`), Kirchhoff-lifted state-dependent diffusion
    (Test 3, Eqs. `(4.4)`–`(4.5)`), and cubic NLS observables (Test 4, Eq. `(4.6)`, using
    `NumericalAnalysis.delfourDiscreteLaplacian`).
- **Scope boundary**: Empirical wall-clock runtime measurements and numerical plot outputs in
  Section 4 (e.g., comparing POD-DEIM and DMD execution timings on `500 × 500` grids) are
  experimental benchmarks rather than deductive mathematical statements and are not part of the
  Lean formalization.

## Paper-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_1905_01587`.

| Paper Item (`arXiv:1905.01587v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1, Eqs. `(2.4)`–`(2.6)` | `DmdAlgorithm.lean` | `linearInhomTrajectory`, `linearHomTrajectory`, `snapshotMatrix`, `shiftedSnapshotMatrix` |
| Sec. 2.1, Alg. 1, Eqs. `(2.7)` & `(3.6)` | `DmdAlgorithm.lean` | `HasDmdFactorization`, `dmdReducedMatrix`, `dmdModes`, `dmdApproxOp`, `dmdPredict`, `dmdPredict_succ_of_leftInverse`, `HasDmdFactorization.mul_modes_eq_of_invariant`, `hasDmdFactorization_fin_two_witness`, `hasDmdFactorization_trunc_fin_two_witness` |
| Sec. 2.2, Def. 2.1, Eqs. `(2.8)`–`(2.12)` | `KoopmanObservables.lean` | `flowTrajectory`, `discreteKoopmanOp_eval_flowTrajectory`, `discreteKoopmanOp_iterate_eval_flowTrajectory` |
| Sec. 2.2, Assump. 2.1, Eq. `(2.13)` | `KoopmanObservables.lean` | `IsKoopmanInvariantSpan`, `HasKoopmanMatrix`, `IsKoopmanInvariantSpan.exists_hasKoopmanMatrix`, `HasKoopmanMatrix.eval_flowTrajectory` |
| Sec. 2.2, Alg. 2, Eqs. `(2.14)`–`(2.16)` | `DmdAlgorithm.lean` | `observableSnapshotMatrix`, `shiftedObservableSnapshotMatrix`, `dmdPredictState`, `dmdPredictState_eq_of_exact_linear` |
| Sec. 3.1, Assump. 3.1, Eq. `(3.1)` | `TruncationError.lean` | `SatisfiesSpectralRadiusLeOne`, `SatisfiesRealSpectralRadiusLeOne`, `l2_opNorm_le_one_of_isStarNormal_of_spectral` |
| Sec. 3.1, Lemma 3.1, Eqs. `(3.2)`–`(3.5)` | `TruncationError.lean` | `norm_linearInhomTrajectory_succ_le`, `norm_linearInhomTrajectory_le_convex_interp`, `nonnormal_assumption31_norm_growth_counterexample` |
| Sec. 3.1, Lemma 3.2 | `DmdAlgorithm.lean` | `frobenius_norm_dmdApproxOp_mul_sub_le`, `frobenius_norm_dmdApproxOp_mul_sub_le_truncApprox`, `frobenius_norm_dmdApproxOp_mul_sub_le_of_proj`, `frobenius_norm_dmdReducedMatrix_mul_sub_le` |
| Sec. 3.2, Theorem 3.1, Eqs. `(3.7)`–`(3.10)` | `TruncationError.lean` | `dmdBMatrix`, `dmdLocalTruncationError`, `norm_dmdLocalTruncationError_le`, `norm_dmdLocalTruncationError_le_inhom` |
| Sec. 3.2, Remark 3.1, Eq. `(3.11)` | `TruncationError.lean` | `opNorm_sub_eq_zero_of_mul_modes`, `frobenius_norm_ne_l2_opNorm_counterexample` |
| Sec. 3.2, Theorem 3.2, Eqs. `(3.12)`–`(3.15)` | `TruncationError.lean` | `dmdGlobalError`, `dmdGlobalError_eq_sum_of_lt`, `norm_dmdGlobalError_le_sharp_op`, `norm_dmdGlobalError_le_sharp_frobenius`, `norm_dmdGlobalError_order_dt_pred`, `theorem32_unit_col_zero_matrix_counterexample`, `theorem32_scaled_symmetric_counterexample`, `proof_eq315_rank_deficient_counterexample` |
| Sec. 3.3, Eqs. `(3.16)`–`(3.23)` | `KoopmanObservables.lean` | `kirchhoffDiffusivityPotential`, `hasDerivAt_kirchhoffDiffusivityPotential`, `IsPointwiseKirchhoffDictionary`, `IsPointwiseKirchhoffDictionary.exists_state_reconstruct_matrix` |
| Sec. 4.1, Tests 1a–1b, Eqs. `(4.1)`–`(4.2)` | `ParabolicExamples.lean`, `DmdAlgorithm.lean` | `ftcsDiffusionMatrix`, `l2_opNorm_ftcsDiffusionMatrix_le_one`, `test1bBoundaryScalar_periodic`, `test1_dmd_end_to_end_error_bound`, `dmdRankThreshold` |
| Sec. 4.2, Tests 2a–2b, Eq. `(4.3)` | `ParabolicExamples.lean`, `KoopmanObservables.lean` | `allenCahnStep`, `allenCahn_test2_dictionary_witness` |
| Sec. 4.3, Test 3, Eqs. `(4.4)`–`(4.5)` | `ParabolicExamples.lean`, `KoopmanObservables.lean` | `nonlinearDiffStep`, `nonlinearDiffStep_mem_observable_span`, `kirchhoff_test3_dictionary_witness` |
| Sec. 4.4, Test 4, Eq. `(4.6)` | `ParabolicExamples.lean` | `cubicNlsSolitonInit`, `cubicNlsObservable`, `cubicNls_rhs_linear_in_observable` |

## Building

```bash
lake build
```
