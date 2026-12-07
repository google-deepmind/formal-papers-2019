# Distributed Stochastic Nonsmooth Nonconvex Optimization (`arXiv:1911.00844v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vyacheslav Kungurtsev, *Distributed Stochastic Nonsmooth Nonconvex Optimization* (`arXiv:1911.00844v1`, `main.tex`, `ll. 1–589`, dated `2019-11-03`), built under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Formalization Notes

The notes below record six mathematical discrepancies observed while formalizing Vyacheslav Kungurtsev, *Distributed Stochastic Nonsmooth Nonconvex Optimization* (`arXiv:1911.00844v1`, compiled source `main.tex`, `ll. 1–589`, dated `2019-11-03`). Every item below is accompanied by a compiling Lean 4 counterexample in `Papers/arxiv_1911_00844/Errata.lean` and the corresponding amended statement used in the main formalization.

### 1. Network Matrix Sign and Per-Agent Neighbor Update (Eqs. (4)–(5), `ll. 146–156, 285, 296, 392`)

- **Compiled text**: Lines 146–150 define $\mathbf{L} = \mathbf{I} - \mathbf{W}$ with $\mathbf{W} = \mathbf{A} \otimes \mathbf{I}$ where $\mathbf{A}$ has positive off-diagonals on edges, then assume $\mathbf{L}$ is doubly stochastic (`1 = \lambda_1(\mathbf{L}) \ge \dots \ge \lambda_n(\mathbf{L}) \ge -1`). Lines 285 (Eq. (4)) and 296 (Eq. (5)) write
  $$x_{(i)}^{\nu+1} = (1 - w_{ii})(x_{(i)}^\nu - \gamma^\nu y_{(i)}^\nu) + \sum_{j \in \mathcal{N}_i} w_{ij}(x_{(j)}^\nu - \gamma^\nu y_{(i)}^\nu)$$
  and $x^{\nu+1} = ((\mathbf{I}_n - \mathbf{W}) \otimes \mathbf{I}_m)(x^\nu - \gamma^\nu y^\nu)$.
- **Note**: For a row-sum-one mixing matrix $W$ with positive off-diagonals, $I - W$ has negative off-diagonals and zero row sums (so $I - W$ is not doubly stochastic and $(I - W) \otimes I_m$ maps every consensus vector to $0$). Moreover, using $y_{(i)}^\nu$ instead of $y_{(j)}^\nu$ inside the neighbor sum in Eq. (4) (`l. 285`) disagrees with a Kronecker matrix-vector product `(W ⊗ I_m)(x^\nu - \gamma^\nu y^\nu)`.
- **Counterexamples**: `not_doublyStochastic_sub_weight_and_kronIdMap_one_sub` and `algstep_duplicate_y_ne_kronIdMap`.
- **Formalized statement**: Algorithm 1 is formalized as `algoStep W γ x y = Matrix.kronIdMap W (x - γ • y)` for a symmetric row-sum-one matrix `W` with `Matrix.disagreementSpectralRadius W R hW ≤ β < 1` (equivalently `W = I - L` for a connected symmetric PSD graph Laplacian `L` with `λ_max(L) < 2`).

### 2. Mean Iterate Normalization, Dimension, Stepsize, and Drift Sign (Eq. (8), `ll. 359, 392–395, 405–410, 429`)

- **Compiled text**: Line 359 defines $\bar{\mathbf{x}}^k = (\mathbf{1}_n \mathbf{1}_n^T \otimes \mathbf{I}_m)\mathbf{x}^k$ without `1 / n`. Lines 393 (Eq. (8)), 405, and 408 average over `1 / m` and $i = 1,\dots,m$ (the ambient dimension rather than the agent count `n`) and omit the step size $\gamma^k$, while using a minus sign in Eq. (8) versus `+g_k` in the unnumbered display following Eq. (8) (`l. 410`) and `-g_k` in Theorem 1 (`l. 429`).
- **Counterexamples**: `agentMean_eq_replicate_ne_kronIdMap_one_one_transpose` and `agentMean_update_missing_stepsize_and_dim`.
- **Formalized statement**: The network mean is `Matrix.agentMean x = (n : ℝ)⁻¹ • ∑ i : Fin n, x i`, satisfying the exact identity `Matrix.agentMean (algoStep W γ x y) = Matrix.agentMean x - γ • Matrix.agentMean y` (`Consensus.agentMean_algoStep`).

### 3. Quantifier Order in Assumption 3 (`ll. 201–207`)

- **Compiled text**: The second disjunct of Assumption 3 (`l. 205`) reads “$\exists D$ such that for all $\mathbf{x}$, for all $\mathbf{z} \in \mathcal{B}_o(\mathbf{x}, D)$, $\mathcal{A}_i(\mathbf{x}) = \mathcal{A}_i(\mathbf{z})$”, placing $\exists D$ outside $\forall \mathbf{x}$ and using $\mathbb{R}^n$ in `l. 209` for the ambient space $\mathbb{R}^m$.
- **Note**: Placing $\exists D > 0$ outside $\forall \mathbf{x}$ forces the active set $\mathcal{A}_i$ to be globally constant on each connected component of $\mathbb{R}^m$, ruling out even `f(x) = |x| = max(x, -x)` (`not_assumption3_literal_abs_real`).
- **Formalized statement**: `IsNonDegenerateActivePoint` places `∃ D > 0` inside `∀ x ∉ 𝒵`, matching the standard pointwise neighborhood-constancy condition on a full-measure open set (`HasLocallyConstantActiveSet`).

### 4. Equicontinuity and Uniform Cesàro Convergence in Theorem 1 (`ll. 424–461`)

- **Compiled text**: Theorem 1 (citing Kushner–Yin Theorem 5.6.3) assumes continuity of each $g_k$, upper semicontinuity of $G$, and pointwise Cesàro convergence $\lim_{k,j \to \infty} \mathrm{dist}\bigl(\frac{1}{j}\sum_{l=k}^{k+j-1} g_l(\mathbf{X}), G(\mathbf{X})\bigr) = 0$, without equicontinuity or uniformity over compact sets.
- **Note**: Pointwise convergence of $g_k(\mathbf{X}) \to G(\mathbf{X})$ (and hence pointwise Cesàro convergence) for continuous uniformly locally bounded $g_k$ allows spikes of shrinking width tracking `X^k = 1 + 1 / (k + 1)` so that `X^k → 1`, even though `G(x) = {x}` has `{0}` as its unique internally chain transitive set.
- **Counterexample**: `kushner_literal_counterexample`.
- **Formalized statement**: `ODE.aptOmegaLimit_isDiffInclusionICT_of_cesaro_perturbed` and `Inclusion.kushnerYin_inclusion_compact` include the standard Kushner–Yin equicontinuity and uniform Cesàro convergence hypotheses on compact sets.

### 5. Discrete Zero-Set Avoidance Under Nonzero Martingale Noise (Theorem 2, `ll. 497–504`)

- **Compiled text**: The proof of Theorem 2 states that because $\mathbf{x}^k$ has nonzero noise for all $k$, $\mathbf{x}_{(i)}^k \notin \mathcal{Z}$ and $\bar{\mathbf{x}}^k \notin \mathcal{Z}$ hold almost surely for all $k > 0$, and deduces vanishing Cesàro density of active-set mismatches `A_i(\bar{x}^k) ≠ A_i(x^k_{(i)})`.
- **Note**: Nonzero martingale-difference noise supported parallel to a measure-zero nonsmooth hyperplane `Z` (for example `f_i(u, v) = |u| + v² / 2` in `ℝ²` with `Z = {0} × ℝ` and Rademacher noise along `(0, 1)`) allows trajectories initialized outside `Z` to land and remain on `Z` for every `k ≥ 1` with probability `1`.
- **Counterexample**: `exists_nonzero_martingale_noise_always_in_singular_set`.
- **Formalized statement**: `Inclusion.lean` proves differential inclusion tracking unconditionally for weakly convex / finite-max $C^{1,1}$ objectives via the closed-graph property of `clarkeGradSet (f i)` and the exact weakly convex Clarke sum rule (`NonsmoothOptimization.clarkeGradSet_finset_sum_of_isWeaklyConvex`), while `CesaroTracking.lean` separately formalizes the Cesàro active-set tracking proof under explicit Cesàro mismatch vanishing (`meanIterate_inclusion_of_cesaro_activeSet`).

### 6. Stationary-Point Density vs. Sard Condition in Theorem 3 (`ll. 516–530`)

- **Compiled text**: Theorem 3 (citing Davis–Drusvyatskiy [Theorem 4.2]) assumes that the set of stationary points of `F` is dense (`l. 519`), and asserts that Assumption 3 implies this density (`l. 527`).
- **Note**: Even for the smooth strongly convex quadratic `F(θ) = (3/2) θ²`, the stationary set `{0}` is nowhere dense, whereas the intended Davis–Drusvyatskiy Sard hypothesis is that the set of critical values `F '' (criticalSet F ∩ L)` has empty interior (and weak convexity of finite-max $C^{1,1}$ functions directly implies the Lyapunov descent property without needing Whitney stratification as an external assumption). Moreover, finite-max $C^{1,1}$ structure (Assumption 3) alone does not imply the Sard condition in general dimension, contrary to `main.tex` `l. 527`.
- **Counterexample**: `not_dense_criticalSet_quadratic_and_empty_interior_criticalValues`.
- **Formalized statement**: `Convergence.davisDrusvyatskiy_theorem3_ict` and `Convergence.davisDrusvyatskiy_theorem3_discrete` use the repaired empty-interior critical-value Sard condition `interior (F '' (criticalSet F ∩ L)) = ∅` and prove Lyapunov descent directly from weak convexity. The end-to-end distributed convergence theorems (`ae_meanIterate_convergence_of_finset_sup'`, `ae_meanIterate_convergence_of_finset_sup'_of_eigenvalues`, `meanIterate_convergence_of_cesaro_activeSet`, as well as `meanIterate_convergence_of_weaklyConvex` and `ae_meanIterate_convergence_of_weaklyConvex`) therefore take the Sard condition `interior (F '' criticalSet F) = ∅` as an explicit additional hypothesis (`hSard`) beyond Assumptions 1–5.

## Source & Attribution

- **Title**: *Distributed Stochastic Nonsmooth Nonconvex Optimization*
- **Author(s)**: Vyacheslav Kungurtsev
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1911.00844 (`arXiv:1911.00844v1`); arXiv math.OC (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

This formalization covers all formalizable mathematical definitions, assumptions, lemmas, propositions, theorems, and structural examples in `main.tex` (`ll. 1–589`), isolated inside `namespace Papers.arxiv_1911_00844` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- `Papers/arxiv_1911_00844/Problem.lean`: Global objective `globalObjective`, auxiliary stacked objective `stackedObjective`, Kronecker distributed subgradient step `distributedSubgradStep`, `Matrix.agentMean` calculus, symmetric row-sum-one spectral contraction bounds (`Assumption 1`), finite-max $C^{1,1}$ active-set calculus (`Assumption 3`), weak convexity, exact Clarke sum rule and Marchaud/Lyapunov properties, and agent-mean martingale-difference / Kushner–Clark noise bounds (`Assumptions 2, 4, 5`).
- `Papers/arxiv_1911_00844/Consensus.lean`: Algorithm 1 (`algoStep`, `IsAlgoTrajectory`), exact network-mean recurrence (`agentMean_algo_succ`), eigenvalue-radius consensus bridge, deterministic and almost-sure consensus convergence (`Lemma 1`), and explicit 3-agent non-vacuity trajectory witnesses.
- `Papers/arxiv_1911_00844/Inclusion.lean`: Averaged-drift perturbation decomposition (Eq. (8)), time-rescaled Kushner–Yin/Kushner–Clark differential inclusion invariance (`Theorem 1`), and unconditional almost-sure differential inclusion tracking (`Theorem 2`) for continuous weakly convex and finite-max $C^{1,1}$ objectives.
- `Papers/arxiv_1911_00844/CesaroTracking.lean`: Explicit Cesàro active-set averaging bridge (`isKushnerClarkNoise_of_cesaro_zero`, `isKushnerClarkNoise_indicator_bad_of_cesaro`, `meanIterate_inclusion_of_cesaro_activeSet`) capturing the source paper's active-set comparison argument under explicit Cesàro mismatch vanishing.
- `Papers/arxiv_1911_00844/Convergence.lean`: Clarke critical set `criticalSet`, joint convergence predicate `ConvergesToCriticalSet`, repaired Davis–Drusvyatskiy Theorem 3 (`davisDrusvyatskiy_theorem3_ict`, `davisDrusvyatskiy_theorem3_discrete`), and end-to-end distributed critical-point convergence theorems for both mean and individual agent iterates.
- `Papers/arxiv_1911_00844/Examples.lean`: Concrete Section 2.2 DNN/ReLU/sigmoid/$l_1$ objective properties (including failure of weak convexity for `|relu(t) - 1|`) and nonconvex finite-max $C^{1,1}$ double-well objective with finite critical values.
- `Papers/arxiv_1911_00844/Witnesses.lean`: Concrete Kushner–Yin trajectory witness (`exists_kushnerYin_inclusion_nondegenerate`) and end-to-end 3-agent stochastic and Cesàro active-set convergence witnesses (`exists_finThree_stochastic_convergence_witness`, `exists_finThree_cesaro_activeSet_convergence_witness`).
- `Papers/arxiv_1911_00844/Errata.lean` (and `## Formalization Notes`): Self-contained counterexamples on canonical carriers for six statement discrepancies in `main.tex` (`ll. 1–589`), together with the mathematically amended formulations used across the main convergence proofs.

Section 5 (`Numerical Results`, `main.tex` `ll. 535–570`) reports empirical MNIST training simulations rather than formal mathematical theorems and is outside the mathematical theorem inventory. Wherever the compiled source text exhibits notational typos or quantifier/hypothesis mismatches (`## Formalization Notes`), the main theorems formalize the mathematically amended statements under standard Lean axioms without introducing any external axioms.
