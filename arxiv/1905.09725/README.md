# A New Algorithm that Generates the Image of the Attractor of a Generalized Iterated Function System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1905.09725v1` (`Papers.arxiv_1905_09725`).

## Formalization Notes

The notes below record boundary-case statement discrepancies identified while formalizing
Radu Miculescu, Alexandru Mihail, and Silviu-Aurelian Urziceanu,
*"A new algorithm that generates the image of the attractor of a generalized iterated function
system"*, `arXiv:1905.09725v1` (`Miculescu_Mihail_Urziceanu-13-05-2019.tex`), together with the
corresponding Lean 4 counterexamples and amended statements.

---

### 1. Section IV.B, Remark 4.1 (`arXiv:1905.09725v1`, lines 408–412) — Upper-Boundary Grid Point Count on $[0, D]^M$

- **Source location**: `Miculescu_Mihail_Urziceanu-13-05-2019.tex`, Section III
  (lines 243–248, 292–296) and Section IV.B, Remark 4.1 (lines 408–412), in `arXiv:1905.09725v1`.
- **Note**: In Section III, a generalized iterated function system (GIFS) of order $p \ge 2$
  is defined on $[0, D]^M$ with constitutive contractions $f_l : ([0, D]^M)^p \to [0, D]^M$, and
  the quantized iterates are
  $$\tilde{A}_k = \left\{ \frac{D}{n_k} \left\lfloor \frac{n_k}{D} f_l(u_1, \dots, u_p) \right\rfloor
    \,\middle|\, u_1, \dots, u_p \in \tilde{A}_{k-1},\; l \in \{1, \dots, L\} \right\}.$$
  Remark 4.1 writes $y_{k+1} \le L (n_k)^\beta$ (with $\beta = p M$) for the number of points/tuples
  evaluated at step $k + 1$, implicitly counting $n_k$ grid values per coordinate. However, when a
  coordinate of $f_l(u_1, \dots, u_p) \in [0, D]^M$ attains the upper endpoint $D$, its scaled floor
  equals $\lfloor \frac{n_k}{D} D \rfloor = n_k$, so the quantized coordinates lie in
  $\{0, \frac{D}{n_k}, \dots, \frac{(n_k - 1) D}{n_k}, D\}$ of cardinality $n_k + 1$, yielding up to
  $(n_k + 1)^M$ distinct grid points in $\tilde{A}_k$ and up to $L (n_k + 1)^{p M}$ tuple
  evaluations at the next step.
- **Lean counterexample**: In `Papers/arxiv-1905.09725/GridAlgorithm.lean`,
  `Papers.arxiv_1905_09725.boundaryGridCounterGIFS` defines a binary ($p = 2$, $L = 2$) hyperbolic GIFS on
  $[0, 1]^2$ ($D = 1$, $M = 2$) with contraction factor $C = 1/2 < 1$
  (`Papers.arxiv_1905_09725.isHyperbolicGIFSWith_boundaryGridCounterGIFS`,
  `Papers.arxiv_1905_09725.gifsLipConst_boundaryGridCounterGIFS_pos`). Starting from the two-point seed
  $K_0 = \{(0, 0), (1, 1)\} \in P_{cp}([0, 1]^2)$ (`Papers.arxiv_1905_09725.boundaryGridCounterSeed`) with
  $n_k = 2$, the first quantized set $\tilde{A}_1$ contains the five distinct grid points
  $(0, 0), (\frac{1}{2}, \frac{1}{2}), (1, \frac{1}{2}), (\frac{1}{2}, 1), (1, 1)$, so
  $|\tilde{A}_1| \ge 5 > 4 = n_1^M$ (`Papers.arxiv_1905_09725.ncard_gridSetSeq_boundaryGridCounterGIFS_gt`) and
  $L |\tilde{A}_1|^p \ge 50 > 32 = L n_1^{p M}$
  (`Papers.arxiv_1905_09725.stepEvaluations_boundaryGridCounterGIFS_gt`).
- **Amended statements**: `Papers.arxiv_1905_09725.ncard_gridSetSeq_le_succ_pow` and
  `Papers.arxiv_1905_09725.stepEvaluations_gridSetSeq_le_succ_pow` prove the unconditional bounds
  $|\tilde{A}_k| \le (n_k + 1)^M$ and $L |\tilde{A}_k|^p \le L (n_k + 1)^{p M}$ for every GIFS on
  $[0, D]^M$, while `Papers.arxiv_1905_09725.ncard_gridSetSeq_le_pow` and
  `Papers.arxiv_1905_09725.stepEvaluations_gridSetSeq_le_pow` prove the unshifted bounds $|\tilde{A}_k| \le n_k^M$
  and $L |\tilde{A}_k|^p \le L n_k^{p M}$ whenever each constitutive map takes values in
  $[0, D)^M$ (as verified for Section VI.A in `Papers.arxiv_1905_09725.ncard_gridSetSeq_exampleACube_le` and
  `Papers.arxiv_1905_09725.stepEvaluations_gridSetSeq_exampleACube_le`).

---

### 2. Section V, Remarks 5.1 and 5.3 (`arXiv:1905.09725v1`, lines 609–619 and 671–673) — Degenerate Base $x_0 L^{1/(p-1)} = 1$ when $L = 1$ and $|K_0| = 1$

- **Source location**: `Miculescu_Mihail_Urziceanu-13-05-2019.tex`, Section IV.A
  (lines 396–400) and Section V, Remark 5.1 (lines 609–619) and Remark 5.3 (lines 671–673), in
  `arXiv:1905.09725v1`.
- **Note**: Under the standing setup of Section III (lines 243–248, 281), a GIFS has
  $L \in \mathbb{N}^*$ constitutive contractions, $p \ge 2$, $M \ge 1$, $C \in (0, 1)$, and a
  nonempty finite seed $K_0 \in P_{cp}([0, D]^M)$ of cardinality $x_0 = |K_0| \ge 1$. Remarks 5.1
  and 5.3 state without excluding $(L, x_0) = (1, 1)$ that
  $$\lim_{\varepsilon \to 0^+} \frac{\mathcal{C}_g(\varepsilon)}{\mathcal{C}_c(\varepsilon)} = 0
    \qquad\text{and}\qquad
    \lim_{C \to 1^-} \frac{\mathcal{C}_g(\varepsilon)}{\mathcal{C}_c(\varepsilon)} = 0
    \quad (\varepsilon \in (0, 1)),$$
  where $\mathcal{C}_c(\varepsilon) = (x_0 L^{1/(p-1)})^{(1/\varepsilon)^{\log_{1/C}(p)}}$ and
  $\mathcal{C}_g(\varepsilon) = (1 - C^{\beta/(\beta+1)})^{-\beta-1} (1/\varepsilon)^{p M}$. When
  $L = 1$ and $x_0 = 1$, the base $x_0 L^{1/(p-1)}$ equals $1$, so $\mathcal{C}_c(\varepsilon) = 1$
  for all $\varepsilon > 0$ and $C \in (0, 1)$, whereas $\mathcal{C}_g(\varepsilon) \to +\infty$
  both as $\varepsilon \to 0^+$ and as $C \to 1^-$.
- **Lean counterexamples**: In `Papers/arxiv-1905.09725/Complexity.lean`,
  `Papers.arxiv_1905_09725.complexityDet_one_one` proves $\mathcal{C}_c(\varepsilon) = 1$ for $x_0 = 1$ and
  $L = 1$, and `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_one_one_nhdsGT_zero_atTop`,
  `Papers.arxiv_1905_09725.not_tendsto_complexityGrid_div_complexityDet_one_one_nhdsGT_zero`,
  `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_one_one_nhdsLT_one_atTop`, and
  `Papers.arxiv_1905_09725.not_tendsto_complexityGrid_div_complexityDet_one_one_nhdsLT_one` prove that both ratios
  diverge to $+\infty$ (hence do not converge to $0$) for every $p \ge 1$, $M \ge 1$, $C \in (0, 1)$,
  and $\varepsilon > 0$.
- **Amended statements**: `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsGT_zero` and
  `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsLT_one` prove both zero limits under the
  sharp condition $1 < x_0 L^{1/(p-1)}$, with direct corollaries for $L \ge 2, x_0 \ge 1$
  (`Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsGT_zero_of_two_le_L`,
  `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsLT_one_of_two_le_L`) and for
  $x_0 \ge 2, L \ge 1$
  (`Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsGT_zero_of_two_le_seed`,
  `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsLT_one_of_two_le_seed`).

---

### 3. Section VI.B (`arXiv:1905.09725v1`, lines 742–750) — Non-Invariance of $[0, 1]^2$ and Exit of the Attractor

- **Source location**: `Miculescu_Mihail_Urziceanu-13-05-2019.tex`, Definition 2.1
  (lines 169–173), Section III (lines 243–248), and Section VI.B (lines 742–750), in
  `arXiv:1905.09725v1`.
- **Note**: Definition 2.1 requires each constitutive map of a GIFS on $(X, d)$ to be a
  contraction $f_i : X^p \to X$. Section VI.B specifies $\mathcal{F} = (([0, 1]^2, d), \{f_1, f_2\})$
  with
  $$f_1((x_1, y_1), (x_2, y_2)) = (0.1 x_1 + 0.16 y_1 - 0.01 x_2 + 0.3 y_2,\;
    -0.05 y_1 + 0.15 x_2 + 0.15 y_2),$$
  $$f_2((x_1, y_1), (x_2, y_2)) = (0.09 x_1 - 0.1 y_1 - 0.15 x_2 + 0.14 y_2 + 0.4,\;
    0.14 x_1 + 0.14 y_1 + 0.14 x_2 + 0.04).$$
  The unit square $[0, 1]^2$ is not forward-invariant under $f_1$: for $(0, 1), (0, 0) \in [0, 1]^2$,
  $f_1((0, 1), (0, 0)) = (0.16, -0.05) \notin [0, 1]^2$. Moreover, even when $\{f_1, f_2\}$ is
  regarded as a hyperbolic GIFS on $\mathbb{R}^2$, its unique nonempty compact attractor
  $A_{\mathcal{F}} \subseteq \mathbb{R}^2$ is not contained in $[0, 1]^2$: the diagonal fixed points
  $(0, 0)$ of $f_1$ and $(\frac{864}{2251}, \frac{386}{2251})$ of $f_2$ both lie in $A_{\mathcal{F}}$,
  so $f_1((\frac{864}{2251}, \frac{386}{2251}), (0, 0)) = (\frac{5182}{56275}, -\frac{193}{22510}) \in
  A_{\mathcal{F}}$ has negative second coordinate.
- **Lean counterexamples**: In `Papers/arxiv-1905.09725/Examples.lean`,
  `Papers.arxiv_1905_09725.exampleB_zero_not_mem_euclideanCube` and
  `Papers.arxiv_1905_09725.not_forall_mapsTo_exampleB_euclideanCube` refute forward-invariance of $[0, 1]^2$, and
  `Papers.arxiv_1905_09725.not_gifsAttractor_exampleB_subset_euclideanCube` proves that the unique attractor of
  `Papers.arxiv_1905_09725.exampleB` on $\mathbb{R}^2$ is not a subset of $[0, 1]^2$.
- **Amended statements**: `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleB` establishes hyperbolicity on
  $\mathbb{R}^2$ with contraction factor $3/5$, and `Papers.arxiv_1905_09725.mapsTo_exampleBShifted_euclideanCube`,
  `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleBShiftedCube`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_quadSubdiv_exampleBShiftedCube_lt`, and
  `Papers.arxiv_1905_09725.dist_gridCompacts_optIntSteps_exampleBShiftedCube_lt` verify forward-invariance,
  hyperbolicity, and grid convergence on $[-1, 1]^2$ (translated by $(1, 1)$ to
  `Papers.arxiv_1905_09725.EuclideanCube 2 2`).

---

### 4. Section VI.C (`arXiv:1905.09725v1`, lines 782–790) — Non-Invariance of Axis-Aligned Squares vs. Disk Invariance Inside $[0, 1]^2$

- **Source location**: `Miculescu_Mihail_Urziceanu-13-05-2019.tex`, Section VI.C
  (lines 782–790), in `arXiv:1905.09725v1`.
- **Note**: Section VI.C specifies $\mathcal{F} = (([0, 1]^2, d), \{f_1, f_2\})$ with
  $$f_1((x_1, y_1), (x_2, y_2)) = (0.5 x_1 - 0.5 y_1 + 0.001 x_2 + 0.45,\;
    0.5 x_1 + 0.5 y_1 + 0.001 y_2 - 0.05),$$
  $$f_2((x_1, y_1), (x_2, y_2)) = (0.2 x_1 + 0.01 x_2 + 0.14 y_2 + 0.147,\;
    0.2 y_1 + 0.01 y_2 + 0.105).$$
  Evaluating $f_1$ at $((0, 0), (0, 0)) \in ([0, 1]^2)^2$ gives $(0.45, -0.05) \notin [0, 1]^2$. In
  fact, because the linear part of $f_1$ in $(x_1, y_1)$ has $\ell_1$-row norm $0.5 + 0.5 = 1$ and
  adds $0.001 x_2$, no axis-aligned square $[a, a + D] \times [b, b + D]$ of side length $D > 0$ is
  forward-invariant under $f_1$: the first coordinate of $f_1$ attains two values on
  $([a, a + D] \times [b, b + D])^2$ differing by $1.001 D > D$.
- **Lean counterexamples**: In `Papers/arxiv-1905.09725/Examples.lean`,
  `Papers.arxiv_1905_09725.exampleC_zero_not_mem_euclideanCube` and
  `Papers.arxiv_1905_09725.not_forall_mapsTo_exampleC_euclideanCube` refute forward-invariance of $[0, 1]^2$, and
  `Papers.arxiv_1905_09725.not_mapsTo_exampleC_axisAlignedSquare` proves that no axis-aligned square of positive
  side length is forward-invariant under $f_1$.
- **Amended statements**: `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleC` proves that $\{f_1, f_2\}$ is a
  hyperbolic GIFS on $\mathbb{R}^2$ with Euclidean contraction factor $3/4$, while
  `Papers.arxiv_1905_09725.closedBall_exampleC_subset_euclideanCube`, `Papers.arxiv_1905_09725.mapsTo_exampleC_closedBall`,
  `Papers.arxiv_1905_09725.gifsAttractor_exampleC_subset_closedBall`, and
  `Papers.arxiv_1905_09725.gifsAttractor_exampleC_subset_euclideanCube` prove that the closed Euclidean disk
  $\overline{B}((0.46, 0.42), 0.42) \subseteq [0, 1]^2$ is forward-invariant under both $f_1$ and
  $f_2$, so the unique attractor $A_{\mathcal{F}} \subseteq \mathbb{R}^2$ is nonetheless contained
  in $[0, 1]^2$.

## Source & Attribution

- **Title**: A new algorithm that generates the image of the attractor of a generalized iterated function system
- **Authors**: Radu Miculescu, Alexandru Mihail, and Silviu-Aurelian Urziceanu
- **Copyright**: Copyright © 2019 Radu Miculescu, Alexandru Mihail, and Silviu-Aurelian Urziceanu (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1905.09725v1 (formalized version: `arXiv:1905.09725v1`, submitted 2019-05-19)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed as-is without warranties or representations of any kind, as set forth in Section 5 of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-1905.09725/*.lean`) and companion documentation (`Papers/arxiv-1905.09725/README.md`) are an AI-generated mathematical formalization adapted from `arXiv:1905.09725v1`, translating its definitions, remarks, derivations, and examples into machine-checked Lean 4 statements and proofs. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Covers every formalizable definition, theorem, remark, constrained optimization calculation, asymptotic limit, integer-rounding convergence bound, and planar GIFS example in Sections II–VI of `arXiv:1905.09725v1`. Empirical wall-clock runtime observations and rendered `.eps` fractal images in Section VI (Remarks 6.1–6.3 and Figures 1–6) are physical/visual observations outside formal mathematical scope.
- **Statement discrepancies**: Four boundary and domain-invariance discrepancies in `arXiv:1905.09725v1` (Remark 4.1 on the upper boundary of $[0, D]^M$, Remarks 5.1 and 5.3 at $(L, |K_0|) = (1, 1)$, and forward-invariance of $[0, 1]^2$ in Sections VI.B and VI.C) are documented with machine-checked counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`arXiv:1905.09725v1`) | Lean 4 module | Key declarations |
|:--- |:--- |:--- |
| **II. Preliminaries** (Definition 2.1, Theorem 2.2, Definition 2.3, Remark 2.4) | [`Preliminaries.lean`](Papers/arxiv_1905_09725/Preliminaries.lean) | `Papers.arxiv_1905_09725.directedHausdorffDist`, `Papers.arxiv_1905_09725.dist_eq_max_directedHausdorffDist`, `Papers.arxiv_1905_09725.lipConst`, `Papers.arxiv_1905_09725.IsMetricContraction`, `Papers.arxiv_1905_09725.gifsLipConst`, `Papers.arxiv_1905_09725.forall_isMetricContraction_iff_isHyperbolicGIFS`, `Papers.arxiv_1905_09725.fractalOp`, `Papers.arxiv_1905_09725.diagFractalOp`, `Papers.arxiv_1905_09725.gifsAttractor`, `Papers.arxiv_1905_09725.existsUnique_fixedPoint_fractalOp`, `Papers.arxiv_1905_09725.tendsto_presicSeq_fractalOp`, `Papers.arxiv_1905_09725.contractingWith_diagFractalOp`, `Papers.arxiv_1905_09725.dist_iterate_diagFractalOp_gifsAttractor_le` |
| **III. The presentation of the algorithms** (Euclidean cube $[0, D]^M$, deterministic iterates $A_k$, grid iterates $\tilde{A}_k$, step errors $\varepsilon_k$) | [`Preliminaries.lean`](Papers/arxiv_1905_09725/Preliminaries.lean), [`GridAlgorithm.lean`](Papers/arxiv_1905_09725/GridAlgorithm.lean) | `Papers.arxiv_1905_09725.euclideanFloor`, `Papers.arxiv_1905_09725.euclideanCube`, `Papers.arxiv_1905_09725.EuclideanCube`, `Papers.arxiv_1905_09725.diam_euclideanCube`, `Papers.arxiv_1905_09725.gridStepError`, `Papers.arxiv_1905_09725.gridQuantize`, `Papers.arxiv_1905_09725.detSetSeq`, `Papers.arxiv_1905_09725.detCompacts`, `Papers.arxiv_1905_09725.gridSetSeq`, `Papers.arxiv_1905_09725.gridCompacts` |
| **IV.A. Complexity of the deterministic algorithm** (recurrence $x_{k+1} \le L x_k^p$, accuracy threshold, $\mathcal{C}_c$) | [`Complexity.lean`](Papers/arxiv_1905_09725/Complexity.lean), [`GridAlgorithm.lean`](Papers/arxiv_1905_09725/GridAlgorithm.lean) | `Papers.arxiv_1905_09725.detRecurrence_bound`, `Papers.arxiv_1905_09725.rpow_log_inv_eq`, `Papers.arxiv_1905_09725.complexityDet`, `Papers.arxiv_1905_09725.ncard_detSetSeq_succ_le`, `Papers.arxiv_1905_09725.ncard_detSetSeq_le`, `Papers.arxiv_1905_09725.dist_detCompacts_gifsAttractor_le_of_log_lt` |
| **IV.B. Complexity of the grid algorithm** (Remarks 4.1–4.3, constrained minimization of $\sum \varepsilon_k^{-\beta}$, minimization of $h(y)$, $\mathcal{C}_g$, integer rounding) | [`Complexity.lean`](Papers/arxiv_1905_09725/Complexity.lean), [`GridAlgorithm.lean`](Papers/arxiv_1905_09725/GridAlgorithm.lean) | `Papers.arxiv_1905_09725.gridStepBudget_eq_inv_gridStepError_sum`, `Papers.arxiv_1905_09725.ncard_gridSetSeq_le_succ_pow`, `Papers.arxiv_1905_09725.ncard_gridSetSeq_le_pow`, `Papers.arxiv_1905_09725.dist_gridCompacts_diagFractalOp_lt`, `Papers.arxiv_1905_09725.dist_gridCompacts_cubeAttractor_le`, `Papers.arxiv_1905_09725.gridCostObjective_optStepError`, `Papers.arxiv_1905_09725.gridCostObjective_optStepError_le`, `Papers.arxiv_1905_09725.hasDerivAt_stepCountObjective`, `Papers.arxiv_1905_09725.stepCountObjective_min_le`, `Papers.arxiv_1905_09725.complexityGrid`, `Papers.arxiv_1905_09725.tendsto_minGridObjective_div_complexityGrid`, `Papers.arxiv_1905_09725.optIntSteps`, `Papers.arxiv_1905_09725.optIntSubdiv`, `Papers.arxiv_1905_09725.dist_gridCompacts_optIntSteps_lt` |
| **V. Final remarks** (Remarks 5.1, 5.2, 5.3) | [`Complexity.lean`](Papers/arxiv_1905_09725/Complexity.lean), [`Preliminaries.lean`](Papers/arxiv_1905_09725/Preliminaries.lean), [`GridAlgorithm.lean`](Papers/arxiv_1905_09725/GridAlgorithm.lean) | `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsGT_zero`, `Papers.arxiv_1905_09725.abs_sub_floor_add_half_le`, `Papers.arxiv_1905_09725.improvedGridQuantize`, `Papers.arxiv_1905_09725.improvedGridCompacts`, `Papers.arxiv_1905_09725.dist_improvedGridCompacts_cubeAttractor_le`, `Papers.arxiv_1905_09725.complexityIFS`, `Papers.arxiv_1905_09725.tendsto_inv_log_inv_nhdsLT_one`, `Papers.arxiv_1905_09725.tendsto_complexityGrid_div_complexityDet_nhdsLT_one` |
| **VI. Examples** ($n_k = k^2$ error bound; planar GIFSs A, B, and C) | [`GridAlgorithm.lean`](Papers/arxiv_1905_09725/GridAlgorithm.lean), [`Examples.lean`](Papers/arxiv_1905_09725/Examples.lean) | `Papers.arxiv_1905_09725.quadSubdiv`, `Papers.arxiv_1905_09725.dist_gridCompacts_quadSubdiv_lt`, `Papers.arxiv_1905_09725.exampleACube`, `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleACube`, `Papers.arxiv_1905_09725.dist_gridCompacts_quadSubdiv_exampleACube_lt`, `Papers.arxiv_1905_09725.dist_gridCompacts_optIntSteps_exampleACube_lt`, `Papers.arxiv_1905_09725.exampleB`, `Papers.arxiv_1905_09725.exampleBShiftedCube`, `Papers.arxiv_1905_09725.exampleC`, `Papers.arxiv_1905_09725.gifsAttractor_exampleC_subset_euclideanCube` |
