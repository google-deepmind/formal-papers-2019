# Formalization of Scott & Mjolsness (2019), `arXiv:1909.04203v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of C. B. Scott and E. Mjolsness,
*Novel diffusion-derived distance measures for graphs* (`arXiv:1909.04203v1`, compiled source
`GDWEC.tex`), built under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *Novel diffusion-derived distance measures for graphs*
- **Author(s)**: C. B. Scott, Eric Mjolsness
- **Copyright**: Copyright © 2019 C. B. Scott, Eric Mjolsness (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1909.04203 (`arXiv:1909.04203v1`); arXiv cs.LG (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and documentation are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Key Results

Every mathematical definition, theorem, lemma, corollary, and algorithmic invariant in
`GDWEC.tex` (Sections 1.2–1.3, 2–4, 5.1, 5.3.3, 6, and Section 10.1) is formalized inside
`namespace Papers.arxiv_1909_04203` using `SimpleGraph`, `SimpleGraph.boxProd` (`G □ H`),
`SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.lapMatrix`,
`Matrix.Norms.Frobenius`, `NormedSpace.exp`, `Matrix.IsHermitian.spectral_theorem`,
`PseudoMetric`, and `Optimization.IsFullAssignment`:

- **Definitions and constraints** ([`Defs.lean`](Papers/arxiv_1909_04203/Defs.lean)): negative combinatorial graph
  Laplacian `paperLaplacian`, heat kernel `lapExpKernel`, orthogonal and sparse prolongation
  constraints (`IsOrthoProlongation`, `IsTransitiveConstraint`, `IsSparseProlongation`), metric
  axioms (`IsPremetric`, `IsPseudometric`, `IsRhoInframetric`), diffusion distances (`expDiffDist`,
  `linearDiffDist`, `tsgdd`, `regExpDiffDist`, `regLinearDiffDist`), and graph lineages
  (`IsGraphLineage`, `squareGridGraph`, `multiBarbellGraph`).
- **Prolongation constraints and sparsity**
  ([`ProlongationConstraints.lean`](Papers/arxiv_1909_04203/ProlongationConstraints.lean)): Frobenius norm contraction
  (Lemma 1, `lem:p_lem_1`), orthogonal projector identities, compactness of `IsOrthoProlongation`
  via `Matrix.stiefelMatrixSet`, and transitivity/feasibility of power-law sparsity
  `IsSparseProlongation` (Section 2.3, `sparsity_section`).
- **Metric properties and boundedness** ([`MetricProperties.lean`](Papers/arxiv_1909_04203/MetricProperties.lean)):
  uniform time-boundedness (`bddAbove_expDiffDistAtTime_range`, Section 2.1), infimum attainment,
  Hammond comparison, self-vanishing, premetric symmetry of optimized `D` and `\tilde{D}`, and
  fixed-`α = 1` triangle inequalities and `PseudoMetric` structures (Theorem 1,
  `thm:constant_alpha_thm`; Corollary 1, `cor:constant_alpha_exp`).
- **Time-scaled and regularized distances**
  ([`ScaledAndRegularized.lean`](Papers/arxiv_1909_04203/ScaledAndRegularized.lean)): triangle inequalities, symmetry,
  self-vanishing, and `PseudoMetric` structures for the Time-Scaled Graph Diffusion Distance
  (Theorem 2, `thm:tsgdd_triangle`, `tsgddPseudoMetric`), the regularized exponential distance
  (Theorem 8, `regExpDiffDist_triangle`, `regExpDiffPseudoMetric`), and the regularized linear
  distance (Section 6, `regLinearDiffDist_triangle`, `regLinearDiffPseudoMetric`).
- **Graph box products and path limits** ([`BoxProducts.lean`](Papers/arxiv_1909_04203/BoxProducts.lean),
  [`ProductAndLimits.lean`](Papers/arxiv_1909_04203/ProductAndLimits.lean)): Kronecker decomposition `lapExpKernel_boxProd`,
  sharp convex/summed/`min` box-product bounds (Theorem 3, `thm:sq_grid_lim_lem`, and Section 3.3,
  `eqn:graph_product_special_case`), exact Neumann cosine (DCT-II) diagonalization of
  `SimpleGraph.pathGraph n` (Section 5.3.3), modewise convergence (Lemma 5,
  `lem:path_eigen_limit`), and Cauchy convergence `pathGraph_expDiffDistAtTime_tendsto_zero` /
  `pathGraph_expDiffDistSq_tendsto_zero` (Theorem 7, `thm:pa_lim_lem`).
- **Spectral diagonalization and LAP bounds** ([`SpectralAssignment.lean`](Papers/arxiv_1909_04203/SpectralAssignment.lean)):
  sorted Laplacian eigenvalues/eigenvectors, Frobenius objective reduction, subpermutation
  equivalence with `Optimization.IsFullAssignment`, linear, exponential, and TSGDD LAP upper bounds
  (Theorem 4, `thm:LAP_bound`), primal-dual strong duality
  (`exists_optimal_fullAssignment_linear_lap`), and the column-unit-norm spectral lower bound
  (Section 10.1, `appndx:slb`, `spectralLowerBound_le_linearDiffDistAtAlpha`).
- **Crossing uniqueness and frontier algorithms**
  ([`AssignmentAlgorithm.lean`](Papers/arxiv_1909_04203/AssignmentAlgorithm.lean)): crossing uniqueness (Lemma 2,
  `lem:unique_soln`), 2-opt monotonicity (Lemma 3, `lem:mono_incr`), interval shift (Lemma 4) and
  matching agreement (Theorem 5, `thm:matching_agreement`), lower-hull optimality (Theorem 6), and
  `Merge-Soln` / frontier upper-bound invariants (Algorithms 1–2, `alg:linear_alg`,
  `alg:exponential_alg`).
- **Source discrepancy counterexamples and non-vacuity** ([`Errata.lean`](Papers/arxiv_1909_04203/Errata.lean)):
  machine-checked counterexamples for compiled statement discrepancies in `GDWEC.tex` (with sharp
  repairs proved in the modules above) and intended-domain non-vacuity proofs for all four graph
  lineages (`pathGraph`, `cycleGraph`, `squareGridGraph`, `multiBarbellGraph`) and
  `IsSparseProlongation 1` triples.

### Modeling Conventions & Out-of-Scope Empirical Material

- **Graph lineages and `SimpleGraph`**: `GDWEC.tex:309` draws the 1-vertex root graph $G_0$ with
  a self-loop and `barbells.png` visualizes the $n = 2$ case with a 2-edge multigraph cycle;
  `IsGraphLineage` and `multiBarbellGraph` use `Mathlib`'s irreflexive `SimpleGraph` (`G 0 = ⊥` on
  a 1-vertex type, which has the same zero combinatorial Laplacian, and `SimpleGraph.cycleGraph 2 =
  K_2`), with all four lineage predicates proved in [`Errata.lean`](Papers/arxiv_1909_04203/Errata.lean).
- **Numerical experiments**: Section 4.3 (`GDWEC.tex:1173-1176`) and Sections 5.2–5.3.2
  (`GDWEC.tex:1203-1284`, timings, parameter-sweep histograms, and experimental plots) consist of
  empirical software benchmarks and experimental figures rather than mathematical theorems, and are
  outside the scope of this formalization.

## Formalization Notes

During formalization of `GDWEC.tex` (`arXiv:1909.04203v1`), eight compiled statement discrepancies
(plus minor pseudocode indexing slips) were identified, each accompanied by a machine-checked
counterexample in [`Errata.lean`](Papers/arxiv_1909_04203/Errata.lean) and a sharp proved repair:

1. **Section 2.1 (`eqn:D_limit_2`, `GDWEC.tex:394-397`) — Large-time limit vanishing**:
   - *Source claim*: $\lim_{t_c \to \infty} D^2(G_1, G_2 \mid t_c, \alpha = 1, P = [I_{n_1}; 0]) = 0$.
   - *Counterexample*: `Papers.arxiv_1909_04203.expDiffObj_completeGraph_one_two_standardEmbedding`
     and `Papers.arxiv_1909_04203.counterexample_eqn_D_limit_2_nonzero_limit` show for
     $G_1 = K_1$, $G_2 = K_2$, and $P = [I_1; 0]$ that the objective equals
     $(1 - e^{-2t})^2 / 2 \to 1/2 \neq 0$.
   - *Repair*: Uniform boundedness in $t \ge 0$ holds unconditionally via spectral contraction
     (`Papers.arxiv_1909_04203.expDiffDistAtTime_le_sq_add_sqrt_card`,
     `Papers.arxiv_1909_04203.bddAbove_expDiffDistAtTime_range`).
2. **Section 2.3 (`sparsity_section`, `GDWEC.tex:441`, `454`) — Sparsity degree ratio and `s = 0`**:
   - *Source claim*: `GDWEC.tex:441` writes $(n_{P\text{ coarse}} / n_{P\text{ fine}})^s$ as the
     degree upper bound, and `GDWEC.tex:454` states that "when $s = 0$, there is no sparsity
     constraint."
   - *Counterexample*: `Papers.arxiv_1909_04203.counterexample_sparsity_ratio_and_zero_exponent`
     and `Papers.arxiv_1909_04203.not_isSparseProlongation_of_one_lt_card` show that with
     $(n_1/n_2)^s$ (for $n_1 = 2 < n_2 = 4$, $s = 1$) or with $s = 0$ (where $(n_2/n_1)^0 = 1$), no
     column-orthonormal matrix satisfies the bound whenever $|V_1| \ge 2$.
   - *Repair*: `Papers.arxiv_1909_04203.IsSparseProlongation` uses $(|V_2| / |V_1|)^s$
     ($n_{\text{fine}} / n_{\text{coarse}}$), which is nonempty and transitive for $s \ge 1$ when
     $2 \le (|V_2| / |V_1|)^s$ (`Papers.arxiv_1909_04203.exists_isSparseProlongation_of_two_le_rpow`).
3. **Theorem 1 (`thm:constant_alpha_thm`, `GDWEC.tex:540-582`) — Squared vs. unsquared triangle inequality**:
   - *Source claim*: The statement at `GDWEC.tex:542` writes the triangle inequality for
     $\tilde{D}^2(\cdot, \cdot \mid \alpha = 1)$, whereas the proof applies the Frobenius triangle
     inequality to $\tilde{D} = \sqrt{\tilde{D}^2}$.
   - *Counterexample*: `Papers.arxiv_1909_04203.counterexample_constant_alpha_linear_sq_triangle`
     exhibits connected 4-vertex graphs $K_4, K_4 \setminus \{01\}, K_4 \setminus \{01, 02\}$
     satisfying $\tilde{D}^2(G_1, G_2 \mid 1) \le 4$ and $\tilde{D}^2(G_2, G_3 \mid 1) \le 4$ while
     $10 \le \tilde{D}^2(G_1, G_3 \mid 1)$.
   - *Repair*: `Papers.arxiv_1909_04203.linearDiffDistAtAlpha_one_triangle` and
     `Papers.arxiv_1909_04203.isPseudometric_linearDiffDistAtAlpha_one_isOrthoProlongation` prove
     the triangle inequality and pseudometric structure for $\tilde{D}$.
4. **Theorem 3 (`thm:sq_grid_lim_lem`, `GDWEC.tex:692-697`, `743`), Section 3.3 (`eqn:graph_product_special_case`, `GDWEC.tex:766-788`), and Section 5.3.3 (`GDWEC.tex:1436-1438`) — Box-product weights and `min` bounds**:
   - *Source claims*: `GDWEC.tex:692-697` places $\lambda$ and $1 - \lambda$ on the summed factor
     norms; `GDWEC.tex:766-774` takes the minimum of those two summed-norm expressions;
     `GDWEC.tex:780-788` (`eqn:graph_product_special_case`) factors out $\min(\|E_1\|_F, \|E_2\|_F)$
     instead of $\|E_1\|_F + \|E_2\|_F$; `GDWEC.tex:743` writes $\|\cdot\|_F^2$ instead of
     $\|\cdot\|_F$; and in Section 5.3.3 (`GDWEC.tex:1436-1438`), the display reverses the
     $\sup_t$ inequality at `GDWEC.tex:1436` (writing
     $D(\mathrm{Sq}_n, \mathrm{Sq}_{n+1}) \le D(\mathrm{Sq}_n, \mathrm{Sq}_{n+1} \mid t_c, \alpha_c)$)
     and writes $D(\mathrm{Pa}_{n+1}, \mathrm{Pa}_{n+1} \mid t_c, \alpha_c)$ in place of
     $D(\mathrm{Pa}_n, \mathrm{Pa}_{n+1} \mid t_c, \alpha_c)$ at `GDWEC.tex:1437` (while using the
     correct summed-norm factor $\|E(\mathrm{Pa}_n)\|_F + \|E(\mathrm{Pa}_{n+1})\|_F$).
   - *Counterexamples*: `Papers.arxiv_1909_04203.counterexample_boxProd_weighted_bound`,
     `Papers.arxiv_1909_04203.counterexample_boxProd_min_bound`, and
     `Papers.arxiv_1909_04203.counterexample_boxProd_special_case_min`.
   - *Repair*: [`BoxProducts.lean`](Papers/arxiv_1909_04203/BoxProducts.lean) proves the sharp convex combination
     `Papers.arxiv_1909_04203.expDiffDistAtTimeAlpha_boxProd_sInf_le`, the summed-norm bound
     `Papers.arxiv_1909_04203.expDiffDistAtTimeAlpha_boxProd_le_sum_norms`, the $\min$ endpoint
     bound `Papers.arxiv_1909_04203.expDiffDistAtTimeAlpha_boxProd_sInf_le_min`, and the
     identical-factor specialization
     `Papers.arxiv_1909_04203.expDiffDistAtTimeAlpha_boxProd_self_le` with coefficient
     $\|E_1\|_F + \|E_2\|_F$.
5. **Lemma 2 (`lem:unique_soln`, `GDWEC.tex:1067-1101`) — Crossing uniqueness and root sign slip**:
   - *Source claim*: Lemma 2 claims unconditionally that distinct matchings meet at most once on
     $\alpha > 0$. In the proof, `GDWEC.tex:1089-1091` retains the factor $2$ on the cross terms
     (which `GDWEC.tex:1096` absorbs into $C_1, C_2$ as
     $\alpha^2 (A_1 - A_2) + (C_2 - C_1) = 0$), and `GDWEC.tex:1098` solves this with a sign slip
     as $\alpha = \pm\sqrt{(C_2 - C_1)/(A_1 - A_2)}$ instead of
     $\alpha = \pm\sqrt{(C_1 - C_2)/(A_1 - A_2)}$.
   - *Counterexample*: `Papers.arxiv_1909_04203.counterexample_unique_soln_degenerate` exhibits two
     distinct embeddings $K_1 \hookrightarrow K_3$ whose `matchingLinearCost` curves coincide for
     all $\alpha > 0$ due to repeated eigenvalues.
   - *Repair*: `Papers.arxiv_1909_04203.matchingLinearCost_sub_eq`,
     `Papers.arxiv_1909_04203.unique_positive_crossing` (under $A(\sigma_1) \neq A(\sigma_2)$),
     and the full dichotomy `Papers.arxiv_1909_04203.eq_or_forall_matchingLinearCost_eq`.
6. **Lemma 3 (`lem:mono_incr`, `GDWEC.tex:1109-1116`), Lemma 4 (`GDWEC.tex:1120-1162`), Theorem 5 (`thm:matching_agreement`, `GDWEC.tex:1103-1164`), and Theorem 6 (`GDWEC.tex:1166-1170`) — Optimal matching monotonicity, interval radius, and lower-hull statement**:
   - *Source claims*: Lemma 3 (`GDWEC.tex:1109-1116`) claims every optimal matching is monotone
     without requiring strict eigenvalue monotonicity; Lemma 4 (`GDWEC.tex:1121`) allows
     $\varepsilon = \alpha^*$ (where $\alpha^* - \varepsilon = 0$ makes $1/(\alpha^* - \varepsilon)$
     undefined); and Theorem 6 (`GDWEC.tex:1166`) writes $f_{M_2}$ for $f_{M_3}$ and labels both
     branches `(1)`.
   - *Counterexample*: `Papers.arxiv_1909_04203.counterexample_mono_incr_arbitrary_optimal` shows
     that `Equiv.swap 0 1` on $K_3$ is optimal for all $\alpha > 0$ while violating `StrictMono`.
   - *Repair*: `Papers.arxiv_1909_04203.strictMono_of_optimal_of_strictMono`,
     `Papers.arxiv_1909_04203.exists_monotone_optimal_matching`,
     `Papers.arxiv_1909_04203.optimal_matching_shift_le_midpoint` ($0 < \varepsilon < \alpha^*$),
     `Papers.arxiv_1909_04203.exists_agreed_optimal_matching_of_interval`, and
     `Papers.arxiv_1909_04203.lower_hull_dichotomy`.
7. **Section 5.3.3 (`GDWEC.tex:1297`) — Path-graph eigenvalue denominator**:
   - *Source claim*: `GDWEC.tex:1297` writes $-2 + 2\cos(k\pi/(n-1))$ in prose before using
     $-2 + 2\cos(k\pi/n)$ in Lemma 5 (`lem:path_eigen_limit`) and Theorem 7 (`thm:pa_lim_lem`).
   - *Counterexample*: `Papers.arxiv_1909_04203.counterexample_path_eigen_formula_n_sub_one` checks
     on $\mathrm{Pa}_2$ at $k = 1$ that $-4$ is not an eigenvalue of $L(\mathrm{Pa}_2)$.
   - *Repair*: `Papers.arxiv_1909_04203.pathLaplacianEig` and
     `Papers.arxiv_1909_04203.paperLaplacian_pathGraph_eq_pathEigenbasis_mul_diagonal`.
8. **Section 6 (`GDWEC.tex:1530`) — Regularized linear distance matrix order**:
   - *Source claim*: `GDWEC.tex:1530` writes $\|P L_2 - \alpha L_2 P\|_F$ as the third regularizer
     term of $\tilde{D}_{\mathrm{reg}}$.
   - *Counterexample*: `Papers.arxiv_1909_04203.counterexample_regLinear_order_typo` exhibits
     $G_2 = \mathrm{Pa}_3$ at $\alpha = 1$ with swap matrix $P$ where $0 < \|P L_2 - L_2 P\|_F$,
     and for rectangular prolongations ($n_1 \neq n_2$) the product $P L_2$ is ill-typed.
   - *Repair*: `Papers.arxiv_1909_04203.regLinearDiffObj` uses $L_2 P - \alpha L_2 P$, matching
     `regExpDiffObj` (`GDWEC.tex:1461-1462`), and
     `Papers.arxiv_1909_04203.regLinearDiffDist_triangle` proves the triangle inequality and
     pseudometric structure.

*(Minor pseudocode typos in Algorithm 1 (`alg:linear_alg`) and Algorithm 2 (`alg:exponential_alg`) at
`GDWEC.tex:836`, `852`, `887`, `920`—writing $\tilde{e}^{(2)}, \tilde{e}^{(2)}$ for
$\tilde{e}^{(1)}, \tilde{e}^{(2)}$, $\alpha_1, \alpha_2$ for $\alpha_i, \alpha_{i+1}$, and
$\max_i$ for $\min_i$—are corrected in the corresponding Lean invariants in
[`AssignmentAlgorithm.lean`](Papers/arxiv_1909_04203/AssignmentAlgorithm.lean).)*

## Module Map

| File | Contents |
| --- | --- |
| [`Defs.lean`](Papers/arxiv_1909_04203/Defs.lean) | Laplacians, constraints, distance objectives, graph lineages |
| [`ProlongationConstraints.lean`](Papers/arxiv_1909_04203/ProlongationConstraints.lean) | Norm contractions (Lemma 1), compactness, power-law sparsity |
| [`MetricProperties.lean`](Papers/arxiv_1909_04203/MetricProperties.lean) | Boundedness, attainment, fixed-`α = 1` triangle inequalities (Theorem 1, Corollary 1) |
| [`ScaledAndRegularized.lean`](Papers/arxiv_1909_04203/ScaledAndRegularized.lean) | TSGDD (`\tilde{D}_r`, Theorem 2) and regularized (`D_reg`, Theorem 8; `\tilde{D}_reg`, Section 6) pseudometrics |
| [`BoxProducts.lean`](Papers/arxiv_1909_04203/BoxProducts.lean) | Kronecker kernel decomposition and box-product upper bounds (Theorem 3, Section 3.3) |
| [`ProductAndLimits.lean`](Papers/arxiv_1909_04203/ProductAndLimits.lean) | Path DCT-II spectrum, Lemma 5, and `Pa_n` Cauchy limits (Theorem 7) |
| [`SpectralAssignment.lean`](Papers/arxiv_1909_04203/SpectralAssignment.lean) | Spectral basis change, LAP upper bounds (Theorem 4), spectral lower bound (Section 10.1) |
| [`AssignmentAlgorithm.lean`](Papers/arxiv_1909_04203/AssignmentAlgorithm.lean) | Crossing uniqueness (Lemma 2), monotonicity (Lemma 3), shift/agreement (Lemma 4, Theorem 5), lower hull (Theorem 6), `Merge-Soln` (Algorithms 1–2) |
| [`Errata.lean`](Papers/arxiv_1909_04203/Errata.lean) | Counterexamples to literal `GDWEC.tex` slips & non-vacuity |

## Verification

Built under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

```bash
lake build --no-ansi -q Papers_arxiv_1909_04203
```
