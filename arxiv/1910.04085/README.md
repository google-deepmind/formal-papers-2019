# Formalization of *The Area of the Convex Hull of Sampled Curves: a Robust Functional Statistical Depth Measure* (`arXiv:1910.04085v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the mathematical statement discrepancies and formalization conventions
identified while formalizing Guillaume Staerman, Pavlo Mozharovskyi, and Stephan Clémençon,
*"The Area of the Convex Hull of Sampled Curves: a Robust Functional Statistical Depth Measure"*,
`arXiv:1910.04085v2` (staged compiled TeX source `Robust_FSD_arxiv.tex`). The mathematical
discrepancies are witnessed by compiling Lean 4 counterexamples on genuine probability measures on
$C([0, 1], \mathbb{R})$ in `Papers/arxiv_1910_04085/Counterexamples.lean` and
`Papers/arxiv_1910_04085/ContinuityCounterexamples.lean`, paired with their amended theorems in
`Papers/arxiv_1910_04085/Kernel.lean` and `Papers/arxiv_1910_04085/Properties.lean`.

---

### 1. Non-Degeneracy at Degree $J = 1$

- **Source location (`arXiv:1910.04085v2`, `Robust_FSD_arxiv.tex`)**:
  Section 3.1, Proposition 3.1 (`Robust_FSD_arxiv.tex:227`: *"For all $J \ge 1$, the depth function $D_J$ (respectively, $\bar{D}_J$) fulfills the following properties: 'non-degeneracy'..."*) and Section 2.2 (`Robust_FSD_arxiv.tex:151`).
- **Mathematical note**:
  At $J = 1$, the numerator of the ACH kernel is the $2$-dimensional Lebesgue measure $\lambda(\mathrm{conv}(\mathrm{graph}(\{X_1\})))$ of the convex hull of a single curve's graph. Whenever $X_1(t) = u t + v$ is an affine curve, $\mathrm{graph}(\{X_1\}) = \{(t, u t + v) : t \in [0, 1]\}$ is a line segment in $\mathbb{R}^2$, which is already convex and has $2$-dimensional Lebesgue measure $0$. Pushing forward the uniform probability measure on $[0, 1]$ along the continuous injection $u \mapsto (t \mapsto u t)$ yields a non-atomic probability measure $P$ on $C([0, 1], \mathbb{R})$ (`lineRayProb`) supported entirely on affine curves. For every query curve $x \in C([0, 1], \mathbb{R})$, the kernel vanishes $P$-almost surely, so $D_1(x, P) = \bar{D}_1(x, P) = 0$ for all $x \in C([0, 1], \mathbb{R})$ and
  $$\inf_{x \in C([0,1])} D_1(x, P) = 0 = \sup_{x \in C([0,1])} D_1(x, P),$$
  violating strict inequality $\inf_x D(x, P) < \sup_x D(x, P)$. For all $J \ge 2$, any two distinct curves $X_1 \ne X_2$ span a convex hull of strictly positive planar area (`EuclideanSpace.volumeReal_convexHull_graph_union_pos`), and non-atomicity of $P$ ensures $\mathbb{P}(X_1 = X_2) = 0$, so $D_J(x, P) > 0$ and $\bar{D}_J(x, P) > 0$ everywhere.
- **Lean verification**:
  - Counterexamples: `Papers.arxiv_1910_04085.not_isNonDegenerateDepth_achDepth_one` and `Papers.arxiv_1910_04085.not_isNonDegenerateDepth_avgAchDepth_one` (`Papers/arxiv_1910_04085/ContinuityCounterexamples.lean`).
  - Amended statements and proofs (for all $J \ge 2$): `Papers.arxiv_1910_04085.achDepth_pos_of_two_le`, `Papers.arxiv_1910_04085.avgAchDepth_pos_of_two_le`, `Papers.arxiv_1910_04085.isNonDegenerateDepth_achDepth`, and `Papers.arxiv_1910_04085.isNonDegenerateDepth_avgAchDepth` (`Papers/arxiv_1910_04085/Properties.lean`).

---

### 2. Continuity in $P$ at Atomic Distributions and Uniform Continuity in $P$

- **Source location (`arXiv:1910.04085v2`, `Robust_FSD_arxiv.tex`)**:
  Section 2.2 (`Robust_FSD_arxiv.tex:162-163`: *"(Uniform-) continuity in $P$: For all $x$ in $\mathcal{C}([0,1])$, the mapping $P \in \mathcal{P}(\mathcal{C}([0,1])) \mapsto D(x, P)$ is (uniformly-) continuous w.r.t. the Lévy–Prohorov metric"*), Section 3.1, Proposition 3.1 (`Robust_FSD_arxiv.tex:227`), and Appendix A.2 (`Robust_FSD_arxiv.tex:475-490`).
- **Mathematical note**:
  In Appendix A.2, the proof applies the Portmanteau theorem at $Q_n \to Q$ in the Lévy–Prokhorov metric by claiming that the degree-$j$ kernel
  $$\Phi_x(y_1, \dots, y_j) = \frac{\lambda(\mathrm{conv}(\mathrm{graph}(\{y_1, \dots, y_j\})))}{\lambda(\mathrm{conv}(\mathrm{graph}(\{y_1, \dots, y_j, x\})))}$$
  is continuous everywhere on $C([0, 1], \mathbb{R})^j$. However, at the diagonal tuple $(x, \dots, x)$ when $x$ is affine (for example $x \equiv 0$), both numerator and denominator vanish so $\Phi_x(x, \dots, x) = 0$, whereas arbitrarily close non-collinear perturbations $(y_1, \dots, y_j)$ whose convex hull has positive area and contains $\mathrm{graph}(x)$ satisfy $\Phi_x(y_1, \dots, y_j) = 1$. Consequently:
  1. **Pointwise continuity in $P$ fails at atomic distributions**: Taking $P_0 = \delta_0$ and $P_n = \delta_{y_n}$ with $y_n(t) = (n + 1)^{-1} (1 - \lvert 2t - 1 \rvert)$, we have $d_{\mathrm{LP}}(P_n, \delta_0) \le \|y_n\|_\infty = (n + 1)^{-1} \to 0$ as $n \to \infty$, while $D_J(0, \delta_0) = \bar{D}_J(0, \delta_0) = 0$ and $D_J(0, P_n) = \bar{D}_J(0, P_n) = 1$ for every $n \ge 0$ and every $J \ge 1$. When $P_0$ is **non-atomic**, the diagonal $\{(x, \dots, x)\}$ has $P_0^{\otimes j}$-measure $0$, and Portmanteau/Alexandrov convergence on the continuity set $C([0,1])^j \setminus \{(x, \dots, x)\}$ yields pointwise Lévy–Prokhorov continuity at $P_0$.
  2. **Uniform continuity in $P$ fails even on non-atomic distributions**: Even when restricted to the set of all non-atomic probability measures on $C([0, 1], \mathbb{R})$, $P \mapsto D_J(0, P)$ and $P \mapsto \bar{D}_J(0, P)$ fail uniform continuity in the Lévy–Prokhorov metric for every $J \ge 1$. For any $r > 0$, let $U \sim \mathrm{Uniform}[0, 1]$ and define the non-atomic laws $P_r = \mathrm{Law}(t \mapsto \frac{r}{2} + \frac{r}{8} U)$ and $Q_r = \mathrm{Law}(t \mapsto \frac{r}{2}(1 + U)(1 - \lvert 2t - 1 \rvert))$. Both $P_r$ and $Q_r$ assign measure $1$ to the closed ball $\overline{B}(0, r) \subseteq C([0, 1], \mathbb{R})$, whence $d_{\mathrm{LP}}(P_r, Q_r) \le 2r \to 0$ as $r \to 0^+$, yet $D_J(0, P_r) \le 1/4$ and $\bar{D}_J(0, P_r) \le 1/4$ while $D_J(0, Q_r) = \bar{D}_J(0, Q_r) = 1$.
- **Lean verification**:
  - Atomic-pointwise counterexamples: `Papers.arxiv_1910_04085.not_isContinuousAtMeasureDepth_achDepth_dirac_zero` and `Papers.arxiv_1910_04085.not_isContinuousAtMeasureDepth_avgAchDepth_dirac_zero` (`Papers/arxiv_1910_04085/ContinuityCounterexamples.lean`).
  - Non-atomic uniform-continuity counterexamples: `Papers.arxiv_1910_04085.not_isUniformlyContinuousOnMeasuresDepth_achDepth_nonatomic` and `Papers.arxiv_1910_04085.not_isUniformlyContinuousOnMeasuresDepth_avgAchDepth_nonatomic` (`Papers/arxiv_1910_04085/ContinuityCounterexamples.lean`).
  - Repaired pointwise continuity at any non-atomic $P_0$: `Papers.arxiv_1910_04085.isContinuousAtMeasureDepth_achDepth` and `Papers.arxiv_1910_04085.isContinuousAtMeasureDepth_avgAchDepth` (`Papers/arxiv_1910_04085/Properties.lean`).

---

### 3. Non-Zero Scale Guard ($a \ne 0$) in Scalar Affine Invariance

- **Source location (`arXiv:1910.04085v2`, `Robust_FSD_arxiv.tex`)**:
  Section 2.2 (`Robust_FSD_arxiv.tex:152-154`), Section 3.1, Proposition 3.1 (`Robust_FSD_arxiv.tex:227`), and Appendix A.1.1 (`Robust_FSD_arxiv.tex:419-427`, `Affine-invariance`).
- **Mathematical note**:
  Section 2.2 states scalar affine invariance for all $a, b \in \mathbb{R}$, whereas Appendix A.1.1 cancels the scaling factor in the numerator and denominator of the ACH ratio (`Robust_FSD_arxiv.tex:426`), which implicitly requires $a \ne 0$ (and $|a|$ for $a < 0$). At $a = 0$, every curve collapses to the constant curve $b$, whose planar convex hull has area $0$, forcing the transformed ACH depth to equal $0$ even when $D_J(x, P) > 0$. `IsScalarAffineInvariantDepth` makes this `a ≠ 0` hypothesis explicit, and `not_scalarAffineInvariant_at_zero` witnesses failure at $a = 0$.
- **Lean verification**:
  - `Papers.arxiv_1910_04085.IsScalarAffineInvariantDepth` (`Papers/arxiv_1910_04085/Defs.lean`), `Papers.arxiv_1910_04085.isScalarAffineInvariantDepth_achDepth` / `Papers.arxiv_1910_04085.isScalarAffineInvariantDepth_avgAchDepth` (`Papers/arxiv_1910_04085/Kernel.lean`), and `Papers.arxiv_1910_04085.not_scalarAffineInvariant_at_zero` (`Papers/arxiv_1910_04085/Counterexamples.lean`).

---

### 4. Normalization of the Time Interval $[0, T]$ to $[0, 1]$ in Lemma A.1

- **Source location (`arXiv:1910.04085v2`, `Robust_FSD_arxiv.tex`)**:
  Appendix A.6, Lemma A.1 (`Robust_FSD_arxiv.tex:576-581`: *"Let $x_1,...,x_j$, $j\in \{1,...,J \}$ be fixed curves in $\mathcal{C}([0,T])$..."*) vs. Sections 2–3 (`Robust_FSD_arxiv.tex:140-254`), which work on $\mathcal{C}([0, 1])$.
- **Mathematical note**:
  Time rescaling $t \mapsto t / T$ (implicitly $T > 0$) gives an isometric isomorphism $C([0, T], \mathbb{R}) \cong C([0, 1], \mathbb{R})$ under the supremum norm, preserving functional band Hausdorff distance on the nose and scaling planar Lebesgue areas uniformly by $T$ (which cancels in the ACH ratio $D_J$). The formalization fixes the canonical interval $[0, 1]$ (`Curve := C(Set.Icc (0 : ℝ) 1, ℝ)`) throughout Lemma A.1 (`hausdorffDist_planarBandSet_le`, `lipschitzWith_one_planarBand_append`, `hausdorffDist_bandCurveSet_le`) and all downstream modules.

## Source & Attribution

- **Title**: *The Area of the Convex Hull of Sampled Curves: a Robust Functional Statistical Depth Measure*
- **Author(s)**: Guillaume Staerman, Pavlo Mozharovskyi, Stephan Clémençon
- **Copyright**: Copyright © 2019 Guillaume Staerman, Pavlo Mozharovskyi, Stephan Clémençon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1910.04085 (`arXiv:1910.04085v2`); arXiv stat.ML (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1910_04085/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, theoretical properties, counterexamples, and strong consistency theorems of Staerman, Mozharovskyi, and Clémençon (`arXiv:1910.04085v2`, staged compiled TeX source `Robust_FSD_arxiv.tex`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero open conjectures:

1. **Functional Depth Axioms and Area of the Convex Hull (ACH) Depth (Sections 2.2 & 3, Definition 3.1 `Robust_FSD_arxiv.tex:187-197`, Eq. (2) `Robust_FSD_arxiv.tex:208-215`)**:
   - Formalization of the separable Banach space $C([0, 1], \mathbb{R})$ (`Curve`) equipped with the supremum norm, planar curve graphs $\mathrm{graph}(x) \subseteq \mathbb{R}^2$ (`curveGraph`), convex hulls of finite curve collections (`hullGraphBody`), functional and planar curve bands (`bandCurveSet`, `planarBandSet`), the degree-$J$ population ACH depth $D_J(x, P)$ (`achDepth`), the average ACH depth $\bar{D}_J(x, P)$ (`avgAchDepth`), the empirical $U$-statistic estimators $D_{J,n}(x)$ (`empAchDepth`) and $\bar{D}_{J,n}(x)$ (`avgEmpAchDepth`), and the piecewise-linear discrete-sampling estimators $D'_{J,n}(x)$ (`sampledAchDepth`) and $\bar{D}'_{J,n}(x)$ (`avgSampledAchDepth`).
   - Formalization of the seven functional depth axioms from Section 2.2 (`Robust_FSD_arxiv.tex:151-163`): non-degeneracy (`IsNonDegenerateDepth`), scalar affine invariance (`IsScalarAffineInvariantDepth`), maximality at the center of symmetry (`IsMaximalAtCenterDepth`), vanishing at infinity (`VanishesAtInfinityDepth`), monotonic decrease with respect to the deepest point (`IsDecreasingFromDeepestDepth`), continuity in $x$ (`IsContinuousInCurveDepth`), and pointwise/uniform continuity in $P$ with respect to the Lévy–Prokhorov metric (`IsContinuousAtMeasureDepth`, `IsUniformlyContinuousOnMeasuresDepth`).
2. **Theoretical Properties and Counterexamples (Proposition 3.1 `Robust_FSD_arxiv.tex:227-228`, Lemma A.1 `Robust_FSD_arxiv.tex:576-581`, Appendices A.1, A.2, A.5, A.6)**:
   - **Positive properties**: Scalar affine invariance of $D_J$ and $\bar{D}_J$ for all $J \ge 0$ (`isScalarAffineInvariantDepth_achDepth`, `isScalarAffineInvariantDepth_avgAchDepth`), vanishing at infinity for all $J \ge 1$ (`vanishesAtInfinityDepth_achDepth`, `vanishesAtInfinityDepth_avgAchDepth`), supremum-norm continuity in $x$ (`isContinuousInCurveDepth_achDepth`, `isContinuousInCurveDepth_avgAchDepth`), $1$-Lipschitz Hausdorff continuity of curve bands (`hausdorffDist_planarBandSet_le`, `lipschitzWith_one_planarBand_append`, `hausdorffDist_bandCurveSet_le`, Lemma A.1), pointwise Lévy–Prokhorov continuity in $P$ at every non-atomic distribution $P_0$ (`isContinuousAtMeasureDepth_achDepth`, `isContinuousAtMeasureDepth_avgAchDepth`), and non-degeneracy for all $J \ge 2$ (`achDepth_pos_of_two_le`, `avgAchDepth_pos_of_two_le`, `isNonDegenerateDepth_achDepth`, `isNonDegenerateDepth_avgAchDepth`).
   - **Negative properties & boundary counterexamples**: Explicit counterexamples demonstrating failure of functional shift invariance (`not_functionalShiftInvariant_achDepth_one`, `not_functionalShiftInvariant_achDepth_two`, `not_functionalShiftInvariant_avgAchDepth_two`) and failure of affine invariance at $a = 0$ (`not_scalarAffineInvariant_at_zero`), failure of maximality at the center on non-atomic symmetric distributions for all $J \ge 1$ (`not_isMaximalAtCenterDepth_achDepth`, `not_isMaximalAtCenterDepth_avgAchDepth`, and `J = 2` specializations `not_isMaximalAtCenterDepth_achDepth_two`, `not_isMaximalAtCenterDepth_avgAchDepth_two`), failure of monotonic decrease from the deepest point for all $J \ge 1$ (`not_isDecreasingFromDeepestDepth_achDepth`, `not_isDecreasingFromDeepestDepth_avgAchDepth`, and `J = 2` specializations `not_isDecreasingFromDeepestDepth_achDepth_two`, `not_isDecreasingFromDeepestDepth_avgAchDepth_two`), plus compiling counterexamples for the boundary discrepancies in Proposition 3.1 (degeneracy at $J = 1$ on non-atomic affine-curve distributions, discontinuity at Dirac masses $\delta_0$, and failure of uniform Lévy–Prokhorov continuity across non-atomic measures; see `## Formalization Notes`).
3. **Strong Consistency of Empirical and Sampled Estimators (Theorems 3.1 & 3.2 `Robust_FSD_arxiv.tex:234-239,249-254`, Appendices A.3 & A.4)**:
   - **Theorem 3.1**: Almost-sure convergence $D_{J,n}(x) \to D_J(x, P)$ and $\bar{D}_{J,n}(x) \to \bar{D}_J(x, P)$ as $n \to \infty$ for all $J \ge 1$ and arbitrary probability distributions $P$ on $C([0,1])$ (`empAchDepth_tendsto_ae`, `avgEmpAchDepth_tendsto_ae`).
   - **Theorem 3.2**: Almost-sure convergence $D'_{J,n}(x) \to D_J(x, P)$ and $\bar{D}'_{J,n}(x) \to \bar{D}_J(x, P)$ as the sampling grid mesh tends to $0$, proved in both single-grid-sequence form (`sampledAchDepth_tendsto_ae`, `avgSampledAchDepth_tendsto_ae`) and general triangular-array form $\max_{0 \le i < n} \delta_{n, i} \to 0$ (`sampledAchDepthArray_tendsto_ae`, `avgSampledAchDepthArray_tendsto_ae`).
4. **Scope Boundary**:
   - The randomized Monte Carlo incomplete $U$-statistic approximation scheme described in Section 3.2 and Algorithm 1 (which carries no theorem in the paper) and the numerical experiments and benchmark tables on synthetic datasets and the Octane, Wine, and EOG datasets in Section 4 and Appendix B are computational illustrations rather than formal mathematical theorems and are not formalized.

## Module Structure & Source Correspondence

| Module | Source Location (`Robust_FSD_arxiv.tex`) | Principal Lean Declarations (`Papers.arxiv_1910_04085.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_1910_04085/Defs.lean` | §2.2, §3 Def. 3.1 & Eq. (2), §3.2, App. A.6 | `Curve`, `curveGraph`, `hullGraphSet`, `hullGraphBody`, `bandCurveSet`, `planarBandSet`, `achKernel`, `achDepth`, `avgAchDepth`, `empAchDepth`, `avgEmpAchDepth`, `TimeGrid`, `piecewiseLinearInterp`, `sampledAchDepth`, `avgSampledAchDepth`, `IsNonDegenerateDepth`, `IsScalarAffineInvariantDepth`, `IsPointSymmetricAround`, `IsMaximalAtCenterDepth`, `VanishesAtInfinityDepth`, `IsDecreasingFromDeepestDepth`, `IsContinuousInCurveDepth`, `IsContinuousAtMeasureDepth`, `IsUniformlyContinuousOnMeasuresDepth` |
| `Papers/arxiv_1910_04085/Kernel.lean` | §3.1 Prop. 3.1, App. A.1.1, App. A.2, App. A.6 Lemma A.1 | `hausdorffDist_curveGraph_le`, `hausdorffDist_hullGraphSet_le`, `lipschitzWith_one_hullGraphBody`, `hausdorffDist_planarBandSet_le`, `lipschitzWith_one_planarBand_append`, `hausdorffDist_bandCurveSet_le`, `continuous_achKernel_curve`, `measurable_achKernel`, `volumeReal_hullGraphBody_append_pos`, `continuousAt_achKernel_of_ne`, `achKernel_affine`, `achDepth_affine`, `avgAchDepth_affine`, `isScalarAffineInvariantDepth_achDepth`, `isScalarAffineInvariantDepth_avgAchDepth` |
| `Papers/arxiv_1910_04085/Properties.lean` | §3.1 Prop. 3.1, App. A.1.2, App. A.2 | `tendsto_achDepth_atTop_norm`, `tendsto_avgAchDepth_atTop_norm`, `vanishesAtInfinityDepth_achDepth`, `vanishesAtInfinityDepth_avgAchDepth`, `continuous_achDepth_curve`, `continuous_avgAchDepth_curve`, `isContinuousInCurveDepth_achDepth`, `isContinuousInCurveDepth_avgAchDepth`, `isContinuousAtMeasureDepth_achDepth`, `isContinuousAtMeasureDepth_avgAchDepth`, `achDepth_pos_of_two_le`, `avgAchDepth_pos_of_two_le`, `isNonDegenerateDepth_achDepth`, `isNonDegenerateDepth_avgAchDepth` |
| `Papers/arxiv_1910_04085/Counterexamples.lean` | §3.1 Prop. 3.1, App. A.1.1 (`counter_example_p1.pdf`) | `volumeReal_hullGraphBody_le_integral`, `volumeReal_hullGraphBody_rect_eq`, `volumeReal_hullGraphBody_const_eq`, `volumeReal_hullGraphBody_tent_band_eq`, `achDepth_uniformFinProb_one`, `achDepth_uniformFinProb_two`, `not_functionalShiftInvariant_achDepth_one`, `not_functionalShiftInvariant_achDepth_two`, `not_functionalShiftInvariant_avgAchDepth_two`, `not_scalarAffineInvariant_at_zero` |
| `Papers/arxiv_1910_04085/CenterCounterexamples.lean` | §3.1 Prop. 3.1, App. A.5.1 (`counter_example_p2.pdf`) | `not_isMaximalAtCenterDepth_achDepth`, `not_isMaximalAtCenterDepth_avgAchDepth`, `not_isMaximalAtCenterDepth_achDepth_two`, `not_isMaximalAtCenterDepth_avgAchDepth_two` |
| `Papers/arxiv_1910_04085/ContinuityCounterexamples.lean` | §2.2, §3.1 Prop. 3.1, App. A.5.2 (`counter_example_p3.pdf`) | `not_isDecreasingFromDeepestDepth_achDepth`, `not_isDecreasingFromDeepestDepth_avgAchDepth`, `not_isDecreasingFromDeepestDepth_achDepth_two`, `not_isDecreasingFromDeepestDepth_avgAchDepth_two`, `not_isNonDegenerateDepth_achDepth_one`, `not_isNonDegenerateDepth_avgAchDepth_one`, `not_isContinuousAtMeasureDepth_achDepth_dirac_zero`, `not_isContinuousAtMeasureDepth_avgAchDepth_dirac_zero`, `not_isUniformlyContinuousOnMeasuresDepth_achDepth_nonatomic`, `not_isUniformlyContinuousOnMeasuresDepth_avgAchDepth_nonatomic` |
| `Papers/arxiv_1910_04085/PiecewiseLinear.lean` | §3.2, App. A.4 | `dist_piecewiseLinearInterp_le`, `tendsto_piecewiseLinearInterp`, `exists_forall_mem_dist_piecewiseLinearInterp_lt`, `exists_mesh_lt_dist_piecewiseLinearInterp_lt`, `piecewiseLinearInterp_eq_self_of_volumeReal_hull_eq_zero`, `uniformTimeGrid`, `uniformTimeGrid_mesh`, `tendsto_uniformTimeGrid_mesh` |
| `Papers/arxiv_1910_04085/Consistency.lean` | §3.1 Thm. 3.1, §3.2 Thm. 3.2, App. A.3, App. A.4 | `empAchDepth_tendsto_ae`, `avgEmpAchDepth_tendsto_ae`, `sampledAchDepth_tendsto_ae`, `avgSampledAchDepth_tendsto_ae`, `sampledAchDepthArray_tendsto_ae`, `avgSampledAchDepthArray_tendsto_ae` |
