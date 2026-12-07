# Path Weights in Concentration Graphs (`arXiv:1907.05781v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Path Weights in Concentration Graphs* by Alberto Roverato and Robert Castelo (`arXiv:1907.05781v2`, *Biometrika* 107(3):705–722, 2020, DOI `10.1093/biomet/asaa010`).

## Formalization Notes

The notes below record four minor statement discrepancies identified while formalizing Alberto Roverato and Robert Castelo, *Path Weights in Concentration Graphs* (`arXiv:1907.05781v2`, *Biometrika* 107(3):705–722, 2020; final arXiv manuscript dated April 28, 2020), together with compiling counterexamples on genuine positive-definite covariance matrices and the sharpened Lean statements. All declarations live in namespace `Papers.arxiv_1907_05781`.

---

### 1. Section 4: Signed Subset Monotonicity of Inflated Correlations

- **Source location**: Section 4 (paragraph following Lemma 4.1, `arXiv:1907.05781v2`).
- **Note**: The text states that $\varrho^V_{uv} \geq \varrho^A_{uv}$ for every $u, v \in A \subseteq V$, arguing from $\mathrm{IF}_v^{V \setminus \{v\}} \geq \mathrm{IF}_v^{A \setminus \{v\}}$. Because $\varrho^A_{uv} = \rho_{uv} \sqrt{\mathrm{IF}_u^{A \setminus \{u\}} \mathrm{IF}_v^{A \setminus \{v\}}}$, scaling by a larger nonnegative factor increases $|\varrho_{uv}|$ and increases $\varrho_{uv}$ when $\sigma_{uv} \geq 0$, but reverses the inequality when $\sigma_{uv} < 0$ (so $\rho_{uv} < 0$).
- **Counterexample (`InflationFactor.lean`)**: `exists_posDef_inflatedCorrMatrix_lt` constructs the positive-definite $3 \times 3$ covariance matrix $S = 4 I_3 - J_3$ (`diag = 3`, off-diagonals `-1`) with $A = \{0, 1\}$, where $\varrho^V_{01} = -1/2 < -3/8 = \varrho^A_{01}$.
- **Amended statements**:
  - `abs_inflatedCorrMatrix_mono`: $|\varrho^A_{uv}| \leq |\varrho^V_{uv}|$ unconditionally for all $u, v \in A \subseteq V$.
  - `inflatedCorrMatrix_mono_of_nonneg`: $\varrho^A_{uv} \leq \varrho^V_{uv}$ whenever $0 \leq S_{uv}$.

---

### 2. Section 6.1: Typographical Index in the Covariance–Inflated Correlation Scaling Link

- **Source location**: Section 6.1 (displayed scaling equation following Theorem 6.3, `arXiv:1907.05781v2`).
- **Note**: For a path $\pi$ between $x$ and $y$, the text prints
  $$\omega(\pi, \Sigma) = \sqrt{\sigma_{xx \cdot V \setminus \{x\}} \, \sigma_{xx \cdot V \setminus \{x\}}} \times \omega(\pi, \Omega^V),$$
  repeating the index $x$ in both factors under the square root instead of writing $\sigma_{xx \cdot V \setminus \{x\}} \, \sigma_{yy \cdot V \setminus \{y\}}$ (since $\omega(\pi, \Sigma) = (\kappa_{xx}\kappa_{yy})^{-1/2} \omega(\pi, \Omega^V)$ with $\kappa_{vv} = 1/\sigma_{vv \cdot V \setminus \{v\}}$).
- **Counterexample (`GeneralizedWeights.lean`)**: `exists_posDef_pathWeight_ne_sqrt_self_partialCov_mul` takes the positive-definite covariance matrix $S = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$ ($S^{-1} = \begin{pmatrix} 2 & -1 \\ -1 & 1 \end{pmatrix}$) on $\mathrm{Fin}\,2$ with the complete concentration graph and the single-edge path $p$ from $0$ to $1$. Here $\sigma_{00 \cdot \{1\}} = 1/2$, $\sigma_{11 \cdot \{0\}} = 1$, and $\omega(p, S) = 1$, whereas $\sqrt{\sigma_{00 \cdot \{1\}} \sigma_{00 \cdot \{1\}}} \, \omega(p, \Omega^V) = \sqrt{2}/2 \neq 1$.
- **Amended statement (`GeneralizedWeights.lean`)**: `pathWeight_eq_sqrt_partialCov_mul_pathWeight_inflatedCorrMatrix` proves
  $$\omega(p, S) = \sqrt{\sigma_{xx \cdot \{x\}^c} \, \sigma_{yy \cdot \{y\}^c}} \, \omega(p, \Omega^V).$$

---

### 3. Section 6.3: Sign of $d_{xx} d_{yy}$ in Proposition 6.4

- **Source location**: Section 6.3 (Proposition 6.4 and its proof, `arXiv:1907.05781v2`).
- **Note**: Proposition 6.4 assumes $\Gamma = \Delta \Sigma \Delta$ with diagonal entries $\delta_{vv} \neq 0$ for all $v \in V$ (explicitly allowing negative signs). While the bound $|\omega(\pi, \Gamma)| \leq |\Omega^V| \sqrt{\delta_{xx}^2 \sigma_{xx \cdot V \setminus \{x\}} \, \delta_{yy}^2 \sigma_{yy \cdot V \setminus \{y\}}}$ holds unconditionally, the proof rewrites $\delta_{xx} \delta_{yy}$ as $\sqrt{\delta_{xx}^2 \delta_{yy}^2} = |\delta_{xx} \delta_{yy}|$, omitting $\mathrm{sgn}(\delta_{xx}\delta_{yy})$. When $\delta_{xx} \delta_{yy} < 0$, the ratio equals $-\phi(\pi, R)$ rather than $\phi(\pi, R)$.
- **Counterexample (`NormalizedWeights.lean`)**: `exists_posDef_normalizedWeight_ratio_ne_of_opposite_sign` takes $S = \begin{pmatrix} 1 & 1/2 \\ 1/2 & 1 \end{pmatrix}$ and $d = (-1, 1)$ on $\mathrm{Fin}\,2$, yielding LHS $= -1/2 \neq 1/2 = \phi(p, R)$.
- **Amended statements**:
  - `pathWeight_diagonal_div_eq_normalizedPathWeight`: equality with $\phi(p, R)$ under $0 < d_x d_y$.
  - `pathWeight_diagonal_div_eq_sign_mul_normalizedPathWeight`: unconditional identity with factor $\mathrm{sgn}(d_x d_y) \in \{1, -1\}$.
  - `abs_pathWeight_diagonal_le`: unconditional magnitude bound (Eq. (27)).

---

### 4. Section 6.3: Strict Non-Attainment of $\phi(\pi, R) = \pm 1$ on Nontrivial Paths under Positive Definiteness

- **Source location**: Section 6.3 (remark following Proposition 6.4, `arXiv:1907.05781v2`).
- **Note**: The remark following Proposition 6.4 states that the bounds $\pm 1$ for $\phi(\pi, R)$ are attained when $|(I - R)_{\bar{P}\bar{P}}| = 1$ and $\rho_{uv \cdot V \setminus \{u,v\}} = \pm 1$ along every edge $\{u, v\} \in \mathcal{E}(\pi)$. Under the paper's standing hypothesis that $\Sigma$ (and hence $I - R$) is positive definite, every $2 \times 2$ principal minor of $I - R$ is strictly positive, forcing $|\rho_{uv \cdot V \setminus \{u,v\}}| < 1$ strictly on every edge. Consequently $|\phi(\pi, R)| < 1$ strictly for every nontrivial path ($x \neq y$); the endpoints $\pm 1$ are sharp supremum/infimum limits as $|\rho| \to 1^-$ rather than attained maxima/minima on positive-definite matrices.
- **Formal verification (`NormalizedWeights.lean`)**:
  - `abs_partialCorrMatrix_lt_one`: $|R_{uv}| < 1$ strictly for all $u \neq v$ when $S$ is positive definite.
  - `abs_normalizedPathWeight_lt_one_of_ne`: $|\phi(p, R)| < 1$ strictly for every positive-definite matrix $S$ and every path $p$ with $x \neq y$, giving a counterexample to attainment of $\pm 1$.
  - `exists_posDef_normalizedPathWeight_gt` and `exists_posDef_normalizedPathWeight_lt`: asymptotic sharpness ($1 - \varepsilon < \phi(p, R)$ and $\phi(p, R) < -1 + \varepsilon$ for every $\varepsilon > 0$).

## Source & Attribution

- **Title**: Path Weights in Concentration Graphs
- **Authors**: Alberto Roverato, Robert Castelo
- **Copyright**: Copyright © 2019–2020 Alberto Roverato and Robert Castelo (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/1907.05781](https://arxiv.org/abs/1907.05781) (`arXiv:1907.05781v2`; *Biometrika* 107(3):705–722, 2020, DOI `10.1093/biomet/asaa010`; final manuscript dated April 28, 2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is, without warranties or representations of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1907_05781/*.lean`) and `README.md` constitute an AI-generated adaptation translating the mathematical definitions, statements, and proofs of the source paper into Lean 4. Statements have been verified mechanically, and four minor discrepancies in the source preprint are documented with counterexamples and repaired statements in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All definitions, theorems, lemmas, propositions, corollaries, and structural remarks in Sections 2–7 are formalized on genuine `Mathlib` and `TauCeti` carriers (`Matrix`, `Matrix.PosDef`, `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.Path`, `Matrix.IsHermitian.eigenvalues`).
- **Empirical data scope (Section 7)**: Section 7 illustrates path-weight betweenness on two empirical dietary-intake networks (Tables 1–2 and Figure 1, drawn from Iqbal et al. 2016 without underlying sample covariance matrices in the preprint). Those empirical data tables are outside the scope of the Lean formalization; all mathematical definitions and invariants of Section 7 (`pairPathBetweenness`, `vertexBetweenness`, `normalizedBetweenness`, diagonal scale invariance, signed-MTP₂ proportion identities, and single-path relative shares) are proved in general and jointly verified on a concrete four-vertex non-tree signed-MTP₂ concentration graph (`sampleCycleGraph`, `sampleCyclePrecision`, `sampleCycleCov`).
- **Source discrepancies**: Four minor statement discrepancies discovered during formalization are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Overview

All public declarations below live in namespace `Papers.arxiv_1907_05781`.

| Module | Topic | Main Declarations |
|:--- |:--- |:--- |
| `Defs` | Submatrices, partial covariances, graph paths, scaled matrices, inflation factors | `principalSubmatrix`, `partialCov`, `IsAdaptedTo`, `pathInduceEquiv`, `isChordless_iff_unique_in_vertexFinset`, `corrMatrix`, `partialCorrMatrix`, `inflatedCorrMatrix`, `inflationFactor` |
| `JonesWest` | Jones–West algebraic path decomposition | `edgeProd`, `adjugate_eq_sum_path_top`, `adjugate_eq_sum_path`, `inv_eq_sum_path` |
| `PathWeights` | Covariance path weights, conditioning factorization, MTP₂ / signed MTP₂ | `pathWeight`, `cov_eq_sum_pathWeight`, `partialCovEntry_compl_eq_sum_pathWeight`, `pathWeight_eq_partialCov_mul_inflationFactor`, `pathWeight_diagonal_mul_mul_diagonal`, `signed_mtp2_pathWeight_same_sign` |
| `InflationFactor` | Inflation factor identities, Hadamard bounds, `Ω^V` entries and monotonicity | `inflationFactor_eq_det_div_det_partialCov_left`, `det_le_prod_diag`, `inflationFactor_mono_right`, `inflationFactor_eq_one_iff_block_zero`, `inflatedCorrMatrix_apply_eq`, `inflatedCorrMatrix_partialCov_eq`, `abs_inflatedCorrMatrix_mono`, `exists_posDef_inflatedCorrMatrix_lt` |
| `GeneralizedWeights` | Correlation & inflated correlation weights, trees, single-edge weights | `pathWeight_corrMatrix_eq_partialCov_mul`, `corrMatrix_eq_edgeProd_of_isTree`, `partialCorrEntry_compl_eq_edgeProd_of_isChordless`, `pathWeight_inflatedCorrMatrix_eq`, `pathWeight_inflatedCorrMatrix_eq_partialCov_mul`, `pathWeight_inflatedCorrMatrix_single_edge`, `exists_posDef_networked_partialCorr_ne_pathWeight_corrMatrix` |
| `NormalizedWeights` | Normalized weights, bounds, sharpness, variation independence | `normalizedPathWeight`, `abs_normalizedPathWeight_le_one`, `abs_normalizedPathWeight_lt_one_of_ne`, `pathWeight_diagonal_div_eq_sign_mul_normalizedPathWeight`, `inflatedCorrMatrix_det_bounds`, `exists_posDef_normalizedPathWeight_gt`, `exists_posDef_one_sub_partialCorrMatrix_principalSubmatrix_eq` |
| `Betweenness` | Betweenness centrality, `k`-partition bounds, Neumann series, concrete witness | `pairPathBetweenness`, `vertexBetweenness`, `normalizedBetweenness`, `vertexBetweenness_eq_sum_sym2`, `pairPathBetweenness_eq_div_of_signed_mtp2`, `det_le_prod_principalSubmatrix_of_partition`, `hasSum_pow_partialCorrMatrix_inflatedCorrMatrix`, `exists_posDef_corrMatrix_partialCov_ne_partialCov_corrMatrix`, `sampleCycleCov_betweenness_order` |

## Source-to-Lean Correspondence

| Paper Reference | Description | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Sec. 2.1 | Induced subgraph paths & chordless characterization | `pathInduceEquiv`, `isChordless_iff_unique_in_vertexFinset` | `Defs` |
| Sec. 2.1 | Block inversion `S_{AA·Aᶜ} = ((S⁻¹)_{AA})⁻¹` | `partialCov_compl_eq_inv_principalSubmatrix`, `inv_principalSubmatrix_eq_partialCov_compl` | `Defs` |
| Thm. 2.1, Eqs. (1)–(2) | Jones–West path decomposition of `Σ` | `inv_eq_sum_path`, `cov_eq_sum_pathWeight` | `JonesWest`, `PathWeights` |
| Eq. (3) | Generalized inflation factor `IF_A^B` | `inflationFactor`, `inflationFactorCompl`, `one_le_inflationFactor` | `Defs` |
| Lem. 3.1, Eqs. (4)–(6) | Alternative determinant ratios for `IF_A^B` | `inflationFactor_eq_det_div_det_partialCov_left`, `inflationFactor_eq_det_union_div_mul_det_partialCov`, `inflationFactorCompl_eq_det_inv` | `InflationFactor` |
| Eqs. (7)–(8), Sec. 3 | Global collinearity, Hadamard, `k`-partition bounds | `prod_diag_div_det_eq_inv_det_corrMatrix`, `det_le_prod_principalSubmatrix_of_partition`, `prod_partialCov_le_det_of_partition`, `one_le_prod_diag_div_det` | `InflationFactor`, `Betweenness` |
| Eq. (9), Sec. 4 | Scaled `I - R` and `Ω^V = (I - R)⁻¹` | `one_sub_partialCorrMatrix_eq`, `partialCorrMatrix_apply_eq_partialCorrEntry`, `inflatedCorrMatrix_eq` | `Defs` |
| Lem. 4.1, Eqs. (10)–(11) | Entries and determinant of `Ω^V` | `inflatedCorrMatrix_diag`, `inflatedCorrMatrix_apply_eq`, `inflatedCorrMatrix_pair_apply`, `det_inflatedCorrMatrix`, `det_inflatedCorrMatrix_eq_one_iff` | `InflationFactor` |
| Sec. 4 | Subset monotonicity, Neumann series `Ω^V = ∑ R^k`, `Ω_{[A\|Aᶜ]} ≠ Ω_{AA·Aᶜ}` | `abs_inflatedCorrMatrix_mono`, `inflatedCorrMatrix_mono_of_nonneg`, `exists_posDef_inflatedCorrMatrix_lt`, `hasSum_pow_partialCorrMatrix_inflatedCorrMatrix`, `inflatedCorrMatrix_partialCov_eq`, `exists_posDef_corrMatrix_partialCov_ne_partialCov_corrMatrix` | `InflationFactor`, `Betweenness` |
| Cor. 5.1, Eq. (12) | Partial covariance path decomposition | `partialCovEntry_compl_eq_sum_pathWeight`, `partialCovEntry_compl_eq_sum_pathWeight_induce` | `PathWeights` |
| Thm. 5.2, Eqs. (13)–(14) | Path-weight factorization, sign, magnitude, chain monotonicity | `pathWeight_eq_partialCov_mul_inflationFactor`, `sign_pathWeight_eq_sign_partialCov`, `abs_pathWeight_ge_abs_partialCov`, `abs_pathWeight_eq_abs_partialCov_iff`, `abs_pathWeight_partialCov_le_of_subset` | `PathWeights` |
| Eqs. (15)–(16), Sec. 5 | Chordless, unique-path, and MTP₂ / signed-MTP₂ properties | `pathWeight_eq_partialCovEntry_mul_inflationFactorCompl_of_isChordless`, `cov_eq_partialCovEntry_mul_inflationFactorCompl_of_unique_path`, `pathWeight_nonneg_of_inv_nonpos`, `signed_mtp2_pathWeight_same_sign` | `PathWeights` |
| Lem. 6.1 | Congruence scaling `ω(p, Δ S Δ) = Δ_{xx} Δ_{yy} ω(p, S)` | `pathWeight_diagonal_mul_mul_diagonal` | `PathWeights` |
| Prop. 6.2, Eqs. (17)–(20) | Correlation path weights, tree & chordless edge products | `pathWeight_corrMatrix_eq_partialCov_mul`, `pathWeight_corrMatrix_eq_partialCorrEntry_mul_of_isChordless`, `corrMatrix_eq_partialCorrEntry_mul_of_unique_path`, `corrMatrix_eq_edgeProd_of_isTree`, `partialCorrEntry_compl_eq_edgeProd_of_isChordless` | `GeneralizedWeights` |
| Thm. 6.3, Eqs. (21)–(25) | Inflated correlation path weights & scaling link | `pathWeight_inflatedCorrMatrix_eq`, `pathWeight_inflatedCorrMatrix_eq_partialCov_mul`, `pathWeight_inflatedCorrMatrix_eq_entry_mul_of_isChordless`, `inflatedCorrMatrix_eq_partialCov_mul_of_unique_path`, `pathWeight_eq_sqrt_partialCov_mul_pathWeight_inflatedCorrMatrix` | `GeneralizedWeights` |
| Sec. 6.2, Eq. (26) | Single-edge weights & separation from networked partial correlations | `pathWeight_single_edge`, `pathWeight_inflatedCorrMatrix_single_edge`, `exists_posDef_networked_partialCorr_ne_pathWeight_corrMatrix` | `GeneralizedWeights` |
| Prop. 6.4, Eq. (27) | Normalized weight `φ(p, R)` and `±\|Ω^V\| √(...)` bounds | `normalizedPathWeight`, `pathWeight_diagonal_div_eq_sign_mul_normalizedPathWeight`, `abs_pathWeight_diagonal_le`, `exists_posDef_normalizedWeight_ratio_ne_of_opposite_sign` | `NormalizedWeights` |
| Cor. 6.5, Sec. 6.3 | Inflated bounds, strict `< 1`, asymptotic sharpness, variation independence | `pathWeight_inflatedCorrMatrix_div_det_eq_normalizedPathWeight`, `inflatedCorrMatrix_det_bounds`, `abs_normalizedPathWeight_lt_one_of_ne`, `exists_posDef_normalizedPathWeight_gt`, `exists_posDef_one_sub_partialCorrMatrix_principalSubmatrix_eq` | `NormalizedWeights` |
| Sec. 7, Eq. (28) | Path-weight betweenness centrality, invariance, signed-MTP₂, witness | `pairPathBetweenness`, `vertexBetweenness`, `normalizedBetweenness`, `vertexBetweenness_eq_sum_sym2`, `normalizedBetweenness_diagonal_mul_mul_diagonal`, `pathWeight_div_cov_diagonal_mul_mul_diagonal`, `pairPathBetweenness_eq_div_of_signed_mtp2`, `sampleCycleCov_betweenness_order` | `Betweenness` |
