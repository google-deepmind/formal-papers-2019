# A Laplacian on the Full Shift Space (`arXiv:1907.09139v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Shrihari Sridharan and Sharvari Neetin Tikekar, *A Laplacian on the Full Shift Space* (`arXiv:1907.09139v5`, submitted 2019-07-22, updated 2021-05-25).

## Formalization Notes

The notes below record verified mathematical discrepancies found while formalizing the compiled source `main.tex` (`arXiv:1907.09139v5`, updated 2021-05-25).

### 1. Effective resistance lower bound in Section 5 (`main.tex`, Section 5)

- **Source location**: `main.tex`, Section 5, in the proof that $V_*$ is unbounded with respect to the effective resistance metric $R$.
- **Statement in source**: For $m \ge 1$ and alternating non-related points $a, b \in V_m \setminus V_{m-1}$ with $a_i \ne a_{i+1}$, $b_i \ne b_{i+1}$, and $a_i \ne b_i$ for $1 \le i \le m$, the source chooses $\delta_1, \delta_2 > 0$ satisfying
  $$\delta_1^2 + \delta_2^2 < \frac{6(m^2 - m - 1)}{(m^4 + m)(N - 1)^2(2N^2 - N)}$$
  and constructs $u \in \ell(V_m)$ with $u(a) = 1$, $u(b) = 0$ whose harmonic extension $h(u)$ is claimed to satisfy $\mathcal{E}(h(u)) < \frac{1}{m + 1}$ and hence $R(a, b) > m + 1$.
- **Note**:
  1. When $m = 1$, $m^2 - m - 1 = -1 < 0$, so the upper bound on $\delta_1^2 + \delta_2^2$ is strictly negative and cannot be satisfied by any $\delta_1, \delta_2 > 0$.
  2. More fundamentally, the exact variational minimum of $\mathcal{E}(v)$ over all $v \in \mathrm{dom}\,\mathcal{E}$ with $v(a) = 1$ and $v(b) = 0$ is $\frac{N}{4m + 2}$, so the exact effective resistance is
     $$R(a, b) = \frac{4m + 2}{N}.$$
     Therefore, for every $N \ge 4$ and every $m \ge 1$, $R(a, b) \le \frac{4m + 2}{4} = m + \frac{1}{2} < m + 1$ (and for $N = 3, m = 1$, $R(a, b) = 2 = m + 1$), so no function $v \in \mathrm{dom}\,\mathcal{E}$ with $v(a) = 1, v(b) = 0$ can satisfy $\mathcal{E}(v) < \frac{1}{m + 1}$.
- **Verified Lean counterexample**:
  - `effResMetric_altZero_altOne_le_succ` in [`Laplacian.lean`](Papers/arxiv_1907_09139/Laplacian.lean) proves `effResMetric N (altZero _ m) (altOne _ m) < ENNReal.ofReal (m + 1)` for all `N ≥ 4` and `m ≥ 1`.
  - `section5_resistance_counterexample_N4_m1` in [`DirichletProblem.lean`](Papers/arxiv_1907_09139/DirichletProblem.lean) exhibits the concrete case `N = 4, m = 1` where all Section 5 hypotheses on `a, b` hold, `effResMetric 4 a b = 3/2 < 2`, and the claimed `δ₁² + δ₂²` upper bound is negative.
- **Amended conclusion**: `effResMetric_altZero_altOne` and `exists_effResMetric_gt_VStar` in [`HarmonicEnergy.lean`](Papers/arxiv_1907_09139/HarmonicEnergy.lean) prove that $R(a, b) = \frac{4m + 2}{N}$ and that $V_*$ is nevertheless unbounded with respect to $R$ for every $N \ge 2$.

### 2. Uniform pointwise bound in the proof of Theorem 8.2(1) (`main.tex`, Section 8)

- **Source location**: `main.tex`, Section 8, proof of Theorem 8.2(1).
- **Statement in source**: For any $f \in L^1(\Sigma_N^+)$, any $x \in \Sigma_N^+$, and fixed $M \in \mathbb{N}$, the proof splits $\Sigma_N^+ \setminus \{x\}$ into $\Sigma_N^+ \setminus [x_1 \cdots x_M]$ and $C_i := \bigcup_{y_{M+i} \ne x_{M+i}} [x_1 \cdots x_{M+i-1} y_{M+i}]$ ($i \ge 1$) and writes
  $$\int_{[x_1 \cdots x_M] \setminus \{x\}} |g(x, y) f(y)|\,d\mu(y) \le \|f\|_{L^1} \left[ \sum_{i \ge 1} \int_{C_i} \frac{2(M + i) - 3}{N}\,d\mu(y) \right] = \frac{\|f\|_{L^1}(N - 1)}{N} \sum_{i \ge 1} \frac{2(M + i) - 3}{N^{M + i}},$$
  concluding a uniform pointwise bound on $|G_\mu f(x)|$ for all $x \in \Sigma_N^+$ and $f \in L^1(\Sigma_N^+)$.
- **Note**: Pulling $\|f\|_{L^1}$ outside the integral over $C_i$ while keeping $d\mu(y)$ is invalid: $\int_{C_i} |f(y)|\,d\mu(y)$ can be as large as $\|f\|_{L^1}$ without an extra factor of $\mu(C_i)$. Because $g(x, y)$ grows linearly in $\rho(x, y)$ when $x$ has infinitely many consecutive symbol changes, $(G_\mu f)(x)$ is not uniformly bounded in terms of $\|f\|_{L^1}$ for general $f \in L^1(\Sigma_N^+)$.
- **Verified Lean counterexample**: `section8_pointwise_bound_counterexample` in [`DirichletProblem.lean`](Papers/arxiv_1907_09139/DirichletProblem.lean) takes $N = 2$, $x = (0, 1, 0, 1, \dots)$, and $f = 2^{11} \mathbf{1}_C$ on a cylinder $C$ of length $11$ disagreeing with $x$ at 0-indexed coordinate $10$ (the $11$th symbol); then $f \in L^1(\mu)$ with $\|f\|_{L^1} = 1$, yet $(G_\mu f)(x) \ge 9 > 9/8$, exceeding the bound $\frac{2M - 3}{N} + \frac{N - 1}{N}\sum_{i \ge 1} \frac{2(M+i)-3}{N^{M+i}} = \frac{9}{8}$ at $M = 2$.
- **Amended proof of Theorem 8.2(1)**: Theorem 8.2(1) itself ($G_\mu f \in L^1(\Sigma_N^+)$ for $f \in L^1(\Sigma_N^+)$) holds as stated. [`GreensFunction.lean`](Papers/arxiv_1907_09139/GreensFunction.lean) proves it via Tonelli's theorem (`integrable_greensOp`) using the uniform $L^1$-norm bound $\int_{\Sigma_N^+} g(x, y)\,d\mu(x) \le \frac{2}{N(N - 1)}$ (`lintegral_greensFn_le`, `integral_greensFnReal_le`).

## Source & Attribution

- **Title**: *A Laplacian on the Full Shift Space*
- **Author(s)**: Shrihari Sridharan, Sharvari Neetin Tikekar
- **Copyright**: Copyright © 2019 Shrihari Sridharan, Sharvari Neetin Tikekar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.09139 (`arXiv:1907.09139v5`, submitted 2019-07-22, updated 2021-05-25); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, and corollaries in Sections 1–9 of `main.tex` (including Theorem 1.1 and Theorem 9.3) are formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two discrepancies in intermediate inequalities in the source preprint (in Section 5 and the proof of Theorem 8.2(1) in Section 8) are documented with verified Lean counterexamples and repaired proofs in `## Formalization Notes`. In Section 6, the inclusion `D_μ ⊆ dom E` (Theorem 6.3) holds as stated and is proved directly via `X_m⁻¹ = -G_m` (`domLaplacian_subset_domEnergy`) rather than via the continuity modulus step in the source sketch.

## Module Structure

- [`ShiftSpace.lean`](Papers/arxiv_1907_09139/ShiftSpace.lean) (Sections 1–2): `ShiftSpace N`, ultrametric `shiftDist`, `bernoulliMeasure N`, `VSet N m`, `VNew N m`, `VStar N`, `mRel`, `delNbhd`, `newDelNbhd`, `mParent`, and vertex chains.
- [`DifferenceOperator.lean`](Papers/arxiv_1907_09139/DifferenceOperator.lean) (Section 3): `diffOp N m`, `HMat N m`, `HMatOnVSet N m`, `isDiscreteLaplacian_HMatOnVSet`, `(TMat, JMat, XMat, GMat)`, `XMat_mul_neg_GMat`, `schur_complement_TMat`, `diffOp_eq_zero_iff_const`, and `finrank_range_diffOp`.
- [`HarmonicEnergy.lean`](Papers/arxiv_1907_09139/HarmonicEnergy.lean) (Sections 4–5): `harmExtStep`, `harmExtLevel`, `harmExtInf`, `energyForm`, `energy`, `energy_unitCutoff_le`, `dirichletEnergy`, `domEnergy`, `effResMetric`, `effResMetric_altZero_altOne`, and `exists_effResMetric_gt_VStar`.
- [`GreensFunction.lean`](Papers/arxiv_1907_09139/GreensFunction.lean) (Sections 7–8): `chiCyl`, `greensTerm`, `greensFn`, `greensFnReal`, `greensOp`, `integrable_greensOp`, `continuous_greensOp`, and `greensOp_eq_zero_of_mem_VSet_zero`.
- [`Laplacian.lean`](Papers/arxiv_1907_09139/Laplacian.lean) (Sections 4–6): `energyFormBilin`, `energyFormBilin_restrict`, `isKigamiFiniteDirichletForm_energyFormBilin`, `eq_harmExtStep_of_energy_eq`, `dirichletEnergy_eq_zero_iff_const`, `energyMinimizerExt`, `HasLaplacian`, `domLaplacian`, `laplacian`, `tendsto_diffOp_of_hasLaplacian`, `tendstoUniformly_energyMinimizerExt`, and `domLaplacian_subset_domEnergy`.
- [`DirichletProblem.lean`](Papers/arxiv_1907_09139/DirichletProblem.lean) (Section 9 & Theorem 1.1): `diffOp_greensOp_eq_neg_integral`, `hasLaplacian_greensOp_neg`, `dirichletSolution`, `dirichlet_bvp_existence`, `dirichlet_bvp_solution_iff`, non-vacuity witnesses, and formalization notes counterexamples.

## Source Correspondence

| Source Item | Statement Summary | Module | Lean Declaration | Binders / Assumptions | Verification | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Theorem 1.1 / Theorem 9.3 | Existence & uniqueness modulo boundary-vanishing harmonic functions for `Δ u = f, u\|_{V₀} = ζ` | `DirichletProblem.lean` | `dirichlet_bvp_existence`, `dirichlet_bvp_solution_iff` | `2 ≤ N`, `Continuous f`, `ζ : ShiftSpace N → ℝ` | Proved (`0` sorry) | `dirichletSolution N ζ f = harmExtInf ζ - greensOp N f` |
| Section 2 setup | Compact totally disconnected perfect metric space `(Σ_N^+, d)`, `N`-to-1 shift `σ`, contractions `σ_w`, Bernoulli measure `μ`, `V_m`, `V_*`, `~_m`, `U_{p,m}` | `ShiftSpace.lean` | `shiftMetricSpace`, `perfectSpace_shiftSpace`, `bernoulliMeasure_cylinder`, `dense_VStar`, `card_delNbhd`, `card_newDelNbhd` | `2 ≤ N` where required (perfection, null `V_*`, `newDelNbhd`) | Proved (`0` sorry) | Uses 0-indexed coordinates `0, 1, …` (`m` corresponds to prefix length `m + 1`) |
| Section 3 / Schur complement | `X_m⁻¹ = -G_m` and `T_{m+1} = H_m - J_{m+1}^T G_{m+1} J_{m+1}` | `DifferenceOperator.lean` | `XMat_mul_neg_GMat`, `schur_complement_TMat` | `2 ≤ N`, `m : ℕ` | Proved (`0` sorry) | Also Lemma 7.1 (`X_m⁻¹ = -G_m`) |
| Lemma 3.2 | `H_m` symmetric, zero row sum, off-diagonal `{0, 1}`, non-positive definite, discrete Laplacian, rank `N^(m+1) - 1`, `ker = const` | `DifferenceOperator.lean` | `HMat_symm`, `sum_HMat_row`, `HMat_offDiag_zero_or_one`, `sum_mul_diffOp_nonpos`, `isDiscreteLaplacian_HMatOnVSet`, `diffOp_eq_zero_iff_const`, `finrank_range_diffOp` | `1 ≤ N` for rank (`N, m : ℕ` for `isDiscreteLaplacian_HMatOnVSet`) | Proved (`0` sorry) | `HMatOnVSet N m` satisfies `Analysis.IsDiscreteLaplacian` |
| Proposition 4.1 & Corollary 4.2 | Symmetric bilinear energy representation `E_{H_m}(u, v)` and `E_{H_m}(u)` | `HarmonicEnergy.lean` | `energyForm_eq_sum`, `energyForm_symm`, `energy_eq_sum` | `N m : ℕ` | Proved (`0` sorry) | Exact match |
| Theorem 4.3 | `E_{H_m}` is a Dirichlet form on `V_m` | `HarmonicEnergy.lean`, `Laplacian.lean` | `energyFormBilin`, `isKigamiFiniteDirichletForm_energyFormBilin`, `energyFormBilin_restrict`, `energy_unitCutoff_le` | `N m : ℕ` | Proved (`0` sorry) | Instantiates `Analysis.IsKigamiFiniteDirichletForm` for all `N, m` |
| Theorem 4.4 | Unique energy-preserving extension from `V_m` to `V_{m+1}` | `HarmonicEnergy.lean`, `Laplacian.lean` | `energy_harmExtStep_eq`, `energy_harmExtStep_le`, `eq_harmExtStep_of_energy_eq` | `N m : ℕ` | Proved (`0` sorry) | Uniqueness also for harmonic extensions (`eq_harmExtStep_of_diffOp_eq_zero`) |
| Section 5 | Limiting energy `E`, `dom E`, `E(u) = 0 ↔ const` on `C(Σ_N^+)`, energy minimizers, resistance `R`, unboundedness of `V_*` | `HarmonicEnergy.lean`, `Laplacian.lean` | `dirichletEnergy`, `domEnergy`, `dirichletEnergy_eq_zero_iff_const`, `effResMetric_altZero_altOne`, `exists_effResMetric_gt_VStar` | `1 ≤ N` and `Continuous u` for zero-kernel; `2 ≤ N` for unboundedness | Proved (`0` sorry) | Exact value `R(a,b) = (4m+2)/N`; see `## Formalization Notes` for `R(a,b) > m+1` |
| Definition 6.1 & Theorem 6.2 | Laplacian `Δ_μ`, domain `D_μ`, and pointwise formula `Δ u(x) = lim_{m→∞} N^(m+1) H_m u(p^m)` | `Laplacian.lean` | `HasLaplacian`, `domLaplacian`, `laplacian`, `tendsto_diffOp_of_hasLaplacian`, `exists_seq_tendsto_diffOp_of_hasLaplacian`, `hasLaplacian_unique` | `2 ≤ N`, `HasLaplacian N u f` | Proved (`0` sorry) | Uses `approxNewSeq hN x` |
| Theorem 6.3 & Lemma 6.4 | Uniform harmonic approximation and dense inclusions `D_μ ⊆ dom E ⊆ C(Σ_N^+)` | `Laplacian.lean` | `tendstoUniformly_energyMinimizerExt`, `domLaplacian_subset_domEnergy`, `domEnergy_subset_continuous`, `exists_harmonic_uniform_lt` | `Continuous u`, `0 < ε` (Lemma 6.4); `2 ≤ N` for `D_μ ⊆ dom E` | Proved (`0` sorry) | `D_μ ⊆ dom E` proved via `X_m⁻¹ = -G_m` |
| Definition 7.2, Lemma 7.3 & Theorem 7.4 | Green's function `g`, upper bound, finiteness on `V_*`, diagonal divergence outside `V_*`, `μ`-a.e. continuity | `GreensFunction.lean` | `greensFn`, `greensFnReal`, `greensFnReal_le_bound`, `greensFn_lt_top_of_mem_VSet`, `greensFn_self_eq_top_of_notMem_VStar`, `ae_continuousAt_greensFn` | `1 ≤ N` (`2 ≤ N` for `μ`-a.e. continuity) | Proved (`0` sorry) | Exact match |
| Definition 8.1 & Theorem 8.2 | Green's operator `G_μ` maps `L¹ → L¹`, `C → C`, and vanishes on `V_0` | `GreensFunction.lean` | `greensOp`, `integrable_greensOp`, `continuous_greensOp`, `greensOp_eq_zero_of_mem_VSet_zero` | `2 ≤ N` | Proved (`0` sorry) | `L¹` proved via Tonelli; see `## Formalization Notes` for pointwise bound |
| Lemma 9.1 & Lemma 9.2 | `H_n (G_μ f)(p) = -∫ χ_p^n f dμ` and `Δ(G_μ f) = -f` | `DirichletProblem.lean` | `diffOp_greensOp_eq_neg_integral`, `hasLaplacian_greensOp_neg` | `2 ≤ N`, `Integrable f μ` (9.1), `Continuous f` (9.2) | Proved (`0` sorry) | Exact match |
