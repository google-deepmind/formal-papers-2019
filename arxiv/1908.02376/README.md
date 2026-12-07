# Quantile Inverse Optimization: Improving Stability in Inverse Linear Programming (`arXiv:1908.02376v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results, algorithms, complexity reductions, and worked numerical examples from Zahed Shahmoradi and Taewoo Lee, *Quantile Inverse Optimization: Improving Stability in Inverse Linear Programming* (`arXiv:1908.02376v2`, revised 2020-07-04; published in *Operations Research*, DOI `10.1287/opre.2021.2143`).

## Source & Attribution

- **Title**: *Quantile Inverse Optimization: Improving Stability in Inverse Linear Programming*
- **Author(s)**: Zahed Shahmoradi, Taewoo Lee
- **Copyright**: Copyright © 2019–2020 Zahed Shahmoradi, Taewoo Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.02376 (`arXiv:1908.02376v2`, submitted 2019-08-06, updated 2020-07-04); DOI: https://doi.org/10.1287/opre.2021.2143; Published (math.OC, DOI 10.1287/opre.2021.2143)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All counterexamples, repairs, boundary clarifications, and proofs below are formalized strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on regular, bounded forward linear programs satisfying the standing assumptions of `arXiv:1908.02376v2` (`main.tex`).

### 1. Cost-Vector Normalization in Corollary 1 and Section 3.1.1

- **Source location**: Section 3.1.1, Corollary 1 and preceding text (`main.tex:720–725`, `arXiv:1908.02376v2`).
- **Note**:
  1. Corollary 1 (`main.tex:722–725`) omits the normalization `‖c‖_p = 1` from Theorem 1, stating that the full inverse-feasible cost set $\hat{\mathcal{C}}$ equals $\mathcal{C}_{\mathrm{MIP}} = \bigcup_{\mathbf{v} \in \hat{\mathcal{V}}} \mathrm{cone}(\{\mathbf{a}^i : v_i = 1\})$ where $\hat{\mathcal{V}} = \mathrm{Proj}_{\mathbf{v}}(\Pi(\hat{\mathcal{X}})) \setminus \{\mathbf{0}\}$ for the feasible region $\Pi(\hat{\mathcal{X}})$ of Eq. (6). Because each pointed cone contains $\mathbf{0}$, $\mathbf{0} \in \mathcal{C}_{\mathrm{MIP}}$ whereas $\mathbf{0} \notin \hat{\mathcal{C}}$.
  2. Just above Corollary 1 (`main.tex:720`), the text states $\bigcup_{\mathbf{c} \in \mathcal{C}_{\mathrm{QIO}}} \mathrm{argmin}\,\mathbf{FO}(\mathbf{c}) = \bigcup_{\mathbf{c} \in \mathcal{C}_{\mathrm{MIP}}} \mathrm{argmin}\,\mathbf{FO}(\mathbf{c})$. Because $\mathbf{0} \in \mathcal{C}_{\mathrm{MIP}}$ and $\mathrm{argmin}\,\mathbf{FO}(\mathbf{0}) = \mathcal{X}$, every interior point of $\mathcal{X}$ lies in the right-hand union, whereas no interior point can minimize any nonzero $\mathbf{c} \in \mathcal{C}_{\mathrm{QIO}}$ ($\|\mathbf{c}\|_p = 1$).
- **Counterexamples & Repairs** (`Papers/arxiv_1908_02376/MipStructure.lean`):
  - `Papers.arxiv_1908_02376.remark_io_mip_counterexample`: exhibits a regular `[0, 2]^2` forward LP with valid Big-$M$ constants where `0 ∈ ioMipConicSet` and `0 ∉ qioCostSet`.
  - `Papers.arxiv_1908_02376.L720_argmin_counterexample`: exhibits an interior point `![1, 1]` lying in `⋃ c ∈ ioMipConicSet, freeIneqOptSet A b c` and excluded from `⋃ c ∈ qioCostSet, freeIneqOptSet A b c`.
  - Repairs: `Papers.arxiv_1908_02376.ioMipCostSet_eq_qioCostSet` (intersecting with `‖c‖_p = 1`) and `Papers.arxiv_1908_02376.iUnion_freeIneqOptSet_qioCostSet_eq_ioMipConicSet_sdiff_zero` (excluding `0` from `ioMipConicSet` in the union of optimal sets).

### 2. Linear-Independence Hypothesis in Proposition 4

- **Source location**: Section 3.2, Proposition 4 (`main.tex:754–760`, `arXiv:1908.02376v2`).
- **Note**: Proposition 4 assumes only $\sum_{i \in \mathcal{I}} \bar{v}_i = n$ for a feasible solution to Eq. (6) without explicitly requiring the $n$ selected constraint vectors $\{\mathbf{a}^i : \bar{v}_i = 1\}$ to be linearly independent (a linear-independence remark is commented out at `main.tex:759`). When the $n$ active rows are linearly dependent, the optimal face $\mathcal{X}^*(\bar{\mathbf{c}})$ need not be a singleton and can contain optimal points farther than $\tau$ from $\hat{\mathbf{x}}^k$.
- **Counterexample & Repair** (`Papers/arxiv_1908_02376/MipStructure.lean`):
  - `Papers.arxiv_1908_02376.prop_FS_bound_E_counterexample`: on a regular `Fin 7 × Fin 4` product of a square pyramid and `[0, 2]`, `4 = n` linearly dependent active facets satisfy `∑ vbar = 4`, yet `cbar ∈ strictConicHull` with `‖cbar‖_∞ = 1` admits an optimal point at distance `2 > 0.5 = τ`.
  - Repair: `Papers.arxiv_1908_02376.prop_FS_bound_E_repaired` adds `LinearIndependent ℝ` on the selected rows `{i | vbar i = 1}` and proves forward stability `≤ τ`.

### 3. Iteration Bound and Zero-Weight Tie-Breaking in Proposition 8 and Algorithm 2

- **Source location**: Section 4.3, Proposition 8 and Algorithm 2 (`main.tex:1066–1068, 1077–1112`), and Appendix C proof (`main.tex:1840–1857`, `arXiv:1908.02376v2`).
- **Discrepancies**:
  1. **Upper summation limit (`n` vs. `m`)**: Proposition 8 (`main.tex:1067, 1841–1842`) states the iteration bound $r \le \sum_{z = z^*}^n |\mathcal{V}_z|$, using the decision-variable dimension $n$ rather than the constraint count $m$. Because $\mathbf{v}^* \in \{0,1\}^m$ can have support size $z^* > n$ at a degenerate vertex, the sum over $[z^*, n]$ can vanish identically.
  2. **Zero-weight tie-breaking (`k ≥ 2`) and uniqueness of `v^*`**: in Algorithm 2 (`main.tex:1087–1090, 1846–1852`), for $k \ge 2$ rows, maximizing ${\mathbf{w}^k}' \mathbf{v}$ over the reduced MIP (8) does not prohibit setting $v^k_i = 1$ when $w^k_i = 0$ (although the proof at `main.tex:1846` notes that an optimal solution with $v^k_i = 0$ for $w^k_i = 0$ exists). Arbitrary tie-breaking on zero-weight coordinates in early rows can force subsequent weights away from $\mathbf{v}^*$ and cause the algorithm to terminate with $z^{\mathrm{Alg}} < z^*$. Moreover, obtaining $\mathbf{v}^{\mathrm{Alg}} = \mathbf{v}^*$ (rather than just $z^{\mathrm{Alg}} = z^*$) requires $\mathbf{v}^*$ to be the unique optimal `MQIO` binary vector.
- **Counterexamples & Repair** (`Papers/arxiv_1908_02376/Alg2Exactness.lean`, `Papers/arxiv_1908_02376/Alg2TieBreakCounterexample.lean`):
  - `Papers.arxiv_1908_02376.prop_exactness2_n_vs_m_counterexample`: on a regular `Fin 5 × Fin 3` square pyramid (`m = 5, n = 3`), `MQIO` attains `z^* = 4 > 3 = n`, so `∑ z ∈ Finset.Icc 4 3, |V_z| = 0 < run.len`.
  - `Papers.arxiv_1908_02376.prop_exactness2_tiebreak_counterexample`: on a regular `Fin 6 × Fin 3` polytope (`K = 6, τ = 0.5, θ = 0.5`), `v^* = {0, 1}` is the unique `MQIO` optimum (`z^* = 2`), yet a maximal literal `Alg2Run` terminates in 4 iterations with `z^{Alg} = 1 < 2`.
  - Repair: `Papers.arxiv_1908_02376.prop_exactness2_repaired` uses upper bound `Fintype.card m`, requires `0 < θ`, `M1 ≤ M`, `IsAlg2StrictStep` (`w^k_i = 0 → v_i = 0` for `k ≥ 2`), and optimal-`v` uniqueness for `v^{Alg} = v^*`.

### 4. Appendix A.2 Big-$M_2$ Formula for General $\ell_p$ Norms

- **Source location**: Appendix A.2 (*Finding Big $M$ Parameters*, `main.tex:1371–1388`, specifically `main.tex:1381`, `arXiv:1908.02376v2`).
- **Note**: Appendix A.2 defines $d_k = \max_{\mathbf{x} \in \mathcal{X}} \|\mathbf{x} - \hat{\mathbf{x}}^k\|_\infty$ (Eq. (11)) and asserts that $M_2 = \max_{k \in \mathcal{K}} d_k$ is valid for constraint (6c), $\|\boldsymbol{\epsilon}^k\|_\ell \le \tau + M_2(1 - u_k)$. While valid for $\ell = \infty$ (`isValidBigM2_top_of_bigM2TopFormula`), this underestimates $\|\mathbf{x} - \hat{\mathbf{x}}^k\|_\ell$ when $\ell < \infty$ (e.g., $\ell = 1$).
- **Counterexample & Repair** (`Papers/arxiv_1908_02376/MipStructure.lean`):
  - `Papers.arxiv_1908_02376.fin2_bigM2TopFormula_fails_for_l1`: on `[0, 2]^2` with `xhat 0 = ![0, 0]` and `τ = 0`, `bigM2TopFormula = 2` fails `IsValidBigM2 1` because `‖![0, 0] - ![2, 2]‖_1 = 4 > 2`.
  - Repair: `Papers.arxiv_1908_02376.isValidBigM2_of_bigM2LpFormula` proves `bigM2LpFormula` (`n * max_k d_k`) is a valid `M₂` for every `1 ≤ ℓ ≤ ∞`.

### 5. Index Typo and Norm Normalization in Example 4

- **Source location**: Section 4.2, Example 4 (`main.tex:868–872`, `arXiv:1908.02376v2`).
- **Note**: Example 4 sets $\|\cdot\|_p = \|\cdot\|_\infty$, $\bar{\mathbf{y}} = [0.5, 0.5, 0, 0]'$, and writes $\bar{\mathbf{c}} = 0.5\mathbf{a}^1 + 0.5\mathbf{a}^1 = [-0.5, -0.5]'$ (intended index $\mathbf{a}^2$ on the second term). Under $\|\cdot\|_\infty$, $\|[-0.5, -0.5]'\|_\infty = 0.5 \neq 1$, so $\bar{\mathbf{c}}$ is not $\ell_\infty$-normalized for $\mathbf{QIO}$ (Eq. (5)).
- **Counterexample & Repairs** (`Papers/arxiv_1908_02376/Examples.lean`):
  - `Papers.arxiv_1908_02376.ex4_literal_inf_norm_counterexample`: proves `‖WithLp.toLp ⊤ ![-0.5, -0.5]‖ = 0.5` and `![-0.5, -0.5] ∉ qioCostSet ⊤ ⊤`.
  - Repairs: `Papers.arxiv_1908_02376.ex4_qio_feasible_l1_repaired` (valid under `p = 1`, `‖![-0.5, -0.5]‖_1 = 1`) and `Papers.arxiv_1908_02376.ex4_qio_feasible_linf_repaired` (scaling to `![-1, -1]` under `p = ⊤`).

### 6. Boundary Guard `0 < θ` in Proposition 9

- **Source location**: Appendix A.1, Eq. (10) and Proposition 9 (`main.tex:1349–1360`, with $\theta \in [0, 1]$ at `main.tex:588`, `arXiv:1908.02376v2`).
- **Note**: Section 3.1 allows $\theta \in [0, 1]$, and Eq. (10) minimizes the unconstrained variable $\tau$ subject to constraints (5b)–(5i). At the boundary $\theta = 0$, taking $\mathcal{S} = \emptyset$ satisfies $|\mathcal{S}| \ge 0$ and renders constraints (5d)–(5f) vacuous for every $\tau \in \mathbb{R}$, so Eq. (10) is unbounded below and has no minimum.
- **Formalization** (`Papers/arxiv_1908_02376/MipStructure.lean`):
  - `Papers.arxiv_1908_02376.exists_qioMinTauOptimal_of_feasible` includes the natural boundary guard `0 < θ` and proves global optimal attainment on a constraint hyperplane; `Papers.arxiv_1908_02376.prop_IO1_minE` proves hyperplane attainment from any given optimum of Eq. (10).

### 7. Direct Polynomial-Time Karp Reduction for Proposition 6

- **Source location**: Section 4.1, Proposition 6 (`main.tex:808–839`, `arXiv:1908.02376v2`).
- **Note**: The proof sketch in `main.tex:814–839` translates an `MQIO` instance (Eq. (7)) into a family of Maximum $\kappa$-Subset Intersection (`MSI`) instances via Eq. (8), which runs in the opposite direction of a Karp reduction establishing NP-hardness of `MQIO`. Proposition 6 itself holds unconditionally.
- **Formalization** (`Papers/arxiv_1908_02376/Complexity.lean`, `Papers/arxiv_1908_02376/MQIOComplexity.lean`):
  - Proves NP-hardness of the rational regular `MQIO` decision problem via a direct polynomial-time Karp reduction chain $\text{3-SAT} \le_m^p \text{IndependentSet} \le_m^p \text{MSI} \le_m^p \text{MQIO}_{\text{decision}}$ onto regular $[0, 2]^N$ forward LPs with valid Big-$M$ constants $M_1 = 3, M_2 = 2$ (`Papers.arxiv_1908_02376.msiLanguage_isNPHard`, `Papers.arxiv_1908_02376.polyTimeManyOneReducible_msi_mqioDecision`, `Papers.arxiv_1908_02376.mqioDecisionLanguage_isNPHard`).

## Verification Scope

All compiled mathematical definitions, propositions, lemmas, theorems, algorithms, complexity proofs, worked examples, counterexamples, and repairs in `Papers/arxiv_1908_02376/` are formalized and proved under **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. Five source statement discrepancies identified during formalization are proved false in their literal wording via explicit counterexamples on regular forward linear programs and paired with verified repairs, alongside the `0 < θ` boundary guard for Proposition 9 and the direct Karp reduction for Proposition 6 in [Formalization Notes](#formalization-notes). Experimental plots and empirical benchmark simulations in Section 5 (*Numerical Results*) and Appendix D (*Supplemental Materials for the Numerical Results*: Diet Recommendation and Transshipment datasets) contain empirical evaluations rather than formal mathematical theorems.

## Module Architecture

Every declaration lives strictly inside `namespace Papers.arxiv_1908_02376`, built on canonical polyhedral duality (`PaperLib.Optimization.LinearProgramming.FreeVariableDuality`), finitely generated cones (`PaperLib.Optimization.Conic.FinitelyGenerated`), binary indicator predicates (`PaperLib.Optimization.BigM.IntervalIndicator`), `PiLp` norms (`Mathlib.Analysis.Normed.Lp.PiLp`), and complexity-theory reductions (`PaperLib.Computability.Complexity.IndependentSet`, `PaperLib.Computability.Complexity.CookLevin.Reduction`).

| Module | Contents | Paper Results Covered |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_1908_02376/Defs.lean) | Core models (`FO`, `IO_prev`, `QIO`, `IO_mip`, `MQIO`, `IO_MIP_Reduced`, `Dbar`, `Clique`, `IO_Alpha`, `Dtilde`), inverse/forward stability measures, standing regularity (`IsRegularForwardLP`), `@[simp]`/`_iff` API, joint non-vacuity witness | Sections 2–4, Appendices A–B (Eqs. (1)–(17)) |
| [Stability.lean](Papers/arxiv_1908_02376/Stability.lean) | Monotonicity of inverse/forward stability (`invStab_qioCostSet_anti_theta`, `mqio_forwardStab_mono`, `mqio_inverseStab_mono`), exact `invStab` formulation (12) equivalence, sufficient facet condition (`disjoint_qioCostSet_iff_forall_row_not_mem`), inverse stability lower bound (`prop_IS_LB`), forward stability upper bound (`prop_FS_bound`), `ℓ = ∞` `2n`-LP identity | Section 2.4, Propositions 1, 3, 5, 10, Lemma 3, Appendices A.3–A.4 |
| [MipStructure.lean](Papers/arxiv_1908_02376/MipStructure.lean) | Single-constraint sufficiency (`exists_row_isQIOFeasible`), Algorithm 1 (`algIO1Output_eq_qioCostSet_inter_range`), conic/MIP equivalence (`ioMipCostSet_eq_qioCostSet`), Corollary 1 / `main.tex:720` counterexamples & repairs, Proposition 4 counterexample & `LinearIndependent` repair, minimum-`τ` optimality (`exists_qioMinTauOptimal_of_feasible`, `prop_IO1_minE`), Appendix A.2 Big-$M$ formulas (`isValidBigM1_of_bigM1Formula`, `fin2_bigM2TopFormula_fails_for_l1`, `isValidBigM2_of_bigM2LpFormula`, `le_b_add_reducedMipBigMFormula`), Appendix A.5 extensions (Eq. (13)) | Propositions 2, 4, 9, Lemma 1, Theorem 1, Corollary 1, Algorithm 1, Appendices A.1, A.2, A.5 |
| [BicliqueAndAlgorithms.lean](Papers/arxiv_1908_02376/BicliqueAndAlgorithms.lean) | Existence of `⌈θK⌉`-cardinality `MQIO` optima (`exists_mqioOptimal_card_eq_ceil`), `Dbar`/biclique equivalence (`exists_qio_of_dbar_allOneSubmatrix`, `isBicliqueOptimal_iff_allOneSubmatrix`), LP relaxation (15) (`isReducedMipFeasible_of_isAlphaLPFeasible`), `Dtilde` heuristic (`algDtilde_sound`), online MIP (17) and Algorithm 4 (`algOnline1_sound`, `algOnline1_run_sound`) | Lemmas 2, 4, Propositions 7, 11, Algorithms 3–4, Appendices B.1–B.3 (Eqs. (14)–(17)) |
| [Alg2Exactness.lean](Papers/arxiv_1908_02376/Alg2Exactness.lean) | Exact iterative cutting-plane Algorithm 2 (`Dbar-Alg-Exact`), `Fin 5 × Fin 3` `n`-vs-`m` counterexample (`prop_exactness2_n_vs_m_counterexample`), repaired exactness theorem (`prop_exactness2_repaired`) under `IsAlg2StrictStep` and `Fintype.card m` bound | Proposition 8, Algorithm 2 |
| [Alg2TieBreakCounterexample.lean](Papers/arxiv_1908_02376/Alg2TieBreakCounterexample.lean) | `Fin 6 × Fin 3` zero-weight tie-breaking counterexample showing literal Algorithm 2 can terminate below `z^*` (`prop_exactness2_tiebreak_counterexample`) | Proposition 8, Algorithm 2 |
| [Complexity.lean](Papers/arxiv_1908_02376/Complexity.lean) | Maximum `κ`-Subset Intersection (`MSIInstance`, `encodeMSI`, `msiLanguage`), polynomial-time Karp reduction from `IndependentSet`, unconditional `msiLanguage_isNPHard` | Proposition 6 (Part 1) |
| [MQIOComplexity.lean](Papers/arxiv_1908_02376/MQIOComplexity.lean) | Rational regular `MQIO` decision problem (`MQIODecisionInstance`, `encodeMQIODecision`, `mqioDecisionLanguage`), polynomial-time Karp reduction from `MSI`, regularity and Big-$M$ proofs, unconditional `mqioDecisionLanguage_isNPHard` | Proposition 6 (Part 2) |
| [Examples.lean](Papers/arxiv_1908_02376/Examples.lean) | Worked numerical examples: inverse shift and outlier instability, forward instability, Example 4 (`p = ⊤` counterexample + `ℓ_1`/`ℓ_∞` repairs), Example 5 LP relaxation, and Section 3.1.1 / Appendix A.1 checks | Examples 1–5, Section 3.1.1 & Appendix A.1 checks |

## Statement Coverage and Verified Repairs

- **Section 2 (Preliminaries)**: Regular forward LP model (Eq. (1)), previous inverse LP (Eq. (2)), inverse and forward stability measures (Eqs. (3)–(4)), `2n`-LP forward-stability computation for `ℓ = ∞`, and Examples 1–3 illustrating data-shift instability, outlier instability, and forward instability.
- **Section 3 (Models)**: Quantile inverse LP (Eq. (5)), inverse stability monotonicity (Proposition 1), single-constraint representation (Proposition 2, Algorithm 1), conic sufficiency (Lemma 1), MIP reformulation (Eq. (6), Theorem 1), inverse stability lower bound (Proposition 3), forward-stability monotonicity (Proposition 5), `MQIO` (Eq. (7)), and amended versions of Corollary 1 / `main.tex:720` and Proposition 4 ([Formalization Notes](#formalization-notes) §§1–2).
- **Section 4 (Solution Approaches)**: Cardinality `⌈θK⌉` optimal solution (Lemma 2), NP-hardness of `MQIO` via `3-SAT ≤_m^p IndependentSet ≤_m^p MSI ≤_m^p MQIO_decision` (Proposition 6, [Formalization Notes](#formalization-notes) §7), single-point reduced MIP (Eq. (8)) and `Dbar` biclique representation (Eq. (9), Proposition 7), Example 4 ([Formalization Notes](#formalization-notes) §5), and Algorithm 2 exactness (Proposition 8) together with both counterexamples and the amended theorem ([Formalization Notes](#formalization-notes) §3).
- **Supplemental Materials (Appendices A–D)**: Minimum-threshold problem (Appendix A.1, Eq. (10), Proposition 9, [Formalization Notes](#formalization-notes) §6), Big-$M_1$/$M_2$/$M$ validity and `ℓ = 1` vs `ℓ = ∞` `M_2` repair (Appendix A.2, Eq. (11), [Formalization Notes](#formalization-notes) §4), inverse-stability sufficient condition and exact formulation (Appendix A.3, Lemma 3, Eq. (12)), forward-stability upper bound (Appendix A.4, Proposition 10), constrained/time-varying/uncertain extensions (Appendix A.5, Eq. (13)), biclique MIP `Clique` (Appendix B.1, Eq. (14)), LP-relaxation matrix `Dtilde` and Algorithm 3 (Appendix B.2, Eqs. (15)–(16), Lemma 4, Proposition 11, Example 5), online QIO MIP and Algorithm 4 (Appendix B.3, Eq. (17)), Appendix C proofs, and Appendix D empirical numerical datasets (unformalized).
