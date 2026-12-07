# Formalization of `arXiv:1911.05482v1`: Cultural Evolution Model of Knowledge Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record six mathematical statement discrepancies encountered while formalizing Sylvain Billiard, Maxime Derex, Ludovic Maisonneuve, and Thomas Rey, *"Convergence of knowledge in a cultural evolution model with population structure, random social learning and credibility biases"* (`arXiv:1911.05482v1`). Every item is accompanied by a machine-checked counterexample and an amended statement proved under standard Lean axioms in [`Errata.lean`](Papers/arxiv_1911_05482/Errata.lean) and [`MainTheoremErratum.lean`](Papers/arxiv_1911_05482/MainTheoremErratum.lean).

---

### 1. Omitted Entrywise Nonnegativity in Social-Learning Reachability (Section 3.2)

- **Source location**: Section 3.2, Proposition 3 (`main.tex:814–816`), relating pairwise communication in `Γ` to pairwise communication in `Λ = socialLearningMatrix Γ C` (Definition 6, eq. (2.6)).
- **Source statement**: For any structure matrix `Γ` and credibility matrix `C` with strictly positive entries (`c_{ij} > 0`), Proposition 3 states the one-way implication that if every pair of individuals `i, j` is comparable (`i →^Γ j ∨ j →^Γ i`) in `Γ`, then every pair `i, j` is comparable (`i →^Λ j ∨ j →^Λ i`) in `Λ`.
- **Note**: Definition 3 (`main.tex:261–264`) specifies only `γ_{ij} ∈ ℝ` without requiring `γ_{ij} ≥ 0`. If `Γ` contains negative entries, a negative row sum reverses the signs of positive numerator entries `γ_{ij} c_{ij} > 0` upon division by `∑_l γ_{il} c_{il} < 0`.
- **Counterexample (`Errata.lean`)**: For `Γ = [[-4, 0], [-1, 2]]` (`errataSignedStructureMatrix`) and `C = [[1, 1], [1, 1]]`:
  - `Γ` satisfies pairwise reachability (`∀ i j, Matrix.HasAccess Γ i j ∨ Matrix.HasAccess Γ j i`, and likewise for positive path-product comparability, since `0 → 0`, `1 → 0`, and `1 → 1` all hold while `0 ↛ 1`),
  - yet `Λ = [[1, 0], [-1, 2]]` violates both `Matrix.HasAccess Λ 0 1 ∨ Matrix.HasAccess Λ 1 0` and positive path-product comparability (`errata_signed_structure_reachability_counterexample`).
- **Formalized statement**: Assuming `∀ i j, 0 ≤ Γ i j` (together with `∀ i j, 0 < C i j`), the one-way implication `(∀ i j, Matrix.HasAccess Γ i j ∨ Matrix.HasAccess Γ j i) → ∀ i j, Matrix.HasAccess (socialLearningMatrix Γ C) i j ∨ Matrix.HasAccess (socialLearningMatrix Γ C) j i` holds (`socialLearningMatrix_hasAccess_or` and `socialLearningMatrix_reachesByPosPath_or` in `SocialLearningSpectrum.lean`, and `errata_socialLearningMatrix_hasAccess_or_of_nonneg` in `Errata.lean`).

---

### 2. Denominator Sign in the Proof of the Positivity Bound (Section 3.2)

- **Source location**: Section 3.2, proof of Lemma 2 (`main.tex:840–854`).
- **Source statement**: Given lower bounds `m_γ > 0` on positive entries of `Γ` and `c_min > 0` on entries of `C`, the proof bounds `λ_{ij} ≥ min(1/N, m_γ c_min / (N (1 - N m_γ)))` and concludes this expression is strictly positive.
- **Note**: Definition 3 places no upper bound on row sums of `Γ` (for example, `Γ = [[1, 1], [1, 1]]` has `N = 2` and `m_γ = 1`, giving `N m_γ = 2 > 1`). Whenever `N m_γ > 1`, the denominator `N (1 - N m_γ)` is strictly negative, so `min(1/N, m_γ c_min / (N (1 - N m_γ))) < 0`.
- **Counterexample (`Errata.lean`)**: `errata_printed_lambda_lower_bound_neg_witness` (with `N = 2`, `m_γ = 1`, `c_min = 1/2`, giving `-1/4 < 0`) and `errata_printed_lambda_lower_bound_neg_of_one_lt` (for general `N m_γ > 1`).
- **Formalized statement**: Introducing upper bounds `γ_max ≥ Γ i j` and `c_max ≥ C i j` gives `λ_{ij} ≥ γ_min c_min / (N γ_max c_max) > 0` (`socialLearningMatrix_ge_of_bounds` in `Model.lean`), and setting `γ_min = min_{i,j} Γ_{ij}`, `γ_max = max_{i,j} Γ_{ij}`, `c_max = max(1, c_min)` yields the profile-uniform positive lower bound `socialLearningLowerBound hN Γ c_min` (`socialLearningLowerBound_pos` and `socialLearningLowerBound_le_socialLearningMatrix` in `SocialLearningSpectrum.lean`).

---

### 3. Unweighted Euclidean Norm vs. Oscillation Norm on `𝒲` (Sections 3.3 & 3.5)

- **Source location**: Section 3.3 (Corollary 1 and Corollary 2) and Section 3.5 (proof of Theorem 2).
- **Source statement**: For a primitive stochastic matrix `A` with stationary left eigenvector `π` (`π^T A = π^T`, `∑_i π_i = 1`), the text decomposes `ℝ^N = ℳ ⊕ 𝒲` where `ℳ = ℝ e` and `𝒲 = {w ∈ ℝ^N | ∑_i π_i w_i = 0}`, lifting the contraction norm `‖·‖` from Lemma 4 coordinatewise in Corollary 1 (`main.tex:942–954`, with typo `g_𝒲` for `f_𝒲`) and applying the unweighted Euclidean norm `‖·‖_𝒞` on `N`-tuples in the proof of Theorem 2 (`main.tex:1191`) to conclude one-step contraction on `𝒲`.
- **Note**: When `π` is non-uniform, `ℳ` and `𝒲` are orthogonal with respect to the `π`-weighted inner product `⟨u, v⟩_π = ∑_i π_i u_i v_i`, not the unweighted Euclidean inner product. Consequently, `‖A w‖_2` can strictly exceed `‖w‖_2` on `𝒲` in a single step, even though `A` contracts both the oscillation seminorm `osc(w) = max_i w_i - min_i w_i` (Lemma 4) and the `π`-weighted norm `‖w‖_π`.
- **Counterexample (`Errata.lean`)**: For the strictly positive `3 × 3` row-stochastic matrix
  `A = [[1/20, 1/20, 9/10], [1/20, 1/20, 9/10], [9/10, 1/20, 1/20]]` (`errataThreeByThreeMatrix`), the stationary distribution is `π = (343/740, 37/740, 360/740)` and `w = (360, 0, -343) ∈ 𝒲` satisfies `‖w‖_2^2 < ‖A w‖_2^2` (`errataThreeByThreeMatrix_unweighted_l2_expansion`), whereas `osc(A w) ≤ (1 - 3/20) osc(w)`.
- **Formalized statement**: Using the oscillation-based profile distance `profileDist` / `consensusDist` (`ProfileDistances.lean`), `T_{Λ,ℱ}` contracts geometrically at every step (`consensusDist_profileAction_le` and `social_learning_consensusDist_contraction` in `IdealizedDynamics.lean`, and `main_theorem` in `MainResult.lean`).

---

### 4. Inhomogeneous Consensus Limit vs. Time-`0` Projection `K^0_ℳ` (Section 3.3)

- **Source location**: Section 3.3, Corollary 3 (immediately following Theorem 1, `main.tex:986–991`).
- **Source statement**: For a time-dependent sequence of primitive stochastic matrices `(Λ_t)_{t ≥ 0}` with uniformly bounded positive entries, Corollary 3 states that `K^t` converges to `K^0_ℳ` (the projection of the initial state `K^0` onto `ℳ` along `𝒲_0`, with an omitted `d` before `(K^t, K^0_ℳ)`) as `t → ∞`.
- **Note**: When `Λ_t` varies with `t` (in particular, when `Λ_t = Λ(Γ, C(K^t))` depends endogenously on the current profile `K^t`), the stationary left eigenvector `π_t` and invariant complement `𝒲_t` change with `t`. Thus `K^t` still converges to a shared consensus element of `ℳ_ℱ` (matching the prose immediately preceding Corollary 3), but that limit need not equal the initial `Λ_0`-projection `K^0_ℳ`.
- **Counterexample (`Errata.lean`)**:
  - For alternating positive stochastic matrices `Λ_0 = [[1/2, 1/2], [1/4, 3/4]]` (`π_0 = (1/3, 2/3)`) and `Λ_t = [[3/4, 1/4], [1/2, 1/2]]` (`t ≥ 1`), starting from `K^0 = (0, 1)` gives `K^0_ℳ = (2/3, 2/3)`, whereas the inhomogeneous trajectory converges to `(7/12, 7/12) ≠ K^0_ℳ` (`errata_inhomogeneous_consensus_limit_ne_initial_projection`).
  - An endogenous state-dependent trajectory `errataEndogTrajectory` generated by a fixed `Γ > 0` and credibility matrices with `c_min = 1/2 > 0` has initial projection `3/5` and reaches `7/12 ≠ 3/5` (`errata_endogenous_consensus_limit_ne_initial_projection`).
- **Formalized statement**: Under uniform entry lower bounds `Λ_t i j ≥ m_Λ > 0`, `consensusDist ρ_E ℱ (inhomogTrajectory Λ k0 t) ≤ (1 - N m_Λ)^t consensusDist ρ_E ℱ k0 → 0` and `inhomogTrajectory Λ k0 t` converges uniformly to a shared function in `ℱ` (`inhomogTrajectory_tendsto_shared_knowledge` and `idealizedProcess_tendsto_shared_knowledge` in `IdealizedDynamics.lean`), while for a constant matrix `Λ_t ≡ A` it converges to the initial projection (`inhomogTrajectory_const_tendsto_initial_projection`).

---

### 5. Zero-Initial-Distance Degeneracy `d(k^0, ℳ_ℱ) = 0` in Theorem 2 (Section 3.5)

- **Source location**: Section 3.5, Theorem 2 (`main.tex:1119–1231`) and eq. (3.10) (`main.tex:1222–1225`).
- **Source statement**: Theorem 2 states that for every initial profile `k^0 ∈ ℱ^N`, there exist constants `α_* < 1`, `M > 0`, and `A ≥ 0` such that when `m` exceeds the threshold in eq. (3.10) (defined using `η = α_*^{2t} d(k^0, ℳ_ℱ)^2 / N`), `P(d(k^t, ℳ_ℱ) ≤ A α_*^t d(k^0, ℳ_ℱ)) ≥ 1 - δ`.
- **Note**: Whenever `k^0 ∈ ℳ_ℱ` (for instance, all individuals start at the same function `k^0_i = f_0 ∈ ℱ`), `d(k^0, ℳ_ℱ) = 0`. Then `η = 0` causes division by zero in eq. (3.10) and the target upper bound `A α_*^t d(k^0, ℳ_ℱ) = 0` requires exact consensus `k^t ∈ ℳ_ℱ` after finite empirical sampling. In non-atomic, non-unique-ERM settings such as `ℱ = Lip_1([0, 1], [0, 1])` with Lebesgue measure `ρ_E`, exact consensus `k^t ∈ ℳ_ℱ` fails with probability `1` for every finite sample size `m ≥ 1` because finite empirical samples break symmetry between individuals (whereas on constant-function families or finite `ℰ`, `k^t ∈ ℳ_ℱ` can still occur with positive probability or probability `1`).
- **Counterexample (`MainTheoremErratum.lean`)**: On `ℱ = Lip_1([0, 1], [0, 1])` (`errataLipUnitSet`, nonempty compact convex in `C(unitInterval, ℝ)`) with `N = 2`, `Γ ≡ 1 > 0`, `c_min = 1 > 0`, neutral likelihood `L ≡ 1/2`, and initial consensus profile `k^0 = (0, 0) ∈ ℳ_ℱ`, we have `d(k^0, ℳ_ℱ) = 0`, yet for every `m ≥ 1` and every `α_*, A ∈ ℝ`, `P({ω | d(ω 1, ℳ_ℱ) ≤ A * α_*^1 * d(k^0, ℳ_ℱ)}) = 0` (`errata_main_theorem_zero_initial_distance_counterexample`).
- **Formalized statement**: `main_theorem_additive` (`MainResult.lean`) holds unconditionally for all `k^0 ∈ ℱ^N` with an explicit additive tolerance `ε > 0`, while `main_theorem` and `main_theorem_ermSelector` state the exact multiplicative bound `d(ω t, ℳ_ℱ) ≤ A * α_*^t * d(k^0, ℳ_ℱ)` under `0 < consensusDist ρ_E ℱ k0`.

---

### 6. Worked Flat-vs.-Round-Earth Table (Section 2.4) and Test 2 Gaussian Formula (Section 4.1)

- **Source locations**: Section 2.4 (Definition 5, eq. (2.5), `main.tex:395–429`) and Section 4.1 (Test 2, `main.tex:1338–1342`).
- **Discrepancies**:
  1. In Section 2.4 (`ℰ = {f_1, f_2, f_3, r_1, r_2}`), individual `4` holds `k_4(f_1) = F`, `k_4(r_1) = R`, and `0` on `{f_2, f_3, r_2}` (`earthKnowledge` in `Model.lean`). On the conceptualized supports `{e | k_i(e) ≠ 0}` of individuals `1`, `2`, and `3` (`{f_1}`, `{f_1, r_1}`, and `{f_1, r_1}`), `L(e, k_4(e)) = 1` at every `e` where `k_i(e) ≠ 0`, so `∏_{e : k_i(e) ≠ 0} L(e, k_4(e)) = 1` for `i = 1, 2, 3` and `c̃_{14} = c̃_{24} = c̃_{34} = (1 + p(k_4))^{-1}` for every parsimony penalty `p` (`rawCredibility_earthKnowledge_col3_eq_row2`), whereas the printed matrix lists `c̃_{14} = c̃_{24} = 1` and `c̃_{34} = 1/2` (`no_penalty_earthKnowledge_printed_table` in `Errata.lean`).
  2. In Section 4.1 (Test 2), the printed likelihood formula `L(e, c) = exp((e - 6)^2 / 10)` for `c ≠ 0` exceeds `1` on `{1, …, 5}` (`test2_printed_likelihood_gt_one`) and omits the minus sign and concept argument `c` in the concept-dependent Gaussian `exp(-(c - 6)^2 / 10)` (`errataTest2Likelihood` and `errataTest2Likelihood_student_lt_professor` in `Errata.lean`, and `professorConcaveLikelihood` in `NumericalTests.lean`).

## Source & Attribution

- **Title**: *Convergence of knowledge in a cultural evolution model with population structure, random social learning and credibility biases*
- **Author(s)**: Sylvain Billiard, Maxime Derex, Ludovic Maisonneuve, Thomas Rey
- **Copyright**: Copyright © 2019 Sylvain Billiard, Maxime Derex, Ludovic Maisonneuve, Thomas Rey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1911.05482 (`arXiv:1911.05482v1`); arXiv math.DS (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Exact version formalized**: `arXiv:1911.05482v1` (compiled LaTeX source in `main.tex`).
- **Mathematical coverage**:
  - **Sections 2–3**: Complete formalization of the cultural evolution model (`KnowledgeSetting`, `LikelihoodLandscape`, `credibilityMatrix`, `socialLearningMatrix`, `individualLearningMeasure`), matrix primitivity and communication classes (Section 3.1), reachability, primitivity, positive entry bounds, and spectral contraction of social learning matrices (Section 3.2), Perron–Frobenius invariant subspace decomposition and idealized function-profile contraction (Section 3.3), Cucker–Smale-style empirical risk minimization concentration for social learning targets (Section 3.4), and the Ionescu–Tulcea stochastic trajectory process (`τ = 0`), finite-time high-probability convergence (`main_theorem_additive` and `main_theorem`), sample-size schedule `m(t)`, and asymptotic convergence in probability (Section 3.5).
  - **Section 4**: Deterministic model setups, structure matrices, primitivity/connectivity properties, likelihood landscapes, equilibrium shifts, and relative-entropy properties across Sections 4.1–4.3 (Tests 1–4) are proved analytically in `NumericalTests.lean`; multi-run Monte Carlo simulation figures in Sections 4.1–4.3 are empirical illustrations in the source rather than formal mathematical theorems.
  - **Source discrepancies**: Six mathematical discrepancies in `arXiv:1911.05482v1` are documented in `## Formalization Notes` with machine-checked counterexamples and amended statements in `Errata.lean` and `MainTheoremErratum.lean`.

## Module Architecture

All declarations live in `namespace Papers.arxiv_1911_05482` under `Papers/arxiv_1911_05482/`:

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| [`Model.lean`](Papers/arxiv_1911_05482/Model.lean) | Section 2 & Section 3 intro | Knowledge settings `(ℰ, 𝒞, ℱ)`, consensus manifold `ℳ_ℱ`, structure matrices `Γ`, likelihood landscapes `L`, credibility matrices `C`, social learning matrices `Λ`, individual learning measure `ρ_I`, and worked examples. |
| [`PrimitiveMatrices.lean`](Papers/arxiv_1911_05482/PrimitiveMatrices.lean) | Section 3.1 | Reachability, communication classes, irreducibility, aperiodicity, and equivalence of primitivity definitions for nonnegative matrices. |
| [`SocialLearningSpectrum.lean`](Papers/arxiv_1911_05482/SocialLearningSpectrum.lean) | Section 3.2 | Preservation of reachability and primitivity under `Λ(Γ, C)`, positive entry bounds, and spectral-gap contraction on `1^⊥`. |
| [`VectorContraction.lean`](Papers/arxiv_1911_05482/VectorContraction.lean) | Section 3.3 | Perron–Frobenius invariant decomposition `ℝ^N = ℳ ⊕ 𝒲`, split metric `finVecSplitDist`, and oscillation-seminorm (`Matrix.spanSeminorm`) contraction on `𝒲`. |
| [`ProfileDistances.lean`](Papers/arxiv_1911_05482/ProfileDistances.lean) | Section 3.3 | `L^2(ρ_E)` function-profile distance `d(k, ℳ_ℱ)`, `π`-weighted profile distance, and convexity projections onto `ℱ`. |
| [`IdealizedDynamics.lean`](Papers/arxiv_1911_05482/IdealizedDynamics.lean) | Section 3.3 | One-step and multi-step geometric contraction of the idealized social-learning operator `T_{Λ,ℱ}` and inhomogeneous products. |
| [`SampleError.lean`](Papers/arxiv_1911_05482/SampleError.lean) | Section 3.4 | Population error `ℰ(f)`, empirical error `ℰ_S(f)`, Lipschitz excess-error bounds, and uniform deviation inequalities. |
| [`ErmSelector.lean`](Papers/arxiv_1911_05482/ErmSelector.lean) | Section 3.4 | Existence and Borel measurability of an empirical risk minimizer `ermSelector` over compact metric hypothesis spaces. |
| [`ErmConcentration.lean`](Papers/arxiv_1911_05482/ErmConcentration.lean) | Section 3.4 | Bernstein-type covering-number concentration inequality for empirical risk minimizers. |
| [`SocialLearningTarget.lean`](Papers/arxiv_1911_05482/SocialLearningTarget.lean) | Section 3.4 | Social learning mixture measure `ρ_i`, target function `f*_i`, and excess-risk bounds for `f*_i`. |
| [`SocialLearningKernel.lean`](Papers/arxiv_1911_05482/SocialLearningKernel.lean) | Section 3.5 | One-step Markov transition kernel `socialLearningStepKernel` and Ionescu–Tulcea trajectory measure `socialLearningTrajMeasure` (`τ = 0`). |
| [`SocialLearningProcess.lean`](Papers/arxiv_1911_05482/SocialLearningProcess.lean) | Section 3.5 | One-step and `t`-step inductive propagation of empirical risk concentration along trajectories of `socialLearningTrajMeasure`. |
| [`MainResult.lean`](Papers/arxiv_1911_05482/MainResult.lean) | Section 3.5 | Main high-probability convergence theorem (`main_theorem_additive`, `main_theorem`, `main_theorem_ermSelector`), sample schedule `minimalSampleSize`, and asymptotic convergence (`asymptotic_convergence_iSup_lim_eq_one`). |
| [`NumericalTests.lean`](Papers/arxiv_1911_05482/NumericalTests.lean) | Sections 4.1–4.3 | Analytical verification of the structure matrices, primitivity properties, likelihood landscapes, equilibrium shifts, and relative-entropy bounds across Tests 1–4. |
| [`Errata.lean`](Papers/arxiv_1911_05482/Errata.lean) | Sections 2.4, 3.2, 3.3, 4.1 | Machine-checked counterexamples and amended formulations for Items 1–4 and 6 of `## Formalization Notes`. |
| [`MainTheoremErratum.lean`](Papers/arxiv_1911_05482/MainTheoremErratum.lean) | Section 3.5 | Machine-checked counterexample on `Lip_1([0, 1], [0, 1])` showing why `0 < d(k^0, ℳ_ℱ)` is required in the multiplicative bound of Theorem 2 (Item 5 of `## Formalization Notes`). |

## Key Formalized Results

- **Primitivity & Social Learning Matrices (Sections 3.1–3.2)**:
  - `hasPosPathChain_iff_pow_pos`, `reachesByPosPath_iff_hasAccess`, `exists_communicatesWithIntermediates_le`, `primitive_stochastic_spectrum`, `connected_stochastic_eigenvalue_one` (`PrimitiveMatrices.lean`)
  - `socialLearningMatrix_ge_of_bounds` (`Model.lean`)
  - `socialLearningMatrix_hasAccess_or`, `isPrimitive_socialLearningMatrix_credibility`, `socialLearningLowerBound_le_socialLearningMatrix`, `exists_universal_eigenvalue_upper_bound` (`SocialLearningSpectrum.lean`)
- **Idealized Contraction on Function Profiles (Section 3.3)**:
  - `isCompl_consensusSubspace_disagreementSubspace`, `primitive_stochastic_vector_contraction` (`VectorContraction.lean`)
  - `primitive_stochastic_function_contraction`, `consensusDist_profileAction_le`, `social_learning_one_step_contraction`, `social_learning_consensusDist_contraction`, `inhomogTrajectory_tendsto_shared_knowledge`, `idealizedProcess_tendsto_shared_knowledge` (`IdealizedDynamics.lean`)
- **Statistical Learning & ERM Concentration (Section 3.4)**:
  - `leastSquareError_eq_add_regressionFunction`, `exists_isTargetFunction`, `integral_norm_sub_sq_le_leastSquareError_sub` (`SampleError.lean`)
  - `exists_measurable_ermSelector`, `ermSelector`, `measurable_ermSelector`, `ermSelector_isEmpiricalTarget` (`ErmSelector.lean`)
  - `measureReal_integral_norm_sub_sq_le_ge` (`ErmConcentration.lean`)
  - `regressionFunction_socialLearningMeasure_ae_eq`, `isTargetFunction_oneStepIdealCont` (`SocialLearningTarget.lean`)
- **Main Stochastic Convergence Theorem & Asymptotic Corollary (Section 3.5)**:
  - `main_theorem_additive`, `main_theorem`, `main_theorem_ermSelector`, `tendsto_minimalSampleSize_atTop`, `minimalSampleSize_le_of_hasCoveringExponent`, `asymptotic_convergence_prob_tendsto_one`, `asymptotic_convergence_iSup_lim_eq_one` (`MainResult.lean`)
