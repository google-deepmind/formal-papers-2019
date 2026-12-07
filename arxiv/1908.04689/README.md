# Efficient Resource Allocation for Mobile-Edge Computing Networks with NOMA: Completion Time and Energy Minimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical models, optimization formulations, lemmas, theorems, and algorithms from Zhaohui Yang, Cunhua Pan, Jiancao Hou, and Mohammad Shikh-Bahaei, `arXiv:1908.04689v1`.

## Formalization Notes

All references below are to the compiled LaTeX source `NOMA_MEC_long_arxiv.tex` (`arXiv:1908.04689v1`). For each item, the formalization provides a compiling counterexample on a valid `MECNetwork` satisfying all standing assumptions alongside the exact amended theorem.

### 1. Lemma 1: Binding Strong-User Power Cap (Problem (11), lines 335–356; Appendix A Footnote 2, line 985)

- **Compiled statement**: Lemma 1 states unconditionally that original Problem `(10)` is equivalent to the rate-relaxed transformed Problem `(11)`. Appendix A Footnote 2 notes that increasing `p_{i,j-1}` assumes the stronger user's maximal transmit power cap `P_{i,j-1}` is large enough not to bind.
- **Note**: If a stronger user's maximal power cap binds (`p_{i,j-1}^* = P_{i,j-1}`), reducing excess rate on a weaker user while maintaining SIC feasibility may require exceeding `P_{i,j-1}`. Consequently, Problem `(11)` can attain a strictly smaller completion time `T` and strictly lower objective value than every feasible point of Problem `(10)`.
- **Counterexample and formalization**:
  - `lemma1_counterexample_binding_maxPower` (`OptimalEquivalence.lean`) constructs a valid two-user network (`0 < ω < 1`, strictly decreasing channel gains) where `pt9 ∈ transformedFeasibleSet net` satisfies `pt9.T < 1 < pt8.T` and `transformedObjective net pt9 < originalObjective net pt8` for every `pt8 ∈ originalFeasibleSet net`.
  - Unconditional equivalence holds between `originalFeasibleSet` and the equality-constrained formulation `transformedEqFeasibleSet` (`lemma1_eq_optimal_equivalence` in `EquivalenceAndConvexity.lean`), while equivalence with `transformedFeasibleSet` holds under `0 < ω < 1`, strictly decreasing channel gains, and non-binding strong-user power caps on active groups at optimality (`lemma1_tail_rate_eq_at_optimum`, `lemma1_optimal_equivalence_of_nonbinding`, inhabited jointly by `lemma1_nonbinding_witness` in `OptimalEquivalence.lean`).

### 2. Lemma 3: Offloading Latency Equality When `d_{ij}^* = 0` (Eq. (12), lines 388–395; Appendix B, lines 993–1000)

- **Compiled statement**: Lemma 3 asserts that Eq. `(12)`, `τ_i^* / x_i^* + C_{ij} d_{ij}^* / f_{ij}^* = T^*`, holds at optimality for every `(i, j)`.
- **Note**: When user `(i, j)` performs no offloading (`d_{ij}^* = 0`) and `τ_i^* / x_i^* < T^*`, the edge computation term `C_{ij} d_{ij}^* / f_{ij}^*` vanishes for all `f_{ij} > 0`, so no choice of `\bar f_{ij}` yields equality.
- **Counterexample and formalization**:
  - `lemma3_counterexample_zero_offload` (`EquivalenceAndConvexity.lean`) exhibits a valid two-user network and global minimizer `pt0` where `τ_i^* / x_i^* + C_{ij} d_{ij}^* / f' ≠ T^*` for every `f' : ℝ`.
  - `lemma3_exists_optimal_offload_latency_eq` proves that `tightenCloudAlloc` produces an optimal feasible solution achieving offloading latency equality for all users with `0 < d_{ij}^*`, and `lemma3_offload_latency_eq_of_tight_cloudCap` establishes equality for `0 < d_{ij}^*` at the given optimal point whenever the tightened cloud demand saturates `F`.

### 3. Lemma 4: Zero-Offloading Root Absence for Eq. (16) in Problem (13) (Eqs. (15)–(16), lines 408–438; Appendix C)

- **Compiled statement**: For Subproblem `(13)`, Lemma 4 gives Eq. `(15)`, `f_{ij}^* = C_{ij} d_{ij} x_i / (T^* x_i - T_i)` and `T^* = max\{\bar T, \tilde T\}`, where `\tilde T` solves Eq. `(16)`, `∑_{i,j} C_{ij} d_{ij} x_i / (\tilde T x_i - T_i) = F`.
- **Note**: When `d_{ij} = 0` for all `(i, j)`, the left-hand side `cloudAllocSum net d x p T` of Eq. `(16)` equals `0 ≠ F` (since `F > 0`), so no solution `\tilde T` exists; `(τ = 0, f = 0, T = \bar T)` is optimal directly.
- **Counterexample and formalization**:
  - `lemma4_zero_offload_counterexample` (`SubproblemsAndIterative.lean`) gives a concrete valid multi-group network and global minimizer where `0 < F` and `d = 0` so no `\tilde T` solves `cloudAllocSum = F`.
  - `exists_unique_tildeT` and `subproblemTauFT_optimal_of_pos_offload` prove existence, uniqueness, and optimality when `∃ i j, 0 < d_{ij}`, while `subproblemTauFT_optimal_of_zero_offload` covers `∀ i j, d_{ij} = 0`.

### 4. Section III-B Pure-Local Upper Bracket (`T_{\max}`, lines 521–526)

- **Compiled statement**: Line 522 states that for `T > T_{\max}`, Problem `(10)` is feasible by setting `d_{ij} = x_i = t_i = f_{ij} = p_{ij} = 0`, and lines 523–525 treat `(0, T_{\max})` as an open bracket containing `T^*`.
- **Note**: Setting `x = 0` violates `∑_{i=1}^N x_i = 1`; moreover, when `P_{ij} = 0` and `T_{\max} > 0`, the optimal completion time is the closed right endpoint `T^* = T_{\max}`.
- **Counterexample and formalization**:
  - `not_isOriginalFeasible_zero_x` (`MinCompletionTime.lean`) proves `x = 0` is infeasible; `opt_T_eq_maxPureLocalTime_of_zero_maxPower` proves `T^* = T_{\max}` when `maxPower = 0`.
  - `exists_isOriginalFeasible_of_ge_maxPureLocalTime` establishes feasibility on `[maxPureLocalTime, ∞)` via `x_i = 1 / N` for `0 < N`.

### 5. Theorem 1: Cloud-Sum Index Limit and `T_{ij} > 0` Root Equation (Eq. (20d), line 574; Eq. (22), line 586)

- **Compiled statements**:
  1. Constraint `(20d)` prints `∑_{i=1}^N ∑_{j=1}^2 f_{ij} ≤ F` (two-user specialization limit `2` instead of `M_i`).
  2. Equation `(22)` defines `T_{ij}` implicitly as a positive root for every user `(i, j)`.
- **Note**:
  1. When `M_i > 2` (whereas `(19e)`, `(24)`, and Appendix F line 1303 all sum up to `M_i`), capping `j` at `2` omits `f_{i3}` and breaks equivalence with Set `(19)`.
  2. Equation `(22)` requires both `0 < D_{ij}` and `0 < P_{ij}`: whenever `D_{ij} = 0 < P_{ij}` (which arises on bisection sub-intervals where `T ≥ C_{ij} R_{ij} / F_{ij}` for one user while another user has `D_{i'j'} > 0`), the right-hand side of `(22)` vanishes for all `T_{ij} > 0`, so no root `T_{ij} > 0` exists; conversely, if `P_{ij} = 0 < D_{ij}`, the left-hand side vanishes while the right-hand side is strictly positive for all `T_{ij} > 0`.
- **Counterexample and formalization**:
  - `not_equiv_twoUserCloudCap_of_threeUsers` (`MinCompletionTime.lean`) disproves the two-user cloud-sum truncation for `M_0 = 3`, while `timeFeasibleTP_iff_timeFeasibleXF` assumes `∀ i j, 0 < net.maxPower i j` and proves full `Fin (M i)` equivalence.
  - `not_exists_pos_nomaRequiredPower_eq_of_zero` and `exists_heterogeneous_zero_minOffloadData` exhibit the absent positive root when `D_{ij} = 0 < P_{ij}`; `minUserTime` sets `T_{ij} = 0` for `D_{ij} = 0` and uses the unique positive root (`existsUnique_pos_nomaRequiredPower_eq`) when `0 < D_{ij}` and `0 < P_{ij}`.

### 6. Lemma 6: Strict Inequality `∑_i \bar T_i < T` and Zero-Offloading Guard (Eqs. (23)–(24), lines 595–608; Appendix F, lines 1322–1375)

- **Compiled statement**: Lemma 6 asserts that Set `(20)` is non-empty iff Eq. `(23)`, `∑_{i=1}^N \bar T_i ≤ T`, and Eq. `(24)`, `minCloudCapDemand ≤ F`, hold.
- **Note**:
  1. When some user must offload (`∃ i j, 0 < D_{ij}`), feasibility of `(20b)` forces `∑_{i=1}^N \bar T_i < T` strictly; at equality `∑_{i=1}^N \bar T_i = T`, Eq. `(23)` holds (`∑_i \bar T_i = T ≤ T`) while Eq. `(24)` has strictly positive numerator `(∑_i \sqrt{\bar T_i ∑_j C_{ij} D_{ij}})^2 > 0` over vanishing denominator `T(T - ∑_i \bar T_i) = 0` (leaving Eq. `(24)` undefined in `ℝ`), and Set `(20)` and `IsCompletionTimeFeasible net T` are empty.
  2. When `D_{ij} = 0` for all `(i, j)` and `T = 0`, Eq. `(24)` again has vanishing denominator `T(T - ∑_i \bar T_i) = 0` and `C_{ij} D_{ij} / T = 0 / 0`, whereas `T = 0` is feasible directly via `(d = 0, x_i = 1 / N, t = 0, f = 0, p = 0)`.
- **Counterexample and formalization**:
  - `not_equiv_literal_lemma6_of_eq_sum_barT` (`MinCompletionTime.lean`) constructs a valid single-user network (`0 < R, 0 < P, 0 < F, ω = 1`) at `T = 1` with `0 < minOffloadData net 1 0 0`, `∑_i minGroupTime net 1 i = 1` (saturating Eq. `(23)`), strictly positive first-term numerator over vanishing denominator `1 * (1 - ∑_i minGroupTime net 1 i) = 0` in Eq. `(24)`, and `¬ IsCompletionTimeFeasible net 1`.
  - `timeFeasibleXF_minGroupTime_nonempty_iff` and `isCompletionTimeFeasible_iff_closedForm` state the exact equivalence as `(∀ i j, D_{ij} = 0) ∨ (∑_i \bar T_i < T ∧ minCloudCapDemand ≤ F)`.

### 7. Algorithm 2 Step 3 Lower-Bracket Update (line 623)

- **Compiled statement**: In the infeasible branch of Step 3, Algorithm 2 reads `set T = T_{\min}` instead of `set T_{\min} = T`.
- **Note**: Leaving `T_{\min}` unchanged stalls the bisection bracket `(T_{\min}, T_{\max})` rather than updating `T_{\min} ← T` as described in lines 524–526.
- **Counterexample and formalization**: `literal_alg2_step3_stalls` (`MinCompletionTime.lean`) verifies the stall, while `bisectionStep`, `bisectionIter_converges`, and `algorithm2_converges_to_opt_T` formalize the intended update converging at rate `maxPureLocalTime / 2 ^ k`.

### 8. Lemma 7: Strict Maximal-Time Optimality Hypotheses (Problem (25), lines 706–708; Appendix H, lines 1558–1575)

- **Compiled statement**: Lemma 7 states unconditionally for Problem `(25)` that `∑_{i=1}^N τ_i^* = T^*`. Appendix H decreases `q_{11}^*` by `κ_2 > 0` to strictly reduce `(1 - ω) ∑ q_{ij}`.
- **Note**: Strictly improving `(1 - ω) ∑ q_{ij}` requires both `ω < 1` and at least one active offloaded bit (forcing some `q_{i₀ j₀}^* > 0`, where perturbation applies at the first positive-energy user `j₀` of an active group `i₀` when `q_{11}^* = 0`). When `ω = 1` or `d^* = 0`, optimal points with `∑_i τ_i^* < T^*` exist.
- **Counterexample and formalization**:
  - `lemma7_counterexample_zero_offload` (valid network with `0 < ω < 1`, `d^* = 0`) and `lemma7_counterexample_omega_eq_one` (valid network with `ω = 1`, `0 < d^*`) in `InfiniteCloudCapacity.lean` construct global minimizers satisfying `∑_i τ_i^* < T^*`.
  - `lemma7_exists_optimal_sum_tau_eq_T` shows that an optimal solution with `∑_i τ_i^* = T^*` always exists when `0 < N`, and `lemma7_sum_tau_eq_T_at_optimum` proves every optimal solution satisfies `∑_i τ_i^* = T^*` when `ω < 1` and `∃ i j, 0 < d_{ij}^*`.

## Source & Attribution

- **Title**: *Efficient Resource Allocation for Mobile-Edge Computing Networks with NOMA: Completion Time and Energy Minimization*
- **Author(s)**: Zhaohui Yang, Cunhua Pan, Jiancao Hou, Mohammad Shikh-Bahaei
- **Copyright**: Copyright © 2019 Zhaohui Yang, Cunhua Pan, Jiancao Hou, Mohammad Shikh-Bahaei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.04689 (`arXiv:1908.04689v1`); arXiv cs.IT (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Scope**: All analytical definitions, optimization problems, lemmas (Lemmas 1–7), theorems (Theorems 1–2), dual/KKT derivations (Appendices A–H), and convergence guarantees (Algorithms 1–2) in `NOMA_MEC_long_arxiv.tex` (`arXiv:1908.04689v1`), together with concrete multi-group non-vacuity checks and formal counterexamples documenting compiled boundary/statement discrepancies in `## Formalization Notes`. Section IV empirical simulation plots (Figures 4–9) are experimental figures outside theorem-proving scope; system diagrams (`sys1.eps`, `sys2_5.eps`, `strcuter.eps`) were checked against the formalized model.

## Module Map

All six submodules live under `Papers/arxiv_1908_04689/` in `namespace Papers.arxiv_1908_04689`:

- [`Papers/arxiv_1908_04689/Defs.lean`](Papers/arxiv_1908_04689/Defs.lean): Network validity (`MECNetwork.IsValid`), local execution energy and latency, NOMA-TDMA Shannon rate and SIC tail sum-rate, original problem `(10)`, transformed problem `(11)`, block subproblems `(13)` and `(17)`, completion-time feasibility sets `(19)` and `(20)`, bisection step dynamics, and infinite-cloud problem `(25)`.
- [`Papers/arxiv_1908_04689/EquivalenceAndConvexity.lean`](Papers/arxiv_1908_04689/EquivalenceAndConvexity.lean): SIC sum-rate telescoping (`sum_shannonRate_eq_tailSumRate`), Abel-summation power reconstruction (`exactNomaPower`, `sum_exactNomaPower_le`), equality-constrained Lemma 1 equivalence (`lemma1_eq_optimal_equivalence`), block convexity Lemma 2 (`lemma2_convex_sliceDXPSet`, `lemma2_convexOn_sliceDXPObjective`, `lemma2_convex_sliceTauFTSet`, `lemma2_convexOn_sliceTauFTObjective`), and Lemma 3 offloading latency tightening (`tightenCloudAlloc`, `lemma3_exists_optimal_offload_latency_eq`, `lemma3_counterexample_zero_offload`).
- [`Papers/arxiv_1908_04689/OptimalEquivalence.lean`](Papers/arxiv_1908_04689/OptimalEquivalence.lean): Compactness attainment (`exists_isMinOn_transformedFeasibleSet`), Lemma 1 relaxed equivalence (`lemma1_optimal_equivalence`, `lemma1_tail_rate_eq_at_optimum`, `lemma1_optimal_equivalence_of_nonbinding`), non-binding power-cap witness (`lemma1_nonbinding_witness`), and binding-cap counterexample (`lemma1_counterexample_binding_maxPower`).
- [`Papers/arxiv_1908_04689/SubproblemsAndIterative.lean`](Papers/arxiv_1908_04689/SubproblemsAndIterative.lean): Closed-form `(τ, f, T)` subproblem Lemma 4 (`exists_unique_tildeT`, `subproblemTauFT_optimal_of_pos_offload`, `subproblemTauFT_optimal_of_zero_offload`, `lemma4_zero_offload_counterexample`), Appendix D Lagrangian weak duality, KKT tail-signal recursion, and primal `(d, x)` closed-form updates, plus Algorithm 1 monotone objective convergence (`algorithm1_objective_antitone`, `algorithm1_objective_converges`, `exists_algorithm1Trajectory`).
- [`Papers/arxiv_1908_04689/MinCompletionTime.lean`](Papers/arxiv_1908_04689/MinCompletionTime.lean): Completion-time minimization (`ω = 1`), Lemma 5 threshold dichotomy (`minCompletionTime_threshold_dichotomy`, `exists_isOriginalFeasible_of_ge_maxPureLocalTime`), Theorem 1 recursive NOMA power inversion and reduced convex set (`noma_rate_eq_iff_nomaRequiredPower`, `existsUnique_pos_nomaRequiredPower_eq`, `timeFeasibleTP_iff_timeFeasibleXF`, `convex_timeFeasibleXF`), Lemma 6 closed-form feasibility (`timeFeasibleXF_nonempty_iff`, `isCompletionTimeFeasible_iff_closedForm`), Algorithm 2 bisection convergence (`bisectionIter_converges`, `algorithm2_converges_to_opt_T`), and boundary counterexamples (`not_isOriginalFeasible_zero_x`, `opt_T_eq_maxPureLocalTime_of_zero_maxPower`, `not_equiv_twoUserCloudCap_of_threeUsers`, `not_exists_pos_nomaRequiredPower_eq_of_zero`, `not_equiv_literal_lemma6_of_eq_sum_barT`, `literal_alg2_step3_stalls`).
- [`Papers/arxiv_1908_04689/InfiniteCloudCapacity.lean`](Papers/arxiv_1908_04689/InfiniteCloudCapacity.lean): Theorem 2 infinite cloud capacity equivalence and joint perspective concavity/convexity (`theorem2_infiniteCloud_optimal_equivalence`, `concaveOn_perspectiveThroughput`, `theorem2_convex_infiniteCloudFeasibleSet`, `theorem2_convexOn_infiniteCloudObjective`), Lemma 7 maximal-time optimality (`strictMonoOn_auxRateFun`, `lemma7_exists_optimal_sum_tau_eq_T`, `lemma7_sum_tau_eq_T_at_optimum`), sharpness counterexamples (`lemma7_counterexample_zero_offload`, `lemma7_counterexample_omega_eq_one`), and two-group four-user joint satisfiability benchmark (`intendedBenchmarkNet_joint_satisfiability`).
- `## Formalization Notes`: Compiled statement discrepancies in `arXiv:1908.04689v1`, formal counterexamples, and amended theorems.
