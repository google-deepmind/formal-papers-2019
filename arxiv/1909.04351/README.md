# Subgradient Averaging for Multi-Agent Optimisation with Different Constraint Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Licio Romao, Kostas Margellos, Giuseppe Notarstefano, and Antonis Papachristodoulou, *Subgradient averaging for multi-agent optimisation with different constraint sets* (`arXiv:1909.04351v2`).

## Formalization Notes

The notes below record factual statement and proof discrepancies identified while formalizing Licio Romao, Kostas Margellos, Giuseppe Notarstefano, and Antonis Papachristodoulou, *Subgradient averaging for multi-agent optimisation with different constraint sets* (`arXiv:1909.04351v2`), together with the corresponding Lean counterexamples and amended statements in `Papers.arxiv_1909_04351`.

### 1. Proposition 1 and Appendix 7.3 Gradient Computations

- **Source location**: Section 2.2 (Proposition 1, `RMNP_19_round_1_arxiv.tex:255-261`) and Appendix 7.3 (Proof of Proposition 1, `RMNP_19_round_1_arxiv.tex:603-699`) of `arXiv:1909.04351v2`.
- **Note**:
  1. **Exact gradient values in Appendix 7.3**: For the quadratic objectives `f_i(x) = x^T Q x + q_i^T x + r_i` specified in Equation (3), Appendix 7.3 writes `\nabla f_1(\hat{x}_1^\star) = [12, -4]^T` at `\hat{x}_1^\star = [-1, 1]^T` and `\nabla f_2(\hat{x}_2^\star) = [13.68, -3.94]^T` at `\hat{x}_2^\star = [0.5, 2.5]^T`. Direct differentiation `\nabla f_i(x) = 2 Q x + q_i` instead yields `\nabla f_1(\hat{x}_1^\star) = [6.4, -1.2]^T` and `\nabla f_2(\hat{x}_2^\star) = [6.13, -2.06]^T`.
  2. **All-iterate invariance in Proposition 1**: Proposition 1 omits an initial condition for the dual state `z_i(0)` and asserts `x_1(k) = \hat{x}_1^\star` and `x_2(k) = \hat{x}_2^\star` for all `k`. For `z_i(0) = 0`, both agents move away from `\hat{x}_i^\star` at `k = 1` (`x_1(1) = [-1, 0.6]^T`, `x_2(1) = [0.5, 1.03]^T`). For `z_i(0) = \nabla f_i(\hat{x}_i^\star)`, agent 2 leaves `\hat{x}_2^\star` at `k = 1` (`x_2(1) = [0.5, 1.845]^T`) and at `k = 3` (`x_2(3) = [0.5, 8129 / (2000\sqrt{3})]^T`).
- **Lean counterexamples**: On the exact benchmark problem (`convexCompactProblem_ex1`):
  - `gradEx1_xHat_exact_vs_app73` (`BenchmarkExamples.lean`)
  - `prop1_literal_false_of_z0_zero` and `prop1_literal_false_of_z0_grad` (`Counterexample.lean`)
- **Amended statements**: `prop1_repaired_of_z0_zero` and `prop1_repaired_of_z0_grad` (`Counterexample.lean`) prove eventual trapping (`k ≥ 2` for `z(0) = 0`, and agent 1 for all `k` with agent 2 for `k ≥ 4` when `z_i(0) = \nabla f_i(\hat{x}_i^\star)`), confirming non-convergence of both agents to the unique global minimizer `x^\star = [0.5, 1]^T`.

### 2. Index Shift in Lemma 3(i)

- **Source location**: Appendix 7.4, Lemma 3(i) (`RMNP_19_round_1_arxiv.tex:719-728`) of `arXiv:1909.04351v2`.
- **Note**: The stated inequality mixes iterate index `k + 1` on the left-hand side with feasible-projection index `k` on the right-hand side:
  $$\sum_{i=1}^m \|x_i(k+1) - \bar{v}(k)\|_2 \leq \mu \sum_{i=1}^m \|x_i(k) - v(k)\|_2.$$
  When all agents start in consensus (`x_i(0) = v(0)`), the right-hand side equals `0` at `k = 0`, whereas the first projected subgradient step moves `x_i(1)` away from `\bar{v}(0)`, making the left-hand side strictly positive for every `μ : ℝ`.
- **Lean counterexample**: `lemma3_i_literal_counterexample` (`FeasibleProjection.lean`) exhibits a 2-agent 1-dimensional problem satisfying `ConvexCompactProblem`, `SubgradBoundOn`, `NetworkWeightAssump`, `IsIterateStepSize`, and `IsAlg1Trajectory` violating the mixed-index bound at `k = 0`.
- **Amended statements**: Matching the time index (`k` on both sides) yields `sum_norm_sub_feasibleAvg_le_sharp` (factor `(1 / ρ) * m * D + 1`) and `sum_norm_sub_feasibleAvg_le` (factor `(2 / ρ) * m * D + 1`) in `FeasibleProjection.lean`.

### 3. Individual vs. Total-Objective Subgradient Bound in Appendix 7.4

- **Source location**: Assumption 1(iii) (`RMNP_19_round_1_arxiv.tex:156-158`) and Appendix 7.4, proof of Lemma 4 (`RMNP_19_round_1_arxiv.tex:823-827`, `RMNP_19_round_1_arxiv.tex:868-876`, and Equation (38) at `RMNP_19_round_1_arxiv.tex:888-893`) of `arXiv:1909.04351v2`.
- **Note**: Assumption 1(iii) defines `L` as a uniform norm bound on `\partial f(x)` for the total objective `f = \sum_{i=1}^m f_i` over `\bigcup_{i=1}^m X_i`, whereas Appendix 7.4 treats the same constant `L` as a bound on individual local subgradients `g_i(z_i(k)) \in \partial f_i(z_i(k))` and individual Lipschitz differences `|f_i(z_i(k)) - f_i(\bar{v}(k+1))|` over `\mathrm{conv}(\bigcup_{j=1}^m X_j)` (also citing Lemma 1 item (iii), although Lemma 1 contains only items (i)–(ii)). Cancellation between summands can make `L = 0` for `totalObj f` while local `f_i` have nonzero subgradients.
- **Lean counterexamples**:
  - `sum_subgrad_bound_zero_individual_nonzero_witness` (`SubgradientsAndDomain.lean`) exhibits a valid `ConvexCompactProblem` (`X_0 = X_1 = [-1, 1]`, `f_0(x) = x`, `f_1(x) = -x`) where `totalObj f = 0` satisfies `SubgradBoundOn (totalObj f) (⋃ i, X i) 0`, yet `f_0` has a subgradient of norm `1` and variation `1`.
  - `eq38_literal_false_of_total_subgradBound` (`MainInequality.lean`) constructs an explicit 2-agent Algorithm 1 trajectory on this instance satisfying `ConvexCompactProblem`, `SubgradBoundOn (totalObj f) (⋃ i, X i) 0`, `NetworkWeightAssump`, and `IsIterateStepSize` that violates the one-step descent inequality (38) at `k = 0` for all `α_1, α_2` with `0 ≤ 1 - α_1 - α_2`.
- **Amended statements**: `exists_individual_subgradBoundOn_convexHull` (`SubgradientsAndDomain.lean`) proves from Assumption 1(i)–(ii) alone that an individual uniform bound `L_ind ≥ 0` on `\mathrm{conv}(\bigcup_j X_j)` always exists, and `alg1_step_ineq_individual`, `alg1_sum_ineq_individual`, `alg1_sum_ineq_auto`, and `lemma4_ii` (`MainInequality.lean`) derive the descent inequalities using `L_ind`.

### 4. Finite-Dimensional Norm-Equivalence Deduction in Appendix 7.5

- **Source location**: Appendix 7.5 (Proof of Theorem 1, `RMNP_19_round_1_arxiv.tex:959`) of `arXiv:1909.04351v2`.
- **Note**: The proof argues that convergence of `(\sum_{i=1}^m \|x_i(k) - x^\star\|_2^2)_{k}` implies convergence of `(\sum_{i=1}^m \|x_i(k) - x^\star\|_2)_{k}` by continuity of `\sqrt{\cdot}` and equivalence of norms on `\mathbb{R}^{n \times m}`. While norm equivalence bounds one norm above and below by positive multiples of another, convergence of one norm to a nonzero limit does not imply convergence of an equivalent norm.
- **Lean counterexample**: `norm_equiv_convergence_counterexample` (`BenchmarkExamples.lean`) constructs a sequence `Y : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1)` whose Frobenius norm is identically `1` (converging to `1`), while `\sum_i \|Y k i\|` alternates between `1` and `\sqrt{2}` and therefore does not converge.
- **Amended proof**: `theo1_convergence` (`Convergence.lean`) bypasses the intermediate norm-equivalence step and establishes `l = 0` directly on `\sum_i \|x k i - xStar\|^2` using the subsequence converging to `xStar`.

### 5. Vanishing Proof Weight `\alpha(0) = 0` in Appendix 7.6

- **Source location**: Appendix 7.6 (Proof of Theorem 2, Equations (48)–(49), `RMNP_19_round_1_arxiv.tex:1039-1060`) of `arXiv:1909.04351v2`.
- **Note**: Equations (48)–(49) choose `\alpha_1(r) = \alpha_2(r) = \alpha(r) = a(1 - 1/\sqrt{r + 1})` with `a = (1 - \beta_1)/2` and sum `c(r)^2 / \alpha(r)` over `r = 0, \dots, k`. At `r = 0`, `\alpha(0) = 0`, producing division by zero and violating `\alpha_1(0), \alpha_2(0) \in (0, 1)` in Lemma 4(ii).
- **Lean witness**: `sqrtStepSize_weight_zero_vs_pos` (`BenchmarkExamples.lean`) verifies on `sqrtStepSize 1` that `\alpha(0) = 0 \notin (0, 1)`, whereas `\alpha(r) \in (0, 1)` and `c(r)^2 / \alpha(r) \le (4 / a) c(r)^2` hold for all `r \ge 1`.
- **Amended proof**: `theo2_vhat_bounds` (`ConvergenceRate.lean`) sets constant positive weights `\alpha_1(r) = \alpha_2(r) = 1/8` and `\beta_1 = 1/2` in `alg1_sum_ineq_individual`, yielding an everywhere well-defined rate bound.

### 6. Two-Agent Guard (`2 ≤ m`) in Lemma 3(ii)

- **Source location**: Appendix 7.4, Lemma 3(ii) (`RMNP_19_round_1_arxiv.tex:729-737`) of `arXiv:1909.04351v2`.
- **Note**: For `m = 1`, the exponent `(m - 1) T` vanishes, making `1 - \eta^{(m-1)T} = 0` in the denominator of `\lambda = 2(1 + \eta^{-(m-1)T}) / (1 - \eta^{(m-1)T})` and in the reciprocal exponent of `q = (1 - \eta^{(m-1)T})^{1/((m-1)T)}`. Accordingly, `lemma3Lambda`, `lemma3Q`, and `norm_sub_consensusAvg_le_geom` (`Consensus.lean`) guard `2 ≤ m` (while for `m = 1`, consensus holds trivially with `x_1(k + 1) - v(k + 1) = 0`). All downstream results—Lemma 3(iii) (`weighted_sum_norm_sub_feasibleAvg_lt`), Proposition 2 (`prop2`), Theorem 1 (`theo1_convergence`), and Theorem 2 (`theo2_convergence_rate`)—hold for every `m ≥ 1` (`[NeZero m]`).

## Source & Attribution

- **Title**: *Subgradient averaging for multi-agent optimisation with different constraint sets*
- **Author(s)**: Licio Romao, Kostas Margellos, Giuseppe Notarstefano, Antonis Papachristodoulou
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1909.04351 (`arXiv:1909.04351v2`, submitted 2019-09-10, revised 2020-11-19); arXiv math.OC (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all theoretical definitions, standing assumptions, lemmas, propositions, main convergence theorems, and numerical problem classes in Sections 2–5 and Appendices 7.1–7.6 of `arXiv:1909.04351v2` inside `namespace Papers.arxiv_1909_04351`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero non-standard axioms.

Scope and conventions:
- **Iteration indexing**: Iterate indices use `k : ℕ` (`0`-based), so harmonic step sizes take the form `k ↦ η / (k + 1)` and square-root step sizes take the form `sqrtStepSize η k = η / √(k + 1)`.
- **Counterexamples & amended statements**: Source statement and proof discrepancies (including Proposition 1 all-iterate invariance in Section 2.2 and the mixed-index bound in Lemma 3(i) of Appendix 7.4) admit counterexamples on valid instances; both the literal disproofs and sharp amended theorems are formalized and documented in `## Formalization Notes`.
- **Numerical examples vs. simulation plots**: The analytical problem setups, convexity/compactness properties, subgradient bounds, trajectory existence, and convergence/rate theorems for Sections 5.1, 5.2, and 5.3 are formally proved; empirical simulation curves plotted in Figures 1–4 are outside the scope of symbolic theorem proving.

## Section-to-Module Mapping

| Paper Section / Result | Source Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 2.1 Problem setup, Assumptions 1–2 & quadratic-step projection | Eq. (1) (`RMNP_19_round_1_arxiv.tex:139-145`), Assumption 1 (`RMNP_19_round_1_arxiv.tex:150-161`), Assumption 2 (`RMNP_19_round_1_arxiv.tex:182-189`), Algorithm 1 (`RMNP_19_round_1_arxiv.tex:276-302`) | `ProblemDefs.lean` | `totalObj`, `feasibleSet`, `IsMinimizer`, `ConvexCompactProblem`, `SubgradBoundOn`, `InfOftenStronglyConnected`, `NetworkWeightAssump`, `eq_metricProj_iff_isMinOn_quad` |
| Sec. 2.1 Lemma 1 & App. 7.1 Compactness / Lipschitz | Lemma 1 (`RMNP_19_round_1_arxiv.tex:165-176`), Appendix 7.1 (`RMNP_19_round_1_arxiv.tex:521-532`) | `SubgradientsAndDomain.lean` | `convexHull_union_eq_simplex_sum`, `isCompact_convexHull_union`, `totalObj_lipschitzOn_feasibleSet`, `exists_minimizer_of_convexCompactProblem`, `exists_individual_subgradBoundOn_convexHull` |
| App. 7.2 Domain-distance regularity (Assumption 5 & Lemma 2) | Appendix 7.2 (`RMNP_19_round_1_arxiv.tex:534-598`), Assumption 5 (`RMNP_19_round_1_arxiv.tex:538-550`), Lemma 2 (`RMNP_19_round_1_arxiv.tex:572-574`) | `SubgradientsAndDomain.lean` | `erealSum`, `BoundedSubgradDomainAssump`, `bounded_subdifferential_of_domain_dist`, `subgradientImage_nonempty_and_bounded_of_domain_dist`, `boundedSubgradDomainAssump_witness`, `sum_subgrad_bound_zero_individual_nonzero_witness` |
| Sec. 2.2 & App. 7.3 Two-agent quadratic benchmark & modified dual averaging (Prop. 1) | Eqs. (2a)–(2b) (`RMNP_19_round_1_arxiv.tex:196-202`), Eq. (3) (`RMNP_19_round_1_arxiv.tex:235-246`), Proposition 1 (`RMNP_19_round_1_arxiv.tex:255-261`), Appendix 7.3 (`RMNP_19_round_1_arxiv.tex:603-699`) | `QuadraticBenchmark.lean`, `Counterexample.lean` | `fEx1`, `XEx1`, `convexCompactProblem_ex1`, `metricProj_eq_410`, `IsModDuchiTrajectory`, `prop1_literal_false_of_z0_zero`, `prop1_literal_false_of_z0_grad`, `prop1_repaired_of_z0_zero`, `prop1_repaired_of_z0_grad` |
| Sec. 3.1 Algorithm 1 trajectories, step sizes & running averages | Algorithm 1 (`RMNP_19_round_1_arxiv.tex:276-302`), Assumption 3 (`RMNP_19_round_1_arxiv.tex:312-319`), Assumption 4 (`RMNP_19_round_1_arxiv.tex:339-342`), Eq. (4) (`RMNP_19_round_1_arxiv.tex:345-348`) | `Defs.lean` | `IsAlg1Trajectory`, `isAlg1Trajectory_step4_iff_isMinOn`, `IsModDuchiTrajectory`, `IsIterateStepSize`, `IsIterateStepSize.pos`, `sqrtStepSize`, `consensusAvg`, `alg1Error`, `runningAvg` |
| App. 7.4 Lemma 3(i) Feasible projections & index-shift repair | Appendix 7.4, Eqs. (20)–(22) (`RMNP_19_round_1_arxiv.tex:704-717`), Lemma 3(i) (`RMNP_19_round_1_arxiv.tex:719-728`) | `FeasibleProjection.lean` | `feasibleAvg`, `feasibleAvg_mem_feasibleSet`, `lemma3_i_literal_counterexample`, `sum_norm_sub_feasibleAvg_le_sharp`, `sum_norm_sub_feasibleAvg_le` |
| App. 7.4 Lemma 3(ii)–(iii) Geometric consensus decay | Appendix 7.4, Lemma 3(ii)–(iii) (`RMNP_19_round_1_arxiv.tex:729-749`) | `Consensus.lean` | `lemma3Lambda`, `lemma3Q`, `norm_sub_consensusAvg_le_geom`, `weighted_sum_norm_sub_feasibleAvg_lt` |
| App. 7.4 Lemma 4 & App. 7.5 Lemma 5 Supermartingale & descent inequalities | Lemma 4 (`RMNP_19_round_1_arxiv.tex:756-776`), Eqs. (23)–(24) (`RMNP_19_round_1_arxiv.tex:761-772`), Eq. (38) (`RMNP_19_round_1_arxiv.tex:888-893`), Lemma 5 (`RMNP_19_round_1_arxiv.tex:931-937`) | `MainInequality.lean` | `supermartingale_convergence`, `alg1_one_step_ineq`, `lemma4_i`, `eq38_literal_false_of_total_subgradBound`, `alg1_step_ineq_individual`, `alg1_sum_ineq_individual`, `alg1_sum_ineq_auto`, `lemma4_ii` |
| App. 7.4 Prop. 2 & Sec. 3.2.1 Theorem 1 Iterate convergence | Proposition 2 (`RMNP_19_round_1_arxiv.tex:900-909`), Theorem 1 (`RMNP_19_round_1_arxiv.tex:323-329`), Appendix 7.5 (`RMNP_19_round_1_arxiv.tex:926-971`) | `Convergence.lean` | `prop2_i`, `prop2_ii`, `prop2_iii`, `prop2`, `theo1_convergence`, `theo1_convergence_of_infOften`, `theo1_convergence_eta_div` |
| Sec. 3.2.2 & App. 7.6 Step-size sums & Theorem 2 Convergence rate | Assumption 4 (`RMNP_19_round_1_arxiv.tex:339-342`), Eqs. (4)–(5) (`RMNP_19_round_1_arxiv.tex:345-384`), Theorem 2 (`RMNP_19_round_1_arxiv.tex:373-387`), Appendix 7.6 (`RMNP_19_round_1_arxiv.tex:973-1139`) | `StepSizeBounds.lean`, `ConvergenceRate.lean` | `stepSum_sqrtStepSize_ge`, `sum_range_sqrtStepSize_sq_le`, `tendsto_rate_bound_zero`, `theo2_i`, `theo2_i_bigO`, `theo2_i_tendsto`, `theo2_ii`, `theo2_iii`, `theo2_convergence_rate`, `theo2_of_infOften` |
| Sec. 3.1 & Sec. 5 Trajectory existence & network families | Algorithm 1 (`RMNP_19_round_1_arxiv.tex:276-302`), Assumption 2 (`RMNP_19_round_1_arxiv.tex:182-189`), Section 5 (`RMNP_19_round_1_arxiv.tex:404-509`) | `NetworkExamples.lean` | `exists_alg1Trajectory`, `completeAvgMatrix`, `networkWeightAssump_completeAvgMatrix`, `periodicCompleteMatrix`, `networkWeightAssump_periodicCompleteMatrix`, `infOftenStronglyConnected_lazyPeriodicFinThree`, `infOften_alg1_convergence` |
| Sec. 5.1–5.2 Quadratic convergence, formalization notes checks & robust regression | Section 5.1 (`RMNP_19_round_1_arxiv.tex:406-417`), Section 5.2 & Eq. (6) (`RMNP_19_round_1_arxiv.tex:426-455`) | `BenchmarkExamples.lean` | `ex1_alg1_convergence_rate`, `ex1_alg1_iterate_convergence`, `gradEx1_xHat_exact_vs_app73`, `norm_equiv_convergence_counterexample`, `sqrtStepSize_weight_zero_vs_pos`, `robustReg_convergence`, `robustReg_example2_30_4` |
| Sec. 5.3 Regularized `ℓ₂-ℓ₁` regression & joint witness | Section 5.3 & Eq. (7) (`RMNP_19_round_1_arxiv.tex:473-509`) | `Examples.lean` | `boxSet`, `regL2L1SymObj`, `regL2L1_convergence`, `regL2L1_example3_300_10`, `jointWitness_convexCompactProblem`, `jointWitness_convergence` |

## Verification

From this package directory:

```bash
lake build --no-ansi -q Papers_arxiv_1909_04351
```
