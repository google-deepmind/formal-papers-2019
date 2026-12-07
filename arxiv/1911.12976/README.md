# Learning and Planning for Time-Varying MDPs Using Maximum Likelihood Estimation (`arXiv:1911.12976`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two compiled statements in *Learning and Planning for Time-Varying MDPs Using Maximum Likelihood Estimation* (`arXiv:1911.12976`, 2021 JMLR revision) require minor corrections to hold as written under the paper's standing assumptions. Each discrepancy is accompanied below by a compiling Lean counterexample on genuine carriers and the repaired formalization.

### 1. Proposition 3 (`main.tex:219–222`): Missing Positive-Visit Hypothesis `#(s, a) > 0`

- **Compiled statement**:
  > *Let $\varepsilon_t = 0$ for all $t \in \mathbb{N}_0$. Then, $\tilde{P}^T(s, a, s', *) = \#(s, a, s') / \#(s, a)$ for all $s, s' \in S$, $a \in A$, $T \in \mathbb{N}_0$.*
- **Note**: When a state-action pair $(s, a)$ has never been visited before time $T$ ($\#(s, a) = 0$), the ratio $\#(s, a, s') / \#(s, a)$ is $0 / 0$ and the CCMLE negative log-likelihood objective does not depend on the distribution $\tilde{P}^T(s, a, \cdot, *)$. Consequently, any probability distribution on $S$ is both feasible and optimal at $(s, a)$, and for $|S| \ge 2$ the CCMLE at $(s, a)$ is non-unique (as the proof of Theorem 10 at `main.tex:872` later notes).
  *(Minor typographical note in Appendix A, `main.tex:685, 695`: the 0-indexed visit sum runs to $\#(s, a)$ rather than $\#(s, a) - 1$; when $\#(s, a) = 0$ the objective has zero terms for $(s, a)$.)*
- **Compiling counterexample (`CCMLE.lean`)**:
  - `Papers.arxiv_1911_12976.exists_ccmle_ne_zero_of_visitCount_zero` constructs `S = Fin 2`, `A = Unit`, `ε _ = 0`, `T = 1`, and the constant trajectory `σ _ = 0`, where `(1, ())` has `visitCount σ α 1 1 () = 0`, and exhibits two valid CCMLEs `P₁` and `P₂` with `P₁ 1 () 0 0 = 1` and `P₂ 1 () 0 0 = 0`.
  - `Papers.arxiv_1911_12976.exists_extendedCCMLE_of_zero_drift_visitCount_zero` proves that any probability distribution `q` on `S` is attained at an unvisited pair `(s, a)` by an extended CCMLE.
- **Amended formalization (`CCMLE.lean`)**:
  - `Papers.arxiv_1911_12976.ccmle_eq_empirical_of_zero_drift` and `Papers.arxiv_1911_12976.extendedCCMLE_eq_empirical_of_zero_drift` prove uniqueness and the exact formula `Ptilde s a s' t = transCount σ α T s a s' / visitCount σ α T s a` under the added guard `0 < visitCount σ α T s a`.

### 2. Section 6.4 (`main.tex:637`): Normalization Prefactor `2 / √π` vs `1 / √π`

- **Compiled statement**:
  > *where $O$ is a normal random variable with mean $\mathbb{E}[O] = d$ and variance $\sigma^2 = 1/2$. In other words,*
  > $$\mathbb{P}(o \mid d) = \sum_{n=-\infty}^{\infty} \int_{2n\pi + o - \pi/4 - d}^{2n\pi + o + \pi/4 - d} \frac{2}{\sqrt{\pi}} e^{-\omega^2}\, d\omega.$$
- **Note**: For $O \sim \mathcal{N}(d, 1/2)$, the shifted variable $\omega = O - d \sim \mathcal{N}(0, 1/2)$ has Gaussian density
  $$\frac{1}{\sqrt{2\pi (1/2)}} \exp\!\left(-\frac{\omega^2}{2(1/2)}\right) = \frac{1}{\sqrt{\pi}} e^{-\omega^2},$$
  with normalization factor $1 / \sqrt{\pi}$ rather than $2 / \sqrt{\pi}$. Because the intervals $[2n\pi + o - \pi/4 - d, 2n\pi + o + \pi/4 - d)$ for $o \in \{0, \pi/2, \pi, 3\pi/2\}$ and $n \in \mathbb{Z}$ partition $\mathbb{R}$, the displayed prefactor $2 / \sqrt{\pi}$ doubles the true probabilities so they sum to $2 \ne 1$ for every wind angle $d \in \mathbb{R}$ (and would double the single-step drift bound from `[0.01, 0.04]` at `main.tex:647` to `[0.02, 0.08]`).
- **Compiling counterexample (`WindFlow.lean`)**:
  - `Papers.arxiv_1911_12976.sum_paperWindDirProb_eq_two` evaluates the literal formula `paperWindDirProb o d` of `main.tex:637` and proves that for every `d : ℝ`, `∀ o, paperWindDirProb o d = 2 * windDirProb o d`, `∑ o : WindDir, paperWindDirProb o d = 2`, and `∑ o : WindDir, paperWindDirProb o d ≠ 1`.
- **Amended formalization (`WindFlow.lean`)**:
  - `Papers.arxiv_1911_12976.windDirProb` uses the true $\mathcal{N}(0, 1/2)$ density `gaussianPDFReal 0 (1 / 2) ω = (Real.sqrt Real.pi)⁻¹ * Real.exp (-(ω ^ 2))`, proves `sum_windDirProb_eq_one` and `isTVMDPKernel_windFlowKernel`, and confirms the paper's `[0.01, 0.04]` single-step drift bounds (`windDirProb_sub_abs_le`, `exists_windDir_sub_ge_001`) and `ε = 0.03` counterexample (`exists_windFlow_drift_gt_003`).

## Source & Attribution

- **Title**: *Learning and Planning for Time-Varying MDPs Using Maximum Likelihood Estimation*
- **Author(s)**: Melkior Ornik, Ufuk Topcu
- **Copyright**: Copyright © 2021 Melkior Ornik, Ufuk Topcu (retained under CC BY 4.0).
- **Source**: Journal of Machine Learning Research 22 (2021), Paper 20-006; https://arxiv.org/abs/1911.12976 (`arXiv:1911.12976v2`, revised 2021-02-08)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, optimization problems, theoretical results, and analytical simulation models of `arXiv:1911.12976` (revised 2021-02-08; JMLR 22 (2021), Paper 20-006) in Lean 4 (`namespace Papers.arxiv_1911_12976`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero extra axioms and zero `sorry`s.

- **Formalized results**:
  - **Problem formulation & trajectory space (Section 2)**: `IsTVMDPKernel`, `SatisfiesDriftBound`, `IsTimeInvariantKernel`, `IsEventuallyTimeInvariantKernel`, `HistoryPolicy`, `StationaryPolicy`, canonical Ionescu–Tulcea trajectory measure `tvmdpTrajMeasure`, visit/transition counters `#(s,a)` and `#(s,a,s')`, Eq. (1) martingale LLN (`ae_tendsto_empirical_freq_timeInvariant`), and Problems 1–2 (`expectedAvgRewardLimInf`, `IsOptimalControlPolicy`).
  - **CCMLE & asymptotic/finite-time theory (Section 3, Appendix A)**: Eq. (3)–(4) equivalence (`isCCMLE_iff_isLikelihoodMaximizer`), compactness and existence (`exists_isCCMLE`, `exists_isExtendedCCMLE`, `exists_isAugmentedCCMLE`), Proposition 3 (`ccmle_eq_empirical_of_zero_drift` for `#(s,a) > 0` plus `exists_ccmle_ne_zero_of_visitCount_zero` when `#(s,a) = 0`), Theorem 4 (`ae_tendsto_ccmle_eti`), Theorem 5 (`ccmle_eq_one_of_deterministic_after`, `ae_ccmle_eq_one_of_deterministic_after`), and forgetful CCMLE agreement (`forgetfulCCMLE_eq_one_of_deterministic_after`).
  - **Estimation uncertainty & polytopes (Section 4, Appendix A)**: Lemma 6 (`isCCMLE_eq_on_observed`, `ccmle_unique_on_visits`), Eq. (5) & Theorem 7 (`isPolytope_ccmleSet`, `isCompactPolyhedron_ccmleSet`, `isPolytope_ccmleSlicePolytope`, `isPolytope_augmentedSlicePolytope`), Definition 8 (`ccmleUncertainty`), Remark 9 (`ccmleUncertainty_le_sqrt_two`, `ccmleSensitivity_eq_extremePoints`, `ccmleUncertainty_eq_extremePoints`), Theorem 10 (`ccmleUncertainty_zero_drift_bounds`), and Remark 11 (`ae_tendsto_ccmleUncertainty_zero_of_eti`).
  - **Control policy design & Section 6 models (Sections 5–6)**: existence of finite-horizon optimal learning and exploration-bonus control policies (`exists_isGreedyOneStepLearningAction`, `exists_isHorizonLearningPolicy`, `exists_isExplorationBonusPolicy`), Section 6.1 patrol gridworld TVMDP with Theorem 4/5/Remark 11 instantiations (`patrolKernel`, `patrolKernel_ae_tendsto_ccmle`, `patrolKernel_finite_time_recovery`), Section 6.2 periodic two-state TVMDPs, Eq. (9) drift bound (`periodicDriftBound`), and `√2` two-outcome uncertainty scaling (`ccmleUncertainty_fin2_eq_sqrt_two_mul_switchUncertainty`), Section 6.3 multi-armed bandit TVMDP with `2.5×` and `6.5×` drift margins (`satisfiesDriftBound_mabTVMDPKernel`, `mabTVMDPKernel_arm5_drift_le`), and Section 6.4 pilot-balloon wind flow TVMDP with Gaussian rounding probabilities, `[0.01, 0.04]` drift proofs, `ε = 0.05` validity, and `ε = 0.03` counterexample (`WindFlow.lean`).
- **Simulation plots & tables**: Figures 2–3, 5, and 7–9 and Tables 1–3 in Section 6 report empirical averages from stochastic numerical simulation runs rather than mathematical theorems; the underlying TVMDP models, analytical bounds, and theoretical guarantees for all four simulation domains are proved in `Simulations.lean` and `WindFlow.lean`, while sampled simulation curve data itself is empirical.
- **Source discrepancies**: Two statement discrepancies in the manuscript are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_1911_12976/Defs.lean) | TVMDP kernels, drift bounds, policies, Ionescu–Tulcea `tvmdpTrajMeasure`, counters, CCMLE |
| [`UncertaintyDefs.lean`](Papers/arxiv_1911_12976/UncertaintyDefs.lean) | Extended/augmented CCMLEs, slice polytopes, uncertainty `U^t_{σ,α}(s,a)`, Section 5 objectives |
| [`CCMLE.lean`](Papers/arxiv_1911_12976/CCMLE.lean) | Eq. (3)–(4) equivalence, attainment, Proposition 3 + `#(s,a)=0` counterexample, Theorem 5, forgetful CCMLE |
| [`AsymptoticETI.lean`](Papers/arxiv_1911_12976/AsymptoticETI.lean) | Martingale LLN (Eq. (1)), Hellinger–KL bound, Theorem 4 (ETI consistency), Remark 11 (`U^T → 0`) |
| [`Uncertainty.lean`](Papers/arxiv_1911_12976/Uncertainty.lean) | Lemma 6, Eq. (5) & Theorem 7 (polytopes), Remark 9 (vertices & `√2`), Theorem 10, non-vacuity witness |
| [`Simulations.lean`](Papers/arxiv_1911_12976/Simulations.lean) | Section 5 policy existence and Sections 6.1–6.3 TVMDP models, bounds, scaling, instantiations |
| [`WindFlow.lean`](Papers/arxiv_1911_12976/WindFlow.lean) | Section 6.4 pilot-balloon Gaussian rounding TVMDP, `[0.01, 0.04]` drift bounds, `0.03` & `2/√π` counterexamples |

## Verification

Verified on a single frozen commit under Lean `v4.36.0`:

- `lake build --no-ansi -q Papers_arxiv_1911_12976`
- `lake exe runLinter --no-build Papers.arxiv_1911_12976.Defs ... Papers.arxiv_1911_12976.WindFlow`
- `lake exe module-system Papers.arxiv_1911_12976`
- `lake exe axioms --module Papers.arxiv_1911_12976.Defs ... --module Papers.arxiv_1911_12976.WindFlow`
