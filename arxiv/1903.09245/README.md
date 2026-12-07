# Trainable Time Warping: Aligning Time-Series in the Continuous-Time Domain (`arXiv:1903.09245`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, continuous- and discrete-time signal
identities, DTW warping-constraint analyses, backward gradient derivations, and
computational-complexity bounds of **Trainable Time Warping (TTW)** (`arXiv:1903.09245`),
proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Trainable Time Warping: Aligning Time-Series in the Continuous-Time Domain*
- **Author(s)**: Soheil Khorram, Melvin G McInnis, Emily Mower Provost
- **Copyright**: Copyright © 2019 Soheil Khorram, Melvin G McInnis, Emily Mower Provost (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.09245 (`arXiv:1903.09245v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Structure

All mathematical definitions, derivations, and complexity claims in Sections 2 and 3 of
`main.tex` (Equations (1)–(14)) are formalized in `namespace Papers.arxiv_1903_09245` on
top of reusable `Mathlib` and `PaperLib` carriers (`PaperLib.SincInterpolation` and
`PaperLib.DynamicTimeWarping`). Section 4 (`main.tex:306-391`) reports empirical UCR
time-series benchmark evaluations and plots and carries no additional theorem obligations.

- **`Papers/arxiv_1903_09245.lean`**: Top-level umbrella re-exporting all paper modules.
- **`Papers/arxiv_1903_09245/SincWarping.lean`**: Definitions and proofs for Sections 2,
  3.1, 3.2, and 3.3 (Equations (1)–(10) and (13)), including Bellman path-optimality of
  `dtwDistance` (`isLeast_dtwDistance`), unique MSE optimality of `centroidSignal`
  (`withinGroupMSE_le_candidate_iff`), exact sample reproduction
  (`sincInterpSignal_eval_sample`), continuous-time shift and Lebesgue sinc-filter
  convolution (`shiftedContSignal_eq_shiftedContSeries`,
  `contSincFilterConvNormalized_eq_shiftedContSignal`), uniform-sampling reduction to
  Equation (7) and integer-shift equivalence with discrete Dirac-delta shifting
  (`shiftedSincDiscreteAlign_intCast_eq_diracShiftAlign`), exact floor-window support
  reduction (`rectWindowSincWarp_eq_Icc_floor`), global continuity of `windowedSincEval`
  (`continuous_windowedSincEval`), `𝒪(1 / W)` truncation error bounds
  (`abs_idealSincWarp_sub_windowedSincWarp_le`), and warped-signal derivatives
  (`hasDerivWithinAt_Ici_windowedSincEval`, `hasDerivAt_windowedSincEval_of_ne_floor`).
- **`Papers/arxiv_1903_09245/ConstraintsAndGradients.lean`**: Definitions and proofs for
  Sections 3.4 and 3.5 (Equations (11)–(14)), including $C^\infty$ smoothness of
  `dstContCurve`, endpoint boundary guarantees `τ_n[1] = 1` and `τ_n[T] = T` of Equation (11)
  (`satisfiesBoundaryConditions_dstWarp`), strict monotonicity on `∑_k |a_k^n| < 1 / 2`
  (`isStrictMonotoneWarp_dstWarp_of_l1_lt`), cumulative-maximum monotonicity enforcement
  (`isMonotoneWarp_enforceMonotonicity`, `enforceMonotonicity_le_of_monotone`), exact
  variance-cancellation and matrix chain-rule factorization
  `∂𝒟 / ∂A = (∂𝒟 / ∂𝒯) × (∂𝒯 / ∂A)` (`hasDerivAt_ttwIdealLoss_param`,
  `hasDerivAt_ttwForwardLoss_param`), Adam stationarity on synchronized inputs
  (`ttwStep_fixedPoint_of_synchronized`), exponential-vs-quadratic-vs-linear complexity
  bounds (`two_pow_le_multiSeqDTWCells`, `windowedSincTapEvals_lt_idealSincTapEvals`,
  `ttw_time_and_space_complexity_bounds`), and the unconditional joint-hypothesis witness
  `nonvacuity_ttw_forward_backward_pipeline`.

## Formalization Notes

Three minor compiled-source clarifications in `arXiv:1903.09245` are recorded together with
both concrete standard-Lean-axioms counterexamples to the unguarded literal formulas and
sharp repaired theorems:

1. **Sampling-period factor in continuous-time sinc convolution (`main.tex:168-184`, Equation (6), `arXiv:1903.09245`)**:
   Under standard Lebesgue convolution on `ℝ`, convolving `sincInterpSignal x Ts` with the
   unscaled shifted sinc kernel `r ↦ sinc(r / Ts - τ)` multiplies the shifted signal by the
   sampling period `Ts` (`Papers.arxiv_1903_09245.contSincFilterConvRaw_eq_mul_Ts`), so at
   `Ts = 2` the unscaled integral equals `2` rather than `1`
   (`Papers.arxiv_1903_09245.contSincFilterConvRaw_ne_shiftedContSignal_at_Ts_two`).
   Exact equality holds at normalized unit period `Ts = 1`
   (`Papers.arxiv_1903_09245.contSincFilterConvRaw_unit_Ts`) and for all `Ts > 0` when
   convolving with the unit-DC-gain low-pass filter `Ts⁻¹ * sinc(r / Ts - τ)`
   (`Papers.arxiv_1903_09245.contSincFilterConvNormalized_eq_shiftedContSignal`).
2. **Right-endpoint boundary condition after sequential monotonicity clamping (`main.tex:257-261, 269`, `arXiv:1903.09245`)**:
   The unclamped DST parameterization of Equation (11) satisfies `τ_n[1] = 1` and
   `τ_n[T] = T` unconditionally for all `T ≥ 2`
   (`Papers.arxiv_1903_09245.satisfiesBoundaryConditions_dstWarp`). After applying the
   left-to-right cumulative-maximum pass of Section 3.4 (`enforceMonotonicity`), the right
   boundary `τ_n[T] = T` is preserved if and only if `τ_n[s] ≤ T` for all `s`
   (`Papers.arxiv_1903_09245.satisfiesBoundaryConditions_enforceMonotonicity_iff`); when
   an interior sample overshoots `T` (for example `T = 3, K = 1, a₁ = 2`, giving `τ = [1, 4, 3]`),
   the forward-clamped warping ends at `4 ≠ 3`
   (`Papers.arxiv_1903_09245.ttwForwardWarps_right_boundary_counterexample`). Both
   monotonicity and both boundary conditions hold unconditionally on the small-coefficient
   regime `∑_k |a_k^n| < 1 / 2`
   (`Papers.arxiv_1903_09245.satisfiesDTWConstraints_dstWarp_of_l1_lt`) and under
   upper-bounded clamping `enforceMonotonicityClamped`
   (`Papers.arxiv_1903_09245.satisfiesDTWConstraints_enforceMonotonicityClamped`).
3. **One-sided vs. two-sided derivatives at integer floor boundaries in Equations (9) and (13) (`main.tex:215-217, 289-291`, `arXiv:1903.09245`)**:
   For `W ≥ 1`, the floor-windowed evaluation `windowedSincEval W x` of Equation (9) is
   continuous everywhere on `ℝ` (`Papers.arxiv_1903_09245.continuous_windowedSincEval`)
   and admits a right derivative given verbatim by Equation (13) at every `u ∈ ℝ`
   (`Papers.arxiv_1903_09245.hasDerivWithinAt_Ici_windowedSincEval`), as well as a full
   two-sided derivative at every non-integer argument `u ≠ ⌊u⌋`
   (`Papers.arxiv_1903_09245.hasDerivAt_windowedSincEval_of_ne_floor`). At integer
   arguments `u = k ∈ ℤ`, the summation window shifts from `[k - 1 - W, k - 1 + W]` on the
   left to `[k - W, k + W]` on the right; the exiting left-window tap `m = k - 1 - W` and
   entering right-window tap `m = k + W` evaluate `sinc'(W + 1) = (-1)^(W + 1) / (W + 1) ≠ 0`
   and `sinc'(-W) = (-1)^W / (-W) ≠ 0`, respectively, so two-sided differentiability at
   `u = 0` fails when boundary samples are nonzero
   (`Papers.arxiv_1903_09245.not_differentiableAt_windowedSincEval_zero_counterexample`).
   For the full forward-clamped windowed loss, Equation (12) holds as an exact two-sided
   partial derivative whenever the unclamped warping `dstWarp (A n₀)` is strictly monotone
   (`IsStrictMonotoneWarp`, ensuring `enforceMonotonicity` is locally the identity) and
   every active coordinate `t` with `dstBasisMatrix T K t k₀ ≠ 0` has non-integer warping
   value (`Papers.arxiv_1903_09245.hasDerivAt_ttwForwardLoss_param`, jointly inhabited by
   `Papers.arxiv_1903_09245.nonvacuity_ttw_forward_backward_pipeline`), and holds
   unconditionally everywhere for ideal-sinc warping
   (`Papers.arxiv_1903_09245.hasDerivAt_ttwIdealLoss_param`).
