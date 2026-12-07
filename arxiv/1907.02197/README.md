# Location-Aware Beam Alignment for mmWave Communications (`arXiv:1907.02197v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, geometric bounds,
search-window algorithms, Cramér–Rao / Fisher information analysis, and estimated-channel rate
results from Orikumhi Igbafe, Jeongwan Kang, Henk Wymeersch, and Sunwoo Kim, *Location-aware Beam
Alignment for mmWave Communications* (`arXiv:1907.02197v1`, compiled source:
`mainSingleColumn.tex`), verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

**Scope and Refutation Disclosure**: All sound definitions, upstream lemmas, independent results,
and sharp repairs of minor typographical/notation discrepancies are formalized and verified under
standard Lean axioms. **Proposition 1 (`optimalmaxrate`, `(21)`–`(25)`,
`mainSingleColumn.tex:984-1004`) does not hold in general under all standing hypotheses** and is
explicitly refuted in Lean (`prop1_disproof`, `prop1_literal_disproof`,
`prop1_repaired_angle_still_false`, together with the non-vacuity witness
`prop1_standing_hypotheses_inhabited`; see `## Formalization Notes`).
Section V (`mainSingleColumn.tex:1531-1624`) presents empirical Monte Carlo SNR simulation figures
and Section VI (`1626-1638`) is a prose conclusion, so neither contains formalizable mathematical
theorems.

## Source & Attribution

- **Title**: *Location-aware Beam Alignment for mmWave Communications*
- **Author(s)**: Orikumhi Igbafe, Jeongwan Kang, Henk Wymeersch, Sunwoo Kim
- **Copyright**: Copyright © 2019 Orikumhi Igbafe, Jeongwan Kang, Henk Wymeersch, Sunwoo Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.02197 (`arXiv:1907.02197v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The following mathematical discrepancies were identified between the compiled LaTeX source
(`mainSingleColumn.tex`, `arXiv:1907.02197v1`) and the verified
Lean 4 statements:

1. **Proposition 1 (`optimalmaxrate`, `eq:BBS`, `eq:BUE`, `transmitter subset`, `(21)`–`(25)`,
   `mainSingleColumn.tex:984-1004`, and Appendix A `1775-1802`, `arXiv:1907.02197v1`)**:
   Proposition 1 states that maximizing the downlink rate over the reduced beam-pair subsets
   `B_BS^m × B_UE^m` (or `B_UE^m × B_BS^m`) centered within angular margin `δ_m` around estimated
   angles `θ̂_m, φ̂_m` always achieves the exhaustive codebook optimum `R_opt` (`exhaustiveMaxRate`).
   This fails under all standing assumptions for two independent reasons:
   - Appendix A (`eq:phiang`, `eq:epsilon`, `(64)`–`(66)`, `1784-1799`) computes the angle to
     `(x_m, y_m + r_m)` rather than the tangent point on the disk of radius `r_m` centered at `l̂`,
     strictly underestimating the true disk tangent-cone half-angle
     `trueAngleMargin = arcsin (r_m / d_m)`.
   - Even after replacing `paperAngleMargin` with the exact `trueAngleMargin = arcsin (r_m / d_m)`
     and fixing the Cartesian product order `B_UE^m × B_BS^m`, the codebook beam index nearest the
     true path angle can lie outside `[φ̂ - arcsin(r/d), φ̂ + arcsin(r/d)]` while still achieving a
     strictly higher beamforming gain than every beam inside the cone. (Additionally, literally
     writing `B_BS^m × B_UE^m` in `(21)` swaps receive and transmit dimensions when `N_t ≠ N_r`.)
   - Formalized in `Papers/arxiv_1907_02197/BeamAlignment.lean` under standard Lean axioms:
     standing-hypothesis non-vacuity witness `Papers.arxiv_1907_02197.prop1_standing_hypotheses_inhabited`
     (`11 × 11` single-path first-quadrant witness strictly satisfying every standing hypothesis:
     `N_t = N_r = 11`, `M = 1`, `E_s = σ² = 1`, `l_BS = (0, 0)`, `l_UE = (11, 9)`,
     `l_hat = (10, 11)`, `r = 5 / 2`, `α = ![1]`), disproofs
     `Papers.arxiv_1907_02197.prop1_disproof` (ordered `B_UE^m × B_BS^m` search with `paperAngleMargin`),
     `Papers.arxiv_1907_02197.prop1_literal_disproof` (literal `(21)` `B_BS^m × B_UE^m` order), and
     `Papers.arxiv_1907_02197.prop1_repaired_angle_still_false` (remains false even after
     replacing `paperAngleMargin` with the exact tangent-cone half-angle `trueAngleMargin = arcsin (r / d)`),
     plus positive single-path conditions under which `trueCodebookSubset` recovers `exhaustiveMaxRate`
     in `Papers.arxiv_1907_02197.singlePath_rate_recovery` and
     `Papers.arxiv_1907_02197.singlePath_grid_rate_recovery`.
   - **Downstream results depending on Proposition 1**: none — Proposition 1 is invoked only
     informally to motivate Algorithm 1 and Section V numerical simulations; Remark 1's subset-size
     monotonicity and vanishing-error limit claims and Section III.B.2–3's search-window and
     alternating maximization results hold independently and are formalized in `BeamAlignment.lean` and
     `SearchWindow.lean`.

2. **Appendix A angular uncertainty margin (`eq:phiang`, `eq:epsilon`, `(24)`–`(25)` and
   `(64)`–`(66)`, `mainSingleColumn.tex:998-1001, 1784-1799`, `arXiv:1907.02197v1`)**:
   The printed margin `δ_m = arctan((d_m sin φ̂_m + r_m) / (d_m cos φ̂_m)) - φ̂_m`
   (`paperAngleMargin`) is strictly smaller than the exact tangent-cone half-angle
   `arcsin(r_m / d_m)` (`trueAngleMargin`) across the first quadrant (`0 < r_m < d_m`,
   `0 ≤ φ̂_m < π / 2`), so points inside the open uncertainty disk can fall outside the printed
   angular interval (`Papers.arxiv_1907_02197.paperAngleMargin_lt_trueAngleMargin`,
   `Papers.arxiv_1907_02197.exists_mem_closedBall_outside_paperAngleMargin`). The exact bound is
   proved in `Papers.arxiv_1907_02197.abs_estAngle_sub_le_trueAngleMargin` and
   `Papers.arxiv_1907_02197.arccos_inner_div_le_trueAngleMargin`
   (`Papers/arxiv_1907_02197/LocationGeometry.lean`).

3. **Search window parity boundary conditions (`eq:window`, `eq:UEwindow`, `(26)`–`(27)`,
   `mainSingleColumn.tex:1097-1126`, `arXiv:1907.02197v1`)**:
   The four-branch index window uses strict inequalities against `W / 2` and symmetric offsets
   `I ± ⌊W / 2⌋`. For even `W` with `2 ≤ W < B`, no branch matches at the tie `I = W / 2`
   (`Papers.arxiv_1907_02197.paperSearchWindow_even_tie_empty`), and the centered branch
   (`W / 2 < I`, `I + W / 2 ≤ B`) contains `W + 1` indices instead of `W`
   (`Papers.arxiv_1907_02197.paperSearchWindow_even_center_card`). The clamped window
   `Papers.arxiv_1907_02197.searchWindow` starts at `min (max 1 (I - (W - 1) / 2)) (B - W + 1)`,
   guaranteeing containment in `{1, ..., B}` (`searchWindow_subset`), exact cardinality `min W B`
   (`searchWindow_card`), membership of `I` (`mem_searchWindow_self`), and agreement with the
   printed window whenever `B ≤ W` or `W` is odd (`searchWindow_eq_paper_odd`)
   (`Papers/arxiv_1907_02197/SearchWindow.lean`).

4. **Channel vectorization and normalization (`eq:signal vector` `(38)`, `eq:mean` `(39)`, and
   `(55)`, `mainSingleColumn.tex:1360-1370, 1488-1491`, `arXiv:1907.02197v1`)**:
   In `(38)` (`mainSingleColumn.tex:1360-1363`), a stray `∑_m` appears outside `(Vᵀ ⊗ Uᴴ) vec H`;
   `(38)`, `(39)` (`1368-1370`), and `(55)` (`1488-1491`) write `a_rᴴ(θ_m)` instead of the column
   vector `a_r(θ_m)` and omit the `√(N_t N_r)` normalization from `(2)` (and `(38)`/`(39)` omit
   `α_m`). Counterexample: `Papers.arxiv_1907_02197.vec_channelMatrix_unscaled_ne`; exact
   identities: `Papers.arxiv_1907_02197.vec_channelMatrix_eq_sum_kronSteering` and
   `Papers.arxiv_1907_02197.vec_measurementMatrix_channelMatrix`
   (`Papers/arxiv_1907_02197/KroneckerAndLikelihood.lean`, `ChannelEstimationRate.lean`).

5. **Lemma 1 middle cyclic-trace expression (`eq:lemma1`, `(46)`–`(47)`,
   `mainSingleColumn.tex:1416-1423`, `arXiv:1907.02197v1`)**:
   Lemma 1 `(46)` prints `xᴴ A y = tr(A xᴴ y) = tr(A y xᴴ)`. Interpreting `xᴴ y` as the scalar
   inner product gives `(xᴴ y) tr(A)`, which differs from `xᴴ A y` in dimension `2` for
   positive-definite `A = diag(2, 1)` and unit `x = y = (0, 1)`
   (`Papers.arxiv_1907_02197.lemma1_middle_literal_counterexample`,
   `Papers.arxiv_1907_02197.lemma1_middle_literal_false`). The exact outer-product trace
   identities are proved in `quadForm_eq_trace_mul_vecMulVec`, `quadForm_eq_trace_vecMulVec_mul`,
   and `quadForm_eq_trace_replicateRow_mul` (`Papers/arxiv_1907_02197/KroneckerAndLikelihood.lean`).

6. **Appendix B mixed-derivative sign and FIM Kronecker-trace entries
   (`eq:firstenteries`–`eq: entries`, `(48)`–`(53)`, `mainSingleColumn.tex:1448-1461`, and
   Appendix B `mainSingleColumn.tex:1811-2062`, `arXiv:1907.02197v1`)**:
   Appendix B `(77)` (`1898`) writes `+` instead of `-` before `(∂mᴴ/∂θ_m)(∂m/∂φ_m)`
   (`Papers.arxiv_1907_02197.appendixB_mixed_deriv_sign_erratum`), and lines
   `1844, 1861, 1903, 1908, 2033` transpose or misplace conjugation on `ã_t` and `ã_r` (with a
   stray `j` and `a_r ã_rᵀ` in `(91)` at line `2033`). The
   printed main-text entries `(48)`–`(52)` inherit these misplaced conjugations/transposes (and
   `(49)` forms non-square outer products when `N_t ≠ N_r`), as witnessed by
   `Papers.arxiv_1907_02197.paper_eq48_literal_false` through
   `Papers.arxiv_1907_02197.paper_eq52_literal_false`, while `(53)` holds literally at `scale = s`
   (`fisherEntry_alpha_alpha_eq`; channel-scaled version `fisherEntry_alpha_alpha_channel_eq`).
   The exact repaired Kronecker-trace entries are proved in `fisherEntry_phi_phi_eq`,
   `fisherEntry_phi_theta_eq`, `fisherEntry_phi_alpha_eq`, `fisherEntry_theta_theta_eq`, and
   `fisherEntry_theta_alpha_eq` (`Papers/arxiv_1907_02197/FisherInformation.lean`,
   `FisherInformationEntries.lean`).

7. **Section IV.C covariance transpose, Jacobian columns, and noise covariance
   (`(54)`, `(57)`–`(59)`, `(60)`, `mainSingleColumn.tex:1481, 1504-1506, 1525-1527`,
   `arXiv:1907.02197v1`)**:
   - Eq. `(54)` (`1481`) writes `Σ_H = T Σ_θ Tᵀ` instead of the Hermitian congruence `T Σ_θ Tᴴ`,
     which fails Hermiticity and positive semidefiniteness for complex `T`
     (`Papers.arxiv_1907_02197.paperChannelCovariance_not_hermitian_counterexample`); repaired in
     `channelCovariance`, `channelCovariance_isHermitian`, and `channelCovariance_posSemidef`.
   - Eqs. `(57)`–`(59)` (`1504-1506`) omit the `√(N_t N_r)` factor from `(2)` and misplace
     conjugation on `ã_t` and `ã_r`
     (`Papers.arxiv_1907_02197.paperJacobianCols_erratum_counterexample`); exact derivatives are
     proved in `hasDerivAt_vec_channelMatrix_{phi,theta,alpha}` and `channelJacobian`.
   - Eq. `(60)` (`eq:rateestimate`, `1525-1527`) writes `E ~ CN(0, Σ_H²)` instead of
     `E ~ CN(0, Σ_H)` from `(35)` (`1328-1332`), changing the achievable rate whenever `Σ_H ≠ Σ_H²`
     (`Papers.arxiv_1907_02197.paperCovarianceSq_rate_discrepancy`); exact closed-form rate and
     Remark 3 lossless limit are proved in `estimatedChannelRate_closedForm`,
     `estimatedChannelRateOfTrue_eq_estimatedChannelRate`, `estimatedChannelRate_zero_cov`, and
     `estimatedChannelRate_le_downlinkRate` (`Papers/arxiv_1907_02197/ChannelEstimationRate.lean`).

## Module Map

Root import target: [`Papers/arxiv_1907_02197.lean`](Papers/arxiv_1907_02197/) (`Papers.arxiv_1907_02197`).

1. [`SystemModel.lean`](Papers/arxiv_1907_02197/SystemModel.lean) — Section II (`(1)`–`(10)`) and `(32)`: ULA steering
   vectors (`steeringVec`, unit norm), discrete cosine grid codebooks (`codebookAngle`, `codebook`),
   `M`-path mmWave channel matrix (`channelMatrix`), received signal (`receivedSignal`), downlink and
   uplink rates (`downlinkRate`, `uplinkRate`), uplink–downlink reciprocity
   (`uplinkRate_eq_downlinkRate`), and exhaustive codebook optimum (`exhaustiveMaxRate`).
2. [`LocationGeometry.lean`](Papers/arxiv_1907_02197/LocationGeometry.lean) — Section III.A (`(11)`–`(18)`) and Appendix A
   (`(61)`–`(66)`): 2D observer–target distance and angle (`estDist`, `estAngle`), exact
   tangent-cone half-angle `trueAngleMargin = arcsin (r / d)` (`abs_estAngle_sub_le_trueAngleMargin`,
   `arccos_inner_div_le_trueAngleMargin`), and proof that Appendix A's `paperAngleMargin` strictly
   underestimates `trueAngleMargin` (`paperAngleMargin_lt_trueAngleMargin`,
   `exists_mem_closedBall_outside_paperAngleMargin`).
3. [`BeamAlignment.lean`](Papers/arxiv_1907_02197/BeamAlignment.lean) — Section III.B.1 (`(19)`–`(25)`, Proposition 1,
   Remark 1): nearest-beam selectors (`closestBeamIdx`, `closestBeam`), reduced codebook subsets
   (`paperCodebookSubset`, `trueCodebookSubset`), refutation and irreparability of Proposition 1
   (`prop1_standing_hypotheses_inhabited`, `prop1_disproof`, `prop1_literal_disproof`,
   `prop1_repaired_angle_still_false`), positive single-path recovery (`singlePath_rate_recovery`,
   `singlePath_grid_rate_recovery`), and Remark 1 cardinality monotonicity and `r → 0⁺`
   vanishing-error limit (`trueCodebookSubset_card_mono_radius`,
   `eventually_trueCodebookIdxSubset_eq_zero`).
4. [`SearchWindow.lean`](Papers/arxiv_1907_02197/SearchWindow.lean) — Sections III.B.2–3 (`(26)`–`(34)`, Remark 2,
   Algorithm 1): literal `(26)`–`(27)` search window and even-`W` parity counterexamples
   (`paperSearchWindow_even_tie_empty`, `paperSearchWindow_even_center_card`), sharp clamped repair
   (`searchWindow`, `searchWindow_card`, `searchWindow_eq_paper_odd`), alternating UE/BS window
   maximization and monotonicity (`bestUEBeamInWindow`, `bestBSBeamInWindow`,
   `exists_alternating_window_max`, `downlinkRate_le_alternating_window`,
   `targetRate_preserved_alternating_window`), and alignment-overhead effective rate `(34)`
   (`effectiveRate`, `exhaustiveAlignmentSlots`).
5. [`KroneckerAndLikelihood.lean`](Papers/arxiv_1907_02197/KroneckerAndLikelihood.lean) — Section IV.A (`(35)`–`(41)`),
   Lemma 1 (`(46)`–`(47)`), and `(55)`: cyclic trace and mixed-product Kronecker identities
   (`quadForm_eq_trace_mul_vecMulVec`, `quadForm_eq_trace_vecMulVec_mul`,
   `kronecker_mul_kronecker`), literal Lemma 1 middle-term counterexample
   (`lemma1_middle_literal_false`), channel vectorization (`vec_measurementMatrix`, `kronSteering`,
   `vec_channelMatrix_eq_sum_kronSteering`), and isotropic proper complex Gaussian observation
   model and log-likelihood (`obsLikelihoodMeasure`, `logLikelihood`, `logLikelihood_eq`) via
   `TauCeti.Probability.properComplexGaussianMeasure`.
6. [`FisherInformation.lean`](Papers/arxiv_1907_02197/FisherInformation.lean) — Section IV.B (`(42)`–`(45)`) and Appendix B:
   steering and mean partial derivatives (`steeringDerivVec`, `hasDerivAt_obsMean_phi`,
   `hasDerivAt_obsMean_theta`, `hasDerivAt_obsMean_alpha`), exact second-derivative expectation
   (`fisherEntry_eq_neg_expected_second_deriv`) and Appendix B mixed-derivative sign counterexample
   (`appendixB_mixed_deriv_sign_erratum`), and multivariate Cramér–Rao bound via
   `PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao` and
   `PaperLib.InformationTheory.FisherInformation.Score.ProperComplexGaussian`
   (`complexGaussianScoreOp`, `hasLinearScoreOpAt_obsLikelihoodMeasure`,
   `fisherMatrix_complexGaussianScoreOp_eq_beamFisherMatrix`, `cramerRao_obsLikelihoodMeasure`).
7. [`FisherInformationEntries.lean`](Papers/arxiv_1907_02197/FisherInformationEntries.lean) — Section IV.B (`(48)`–`(53)`)
   and Appendix B: exact `(53)` proof (`fisherEntry_alpha_alpha_eq`), repaired Kronecker-trace
   FIM entries (`fisherEntry_phi_phi_eq` through `fisherEntry_theta_alpha_eq`), and refutations of
   the literal printed expressions `(48)`–`(52)` (`paper_eq48_literal_false`–`paper_eq52_literal_false`).
8. [`FisherInformationWitness.lean`](Papers/arxiv_1907_02197/FisherInformationWitness.lean) — Section IV.B (`(42)`):
   concrete `2 × 2` single-path Hadamard array non-vacuity witness
   (`cramerRao_beamFisherMatrix_posDef_witness`) establishing positive definiteness of
   `beamFisherMatrix` and all regularity/unbiasedness hypotheses of `cramerRao_obsLikelihoodMeasure`.
9. [`ChannelEstimationRate.lean`](Papers/arxiv_1907_02197/ChannelEstimationRate.lean) — Section IV.C (`(54)`–`(60)`,
   Remark 3): channel vectorization Jacobian `T` (`channelJacobian`,
   `hasDerivAt_vec_channelMatrix_{phi,theta,alpha}`), Hermitian PSD covariance propagation `T Σ_θ Tᴴ`
   (`channelCovariance`, `channelCovariance_posSemidef`, `posSemidef_map_ofReal`), estimated-channel
   downlink rate closed form (`estimatedChannelRate`, `estimatedChannelRate_closedForm`,
   `estimatedChannelRateOfTrue_eq_estimatedChannelRate`), Remark 3 lossless limit
   (`estimatedChannelRate_zero_cov`), rate degradation bound (`estimatedChannelRate_le_downlinkRate`),
   and literal statement-discrepancy witnesses (`vec_channelMatrix_unscaled_ne`,
   `paperChannelCovariance_not_hermitian_counterexample`, `paperJacobianCols_erratum_counterexample`,
   `paperCovarianceSq_rate_discrepancy`).

## Verification

All modules build cleanly in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_1907_02197
```
