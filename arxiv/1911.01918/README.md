# Deep Learning for MIMO Channel Estimation: Interpretation, Performance, and Comparison (`arXiv:1911.01918v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory in
`inference.tex` (`arXiv:1911.01918v3`). All declarations reside in
`namespace Papers.arxiv_1911_01918` and are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Deep Learning for MIMO Channel Estimation: Interpretation, Performance, and Comparison*
- **Author(s)**: Hu Qiang, Gao Feifei, Zhang Hao, Jin Shi, Li Geoffrey Ye
- **Copyright**: Copyright © 2019 Hu Qiang, Gao Feifei, Zhang Hao, Jin Shi, Li Geoffrey Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1911.01918 (`arXiv:1911.01918v3`); arXiv eess.SP (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

This formalization covers all sound definitions, estimators, activation-region decompositions,
bounded-depth universal approximation theorems, parameter-ball uniform generalization bounds, and
mismatched-statistics / mismatched-training analyses of `arXiv:1911.01918v3` under standard Lean
axioms.

- **Closed-form claim in Theorem 1**: The explicit ordinary-least-squares closed form
  Eq. (26) asserted in Theorem 1 (`inference.tex:287-291`) is
  formally disproved both deterministically (`d = 1, N = 3`) and almost surely for all `d ≥ 1` and
  `N ≥ d + 2`, because a depth-2 width-`2d` ReLU network can lower empirical MSE strictly below
  any affine map by adding a kink at an extreme sample point. See
  [Formalization Notes](#formalization-notes).
- **Repaired convergence results**: The convergence claims Eq. (24) and
  Eq. (36) of Theorem 1, Remark 2, Theorem 2, Theorem 3, Corollary 1, and
  Section 4 (Case I and Case II) do not rely on Eq. (26) and are proved on compact
  parameter balls `paramBall Φ₀ B` (`theorem1_1_repaired_convergence`,
  `theorem2_paramBall_approx_error`, `theorem3_generalization_error`,
  `corollary1_nonlinear_convergence`, `caseI_deployment_risk_convergence`).
- **Additional formalization repairs**: Literal discrepancies in Eq. (4),
  Eq. (12), unconstrained Eq. (21) / Theorem 3, Eq. (57) (plus
  `inference.tex:567`), and Eq. (64) are each witnessed by counterexamples under standard
  Lean axioms and accompanied by repaired theorems in [Formalization Notes](#formalization-notes).
- **Non-theorem sections**: Section 5 (numerical evaluations and the empirical Rapp power-amplifier
  model Eq. (69)) and Section 6 (narrative conclusions) contain simulation results and
  discussion without further mathematical claims.

## Module Structure

- `Papers/arxiv_1911_01918.lean` — Root export importing all nine formalization modules.
- `Papers/arxiv_1911_01918/Defs.lean` — Section 2 linear/nonlinear channel models, `mseLoss`,
  `empiricalLoss`, `lsEstimator`, repaired `lmmseEstimator` (Eq. (4) + counterexample),
  `mmseEstimator` (Eq. (6)), `orthogonal_principle` (Eq. (17)),
  `gaussian_condExp_eq_lmmse`, and `standing_hypotheses_nonvacuity`.
- `Papers/arxiv_1911_01918/ActivationRegions.lean` — Section 3.1–3.2 ReLU DNN activation
  patterns, `≤ 2^{\bar{d}}` closed linear regions (Eq. (10)), repaired
  Eq. (12) + counterexample, `relu_dnn_piecewise_affine` (Remark 1),
  risk decompositions (Eq. (39), Eq. (40)), and region-wise empirical trace
  Eq. (59).
- `Papers/arxiv_1911_01918/ParamBallAndAffine.lean` — Depth-2 and deep wide affine ReLU
  constructions (Eq. (27), Eq. (37)), `relu_not_isPolynomialFun`, compact
  parameter balls `paramBall Φ₀ B`, minimizer existence, and Carathéodory uniform LLN.
- `Papers/arxiv_1911_01918/LinearDisproof.lean` — Exact OLS characterization (`olsWeight`,
  `olsBias`, `olsEstimator`), depth-2 size-`2d` ReLU bump construction, deterministic and a.s.
  refutations of Eq. (26), and `linearDisproof_hypotheses_nonvacuity`.
- `Papers/arxiv_1911_01918/UnconstrainedErrata.lean` — Counterexamples on unconstrained `\Theta`
  for Eq. (21) and Theorem 3.
- `Papers/arxiv_1911_01918/UniversalApprox.lean` — Depth alignment (`relu_dnn_depth_extend`),
  architecture width/depth affine realization (`exists_dnnFun_eq_affine_of_two_le_length`), and
  Theorem 2 `L²` approximation of `mmseEstimator` within depth
  `Nat.clog 2 (d + 1)`.
- `Papers/arxiv_1911_01918/GeneralizationAndApprox.lean` — Measurable empirical minimizer selector
  `empiricalMinSelector`, Theorem 3 on `paramBall`, Corollary 1
  (`corollary1_nonlinear_convergence`), and dominance over LS/LMMSE
  (`corollary1_beats_linear_estimators`).
- `Papers/arxiv_1911_01918/LinearConvergence.lean` — Sound parameter-ball convergence theorems for
  Theorem 1 (`theorem1_1_repaired_convergence_of_rep`, `theorem1_1_repaired_convergence_deep`,
  `theorem1_1_repaired_convergence`).
- `Papers/arxiv_1911_01918/MismatchedInfo.lean` — Section 4.1 mismatched LMMSE
  (`lmmse_matched_mse_eq`, `lmmse_mismatched_mse_eq`, repaired Eq. (57) + literal and sign-reversal
  counterexamples, `lmmse_mismatched_ge_lmmse`, `lmmse_mismatched_mse_le_trace_add`), Section 4.2.1
  Case I mismatched DL (repaired Eq. (64) + counterexample, `dlerr_spectral_eq`,
  `caseI_deployment_risk_convergence`), and Section 4.2.2 Case II empty-region instability and tail
  domination.

## Formalization Notes

All notes below pertain to the compiled source `inference.tex`
(`arXiv:1911.01918v3`) and are backed by Lean 4 counterexamples or disproofs verified strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing pilot factor `\tau` in Eq. (4) (`inference.tex:134`)

- **Source statement**: `inference.tex:134` writes
  `\mathbf{h}_{\mathrm{LMMSE}} = \mathbf{R}(\mathbf{R} + \sigma_n^2 \mathbf{I}_d)^{-1}\mathbf{x}`
  for `\mathbf{x} = \tau\mathbf{h} + \mathbf{n}` with `|\tau|^2 = 1`, omitting `\tau`.
- **Counterexample (`Defs.lean`)**: `Papers.arxiv_1911_01918.lmmse1_literal_counterexample`
  instantiates `d = 1`, `\tau = -1`, `R = 1`, `\sigma_n^2 = 1`, where the literal expression yields
  MSE `5/2` while the true LMMSE estimator yields MSE `1/2`.
- **Formalized repair**: `Papers.arxiv_1911_01918.lmmseMatrix` and
  `Papers.arxiv_1911_01918.lmmseEstimator` include the factor `\tau`, verified in
  `Papers.arxiv_1911_01918.lmmseEstimator_mse_eq_trace`,
  `Papers.arxiv_1911_01918.lmmse_mse_le_ls_mse`, and
  `Papers.arxiv_1911_01918.gaussian_condExp_eq_lmmse`.

### 2. Product index discrepancy in Eq. (12) and width sum typo (`inference.tex:164, 198`)

- **Source statements**:
  1. `inference.tex:198` writes `\sum_{j=0}^{i-1} (\prod_{p=0}^j \tilde{\mathbf{W}}_{j+1-p}) \mathbf{b}_{i-1-j} + \mathbf{b}_i`
     for `\hat{\mathbf{b}}_i`, using upper factor index `j + 1 - p` instead of `i - p`.
  2. `inference.tex:164` writes `\sum_{i=1}^l d_l` for the network size, corrected in
     `inference.tex:180` to `\bar{d} = \sum_{i=1}^l d_i`.
- **Counterexample (`ActivationRegions.lean`)**:
  `Papers.arxiv_1911_01918.hyperplane_literal_counterexample` constructs a scalar `[1, 1, 1, 1]`
  ReLU chain at `x = 0` with all neurons active, where the literal RHS evaluates to `3` while the
  actual layer-2 pre-activation equals `4`.
- **Formalized repair**: `Papers.arxiv_1911_01918.equivBias`,
  `Papers.arxiv_1911_01918.hyperplane_repaired`, and `Papers.arxiv_1911_01918.hiddenSize`.

### 3. Unconstrained parameter domain `\Theta` in Eq. (21) and Theorem 3 (`inference.tex:255, 434`)

- **Source statements**: Eq. (21) (`inference.tex:255`) defines `\boldsymbol{\theta}_o`
  over unconstrained `\Theta`, and Theorem 3 (`inference.tex:434`) assumes
  only pointwise finiteness `\|\boldsymbol{\theta}_o\|_2, \|\boldsymbol{\theta}_{\mathcal{Z}}\|_2 < \infty`
  rather than a uniform compact parameter bound.
- **Counterexamples (`UnconstrainedErrata.lean`)**:
  - `Papers.arxiv_1911_01918.unconstrained_population_argmin_nonexistence`: for `d = 1`,
    `x \sim \mathcal{N}(0, 1)`, `h(x) = \mathbf{1}_{x > 0}` on `ANN.idRelu₁`, every parameter
    choice has strictly positive MSE while a parameter sequence drives MSE to `0`, so no global
    minimizer `\theta_o \in \Theta` exists.
  - `Papers.arxiv_1911_01918.unconstrained_empiricalMin_unbounded_risk`: adding an out-of-sample
    ReLU neuron preserves `empiricalLoss Z` while pushing population `mseLoss` past any `M : ℝ`.
  - `Papers.arxiv_1911_01918.unconstrained_empiricalMin_global_unbounded_risk`: on `ANN.idRelu₁`
    with `h = 0`, an unconstrained global empirical minimizer `\theta_{\mathcal{Z}}` exists with
    finite norm and population `mseLoss > M` for any `M : ℝ`.
- **Formalized repair**: Compact parameter balls `Papers.arxiv_1911_01918.paramBall Φ₀ B` restore
  minimizer existence (`exists_isMinOn_mseLoss_paramBall`, `empiricalMinSelector`), Theorem 2 on
  parameter balls (`theorem2_paramBall_approx_error`), Theorem 3 (`theorem3_generalization_error`),
  and Corollary 1 (`corollary1_nonlinear_convergence`).

### 4. Explicit OLS closed form Eq. (26) in Theorem 1 (`inference.tex:276-292`)

- **Source statement**: Theorem 1 (Eq. (26), `inference.tex:287-291`)
  asserts that an empirical-loss minimizer of a `2`-layer ReLU DNN of hidden size `2d` has the
  exact affine OLS form
  `\mathbf{f}_{\boldsymbol{\theta}_{\mathcal{Z}}}(\mathbf{x}) = (\sum \bar{\mathbf{h}}_m \bar{\mathbf{x}}_m^T)(\sum \bar{\mathbf{x}}_m \bar{\mathbf{x}}_m^T)^{-1}(\mathbf{x} - \mathbf{x}_{\mathcal{Z}}) + \mathbf{h}_{\mathcal{Z}}`
  for sufficiently large `|\mathcal{Z}|`, via the single-region reduction `K = 1` in its proof
  (`inference.tex:320-324`).
- **Disproofs (`LinearDisproof.lean`)**:
  - `Papers.arxiv_1911_01918.theorem1_1_explicit_form_disproof_deterministic`: for `d = 1, N = 3`
    on `((0, 0), (1, 0), (2, 1))`, `olsEstimator` has empirical MSE `1/18`, whereas a depth-2
    width-`2` ReLU bump strictly achieves `5/108 < 1/18`, refuting both unconstrained and
    large-`paramBall` affine/OLS empirical minimizers.
  - `Papers.arxiv_1911_01918.theorem1_1_explicit_form_disproof`: under all linear-Gaussian
    standing hypotheses, for all `d ≥ 1` and `N ≥ d + 2`, almost surely `olsCovX (Z ω)` is
    positive definite and no empirical minimizer of the `[d, 2d, d]` template `twoLayerTemplate d`
    (either unconstrained or on `paramBall (twoLayerTemplate d) B` for all sufficiently large `B`)
    agrees with any affine map or `olsEstimator`.
  - Joint hypothesis satisfiability witness:
    `Papers.arxiv_1911_01918.linearDisproof_hypotheses_nonvacuity`.
- **Downstream results not formalized**: None beyond the explicit OLS closed form Eq. (26)
  (`inference.tex:287-291`) and its single-region reduction step `K = 1` (`inference.tex:320-324`)
  inside the proof of Theorem 1.
- **Repaired convergence results**: The convergence conclusions Eq. (24) and
  Eq. (36) of Theorem 1, Remark 2, Theorem 2, Theorem 3, Corollary 1, and Section 4 do not depend
  on Eq. (26) and are proved on `paramBall Φ₀ B` in
  `Papers.arxiv_1911_01918.theorem1_1_repaired_convergence_of_rep`,
  `Papers.arxiv_1911_01918.theorem1_1_repaired_convergence_deep`, and
  `Papers.arxiv_1911_01918.theorem1_1_repaired_convergence`.

### 5. Spurious dimension factor `d` and sign reversal in Eq. (57) (`inference.tex:563, 567`)

- **Source statements**:
  1. `inference.tex:563` writes a factor `d` inside each summand of Eq. (57):
     `\sum_{i=1}^d \frac{\sigma_{e,i}^4 \sigma_n^4 d}{(\sigma^2 + \sigma_{e,i}^2 + \sigma_n^2)^2 (\sigma^2 + \sigma_n^2)}`.
  2. `inference.tex:567` states that Eq. (57) remains identical when `\mathbf{R} = \mathbf{R}_1 + \mathbf{\Omega}` (reversing `\mathbf{R}_1 = \mathbf{R} + \mathbf{\Omega}`).
- **Counterexamples (`MismatchedInfo.lean`)**:
  - `Papers.arxiv_1911_01918.lmmse1_mismatched_literal_counterexample` (`d = 2`, `\tau = 1`,
    `R = I_2`, `\Omega = I_2`, `\sigma_n^2 = 1`): true mismatched MSE is `10/9` while the literal
    formula yields `11/9`.
  - `Papers.arxiv_1911_01918.lmmse1_sign_reversal_counterexample` (`d = 1`, `\tau = 1`,
    `R = 2`, `R_1 = 1`, `\Omega = 1`, `\sigma_n^2 = 1`): true mismatched MSE is `3/4` whereas
    `inference.tex:567`'s formula yields `11/16`.
- **Formalized repair**: `Papers.arxiv_1911_01918.lmmse1_repaired_spectral` (together with
  `lmmse_mismatched_ge_lmmse` and `lmmse_mismatched_mse_le_trace_add`).

### 6. Omitted outer expectation in Eq. (64) (`inference.tex:621`)

- **Source statement**: `inference.tex:621` writes
  `J_{\mathrm{DL-ER}} \approx J_{\mathrm{LMMSE}} + \|(\mathbf{C}_{\mathbf{h}_{\mathrm{er}}\mathbf{x}_{\mathrm{er}}}\mathbf{C}_{\mathbf{x}_{\mathrm{er}}\mathbf{x}_{\mathrm{er}}}^{-1} - \mathbf{C}_{\mathbf{h}\mathbf{x}}\mathbf{C}_{\mathbf{x}\mathbf{x}}^{-1})\mathbf{x}\|_2^2`,
  omitting the outer expectation `\mathbb{E}\{\cdot\}`.
- **Counterexample (`MismatchedInfo.lean`)**: `Papers.arxiv_1911_01918.dlerr_literal_counterexample`
  shows at `d = 1`, `\tau = 1`, `R = 1`, `\Omega_\zeta = 1`, `\sigma_n^2 = 1`, `x = 0` that the
  un-averaged RHS equals `1/2` while true `J_{\mathrm{DL-ER}} = 5/9`.
- **Formalized repair**: `Papers.arxiv_1911_01918.dlerr_repaired`,
  `Papers.arxiv_1911_01918.dlerr_spectral_eq`, and
  `Papers.arxiv_1911_01918.caseI_deployment_risk_convergence`.
