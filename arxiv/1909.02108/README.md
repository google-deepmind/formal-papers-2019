# Quantum Natural Gradient (`arXiv:1909.02108v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory of James Stokes, Josh Izaac,
Nathan Killoran, and Giuseppe Carleo, *Quantum Natural Gradient* (`arXiv:1909.02108v3`,
accepted 2020-05-08, *Quantum* **4**, 269 (2020)). Every mathematical definition, identity,
optimization theorem, imaginary-time limit, curvature bound, and quantum-circuit observable
result from Sections 1, 2.1–2.6, 3 (analytical claims), and Appendices A.1–A.4 of the paper
is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Quantum Natural Gradient*
- **Author(s)**: James Stokes, Josh Izaac, Nathan Killoran, Giuseppe Carleo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1909.02108v3 (`arXiv:1909.02108v3`, accepted 2020-05-08); DOI: https://doi.org/10.22331/q-2020-05-25-269
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_1909_02108` and are exported via
`Papers/arxiv_1909_02108.lean`:

- `Papers/arxiv_1909_02108/Defs.lean`: coordinate partial derivatives (`coordDeriv`,
  `coordDeriv₂`), probability simplex (`ProbabilitySimplex` with `PMF` bridge), Fisher-Rao
  distance, classical Fisher information matrix, Shannon entropy, population NLL loss,
  relative entropy, pure-state projectors (`PureState` built on `Cslib.Quantum.pureState`),
  Fubini-Study distance, Quantum Geometric Tensor (`qgt`), Fubini-Study metric tensor
  (`fubiniStudyMetric`), Berry connection (`berryConnection`), variational energy loss
  (`energyLoss`), and proximal QNG objective (`qngObjective`).
- `Papers/arxiv_1909_02108/Metrics.lean`: complex inner-product calculus, multivariable
  second-order Taylor theorem, metric space instances for Fisher-Rao distance on
  `ProbabilitySimplex` and Fubini-Study distance on `PureState` (and arbitrary complex Hilbert
  spaces), projective equivalence up to global phase, and unitary invariance.
- `Papers/arxiv_1909_02108/InformationGeometry.lean`: Hermitian positive semidefiniteness,
  local phase invariance, and reparametrization pullback of the QGT and Fubini-Study metric;
  infinitesimal squared Fubini-Study and Fisher-Rao line elements (Eqs. (3), (6), Appendix A.1
  Eqs. (33)–(43)); Berry curvature formula (Appendix A.1, Eqs. (44)–(45)); classical reduction
  `G_{ij} = (1/4) I_{ij}` (Eq. (8), Appendix A.4 Eqs. (64)–(75)); and a concrete Bloch-sphere
  non-vacuity witness with nonzero `Im[G_{01}]`.
- `Papers/arxiv_1909_02108/Optimization.lean`: proximal `ℓ₂` rewriting of vanilla gradient
  descent (Eq. (1)), proximal QNG optimality and linear system equivalence (Eqs. (10)–(12)),
  unconditional range-consistency `∇ℒ(θ) ∈ range(g(θ))` for arbitrary (possibly singular)
  `g(θ)`, Moore-Penrose pseudoinverse update `qngStep` built on
  `Matrix.covariancePseudoInverse` (Eq. (13)), minimum-norm property, continuous-time step-size
  limit, and exact reparametrization invariance (Section 1, bullet 1).
- `Papers/arxiv_1909_02108/ImaginaryTimeAndCurvature.lean`: projected imaginary-time evolution
  residual identity, second-order multivariable overlap Taylor expansion, and derivation of the
  QNG differential equation `g(θ) θ̇ = -∇ℒ(θ)` (Section 2.2, Appendix A.2, Eqs. (46)–(53));
  classical Fisher–Hessian identity, Gibbs and Pinsker inequalities via `Cslib.Probability.PMF`,
  Hölder–Pinsker curvature approximation bound (Section 2.3, Appendix A.3, Eqs. (54)–(63)),
  and a non-degenerate logistic probability witness.
- `Papers/arxiv_1909_02108/CircuitQGT.lean`: entrywise matrix calculus (`matCoordDeriv`),
  layered parametrized quantum circuits (`LayeredCircuit`, `subcircuit`, `fullCircuit`,
  `layerState`, Section 2.4, Eqs. (14)–(17)), proof of generator commutation `[K_i, K_j] = 0`
  from mixed partial derivatives and unitarity (Section 2.5, Eqs. (19)–(20)), exact layer-block
  QGT covariance formula and diagonal quantum variance (Section 2.5, Eqs. (18)–(28)), and
  positive semidefiniteness of the block-diagonal and diagonal approximations.
- `Papers/arxiv_1909_02108/PauliObservables.lean`: single-qubit Pauli rotations built on
  `Cslib.Quantum.{pauliX, pauliY, pauliZ}`, `n`-qubit tensor products, Pauli rotation layers
  and generators (Section 2.6, Eqs. (29)–(31)), commuting Hermitian observable set `S_l` of
  exact cardinality `n (n + 1) / 2` (Eq. (32)), simultaneous Clifford diagonalization into the
  Pauli-Z basis (Section 3, step 3a), exact parameter-shift rule (Section 3), ground-state
  energy `-1` of `Z₁ Z₂`, and a concrete 2-qubit 2-layer controlled-Z circuit non-vacuity
  witness.

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:1909.02108v3`) | Mathematical Statement | Lean Declaration(s) |
| :--- | :--- | :--- |
| §1, Eq. (1) | Vanilla GD as unique minimizer of `ℓ₂`-proximal objective | `vanilla_gd_argmin_iff` |
| §1, bullet 1 | Reparametrization invariance of QNG direction and step | `qgt_comp`, `fubiniStudyMetric_comp`, `gradient_comp`, `qng_reparametrization_invariance`, `qngStep_reparametrization_covariant` |
| §2.1, Eq. (2) | Fisher-Rao metric `d(p, q) = arccos⟨√p, √q⟩` on `Δ^{N-1}` | `ProbabilitySimplex`, `fisherRaoDist`, `instMetricSpaceProbabilitySimplex` |
| §2.1, Eqs. (3)–(4) | Infinitesimal squared Fisher-Rao line element & PSD Fisher matrix | `fisherInfoMatrix`, `fisherInfoMatrix_posSemidef`, `fisherRaoDist_sq_taylor_expansion` |
| §2.1, Eq. (5) | Fubini-Study metric `d(P_ψ, P_φ) = arccos\|⟨ψ, φ⟩\|` & unitary invariance | `PureState`, `fubiniStudyDist`, `instMetricSpacePureState`, `fubiniStudyDist_unitary` |
| §2.1, Eqs. (6)–(7) & App. A.1, Eqs. (33)–(45) | QGT, Fubini-Study line element `d² = ∑ g_{ij} dθ^i dθ^j`, Berry curvature `Im[G_{ij}] = -(1/2)(∂_i A_j - ∂_j A_i)` | `qgt`, `fubiniStudyMetric`, `berryConnection`, `qgt_posSemidef`, `qgt_phase_invariant`, `fubiniStudyDistVec_sq_taylor_expansion`, `fubiniStudyDist_sq_taylor_expansion`, `im_qgt_eq_neg_half_berryCurvature` |
| §2.1, Eq. (8) & App. A.4, Eqs. (64)–(75) | Quantum-sample state `ψ_θ = ∑ √p_θ(x) \|x⟩` gives `G = (1/4) I`; complex-phase separation | `qsampleState`, `berryConnection_qsampleState_eq_zero`, `qgt_qsampleState_eq_quarter_fisherInfo`, `blochState`, `im_qgt_blochState_ne_zero` |
| §2.2, Eqs. (9)–(13) | Energy loss, proximal QNG ↔ linear system, unconditional consistency, pseudoinverse update & `η → 0` limit | `energyLoss`, `qngObjective`, `qngStep`, `isGlobalMin_qngObjective_iff`, `grad_energyLoss_mem_range_fubiniStudyMetric`, `qngStep_energyLoss_solves_linearSystem`, `qngStep_energyLoss_isGlobalMin`, `qngStep_min_norm`, `qng_continuous_time_limit` |
| §2.2 & App. A.2, Eqs. (46)–(53) | Projected imaginary-time evolution residual identity, overlap Taylor expansion, and ODE limit `g(θ) θ̇ = -∇ℒ(θ)` | `iteState`, `norm_sub_pureState_proj_sq`, `projected_ite_argmin_iff_argmax`, `ite_overlap_sq_taylor_expansion`, `projected_ite_ode_limit` |
| §2.3 & App. A.3, Eqs. (54)–(63) | Score identity, `I_{ij} = -𝔼[∂_i ∂_j log p_θ]`, `D = ℒ - S`, Pinsker's inequality, Hölder–Pinsker curvature bound | `score_expectation_eq_zero`, `fisherInfoMatrix_eq_neg_expected_hessian_log`, `relativeEntropy_eq_nllLoss_sub_shannonEntropy`, `relativeEntropy_eq_toReal_klDiv`, `l1_sq_le_two_mul_relativeEntropy`, `abs_hessian_nllLoss_sub_fisherInfo_le_sqrt_loss_deficit`, `logisticSimplex_witness` |
| §2.4, Eqs. (14)–(17) | Layered circuit `U_L(θ) = V_L W_L ⋯ V_1 W_1`, subcircuit factorization, layer states `ψ_l` | `LayeredCircuit`, `subcircuit`, `fullCircuit`, `fullCircuit_eq_subcircuit_split`, `layerState` |
| §2.5, Eqs. (18)–(28) | Generator commutation `[K_i, K_j] = 0`, block QGT `G^{(l)}_{ij} = g^{(l)}_{ij} = ⟨K_i K_j⟩ - ⟨K_i⟩⟨K_j⟩`, block-diagonal PSD | `commute_generators_of_layer_deriv`, `matCoordDeriv_fullCircuit`, `matCoordDeriv_fullCircuit_conjTranspose`, `inner_coordDeriv_fullCircuitState`, `berryConnection_fullCircuitState`, `qgt_layer_block`, `fubiniStudyMetric_layer_block_eq_qgt`, `fubiniStudyMetric_layer_diag`, `blockDiagMatrix_posSemidef`, `diagMatrix_posSemidef` |
| §2.6, Eqs. (29)–(32) | Pauli rotation layers `R_P(θ) = exp(-i (θ/2) P)`, generators `K_i`, commuting Hermitian observable set `S_l` with `\|S_l\| = n(n+1)/2` | `PauliAxis`, `pauliRot`, `pauliRot_eq_cos_sub_sin`, `pauliLayer`, `pauliGenerator`, `matCoordDeriv_pauliLayer`, `pauliGenerator_comm`, `pauliGenerator_mul_self`, `pauliObservableSet`, `pauliObservableSet_isHermitian`, `pauliObservableSet_comm`, `pauliObservableSet_card` |
| §3 (analytical claims) | Simultaneous diagonalization of `S_l` into Pauli-Z basis, parameter-shift rule, `Z₁ Z₂` ground-state energy `-1`, 2-qubit CZ witness | `pauliToZUnitary_conj`, `pauliLayerDiagUnitary_conj_obs1`, `pauliLayerDiagUnitary_conj_obs2`, `parameter_shift_rule`, `twoQubitZZ_groundState_energy`, `twoQubitCZCircuit_witness` |

## Formalization Notes

- **Inner-product convention**: The paper uses the physics inner product (conjugate-linear in the
  first argument, linear in the second), which agrees identically with Mathlib's `⟪x, y⟫_ℂ`.
- **Subcircuit indexing**: `subcircuit C θ a b` uses half-open 0-indexed layer ranges `a ≤ k < b`,
  matching the factorization Eq. (16) (`U_L(θ) = U_{(l:L]} V_l W_l U_{[1:l)}`, where the inline
  prose immediately following Eq. (16) has the minor typographical slip `(l:L] = [l-1:L]` for
  `[l+1:L]`).
- **Empirical sections**: Section 3 (Figs. 1–2) and Appendix A.5 (Figs. 3–4) report PennyLane
  numerical simulation benchmarks on 7–11 qubits; all analytical results used in Section 3
  (simultaneous Clifford diagonalization, diagonal variance, parameter-shift rule, `Z₁ Z₂`
  ground-state energy, and the controlled-Z layered circuit model) are formally verified.

## Upstream Declarations Reused

- **`CslibFrontier.Foundations.Quantum.DensityMatrix`**: `Cslib.Quantum.pureState`,
  `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.isDensityMatrix_pureState`.
- **`CslibFrontier.Foundations.Quantum.{Pauli,Clifford}`**: `Cslib.Quantum.pauliX`,
  `Cslib.Quantum.pauliY`, `Cslib.Quantum.pauliZ`, Hermiticity, involution, and unitarity lemmas.
- **`CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup`**:
  `Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM`.
- **`Cslib.Probability.StatisticalDistance` & `CslibFrontier.Probability.Divergence`**:
  `Cslib.Probability.PMF.dist_eq`, `Cslib.Probability.PMF.toReal_klDiv_toMeasure`,
  `Cslib.Probability.PMF.sum_mul_log_div_nonneg`,
  `Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div` (Pinsker's inequality).
- **`TauCeti.Analysis.Matrix.CovariancePseudoInverse`**: `Matrix.covariancePseudoInverse`,
  `Matrix.toEuclideanLin_mul_covariancePseudoInverse`,
  `Matrix.covariancePseudoInverse_mul_self_mul`, `Matrix.commute_covariancePseudoInverse`,
  `Matrix.covariancePseudoInverse_of_posDef`.
- **`TauCeti.Analysis.Calculus.{SecondDerivative,Taylor.Basic}` &
  `TauCeti.Geometry.Lie.Exponential.OneParameter`**:
  `TauCeti.fderiv_fderiv_apply_comm`, `TauCeti.iteratedDeriv_two_comp`,
  `TauCeti.abs_sub_taylorWithinEval_two_le_of_abs_iteratedDeriv_two_sub_le`,
  `TauCeti.contDiff_exp_smul`.
