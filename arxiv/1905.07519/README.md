# Formalization of `arXiv:1905.07519v1` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern compiled source statements in `arXiv:1905.07519v1` (the source archive), verified with compiling counterexamples or explicitly scoped hypotheses on smooth domains (`Metric.ball 0 1 ⊂ ℝ²`) and inner product spaces satisfying all standing physical and mathematical assumptions of the paper.

### 1. Phase-Field Variational Inequality Test Space in Formulation 2.3 (`sec2.tex:398`, Formulation 2.3)

- **Compiled source statement**: In Formulation 2.3 (`sec2.tex:392–398`), the directional phase-field variational inequality `ℰ_d(u, d; δd - d) ≥ 0` is quantified over all bounded unconstrained test functions `∀ δd ∈ W ∩ L^∞`, whereas Formulation 2.2 (`sec2.tex:359, 374`) seeks `d ∈ W_in = {d ∈ H¹(B) | 0 ≤ d ≤ d^{old}}`.
- **Note**: For an inactive/pre-damaged obstacle minimizer `d = d^{old} < 1` at zero displacement `u = 0` on the smooth unit disk `unitBall2D`, `d = d^{old} = 1/2` is the global minimizer of `ℰ(0, ·)` over `W_in` and satisfies the inequality for every admissible test function `vd ∈ W_in`. Testing against the constant function `δd ≡ 3/2 ∈ W ∩ L^∞` gives `δd - d ≡ 1 > 0` and yields `ℰ_d(0, 1/2; 1) < 0`, violating `ℰ_d(u, d; δd - d) ≥ 0`.
- **Formalized counterexample**: `Papers.arxiv_1905_07519.erratum_unconstrained_phase_test_fails` (`Papers/arxiv_1905_07519/PhaseFieldErrata.lean`).
- **Formalized statement**: Quantify `δd` over the irreversibility cone `W_in = admissiblePhaseFieldSet dOld`, proved from constrained local energy minimization in `Papers.arxiv_1905_07519.eulerLagrangePhase_nonneg_of_isMin` (`Papers/arxiv_1905_07519/EulerLagrange.lean`) and used for KKT extraction in `Papers.arxiv_1905_07519.strongForm_kkt_of_isMin` (`Papers/arxiv_1905_07519/CrackDriving.lean`).

### 2. Omitted Anisotropic Strain Energy in Rice Complementarity (`sec2.tex:433`, Formulation 2.4)

- **Compiled source statement**: In Formulation 2.4 (`sec2.tex:433`), the Rice complementarity equation reads
  `-(2(1 - κ) d_+ \widetilde{\Psi}^{iso,+}(ε(u)) - (G_c / l)(1 - d) - G_c l Δd - G_c α l div(∇d · M)) \dot{d} = 0`,
  omitting the anisotropic strain-energy term `+\widetilde{\Psi}^{aniso}` that is present in the immediately preceding strong inequality (`sec2.tex:426–427`) and in the KKT formulation (`sec2.tex:511`, Eq. (31)).
- **Note**: Under purely compressive isotropic deformation `u(x) = -x` (`ε(u) = -I`, so `\widetilde{\Psi}^{iso,+} = 0`) together with nonzero transverse fiber strain energy `\widetilde{\Psi}^{aniso} = χ / 2 = 25 > 0`, taking the constant equilibrium `d ≡ (G_c / l) / (G_c / l + 2(1 - κ) · 25) ∈ (0, 1)` and `\dot{d} = -1 < 0` satisfies the full anisotropic phase-field PDE (`-δ_d w = 0`) and homogeneous conormal Neumann boundary condition on `unitBall2D`, yet makes the printed left-hand side strictly negative (`≠ 0`).
- **Formalized counterexample**: `Papers.arxiv_1905_07519.erratum_rice_omits_aniso_contradiction` (`Papers/arxiv_1905_07519/PhaseFieldErrata.lean`, contrasting `riceComplementarityIsoOnly` with `strongPhaseResidual`).
- **Formalized statement**: Include `+\widetilde{\Psi}^{aniso}` as in `strongPhaseResidual` and `negDeltaW` (`Papers/arxiv_1905_07519/StrongFormPDE.lean` and `CrackDriving.lean`), matching `sec2.tex:426–427` and Eq. (31).

### 3. Reversed Inequality Sign for `-δ_d w` (`sec2.tex:535–538`, Eq. (32))

- **Compiled source statement**: Equation (32) (`sec2.tex:535–538`) states `-δ_d w = (κ - 1) 2 d_+ [\widetilde{\Psi}^{iso,+} + \widetilde{\Psi}^{aniso}] - G_c δ_d γ_l ≤ 0`, whereas Formulation 2.4 (`sec2.tex:426–431`) and the KKT system (`sec2.tex:511`, Eq. (31)) state `-δ_d w ≥ 0` (so that `\dot{d} ≤ 0` and `-δ_d w ≥ 0` pair with nonnegative dissipation `(-\dot{d})(-δ_d w) ≥ 0`).
- **Note**: On `unitBall2D`, the valid unloaded obstacle state `u = 0`, `d ≡ 1/2`, and history field `H ≡ 1 / (2(1 - κ))` (satisfying `D̃ = 0 ≤ H`) solves the history-driven PDE (`strongPhaseHistoryResidual = 0`) and conormal Neumann boundary condition, yet yields `0 < -δ_d w` everywhere on `unitBall2D`.
- **Formalized counterexample**: `Papers.arxiv_1905_07519.erratum_negDeltaW_nonpos_fails` (`Papers/arxiv_1905_07519/PhaseFieldErrata.lean`).
- **Formalized statement**: Use `-δ_d w ≥ 0`, proved generally in `Papers.arxiv_1905_07519.negDeltaW_nonneg_of_historyPDE` (`Papers/arxiv_1905_07519/CrackDriving.lean`).

### 4. Phase-Field Gradient Argument Evaluated at `1` on Intact Subdomains (`sec3.tex:72,119,146,200,202,214,215,295`, `appendixB.tex:13`)

- **Compiled source statement**: In the complementary, fictitious, and global intact elastic energy integrals (Eq. (41), Eq. (45), Eq. (48), Eq. (51), Eq. (52), and Eq. (B.1)), the total pseudo-energy density `w(ε, d, ∇d; M)` is written as `w(ε, 1, 1; M)`, passing `1` instead of `0` as the third argument (`∇d`).
- **Note**: For a constant intact phase field `d ≡ 1` on `Ω_C`, the gradient vanishes (`∇d = 0`). Evaluating `w(ε, 1, 1; M)` with `∇d = 1` adds the spurious crack surface energy density `G_c γ_l(1, 1; M) = G_c (l / 2)(dim + α · 1ᵀ M 1) > 0`. Even at zero displacement `u = 0` on `unitBall2D`, this makes `complementaryEnergyWithUnitGrad > complementaryEnergy = coupledEnergy(u = 0, d ≡ 1)`, violating `\widehat{ℰ}_C = ℰ(·, 1)` and `\widetilde{ℰ} = ℰ`. Notice that Formulation 3.1 (`sec3.tex:234–236`) expands these global and fictitious terms correctly with bulk elastic energy only (`∇d = 0`).
- **Formalized counterexample**: `Papers.arxiv_1905_07519.erratum_unitGrad_energy_discrepancy` (`Papers/arxiv_1905_07519/GlobalLocalAnalysis.lean`).
- **Formalized statement**: Evaluate intact complementary, fictitious, and global bulk energy with `d = 1` and `∇d = 0` (`complementaryEnergy`, `fictitiousElasticEnergy`, `globalElasticEnergy` in `Papers/arxiv_1905_07519/GlobalLocal.lean`), recovering exact energy equivalence `globalLocalEnergy_eq_coupledEnergy`.

### 5. Missing Factor `2` and `G_c` Scaling in Algorithm 1 Phase-Field Residual (`sec3.tex:566–567`, Algorithm 1)

- **Compiled source statement**: Inside Algorithm 1 (`sec3.tex:566–567`), the local phase-field step prints
  `(1 - κ) ∫_{B_L} d_{L+} H δd_L + G_c ∫_{B_L} (1/l)(d_L - 1) δd_L + G_c ∫_{B_L} l ∇d_L · ∇δd_L + G_c ∫_{B_L} α l ∇d_L · M ∇δd_L = 0`,
  omitting the factor `2` in `2 d_{L+} H` (from `(d_+^2)' = 2 d_+`) and scaling the three geometric fracture terms by `G_c` rather than `l` (since `H = \max \widetilde{D}` already carries the factor `l / G_c` per `sec2.tex:550` and matches `sec3.tex:301–302` `(L)` and `sec2.tex:578–581` Formulation 2.5).
- **Note**: On the nontrivial smooth-ball equilibrium `(u, d_L, H)` from `exists_smoothBall_strongForm_witness` (`u(x) = (x_0, 0)`, `d_L ≡ c ∈ (0, 1)`, `H ≡ D_0 > 0`), the local weak form `(L)₂` (`localPhaseWeakForm`) vanishes for all `δd_L ∈ H¹(unitBall2D)`, whereas `tableGLPhaseResidual` tested against `δd_L ≡ 1` equals `(1 - κ) c D_0 (1 - 2 G_c / l) |B₁| > 0`.
- **Formalized counterexample**: `Papers.arxiv_1905_07519.erratum_tableGL_missing_factor` (`Papers/arxiv_1905_07519/GlobalLocalAnalysis.lean`).
- **Formalized statement**: Match `(L)₂` (`sec3.tex:301–302`) and Formulation 2.5 (`sec2.tex:578–581`) via `localPhaseWeakForm` (`Papers/arxiv_1905_07519/GlobalLocal.lean`).

### 6. Injectivity Hypothesis on `A_G` in Proposition 1 (`appendixB.tex:106–157`, Proposition 1)

- **Compiled source statement**: Proposition 1 (`appendixB.tex:106–124`) states that `ΔΛ_L = 0` (`robinRhsL A_L λ_C^k u_G^k - robinRhsL A_L λ_C^{k-1} u_G^{k-1} = 0`) is necessary and sufficient for `u_Γ^{k,1/2} = u_Γ^k` (and Global-Local coupling convergence) without explicitly recording an injectivity hypothesis on the global Robin stiffness operator `A_G`.
- **Note**: While `u_Γ^{k,1/2} = u_Γ^k → ΔΛ_L = 0` holds unconditionally (`robinRhsL_eq_of_interface_eq`), in the pure Neumann limit `A_G = 0` (`sec3.tex` Section 3.5) a Robin iterate can satisfy `ΔΛ_L = 0` while `u_Γ^{k,1/2} ≠ u_Γ^k`.
- **Formalized counterexample**: `Papers.arxiv_1905_07519.not_interface_eq_of_robinRhsL_eq_zero_stiffness` (`Papers/arxiv_1905_07519/RobinCoupling.lean`).
- **Formalized statement**: Add the missing hypothesis `Function.Injective A_G` (`interface_eq_iff_robinRhsL_eq` and on `L²(Γ)` in `interface_eq_iff_robinRhsL_eq_L2`) or `AG.PosDef` (`interface_eq_iff_robinRhsL_eq_of_posDef`) in `Papers/arxiv_1905_07519/RobinCoupling.lean`.

### 7. Constrained Obstacle Boundary Flux Restriction in Formulation 2.4 (`sec2.tex:436`, Formulation 2.4)

- **Compiled source statement**: Formulation 2.4 (`sec2.tex:436`) states the homogeneous conormal Neumann boundary condition `(I + α M) ∇d · n = 0` (`conormalPhaseFlux = 0`) across the entire boundary `∂B` alongside the irreversibility obstacle constraint `0 ≤ d ≤ d^{old}`.
- **Note**: For a constrained local minimizer `d ∈ W_in = {d ∈ H¹(B) | 0 ≤ d ≤ d^{old}}`, two-sided boundary variations remain admissible inside `W_in` where both obstacle bounds are strictly inactive (`0 < d(x₀) < d^{old}(x₀)`), whereas boundary contact points (`d = 0` or `d = d^{old}`) admit only one-sided variations.
- **Formalized statement**: `Papers.arxiv_1905_07519.conormalPhaseFlux_eq_zero_of_strict_variationalIneq` and `Papers.arxiv_1905_07519.strongForm_kkt_of_isMin` (`Papers/arxiv_1905_07519/CrackDriving.lean`) prove `(I + α M) ∇d · n = 0` on `{x₀ ∈ ∂Ω | 0 < d(x₀) < d^{old}(x₀)}` for constrained local minimizers; unconditional full-boundary homogeneous flux on all of `∂Ω` holds for the unconstrained history-driven weak Formulation 2.5 (`Papers/arxiv_1905_07519/StrongFormPDE.lean`).

## Source & Attribution

- **Title**: *An Adaptive Global-Local Approach for Phase-Field Modeling of Anisotropic Brittle Fracture*
- **Author(s)**: Nima Noii, Fadi Aldakheel, Thomas Wick, Peter Wriggers
- **Copyright**: Copyright © 2019 Nima Noii, Fadi Aldakheel, Thomas Wick, Peter Wriggers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.07519v1 (`arXiv:1905.07519v1`); DOI: https://doi.org/10.1016/j.cma.2019.112744; arXiv math.NA (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Exact source version**: Formalized from the compiled LaTeX source of `arXiv:1905.07519v1` (`main.tex` plus `\input`ed sections `sec1`–`sec5`, `conclusion`, `appendixA`, `appendixB`).
- **Formalized mathematical content**: All continuum constitutive mechanics, anisotropic phase-field variational inequalities, strong-form PDEs, Gauss–Green / `H¹` integration by parts, KKT / Rice complementarity extraction, non-overlapping domain decomposition, Sobolev collar gluing, Localized Lagrange Multipliers, Global-Local formulation and fictitious boundary reduction, Robin-type coupling with Steklov–Poincaré static condensation, Proposition 1, Remark B.1, `A_G`-independence, homogenized global phase-field post-processing, structured quadrilateral predictor–corrector adaptivity, `Q_1` interpolation, Boolean projection operators, Voigt–Reuss–Hill bounds, and 1D nucleation stress/strain analysis.
- **Numerical benchmark scope (Section 5)**: Sections 5.1–5.4 present MATLAB/Fortran 90 finite-element simulations (single-edge-notched shear and tension, heterogeneous L-shaped panel, double-edge-notched tension). The mathematical threshold monotonicity relation (`sec5.tex:102`) and analytical Voigt–Reuss–Hill / nucleation stress theorems (`sec5.tex:373–392`) are formalized in `AdaptiveMesh.lean` and `Nucleation.lean`; empirical simulation plots and finite-element timings are not formalized.
- **Compiled-source notes**: Seven source-statement notes in `arXiv:1905.07519v1` are documented with compiling smooth-domain/operator counterexamples and amended formulations in `## Formalization Notes`.

## Module Overview

| Module | Source Sections & Labels | Mathematical Content |
|:--- |:--- |:--- |
| `Constitutive.lean` | Sec. 2.1–2.3 (Eqs. (2)–(8), (13)–(23)) | Symmetric small strain `ε(u)`, invariants `I_1`–`I_5`, frame indifference, `γ_l`, Macaulay brackets, spectral split `ε = ε⁺ + ε⁻`, degradation `g(d_+)`, stresses, Fréchet derivatives |
| `Variational.lean` | Sec. 2.1–2.2, 2.5 (Eq. (12), Rem. 2.1, Eqs. (28), (31), Form. 2.5, `(L)`) | Irreversibility set `W_in ⊆ H¹(Ω)`, Lax–Milgram existence/uniqueness, maximum principle `0 ≤ d ≤ 1` a.e., irreversibility monotonicity `d₂ ≤ d₁` a.e., history field `H`, KKT equivalence |
| `EulerLagrange.lean` | Sec. 2.2–2.3 (Formulations 2.1–2.3) | Pseudo-energy density `w`, four-term coupled functional `ℰ`, parametric integral differentiation, mechanical stationarity `ℰ_u = 0`, repaired `W_in` variational inequality `ℰ_d(u, d; δd - d) ≥ 0` |
| `StrongFormPDE.lean` | Sec. 2.4–2.5 (Form. 2.4, Eqs. (30), (36), Form. 2.5) | Row-wise stress divergence `divSigma`, Gauss–Green weak ↔ strong mechanical equivalences, anisotropic divergence `divAnisoGrad`, conormal Neumann BC, bidirectional `H¹` IBP |
| `CrackDriving.lean` | Sec. 2.3–2.5 (Form. 2.3–2.4, Eqs. (26)–(31), (34)) | Full-domain KKT / Rice strong-form extraction on all of `Ω` (including `{d = 0}`), modular crack driving force `D̃`, irreversibility gap `-δ_d w ≥ 0` |
| `PhaseFieldErrata.lean` | Sec. 2.3–2.5 (Form. 2.3–2.4, Eq. (32)) | Smooth unit-disk counterexamples for the Section 2 formalization notes and simultaneous nontrivial weak/strong solution witness |
| `RobinCoupling.lean` | Sec. 3.5, App. B (Eqs. (B.2)–(B.6), Prop. 1, Eqs. (B.13)–(B.15)) | Steklov–Poincaré Schur complement `S(K)`, static condensation, Proposition 1 on inner product spaces and `L²(Γ)`, optimal Robin matrices `A_L, A_G`, one-step exactness, Dirichlet/Neumann limits |
| `GlobalLocal.lean` | Sec. 3.1–3.3 (Eqs. (41)–(53), Form. 3.1) | Complementary/local energy split, Sobolev collar gluing, Localized Lagrange Multipliers saddle point, Global-Local energy equivalence, weak forms `(G)`, `(L)`, `(G₁)`, `(G₂)`, Gauss–Green fictitious reduction |
| `GlobalLocalAnalysis.lean` | Sec. 4.4(a), App. B, Sec. 3 (Eqs. (68)–(69), Rem. B.1, Alg. 1) | Rescaled global crack phase-field well-posedness, Remark B.1 single-scale mechanical recovery, `A_G`-independence, Section 3 formalization notes counterexamples, concentric smooth-ball witness |
| `AdaptiveMesh.lean` | Sec. 4.1–4.3, Sec. 5.1, App. A (Alg. 2–3, Eqs. (64)–(65), (A.1)–(A.5)) | Structured `Q_1` quadrilateral topology, interface edge characterization, terminating predictor–corrector refinement loop, `TOL_d` monotonicity, bilinear interpolation, Boolean projection matrices |
| `Nucleation.lean` | Sec. 4.4(b), Sec. 5.3 (Eqs. (70)–(71)) | Homogeneous phase-field formula `d_G(H)`, Voigt–Reuss–Hill Cauchy–Schwarz bounds, 1D critical nucleation strain/stress, peak stress optimality, Griffith `l → 0⁺` divergence |

## Canonical Shared Foundations Used

- Sobolev spaces and gluing/truncation: `TauCeti.W1p`, `TauCeti.W1p.restrictL`, `TauCeti.W1p.exists_glue`, `TauCeti.W1p.posPartAbove`, and `MeasureTheory.Lp`.
- Smooth domains, surface measure, traces, and divergence theorems: `PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainTrace` (`TauCeti.PDE.IsSmoothBoundedDomain`, `TauCeti.PDE.surfaceMeasure`, `TauCeti.PDE.smoothDomainTrace`, `TauCeti.PDE.divVec`).
- Continuum strain tensors and spectral functions: `PaperLib.Analysis.Matrix.ContinuumStrain`, `PaperLib.Analysis.Matrix.PosSemidefProjection`, and `PaperLib.Analysis.Matrix.SpectralFunction`.
