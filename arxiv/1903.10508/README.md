# The Holographic Fishchain (`arXiv:1903.10508v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikolay Gromov and Amit Sever, *"The Holographic Fishchain"*,
`arXiv:1903.10508v3` (Phys. Rev. Lett. 123, 081602 (2019)).

## Source & Attribution

- **Title**: *The Holographic Fishchain*
- **Author(s)**: Nikolay Gromov, Amit Sever
- **Copyright**: Copyright © 2019 Nikolay Gromov, Amit Sever (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.10508 (`arXiv:1903.10508v3`); DOI: https://doi.org/10.1103/PhysRevLett.123.081602; Phys. Rev. Lett. 123, 081602 (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical derivations, symmetries, variational equations of motion, classical
integrability constructions in both the vector (`6`) and spinor (`4`) representations,
quasi-momentum asymptotics, conformal cross-ratio counts, the explicit `J = 2` test, and the
Section 4 continuum-limit expansion in `main.tex`
(`arXiv:1903.10508v3`) are formalized in `namespace Papers.arxiv_1903_10508` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or external
megatheorems.

Three local sign/coefficient discrepancies in `main.tex` (`main.tex:284`, `main.tex:295`, and
`main.tex:320`) are proved false by explicit counterexamples and sharply repaired in Lean, with
all downstream results proved; see [Formalization Notes](#formalization-notes). Note also that in Eq. (10)
(`main.tex:248-254`), extremizing over negative multipliers ($\alpha_i < 0, \gamma < 0$) recovers
`+L` of Eq. (9) while positive multipliers ($\alpha_i > 0, \gamma > 0$) recover `-L`; both
branches are proved in `DualAction.lean`. Qualitative physics commentary and future-work outlook
in Sections 1 and 4 carry no separate formal theorem obligations.

## Canonical Carriers

- 4D Euclidean space: `EuclideanSpace ℝ (Fin 4)` (`Vec4`) with `TauCeti.newtonianKernel 4` and
  `Mathlib`'s Euclidean Laplacian.
- 6D Minkowski embedding space $\mathbb{R}^{1,5}$ (signature `- + + + + +`):
  `ℝ × EuclideanSpace ℝ (Fin 5)` (`Vec15`) with `TauCeti.lorentzForm`, together with its
  complexification `ℂ × (Fin 5 → ℂ)` (`Vec15C`).
- Variational action functional and Euler-Lagrange characterization: `TauCeti.lagrangianAction`,
  `TauCeti.IsActionStationary`, and `TauCeti.isActionStationary_iff_eulerLagrange`.
- Spinor representation `4` and exterior square $\Lambda^2(\mathbb{C}^4) \simeq \mathbb{C}^6$:
  `CliffordAlgebra`, `TauCeti.splitEvenForm ℂ 3`, `TauCeti.hyperbolicSixEvenEquivMatrixProd ℂ`,
  and `TauCeti.spinSixWedgeForm`.

## Module Map

| Module | Source section / equations | Key formalized results |
| :--- | :--- | :--- |
| `Papers/arxiv_1903_10508.lean` | Umbrella | Re-exports all 11 modules below |
| `Papers/arxiv_1903_10508/Defs.lean` | Sec. 1–2 (Eq. (2), Eq. (6)–(16)) | `Vec4`, `Vec15`, `Vec15C`, lightcone projection/lift, `fishchainPotential`, `polyakovLagrangian4D`, `nambuGotoLagrangian4D`, `nambuGotoLagrangian6D`, `auxLagrangian6D`, `dualLagrangian`, `chargeOp`/`currentOp`, `laxL6Op`/`laxV6Op`, `monodromy6Op`/`transfer6` |
| `Papers/arxiv_1903_10508/GraphBuilding.lean` | Sec. 2 (Eq. (3)–(7), `main.tex:189-219`) | `newtonianKernel_four`, `weak_eigenvalue_eq_implies_hamiltonian_eq_zero`, `distributional_eigenvalue_eq_implies_hamiltonian_eq_zero`, `legendreTransform_fishchainHamiltonian4D`, `inverseLegendre_fishchainHamiltonian4D`, `polyakovLagrangian4D_eq_nambuGotoLagrangian4D_iff`, `polyakovLagrangian4D_gauge_one_extremum_iff_hamiltonian_eq_zero`, `polyakovLagrangian4D_reparam`, `nambuGotoLagrangian4D_reparam`, `xi_root_of_unity_invariant` |
| `Papers/arxiv_1903_10508/DualAction.lean` | Sec. 2 (Eq. (9)–(12), `main.tex:236-268`) | `nambuGotoLagrangian6D_eq_nambuGotoLagrangian4D`, `auxLagrangian6D_{lorentz,rescaling}_invariant`, `auxLagrangian6D_{timeReparam,cyclic_shift}`, `auxLagrangian6D_extremum_{neg,pos}`, `auxLagrangian6D_virasoro_gauge`, `gaugeFixedLagrangian_residual_symm`, `integral_gaugeFixedLagrangian_residual_symm`, `isActionStationary_dualLagrangian_iff` |
| `Papers/arxiv_1903_10508/DualActionDynamics.lean` | Sec. 2 & Sec. 4 (Eq. (13)–`main.tex:284`, `main.tex:344`) | `nambuGotoLagrangian4D_conformal_invariant`, `virasoro_of_eom_and_null`, `secondVirasoro_of_eom_and_virasoro`, `eta_extracted_from_secondVirasoro_deriv`, `hasDerivAt_totalChargeOp_zero`, `blockDiagChargeMat_mem_so15`, `rSq_second_deriv_eq_of_eom`, `rSq_second_deriv_eq_{four,eight}_mul_*`, `rSq_evolution_paper_claim_false`, `rSq_stays_zero_of_eom_and_virasoro`, `continuum_limit_dot_sub_taylor` |
| `Papers/arxiv_1903_10508/Integrability6Algebra.lean` | Sec. 2 (Eq. (16), `main.tex:292-295`) | `chargeOp_sq_eq`, `chargeMat_mul_eta6_mul_chargeMat`, `currentOp_mul_chargeOp_sq_sub`, `commutator_currentOp_chargeOp`, `laxV6Op_mul_laxL6Op_sub` (real and complex) |
| `Papers/arxiv_1903_10508/Integrability6.lean` | Sec. 2 (Eq. (14)–(16), `main.tex:278-295`) | `hasDerivAt_chargeOp_of_eom`, `hasDerivAt_chargeOp_sq_of_virasoro`, `hasDerivAt_laxL6Op_of_eom`, `hasDerivAt_monodromy6Op`, `hasDerivAt_transfer6_zero_of_eom`, `transfer6_const_on_convex_of_eom`, `transfer6_zero_eq`, `transfer6_zero_eq_one`, `transfer6_zero_eq_neg_one_pow`, `transfer6_zero_paper_claim_false` |
| `Papers/arxiv_1903_10508/SpinorRep.lean` | Sec. 2 (`main.tex:295`) | `vec15CEquivSplit`, `evenCliffordEquivMatrixProd_apply`, `sigma6Mat_eq_evenClifford`, `sigma6Mat_commutator`, `spinorRepMat_bivectorMatC`, `exteriorPower_map_add_smul_id` |
| `Papers/arxiv_1903_10508/SpinorIntegrability.lean` | Sec. 2 (`main.tex:288, 295`) | `laxL4Mat_eq_sigma6`, `laxV4Mat_eq_sigma6`, `det_monodromy4Mat`, `exteriorPower_laxL4Mat_eq_laxL6OpC`, `exteriorPower_monodromy4Mat_eq_monodromy6OpC`, `hasDerivAt_laxL4Mat_of_eom`, `transfer4_const_on_convex` |
| `Papers/arxiv_1903_10508/QuasiMomenta.lean` | Sec. 2 (`main.tex:282, 297-298`) | `spinorRepMat_blockDiagChargeMat`, `quasiMomentum_large_u_asymptotic`, `quasiMomentum_sum_mem_two_pi_int`, `monodromy4Mat_char_eq`, `quasiMomentum_origin_dichotomy`, `quasiMomentum_origin_im_log_bounded`, `quasiMomentum_origin_{pos,neg}_limit_and_singularity` |
| `Papers/arxiv_1903_10508/ConformalCrossRatios.lean` | Sec. 2 (`main.tex:299`) | `so15Submodule`, `finrank_so15Submodule`, `so15RayStabilizer`, `twoJPointRays`, `finrank_so15RayStabilizer_fourPointRays`, `so15RayStabilizer_eq_bot_of_contains_sixPointRays`, `crossRatioCount_eq_two`, `crossRatioCount_of_gt_two` |
| `Papers/arxiv_1903_10508/ExplicitExampleJ2.lean` | Sec. 3 (Eq. (17)–(19), `main.tex:304-326`) | `tendsto_quantumDelta_twist{2,4}`, `j2AnsatzC_null`, `totalChargeMatC_j2AnsatzC`, `virasoro_j2_iff_charges`, `virasoro_j2_paper_sign_false`, `virasoro_j2_paper_sign_false_on_virasoro`, `j2AnsatzC_eom_solution`, `j2AnsatzC_eom_nonvacuous`, `classicalAction_j2_properTime`, `properTime_coords_j2`, `crossRatio{U,V}_j2AnsatzC`, `saddlePoint_classical_data`, `correlator_exp_twist{2,4}`, `correlator_exp_real_params` |

## Formalization Notes

This file records local mathematical discrepancies identified in the compiled source
`main.tex` (`arXiv:1903.10508v3`, Nikolay Gromov and Amit Sever,
*"The Holographic Fishchain"*, Phys. Rev. Lett. 123, 081602 (2019)). Each item below is backed by
a compiling counterexample theorem and a sharp repair proved in `Papers/arxiv_1903_10508/` under
standard Lean axioms.

---

### 1. Coefficient in the dynamical evolution equation for `R²(t)` (`main.tex:284`)

- **Source statement (`main.tex:284`, `arXiv:1903.10508v3`)**:
  Contracting the equation of motion Eq. (12) with $X_i$ under $X_i^2 = -R^2$ is stated to
  yield $2\partial_t^2 R^2 = \eta_i R^2$ and, after summing with $\sum_{i=1}^J \eta_i = J$,
  $2\partial_t^2 R^2 = R^2$.
- **Exact identity and sharp repair**:
  Since $\partial_t(R^2) = -2 X_i \cdot \dot X_i$, differentiating a second time and substituting
  Eq. (12) gives
  $$\partial_t^2(R^2) = 4\eta_i R^2 - 2(\dot X_i^2 - \mathcal{L})$$
  (`Papers.arxiv_1903_10508.rSq_second_deriv_eq_of_eom`).
  - Under the Virasoro constraint Eq. (11) ($\dot X_i^2 = \mathcal{L}$), this simplifies
    to $\partial_t^2(R^2) = 4\eta_i R^2$ at every site $i$ and, after summing with
    $\sum_i \eta_i = J$, $\partial_t^2(R^2) = 4 R^2$
    (`Papers.arxiv_1903_10508.rSq_second_deriv_eq_four_mul_of_virasoro`).
  - Under the off-lightcone zero-energy constraint of Eq. (2) ($\dot X_i^2 = \mathcal{L} -
    2R^2$), it gives $\partial_t^2(R^2) = 4(\eta_i + 1)R^2$ and $\partial_t^2(R^2) = 8 R^2$
    (`Papers.arxiv_1903_10508.rSq_second_deriv_eq_eight_mul_of_zero_energy`).
- **Counterexample**:
  `Papers.arxiv_1903_10508.rSq_evolution_paper_claim_false` constructs a smooth $J = 2$
  trajectory satisfying all standing hypotheses (`IsFishchainEOM`, $X_i^2 = -R^2$,
  $0 < -X_i \cdot X_{i+1}$, $\sum_i \eta_i = 2$, and the Virasoro constraint $\dot X_i^2 =
  \mathcal{L}$) with $R^2(0) = 1 > 0$, for which $2\partial_t^2 R^2(0) = 8 \ne 1 = R^2(0) =
  \eta_i(0) R^2(0)$.
- **Downstream status**:
  The qualitative conclusion of `main.tex:284`—that the initial condition $R(t_0) = 0$,
  $\dot R(t_0) = 0$ is preserved for all time—holds under the repaired linear ODE
  $\partial_t^2(R^2) = 4R^2$ and is proved in
  `Papers.arxiv_1903_10508.rSq_stays_zero_of_eom_and_virasoro`.

---

### 2. Sign of `𝕋⁶(0)` on the positive Virasoro branch (`main.tex:295`)

- **Source statement (`main.tex:295`, `arXiv:1903.10508v3`)**:
  The source states that the Virasoro constraint Eq. (11) ($\dot X_i^2 = \mathcal{L} =
  2\prod_k (-X_k \cdot X_{k+1})^{-1/J}$) results in $\mathbb{T}^{\bf 6}(0) = (-1)^J$.
- **Exact identity and sharp repair**:
  Evaluating $\mathbb{L}_i^{\bf 6}(0) = \frac{1}{2} q_i^2$ via $(q_i^2)^{MN} = -\mathcal{L}
  X_i^M X_i^N$ gives the exact cyclic trace formula
  $$\mathbb{T}^{\bf 6}(0) = \left(\frac{\mathcal{L}}{2}\right)^J \prod_{i=1}^J (-X_i \cdot
  X_{i+1})$$
  (`Papers.arxiv_1903_10508.transfer6_zero_eq`,
  `Papers.arxiv_1903_10508.transfer6C_zero_eq`).
  - On the principal positive Virasoro branch $\dot X_i^2 = \mathcal{L}$ of Eq. (11),
    this evaluates to $\mathbb{T}^{\bf 6}(0) = 1$ for every $J \ge 1$
    (`Papers.arxiv_1903_10508.transfer6_zero_eq_one`,
    `Papers.arxiv_1903_10508.transfer6C_zero_of_isPotentialBranch`).
  - On the negative root branch $\dot X_i^2 = -\mathcal{L}$ (and generally $\dot X_i^2 =
    s\,\mathcal{L}$), it evaluates to $\mathbb{T}^{\bf 6}(0) = (-1)^J$ (respectively $s^J$)
    (`Papers.arxiv_1903_10508.transfer6_zero_eq_neg_one_pow`,
    `Papers.arxiv_1903_10508.transfer6C_zero_of_negPotentialBranch`,
    `Papers.arxiv_1903_10508.transfer6_zero_of_signedFishchainPotential`).
- **Counterexample**:
  `Papers.arxiv_1903_10508.transfer6_zero_paper_claim_false` exhibits an explicit $J = 3$
  lightcone configuration satisfying $X_i^2 = 0$, $X_i \cdot \dot X_i = 0$,
  $0 < -X_i \cdot X_{i+1}$, and Eq. (11) ($\dot X_i^2 = \mathcal{L}$) with
  $\mathbb{T}^{\bf 6}(0) = 1 \ne (-1)^3$.

---

### 3. Relative sign in the `J = 2` Virasoro charge relation (`main.tex:320`)

- **Source statement (`main.tex:320`, `arXiv:1903.10508v3`)**:
  With $\mathcal{D} = i r^2 \dot s$ and $\mathcal{S}_1 = r^2 \dot\phi$, the text writes the
  Virasoro constraint Eq. (11) as
  $$\pm 4 = r^4(\dot s^2 + \dot\phi^2) = \mathcal{D}^2 + \mathcal{S}_1^2.$$
- **Exact identity and sharp repair**:
  Because $\mathcal{D} = i r^2 \dot s$, we have $\mathcal{D}^2 = -r^4 \dot s^2$, so
  $$r^4(\dot s^2 + \dot\phi^2) = \mathcal{S}_1^2 - \mathcal{D}^2$$
  (`Papers.arxiv_1903_10508.j2Charge_diff_sq`,
  `Papers.arxiv_1903_10508.virasoro_j2_iff_charges`). This repaired sign agrees with the paper's
  own subsequent use $\mathcal{S}_1^2 - \mathcal{D}^2 = \pm 4$ at `main.tex:326` and with
  $\Delta_{\mathrm{cl}}^2 = S_{\mathrm{cl}}^2 \mp 4\xi^2$ in Eq. (18) (`main.tex:310`).
- **Counterexample**:
  `Papers.arxiv_1903_10508.virasoro_j2_paper_sign_iff` proves that
  $r^4(\dot s^2 + \dot\phi^2) = \mathcal{D}^2 + \mathcal{S}_1^2$ holds if and only if
  $r = 0$ or $\dot s = 0$; `Papers.arxiv_1903_10508.virasoro_j2_paper_sign_false` refutes the
  universal identity, and `Papers.arxiv_1903_10508.virasoro_j2_paper_sign_false_on_virasoro`
  exhibits a concrete $r \ne 0$ state satisfying the $\varepsilon = +1$ Virasoro constraint with
  $\mathcal{S}_1^2 - \mathcal{D}^2 = 4$ while $\mathcal{D}^2 + \mathcal{S}_1^2 = -4 \ne 4$.
