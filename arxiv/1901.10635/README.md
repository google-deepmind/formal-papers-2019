# Discontinuous Galerkin Method for Stochastic Fluid-Fluid Processes (`arXiv:1901.10635`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source manuscript: `arXiv:1901.10635` (`BNOS-030718.tex`, submitted 2019-01-29), Nigel Bean, Giang T. Nguyen, Malgorzata M. O'Reilly, and Vikram Sunkara, *A Discontinuous Galerkin Method for Approximating the Stationary Distribution of Stochastic Fluid-Fluid Processes*.

### 1. Remark 3.3 (`BNOS-030718.tex`, Section 3.1, lines 938--952)

**Original claim:** Under the three hypotheses (1) $\boldsymbol{\alpha}_i(t)$ satisfies the weak-form ODE Eq. (26), (2) the eigenvalues of $c_i(G + F_i)M^{-1}$ lie in $\{z \in \mathbb{C} : \operatorname{Re}(z) \le 0\}$, and (3) only one basis function is nonzero at each boundary of each mesh, the per-phase mass $\int_{[0, \mathcal{I}]} u_i(x, t)\,\mathrm{d}x$ is constant in $t$.

**Mathematical obstruction:** The conclusion is false under the stated hypotheses on two independent counts:
1. Even in the scalar-phase case ($|\mathcal{S}| = 1$, $T = 0$), the paper's own Section 3.2 worked example (`exStencil`, `exBasis`, `exMassMatrix6`, `exStiffMatrix6`) satisfies all three hypotheses with both the reflecting-boundary generator $\mathcal{Q}_{\text{refl}}$ (`exGenQ6Reflecting`, whose row sums are $0$ and whose characteristic polynomial is $\lambda(\lambda + 4)(\lambda^2 + 4\lambda + 6)^2$, so all eigenvalues satisfy $\operatorname{Re}(\lambda) \le 0$) and the literal matrix $\mathcal{Q} = (G + F)M^{-1}$ (`exGenQ6`, with $F^{44} = -1$). Yet the basis-integral weight vector is $w = (1/4, 1/2, 1/2, 1/2, 1/2, 1/2)^\top$, so $\mathcal{Q}_{\text{refl}} w = (1, 0, 0, 0, 0, 0)^\top \neq 0$ and $\mathcal{Q} w = (1, 0, 0, 0, 0, -1)^\top \neq 0$. Starting from $\boldsymbol{\alpha}(0) = e_0$, the initial total mass is $\int_0^{\mathcal{I}} u(x, 0)\,\mathrm{d}x = 1/4$, while $\frac{\mathrm{d}}{\mathrm{d}t}\big|_{t=0} \int_0^{\mathcal{I}} u(x, t)\,\mathrm{d}x = +1 \neq 0$ (mass rises from $1/4$ toward $1/2$ under $\mathcal{Q}_{\text{refl}}$, and decays from $1/2$ to $0$ from $e_5$ under $\mathcal{Q}$). Physically, the $\eta_{1,2} = 2$ jump factor matches the integral of $\phi_0^1$ ($1/4$) to $\phi_0^2$ ($1/2$) by doubling the *basis weight*, rather than preserving unweighted mass across a mesh of twice the local integral.
2. When $|\mathcal{S}| > 1$ with $T \neq 0$, probability transfers between phases via $\sum_j \boldsymbol{\alpha}_j(t) T_{ji}$, so only the total mass summed over $i \in \mathcal{S}$ can be conserved.

**Formalized counterexample & adjusted formulation:**
- Counterexamples: `remarkConserv_full_counterexample` (constructing the explicit ODE trajectory $\boldsymbol{\alpha}(t) = e^{-2t} e_5$ solving Eq. (26) on `exBasis` with all eigenvalues satisfying $\operatorname{Re}(\lambda) \le 0$ via `exGenQ6_eigenvalues_re_nonpos` and single nonzero boundary basis functions via `exBasis_boundary_single_nonzero`, yet non-constant mass $\int_0^{11/4} u(x,1)\,\mathrm{d}x \neq \int_0^{11/4} u(x,0)\,\mathrm{d}x$), together with `remarkConserv_counterexample_reflecting`, `exGenQ6Reflecting_eigenvalues_re_nonpos`, `remarkConserv_ode_initial_deriv_nonzero`, and `remarkConserv_counterexample_literal` in [`BandwidthSharing.lean`](Papers/arxiv_1901_10635/BandwidthSharing.lean).
- Adjusted formulation: `dg_totalMass_deriv_eq_zero_of_weight_annihilated`, `dg_scalar_totalMass_conserved`, and `dg_totalMass_conserved` in [`UpwindWeakForm.lean`](Papers/arxiv_1901_10635/UpwindWeakForm.lean) prove total mass conservation across phases under $\sum_i T_{ji} = 0$ and $(G + F_i) M^{-1} w = 0$ where $w_{k,n} = \int_{\mathcal{D}_k} \phi_n^k(x)\,\mathrm{d}x$.

### 2. Upper-right boundary entry $\mathcal{Q}_{6,6}$ in Section 3.2 (`BNOS-030718.tex`, lines 1254--1293)

**Original text:** Lines 1254--1255 and 1270 specify $F^{44} = -1$ in $F$, while lines 1283--1294 print $\mathcal{Q}_{6,6} = 0$ and note that all row sums of $\mathcal{Q}$ are zero.

**Discrepancy:** Direct computation from the printed matrices $M$, $G$, and $F$ (with $F^{44} = -1$) gives $\mathcal{Q}_{6,6} = (0 + (-1)) \cdot 2 = -2 \neq 0$, whereas $\mathcal{Q}_{6,6} = 0$ corresponds to taking a reflecting upper boundary $F^{44} = 0$ (consistent with zero outflow across the artificial truncation $x = \mathcal{I}$).

**Formalized witness:** `exGenQ6_eq` and `exGenQ_eq` in [`WorkedExample.lean`](Papers/arxiv_1901_10635/WorkedExample.lean), and `exGenQ_entry55_eq_neg_two` in [`BandwidthSharing.lean`](Papers/arxiv_1901_10635/BandwidthSharing.lean).

### 3. Section 3.1 Case 3 formula vs. printed Section 3.2 matrix $\mathcal{B}_{11}^{--}$ (`BNOS-030718.tex`, lines 1028--1043 and 1337--1361)

**Original text:** Section 3.1 Case 3 (line 1041) defines the same-phase, same-sign DG approximation block $\mathcal{B}_{ii}^{\ell\ell}$ using diagonal mesh sub-blocks only:
$$[\mathcal{B}_{ii}^{\ell\ell}]_{kk} := \bigl(T_{ii} I_{N_k} + \mathcal{Q}_{kk}^i\bigr)\mathbf{1}_{\{k \in \gamma_i^\ell\}}, \qquad k = 1, \ldots, K - 1,$$
leaving all off-diagonal mesh sub-blocks ($k \neq k'$) zero. In Section 3.2 (lines 1340--1360, with $\gamma_1^- = \{3, 4\}$), the printed $6 \times 6$ matrix $\mathcal{B}_{11}^{--}$ additionally includes the intra-region off-diagonal drift entry $(5, 6) = 2$ (0-indexed `(4, 5)`, from $\mathcal{Q}_{3,4}^1$ coupling adjacent meshes $\mathcal{D}_3, \mathcal{D}_4 \subset \mathcal{F}_1^-$) and uses the reflecting-boundary entry $(6, 6) = T_{11}$ (0-indexed `(5, 5)`, from $\mathcal{Q}_{6,6} = 0$ rather than literal $-2$).

**Formalization choice:** `dgApproxBlockB` ([`DGOperators.lean`](Papers/arxiv_1901_10635/DGOperators.lean)) and `exB11_neg_neg_eq` ([`WorkedExample.lean`](Papers/arxiv_1901_10635/WorkedExample.lean)) faithfully implement the literal Section 3.1 Case 3 formula (line 1041) together with the literal generator $\mathcal{Q} = (G + F) M^{-1}$ (`F^{44} = -1`), so `exB11_neg_neg_eq` evaluates to `0` at 0-indexed `(4, 5)` and `T 0 0 - 2` at 0-indexed `(5, 5)` while matching the printed Section 3.2 matrix at every other entry.

### 4. Off-diagonal entry $T_{01, 00}$ in the bandwidth-sharing generator (`BNOS-030718.tex`, Section 4.1, line 1383)

**Original text:** Row 3 (state $01$, where Buffer 1 is off and Buffer 2 is on) of the Markov generator $T$ prints:
$$\bigl[\beta_1 \quad 0 \quad -(\alpha_2 + \beta_1) \quad 0\bigr].$$

**Mathematical discrepancy:** Because Buffer 2 switches from on to off at rate $\alpha_2$, the transition rate from $01$ to $00$ is $\alpha_2$, not $0$. With entry $(3, 4)$ set to $0$, row 3 sums to $-\alpha_2 = -22 \neq 0$, so the printed matrix is not a valid Q-matrix (`IsQMatrix`).

**Formalized witness & repair:** `bandwidthGeneratorPrinted_row2_sum` and `bandwidthGeneratorPrinted_not_isQMatrix` refute the printed matrix under Eqs. (38)--(39), while `bandwidthGenerator_isQMatrix` verifies `IsQMatrix` for the repaired matrix with $T_{01, 00} = \alpha_2$ ([`BandwidthSharing.lean`](Papers/arxiv_1901_10635/BandwidthSharing.lean)).

### Minor typographical and structural notes

- Lines 1023--1024 (Section 3.1, Case 2 of $\mathcal{B}_{ii}^{\ell m}$): prints $\gamma_j^m$ instead of $\gamma_i^m$ (where $i = j$). Formalized directly with `i` in `dgApproxBlockB` ([`DGOperators.lean`](Papers/arxiv_1901_10635/DGOperators.lean)).
- Line 1217 (Section 3.2): prints $F^{11} = -\phi_1^1(x_2^-)\phi_2^1(x_2)$ instead of $-\phi_1^1(x_2^-)\phi_1^1(x_2)$ since $N_1 = 1$. Formalized directly via `fluxBlock_pos_diag` ([`WorkedExample.lean`](Papers/arxiv_1901_10635/WorkedExample.lean)).
- Lines 1506--1507 (Section 4.2): interior linear basis formulas omit the denominator factor or normalization constant depending on convention (`-x + x_{k+1}/(x_{k+1}-x_k)` vs. Section 3.2's `(x_{k+1}-x)` and `(x-x_k)`). Sections 4.2--4.4 present Monte Carlo trajectories, plotted convergence curves, and runtime/memory measurements (Tables 3--4 and Figures 2--4), while the mathematical definitions (`uniformBoundaryStencil`, `starSeminorm`) are formalized in [`BandwidthSharing.lean`](Papers/arxiv_1901_10635/BandwidthSharing.lean).
- Section 2 cited background results (Bean and O'Reilly 2014): Lemma 2.1 (`BNOS-030718.tex:459-471`), Theorem 2.2 (`BNOS-030718.tex:475-484`), and Theorem 2.3 (`BNOS-030718.tex:519-538`) are background results reproduced without proof in the manuscript. [`FluidFluidPrelims.lean`](Papers/arxiv_1901_10635/FluidFluidPrelims.lean) defines the Section 2.1--2.2 continuous operators `infinitesimalOpB` ($\mathbb{B}$) and `rateInvOpR` ($\mathbb{R}$), proves the finite block Schur-complement right-inverse identity `schurComplement_block_mul`, and provides `[Ring Op]` algebraic equation templates (`schurGeneratorOp`, `satisfiesOperatorRiccati`, `stationaryHittingEquations`, `stationaryDensityEquations`) corresponding to the operator equations of Lemma 2.1 and Theorems 2.2--2.3.

## Source & Attribution

- **Title**: *A discontinuous Galerkin method for approximating the stationary distribution of stochastic fluid-fluid processes*
- **Author(s)**: Nigel Bean, Giang T. Nguyen, Malgorzata M. O'Reilly, Vikram Sunkara
- **Copyright**: Copyright © 2019 Nigel Bean, Giang T. Nguyen, Malgorzata M. O'Reilly, Vikram Sunkara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1901.10635 (`arXiv:1901.10635v1`); arXiv math.PR (2019-01-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

This directory formalizes the mathematical framework, theorems, worked example, and bandwidth-sharing model of Bean, Nguyen, O'Reilly, and Sunkara (`BNOS-030718.tex`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_1901_10635`.

### Core Results Index

| Paper Item | Source Location | Lean Declaration(s) | Module |
| --- | --- | --- | --- |
| Lemma 2.1 ($\mathbb{R}_i^\ell$, $\mathbb{D}^{\ell m}(s)$) | `BNOS-030718.tex:459-471` | `rateInvOpR`, `schurGeneratorOp` | [`FluidFluidPrelims.lean`](Papers/arxiv_1901_10635/FluidFluidPrelims.lean) |
| Theorem 2.2 (Riccati equation for $\Psi(s)$) | `theo:Psi`, `BNOS-030718.tex:475-484` | `satisfiesOperatorRiccati`, `schurComplement_block_mul` | [`FluidFluidPrelims.lean`](Papers/arxiv_1901_10635/FluidFluidPrelims.lean) |
| Theorem 2.3 (Stationary density & mass) | `theo:density`, `eqn:mass`, `BNOS-030718.tex:519-538` | `stationaryDensityEquations`, `stationaryHittingEquations` | [`FluidFluidPrelims.lean`](Papers/arxiv_1901_10635/FluidFluidPrelims.lean) |
| Lemma 3.1 (Eq. (22), upwind flux identity) | `eqn:lemma`, `BNOS-030718.tex:799-848` | `rowVec_mul_fluxMatrix_eq_neg_fluxJump` | [`UpwindWeakForm.lean`](Papers/arxiv_1901_10635/UpwindWeakForm.lean) |
| Theorem 3.2 (Eq. (26), weak-form ODE system) | `eqn:wf`, `BNOS-030718.tex:850-936` | `dgWeakForm_to_ode_system`, `dgWeakForm_integral_to_ode_system`, `dgWeakForm_pde_to_ode_system` | [`UpwindWeakForm.lean`](Papers/arxiv_1901_10635/UpwindWeakForm.lean) |
| Remark 3.3 (Mass conservation & counterexample) | `rem:conserv`, `BNOS-030718.tex:938-960` | `dg_totalMass_deriv_eq_zero_of_weight_annihilated`, `dg_scalar_totalMass_conserved`, `dg_totalMass_conserved`, `remarkConserv_full_counterexample` | [`UpwindWeakForm.lean`](Papers/arxiv_1901_10635/UpwindWeakForm.lean), [`BandwidthSharing.lean`](Papers/arxiv_1901_10635/BandwidthSharing.lean) |

### Module Summary

| Module | Contents |
| --- | --- |
| [`FluidFluidPrelims.lean`](Papers/arxiv_1901_10635/FluidFluidPrelims.lean) | Section 2 setup: Q-matrix predicate `IsQMatrix`, model `FluidFluidModel`, sign-based domains $\mathcal{F}_i^\pm, \mathcal{F}_i^0$ (Eqs. (1)--(3)) and active phase sets $\mathcal{S}_\pm, \mathcal{S}_0$, one-sided closure boundary sets `leftBoundary`/`rightBoundary`/`leftMinusRightBoundary`/`rightMinusLeftBoundary`, continuous operators $\mathbb{B}$ (`infinitesimalOpB`) and $\mathbb{R}$ (`rateInvOpR`, Lemma 2.1), abstract `[Ring Op]` algebraic equation templates (`schurGeneratorOp`, `satisfiesOperatorRiccati`, `stationaryHittingEquations`, `stationaryDensityEquations`) mirroring Lemma 2.1 and Theorems 2.2--2.3 (Eqs. (8)--(13)), and block Schur-complement inverse identity `schurComplement_block_mul`. |
| [`MeshStencil.lean`](Papers/arxiv_1901_10635/MeshStencil.lean) | Section 3.1 spatial discretization: `MeshStencil`, piecewise-$C^1$ `DGBasis`, one-sided limits at interior and domain boundary nodes (Eqs. (21), (24)), DG expansion `dgApprox` (Eq. (15)), block-diagonal matrices $M$ (`massMatrix`) and $G$ (`stiffMatrix`) (Eqs. (16)--(17)), symmetry of $M$, and invertibility `isUnit_massMatrix_of_blocks`. |
| [`UpwindWeakForm.lean`](Papers/arxiv_1901_10635/UpwindWeakForm.lean) | Section 3.1 basis integral ratio $\eta_{\ell,k}$ (`etaRatio`, Eq. (19)), upwind flux `upwindFluxLeft`/`upwindFluxRight` (Eqs. (18), (20)), block-tridiagonal flux matrix $F_i$ (`fluxMatrix`), Lemma 3.1 / Eq. (22) (`rowVec_mul_fluxMatrix_eq_neg_fluxJump`), integration by parts (`integral_dgApproxMeshDeriv_mul_basis`), Theorem 3.2 / Eq. (26) (`dgWeakForm_to_ode_system`, `dgWeakForm_integral_to_ode_system`, `dgWeakForm_pde_to_ode_system`), and repaired Remark 3.3 (`dg_totalMass_deriv_eq_zero_of_weight_annihilated`, `dg_scalar_totalMass_conserved`, `dg_totalMass_conserved`). |
| [`DGOperators.lean`](Papers/arxiv_1901_10635/DGOperators.lean) | Section 3.1 discrete DG generator $\mathcal{Q}^i$ (`dgGeneratorQ`, Eq. (31)), mesh sign partition `MeshSignPartition`, three-case block approximation $\mathcal{B}_{ij}^{\ell m}$ (`dgApproxBlockB`), quadrature weights $\rho_{i,(k,n)}$ and rate-inverse blocks $\mathcal{R}_i^\ell$ (Eq. (32)), rectangular and square-padded Schur complements $\mathcal{D}^{\ell m}(s)$ (`dgSchurDRect`, `dgSchurD`), discrete Riccati equation (Eq. (33), `satisfiesDiscreteRiccatiRect`, `satisfiesDiscreteRiccati`), and partition-sum theorems. |
| [`WorkedExample.lean`](Papers/arxiv_1901_10635/WorkedExample.lean) | Section 3.2 four-mesh worked example (`exStencil`, `exBasis`, Figure 1, Eqs. (34)--(37)): exact Lebesgue-integral verification of $M$, $G$, $\eta_{1,2}=2$, $\eta_{2,3}=1$, $\eta_{3,4}=1$, $F$, $\mathcal{Q} = (G + F)M^{-1}$, and two-phase operator blocks $\mathcal{B}_{12}^{+-}$, $\mathcal{B}_{11}^{+-}$, $\mathcal{B}_{11}^{--}$. |
| [`BandwidthSharing.lean`](Papers/arxiv_1901_10635/BandwidthSharing.lean) | Section 4 on-off bandwidth-sharing model (`OnOffPhase`, `bandwidthParamsPaper`, `bandwidthGenerator`, drift rates; Table 2, Eqs. (38)--(39)), uniform-interior stencil $\boldsymbol{\omega}_{K,h,\Delta_h}$ (Eq. (40)), star seminorm $\|g\|_\star$ (Eq. (41)) with seminorm proofs and `starSeminorm_const_one`, and compiling witnesses for the discrepancies in `## Formalization Notes` (including `remarkConserv_full_counterexample`). |
