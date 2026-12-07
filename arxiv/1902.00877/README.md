# Topology Optimization with Bilevel Knapsack: An Efficient 51 Lines MATLAB Code (`arXiv:1902.00877v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 formalization of Vittorio Latorre's paper on discrete `0-1` structural topology
optimization via bilevel unit-weight knapsack programming and finite-element sensitivity analysis.

## Formalization Notes

The notes below record three mathematical and terminological discrepancies encountered when
formalizing Vittorio Latorre, *Topology Optimization with Bilevel Knapsack: An Efficient 51 Lines
MATLAB Code* (`arXiv:1902.00877v1`, `TOSSE1.tex`). Each item cites
the exact compiled TeX location in `arXiv:1902.00877v1`, summarizes the discrepancy, points to a
compiling Lean 4 counterexample on canonical carriers satisfying the paper's standing assumptions,
and states the corresponding amended theorem.

---

### 1. Retained Negative Sign in Sensitivity Coefficients Under Maximization (Eq. (6))

- **Location in `arXiv:1902.00877v1`**: `TOSSE1.tex`, Section 2, lines
  158–169, together with Section 3, line 196.
- **Note**: In Eq. (2) (lines 117–124), the upper-level design problem
  is posed as a minimization $\min_{\boldsymbol{\rho}} \Phi(\mathbf{u}, \boldsymbol{\rho})$ with
  linearized objective $\Phi(\mathbf{u}, \boldsymbol{\rho}) = \sum_{e=1}^n c_e(\mathbf{u}) \rho_e$
  and negative compliance-style coefficients $c_e = -\rho_e \mathbf{u}_e^T \mathbf{K}_e
  \mathbf{u}_e < 0$ (lines 158–160). When recasting Eq. (2) into the unit-weight
  knapsack formulation Eq. (6) (lines 163–169), the objective sense is changed from
  $\min_{\boldsymbol{\rho}}$ to $\max_{\boldsymbol{\rho}} \sum_{e=1}^n c_e(\mathbf{u}) \rho_e$
  subject to $\sum_{e=1}^n \rho_e \le V$ without flipping the minus sign in $c_e$. Under the
  stated negativity $c_e < 0$ and any nonnegative volume budget $V \ge 0$, every nonzero binary
  design yields a strictly negative objective sum, so the unique global maximizer of
  Eq. (6) as printed is the all-void vector $\boldsymbol{\rho} = \mathbf{0}$ rather
  than the capacity-filling descending-sort vector described in Section 3, line 196.
- **Lean 4 counterexamples**:
  - `Papers.arxiv_1902_00877.erratum1_cantilever2x1_printed_biles_counterexample`
    (`Papers/arxiv_1902_00877/BeamSynthesis.lean`): on a concrete two-element (`2 × 1`) 2D
    plane-stress $Q_1$ finite-element cantilever beam (`E₀ = 1`, `ν = 3/10`, initial solid design
    $\boldsymbol{\rho} = \mathbf{1}$, capacity $V = 1$) at its exact finite-element equilibrium
    displacement $\mathbf{u}^* \in \mathcal{U}_a$, virtual work establishes strictly positive
    strain energy on both elements (`Papers.arxiv_1902_00877.forall_elemStrainEnergy_cantilever2x1_pos`),
    so $c_e = -\rho_e (\mathbf{u}_e^*)^T \mathbf{K}_e \mathbf{u}_e^* < 0$ on every element,
    $\boldsymbol{\rho} = \mathbf{0}$ is the unique global maximizer of Eq. (6), and
    descending-sort greedy selection (`greedyUnitKnapsackDesign σ 1`) is strictly suboptimal for
    the printed maximization objective.
  - `Papers.arxiv_1902_00877.unique_zero_maximizer_of_neg_coeff` and
    `Papers.arxiv_1902_00877.greedyUnitKnapsackDesign_lt_zero_of_neg_coeff`
    (`Papers/arxiv_1902_00877/UnitKnapsack.lean`): general finite-set characterization for any
    strictly negative coefficient vector.
- **Amended theorems**:
  - Using nonnegative strain-energy sensitivities $w_e = -c_e = \rho_e \mathbf{u}_e^T \mathbf{K}_e
    \mathbf{u}_e \ge 0$ from Eq. (5) (or ersatz sensitivities
    $(\rho_e + E_{\min}) \mathbf{u}_e^T \mathbf{K}_e \mathbf{u}_e \ge 0$ from Section 3, line 186),
    sorting $w_e$ in descending order and setting the top $\min(n, \lfloor V \rfloor)$ entries to
    $1$ globally maximizes $\sum_{e=1}^n w_e \rho_e$ and simultaneously globally minimizes
    $\sum_{e=1}^n c_e \rho_e$ over $\{\boldsymbol{\rho} \in \{0, 1\}^n \mid \sum_{e=1}^n \rho_e
    \le V\}$: see `Papers.arxiv_1902_00877.isMaxOn_knapsackLinearObj_greedyUnitKnapsackDesign`,
    `Papers.arxiv_1902_00877.isMinOn_knapsackLinearObj_greedyUnitKnapsackDesign_of_nonpos`
    (`Papers/arxiv_1902_00877/UnitKnapsack.lean`), and
    `Papers.arxiv_1902_00877.isMaxOn_tosseTrajectory`
    (`Papers/arxiv_1902_00877/BilevelFormulation.lean`).

---

### 2. Typographical Dimension $\mathbb{R}^{n \times n}$ vs. $\mathbb{R}^{m \times m}$ of the Global Stiffness Matrix

- **Location in `arXiv:1902.00877v1`**: `TOSSE1.tex`, Section 2, lines
  138–140.
- **Note**: Section 2 defines $n$ as the number of mesh elements ($n = \mathrm{nelx} \cdot
  \mathrm{nely}$ in 2D and $n = \mathrm{nelx} \cdot \mathrm{nely} \cdot \mathrm{nelz}$ in 3D,
  line 100) and $m$ as the global nodal displacement dimension ($m = 2(\mathrm{nelx} + 1)
  (\mathrm{nely} + 1)$ in 2D and $m = 3(\mathrm{nelx} + 1)(\mathrm{nely} + 1)(\mathrm{nelz} + 1)$
  in 3D, line 104), with $\mathbf{u} \in \mathcal{U}_a \subseteq \mathbb{R}^m$ and $\mathbf{f} \in
  \mathbb{R}^m$ (line 112). Line 140 writes $\mathbf{K}(\boldsymbol{\rho}) \in
  \mathbb{R}^{n \times n}$ for the assembled global stiffness matrix appearing in the quadratic
  form $\frac{1}{2} \mathbf{u}^T \mathbf{K}(\boldsymbol{\rho}) \mathbf{u} - \mathbf{u}^T \mathbf{f}$
  of Eq. (3), whereas matrix-vector compatibility with $\mathbf{u} \in \mathbb{R}^m$
  requires $\mathbf{K}(\boldsymbol{\rho}) \in \mathbb{R}^{m \times m}$ ($n < m$ for all mesh sizes).
- **Lean 4 counterexamples**:
  - `Papers.arxiv_1902_00877.elemCount2D_lt_dofCount2D`,
    `Papers.arxiv_1902_00877.elemCount2D_ne_dofCount2D`,
    `Papers.arxiv_1902_00877.elemCount3D_lt_dofCount3D`, and
    `Papers.arxiv_1902_00877.elemCount3D_ne_dofCount3D`
    (`Papers/arxiv_1902_00877/ElasticDiscretization.lean`), establishing $n < m$ (hence $n \neq m$)
    for all 2D and 3D grid dimensions.
- **Formalized statement**:
  - `Papers.arxiv_1902_00877.assembledStiffness` (`Papers/arxiv_1902_00877/ElasticDiscretization.lean`)
    assembles $\mathbf{K}(\boldsymbol{\rho}) = \sum_e w_e \mathbf{L}_e^T \mathbf{K}_e \mathbf{L}_e
    \in \mathrm{Matrix}\,(\mathrm{Fin}\,m)\,(\mathrm{Fin}\,m)\,\mathbb{R}$ via element-to-global
    extraction matrices $\mathbf{L}_e \in \mathrm{Matrix}\,(\mathrm{Fin}\,d_{\mathrm{loc}})\,
    (\mathrm{Fin}\,m)\,\mathbb{R}$, satisfying the quadratic assembly identity
    `Papers.arxiv_1902_00877.quad_assembledStiffness_eq_sum`.

---

### 3. "Sub-Polynomial Time" Terminology for Sorting-Based Unit-Weight Knapsack Selection

- **Location in `arXiv:1902.00877v1`**: `TOSSE1.tex`, Abstract (line 59), Section 1 (line 77), and
  Section 3 (lines 196 and 199).
- **Note**: The text refers to solving the same-size-element `0-1` knapsack subproblem via
  descending sorting of $\mathbf{c} \in \mathbb{R}^n$ (`sort` in MATLAB, line 196) as running in
  "sub-polynomial time" (contrasting it with exponential/NP-hard general `0-1` knapsack). Under
  standard complexity-theoretic usage, sub-polynomial time denotes $n^{o(1)}$ (hence strictly fewer
  than $n$ coordinate inspections for large $n$), whereas sorting $n$ sensitivities takes
  polynomial comparison time and any correct deterministic solver for capacity $1 \le K < n$ on
  positive sensitivity vectors must inspect all $n$ coordinates in the worst case.
- **Lean 4 counterexample**:
  - `Papers.arxiv_1902_00877.not_exists_sublinear_query_unitKnapsack_solver`
    (`Papers/arxiv_1902_00877/UnitKnapsack.lean`): for every $n \ge 2$, $1 \le K < n$, and any
    subset $Q \subsetneq \mathrm{Fin}\,n$ of $|Q| < n$ queried coordinates, no deterministic map
    depending only on $\mathbf{w}|_Q$ returns a global maximizer of the unit-weight `0-1` knapsack
    problem across all strictly positive sensitivity vectors $\mathbf{w} \in (0, \infty)^n$.
- **Amended theorems**:
  - Polynomial comparison-sort upper bound (`Papers.arxiv_1902_00877.insertionSortDesc_perm`,
    `Papers.arxiv_1902_00877.pairwise_ge_insertionSortDesc`, and
    `Papers.arxiv_1902_00877.insertionSortComparisons_le_sq`) together with exact optimality of
    descending-sort prefix selection
    (`Papers.arxiv_1902_00877.isMaxOn_knapsackLinearObj_greedyUnitKnapsackDesign`) in
    `Papers/arxiv_1902_00877/UnitKnapsack.lean`.

## Source & Attribution

- **Title**: *Topology Optimization with Bilevel Knapsack: An Efficient 51 Lines MATLAB Code*
- **Author**: Vittorio Latorre (Faculty of Science and Technology, Federation University Australia)
- **Copyright**: Copyright © 2019 Vittorio Latorre (retained under the Creative Commons license
  below)
- **Source**: https://arxiv.org/abs/1902.00877 — formalized version: `arXiv:1902.00877v1`
  (submitted 2019-02-03; `TOSSE1.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary: https://creativecommons.org/licenses/by/4.0/ — full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available"
  basis without warranties of any kind, as set out in Section 5 (Disclaimer of Warranties and
  Limitation of Liability) of the CC BY 4.0 legal code
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1902_00877/*.lean`)
  together with `README.md` constitute an AI-generated formalization adapted and translated from
  the `arXiv:1902.00877v1` preprint into machine-checked Lean 4 definitions, theorems, and proofs.
  No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Scope

- **Covered vs. empirical content**:
  - **Formalized in Lean 4**: continuum total potential energy (Eq. (1)), structured
    2D rectangular ($Q_1$ bilinear plane-stress) and 3D hexahedral ($Q_1$ trilinear isotropic
    3D elastic) finite-element discretizations and Lebesgue cell partitions, discrete quadratic
    potential energy (Eq. (3)) and reduced free-DOF linear-system (`mldivide`)
    equivalence, Clapeyron compliance duality, partial and implicit equilibrium-manifold adjoint
    sensitivity derivatives (Eq. (4) and Eq. (5)), binary $p > 1$ penalization
    invariance, general and unit-weight `0-1` knapsack formulations (Eq. (2) and
    repaired Eq. (6), with lower-level variational coercivity `IsPosDefOnAdmissible` and
    `0 < Emin` enforced across `IsBilevelKnapsackOptimal` and all `TOSSE` trajectory guarantees),
    descending-sort greedy global optimality, the iterative `TOSSE`
    volume-reduction algorithm and its finite-step target-volume convergence, and concrete
    half-MBB, 2D cantilever (including vertical reflection symmetry vs. odd-budget tie-breaking and
    reflection symmetrization), and 3D cantilever (`TOSSE3D`) models.
  - **Outside deductive scope**: hardware wall-clock timing and floating-point cost comparisons
    across MATLAB implementations in Tables 1–3 (Sections 4 and 5.1) and the external MATLAB script
    `tosse.m` referenced via `\lstinputlisting{tosse.m}` in Appendix A (which is absent from the
    staged arXiv source archive).
- **Source discrepancies**: Three statement and notation discrepancies in `arXiv:1902.00877v1` (the
  retained minus sign in $c_e < 0$ under maximization in Eq. (6), the global stiffness
  dimension $\mathbb{R}^{n \times n}$ vs. $\mathbb{R}^{m \times m}$, and "sub-polynomial time"
  terminology for sorting-based unit-weight knapsack selection) are documented with compiling
  counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`TOSSE1.tex`) | Lean 4 module(s) | Formalized mathematical content |
|:--- |:--- |:--- |
| Section 1 (ll. 67–91) | `Papers.arxiv_1902_00877.UnitKnapsack` | Hard `{0, 1}` binary designs (`lpFractionalityRate = 0`) vs. fractional continuous relaxations |
| Section 2 (Eqs. (1)–(3), ll. 93–145) | `Papers.arxiv_1902_00877.ElasticDiscretization` | Continuum potential energy (Eq. (1)), 2D/3D mesh partitions and uniform Lebesgue cell volumes, integrated $8 \times 8$ plane-stress $Q_1$ stiffness matrix, rigid-body kernel, and reduction to Eq. (3) |
| Section 2 (Eqs. (2)–(6), ll. 116–175) | `Papers.arxiv_1902_00877.UnitKnapsack`, `Papers.arxiv_1902_00877.BilevelFormulation` | Kinematically admissible subspace $\mathcal{U}_a$, lower-level variational equilibrium, Clapeyron compliance identity, implicit adjoint sensitivity derivatives (Eq. (4) & Eq. (5)), $p > 1$ binary optimality invariance, coupled bilevel attainment, and `TOSSE` volume-reduction schedule |
| Section 3 (ll. 176–199) | `Papers.arxiv_1902_00877.UnitKnapsack`, `Papers.arxiv_1902_00877.BilevelFormulation` | Reduced free-DOF `mldivide` linear system, $E_{\min} > 0$ ersatz stiffness coercivity, descending-sort greedy global optimality, fixed-point halting criterion, and sorting/query complexity bounds |
| Section 4 (Figure 1(a), Table 1, ll. 201–367) | `Papers.arxiv_1902_00877.BeamModels`, `Papers.arxiv_1902_00877.BeamSynthesis` | Half-MBB beam boundary conditions, unconditional stiffness positive definiteness, positive compliance, and Table 1 (`180 × 60`, $\mu = 0.97$, $V_{\mathrm{perc}} = 0.5$) trajectory properties |
| Section 5.1 (Figure 1(b), Table 4, Figure 2, ll. 372–428) | `Papers.arxiv_1902_00877.BeamModels`, `Papers.arxiv_1902_00877.BeamSynthesis` | 2D cantilever beam (`fixeddofs`, mid-height right-edge load), exact vertical reflection symmetry of sensitivities for even `nely`, Figure 2 (`300 × 100`, $\mu = 0.97$) step-2 odd-budget (`28227`) symmetry obstruction, `symmetrizeDesignY`, odd-`nely` load asymmetry, and `2 × 1` virtual-work equilibrium counterexample |
| Section 5.2 (Figure 3, ll. 429–447) | `Papers.arxiv_1902_00877.BeamModels3D`, `Papers.arxiv_1902_00877.BeamSynthesis` | 3D isotropic Voigt elasticity, 24-DOF trilinear hexahedral $Q_1$ stiffness matrix, left-face clamped 3D cantilever coercivity, and Figure 3 (`60 × 20 × 4`, $V_{\mathrm{perc}} = 0.3$) `TOSSE3D` binary and volume guarantees |

### Equation-to-Declaration Mapping

| `TOSSE1.tex` item | Key Lean 4 declaration(s) |
|:--- |:--- |
| Eq. (1) (l. 95) | `Papers.arxiv_1902_00877.continuumPotentialEnergy`, `Papers.arxiv_1902_00877.continuumPotentialEnergy_hooke` |
| Eq. (2) (ll. 117–124) | `Papers.arxiv_1902_00877.IsWeightedKnapsackFeasible`, `Papers.arxiv_1902_00877.IsBilevelKnapsackOptimal`, `Papers.arxiv_1902_00877.exists_isBilevelKnapsackOptimal`, `Papers.arxiv_1902_00877.isBilevelKnapsackOptimal_neg_energy_iff_compliance` |
| Eq. (3) (l. 137) | `Papers.arxiv_1902_00877.assembledStiffness`, `Papers.arxiv_1902_00877.discretePotentialEnergy`, `Papers.arxiv_1902_00877.sum_q1Strain_integral_eq_discretePotentialEnergy` |
| Eq. (4) (l. 147) | `Papers.arxiv_1902_00877.simpSensitivity`, `Papers.arxiv_1902_00877.hasDerivAt_discretePotentialEnergy_simpDensity`, `Papers.arxiv_1902_00877.hasDerivAt_equilibriumPotentialEnergy_simpDensity`, `Papers.arxiv_1902_00877.hasDerivAt_structuralCompliance_simpDensity` |
| Eq. (5) (l. 153) | `Papers.arxiv_1902_00877.quadSensitivity`, `Papers.arxiv_1902_00877.simpSensitivity_two_eq_quadSensitivity`, `Papers.arxiv_1902_00877.hasDerivAt_equilibriumPotentialEnergy_quadDensity` |
| Eq. (6) (ll. 163–169) | `Papers.arxiv_1902_00877.IsUnitKnapsackFeasible`, `Papers.arxiv_1902_00877.isMaxOn_knapsackLinearObj_greedyUnitKnapsackDesign`, `Papers.arxiv_1902_00877.isMinOn_knapsackLinearObj_greedyUnitKnapsackDesign_of_nonpos`, `Papers.arxiv_1902_00877.unique_zero_maximizer_of_neg_coeff`, `Papers.arxiv_1902_00877.erratum1_cantilever2x1_printed_biles_counterexample` |
| Figure 1(a) & Table 1 (ll. 204, 228) | `Papers.arxiv_1902_00877.mbbFixedDofs2D`, `Papers.arxiv_1902_00877.mbbLoad2D`, `Papers.arxiv_1902_00877.mbbTable1_tosseTrajectory_benchmark` |
| Figure 1(b) & Figure 2 (ll. 206, 413) | `Papers.arxiv_1902_00877.cantileverFixedDofs2D`, `Papers.arxiv_1902_00877.cantileverLoad2D`, `Papers.arxiv_1902_00877.cantileverFig2_tosseTrajectory_symmetry` |
| Figure 3 (l. 430) | `Papers.arxiv_1902_00877.cantileverFixedDofs3D`, `Papers.arxiv_1902_00877.cantileverLoad3D`, `Papers.arxiv_1902_00877.cantileverFig3_tosse3D_benchmark` |
