# Nonlinear Optimization of District Heating Networks (`arXiv:1910.06453v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, reformulations, discretizations, and optimization
techniques in *Nonlinear Optimization of District Heating Networks* by Richard Krug, Volker
Mehrmann, and Martin Schmidt (`arXiv:1910.06453v2`).

## Source & Attribution

- **Title**: *Nonlinear Optimization of District Heating Networks*
- **Author(s)**: Richard Krug, Volker Mehrmann, Martin Schmidt
- **Copyright**: Copyright © 2019 Richard Krug, Volker Mehrmann, Martin Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1910.06453 (`arXiv:1910.06453v2`); arXiv `math.OC` (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_1910_06453` and are verified under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms
and zero unproved conjecture hypotheses.

- **Formalized mathematical content (Sections 2–6)**:
  - **Section 2 (`model.tex`)**: Directed district heating network graph $(\mathcal{V}, \mathcal{A})$
    partitioned into forward-flow and backward-flow vertices and forward-flow, backward-flow,
    consumer, and depot arcs; 1D compressible and incompressible Euler pipe equations; Nikuradse
    turbulent friction law; constant-density spatial pressure linearity and integrated momentum
    balance; thermal energy PDE; nodal mass conservation, cut-flow identities, pressure continuity,
    and Richmann temperature mixing; consumer and depot constraints (including ramp bounds and
    stagnation-pressure uniqueness); operational box bounds, continuous integral objective, and full
    PDE-constrained optimization problem.
  - **Section 3 (`discretizations.tex`)**: Uniform temporal and spatial grids; implicit Euler
    momentum discretization (unconditional step existence and uniqueness); method-of-lines spatial
    semi-discretization; implicit Euler upwind space-time thermal scheme (closed-form update, unique
    cell solvability, and grid-wide discrete maximum/minimum principle); central-difference interior
    spatial stencil with backward end-of-pipe closure and quadratic exactness vs. first-order
    backward bias; discretized ramp and mass-balance constraints; and trapezoidal cost quadrature
    bridged to `intervalIntegral.compositeTrapezoidal` with $O(\Delta t^2)$ $C^2$ error bound and
    convergence as $N \to \infty$.
  - **Section 4 (`mixing-model-mpcc.tex`, `mixing-model-nlp.tex`)**: MPCC positive/negative
    mass-flow splitting ($\beta_a = \max\{0, q_a\}$, $\gamma_a = \beta_a - q_a$), complementarity
    equivalence (`Complementarity.IsNCPSolution`), and exact equivalence between `HasMPCCMixing` and
    Richmann mixing; smooth NLP nodal enthalpy balance and slack-lifted temperature-propagation
    equations (`HasThermalBalance`, `HasTempPropagation`, `HasNoAbsTempPropagation`) with exact
    equivalence to Richmann mixing under positive nodal inflows (plus counterexample when nodal
    inflow vanishes); nonconvexity of the Bouligand tangent cones (`posTangentConeAt`) at zero flow,
    failure of the Abadie constraint qualification (`HasAbadieCQ`) for both MPCC and NLP models, and
    strict inclusion `mpccCone2D ⊂ nlpInCone2D` matching Figure 3.
  - **Section 5 (`optimization-techniques.tex`)**: Multi-step `HorizonNLP` model, Weierstrass
    existence and attainment theorems (`IsStepOptimal`, `IsInstControlRun`, `IsHorizonOptimal`,
    `IsPenalizedStepOptimal`, `IsPenalizedInstControlRun`, and `IsPenalizedHorizonOptimal`) under
    sublevel compactness, compact domains, `CompactSpace`, proper pseudometric bounded sublevels,
    and `cocompact` coercivity; single-step KKT necessity under LICQ
    (`Optimization.NonlinearProgram.IsKKTPoint`); instantaneous control Algorithm 1
    (`runInstControl`, global horizon feasibility, and strict greedy suboptimality on a smooth
    two-step instance); slack-relaxed $\ell_1$ penalty formulations bridged to
    `Optimization.l1Violation` and `Optimization.l1Merit` with weight-escalation guarantees, exact
    zero-slack and penalty-threshold equivalences, and a smooth joint attainment witness; Algorithm 2
    topological flow-direction presolve via 2-edge-connected bridge-forest contraction
    (`Graph.bridgeForest`), cut-flow sign soundness, smoothed $C^\infty$ friction terms, presolved
    MPCC and NLP mixing reductions, and Section 5.4 stationary initial-condition model with closed
    exponential pipe cooling curves and global network thermal conservation.
  - **Section 6 (`numerical-results.tex`)**: Formalization of the mathematical mechanisms analyzed
    in Section 6: tree-vs.-cycle bridge presolve behavior (`cycleBridgeNetwork`), $\ell_1$ penalty
    specialization, strict antitonicity of consumer mass flow with respect to inlet supply
    temperature (`HasConsumerAt.massFlow_strictAnti_inletTemp`), and $\varepsilon$-relaxed consumer
    return-temperature and depot stagnation-pressure constraints (`HasRelaxedConsumers`,
    `HasRelaxedDepotAlg`). Empirical GAMS solver runtime tables and numerical control trajectories
    reported for the external `AROMA` and `STREET` benchmark instances are computational experiments
    outside theorem scope.

## Formalization Notes

Two mathematical discrepancies were encountered in Section 5.3 (*A Preprocessing Technique for
Fixing Flow Directions*, `optimization-techniques.tex`,
`arXiv:1910.06453v2`), together with machine-checked counterexamples and repaired formulations in
`Papers.arxiv_1910_06453.FlowPresolve`:

1. **Presolved Pipe Friction Display (`optimization-techniques.tex:273-282`, `arXiv:1910.06453v2`)**:
   After establishing $v_a \ge 0$ on $a \in \mathcal{A}_{\mathrm{pos}}$ and $v_a \le 0$ on
   $a \in \mathcal{A}_{\mathrm{neg}}$, the display equates each branch expression to `= 0` (which
   would force $v_a = 0$ whenever $\lambda_a, \rho_a, D_a > 0$) and repeats the domain
   $(\mathcal{A}_{\mathrm{ff}} \cup \mathcal{A}_{\mathrm{bf}}) \cap \mathcal{A}_{\mathrm{pos}}$ on
   the negative-velocity branch instead of
   $(\mathcal{A}_{\mathrm{ff}} \cup \mathcal{A}_{\mathrm{bf}}) \cap \mathcal{A}_{\mathrm{neg}}$.
   `Papers.arxiv_1910_06453.exists_feasible_simpleLoopNetwork_friction_ne_zero` constructs a
   stationary-feasible state on `simpleLoopNetwork` where the friction term on
   $(0, 1) \in (\mathcal{A}_{\mathrm{ff}} \cup \mathcal{A}_{\mathrm{bf}}) \cap
   \mathcal{A}_{\mathrm{pos}}$ is strictly positive (refuting both `= 0` and equality with its
   negation); `Papers.arxiv_1910_06453.presolvedFrictionTerm` defines the piecewise replacement
   expression with $(\mathcal{A}_{\mathrm{ff}} \cup \mathcal{A}_{\mathrm{bf}}) \cap
   \mathcal{A}_{\mathrm{neg}}$ on the third branch,
   `Papers.arxiv_1910_06453.presolvedFrictionTerm_eq_pipeFrictionTerm` proves exact pointwise
   agreement under the presolve flow-sign bounds, and
   `Papers.arxiv_1910_06453.contDiff_presolvedFrictionTerm_of_mem` proves $C^\infty$ smoothness in
   $v_a$ on $\mathcal{A}_{\mathrm{pos}} \cup \mathcal{A}_{\mathrm{neg}}$.

2. **Zero-Flow Boundary in Presolved MPCC and NLP Mixing (`optimization-techniques.tex:310-325,340-363`, `arXiv:1910.06453v2`)**:
   Under weak sign bounds ($v_a \ge 0, q_a \ge 0$ on $\mathcal{A}_{\mathrm{pos}}$ and
   $v_a \le 0, q_a \le 0$ on $\mathcal{A}_{\mathrm{neg}}$), replacing the outflow complementarity /
   propagation conditions by $0 = T_{a:u}(t) - T_u(t)$ on
   $\delta^{\mathrm{out}}(u) \cap \mathcal{A}_{\mathrm{pos}}$ and
   $\delta^{\mathrm{in}}(u) \cap \mathcal{A}_{\mathrm{neg}}$ is unconditionally sound in the
   forward direction (`Papers.arxiv_1910_06453.Network.HasPresolvedMPCCMixing.hasMPCCMixing`,
   `Papers.arxiv_1910_06453.Network.HasPresolvedNoAbsTempPropagation.hasTempPropagation`), but
   the reverse implication requires strict flow positivity/negativity because zero-demand consumer
   arcs in $\mathcal{A}_{\mathrm{pos}}$ can have $q_c(t) = 0$ and $T_{c:u}(t) \neq T_u(t)$.
   `Papers.arxiv_1910_06453.exists_stationaryFeasible_not_presolvedMixing` constructs a 4-node
   counterexample on `twoConsumerLoopNetwork` with strictly positive nodal inflows satisfying
   `IsStationaryFeasible`, `Network.HasMPCCMixing`, and `Network.HasNoAbsTempPropagation` while
   refuting `Network.HasPresolvedMPCCMixing` and `Network.HasPresolvedNoAbsTempPropagation`;
   `Papers.arxiv_1910_06453.Network.hasPresolvedMPCCMixing_iff_hasMPCCMixing_of_strict` and
   `Papers.arxiv_1910_06453.Network.exists_hasPresolvedNoAbsTempPropagation_iff_of_strict`
   establish two-way equivalence under strict flow signs.

## Module Map

| Module | File | Description |
| :--- | :--- | :--- |
| `Papers.arxiv_1910_06453.NetworkTopology` | `NetworkTopology.lean` | Directed network topology, $\delta$-incidence sets, `inflowArcs`/`outflowArcs`, nodal mass balance, cut conservation, pressure continuity, and Richmann mixing |
| `Papers.arxiv_1910_06453.PipePhysics` | `PipePhysics.lean` | `Pipe` and `Fluid` carriers, Nikuradse friction, compressible/incompressible/constant-density 1D Euler and thermal PDEs, and stationary exponential temperature curves |
| `Papers.arxiv_1910_06453.Discretization` | `Discretization.lean` | Time/space grids, implicit Euler momentum and upwind thermal schemes, discrete maximum principle, central differences, ramp bounds, and trapezoidal cost quadrature |
| `Papers.arxiv_1910_06453.ContinuousControl` | `ContinuousControl.lean` | Consumer and depot equations, mass-flow/temperature tradeoff, pressure uniqueness, continuous PDE control problem, stationary initial conditions, and global energy balance |
| `Papers.arxiv_1910_06453.MixingModels` | `MixingModels.lean` | MPCC flow-splitting and mixing, smooth NLP enthalpy/propagation mixing, Richmann equivalences, zero-flow Abadie CQ failure, and 2D tangent-cone geometry |
| `Papers.arxiv_1910_06453.OptimizationCore` | `OptimizationCore.lean` | Core `HorizonNLP`, `StepSlacks`, `SlackWeights`, `stepWeightedL1Penalty`, `weightedL1SlackPenalty`, and slack-relaxed feasibility/optimality definitions |
| `Papers.arxiv_1910_06453.OptimizationAttainment` | `OptimizationAttainment.lean` | Weierstrass existence and attainment for single-step, instantaneous-control, full-horizon, and general slack-penalized problems, plus minimal-slack $\ell_1$ continuity |
| `Papers.arxiv_1910_06453.OptimizationPenalty` | `OptimizationPenalty.lean` | Single-step KKT necessity under LICQ, instantaneous control (global feasibility and strict greedy suboptimality), weighted $\ell_1$ violation envelopes, weight escalation, and exact $\ell_1$-penalty equivalences |
| `Papers.arxiv_1910_06453.OptimizationTechniques` | `OptimizationTechniques.lean` | Quadrature bridge (`discrCost_eq_totalObj`) and weighted-$\ell_1$ Weierstrass attainment re-exporting `OptimizationCore`, `OptimizationAttainment`, and `OptimizationPenalty` |
| `Papers.arxiv_1910_06453.DiscretizedControl` | `DiscretizedControl.lean` | Full finite-dimensional discretized Richmann, MPCC, and smooth NLP control models, projection equivalences, and concrete `HorizonNLP` instantiation |
| `Papers.arxiv_1910_06453.FlowPresolve` | `FlowPresolve.lean` | Pipe multigraph `pipeGraph`, 2-edge-connected `bridgeForest`, Algorithm 2 flow-direction presolve, cut-flow sign soundness, smoothed friction, and presolved MPCC/NLP mixing |
