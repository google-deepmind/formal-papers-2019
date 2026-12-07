# Formalization of `arXiv:1911.04547` — *Surrogate Models in Bidirectional Optimization of Coupled Microgrids*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Manuel Baumann, Sara Grundel, Philipp Sauerteig, and Karl Worthmann, *Surrogate Models
  in Bidirectional Optimization of Coupled Microgrids*
  ([`arXiv:1911.04547v1`](https://arxiv.org/abs/1911.04547))
- **Modules**: `Papers/arxiv_1911_04547/{UpperModel,LowerModel,Bidirectional,ADMM,SurrogatesMPC}.lean`
  (`namespace Papers.arxiv_1911_04547`)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
  `sorry`s and zero custom or external-pillar axioms.

## Formalization Notes

The notes below record statement and proof discrepancies encountered while formalizing Manuel Baumann,
Sara Grundel, Philipp Sauerteig, and Karl Worthmann, *Surrogate Models in Bidirectional
Optimization of Coupled Microgrids* ([`arXiv:1911.04547v1`](https://arxiv.org/abs/1911.04547),
`arxiv-version.tex`).

### 1. Averaged Discharging Term in the Proof of Proposition 1 (`arxiv-version.tex`, line 501, `arXiv:1911.04547v1`)

- **Source location**: Section 4.1 (*Well-posedness*), proof of Proposition 1, fourth displayed
  equation (`arxiv-version.tex`, line 501, `arXiv:1911.04547v1`):
  $$\bar{z}(k+n) = \bar{w}(k+n) + \bar{u}^+(k+n) + \bar{\gamma}\,\bar{u}^-(k+n).$$
- **Note**: In Section 2.2 (Eq. (3b), line 217) and the statement of Proposition 1 (line 491),
  each subsystem $i \in \{1, \dots, \mathcal{I}\}$ has its own discharging conversion efficiency
  $\gamma_i \in (0, 1]$, with individual power demand
  $z_i(n) = w_i(n) + u_i^+(n) + \gamma_i u_i^-(n)$. Averaging over $i \in \{1, \dots, \mathcal{I}\}$
  yields the weighted average $\frac{1}{\mathcal{I}} \sum_{i=1}^{\mathcal{I}} \gamma_i u_i^-(k+n)$,
  which in general does not equal the product of averages
  $\bar{\gamma}\,\bar{u}^-(k+n) = \left(\frac{1}{\mathcal{I}} \sum_{i=1}^{\mathcal{I}} \gamma_i\right)
  \left(\frac{1}{\mathcal{I}} \sum_{i=1}^{\mathcal{I}} u_i^-(k+n)\right)$ when $\gamma_i$ varies
  across subsystems.
- **Lean counterexample on genuine carriers**:
  `Papers.arxiv_1911_04547.erratum1_prop1_avg_gamma_counterexample` in
  `Papers/arxiv_1911_04547/LowerModel.lean` exhibits a two-agent microgrid (`I = 2`, horizon
  `N = 2`, `T = 0.5`, `α_i = β_i = 1`, `C_i = 1`, `uMin = -0.24`, `uMax = 0.25`, initial states
  `x_i(k) = 0.5 ∈ [0, C_i]`) with `γ_1 = 1`, `γ_2 = 1 / 2`, and feasible controls
  `u_1(k) = (0, -0.2)`, `u_2(k) = (0, 0)` satisfying all constraints in Eq. (4), for
  which $\bar{z}(k) = -0.1$ while $\bar{w}(k) + \bar{u}^+(k) + \bar{\gamma}\,\bar{u}^-(k) = -0.075$.
- **Amended identity and impact on Proposition 1**:
  `Papers.arxiv_1911_04547.mgAvgOutput_eq_add_weighted_discharge` proves the exact identity
  $$\bar{z}(n) = \bar{w}(n) + \bar{u}^+(n) + \frac{1}{\mathcal{I}} \sum_{i=1}^{\mathcal{I}} \gamma_i u_i^-(n)$$
  for arbitrary subsystem parameters, and `Papers.arxiv_1911_04547.mgAvgOutput_eq_homogeneous_gamma`
  recovers the factored form whenever $\gamma_i = \gamma_j$ for all $i, j$. Because the exact
  averaged output still depends on the individual net consumptions $(w_1, \dots, w_{\mathcal{I}})$
  exclusively through their average $\bar{w}$ (with fixed constant battery parameters
  $\{T, \alpha_i, \beta_i, \gamma_i, C_i, \bar{u}_i, \underline{u}_i\}$), the statement of
  Proposition 1 itself requires no extra hypothesis and is proved in full generality in
  `Papers.arxiv_1911_04547.prop1_wellPosed` and
  `Papers.arxiv_1911_04547.lowerSolutionMap_eq_mgAvg_of_isLowerOptimal`
  (`Papers/arxiv_1911_04547/SurrogatesMPC.lean`).

## Source & Attribution

- **Title**: *Surrogate Models in Bidirectional Optimization of Coupled Microgrids*
- **Author(s)**: Manuel Baumann, Sara Grundel, Philipp Sauerteig, and Karl Worthmann
- **Source**: [https://arxiv.org/abs/1911.04547](https://arxiv.org/abs/1911.04547) (formalized
  version: [`arXiv:1911.04547v1`](https://arxiv.org/abs/1911.04547v1), 2019-11-11)
- **Copyright**: Copyright © 2019 Manuel Baumann, Sara Grundel, Philipp Sauerteig, and Karl
  Worthmann (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its
  disclaimer of warranties and limitation of liability (Section 5 of
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1911_04547/*.lean`) and
  accompanying `README.md` documentation are an AI-generated formalization adapted from the source
  preprint: mathematical definitions, optimization formulations, propositions, theorems, and remarks
  were translated into Lean 4 declarations with machine-checked proofs (with one proof-step
  averaging discrepancy documented in `## Formalization Notes`). Nothing in this formalization
  implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Scope

This formalization covers all mathematical definitions, optimization problems, algorithmic
formulations, propositions, theorems, and mathematical remarks in `arXiv:1911.04547v1` using standard
Lean axioms on top of `Mathlib`, `TauCeti`, and `PaperLib`:

1. **Upper-level coupled microgrid energy exchange (§2.1 & Remark 3, `UpperModel.lean`)**:
   Network topology sets $\Delta$, one-way power-exchange feasible sets $\mathbb{D}^\delta$,
   compactness, non-convexity whenever a bidirectional transmission line exists, least-squares
   exchange cost $\mathcal{J}(\bar{z}, \delta)$ (Eq. (1)), decoupling under $\delta(n) = I_\Xi$,
   global existence of optimal exchange schedules (Eq. (2)), stagewise parallelization across $n$,
   and $\varepsilon$-smoothed feasible sets $\delta_{\kappa\nu}(n)\delta_{\nu\kappa}(n) \le \varepsilon$.
2. **Lower-level residential storage dynamics & convexity (§2.2, `LowerModel.lean`)**:
   Discrete-time battery dynamics (Eq. (3)) and affine state-of-charge rollout via
   `Dynamics.stateRollout`, coupled charging/discharging constraints (Eq. (4)), nonemptiness,
   compactness, and convexity of the horizon-$N$ feasible output sets $\mathbb{D}_{\kappa_i}$ and
   $\mathbb{D}^{(\kappa)}$, sliding-window reference trajectory $\bar{\zeta}(n)$ (Eq. (5)), and
   strict convexity and unique optimal average demand of the local problem
   $\min_{z^{(\kappa)} \in \mathbb{D}^{(\kappa)}} \|\bar{\zeta} - \bar{z}_\kappa\|_2^2$ (Eq. (6)).
3. **Fully coupled problem & iterative bidirectional scheme (§2.3 & §3.1, `Bidirectional.lean`)**:
   Global minimizer existence for the joint non-convex problem Eq. (7), updated post-exchange
   power demand $\bar{z}_\kappa^+$ and demand shift $\Delta\bar{z}_\kappa$, exact quadratic objective
   decompositions $\mathcal{J}(\bar{z}, \delta^\star) = \sum_\kappa \mathcal{I}_\kappa^2 \|\bar{\zeta} - \bar{z}_\kappa^+\|_2^2 = \sum_\kappa \mathcal{I}_\kappa^2 \|(\bar{\zeta} + \Delta\bar{z}_\kappa) - \bar{z}_\kappa\|_2^2$,
   modified lower-level subproblems Eq. (8), Algorithm 1 recursive trajectories and bounded
   stopping rule, upper-step descent, and a concrete counterexample illustrating Remark 1 (an
   isolated modified lower-level step can increase $\mathcal{J}$ at fixed $\delta$).
4. **Distributed optimization via ADMM (§3.2, Theorem 1, `ADMM.lean`)**:
   Consensus splitting Eq. (9), augmented Lagrangian $\mathcal{L}_\rho$, primal–dual saddle-point
   existence via Fenchel–Rockafellar subdifferential calculus, three-step ADMM updates Eq. (10) via
   `TauCeti.proximalMap`, explicit closed-form solution of the unconstrained $a$-step Eq. (10b) for
   $g(\bar{a}) = \|\bar{a} - \bar{\zeta}\|_2^2$, full proof of Theorem 1 (`thm_ADMM`: primal residual
   convergence $z^\ell - a^\ell \to 0$, objective convergence $g(\bar{a}^\ell) \to g^\star$, and dual
   iterate convergence $\lambda^\ell \to \lambda^\star$), dual multiplier uniqueness under
   differentiability, and verification that Eq. (6) satisfies all hypotheses of Theorem 1.
5. **Surrogate models & receding-horizon MPC (§4 & §5, `SurrogatesMPC.lean`)**:
   Proposition 1 (`prop1_wellPosed`: unique determination of the optimal average output
   $\varphi(\bar{w}, x(k), \bar{\zeta}) = \bar{z}$ in Eq. (11) independent of individual $w_i$,
   coinciding with the ADMM limit), 1-Lipschitz reference stability and upper-cost disturbance bounds,
   Remark 2 counterexamples refuting well-definedness of $\bar{\zeta} \mapsto \bar{z}$ alone,
   post-surrogate ADMM safeguard feasibility and improvement over zero control, radial basis function
   surrogates Eq. (12) with Micchelli saddle-point interpolation unisolvency, smooth sigmoid
   feedforward neural network surrogates Eq. (13) built on `NeuralNetwork.ANN`, and Algorithm 2
   closed-loop MPC recursive state feasibility and realized stage costs Eq. (14).

Empirical Australian-grid time-series plots and MATLAB `DACE` / `nftool` wall-clock runtime tables
(Figures 3–6 and Table 1) are numerical experiments rather than mathematical theorems; all
underlying model parameters from Sections 4.3 and 5.2 ($\Xi = 4$, $N = 6$,
$\mathcal{I} = (50, 10, 10, 10)$, $T = 0.5$, $C = 0.98$, $\underline{u} = -0.24$, $\bar{u} = 0.25$,
$\hat{x} = 0.49$, the $4 \times 4$ efficiency matrix $\eta$, the $62 \to 10 \to 6$ neural network
architecture, and the 48-step closed-loop horizon) are instantiated in Lean.

## Paper-to-Lean Correspondence

| Source Location (`arXiv:1911.04547v1`) | Mathematical Content | Lean Module & Key Declarations (`Papers.arxiv_1911_04547.*`) |
|:--- |:--- |:--- |
| §2.1, Eqs. (1)–(2) | Upper-level network, $\Delta$, $\mathbb{D}^\delta$, $\mathcal{J}(\bar{z}, \delta)$, non-convexity, optimal existence | [`UpperModel.lean`](Papers/arxiv_1911_04547/UpperModel.lean): `UpperNetwork`, `upperTopologySet`, `upperFeasibleSet`, `isCompact_upperFeasibleSet`, `not_convex_upperFeasibleSet`, `upperCost`, `IsUpperOptimal`, `exists_isUpperOptimal` |
| §2.2, Eqs. (3)–(4), line 254 | Battery SoC dynamics, control constraints, nonemptiness, compactness, and convexity of $\mathbb{D}_{\kappa_i}, \mathbb{D}^{(\kappa)}$ | [`LowerModel.lean`](Papers/arxiv_1911_04547/LowerModel.lean): `BatteryParams`, `stateSet`, `controlSet`, `socTrajectory`, `socTrajectory_eq_sum`, `feasibleOutputSet_nonempty`, `isCompact_feasibleOutputSet`, `convex_feasibleOutputSet`, `mgFeasibleSet` |
| §2.2, Eqs. (5)–(6) | Reference trajectory $\bar{\zeta}(n)$, decoupled identity cost, strict convexity and unique optimal $\bar{z}_\kappa$ | [`UpperModel.lean`](Papers/arxiv_1911_04547/UpperModel.lean): `upperCost_identityExchange`; [`LowerModel.lean`](Papers/arxiv_1911_04547/LowerModel.lean): `refTrajectory`, `lowerCost`, `strictConvexOn_lowerCost`, `IsLowerOptimal`, `exists_isLowerOptimal`, `mgAvg_eq_of_isLowerOptimal` |
| §2.3, Eq. (7) | Fully coupled optimization problem and global optimal existence | [`Bidirectional.lean`](Papers/arxiv_1911_04547/Bidirectional.lean): `coupledFeasibleSet`, `coupledAvg`, `IsFullOptimal`, `exists_isFullOptimal` |
| §3.1, Eq. (8), Algorithm 1, Remark 1 | Demand shift $\Delta\bar{z}_\kappa$, updated reference $\bar{\zeta}_\kappa^+$, exact cost decompositions, Algorithm 1, Remark 1 counterexample | [`Bidirectional.lean`](Papers/arxiv_1911_04547/Bidirectional.lean): `updatedDemand`, `demandShift`, `updatedReference`, `upperCost_eq_sum_lowerCost_updatedDemand`, `upperCost_eq_sum_lowerCost_updatedReference`, `IsModifiedLowerOptimal`, `IsAlgorithm1Trajectory`, `algorithm1Iter`, `algorithm1StopIndex`, `remark1_modifiedLower_not_jointly_monotone` |
| §3.2, Eqs. (9)–(10), Theorem 1 | Consensus splitting, $\mathcal{L}_\rho$, 3-step ADMM, explicit $a$-update, Theorem 1 convergence, dual uniqueness, Eq. (6) check | [`ADMM.lean`](Papers/arxiv_1911_04547/ADMM.lean): `admmFeasibleSet`, `admmAugLagrangian`, `IsAdmmSaddlePoint`, `exists_isAdmmSaddlePoint`, `admmStepZ`, `admmStepA`, `admmStepA_lowerCost_eq`, `admmIter`, `thm_ADMM`, `existsUnique_isAdmmDualOptimal_of_differentiable`, `lowerProblem_admm_converges` |
| §4, Eq. (11), Proposition 1, Remark 2 | Surrogate map $\varphi(\bar{w}, x(k), \bar{\zeta}) = \bar{z}$, well-posedness, $w_i$-independence, ADMM limit, post-surrogate safeguard, Remark 2 | [`SurrogatesMPC.lean`](Papers/arxiv_1911_04547/SurrogatesMPC.lean): `lowerSolutionMap`, `prop1_wellPosed`, `lowerSolutionMap_eq_mgAvg_of_isLowerOptimal`, `tendsto_mgAvg_admmIter_lowerSolutionMap`, `norm_lowerSolutionMap_sub_le`, `tendsto_upperCost_perturbation`, `remark2_not_determined_by_zetaBar_alone`, `surrogateSafeguardStep`, `surrogateSafeguard_feasible_and_beats_zeroControl` |
| §4.2 Eq. (12) & §4.3 Eq. (13) | RBF interpolation with affine regularization and saddle-point unisolvency; sigmoid feedforward NN surrogates | [`SurrogatesMPC.lean`](Papers/arxiv_1911_04547/SurrogatesMPC.lean): `packSurrogateInput`, `rbfSurrogate`, `existsUnique_rbfSurrogate_interpolation`, `paperMG1Rbf_interpolation_witness`, `Real.sigmoid`, `nnSurrogateRaw`, `nnSurrogateActivated`, `contDiff_nnSurrogateActivated`, `paperNNArchitecture`, `paperNNSurrogate_witness` |
| §5.1 Algorithm 2, Eq. (14), §5.2 & Remark 3 | Receding-horizon MPC closed-loop state feasibility, realized stage costs, stagewise upper parallelization, $\varepsilon$-smoothing, 4-MG benchmark | [`SurrogatesMPC.lean`](Papers/arxiv_1911_04547/SurrogatesMPC.lean): `mpcStep`, `mpcClosedLoopTrajectory`, `mpcClosedLoopTrajectory_mem_stateSet`, `alg2ClosedLoopTrajectory`, `alg2ClosedLoopTrajectory_mem_stateSet`, `mpcStageCost`, `mpcTotalCost`, `paperCoupledMPC_joint_witness`; [`UpperModel.lean`](Papers/arxiv_1911_04547/UpperModel.lean): `isUpperOptimal_iff_forall_stage`, `upperFeasibleSetEps`, `paperUpperNetwork` |

## Verification Commands

```bash
lake build --no-ansi -q Papers_arxiv_1911_04547
```
