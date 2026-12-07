# Energy Efficient Resource Allocation in UAV-Enabled Mobile Edge Computing Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhaohui Yang, Cunhua Pan, Kezhi Wang, and Mohammad Shikh-Bahaei,
*"Energy Efficient Resource Allocation in UAV-Enabled Mobile Edge Computing Networks"*
(`arXiv:1902.03158v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Energy Efficient Resource Allocation in UAV-Enabled Mobile Edge Computing Networks*
- **Author(s)**: Zhaohui Yang, Cunhua Pan, Kezhi Wang, Mohammad Shikh-Bahaei
- **Copyright**: Copyright © 2019 Zhaohui Yang, Cunhua Pan, Kezhi Wang, Mohammad Shikh-Bahaei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1902.03158 (`arXiv:1902.03158v2`); arXiv cs.IT (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, problem formulations,
decompositions, theorems (Theorems 1–3), lemmas (Lemmas 1–2), algorithmic descent/feasibility
guarantees (Algorithms 1–4), and comparative statics in
`uav_association_computing_location0213-v3.tex` (`arXiv:1902.03158v2`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero extra
axioms, and zero unproved hypotheses. Empirical numerical simulation plots and benchmark runtime
curves in Section IV (Figures 2–6) are not reproduced numerically, while the analytical
comparative-statics monotonicity trends illustrated in Figures 3–6 are formalized and proved.

Every module also has a non-degenerate benchmark instantiation: `benchmarkNetwork` and
`exists_isProblem22Feasible` witness joint feasibility on a 2-UE, 2-UAV network with strictly
positive horizontal UE–UAV separation ($R_{1,0} = 5 > 0$) and both local and offloaded execution
active. Minor algebraic/boundary discrepancies, domain guards, notation normalizations, and
conditional hypotheses in the source preprint are documented with machine-checked counterexamples
and repaired formulations in `## Formalization Notes` below.

## Module Map

All declarations reside strictly inside `namespace Papers.arxiv_1902_03158` across the eight
modules under `Papers/arxiv_1902_03158/`. All equation, problem, and figure numbers below match
the exact compiled LaTeX counters of `uav_association_computing_location0213-v3.tex`
(`arXiv:1902.03158v2`).

| Module | Source Coverage (Compiled Counters) | Main Declarations |
| :--- | :--- | :--- |
| [`SystemModel.lean`](Papers/arxiv_1902_03158/SystemModel.lean) | Section II (Eqs. (1)–(23), Problem (24)), Section IV benchmark parameters, and helpers from Eqs. (33), (38), (40) | `MECNetwork`, `MECNetwork.IsWellFormed`, `UserAssociation`, `ComputingAllocation`, `PowerAllocation`, `UAVPlacement`, `MECNetwork.sumPowerObj`, `MECNetwork.IsProblem22Feasible`, `MECNetwork.barFUavMax`, `MECNetwork.optimalTransmitPower`, `MECNetwork.fUavAllocMin`, `benchmarkNetwork`, `exists_isProblem22Feasible` |
| [`UserAssociation.lean`](Papers/arxiv_1902_03158/UserAssociation.lean) | Section III-A (Eqs. (25)–(28), Problem (29), Eq. (33)) & Appendix A (Eq. (A.4)) | `logL0Surrogate`, `csLinearApprox`, `logL0Surrogate_le_csLinearApprox`, `tendsto_logL0Surrogate_of_nonneg`, `uavTotalPower_le_iff_uavCompPower_le_sub`, `MECNetwork.coverageSet`, `MECNetwork.problem27Obj`, `MECNetwork.IsProblem27Feasible`, `MECNetwork.problem27_isConvex` |
| [`UserAssociationDual.lean`](Papers/arxiv_1902_03158/UserAssociationDual.lean) | Section III-A (Theorem 1, Eqs. (30)–(37), Algorithm 1) & Appendix A (Eqs. (A.1)–(A.5)) | `DualMultipliers`, `MECNetwork.lagrangian27`, `optimalUserAssoc`, `optimalAuxCapacity`, `theorem1_optimal_user_association_subproblem`, `theorem1_optimal_aux_capacity_subproblem`, `theorem1_problem27_global_optimal_of_complementary_slackness`, `dualSubgradientUpdate`, `MECNetwork.alg1_mm_converges`, `theorem1_eq29_neg_mu_counterexample`, `theorem1_eq29_neg_mu_optimal_dual_counterexample`, `theorem1_tie_breaking_infeasible_counterexample` |
| [`PowerControl.lean`](Papers/arxiv_1902_03158/PowerControl.lean) | Section III-B (Lemma 1, Eq. (38)) & Appendix B (Eq. (B.1)) | `MECNetwork.optimalPowerAlloc`, `MECNetwork.uavTaskLatency_le_iff_optimalTransmitPower_le`, `MECNetwork.combinedLatency_eq_iff_eq_optimalTransmitPower`, `MECNetwork.lemma1_optimal_power_control`, `MECNetwork.lemma1_eq_optimalTransmitPower_of_isMin`, `MECNetwork.lemma1_eq_optimalTransmitPower_of_joint_isMin` |
| [`ComputingCapacity.lean`](Papers/arxiv_1902_03158/ComputingCapacity.lean) | Section III-C (Problem (39), Eqs. (40)–(41), Problem (42), Eq. (44) $h_{ij}$ & $h_{ij}^{-1}$) & Appendix C | `MECNetwork.problem34Obj`, `MECNetwork.IsProblem34Feasible`, `MECNetwork.isProblem22Feasible_optimalPowerAlloc_iff_isProblem34Feasible`, `convexOn_exp_inv`, `MECNetwork.problem34_isConvex`, `MECNetwork.problem37_isConvex`, `MECNetwork.optimal_local_computing_capacity`, `MECNetwork.marginalTxPowerH`, `MECNetwork.marginalTxPowerHInv` |
| [`ComputingCapacityOptimality.lean`](Papers/arxiv_1902_03158/ComputingCapacityOptimality.lean) | Section III-C (Theorem 2, Eqs. (43)–(47)) & Appendix C (Eqs. (C.1)–(C.7)) | `MECNetwork.uavCapLagrangian`, `MECNetwork.IsUavCapKKT`, `MECNetwork.uavCase1Alloc`, `MECNetwork.uavCase2Alloc`, `MECNetwork.theorem2_case1_optimal_computing_allocation`, `MECNetwork.theorem2_case1_exists_root_tau`, `MECNetwork.theorem2_case2_optimal_computing_allocation`, `MECNetwork.theorem2_case2_existsUnique_root_nu`, `MECNetwork.theorem2_optimal_computing_allocation`, `theorem2_unclamped_eq38_infeasible_counterexample`, `theorem2_unbarred_threshold_infeasible_counterexample` |
| [`LocationAndConvergence.lean`](Papers/arxiv_1902_03158/LocationAndConvergence.lean) | Section III-D (Problems (48)–(49), Lemma 2, Algorithm 2), Appendix D, Section III-E (Algorithm 3, Theorem 3) & Appendix E (Eq. (E.1)) | `MECNetwork.problem43Obj`, `MECNetwork.IsProblem43Feasible`, `MECNetwork.uavLocSubproblemObj`, `horizDistFun`, `horizDistHessianQuadForm_eq_and_nonneg`, `appendixD_hessian_diag_swap_counterexample`, `MECNetwork.lemma2_location_subproblem_convex`, `MECNetwork.exists_isMinOn_uavLocSubproblemObj`, `MECNetwork.alg2_grid_search_optimal`, `MECNetwork.theorem3_alg3_converges_of_subproblem_opt` |
| [`ClusteringAndStatics.lean`](Papers/arxiv_1902_03158/ClusteringAndStatics.lean) | Section III-F (Eqs. (50)–(57), Problem (53), Algorithm 4) & Section IV (Figures 3–6) | `MECNetwork.locallyFeasibleUESet`, `MECNetwork.fcmObj`, `MECNetwork.fcmOptimalAssoc_isMinOn`, `MECNetwork.fcmOptimalXY_isMin`, `MECNetwork.fcm_alternating_converges`, `MECNetwork.alg4_greedy_assign_preserves_feasible`, `alg4_step10_quota_off_by_one_counterexample`, `MECNetwork.isProblem22Feasible_of_T_le`, `MECNetwork.isProblem22Feasible_of_fUavMax_le`, `MECNetwork.isProblem22Feasible_of_F_ge`, `MECNetwork.isProblem22Feasible_of_D_ge` |

### Note on Legacy Identifier Numbers

Several Lean declaration names retain numeric suffixes from an earlier uncompiled equation count;
their exact compiled correspondence in `uav_association_computing_location0213-v3.tex` is:

- `IsProblem22Feasible`, `IsPartialProblem22Feasible`, `exists_isProblem22Feasible`, `isProblem22Feasible_*` → **Problem (24)**
- `problem27Obj`, `IsProblem27Feasible`, `lagrangian27`, `problem27_*`, `theorem1_problem27_*` → **Problem (29)**
- `theorem1_eq29_neg_mu_counterexample`, `theorem1_eq29_neg_mu_optimal_dual_counterexample` → **Eq. (31)**
- `problem34Obj`, `IsProblem34Feasible`, `problem34_*` → **Problem (39)**
- `problem37_isConvex` → **Problem (42)**
- `theorem2_unclamped_eq38_infeasible_counterexample` → **Eq. (43)**
- `problem43Obj`, `IsProblem43Feasible`, `problem43_*` → **Problem (48)**
- `problem43_optimal_iff_forall_uav_subproblem44_optimal` → **Problems (48)–(49)**

## Formalization Notes

Each note below compares the compiled source text in `uav_association_computing_location0213-v3.tex`
(`arXiv:1902.03158v2`) against the Lean formalization, documenting verified statement repairs,
domain guards, notation normalizations, and conditional hypotheses.

### 1. Sign Condition on the Equality Multiplier $\mu_j$ in Theorem 1

- **Source location (`arXiv:1902.03158v2`)**: Section III-A, Theorem 1, Eq. (31) (`uav_association_computing_location0213-v3.tex:493-495`), and Appendix A, Eq. (A.5) (`uav_association_computing_location0213-v3.tex:1269-1276`).
- **Note**: In the relaxed user-association subproblem Problem (29), $\mu_j$ is the Lagrange multiplier associated with the equality constraint (29g), $f_j = \sum_{i=1}^N a_{ij} f_{ij}$, so $\mu_j \in \mathbb{R}$ may be non-positive. When $\mu_j \le 0$, the dual subproblem objective $W_2 s_j f_j^{w_j} - \mu_j f_j$ in Eq. (A.3) is strictly increasing on $[0, \bar{f}_{j,\max}^{\mathrm{uav}}]$ and attains its minimum uniquely at $f_j^* = 0$. However, the printed expression $(\mu_j / (W_2 w_j s_j))^{1/(w_j - 1)}|_0^{\bar{f}_{j,\max}^{\mathrm{uav}}}$ in Eq. (31) yields a strictly positive value when $\mu_j < 0$ and $(w_j - 1)^{-1}$ is an even integer (e.g. $w_j = 3/2$, giving $(-1)^2 = 1$). Also, Appendix A Eq. (A.5) (line 1273) prints $(W_2 + \beta_j) w_j s_j t_j^{w_j - 1} - \mu_j = 0$ where the differentiated objective on lines 1270–1271 has coefficient $W_2$ and variable $f_j$.
- **Counterexamples (`UserAssociationDual.lean`)**: `Papers.arxiv_1902_03158.theorem1_eq29_neg_mu_counterexample` and `Papers.arxiv_1902_03158.theorem1_eq29_neg_mu_optimal_dual_counterexample` (where `eq29` is a legacy name referring to Eq. (31)) exhibit a well-formed 1-UE, 1-UAV network with $w_0 = 3/2$ and a zero-duality-gap optimal dual multiplier tuple having $\mu_0 = -1 < 0$ (and strictly positive $F, P$), where the literal clamped expression evaluates to $1 \in (0, \bar{f}_{0,\max}^{\mathrm{uav}}]$ and has strictly larger dual objective value than `optimalAuxCapacity` ($f_0^* = 0$).
- **Repaired formulation**: `optimalAuxCapacity` returns $0$ when $\mu_j \le 0$ and clamps $(\mu_j / (W_2 w_j s_j))^{1/(w_j - 1)}$ to $[0, \bar{f}_{j,\max}^{\mathrm{uav}}]$ when $\mu_j > 0$; `theorem1_optimal_aux_capacity_subproblem` proves global optimality on $[0, \bar{f}_{j,\max}^{\mathrm{uav}}]$ for all $\mu_j \in \mathbb{R}$.

### 2. Tie-Breaking, Coupled Feasibility, and Index-Set Notation in Theorem 1 and Problem (29)

- **Source location (`arXiv:1902.03158v2`)**: Section III-A, Problem (29) and Theorem 1, Eq. (30) (`uav_association_computing_location0213-v3.tex:453-517`, specifically line 516: *"If there are multiple minimal points in $\arg\min_{j\in\mathcal M_i} h_{ij}$, we will choose any one of them."*).
- **Tie-breaking and coupled feasibility**: Because the user quota constraint (29f), $\sum_{i=1}^N a_{ij} \le U_j$ (and the latency, UE power, and UAV capacity coupling constraints (29d), (29e), (29g)), couples different UEs at optimal dual multipliers, choosing an arbitrary minimizer independently for each UE $i$ when $\arg\min_{j \in \mathcal{M}_i} h_{ij}$ is not a singleton can produce an association matrix violating primal feasibility for Problem (29).
- **Counterexample (`UserAssociationDual.lean`)**: `Papers.arxiv_1902_03158.theorem1_tie_breaking_infeasible_counterexample` exhibits a well-formed 2-UE, 1-UAV network with $U_0 = 1$, feasible for both Problem (24) and Problem (29), together with dual-feasible multipliers where both modes (`none` and `some 0`) tie for the minimum association cost $h_{ij} = 4$ for both UEs $i \in \{0, 1\}$. Assigning both UEs to UAV $0$ yields $\sum_i a_{i0} = 2 > U_0$, violating `IsProblem27Feasible` (Problem (29)), whereas a primal-feasible tie-breaking selector satisfies complementary slackness and achieves global optimality for Problem (29).
- **Repaired formulation**: `theorem1_optimal_user_association_subproblem` states optimality for the unconstrained Lagrangian subproblem Eq. (A.2) over all selectors in `candidateModes`, while `theorem1_problem27_global_optimal_of_complementary_slackness` establishes global primal optimality for Problem (29) under primal feasibility (`IsProblem27Feasible`) and complementary slackness (`IsComplementarySlack`).
- **Index-set notation normalization ($0 \in \mathcal{M}_i$ vs. $+ a_{i0}$)**: Line 453 defines $\mathcal{M}_i = \{j \in \mathcal{M} \mid (H_j \tan \theta_j) / R_{ij} \ge 1\} \subseteq \mathcal{M}$ without local execution $0$, yet Problem (29b) writes $\sum_{j \in \mathcal{M}_i} a_{ij} = 1$ and Theorem 1 Eqs. (30) and (32) write $j \in \mathcal{M}_i \setminus \{0\}$ alongside $j = 0$, implicitly including $0 \in \mathcal{M}_i$ while separating $+ a_{i0}$ explicitly in (29a), (29d), and (29e). In Lean (`UserAssociation.lean`), `MECNetwork.coverageSet` represents the UAV coverage subset $\mathcal{M}_i \setminus \{0\} \subseteq \mathcal{M}$ and `IsProblem27Feasible.exclusive_coverage` writes $a_{i0} + \sum_{j \in \mathrm{coverageSet}(Z, i)} a_{ij} = 1$, unifying both conventions consistently.

### 3. Missing Lower-Bound Clamp in Theorem 2 Case 1

- **Source location (`arXiv:1902.03158v2`)**: Section III-C, Theorem 2, Eq. (43) (`uav_association_computing_location0213-v3.tex:737-739`).
- **Note**: While the Case 1 multiplier equation Eq. (45) (line 747) includes the lower-bound projection $|_{f_{ij,\min}} = \max\{\cdot, f_{ij,\min}\}$, Eq. (43) omits $|_{f_{ij,\min}}$ from the printed optimal allocation $f_{ij} = h_{ij}^{-1}(-W_2 s_j w_j (\bar{f}_{j,\max}^{\mathrm{uav}})^{w_j - 1} - \tau_j)$. Whenever a user hits its lower bound $f_{ij,\min}$ at the Case 1 multiplier $\tau_j > 0$, the unclamped expression evaluates strictly below $f_{ij,\min}$, violating constraint (42c) and failing to sum to $\bar{f}_{j,\max}^{\mathrm{uav}}$.
- **Counterexample (`ComputingCapacityOptimality.lean`)**: `Papers.arxiv_1902_03158.theorem2_unclamped_eq38_infeasible_counterexample` (where `eq38` is a legacy name referring to Eq. (43)) exhibits a well-formed 2-UE, 1-UAV network and a jointly feasible tuple satisfying Case 1 with a unique root $\tau_0 > 0$ such that $h_{0,0}^{-1}(-W_2 s_0 w_0 (\bar{f}_{0,\max}^{\mathrm{uav}})^{w_0 - 1} - \tau_0) = 7/4 < 2 = f_{0,0,\min}$, so the unclamped formula violates `IsUavCapSubproblemFeasible` (Problem (42)) and sums to $7/2 \ne 15/4 = \bar{f}_{0,\max}^{\mathrm{uav}}$, while the clamped formula `uavCase1Alloc` is feasible and optimal.
- **Repaired formulation**: `MECNetwork.uavCase1Alloc` applies `clampBelow ... (net.fUavAllocMin Z i j)` in agreement with Eq. (45) and Appendix C (line 1405), and `MECNetwork.theorem2_case1_optimal_computing_allocation` establishes its global optimality.

### 4. Unbarred Capacity Threshold in Theorem 2 Case Split

- **Source location (`arXiv:1902.03158v2`)**: Section III-C, Theorem 2 (`uav_association_computing_location0213-v3.tex:735,750`) and Appendix C, Eqs. (C.5) and (C.7) (`uav_association_computing_location0213-v3.tex:1417-1419,1435-1437`).
- **Note**: Lines 735 and 750 state the Case 1 / Case 2 branching condition using the unbarred physical frequency limit $f_{j,\max}^{\mathrm{uav}}$ inside $\sum_{i \in \mathcal{N}_j} h_{ij}^{-1}(-W_2 s_j w_j (f_{j,\max}^{\mathrm{uav}})^{w_j - 1})|_{f_{ij,\min}}$ compared against $\bar{f}_{j,\max}^{\mathrm{uav}}$, whereas Appendix C Eqs. (C.5) and (C.7) derive the condition using the effective capacity limit $\bar{f}_{j,\max}^{\mathrm{uav}}$. When $\bar{f}_{j,\max}^{\mathrm{uav}} < f_{j,\max}^{\mathrm{uav}}$, the unbarred threshold can select Case 2 even though the Case 2 root $\nu_j$ strictly exceeds $\bar{f}_{j,\max}^{\mathrm{uav}}$ and violates constraint (42b).
- **Counterexample (`ComputingCapacityOptimality.lean`)**: `Papers.arxiv_1902_03158.theorem2_unbarred_threshold_infeasible_counterexample` exhibits a well-formed, jointly feasible 1-UE, 1-UAV network with $\bar{f}_{0,\max}^{\mathrm{uav}} = 2 < 24 = f_{0,\max}^{\mathrm{uav}}$ where the unbarred threshold evaluates below $\bar{f}_{0,\max}^{\mathrm{uav}}$ (triggering Case 2 under the printed statement), the barred threshold exceeds $\bar{f}_{0,\max}^{\mathrm{uav}}$, and the unique Case 2 root $\nu_0 = 3 > 2 = \bar{f}_{0,\max}^{\mathrm{uav}}$ violates `IsUavCapSubproblemFeasible` (Problem (42b)).
- **Repaired formulation**: `MECNetwork.theorem2_optimal_computing_allocation` branches on the effective capacity threshold using $\bar{f}_{j,\max}^{\mathrm{uav}}$ in accordance with Appendix C Eqs. (C.5) and (C.7).

### 5. Tight-Boundary Separation and Transmission-Time Domain Condition in Theorem 2 and Eq. (40)

- **Source location (`arXiv:1902.03158v2`)**: Section III-C, Eq. (40) (`uav_association_computing_location0213-v3.tex:703-708`), Theorem 2, Eqs. (43)–(47) (`uav_association_computing_location0213-v3.tex:734-758`), and Appendix C, Eqs. (C.2)–(C.7) (`uav_association_computing_location0213-v3.tex:1375-1438`).
- **Tight-boundary separation**: When the minimum-capacity sum meets the effective UAV capacity limit with equality, $\sum_{i \in \mathcal{N}_j} f_{ij,\min} = \bar{f}_{j,\max}^{\mathrm{uav}}$, the feasible set of Problem (42) collapses to the single point $f_{ij}^* = f_{ij,\min}$ for all $i \in \mathcal{N}_j$ (`MECNetwork.uavCapSubproblem_eq_fUavAllocMin_of_sum_eq`). In this boundary regime, every sufficiently large $\tau_j > 0$ clamps all terms in Eq. (45) to $f_{ij,\min}$, so $\tau_j$ is non-unique even though $f_{ij}^* = f_{ij,\min}$ is uniquely optimal. Accordingly, `MECNetwork.theorem2_optimal_computing_allocation` handles the tight boundary $\sum_{i \in \mathcal{N}_j} f_{ij,\min} = \bar{f}_{j,\max}^{\mathrm{uav}}$ separately from the strict interior regime $\sum_{i \in \mathcal{N}_j} f_{ij,\min} < \bar{f}_{j,\max}^{\mathrm{uav}}$, where Case 1 ($\tau_j > 0$) and Case 2 ($\nu_j \in [\sum f_{ij,\min}, \bar{f}_{j,\max}^{\mathrm{uav}}]$) each have a unique multiplier root.
- **Maximal-power transmission time domain condition in Eq. (40)**: For the lower bound $f_{ij,\min} = F_i / (T - D_i / (B \log_2(1 + P_{i,\max}^{\mathrm{ue}} / G_{ij})))$ in Eq. (40) to be well-defined and lie in the domain $(F_i / T, \infty)$ of $h_{ij}$ in Eq. (44), the maximal-power transmission time must satisfy $D_i / (B \log_2(1 + P_{i,\max}^{\mathrm{ue}} / G_{ij})) < T$, which is equivalent to $F_i / T < f_{ij,\min}$ (`MECNetwork.fUeLocalMin_lt_fUavAllocMin`). This condition holds automatically for every Problem (24)-feasible tuple (`MECNetwork.IsProblem22Feasible.isProblem34Feasible`), and `MECNetwork.theorem2_optimal_computing_allocation` records the explicit domain guard `hfmin : ∀ i ∈ A.assocSet j, net.F i / net.T < net.fUavAllocMin Z i j`.

### 6. Problem (48) Omitted UE Max-Power Constraint and Conditional Hypotheses in Theorem 3 / Algorithm 3

- **Source location (`arXiv:1902.03158v2`)**: Section III-D, Problem (48) (`uav_association_computing_location0213-v3.tex:807-816`); Section III-E, Algorithm 3 and Theorem 3 (`uav_association_computing_location0213-v3.tex:879-913`); and Appendix E, Eq. (E.1) (`uav_association_computing_location0213-v3.tex:1606-1641`).
- **Omitted UE max-power constraint (24g) in Problem (48)**: Problem (48) retains the coverage cone constraint (48b) and altitude/beamwidth box bounds (48c), but omits the UE maximal transmit power constraint (24g) ($p_{ij}^*(\pmb F, \pmb Z) \le P_{i,\max}^{\mathrm{ue}}$, i.e., $L_{ij}(H_j^2 + (X_j - x_i)^2 + (Y_j - y_i)^2)\theta_j^2 \le P_{i,\max}^{\mathrm{ue}}$). As a result, optimizing Problem (48) alone in Algorithm 3 Step 7 can pull a UAV closer to a heavily weighted UE and push another associated UE's optimal transmit power $p_{ij}^*$ (Eq. (38)) above $P_{i,\max}^{\mathrm{ue}}$, exiting Problem (24) feasibility even from a jointly feasible starting point. Retaining the convex quadratic ball constraint $L_{ij}(H_j^2 + (X_j - x_i)^2 + (Y_j - y_i)^2)\theta_j^2 \le P_{i,\max}^{\mathrm{ue}}$ in Problems (48)–(49) preserves fixed-$\theta_j$ convexity (Lemma 2) while guaranteeing Problem (24) feasibility.
- **Relaxed surrogate in Algorithm 3 Step 5**: In Step 5 of Algorithm 3, the user association subproblem is solved in Section III-A via Algorithm 1, which minimizes the relaxed compressive-sensing logarithmic $\ell_0$-surrogate (Eqs. (25)–(27) and Problem (29)) rather than exact $\ell_0$-norm minimization of Problem (24) directly.
- **Formalized convergence guarantee (`LocationAndConvergence.lean`)**: Matching the monotone descent chain in Appendix E Eq. (E.1) (where the prose slips *"nondecreasing"*, *"IULP"*, and *"$(\pmb x, \pmb d, \pmb p)$"* refer to nonincreasing $V_{\mathrm{obj}}^{(t)}$ under Algorithm 3), `Papers.arxiv_1902_03158.MECNetwork.theorem3_alg3_converges_of_subproblem_opt` (together with `theorem3_alg3_converges_of_feasible` and `theorem3_alg3_converges`) proves that the objective sequence $V_{\mathrm{obj}}^{(t)}$ is antitone, non-negative, and converges to $\inf_t V_{\mathrm{obj}}^{(t)}$ under explicit per-iteration feasibility and association-descent hypotheses (`hA_feas`, `hA_opt`) alongside computing-capacity optimality (`hF_opt`), location optimality (`hZ_opt`), and Lemma 1 power control (`hP_opt`).

### 7. Appendix D Hessian Numerators, Algorithm 4 Quota Guard, and Minor Cross-Reference Typos

- **7(a) Diagonal numerators of $\nabla^2 \zeta(X_j, Y_j)$ in Appendix D** (`uav_association_computing_location0213-v3.tex:1445-1468`, `arXiv:1902.03158v2`): For $\zeta(X_j, Y_j) = \sqrt{(X_j - x_i)^2 + (Y_j - y_i)^2}$, lines 1457–1460 display the $2 \times 2$ Hessian with $(X_j - x_i)^2$ in the $(1,1)$ entry and $(Y_j - y_i)^2$ in the $(2,2)$ entry (matching $(X_j - x_i, -Y_j + y_i)^T (X_j - x_i, -Y_j + y_i)$ on lines 1463–1464), whereas partial differentiation gives $\frac{\partial^2 \zeta}{\partial X_j^2} = \frac{(Y_j - y_i)^2}{r^3}$ and $\frac{\partial^2 \zeta}{\partial Y_j^2} = \frac{(X_j - x_i)^2}{r^3}$, i.e., $(Y_j - y_i, -(X_j - x_i))^T (Y_j - y_i, -(X_j - x_i)) / r^3$. Because the corrected Hessian remains positive semidefinite everywhere away from $(x_i, y_i)$, Lemma 2 itself holds. `Papers.arxiv_1902_03158.appendixD_hessian_diag_swap_counterexample` (`LocationAndConvergence.lean`) witnesses the diagonal swap at $(x_0 + 1, y_0)$ and $(x_0, y_0 + 1)$, while `deriv_deriv_horizDistFun_xx`, `deriv_deriv_horizDistFun_yy`, `deriv_deriv_horizDistFun_xy`, `horizDistHessianQuadForm_eq_and_nonneg`, `convexOn_univ_horizDistFun`, and `MECNetwork.lemma2_location_subproblem_convex` formalize the exact derivatives and convexity.
- **7(b) Off-by-one user quota guard in Algorithm 4 Step 10** (`uav_association_computing_location0213-v3.tex:1034,1037`, `arXiv:1902.03158v2`): Step 10 checks $n_j \le N_j$ (where $N_j$ denotes $U_j$) before assigning UE $i$ to UAV $j$ and incrementing $n_j = n_j + 1$ in Step 11 (line 1037). When $n_j = U_j$, the guard passes and increases the associated user count to $U_j + 1$, violating constraint (24i) ($\sum_{i=1}^N a_{ij} \le U_j$) in Problem (24). (Eq. (57) on line 1058 also prints $\bar{f}_{ij,\max}^{\mathrm{uav}}$ with an extra $i$ index in place of $\bar{f}_{j,\max}^{\mathrm{uav}}$.) `Papers.arxiv_1902_03158.alg4_step10_quota_off_by_one_counterexample` (`ClusteringAndStatics.lean`) witnesses the quota violation at $n_0 = 1 = U_0$, while `MECNetwork.alg4_greedy_assign_preserves_feasible` uses the strict post-increment guard `(∑ i : Fin N, A.a i j₀) + 1 ≤ net.U j₀` together with $0 < f_{i_0 j_0,\min}$ and proves preservation of `IsPartialProblem22Feasible` (partial Problem (24) feasibility).
- **7(c) Minor cross-reference typos**: Lemma 1 (line 657) and Appendix B (line 1283) refer to constraints `(24b)` where the latency constraints `(24d)` are intended; Section III-C (line 718) refers to box constraints `(39d)` where `(39c)` is intended; Section III-D (line 840) cites `Theorem 3` where Lemma 2 is intended; and Section IV (line 1083) writes $\mu_1 = \dots = \mu_N = 3$ for the CPU exponents $\nu_i$.

## Verification Commands

From the standalone package directory:

```bash
lake build --no-ansi -q
```
