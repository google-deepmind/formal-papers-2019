# Learning Model Predictive Control for Connected Autonomous Vehicles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hassan Jafarzadeh and Cody Fleming, *"Learning Model Predictive Control for Connected Autonomous Vehicles"*, `arXiv:1908.02879v1` (submitted 2019-08-07).

## Formalization Notes

The notes below record mathematical discrepancies and clarified standard hypotheses identified in the compiled LaTeX source of Hassan Jafarzadeh and Cody Fleming, *"Learning Model Predictive Control for Connected Autonomous Vehicles"*, `arXiv:1908.02879v1` (submitted 2019-08-07), together with compiling Lean 4 counterexamples and amended formulations.

### 1. Upper-Triangular vs. Diagonal Complementarity in the NLP Reformulation

- **Source location**: `lmpc_cavs.tex`, Section IV-C, Eq. (34f) (line 265) and accompanying discussion (lines 274–275).
- **Note**: In reformulating the mixed-integer nonlinear program (Section IV-A, Eqs. (20)–(21c)) as the nonlinear program (Section IV-C, Eqs. (34), (34a)–(34g)), the binary constraints $\zeta_i^\ell(\eta) \in \{0, 1\}$ are replaced by $0 \le \zeta_i^\ell(\eta) \le 1$ (Eq. (34g)), $\sum_{\ell=0}^{L-1} \sum_{\eta=0}^{N_i(t)} \zeta_i^\ell(\eta) = 1$ (Eq. (34e)), and
  $$\zeta_i^\ell(\eta)(1 - \zeta_i^\ell(\eta')) = 0, \quad \forall \eta' \ge \eta \qquad \text{(Eq. (34f))}.$$
  Because $\eta' \ge \eta$ ranges over all subsequent time indices rather than $\eta' = \eta$ alone, setting $\eta' = \eta$ restricts each $\zeta_i^\ell(\eta)$ to $\{0, 1\}$, and setting $\eta' > \eta$ forces $\zeta_i^\ell(\eta) \le \zeta_i^\ell(\eta')$. Combined with $\sum_{\ell, \eta} \zeta_i^\ell(\eta) = 1$, if $\zeta_i^\ell(\eta) = 1$ for any $\eta < N_i(t)$, then $\zeta_i^\ell(N_i(t)) = 1$ as well, making the double sum at least $2 \ne 1$. Consequently, Eq. (34f) forces $\zeta_i^\ell(\eta) = 0$ for every $\eta < N_i(t)$ and excludes all interior safe-set terminal candidates whenever $N_i(t) \ge 1$.
- **Lean Counterexamples & Characterization**:
  - [`erratum_upperTriComp_counterexample`](Papers/arxiv_1908_02879/BridgeScenario.lean) constructs a non-degenerate 1-state vehicle SR-LMPC instance ($L = 1$, $N = 2$, $N_i(t) = 2$, $\nu = 1$) where selecting the interior safe-set state at $\eta = 1 < 2$ (`indicatorSelector 0 1`) is feasible for the MINLP (`IsSrLmpcMinlpFeasible`) and satisfies $0 \le \zeta \le 1$ and $\sum \zeta = 1$, yet violates Eq. (34f) at $(\eta, \eta') = (1, 2)$.
  - [`isUpperTriCompSelector_forces_zero_of_lt`](Papers/arxiv_1908_02879/NlpReformulation.lean), [`uncertainLiteralNlp_forces_last_terminal`](Papers/arxiv_1908_02879/NlpReformulation.lean), and [`nlpWitness_diag_not_literal`](Papers/arxiv_1908_02879/NlpReformulation.lean) prove that `IsUpperTriCompSelector` forces $\zeta_i^\ell(\eta) = 0$ for all $\eta < N_i(t)$ and strictly shrinks the feasible set on a 2-state longitudinal vehicle instance.
- **Formalized statement**: Restricting the bilinear complementarity constraint to the diagonal $\eta' = \eta$,
  $$\zeta_i^\ell(\eta)(1 - \zeta_i^\ell(\eta)) = 0 \quad \forall \ell \in \{0, \dots, L-1\},\ \forall \eta \in \{0, \dots, N_i(t)\},$$
  (`IsDiagCompSelector`) restores exact equivalence of feasible sets and optimal objective values with the binary MINLP (`isBinarySimplexSelector_iff_diag_complementarity` in [`Papers/arxiv_1908_02879/BridgeScenario.lean`](Papers/arxiv_1908_02879/BridgeScenario.lean); `uncertainDiagNlp_feasible_iff_minlp` and `uncertainDiagNlp_optimal_iff_minlp` in [`Papers/arxiv_1908_02879/NlpReformulation.lean`](Papers/arxiv_1908_02879/NlpReformulation.lean)).

### 2. Discount Exponent Shift in the Communication Cost-to-Go Recurrence

- **Source location**: `lmpc_cavs.tex`, Section IV-B, Eq. (31) (lines 219–226).
- **Note**: For $0 < \alpha < 1$, the backward recurrence relating the communication-aware cost-to-go $q_i^\ell$ at step $k$ to step $k + 1$ and its closed-form sum is printed in Eq. (31) as
  $$\begin{aligned}
  q_i^\ell(x_i^\ell(k \mid t) \mid x_{i-1}^*(k \to N \mid t))
  &= z_i(x_i^\ell(k \mid t), u_i^\ell(k \mid t)) + \omega_{i-1,i}(x_i^\ell(k \mid t) \mid x_{i-1}^*(k \mid t)) \\
  &\quad + (\alpha - 1)\sum_{j=k+1}^{t+N} \alpha^{j-k}\omega_{i-1,i}(j) + q_i^\ell(x_i^\ell(k+1 \mid t) \mid x_{i-1}^*(k+1 \to N \mid t)) \\
  &= \sum_{j=k}^{t+N} \left[\alpha^{j-k}\omega_{i-1,i}(j) + z_i(x_i^\ell(j \mid t), u_i^\ell(j \mid t))\right].
  \end{aligned}$$
  To telescope to the closed-form sum on the last line (with terminal value $q_i^\ell(t+N) = \omega_{i-1,i}(t+N) + z_i(t+N)$), the step difference $\alpha^{j-k} - \alpha^{j-(k+1)} = (\alpha - 1)\alpha^{j-k-1}$ requires exponent $j - k - 1$ rather than $j - k$. With the printed exponent $j - k$, the recurrence exceeds the closed-form sum by
  $$(\alpha - 1)\sum_{j=k+1}^{t+N} (\alpha^{j-k} - 1)\omega_{i-1,i}(j) > 0$$
  whenever $0 < \alpha < 1$, $k < t + N$, and at least one future delivery time $\omega_{i-1,i}(j)$ is positive.
- **Lean Counterexamples & Residual Identity**:
  - [`commCostToGoPrinted_sub_sum_eq`](Papers/arxiv_1908_02879/UncertainChannel.lean) and [`commCostToGoSum_lt_commCostToGoPrinted`](Papers/arxiv_1908_02879/UncertainChannel.lean) prove the exact algebraic difference identity and strict inequality for all $0 < \alpha < 1$ with nonnegative delays and a positive future delay.
  - [`erratum_commCostToGo_counterexample`](Papers/arxiv_1908_02879/BridgeScenario.lean) exhibits an explicit instance ($N = 1$, $\alpha = 1/2 \in (0, 1)$, $\mathrm{PDR} = 1$, $\omega = [1, 1]$, $z = [0, 0]$ at $k = 0$) where the closed-form sum equals $3/2$ while the printed recurrence evaluates to $7/4 \ne 3/2$.
- **Formalized statement**: Replacing $\alpha^{j-k}$ by $\alpha^{j-k-1}$ in the backward sum together with the terminal value $q_i^\ell(t+N) = \omega_{i-1,i}(t+N) + z_i(t+N)$ (`commCostToGoCorr`) yields exact equality with the closed-form sum for all $k \le t + N$ (`commCostToGoCorr_eq_sum` in [`Papers/arxiv_1908_02879/UncertainChannel.lean`](Papers/arxiv_1908_02879/UncertainChannel.lean)).

### 3. Stage-Cost Positive Definiteness, Coercivity, and Finite Initial Cost in Section II-C

- **Source location**: `preliminaries.tex`, Section II, Eq. (4) (lines 27–29) and Section II-C (line 80, citing Rosolia & Borrelli, 2018).
- **Note**: Eq. (4) states $h(x_F, 0) = 0$ and $h(x_t^j, u_t^j) \succ 0$ for all $x_t^j \in \mathbb{R}^n \setminus \{x_F\}$ and $u_t^j \in \mathbb{R}^m \setminus \{0\}$ (`IsStageCostPairPos`), which literally leaves $h(x, 0)$ unconstrained when $x \ne x_F$ (and thus permits $h(x, 0) < 0$ at $u = 0$). In addition, concluding asymptotic convergence $\lim_{t \to \infty} x_t = x_F$ from finite-cost closed-loop trajectories in Section II-C requires stage-cost coercivity (`hcoerc`: for every $\varepsilon > 0$ there exists $\delta > 0$ such that $\|x' - x_F\| \ge \varepsilon \implies h(x', u') \ge \delta$, ruling out non-coercive positive-definite costs such as $h(x, u) = x_0^2/(1 + x_0^4) + u_0^2$) together with finite initial tail cost (`hk₀_fin`: $J_{0 \to \infty}^{k_0}(x_S) < \infty$), in line with the cited formulation of Rosolia & Borrelli (2018).
- **Formalized statement**: [`Papers/arxiv_1908_02879/Preliminaries.lean`](Papers/arxiv_1908_02879/Preliminaries.lean) defines both the literal pairwise condition (`IsStageCostPairPos`) and standard joint positive definiteness around $(x_F, 0)$ (`IsStageCostPositiveDefinite`, with `IsStageCostPositiveDefinite.to_pairPos`), and proves recursive feasibility, nonincreasing iteration cost, and asymptotic convergence (`lmpc_step_recursive_feasibility`, `lmpc_closedLoop_feasible_and_cost_nonincreasing`, `exists_lmpc_closedLoop_feasible_and_cost_nonincreasing`) under `IsStageCostPositiveDefinite`, `hcoerc`, and `hk₀_fin` without weakening the control-theoretic conclusions.

## Source & Attribution

- **Title**: *Learning Model Predictive Control for Connected Autonomous Vehicles*
- **Author(s)**: Hassan Jafarzadeh, Cody Fleming
- **Copyright**: Copyright © 2019 Hassan Jafarzadeh, Cody Fleming (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.02879 (`arXiv:1908.02879v1`); arXiv math.OC (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, and counterexamples are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

- **Covered**: All mathematical definitions, optimization formulations, control-theoretic invariance/feasibility/optimality results, uncertain-channel horizon and cost-to-go formulas, MINLP-to-NLP complementarity equivalence, Algorithm 1 loop invariants, and the two-vehicle bridge overpass kinematic scenario in the compiled LaTeX source (`main.tex` and its included section files).
- **Outside deductive scope**: External machine-learning channel predictors (such as the LSTM network discussed in Section IV-B) and numerical CPLEX optimization executions underlying the plots in Section V (`example.tex`, Figs. 3–4) are modeled via formal predictor inputs and verified through explicit discrete-time kinematic trajectories and feasibility witnesses.
- **Statement discrepancies and clarified hypotheses**: Two algebraic/constraint discrepancies in Section IV-B (Eq. (31)) and Section IV-C (Eq. (34f)) and the standard Section II-C stage-cost hypotheses relative to literal Eq. (4) are documented in `## Formalization Notes` alongside compiling Lean counterexamples on non-degenerate carriers and proved amended theorems.

## Module Structure

All six modules reside in `namespace Papers.arxiv_1908_02879`.

| Paper Section | Compiled TeX Source | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section II (Preliminaries) | `preliminaries.tex` | [`Papers/arxiv_1908_02879/Preliminaries.lean`](Papers/arxiv_1908_02879/Preliminaries.lean) | `trajRollout`, `sampledSafeSet`, `isControlInvariantSet_sampledSafeSet`, `iterCostToGo`, `iterCostToGo_bellman_le`, `lmpc_step_recursive_feasibility`, `lmpc_closedLoop_feasible_and_cost_nonincreasing` |
| Section III (Problem Formulation) | `problem_formulation.tex` | [`Papers/arxiv_1908_02879/PlatoonMPC.lean`](Papers/arxiv_1908_02879/PlatoonMPC.lean) | `weightedNormSq`, `InBox`, `timeToCollision`, `timeToCollision_ge_coe_iff`, `pos_ne_of_timeToCollision_ge`, `PlatoonDynamics`, `CavMpcSpec`, `IsCavMpcFeasible`, `cavMpcCost`, `cavMpc_first_step_admissible`, `convexOn_cavMpcCost_linear` |
| Section IV-A (Short Range LMPC) | `lmpc_cavs.tex` (§IV-A) | [`Papers/arxiv_1908_02879/ShortRangeLMPC.lean`](Papers/arxiv_1908_02879/ShortRangeLMPC.lean) | `dynamicSafeSet`, `backwardCostToGo`, `backwardCostToGo_eq_sum`, `SrLmpcSpec`, `IsBinarySimplexSelector`, `existsUnique_one_of_binary_simplex`, `srLmpc_terminal_selection_eq`, `srLmpc_minlp_iff_discrete_terminal`, `srLmpc_feasible_at_tau_zero`, `srLmpc_receding_horizon_shift` |
| Section IV-B (Uncertain Channel) | `lmpc_cavs.tex` (§IV-B) | [`Papers/arxiv_1908_02879/UncertainChannel.lean`](Papers/arxiv_1908_02879/UncertainChannel.lean) | `packetDeliveryTime`, `delayBucket`, `latestPacketTime`, `effectiveHorizon`, `prunedPacket`, `discountedDelayCost`, `commCostToGoCorr_eq_sum`, `commCostToGoPrinted_sub_sum_eq`, `IsDeadZoneFree`, `shortRangeBBWork_eq_ratio_mul_fullHorizonBBWork` |
| Section IV-C & Algorithm 1 | `lmpc_cavs.tex` (§IV-C), `Figures/sr-lmpc-algorithm.tex` | [`Papers/arxiv_1908_02879/NlpReformulation.lean`](Papers/arxiv_1908_02879/NlpReformulation.lean) | `IsDiagCompSelector`, `IsUpperTriCompSelector`, `uncertainDiagNlp_feasible_iff_minlp`, `uncertainDiagNlp_optimal_iff_minlp`, `isUpperTriCompSelector_forces_zero_of_lt`, `SrLmpcAlgoState`, `srLmpcAlgoInnerStep`, `srLmpcAlgoInnerStep_preserves_safeSet_invariant` |
| Section V & Discrepancy Witnesses | `example.tex`, `lmpc_cavs.tex` | [`Papers/arxiv_1908_02879/BridgeScenario.lean`](Papers/arxiv_1908_02879/BridgeScenario.lean) | `pointMassStep_eq_zoh`, `bridgeTableParams`, `bridge_braking_velocity_match`, `bridge_deadZone_disjoint_of_headway_gt`, `bridge_safe_nonDeadZone_policy`, `bridge_cavMpc_and_srLmpc_witness`, `erratum_upperTriComp_counterexample`, `erratum_commCostToGo_counterexample` |

## Highlights of the Formalization

- **Discrete-Time LMPC Foundations (`Preliminaries.lean`)**: Formalizes the infinite-horizon constrained optimal control problem on `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`, proves that the sampled safe set $\mathcal{SS}^j$ is monotone in $j$ and control-invariant (`Dynamics.IsControlInvariantSet`), establishes the Bellman inequality for the minimum cost-to-go $Q^j$, and gives complete proofs of recursive feasibility and monotonic cost non-increase along closed-loop LMPC trajectories (with asymptotic convergence to $x_F$ under stage-cost coercivity).
- **CAV Platoon MPC & Time-to-Collision (`PlatoonMPC.lean`)**: Models time-to-collision $\gamma_i \in \mathrm{WithTop}\,\mathbb{R}$, proves the exact threshold equivalence $\gamma_i(x_i, x_{i-1}) \ge \Gamma \iff d_i \ge \Gamma (v_i - v_{i-1})$ for $\Gamma > 0$ (implying strict spatial separation $p_i \ne p_{i-1}$ when closing), and establishes first-step receding-horizon admissibility and linear-dynamics objective convexity.
- **Short-Range LMPC & Channel Uncertainty (`ShortRangeLMPC.lean`, `UncertainChannel.lean`)**: Proves unique active terminal-state selection over binary simplex selectors, exact reduction of the short-range MINLP to discrete terminal-pair selection, one-step receding-horizon shift feasibility and Bellman descent, discrete delay-bucket uniqueness, stale-packet pruning to effective horizon $N_i(t) = N - (t - t_m)$, exact telescoping of the discounted communication cost-to-go, and Branch-and-Bound complexity scaling laws.
- **MINLP-to-NLP Reformulation & Bridge Scenario (`NlpReformulation.lean`, `BridgeScenario.lean`)**: Establishes exact feasibility and optimality equivalence between binary simplex selectors and diagonal complementarity constraints $\zeta_i^\ell(\eta)(1 - \zeta_i^\ell(\eta)) = 0$, proves safe-set invariance across Algorithm 1 iterations, bridges the double-integrator vehicle model to zero-order hold matrix exponentials, and verifies collision-free, dead-zone-free trajectories for the Table I bridge overpass parameters ($N = 70$, $\nu = 60$, $dt = 0.2\,\mathrm{s}$, $\Omega_d = [435, 480]\,\mathrm{m}$).
