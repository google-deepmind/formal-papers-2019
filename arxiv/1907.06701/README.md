# Output Maximization Container Loading Problem with Time Availability Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, temporal-geometric decomposition, stochastic arrival process, and backward Bellman dynamic programming optimality results in Pedro B. Castellucci, Franklina M. B. Toledo, and Alysson M. Costa, *"Output maximization container loading problem with time availability constraints"* (`arXiv:1907.06701v1`, 2019).

## Formalization Notes

The following three statement discrepancies were identified in the compiled LaTeX source `ms.tex` of Pedro B. Castellucci, Franklina M. B. Toledo, and Alysson M. Costa, *"Output maximization container loading problem with time availability constraints"* (`arXiv:1907.06701v1`), and are accompanied by compiling counterexamples and exact repairs in the Lean 4 formalization.

### 1. Normalization of Time-Varying Arrival Probabilities in Equation `(8)`

- **Compiled location**: `ms.tex`, Section 3, Equation `(8)` (, lines 140–147).
- **Note**: Equation `(8)` specifies the probability that shipment $\mathcal{B}_t$ arrives in period $i \in \mathcal{T} = \{1, \ldots, N\}$ as
  $$\rho_i(\mathcal{X}_t = \mathcal{B}_t) = \begin{cases} \alpha_{it}(1 - \alpha_{it})^{i - t}, & \text{if } i \ge t, \\ 0, & \text{if } i < t, \end{cases}$$
  for general parameters $\alpha_{it} \in (0, 1]$. When $\alpha_{it}$ depends on the arrival period $i$, the sum $\sum_{i \in \mathcal{T}} \rho_i(\mathcal{X}_t = \mathcal{B}_t)$ can exceed $1$, so $\rho_{\bullet}(\mathcal{X}_t = \mathcal{B}_t)$ does not define a valid sub-probability distribution on $\mathcal{T}$.
- **Counterexample (`ArrivalProcess.lean`)**: For $N = 2$, $t = 1$, and $\alpha_{1,1} = 9/10$, $\alpha_{2,1} = 1/2$ (`paperArrivalProbCounterexampleProfile`), Equation `(8)` assigns probability $(9/10)(1 - 9/10)^0 = 9/10$ to arrival at $i = 1$ and probability $(1/2)(1 - 1/2)^1 = 1/4$ to arrival at $i = 2$, giving total probability $9/10 + 1/4 = 23/20 > 1$ (`sum_paperArrivalProb_counterexample`, `exists_sum_paperArrivalProb_gt_one`).
- **Resolution (`ArrivalProcess.lean`)**:
  1. When $\alpha_{it} = \alpha_t$ depends only on the shipment index $t$ (including the constant reliability index $\alpha_{it} = \alpha$ used in the paper's experiments), the finite geometric series telescopes to $1 - (1 - \alpha_t)^{N - t + 1} \in [0, 1]$ (`sum_paperArrivalProb_shipment_eq`), with residual mass $(1 - \alpha_t)^{N - t + 1}$ corresponding to arrival after period $N$.
  2. For general time-varying profiles $\alpha_{it} \in (0, 1]$, replacing $(1 - \alpha_{it})^{i - t}$ by the discrete-hazard survival product $\prod_{j = t}^{i - 1} (1 - \alpha_{jt})$ (`hazardArrivalProb`) yields total arrival probability $1 - \prod_{j = t}^N (1 - \alpha_{jt}) \in (0, 1]$ (`sum_hazardArrivalProb_eq`, `sum_hazardArrivalProb_mem_Ioc`) and reduces identically to Equation `(8)` whenever $\alpha_{it}$ is independent of $i$ (`hazardArrivalProb_eq_paperArrivalProb_of_indep`).

### 2. Empty-Set State-Space Conflation in Equations `(3)`–`(4)` (–)

- **Compiled location**: `ms.tex`, Section 3, Equations `(3)`–`(4)` (–, lines 113–117).
- **Note**: Equation `(3)` defines the terminal period cost $\mathcal{C}(\mathcal{X}_{|\mathcal{T}|}) = \frac{1}{|\mathcal{T}|} + L_1 L_2 L_3 \lceil \overline{\mathcal{E}}(\mathcal{X}_{|\mathcal{T}|}) / (L_1 L_2 L_3) \rceil$, while Equation `(4)` sets $\mathcal{C}(\emptyset, s) = \mathcal{C}(\emptyset) = 0$ to represent the post-dispatch finished state after loading has already occurred. Because $\mathcal{X}_t = \emptyset$ also denotes the active pre-arrival state in which no boxes have yet arrived, both formulas apply to $\mathcal{X}_N = \emptyset$ and yield conflicting values ($1/N > 0$ versus $0$).
- **Counterexample (`StoppingEquivalence.lean`)**: At any horizon $N \ge 1$ with active state $\mathcal{X}_N = \emptyset$, `activeTerminalCost` evaluates to $1/N > 0$ whereas `paperTerminalCost` evaluates to $0$ (`activeTerminalCost_empty_ne_paperTerminalCost`).
- **Resolution (`StoppingEquivalence.lean`)**: Representing active states as `some X` and the post-dispatch absorbed state as `none` (`mdpStageCost`, `mdpTerminalCost`) preserves zero post-dispatch cost while matching the backward Bellman recursion (`totalMdpCost_eq_clptacStoppingCost`), and agrees with the literal formula whenever $\mathcal{X}_t \neq \emptyset$ for all $t \in \mathcal{T}$ (`paperTrajectoryCost_eq_totalMdpCost_of_nonempty`).

### 3. Dummy Summation Domain Notation in Equation `(6)`

- **Compiled location**: `ms.tex`, Section 3, Equation `(6)` (, line 130).
- **Note**: Equation `(6)` writes the one-step continuation expectation as $\sum_{\overline{b} \subseteq \mathcal{X}_{t+1}} \rho_{t+1}(\overline{b} \mid \mathcal{X}_t) \mathcal{V}_{t+1}(\overline{b})$, where $\mathcal{X}_{t+1}$ is a typographical slip for the cumulative scheduled box universe $\overline{\mathcal{B}}_{t+1} = \bigcup_{s=1}^{t+1} \mathcal{B}_s$ defined four lines below (line 134).
- **Resolution (`BoxArrivalKernel.lean`, `StochasticLoading.lean`)**: Formulating the transition kernel on `candidateBoxStates shipment (t + 1)` and proving exact equality with the sum over all subsets of $\overline{\mathcal{B}}_{t+1}$ (`sum_boxTransitionProb_mul_eq_powerset`, `clptacBoxValueFn_step_powerset`) reconciles both expressions.

## Source & Attribution

- **Title**: *Output maximization container loading problem with time availability constraints*
- **Author(s)**: Pedro B. Castellucci, Franklina M. B. Toledo, Alysson M. Costa
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1907.06701 (`arXiv:1907.06701v1`, submitted 2019-07-15); arXiv math.OC (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems are formalized and machine-checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Three-dimensional orthogonal packing and temporal decomposition (Section 2)**: axis-aligned closed and open cuboids in $\mathbb{R}^3$, Lebesgue volume upper bounds on orthogonal packings, continuous-time box availability over $[0, T]$, exact decomposition of time-available packability into arrival filtering and static orthogonal packability, single-container maximum loaded volume $\mathcal{E}(X)$, unloaded volume $\overline{\mathcal{E}}(X)$, empty-volume fraction, and multi-container terminal ceiling bounds.
- **Stochastic shipment arrival process (Section 3, Equation (8) and Figure 1)**: discrete planning horizon $\mathcal{T} = \{1, \ldots, N\}$, non-terminal periods $\mathcal{T}^* = \{1, \ldots, N - 1\}$, single-shipment geometric arrival probabilities, canonical finite product probability space `ShipmentSampleSpace N` with probability measure `shipmentMeasure N α hα`, natural filtration `shipmentFiltration`, Markov transition kernels on shipment subsets and pushed-forward physical box sets, and the three-period transition diagram (`fig:dynProgImpl`).
- **Optimal stopping equivalence and backward Bellman optimality (Section 3, Equations (1)–(7))**: stage and terminal cost functions, absorbed Markov decision process trajectories, exact pointwise equivalence between adapted loading-or-waiting policies and horizon-bounded stopping times, model-independent optimality of $\mathbb{E}[\mathcal{V}_1(\mathcal{X}_1)]$ for any finite-candidate filtered Markov chain, monotonicity of the Bellman value and optimal expected cost with respect to the empty-volume penalty $\mu$, deterministic specialization ($\alpha_s = 1$) reducing to the static minimum over stopping periods, and a concrete $2 \times 1 \times 1$ container benchmark with three unit cubes.
- **Empirical experiments boundary (Subsections 3.1–3.2)**: the paper's Gurobi 7.0 MILP solver runtimes and 5,000-trial Monte Carlo simulations on the 47 benchmark instances of Ivancic (1989) are empirical computational experiments outside the deductive theorem scope; the qualitative monotonicity with respect to $\mu$ and a concrete three-dimensional packing instance are proved deductively.

## Module Map

- `Papers/arxiv_1907_06701.lean`: top-level umbrella module re-exporting all six submodules.
- `Papers/arxiv_1907_06701/ContainerLoading.lean`: three-dimensional orthogonal cuboid packing, Lebesgue volume bounds, continuous-time box availability, $\mathcal{E}(X)$ and $\overline{\mathcal{E}}(X)$, terminal ceiling bounds, and concrete $2 \times 1 \times 1$ container geometry.
- `Papers/arxiv_1907_06701/ArrivalProcess.lean`: discrete horizon $\mathcal{T}$ and $\mathcal{T}^*$, single-shipment arrival probability formula (including the time-varying normalization counterexample and discrete-hazard repair), canonical product probability space `ShipmentSampleSpace N`, natural filtration, shipment-level Markov transition kernel, Figure 1 transitions, and deterministic $\alpha = 1$ law.
- `Papers/arxiv_1907_06701/StoppingEquivalence.lean`: stage and terminal cost functions (Equations `(1)`–`(4)`), active vs. absorbed post-dispatch state separation, MDP trajectory cost, and exact equivalence with horizon-bounded stopping times.
- `Papers/arxiv_1907_06701/BellmanStopping.lean`: backward Bellman dynamic programming recursion (Equations `(6)`–`(7)`), general filtered-Markov optimal stopping and MDP policy optimality theorems, and monotonicity in $\mu$.
- `Papers/arxiv_1907_06701/BoxArrivalKernel.lean`: cumulative scheduled boxes $\overline{\mathcal{B}}_t$, bijection between shipment subsets and realizable box sets under pairwise disjoint nonempty shipments, pushed-forward box transition kernel, powerset sum invariance, and box-level Markov factorization.
- `Papers/arxiv_1907_06701/StochasticLoading.lean`: end-to-end instantiation on `shipmentMeasure N α hα`, equivalence between box-state and shipment-subset Bellman value functions, deterministic $\alpha = 1$ reduction to the static minimum over stopping periods, box-level Figure 1 transitions, and closed-form optimal policy regime switching on the $2 \times 1 \times 1$ container benchmark.
