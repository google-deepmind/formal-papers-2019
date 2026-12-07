# Distributed Dynamic Pricing of Multiscale Transportation Networks (`arXiv:1902.00946v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giacomo Como and Rosario Maggistro, *Distributed Dynamic Pricing of
Multiscale Transportation Networks* (`arXiv:1902.00946v3`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Distributed Dynamic Pricing of Multiscale Transportation Networks*
- **Author(s)**: Giacomo Como, Rosario Maggistro
- **Copyright**: Copyright © 2019 Giacomo Como, Rosario Maggistro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1902.00946 (`arXiv:1902.00946v3`, `arXiv:1902.00946`); arXiv
  math.DS (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, remarks,
and concrete example networks in Sections II–IV, Section VI (numerical simulation setup), and
Appendices A–B of `arXiv:1902.00946v3` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Directed multigraph traffic networks and min-cut feasibility** (Section II.1–II.2):
  directed multigraphs with parallel links and directed cycles on `TauCeti.ArrowWalk` and
  `TauCeti.SimplePath`, node-link and link-path incidence operators, feasible link flows
  $\mathcal{F}$, feasible path preferences $\mathcal{Z}$, and the max-flow min-cut equivalence
  $\mathcal{Z} \neq \emptyset \iff \lambda < C^{\text{min cut}}_{o, d}$.
- **Flow-density functions, latency regularity, and social optimum** (Section II.2, Assumption 1,
  Lemma 1, Appendix A): strictly increasing concave $C^2$ flow-density functions $\varphi_i$,
  link capacities $C_i \in (0, \infty]$, inverse flow-density maps, link latencies $\tau_i(y_i)$,
  strict convexity of $y_i \tau_i(y_i)$, and existence and uniqueness of the social optimum flow
  $y^*(\lambda)$.
- **Generalized Wardrop equilibria, Beckmann potential, and marginal cost pricing** (Section III,
  Proposition 1, Corollary 1, Remarks 2, 4, and 5, Appendix B): variational-inequality and convex
  Beckmann-potential characterizations of $y^{(\omega)}$, weighted latency/toll scaling, dynamic
  feedback marginal cost tolls $\omega_i(y_i) = y_i \tau_i'(y_i) = 1/\varphi_i'(x_i) - x_i/y_i$,
  and precomputed constant marginal cost tolls $w_i^* = y_i^*(\lambda)\tau_i'(y_i^*(\lambda))$.
- **Fast-scale junction routing and weighted $\ell_1$ Lyapunov dissipation** (Section II.3 and
  Section IV, Lemmas 2–3): local choice functions $G(z)$, routing matrix $R(z)$, physical density
  drift $H(y, z)$, positive outgoing routing fraction bounds, path-dependent smooth M-matrix
  Lyapunov weights `cyclicLyapWeight` on general cyclic multigraphs, and path-independent
  reachability weights `dagWeight` on acyclic networks.
- **Admissible perturbations, logit best response, and slack-entropy barriers** (Section II.3 and
  Section IV): general `AdmissiblePerturbation` theory, Lipschitz continuity of perturbed best
  responses, explicit softmax/logit best responses when $\lambda < \min_i C_i$, and capacity-safe
  slack-entropy barrier perturbations `barrierEntropyPerturbation` exhausting
  $\overline{\mathcal{Z}}$ across the full sub-min-cut range $0 < \lambda < C^{\text{min cut}}_{o, d}$.
- **Global forward well-posedness, singular perturbation, and multiscale closed-loop stability**
  (Section III–IV, Lemmas 4–9, Theorem 1, Corollary 1): global forward existence, uniqueness,
  positivity, and relative-interior invariance on $[0, \infty)$ for general cyclic multigraphs;
  eventual sub-capacity flow bounds; slow-scale composite potential Bregman dissipation; explicit
  nonnegative monotone tracking bound $\bar{\delta}(\eta) \to 0$ as $\eta \to 0$; zero-noise
  convergence $\lim_{\beta \to \infty} y^{(\omega, \beta)} = y^{(\omega)}$ (and $= y^*(\lambda)$
  under marginal cost pricing); and global exponential decay for $\lambda = 0$.
- **Concrete benchmark networks and closed-loop simulation system** (Sections II, III, and VI):
  cyclic four-node network `Ex1Q` ($C^{\text{min cut}}_{o, d} = 3$) with closed-loop barrier
  stabilization at bottleneck-exceeding throughput $\lambda = 2$, four-node Braess simulation
  network `BraessQ` with exact social optimum $y^*(1) = (1/2, 1/2, 0, 1/2, 1/2)$ and end-to-end
  closed-loop instantiation from the Section VI initial state, two-link parallel multigraph
  `Parallel2Q` proving dynamic vs. constant marginal cost robustness under the Remark 4 throughput
  shift $\lambda = 1 \to 2$, and statement-discrepancy counterexamples documented in
  [Formalization Notes](#formalization-notes).

Section V (lines 1662–1690) is an informal prose discussion sketching potential extensions to
multiple origin-destination pairs and non-separable Cell Transmission Models without theorem,
proposition, or lemma statements; Section VI (lines 1766–1841) presents empirical simulation plots
and time-delay experiments beyond the mathematical model; and Section VII (lines 1843–1851) is the
prose conclusion.

## Module Mapping

| Module | Compiled Source Correspondence (`arXiv:1902.00946v3`) | Main Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_1902_00946/Network.lean` | Section II.1–II.2 (Eqs. (1)–(3)) | `IsTrafficNetwork`, `nodeLinkMatrix`, `linkPathMatrix`, `eqFlow`, `feasibleFlows`, `feasiblePathPrefs`, `minCutCapacity`, max-flow min-cut feasibility |
| `Papers/arxiv_1902_00946/Latency.lean` | Section II.2, Assumption 1, Lemma 1, Appendix A | `IsFlowDensity`, `linkCapacity`, `invFlowDensity`, `latencyReal`, `latency`, Lemma 1 regularity/convexity, `expFlowDensity` |
| `Papers/arxiv_1902_00946/Wardrop.lean` | Section II.2 (Eq. (8)) & Section III (Definitions 1–2, Eq. (23)) | `totalLatency`, `socialOptimum`, `IsPricingPolicy`, `IsMonotonePricing`, `IsDecentralizedPricing`, `IsGenWardropEqOf`, `IsGenWardropEq` |
| `Papers/arxiv_1902_00946/Beckmann.lean` | Section III, Proposition 1, Remark 2, Appendix B | `beckmannTermOf`, `beckmannTerm`, `beckmannPotentialOf`, `beckmannPotential`, `pathPotential`, `existsUnique_genWardropEq_of_latency*`, `existsUnique_genWardropEq_of_unbounded_latency_policy`, `existsUnique_genWardropEq`, `wardropEq`, `weighted_wardrop_iff` |
| `Papers/arxiv_1902_00946/MarginalCost.lean` | Section III (marginal cost pricing, Remarks 4 & 5) | `marginalCostTollLink`, `constMarginalTollLink`, `wardropEq_marginalCostTollLink_eq_socialOptimum` |
| `Papers/arxiv_1902_00946/FastDynamics.lean` | Section II.3 (Eqs. (12)–(20)) & Lemma 2 | `localChoice`, `routingMatrix`, `flowDrift`, Lemma 2 (`lemma_l1_openPathPrefs`, `lemma_l1_multigraph`), `IsAcyclicNetwork`, `dagWeight` |
| `Papers/arxiv_1902_00946/FastLyapunov.lean` | Section IV (fast-scale Lyapunov function, Lemma 3, integral bounds) | `eqDensity`, `lyapV`, `lyapW`, `weightedLyapW`, `cyclicLyapWeight`, Lemma 3 dissipation & trajectory chain-rule bounds |
| `Papers/arxiv_1902_00946/BestResponse.lean` | Section II.3 (Eq. (18)) & Section IV (perturbed best response) | `AdmissiblePerturbation`, `perturbedBR`, `lipschitzWith_perturbedBR`, `negEntropy`, `logitBR`, `negEntropyPerturbation` |
| `Papers/arxiv_1902_00946/BarrierPerturbation.lean` | Section IV (perturbed best response, Lemma 9) | `barrierEntropyPerturbation`, `exists_abs_barrierEntropy_le_div`, `barrierApprox`, domain exhaustion of $\overline{\mathcal{Z}}$ |
| `Papers/arxiv_1902_00946/ClosedLoopODE.lean` | Section II.3–III (Eq. (19)), Lemma 4 | `IsLocallyLipschitzLink`, `IsClosedLoopTraj`, `exists_closedLoopTraj`, `closedLoopTraj_eqOn_Ici`, `overlineC`, `lemma_limitatezzafpi` |
| `Papers/arxiv_1902_00946/FlowUpperBound.lean` | Section III (Theorem 1) & Section IV.1 ($\eta \ge \eta^*$) | `maxZeroSlope`, `flowUpperBound`, `eventually_flowVec_le_flowUpperBound`, scalar trajectory calculus & multi-step trapping |
| `Papers/arxiv_1902_00946/SubCapacityBound.lean` | Section IV, Lemma 5 | `tildeC`, `maxInvDerivEq`, `u_vec_hasDeriv_and_bdd`, `lemma_limitatezzay`, `lemma_limitatezzay_traj` |
| `Papers/arxiv_1902_00946/SingularPerturbation.lean` | Section IV, Lemmas 6, 7, and 8 | `lemma_limitesupT`, `lemma_gradienteWpi`, `lemma_derivatatotaleW`, `eventually_norm_flowVec_sub_eqFlow_le`, `lemma_derivatatotaleW_acyclic` |
| `Papers/arxiv_1902_00946/PerturbedEquilibrium.lean` | Section IV (perturbed equilibrium, Lemma 9) | `perturbedEqPref`, `perturbedEqFlow`, `bregmanDissip`, `quadratic_growth_perturbedEqPref`, `sublevelGap`, Lemma 9 zero-noise limits |
| `Papers/arxiv_1902_00946/SlowScalePotential.lean` | Section IV.1 (slow-scale potential $\Psi(t)$ and $\limsup$ bound) | `slowPotential`, `hasDerivAt_slowPotential_traj`, `exists_slowPotential_dissip_const`, `deltaBar`, `limsup_norm_flowVec_sub_perturbedEqFlow_le` |
| `Papers/arxiv_1902_00946/MultiscaleStability.lean` | Section III (Theorem 1, Corollary 1, Remark 4) & Section IV | `IsZeroFlowTraj`, `theorem_main_zero_lam`, `theorem_main_admissible`, `theorem_main_barrier`, `theorem_main_logit`, `theorem_main_lipschitz`, Corollary 1 & constant-toll theorems |
| `Papers/arxiv_1902_00946/Benchmarks.lean` | Section II (Example 1, Figure 1), Remark 4, Section VI (Braess network) | `Ex1Q`, `BraessQ`, `braessOptFlow`, `socialOptimum_braessQ_expFlowDensity_two`, `Parallel2Q` static constant-toll non-robustness |
| `Papers/arxiv_1902_00946/ClosedLoopBenchmarks.lean` | Section VI, Section II (`Ex1Q`), Remark 4 (`Parallel2Q`) | `braessSimFlowDensity`, `braessSimX0`, `braessSimZ0`, `closedLoop_braess_*`, `ex1FlowDensity`, `closedLoop_ex1Q_*`, `closedLoop_parallel2Q_*` |
| `Papers/arxiv_1902_00946/Counterexamples.lean` | Companion counterexamples for [Formalization Notes](#formalization-notes) | `c2OnlyFlowDensity`, `isFlowDensity_arctan`, `discMonoTollLink`, `not_exists_isGenWardropEqOf_boundedLatency`, `nonMonoTollFlowDensity`, `Ex1Q` & `BraessQ` sharpness disproofs |

## Formalization Notes

This document records mathematical statement and proof-step discrepancies encountered while
formalizing Giacomo Como and Rosario Maggistro, *Distributed Dynamic Pricing of Multiscale
Transportation Networks* (`arXiv:1902.00946v3`, compiled source
`tolls_TAC_rev_2_submitted_Arxiv.tex`, lines 1–2109) under standard
Lean axioms. Each item below cites the compiled source location in `arXiv:1902.00946v3`, documents
any counterexample or quantifier/domain clarification on genuine flow-density functions and
transportation networks satisfying all standing assumptions of the paper, and states the sharp
theorem proved in `Papers.arxiv_1902_00946`.

---

### 1. Latency Regularity at Zero Flow and Vanishing Second Derivatives (Lemma 1 and Appendix A)

- **Compiled source location**: `arXiv:1902.00946v3`, Section II, Lemma 1 (lines 716–720) and
  Appendix A (lines 1853–1876).
- **Discrepancy**: Under Assumption 1 (lines 687–691), each
  flow-density function $\varphi_i : \mathbb{R}_+ \to \mathbb{R}_+$ is $C^2$ on $[0, \infty)$,
  strictly increasing, strictly concave, and satisfies $\varphi_i(0) = 0$ with
  $\varphi_i'(0) < +\infty$. Lemma 1 states that $\tau_i(y_i) = \varphi_i^{-1}(y_i) / y_i$ (with
  $\tau_i(0) = 1 / \varphi_i'(0)$) is $C^2$ on $[0, C_i)$, and Appendix A (line 1875) writes that
  strict concavity of $\varphi_i$ implies $b = \varphi_i''(x) < 0$ everywhere so that
  $(y \tau_i(y))'' = -b / a^3 > 0$.
  1. Because dividing $\varphi_i^{-1}(y)$ by $y$ loses one derivative at $y = 0$ via
     $\tau_i(y) = \int_0^1 (\varphi_i^{-1})'(t y)\,dt$, $C^2$ regularity of $\varphi_i$ on
     $[0, \infty)$ guarantees $\tau_i \in C^1([0, C_i)) \cap C^2((0, C_i))$, whereas $C^2$
     regularity of $\tau_i$ at $y = 0$ requires $C^3$ regularity of $\varphi_i$ near $0$. For
     $\varphi(x) = \int_0^x (1 + s^{3/2})^{-1}\,ds$ ($x \ge 0$), $\varphi$ satisfies Assumption 1
     with $\varphi''(x) = -\frac{3}{2} x^{1/2} (1 + x^{3/2})^{-2}$, while $\tau'(y)/y$ behaves like
     $c\,y^{-1/2}$ as $y \to 0^+$ and $\tau'$ is not differentiable at $y = 0$.
  2. Strict concavity of a $C^2$ function allows isolated points where $\varphi_i''(x) = 0$. For
     $\varphi(x) = \arctan(x)$ on $[0, \infty)$, $\varphi$ satisfies Assumption 1 with
     $\varphi''(0) = 0$, so the right-hand second derivative of $y \mapsto y \tau(y)$ at $y = 0$
     equals $0$ rather than being strictly positive.
- **Lean counterexamples**:
  - `Papers.arxiv_1902_00946.c2OnlyFlowDensity`,
    `Papers.arxiv_1902_00946.isFlowDensity_c2OnlyFlowDensity`,
    `Papers.arxiv_1902_00946.not_contDiffOn_two_latencyReal_c2OnlyFlowDensity`
    (`Papers/arxiv_1902_00946/Counterexamples.lean`).
  - `Papers.arxiv_1902_00946.isFlowDensity_arctan`,
    `Papers.arxiv_1902_00946.secondDerivWithin_arctan_zero`,
    `Papers.arxiv_1902_00946.secondDerivWithin_mul_latencyReal_arctan_zero`
    (`Papers/arxiv_1902_00946/Counterexamples.lean`).
- **Repaired Lean statements**:
  `Papers.arxiv_1902_00946.contDiffOn_one_latencyReal` ($C^1$ on $[0, C_i)$),
  `Papers.arxiv_1902_00946.contDiffOn_two_latencyReal_pos` ($C^2$ on $(0, C_i)$),
  `Papers.arxiv_1902_00946.contDiffOn_two_latencyReal_of_contDiffOn_three` ($C^2$ on $[0, C_i)$
  under $C^3$ regularity of $\varphi_i$), and
  `Papers.arxiv_1902_00946.strictConvexOn_mul_latencyReal` (strict convexity of
  $y \mapsto y \tau_i(y)$ on $[0, C_i)$ proved directly from $y \tau_i(y) = \varphi_i^{-1}(y)$
  without requiring $\varphi_i''(x) < 0$ everywhere), in `Papers/arxiv_1902_00946/Latency.lean`.

---

### 2. Continuity and Finite-Capacity Boundary Blow-Up for Generalized Wardrop Equilibrium Existence (Proposition 1)

- **Compiled source location**: `arXiv:1902.00946v3`, Section III, Proposition 1 (lines 977–987)
  and Appendix B (lines 1878–1880).
- **Discrepancy**:
  1. Proposition 1 states existence and uniqueness of a generalized Wardrop equilibrium $y^{(\omega)}$
     for every decentralized monotone feedback pricing policy $\omega : \mathcal{F} \to \mathbb{R}_+^{\mathcal{E}}$,
     without including linkwise continuity of $\omega_i$ on $[0, C_i)$ in the proposition statement
     (Appendix B, line 1879, subsequently treats $\tau_i + \omega_i$ as continuous when invoking
     Patriksson's variational-inequality theorems). On the two-link parallel network `Parallel2Q`
     with $\varphi_e = \mathrm{expFlowDensity}\ 3$ and throughput $\lambda = 1$, a step-function
     monotone decentralized toll jumping at $y_0 = 1/2$ admits no generalized Wardrop equilibrium.
  2. Proposition 1 states existence and uniqueness for arbitrary strictly increasing latency functions
     $\tau_i$ on feasible link flows $\mathcal{F} = \{y \in \mathbb{R}_+^{\mathcal{E}} : y_i < C_i\}$,
     without assuming $\lim_{y_i \to C_i^-} \tau_i(y_i) = +\infty$ when $C_i < +\infty$. When
     $C_i < +\infty$, bounded latencies need not deter saturation at the open capacity boundary: on
     `Parallel2Q` with finite capacities $C_e = 2$, throughput $\lambda = 3 < 4$, zero tolls
     $\omega = 0$, and continuous strictly increasing affine latencies $\tau_0(s) = 1 + s$,
     $\tau_1(s) = 10 + s$, no capacity-feasible generalized Wardrop equilibrium exists. When
     $C_i = +\infty$ everywhere (or when $\tau_i$ diverges at any finite $C_i$, as holds
     automatically for `latencyReal (φ e)`), existence and uniqueness hold for arbitrary
     continuous, nonnegative, strictly increasing link latencies $\tau_i$.
- **Lean counterexamples**:
  - `Papers.arxiv_1902_00946.discMonoTollLink`,
    `Papers.arxiv_1902_00946.isPricingPolicy_discMonoTollLink`,
    `Papers.arxiv_1902_00946.isMonotonePricing_discMonoTollLink`,
    `Papers.arxiv_1902_00946.isDecentralizedPricing_discMonoTollLink`,
    `Papers.arxiv_1902_00946.not_exists_isGenWardropEq_discMonoTollLink`
    (`Papers/arxiv_1902_00946/Counterexamples.lean`).
  - `Papers.arxiv_1902_00946.not_exists_isGenWardropEqOf_boundedLatency`
    (`Papers/arxiv_1902_00946/Counterexamples.lean`).
- **Repaired Lean statements**:
  - General latency profile `(C, τ)` (including uncapacitated `C_e = ⊤` with no blow-up or min-cut
    hypothesis, and finite `C_e < ⊤` with boundary blow-up):
    `Papers.arxiv_1902_00946.isGenWardropEqOf_iff_isMinOn_beckmannPotentialOf`,
    `Papers.arxiv_1902_00946.existsUnique_genWardropEq_of_latency`,
    `Papers.arxiv_1902_00946.existsUnique_genWardropEq_of_latency_monotone`,
    `Papers.arxiv_1902_00946.existsUnique_genWardropEq_of_latency_policy`, and
    `Papers.arxiv_1902_00946.existsUnique_genWardropEq_of_unbounded_latency_policy`
    (`Papers/arxiv_1902_00946/Beckmann.lean`).
  - Specialization to flow-density latencies `latencyReal (φ e)` (automatically continuous and
    diverging at finite capacity):
    `Papers.arxiv_1902_00946.existsUnique_genWardropEq`,
    `Papers.arxiv_1902_00946.existsUnique_genWardropEq_of_monotone`, and
    `Papers.arxiv_1902_00946.existsUnique_genWardropEq_of_policy`
    (`Papers/arxiv_1902_00946/Beckmann.lean`).

---

### 3. Codomain of Logit Best Response When $\min_i C_i \le \lambda < C^{\text{min cut}}_{o, d}$

- **Compiled source location**: `arXiv:1902.00946v3`, Section II (Eq. (18), lines 889–897) and
  Section IV (general perturbed best response, lines 1235–1248).
- **Discrepancy**: Line 889 types the explicit logit best response
  $F^{(\beta)}(l, w) = \lambda \exp(-\beta A'(l + w)) / (\mathbf{1}' \exp(-\beta A'(l + w)))$ into
  the feasible path-preference set $\mathcal{Z} = \{z \in \mathcal{S}_\lambda : A z \in \mathcal{F}\}$,
  and lines 1240–1248 describe standard negative entropy
  $h(z) = \beta^{-1} \sum_{\gamma \in \Gamma} z_\gamma \log z_\gamma$ on $\mathcal{Z}$ as an
  admissible perturbation on a closed convex domain $\mathcal{Z}_h \subseteq \mathcal{Z}$. For any
  $\lambda > 0$ and $\beta > 0$, $\sup_{l \ge 0} (A F^{(\beta)}(l, 0))_i = \lambda$ on every link
  $i \in \mathcal{E}$, so $F^{(\beta)}$ maps into $\mathcal{Z}$ (and $\mathcal{Z}$ is closed and
  coincides with $\mathcal{S}_\lambda$) if and only if $\lambda < C_i$ for every link $i$. On the
  paper's cyclic benchmark network (Example 1, Figure 1, Eq. (11)) at throughput
  $\lambda = 2 < C^{\text{min cut}}_{o, d} = 3$, link $i_2$ has capacity $C_{i_2} = 1 < 2$, so
  $\mathcal{Z}$ is not closed in $\mathcal{S}_\lambda$ and $F^{(\beta)}(l, 0) \notin \mathcal{Z}$
  for nonnegative link-cost vectors penalizing paths avoiding $i_2$.
- **Lean counterexamples**:
  `Papers.arxiv_1902_00946.iSup_eqFlow_logitBR_eq_lam`,
  `Papers.arxiv_1902_00946.feasiblePathPrefs_eq_pathSimplex_iff`
  (`Papers/arxiv_1902_00946/BestResponse.lean`), and
  `Papers.arxiv_1902_00946.exists_logitBR_notMem_feasiblePathPrefs_ex1Q`,
  `Papers.arxiv_1902_00946.feasiblePathPrefs_ex1Q_ne_pathSimplex`,
  `Papers.arxiv_1902_00946.not_isClosed_feasiblePathPrefs_ex1Q`
  (`Papers/arxiv_1902_00946/Counterexamples.lean`).
- **Repaired Lean statements**:
  - For explicit negative-entropy / logit best response when $\lambda < C_i$ for all $i$:
    `Papers.arxiv_1902_00946.negEntropyPerturbation` and
    `Papers.arxiv_1902_00946.theorem_main_logit` (`BestResponse.lean`,
    `MultiscaleStability.lean`).
  - Across the full sub-min-cut regime $0 < \lambda < C^{\text{min cut}}_{o, d}$ (including
    $\min_i C_i \le \lambda$): the capacity-respecting slack-entropy barrier admissible perturbation
    family `Papers.arxiv_1902_00946.barrierEntropyPerturbation` (`BarrierPerturbation.lean`) and
    `Papers.arxiv_1902_00946.theorem_main_barrier` (`MultiscaleStability.lean`).

---

### 4. Local Lipschitzness and Perceived-Cost Monotonicity of Dynamic Marginal Cost Tolls

- **Compiled source location**: `arXiv:1902.00946v3`, Section III, Theorem 1 (line 1124) and
  Corollary 1 (marginal cost pricing, lines 1154–1168).
- **Discrepancy**: Line 1158 states that dynamic marginal cost tolls
  $\omega_i(y_i) = y_i \tau_i'(y_i)$ are increasing functions of $y_i$ so that Theorem 1 (stated on
  line 1124 for Lipschitz-continuous monotone decentralized pricing policies on $\mathcal{F}$)
  applies directly.
  1. For finite-capacity flow-density functions such as the paper's benchmark
     $\varphi_i(x_i) = 2(1 - e^{-x_i})$ (Eq. (9)),
     $\omega_i(y_i) = (2 - y_i)^{-1} - \tau_i(y_i) \to +\infty$ as $y_i \to 2^-$, so $\omega_i$ is
     locally Lipschitz on compact subsets of $[0, 2)$ rather than globally Lipschitz on
     $\mathcal{F}$.
  2. Differentiating $\omega_i(\varphi_i(x)) = 1 / \varphi_i'(x) - x / \varphi_i(x)$ shows that
     when $\varphi_i''(x_0) = 0$ at an interior density $x_0 > 0$ (for example
     $\varphi(x) = \int_0^x (2 - \arctan((s - 1)^3))\,ds$), $\omega_i'(y_1) = -\tau_i'(y_1) < 0$ at
     $y_1 = \varphi(1)$, so $\omega_i$ itself is not monotone on $[0, C_i)$, even though the
     perceived link cost $\tau_i(y_i) + \omega_i(y_i) = 1 / \varphi_i'(\varphi_i^{-1}(y_i))$ is
     always strictly increasing on $[0, C_i)$.
- **Lean counterexamples**:
  `Papers.arxiv_1902_00946.not_exists_lipschitzOnWith_marginalCostTollLink_expFlowDensity`,
  `Papers.arxiv_1902_00946.nonMonoTollFlowDensity`,
  `Papers.arxiv_1902_00946.isFlowDensity_nonMonoTollFlowDensity`,
  `Papers.arxiv_1902_00946.not_monotoneOn_marginalCostTollLink_nonMonoTollFlowDensity`
  (`Papers/arxiv_1902_00946/Counterexamples.lean`).
- **Repaired Lean statements**:
  Closed-loop global well-posedness and singular-perturbation stability are proved under linkwise
  local Lipschitz regularity `Papers.arxiv_1902_00946.IsLocallyLipschitzLink` and perceived-cost
  strict monotonicity `StrictMonoOn (fun s ↦ latencyReal (φ e) s + ωLink e s)`, both of which hold
  unconditionally for dynamic marginal cost tolls via
  `Papers.arxiv_1902_00946.isLocallyLipschitzLink_marginalCostTollLink` and
  `Papers.arxiv_1902_00946.strictMonoOn_latencyReal_add_marginalCostTollLink`, yielding
  `Papers.arxiv_1902_00946.corollary_marginalCost_barrier` and
  `Papers.arxiv_1902_00946.corollary_marginalCost_logit` (`MultiscaleStability.lean`).

---

### 5. Fast-Scale $\ell_1$ Dissipation on Series and Cyclic Networks (Lemma 3)

- **Compiled source location**: `arXiv:1902.00946v3`, Section IV, Lemma 3 (lines 1312–1358).
- **Discrepancy**: In the proof of Lemma 3 (line 1342), the displayed chain writes
  $\delta_i \ge \min_{k \in \overline{\mathcal{E}}} \delta_k \ge \|\delta\|_1 / |\mathcal{E}|$ for
  $\delta_i = |y_i - y_i^z|$, reversing $\min$ and $\max$. For the unweighted $\ell_1$ Lyapunov
  function $W(x, z) = \|x - x^z\|_1$, no constant $\varsigma > 0$ satisfies
  $\nabla_x W(x, z)' H(y, z) \le -\varsigma V(y, z)$ across all $(x, z) \in \mathbb{R}_+^{\mathcal{E}}
  \times \mathcal{Z}^\circ$ even on the two-link series network $0 \to 1 \to 2$ (when $y_{01} - y_{01}^z
  = 1$ and $y_{12} - y_{12}^z = \varepsilon \to 0^+$, $\nabla_x W' H = -\varepsilon$ while
  $V = 1 + \varepsilon$). Moreover, on the cyclic network `Ex1Q` containing the directed cycle
  $1 \leftrightarrow 2$, no single path-independent positive weight vector $w \in (0, \infty)^{\mathcal{E}}$
  yields $\nabla_x W_w(x, z)' H(y, z) \le -\varsigma V(y, z)$ across all $z \in \mathcal{Z}^\circ$.
- **Lean counterexamples**:
  - `Papers.arxiv_1902_00946.not_forall_gradW_x_dot_flowDrift_le_neg_pos_mul_lyapV`
    (`Papers/arxiv_1902_00946/FastLyapunov.lean`).
  - `Papers.arxiv_1902_00946.not_exists_pos_weight_gradWeightedW_le_neg_pos_mul_lyapV_ex1Q`
    (`Papers/arxiv_1902_00946/Counterexamples.lean`).
- **Repaired Lean statements**:
  - Unweighted nonpositivity and active-set minimum dissipation:
    `Papers.arxiv_1902_00946.gradW_x_dot_flowDrift_nonpos` and
    `Papers.arxiv_1902_00946.gradW_x_dot_flowDrift_le_neg_inf_of_pos` (`FastLyapunov.lean`).
  - Smooth path-dependent finite-Neumann M-matrix weights
    `Papers.arxiv_1902_00946.cyclicLyapWeight` achieving strict $-V(y, z)$ dissipation on
    arbitrary cyclic multigraphs (`cyclicLyapWeight_spec`, `contDiffOn_cyclicLyapWeight`), together
    with uniform path-independent `dagWeight Q` on acyclic networks
    (`gradWeightedW_dagWeight_flowDrift_le_neg_lyapV`), driving Lemmas 5 and 8 across general
    cyclic multigraphs in `Papers/arxiv_1902_00946/SubCapacityBound.lean` and
    `Papers/arxiv_1902_00946/SingularPerturbation.lean`.

---

### 6. Eventual vs. Initial-Time Uniform Sub-Capacity Flow Bound (Lemma 5)

- **Compiled source location**: `arXiv:1902.00946v3`, Section IV, Lemma 5 (lines 1403–1409 and
  1458–1460).
- **Discrepancy**: Lemma 5 states that there exist constants $\tilde{C}_i < C_i$ independent of the
  initial condition $(z(0), x(0)) \in \mathcal{Z}^\circ \times \mathbb{R}_+^{\mathcal{E}}$ such that
  $y_i(t) \le \tilde{C}_i < C_i$ for all $t \ge 0$. Because $x(0)$ ranges over all of
  $\mathbb{R}_+^{\mathcal{E}}$ and $\lim_{x_i \to +\infty} \varphi_i(x_i) = C_i$, evaluating at
  $t = 0$ gives $\sup_{x(0) \ge 0} y_i(0) = C_i$, so no initial-condition-independent threshold
  $\tilde{C}_i < C_i$ can hold at $t = 0$ across all $x(0) \in \mathbb{R}_+^{\mathcal{E}}$.
- **Lean counterexample**:
  `Papers.arxiv_1902_00946.not_exists_uniform_subCapacity_bound_initial_density_braessQ`
  (`Papers/arxiv_1902_00946/Counterexamples.lean`).
- **Repaired Lean statements**:
  `Papers.arxiv_1902_00946.lemma_limitatezzay` establishes an initial-condition- and
  $\eta$-independent threshold `tildeC φ h e < C_e` holding eventually for all $t \ge t_1$, and
  `Papers.arxiv_1902_00946.lemma_limitatezzay_traj` establishes a trajectory-dependent threshold
  `hatC e < C_e` holding for all $t \ge 0$ (`Papers/arxiv_1902_00946/SubCapacityBound.lean`).

---

### 7. Outgoing Routing Lower Bound on Multigraphs and Boundary Points (Lemma 2)

- **Compiled source location**: `arXiv:1902.00946v3`, Section IV, Lemma 2.
- **Clarification**: Lemma 2 states a $|V|^{-1}$ lower bound on positive outgoing routing fractions
  $G_i(z)$ for $z \in \mathcal{Z}^\circ$. The formalization establishes this exact $|V|^{-1}$ bound
  on `openPathPrefs` (`Papers.arxiv_1902_00946.lemma_l1_openPathPrefs`) and on all nonnegative path
  preferences for simple graphs (`Papers.arxiv_1902_00946.lemma_l1_simple`), while on general
  multigraphs with parallel links at zero-inflow boundary points $z \in \partial \mathcal{Z}$ the
  uniform fallback in Eq. (15) yields $(\max(|V|, |E|))^{-1}$
  (`Papers.arxiv_1902_00946.lemma_l1_multigraph` in `Papers/arxiv_1902_00946/FastDynamics.lean`).

---

### 8. Compact Interior Trapping Quantifiers (Lemma 6)

- **Compiled source location**: `arXiv:1902.00946v3`, Section IV, Lemma 6.
- **Clarification**: In `Papers.arxiv_1902_00946.lemma_limitesupT`
  (`Papers/arxiv_1902_00946/SingularPerturbation.lean`), two quantifier dependencies left implicit
  in the source statement are made explicit: the theorem includes the upper threshold
  $0 < \eta < \eta_1^*$ inherited from Lemma 5, and places the entry time $t_2$ inside the
  quantifier over initial conditions $(x_0, z_0)$ (since draining arbitrarily large initial densities
  $x_0 \in \mathbb{R}_+^{\mathcal{E}}$ requires time depending on $x_0$).

---

### 9. Additional Proof Completions (Section IV.1 and Lemma 9)

- **Large-$\eta$ flow bound (Section IV.1)**: For $\eta \ge \eta^*$ in the proof of Theorem 1,
  `Papers/arxiv_1902_00946/FlowUpperBound.lean` (`flowUpperBound`,
  `eventually_flowVec_le_flowUpperBound`) supplies a constructive sub-capacity trapping proof via
  scalar trajectory calculus.
- **Capacity-boundary exclusion (Section IV, Lemma 9)**: In the zero-noise limit $\beta \to \infty$
  (`Papers/arxiv_1902_00946/PerturbedEquilibrium.lean`), `tendsto_perturbedEqFlow_wardropEq_of_family`
  and its instantiations close an internal proof gap in Lemma 9 by ruling out accumulation on the
  capacity boundary $\hat{y}_i = C_i$ via `tendsto_latencyReal_atTop`.
