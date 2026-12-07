# Stochastic Unit Commitment in Low-Inertia Grids (`arXiv:1904.03030v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, analytical derivations, linearization methods,
probabilistic contingency tree, and two-stage stochastic optimization formulation from
*Stochastic Unit Commitment in Low-Inertia Grids* (`arXiv:1904.03030v1`).

## Formalization Notes

The notes below record statement discrepancies and minor typographical disambiguations encountered
while formalizing *Stochastic Unit Commitment in Low-Inertia Grids* by Matthieu Paturet, Uros
Markovic, Stefanos Delikaraoglou, Evangelos Vrettos, Petros Aristidou, and Gabriela Hug
(`arXiv:1904.03030v1`, `main00.tex`).

---

### 1. Single-Endpoint Evaluation in Minimum Online and Offline Duration Constraints

- **Compiled source location (`arXiv:1904.03030v1`)**: Section V, Equations (11d)–(11e)
  (`main00.tex`, lines 358–359) and accompanying prose (`main00.tex`, line 393).
- **Source statement**: Equations (11d) and (11e) write
  $$u_{it} - u_{i(t-1)} \le u_{i\tau_i^1}, \quad \forall i, t, \qquad u_{i(t-1)} - u_{it} \le 1 - u_{i\tau_i^0}, \quad \forall i, t,$$
  where the accompanying text defines scalar indices
  $\tau_i^1 = \min\{t + T_i^1 - 1, T\}$ and $\tau_i^0 = \min\{t + T_i^0 - 1, T\}$ for minimum
  online duration $T_i^1$ and minimum offline duration $T_i^0$.
- **Note**: In standard mixed-integer unit commitment formulations (e.g., Arroyo and Conejo
  2000; Pandžić et al. [20]), the right-hand side is quantified over **every**
  period $\tau \in \{t, \dots, \min(t + T_i^1 - 1, T)\}$ (respectively
  $\tau \in \{t, \dots, \min(t + T_i^0 - 1, T)\}$). Evaluating only at the upper endpoint
  $\tau_i^1$ or $\tau_i^0$ is equivalent to the full window constraint when $T_i^{1/0} \in \{1, 2\}$,
  but for $T_i^1 \ge 3$ (or $T_i^0 \ge 3$) it leaves interior periods $t < \tau < \tau_i^{1/0}$
  unconstrained: a committed unit can start up at period $t$, shut down at $t + 1$, and restart at
  $\tau_i^1$, remaining online for only one period while satisfying `(11d)` at every $t$.
- **Lean counterexamples on non-degenerate networks**:
  `Papers.arxiv_1904_03030.min_on_endpoint_counterexample` and
  `Papers.arxiv_1904_03030.min_off_endpoint_counterexample`
  (`Papers/arxiv_1904_03030/ErrataCounterexamples.lean`) construct explicit 2-bus, 2-generator
  power networks over a 4-period horizon with symmetric transmission lines, positive active power
  limits `0 < pMin < pMax`, positive nodal demands, nonzero DC branch power flows, positive outage
  disturbances, positive expected cost, and underdamped ENTSO-E-feasible frequency dynamics at
  every period, satisfying `IsEndpointStochUCFeasible` with `T_0^1 = 3` (respectively `T_0^0 = 3`)
  while violating `IsMinOnlineTime` (respectively `IsMinOfflineTime`).
- **Formalized statement**: `Papers.arxiv_1904_03030.IsMinOnlineTime` and
  `Papers.arxiv_1904_03030.IsMinOfflineTime` (`Papers/arxiv_1904_03030/StochasticUC.lean`)
  quantify over all $\tau$ in the duration window, imply the literal endpoint forms
  (`IsMinOnlineTime.isEndpointMinOnline`, `IsMinOfflineTime.isEndpointMinOffline`), coincide with
  the literal endpoint forms when $1 \le T_i^{1/0} \le 2$
  (`isEndpointMinOnline_iff_isMinOnlineTime_of_le_two`,
  `isEndpointMinOffline_iff_isMinOfflineTime_of_le_two`), and satisfy the sliding-window minimum
  up/down-time inequalities (`isMinUpWindow_startUpVec_of_isMinOnlineTime`,
  `isMinDownWindow_shutDownVec_of_isMinOfflineTime`).

---

### 2. Joint Three-Variable Non-Convexity of the Frequency Nadir Magnitude Surface

- **Compiled source location (`arXiv:1904.03030v1`)**: Section III-A (`main00.tex`, line 214,
  discussing Equation (6)).
- **Source statement**: Following the three-variable least-squares piece-wise linearization
  objective `(6)` for $\Delta f_{\mathrm{max}}(R_g, F_g, M)$ at constant damping $D$, the text
  notes: *"Given the convex nature of the nadir function, the inner $\max$ operator chooses the
  appropriate PWL segment for each evaluation point..."*
- **Note**: While the pointwise maximum of affine planes
  $(R_g, F_g, M) \mapsto \max_{1 \le \nu \le \overline{\nu}} (a_\nu R_g + b_\nu F_g + c_\nu M + d_\nu)$
  is globally convex on $\mathbb{R}^3$, the exact analytical three-variable frequency nadir
  magnitude $(R_g, F_g, M) \mapsto |\Delta f_{\mathrm{max}}(M, T, D, R_g, F_g, \Delta P)|$ is not
  jointly convex on its underdamped physical domain.
- **Lean counterexample on physical underdamped parameters**:
  `Papers.arxiv_1904_03030.not_convexOn_abs_freqNadir_threeVar`
  (`Papers/arxiv_1904_03030/ErrataCounterexamples.lean`) proves that for synchronous turbine time
  constant $T = 6\,\mathrm{s}$, Table II damping $D = 3/5\,\mathrm{p.u.}$, and disturbance
  $\Delta P = 1\,\mathrm{p.u.}$, the map
  $(R_g, F_g, M) \mapsto |\mathrm{freqNadir}\,M\,6\,(3/5)\,R_g\,F_g\,1|$ violates midpoint
  convexity between the underdamped operating points $(4, 3, 8)$ and $(5, 1/2, 25)$ at their
  underdamped midpoint $(9/2, 7/4, 33/2)$.
- **Amended statement and soundness of bound extraction**:
  `Papers.arxiv_1904_03030.convexOn_pwlFit_epigraph_and_boundExtraction_exact`
  (`Papers/arxiv_1904_03030/ErrataCounterexamples.lean`) and
  `Papers.arxiv_1904_03030.isNadirConstrained_of_isBoundExtractedNadir`
  (`Papers/arxiv_1904_03030/FrequencyConstraints.lean`) establish that (i) the PWL max-of-affines
  surrogate `pwlMax3D` is globally convex on $\mathbb{R}^3$ with exact MILP epigraph threshold
  reformulation (`epigraph_pwlMax3D_iff`), and (ii) the paper's proposed Section III-B
  bound-extraction method (`IsBoundExtractedNadir`) relies solely on joint four-variable
  antitonicity (`abs_freqNadir_antitone`) rather than convexity, and therefore guarantees the exact
  nonlinear nadir limit across the entire underdamped domain.

---

### Minor Typographical Notation Notes (Non-Mathematical)

The following routine notation slips in `main00.tex` are disambiguated directly in the definitions
following the paper's own nomenclature and prose:

- **Section II-B, Equation (1) (line 159)**: writes $(s M_i + D_i)$ outside the
  summation over $i \in \mathcal{I}$, whereas Section II-A (line 153) defines $M_g$ and $D_g$ as
  the synchronous Center-of-Inertia inertia and damping constants (`generalInvTransferFun` uses
  `Mg` and `Dg`).
- **Section II-B, line 174**: parenthetically writes `nadir ($\dot{f}_\mathrm{max}$)` before
  Equation (4a) (line 177) defines nadir as $\Delta f_{\mathrm{max}}$ and
  RoCoF as $\dot{f}_{\mathrm{max}}$.
- **Section IV, Equation (10) (line 318)**: writes $y \neq k$ in the
  product subscript for outer contingency index $\kappa$, and uses $\pi[A(1, \tau)]$ under the
  homogeneous failure-rate assumption `(8b)`.
- **Section V, Equations (11o) and (11p) (lines 371–372)**: `(11o)` writes
  $\tilde{\delta}_{nt}$ and $\Lambda$ for the real-time voltage angle $\tilde{\delta}_{n\xi t}$
  (line 387) and transmission line set $\mathcal{L}$ (line 70); `(11p)` writes $w_{j\xi t}$ for
  the realized wind power upper bound $W^*_{j\xi t}$ explicitly stated in the accompanying sentence
  on line 397.

## Source & Attribution

- **Title**: *Stochastic Unit Commitment in Low-Inertia Grids*
- **Author(s)**: Matthieu Paturet, Uros Markovic, Stefanos Delikaraoglou, Evangelos Vrettos, Petros Aristidou, Gabriela Hug
- **Copyright**: Copyright © 2019 Matthieu Paturet, Uros Markovic, Stefanos Delikaraoglou, Evangelos Vrettos, Petros Aristidou, Gabriela Hug (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.03030 (`arXiv:1904.03030v1`); arXiv math.OC (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Summary

All declarations in `Papers.arxiv_1904_03030` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or external
axioms:

- **Sections II–V and Appendix A (analytical derivations, linearization theory, uncertainty tree,
  and two-stage stochastic UC)**: formalized in full, including the exact multi-machine and
  grid-forming converter Laplace transfer function reduction, the continuous-time step-response
  ODE and improper one-sided complex Laplace transform on $[0, \infty)$, global extremality of the
  analytic frequency nadir and initial RoCoF across all $t \ge 0$, four-variable joint antitonicity
  of the nonlinear frequency nadir magnitude justifying linear bound extraction, least-squares PWL
  convexity and epigraph reformulation, exponential failure-rate contingency probabilities and
  strict sub-probability $< 1$, and the network-constrained two-stage stochastic UC model.
- **Section VI (modified IEEE RTS-96 case study)**: formalizes the end-to-end frequency-security
  guarantee from stochastic UC feasibility to continuous-time post-contingency trajectories,
  relative constraint gaps $\eta$, optimal expected-cost monotonicity under frequency constraints,
  Table II thermal/VSM/droop parameters, Day-3 cost breakdown identities, and concrete multi-bus,
  multi-unit, multi-scenario non-vacuity and strict cost-separation witnesses. Large-scale numerical
  Gurobi MILP runs on the 48-bus, 120-hour empirical dataset are computational experiments in the
  source paper and are represented analytically via structural system parameters, exact cost-table
  identities, and verified finite-network witnesses.
- **Statement discrepancies**: two statement discrepancies in `arXiv:1904.03030v1` (single-endpoint
  indexing in minimum up/down-time constraints when $T_i^{1/0} \ge 3$, and non-convexity of the
  three-variable nadir magnitude surface) are documented with non-degenerate counterexamples and
  amended statements in `## Formalization Notes` and `ErrataCounterexamples.lean`.

## Module Structure

| Paper Section | Lean Module | Key Mathematical Content |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_1904_03030.lean` | Public re-export of all paper modules |
| Section II | `Papers/arxiv_1904_03030/FrequencyDynamics.lean` | Multi-machine + VSM/droop transfer function $G(s)$, reduction to 2nd-order uniform response, step-disturbance ODE, improper Laplace transform on $[0, \infty)$, exact nadir $t_m$ and $\Delta f_{\mathrm{max}}$, global nadir and RoCoF bounds over $t \ge 0$, steady-state limit $\Delta f_{\mathrm{ss}}$ |
| Section III & Appendix A | `Papers/arxiv_1904_03030/FrequencyConstraints.lean` | ENTSO-E 50 Hz SI limits, trajectory equivalences, 3D and 1D PWL max-of-affines convexity and epigraph MILP equivalence, 4-variable joint antitonicity `abs_freqNadir_antitone`, soundness of bound extraction `(7) ⇒ (5a)`, $2^{\lvert\mathcal{I}\rvert - 1}$ post-outage commitment count |
| Section IV | `Papers/arxiv_1904_03030/Uncertainty.lean` | Exponential failure/survival probabilities from `MTTF`, no-contingency $\pi_{c_0}$ and single-outage $\pi_{c_\kappa}$, simultaneous multi-outage residual and strict inequality $\sum_c \pi_c < 1$, rigorous `MTTF = 1000 h` (`K = 4`) bounds, 50-scenario product tree |
| Section V | `Papers/arxiv_1904_03030/StochasticUC.lean` | Two-stage stochastic UC objective and `Optimization.twoStageObjective` bridge, DC nodal balance, derived real-time balance and global power conservation, angle-shift invariance, endpoint vs. interval minimum up/down-time constraints and `UnitCommitment` window bridges, tight start-up/shut-down optimality, $F_{\xi t} < R_{\xi t}$ |
| Section VI | `Papers/arxiv_1904_03030/CaseStudy.lean` | End-to-end soundness `isExactFreqConstrained_of_isStochUCFeasible`, constraint gaps `nadirGap`/`rocofGap`/`qssGap`, cost monotonicity `ucOptCost_base_le_stoch`, Table II–IV identities, non-degenerate 3-bus/6-scenario witness and strict cost-separation witness |
| Formalization notes & Counterexamples | `Papers/arxiv_1904_03030/ErrataCounterexamples.lean` | Non-degenerate 2-bus counterexamples `min_on_endpoint_counterexample` and `min_off_endpoint_counterexample`, 3D nadir non-convexity `not_convexOn_abs_freqNadir_threeVar`, and repaired soundness summary |
