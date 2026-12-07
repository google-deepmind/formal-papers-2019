# Formalization of `arXiv:1902.06393v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Intermediate Inequality in the Proof of Theorem 4 (`manuscript.tex`, Section 4.1)

- **Compiled Location**: `manuscript.tex`, Section 4.1 (Stability of DFE), proof of Theorem 4 (line 369; proof at lines 373–397).
- **Note**: In the proof of Theorem 4, from the differential inequality
  $$\frac{ds(r,t)}{dt} \le \varphi - (\varphi + \theta(r)) s(r,t)$$
  (valid when $\lambda \le \varphi$ inside the feasible region $\Gamma$), the manuscript deduces that
  $$s(r,t) \le \frac{\varphi}{\varphi + \theta(r)} \quad \text{for any } r = r_1, \dots, r_m \text{ and } t \ge 0,$$
  and consequently $L'(t) = I'(t) \le 0$ for all $t \ge 0$. Under the standing assumptions of the paper, initial states in $\Gamma$ (Eq. (6)) only satisfy $0 \le s(r, 0) \le 1$, so trajectories initialized with $s(r, 0) > \frac{\varphi}{\varphi + \theta(r)}$ violate $s(r, t) \le \frac{\varphi}{\varphi + \theta(r)}$ (and may also have $I'(0) > 0$) near $t = 0$.
- **Compiling Counterexample**: `Papers.arxiv_1902_06393.theorem3_proof_step_counterexample` in [`DFEStability.lean`](Papers/arxiv_1902_06393/DFEStability.lean) constructs a valid $m = 2$ parameter tuple ($r = (1, 2)$, $P = (1/2, 1/2)$, $\beta = 7/50$, $\lambda = 1$, $\varphi = 1$, $\rho = 1$, $\theta_0 = 9/10$, $\alpha = 0$) with $\mathcal{R}_0 < 1$ and $\lambda \le \varphi$, together with the solution starting at $s(r_j, 0) = 99/100$, $i(r_j, 0) = 1/100$ in $\Gamma$, for which $s(r_j, 0) = 99/100 > 20/29 = \frac{\varphi}{\varphi + \theta(r_j)}$ and $I'(0) > 0$.
- **Formalization**: The statement of Theorem 4 itself holds verbatim on $\Gamma$. In [`DFEStability.lean`](Papers/arxiv_1902_06393/DFEStability.lean) (`ModelParams.theorem3_dfe_global_asymptotic_stability`), the differential inequality yields the comparison bound
  $$s(r_j, t) \le \frac{\varphi}{\varphi + \theta(r_j)} + \left(s(r_j, 0) - \frac{\varphi}{\varphi + \theta(r_j)}\right) e^{-(\varphi + \theta(r_j)) t},$$
  so $\limsup_{t \to \infty} s(r_j, t) \le \frac{\varphi}{\varphi + \theta(r_j)}$ uniformly in $j$. Since $\mathcal{R}_0 < 1$, choosing $\varepsilon > 0$ small enough ensures $I'(t) \le -\kappa I(t)$ ($\kappa > 0$) for all sufficiently large $t \ge T$, whence $I(t) \to 0$ and $s(r_j, t) \to \frac{\varphi}{\varphi + \theta(r_j)}$ as $t \to \infty$.

## Source & Attribution

- **Title**: *An SIS epidemic model with vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial constraints*
- **Author(s)**: Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin
- **Copyright**: Copyright © 2019 Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1902.06393 (`arXiv:1902.06393v1`); DOI: https://doi.org/10.1016/j.cnsns.2019.02.004; Communications in Nonlinear Science and Numerical Simulation 73: 52-73 (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization proves all analytical mathematical definitions, lemmas, remarks, and theorems of `arXiv:1902.06393v1` (Sections 2–6) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or `sorry`s.

- **Analytical Scope**: Every compiled definition, lemma, remark, and theorem in Sections 2–5 (Lemma 1, Remarks 1–2, Theorems 2–6) as well as the analytical critical density equivalence $\mathcal{R}_0 > 1 \iff \rho > \rho_c$ in Section 6 are proved in full.
- **Formalization Notes**: See `## Formalization Notes` for a counterexample (`theorem3_proof_step_counterexample`) to an intermediate bound in the manuscript's proof of Theorem 4 together with the repaired global asymptotic stability proof.
- **Numerical Simulation Boundary**: Section 6 also presents Monte Carlo stochastic agent-based simulations and numerical plots (Figures 4–13) illustrating parameter regimes; those numerical simulation figures are non-theorem empirical illustrations and are not part of the analytical ODE theorems formalized here.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_1902_06393.lean`](Papers/arxiv_1902_06393/) | Top-level public export module for `Papers.arxiv_1902_06393` |
| [`Defs.lean`](Papers/arxiv_1902_06393/Defs.lean) | Directed contact network (`planarDist`, `hasDirectedContact`, `inDegree`, `outDegree`), `ModelParams`, vaccination rate `θ(r)` (Eq. (1)), basic reproduction number `R₀` (Eq. (11)), Remarks 1–2, `3m`/`2m` ODE vector fields (Eqs. (2), (3), (5)), invariant sets (Eqs. (4), (6)), and `E₀` (Eq. (7)) |
| [`InvarianceAndEquilibria.lean`](Papers/arxiv_1902_06393/InvarianceAndEquilibria.lean) | Lemma 1, positive invariance and compactness of `Γ`, global forward existence and uniqueness, endemic self-consistency equation (Eq. (10)), `E*` (Eq. (12)), and Theorem 2 (existence and uniqueness of `E₀` and `E*`) |
| [`DFEStability.lean`](Papers/arxiv_1902_06393/DFEStability.lean) | Jacobian `J_{E₀}`, characteristic polynomial factorization, Theorem 3 (local asymptotic stability of `E₀` for `R₀ < 1`; nonlinear instability for `R₀ > 1`), Theorem 4 (global asymptotic stability of `E₀` in `Γ` for `R₀ < 1` and `λ ≤ φ`), and `theorem3_proof_step_counterexample` |
| [`EEStabilityAndPersistence.lean`](Papers/arxiv_1902_06393/EEStabilityAndPersistence.lean) | Jacobian `J_{E*}` (Eq. (13)), complex eigenvalue analysis (Eqs. (14)–(20)), Theorem 5 (local asymptotic stability of `E*` for `R₀ > 1`), positive invariance of `Γ*`, weak repulsion of `E₀` (Eq. (22)), and Theorem 6 (uniform persistence `liminf_{t → ∞} I(t) > ε` for `R₀ > 1`) |
| [`Main.lean`](Papers/arxiv_1902_06393/Main.lean) | Critical density equivalence ($\mathcal{R}_0 > 1 \iff \rho > \rho_c$), consolidated `threshold_dichotomy`, and concrete asymmetric-network and heterogeneous (`m = 2`) joint non-vacuity witnesses |

## Theorem Map

| Paper Reference (`manuscript.tex`) | Lean Declaration (`Papers.arxiv_1902_06393.*`) |
|:--- |:--- |
| Section 2.1 (Directed contact network) | `hasDirectedContact`, `inDegree`, `outDegree`, `sum_inDegree_eq_sum_outDegree` |
| Eq. (1), Section 2.2 | `ModelParams.vaccRate`, `ModelParams.vaccRate_eq_θ₀_mul_P_of_const_radius`, `ModelParams.vaccRate_eq_θ₀_of_unique` |
| Eqs. (2)–(4) | `ModelParams.fullDiscreteContagionField`, `sum_fullDiscreteContagionField_eq_zero`, `ModelParams.fullSystemField`, `initialSimplex` |
| Lemma 1 (Section 2.2) | `ModelParams.lemma1_fullSystem_invariant`, `ModelParams.lemma1_fullSystem_invariant_on_Ico` |
| Eqs. (5)–(12) | `ModelParams.reducedSystemField`, `feasibleRegion`, `ModelParams.dfePoint`, `ModelParams.selfConsistencyF`, `ModelParams.basicReprodNum`, `ModelParams.eePoint` |
| Theorem 2 (Section 3) | `ModelParams.theorem1_equilibria` |
| Remarks 1–2 (Section 3) | `ModelParams.basicReprodNum_eq_seed_infections`, `ModelParams.basicReprodNumWith_const_vacc`, `ModelParams.basicReprodNumWith_zero_vacc`, `ModelParams.basicReprodNum_of_unique` |
| Section 4.1 (`J_{E₀}` & characteristic equation) | `ModelParams.dfeJacobian`, `ModelParams.hasFDerivAt_reducedSystemField_dfePoint`, `ModelParams.charpoly_dfeJacobian` |
| Theorem 3 (Section 4.1) | `ModelParams.theorem2_dfe_local_stability_and_instability` |
| Theorem 4 (Section 4.1) | `ModelParams.theorem3_dfe_global_asymptotic_stability`, `theorem3_proof_step_counterexample` |
| Section 4.2 (`J_{E*}` & Eqs. (13)–(20)) | `ModelParams.eeJacobian`, `ModelParams.hasFDerivAt_reducedSystemField_eePoint`, `ModelParams.isHurwitzStable_eeJacobian` |
| Theorem 5 (Section 4.2) | `ModelParams.theorem4_ee_local_asymptotic_stability` |
| Section 5 (`Γ*` invariance & weak repulsion, Eq. (22)) | `ModelParams.isForwardInvariant_positiveInfectedRegion`, `ModelParams.isWeaklyRhoRepellingPoint_dfePoint` |
| Theorem 6 (Section 5) | `ModelParams.theorem5_uniform_persistence` |
| Section 6 (Critical density threshold `ρ_c`) | `ModelParams.criticalDensity`, `ModelParams.basicReprodNum_gt_one_iff_rho_gt_criticalDensity`, `ModelParams.basicReprodNum_lt_one_iff_rho_lt_criticalDensity`, `ModelParams.basicReprodNum_eq_one_iff_rho_eq_criticalDensity` |
| Sections 2–6 (Consolidated dichotomy & witnesses) | `threshold_dichotomy`, `asymmetricDirectedContact_witness`, `subcriticalWitnessParams_satisfies_hypotheses`, `supercriticalWitnessParams_satisfies_hypotheses` |
