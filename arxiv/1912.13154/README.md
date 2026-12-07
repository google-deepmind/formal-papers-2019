# Implicit Regularization and Momentum Algorithms in Nonlinearly Parameterized Adaptive Control and Prediction (`arXiv:1912.13154v7`)

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the analytical theory in **Nicholas M. Boffi** and **Jean-Jacques E. Slotine**, *"Implicit Regularization and Momentum Algorithms in Nonlinearly Parameterized Adaptive Control and Prediction"* (`arXiv:1912.13154v7`; *Neural Computation* (2021) 33(3):590–673).

## Formalization Notes

All section, proposition, equation, and appendix references below refer to `arXiv:1912.13154v7` (updated September 29, 2023).

---

### 1. Section 4.2 (Proposition 4.2, Equation (30)) & Appendix G — Signed $\lambda_{\max}$ vs Operator Norm in Hamiltonian Contraction

For a separable Hamiltonian $\mathcal{H}(p, q) = T(p) + U(q)$ with positive feedback gains $k_p > 0$ and $k_q > 0$, Section 4.2 (Equation (30)) and Appendix G write the sufficient condition for uniform negative definiteness of the symmetric part of the error Jacobian
\[
  \mathbf{J} = \begin{pmatrix} -k_p I & -\nabla_{\hat{q}}^2 U(\hat{q}) \\ \nabla_{\hat{p}}^2 T(\hat{p}) & -k_q I \end{pmatrix}
\]
as
\[
  k_q k_p > \frac{1}{4}\lambda_{\max}^2\bigl(\nabla_{\hat{p}}^2 T(\hat{p}) - \nabla_{\hat{q}}^2 U(\hat{q})\bigr),
\]
with analogous displays in Proposition 4.2 and the robotic Hamiltonian extension in Appendix G. Because $\lambda_{\min}$ and $\lambda_{\max}$ denote signed extreme eigenvalues, the Schur complement of $\frac{1}{2}(\mathbf{J} + \mathbf{J}^\top)$ requires bounding the squared operator norm $\|H_T - H_U\|_{\mathrm{op}}^2 = \max(\lambda_{\max}^2, \lambda_{\min}^2) < 4 k_p k_q$ (across the two mean-value evaluation points of $\nabla_p^2 T$ and $\nabla_q^2 U$) rather than the signed $\lambda_{\max}^2$ alone.

- **Counterexample in Lean 4**: `Papers.arxiv_1912_13154.separable_hamiltonian_contraction_counterexample` (`HamiltonianPrediction.lean`) constructs positive-definite quadratic Hessians $H_T = I_2$ and $H_U = \mathrm{diag}(\frac{1}{4}, \frac{11}{2})$ with $k_p = k_q = 1$, where $\lambda_{\max}(H_T - H_U) = \frac{3}{4}$ satisfies $\frac{1}{4}\lambda_{\max}^2 < k_q k_p$ while the symmetric part of $\mathbf{J}$ evaluates to $+\frac{5}{2} > 0$ at $(\tilde{p}, \tilde{q}) = ((0, 1), (0, -1))$.
- **Amended statements in Lean 4**: `hamiltonian_block_contraction_ineq`, `separable_hamiltonian_contraction_ineq`, `hamiltonian_predictor_convergence`, `separable_hamiltonian_predictor_convergence`, and `robotic_hamiltonian_predictor_convergence` (`HamiltonianPrediction.lean`) replace the signed $\lambda_{\max}$ condition with a uniform operator-norm bound $M^2 < 4 k_p k_q$ (or $M^2 < 4 \alpha_p \alpha_q$ in the coupled case).

---

### 2. Section 4.3 (Proposition 4.3) — Reference Acceleration Typo and Uniform Inertia Coercivity

In Proposition 4.3, the displayed reference acceleration contains a typographical slip writing $\ddot{q}_r = q_d - \Lambda(q - q_d)$ in place of $\dot{q}_r = \dot{q}_d - \Lambda(q - q_d)$ and $\ddot{q}_r = \ddot{q}_d - \Lambda(\dot{q} - \dot{q}_d)$. The formalization (`lagrangian_adaptive_control_lyapunov`, `lagrangian_adaptive_control_convergence` in `LagrangianControl.lean`) uses the intended reference velocity and acceleration definitions and assumes uniform positive-definiteness (coercivity) of the inertia matrix $\mathbf{H}(q)$.

---

### 3. Section 4.4 (Proposition 4.4) — Output vs State Convergence Without Observability

Proposition 4.4 states full-state convergence $\hat{x}(t) \to x(t)$ for an adaptive observer $\dot{\hat{x}} = f(\hat{x}) + Y(\hat{x}, t)\hat{a} + g(\hat{y}, y)$ without assuming observability of the output map $y = C x$, whereas the proof in Appendix F.6 notes that observability is needed to conclude $\hat{x}(t) \to x(t)$ from $\hat{y}(t) \to y(t)$.

- **Counterexample in Lean 4**: `Papers.arxiv_1912_13154.adaptive_observer_unobservable_counterexample` (`PredictorsObservers.lean`) constructs an unobservable 2D system with $C = [1, 0]$, $g(\hat{y}, y) = -(\hat{y} - y) e_0$, $x \equiv 0$, and $\hat{x} \equiv e_1$, satisfying every hypothesis of Proposition 4.4 with $\hat{y} \equiv y \equiv 0$ while $\hat{x} - x \not\to 0$.
- **Formalized statement in Lean 4**: `adaptive_observer_lyapunov` and `adaptive_observer_convergence` (`PredictorsObservers.lean`) formalize general two-argument contracting observer feedback $g(\hat{y}, y)$ with $g(u, u) = 0$ and prove global output convergence $\hat{y}(t) - y(t) \to 0$ (which immediately yields $\hat{x}(t) - x(t) \to 0$ whenever $C$ is injective/observable).

---

### 4. Section 4.5 (Proposition 4.5) — Omitted Convergence Conclusion, Time Constant $\tau > 0$, and Gain Condition $k + 1 > 0$

In Proposition 4.5, the proposition body states the recurrent neural network predictor and adaptation law without writing the convergence conclusion $\hat{x}(t) - x(t) \to 0$, and Appendix F.7 drops the scaling factor $\tau > 0$ in the time-derivative calculation. The formalization (`rnn_predictor_lyapunov_decay` and `rnn_predictor_convergence` in `PredictorsObservers.lean`) restores the time constant $\tau > 0$, makes explicit the damping condition $k + 1 > 0$, and proves $\hat{x}(t) - x(t) \to 0$.

---

### 5. Section 7 (Propositions 7.1 and 7.2) — Local Velocity Gradient Elastic Algorithms

- **Proposition 7.1 (strict positivity $k > 0$)**: The source statement allows $k \ge 0$ while concluding $\hat{a} - \bar{a} \in \mathcal{L}_2$. At the boundary $k = 0$, the center variable $\bar{a}$ decouples and any constant nonzero offset $\hat{a} - \bar{a} \equiv e_0$ fails $\mathcal{L}_2$ integrability (`local_velocityGradient_elastic_k_zero_counterexample` in `ElasticVelocityGradient.lean`). Under $k > 0$, `local_velocityGradient_elastic_convergence` establishes all stated boundedness, integrability, and $Q(x(t), t) \to 0$ conclusions.
- **Proposition 7.2 (statement & Appendix F.14 proof repairs)**: In the source manuscript, the $\dot{\bar{v}}$ equation contains a typographical slip writing $k_v(\hat{a} - \bar{a})$ (Appendix F.14 uses $k_v(\hat{v} - \bar{v})$), the proposition statement mixes matrix gain $P$ with scalar gain $\gamma > 0$ and omits Assumption 6.1, and Appendix F.14 omits $1/\gamma$ on $\|\hat{a} - \bar{a}\|^2$, double-counts the $-\frac{\beta}{\gamma} \mathcal{N}\|\hat{a} - \hat{v}\|^2$ term, and invokes a Young-inequality pair ($1 - \varepsilon(k_a + 1)/2 \ge 0$ and $2 k_a - (k_a + 1)/(2\varepsilon) \ge 0$) that has no solution $\varepsilon > 0$ for large $k_a$ (proved infeasible at $k_a = 10$ in `local_velocityGradient_momentum_elastic_proof_infeasible`). Using the $k_a$-weighted Lyapunov function
  \[
    V = Q(x, t) + \frac{1}{2\gamma}\|\hat{v} - a\|^2 + \frac{1}{2\gamma}\|\hat{a} - \hat{v}\|^2 + \frac{k_a}{2\gamma}\|\hat{a} - \bar{a}\|^2 + \frac{1}{2\gamma}\|\bar{v} - a\|^2
  \]
  under a $(1 - \alpha)$-margin form of Assumption 6.1 ($\frac{1}{2} < \alpha < 1$), `local_velocityGradient_momentum_elastic_convergence` (`ElasticVelocityGradient.lean`) proves all stated boundedness, $\mathcal{L}_2$ integrability, and $Q(x(t), t) \to 0$ conclusions for arbitrary $k_a > 0$ and $0 < k_v \le 2(1 - \alpha)\beta$.

---

### 6. Appendix E (Proposition E.4, Appendix G.6) — Proof-Only Typo ($D_2 < \frac{1}{2}$ vs $D_2 > \frac{1}{2}$)

In Appendix G.6 (proof of Proposition E.4), the concluding sentence writes $D_2 < \frac{1}{2}$, whereas Proposition E.4 itself correctly states $D_2 > \frac{1}{2}$. `bgf_tyukin_higherOrder_convergence` (`BoundedGainForgetting.lean`) proves Proposition E.4 under the exact stated threshold $D_2 > \frac{1}{2}$ and $\mu > \frac{4 D_2 - 2 + (2 D_1 + 1)^2}{\beta(4 D_2 - 1)}$.

---

### 7. Additional Generalizations, Sharpness Remarks, and Companion Results

- **Section 3.2 (`NonEuclideanTracking.lean`)**: Section 3.2 of `arXiv:1912.13154v7` assumes strong convexity of $\phi$ while also motivating even-power potentials $\phi(s) = s^p$ ($p \in \{2, 4, \dots\}$), whose Hessian vanishes at $s = 0$ for $p \ge 4$. `nonEuclidean_tracking_bregman_convergence` generalizes strong convexity to off-origin quadratic positivity $s^\top \nabla^2\phi(s) s > 0$ for $s \ne 0$ (covering all even-power potentials), while `nonEuclidean_tracking_bregman_counterexample` ($\phi(s) = (s - 1)^4$) confirms that bare strict convexity does not suffice.
- **Section 7 companions (`ElasticAlgorithms.lean`)**: Alongside the general local velocity-gradient elastic results of Section 7 (`ElasticVelocityGradient.lean`), `ElasticAlgorithms.lean` formalizes first-order and higher-order Slotine–Li and nonlinearly parameterized Tyukin elastic-averaging companions.
- **Section 8, Remark 8.1 (`NaturalMomentum.lean`)**: Formalizes the linearly parameterized Slotine–Li specialization of Proposition 8.1 (`natural_momentum_convergence`) together with the mirror-domain and primal-difference natural momentum variants noted in Remark 8.1 (`natural_momentum_mirror_convergence`, `natural_momentum_primal_convergence`), establishing sharp gain thresholds $\mu > \frac{\gamma(l+L)^2}{4\beta\eta l^3}$ and $\mu > \frac{\gamma(l+L)^2}{4\beta\eta l^2}$ and verifying via `natural_momentum_prop7_2_counterexample` that replacing $(l + L)^2$ by $(l + \gamma L)^2$ fails when $0 < \gamma < 1$.
- **Appendix G.1 (`ImplicitRegularization.lean`)**: Formalizes Proposition G.1 both in general multi-output linearly parameterized velocity-gradient momentum mirror-descent form (`implicit_reg_velocityGradient_momentum`, `implicit_reg_velocityGradient_momentum_min_potential`) and in the scalar Slotine–Li sliding-error specialization (`implicit_reg_higherOrder`, `implicit_reg_higherOrder_min_potential`).

## Source & Attribution

- **Title**: *Implicit Regularization and Momentum Algorithms in Nonlinearly Parameterized Adaptive Control and Prediction*
- **Authors**: Nicholas M. Boffi and Jean-Jacques E. Slotine
- **Copyright**: Copyright © 2019–2023 Nicholas M. Boffi and Jean-Jacques E. Slotine (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/1912.13154 (`arXiv:1912.13154v7`, submitted December 30, 2019, updated September 29, 2023); published in *Neural Computation* (2021) 33(3):590–673, DOI: https://doi.org/10.1162/neco_a_01360 (`10.1162/neco_a_01360`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided "as-is" without warranties or representations of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_1912_13154/*.lean`) and companion documentation (`README.md`) constitute an AI-generated Lean 4 formalization adapted from `arXiv:1912.13154v7`. All analytical definitions, assumptions, lemmas, and propositions in Sections 2–8 and Appendices C–G were translated and proved in Lean 4, including the clarifications, repairs, and counterexamples documented in `## Formalization Notes`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

- **Analytical scope**: Formalizes the mathematical definitions, assumptions, lemmas, and propositions in **Sections 2–8** and **Appendices C–G** of `arXiv:1912.13154v7`.
  - **Section 9** (*Simulations*), **Section 10** (*Concluding remarks and future directions*), and **Appendices A–B** (*Simulation details*) report numerical ODE experiments and narrative discussion outside the analytical theorem scope.
- **Modeling conventions**:
  - State vectors and parameter vectors are modeled on canonical finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin p)` (and matrix weight spaces `EuclideanSpace ℝ (Fin n × Fin n)` for recurrent neural networks), with symmetric positive-definite gain and inertia matrices `Matrix (Fin p) (Fin p) ℝ` (`Matrix.PosDef`) and canonical Fréchet gradients and Bregman divergences (`gradient`, `bregmanDivergence`).
  - Continuous-time trajectories on `[0, ∞)` (and maximal existence intervals `[0, T_x)`) are expressed via `HasDerivAt` laws. Standing uniform-in-time local boundedness (Assumption 2.1, `IsLocallyBoundedUniformlyInTime` / `IsRegressorLocallyBounded`) and the `(n - 1)`-stage sliding-variable filter `(d/dt + λ)^{n-1} x̃ = s` (`IsSlidingSystem`) are formalized directly, deriving derivative bounds and full state tracking `x(t) - x_d(t) → 0` via `errorModel_convergence` (Lemma C.2) and `linearSliding_bootstrap` without assuming external derivative bounds.
  - For strongly convex mirror-descent updates `d/dt ∇ψ(v_hat) = -(γ * s) • Y`, the velocity norm bound `‖v_hat'‖ ≤ (γ / l) |s| ‖Y‖` is proved internally from `StrongConvexOn` (`norm_v_hat_deriv_le`).

## Module Structure & Source Mapping

All declarations reside in `namespace Papers.arxiv_1912_13154` across 15 modules in `Papers/arxiv_1912_13154/`:

| Module | `arXiv:1912.13154v7` Sections & Results | Principal Declarations |
|:--- |:--- |:--- |
| `SlidingFilter.lean` | App. C (Lemma C.1, label: `lem:barbalat`) | `barbalat_improper_tendsto_zero`, `barbalat_abs_integral_bdd_tendsto_zero`, `barbalat_tendsto_zero`, `barbalat_sq_tendsto_zero`, `barbalat_scalar_sq_tendsto_zero` |
| `SlidingFilter.lean` | Sec. 2.1, App. C (filter calculus) | `lyapunov_nonneg_antitone_and_integrableOn`, `firstOrderFilter_variationOfConstants`, `firstOrderFilter_abs_le_of_integral_sq`, `firstOrderFilter_integral_sq_le`, `firstOrderFilter_tendsto_zero_of_L2` |
| `BregmanAdaptation.lean` | Sec. 2.2 (Assumption 2.2, label: `assmp:tyukin`) | `IsTyukinMonotone`, `isTyukinMonotone_of_singleLayer` |
| `BregmanAdaptation.lean` | Sec. 2.4 (Bregman & quadratic form calculus) | `bregmanDivergence_ge_strongConvex`, `tendsto_bregmanDivergence_cobounded_of_strongConvexOn`, `gradient_strong_monotone_of_strongConvexOn`, `hasDerivAt_bregmanDivergence_right`, `hasDerivAt_bregmanDivergence_both`, `quadForm` |
| `BregmanAdaptation.lean` | Sec. 3.1 (Assumption 3.1, label: `assmp:invert`) | `IsInvertibleOnTrajectory` |
| `BregmanAdaptation.lean` | App. E (Assumption E.1, label: `assmp:lower_bound`) | `IsTyukinLowerBounded` |
| `SlidingBootstrap.lean` | Sec. 2.1 (Assumption 2.1, label: `assmp:bound`) | `IsLocallyBoundedUniformlyInTime`, `IsRegressorLocallyBounded`, `slidingHierarchy_bdd_and_tendsto_zero`, `IsSlidingSystem`, `IsSlidingSystem.bdd_of_s_bdd`, `IsSlidingSystem.tendsto_zero` |
| `SlidingBootstrap.lean` | App. C (Lemma C.2, label: `lem:conv`) | `errorModel_finiteHorizon_bdd`, `errorModel_convergence`, `errorModel_convergence_of_integrableOn`, `linearSliding_bootstrap` |
| `ImplicitRegularization.lean` | Sec. 3.1 (label: `set:A`; Proposition 3.1, label: `prop:implicit_reg`) | `interpolatingSet`, `bregman_conservation_along_mirror_law`, `implicit_reg_linear`, `implicit_reg_linear_min_potential`, `implicit_reg_linear_witness` |
| `ImplicitRegularization.lean` | Sec. 3.1 (Assumption 3.1, label: `assmp:invert`) | `isInvertibleOnTrajectory_of_singleLayer` |
| `ImplicitRegularization.lean` | Sec. 3.1 (Proposition 3.2, label: `prop:tyukin_reg`) | `implicit_reg_nonlinear`, `implicit_reg_nonlinear_min_potential` |
| `ImplicitRegularization.lean` | App. G.1 (Proposition G.1, label: `prop:implicit_reg_app`) | `tendsto_of_mirror_deriv_coupling`, `implicit_reg_velocityGradient_momentum`, `implicit_reg_velocityGradient_momentum_min_potential`, `implicit_reg_higherOrder`, `implicit_reg_higherOrder_min_potential` |
| `NonEuclideanTracking.lean` | Sec. 3.2 (*Non-Euclidean measure of the tracking error*) | `hasDerivAt_lyapunov_nonEuclidean_tracking_grad`, `nonEuclidean_tracking_grad_convergence`, `hasDerivAt_lyapunov_nonEuclidean_tracking_bregman`, `nonEuclidean_tracking_bregman_convergence`, `nonEuclidean_tracking_bregman_counterexample` |
| `PredictorsObservers.lean` | Sec. 4.1 (Proposition 4.1, label: `prop:dyn_predict_gen`) | `adaptive_dynamics_prediction_lyapunov`, `adaptive_dynamics_prediction_convergence` |
| `PredictorsObservers.lean` | Sec. 4.4 (Proposition 4.4, label: `prop:adaptive_observer`) | `adaptive_observer_lyapunov`, `adaptive_observer_convergence`, `adaptive_observer_unobservable_counterexample` |
| `PredictorsObservers.lean` | Sec. 4.5 (Proposition 4.5, label: `prop:rec_net`) | `rnn_predictor_lyapunov_decay`, `rnn_predictor_convergence` |
| `HamiltonianPrediction.lean` | Sec. 4.2 (Proposition 4.2, label: `prop:ham_estimate`) | `hamiltonian_block_contraction_ineq`, `hamiltonian_predictor_lyapunov`, `hamiltonian_predictor_convergence` |
| `HamiltonianPrediction.lean` | Sec. 4.2 (Equation (30), label: `eqn:contr_sep`; App. G, label: `app2:ham`) | `separable_hamiltonian_contraction_ineq`, `separable_hamiltonian_contraction_counterexample`, `separable_hamiltonian_predictor_lyapunov`, `separable_hamiltonian_predictor_convergence`, `separable_hamiltonian_predictor_witness` |
| `HamiltonianPrediction.lean` | App. G (label: `app2:ham`, robotic Hamiltonians) | `robotic_hamiltonian_predictor_lyapunov`, `robotic_hamiltonian_predictor_convergence` |
| `LagrangianControl.lean` | Sec. 4.3 (Proposition 4.3, label: `prop:lagr_est`) | `lagrangianInertia`, `coriolisMatrix`, `lagrangianKineticRegressor`, `coriolis_eulerLagrange_eq`, `skew_symmetric_inertia_deriv_sub_two_coriolis`, `lagrangian_adaptive_control_lyapunov`, `lagrangian_adaptive_control_convergence`, `lagrangian_adaptive_control_witness` |
| `VelocityGradient.lean` | Sec. 2.3 (Assumptions 2.3–2.5, label: `assmp:sg1`, label: `assmp:sg2`, label: `assmp:sg3`; Proposition 2.1, label: `prop:sg_local`) | `tendsto_zero_of_tendsto_comp_posDef`, `local_velocityGradient_convergence` |
| `VelocityGradient.lean` | Sec. 2.3 (Assumptions 2.5–2.7, label: `assmp:sg3`, label: `assmp:sg4`, label: `assmp:sg5`; Proposition 2.2, label: `prop:sg_nonloc`) | `integral_velocityGradient_bound`, `integral_velocityGradient_convergence` |
| `VelocityGradient.lean` | Sec. 5 (Proposition 5.1, label: `prop:anna`) | `secondOrder_of_firstOrder_momentum`, `firstOrder_of_secondOrder_momentum`, `momentum_slotineLi_convergence`, `momentum_slotineLi_secondOrder_convergence` |
| `MomentumVelocityGradient.lean` | Sec. 6.1 (Assumption 6.1, label: `assmp:local_ho_cond`; Proposition 6.1, label: `prop:local_ho_sg`) | `local_velocityGradient_momentum_convergence` |
| `MomentumVelocityGradient.lean` | Sec. 6.1 (Assumption 6.2, label: `assmp:int_ho_cond`; Proposition 6.2, label: `prop:int_ho`) | `integral_velocityGradient_momentum_bound`, `integral_velocityGradient_momentum_convergence` |
| `MomentumVelocityGradient.lean` | Sec. 8 (Assumption 8.1, label: `assmp:local_ho_cond_rie`; Proposition 8.1, label: `prop:local_ho_sg_rie`) | `local_velocityGradient_naturalMomentum_convergence` |
| `MomentumVelocityGradient.lean` | Sec. 8 (Assumption 8.2, label: `assmp:int_ho_cond_rie`; Proposition 8.2, label: `prop:int_ho_rie`) | `integral_velocityGradient_naturalMomentum_bound`, `integral_velocityGradient_naturalMomentum_convergence` |
| `CompositeAdaptation.lean` | Sec. 6.2 (Proposition 6.3, label: `prop:comp_adapt`) | `composite_firstOrder_convergence` |
| `CompositeAdaptation.lean` | Sec. 6.2 (Proposition 6.4, label: `prop:ho_comp`) | `composite_higherOrder_convergence` |
| `CompositeAdaptation.lean` | App. D (Lemma D.1, label: `lemma:alpha_tyuk`) | `alphatronWeight`, `alphatronFeatureVec`, `alphatron_kernel_representation`, `tyukin_integral_kernel_representation`, `tyukin_euler_eq_alphatron` |
| `CompositeAdaptation.lean` | Sec. 6.3 (Proposition 6.5, label: `prop:ho_tyukin`) | `momentum_tyukin_convergence` |
| `ElasticVelocityGradient.lean` | Sec. 7 (Proposition 7.1, label: `prop:sg_local_elastic`) | `local_velocityGradient_elastic_convergence`, `local_velocityGradient_elastic_k_zero_counterexample` |
| `ElasticVelocityGradient.lean` | Sec. 7 (Proposition 7.2, label: `prop:sg_local_mom_elastic`) | `local_velocityGradient_momentum_elastic_convergence`, `local_velocityGradient_momentum_elastic_proof_infeasible` |
| `ElasticAlgorithms.lean` | Sec. 7 companions (Slotine–Li & Tyukin elastic-averaging laws) | `elastic_slotineLi_convergence`, `elastic_tyukin_convergence`, `elastic_higherOrder_a_convergence`, `elastic_higherOrder_v_convergence`, `elastic_higherOrder_av_convergence`, `elastic_higherOrder_av_witness` |
| `BoundedGainForgetting.lean` | App. E (Riccati invariance) | `outerProd`, `quadForm_outerProd`, `matOpNorm`, `hasDerivAt_inv_of_efls`, `bgfForgettingFactor`, `bgf_riccati_invariance` |
| `BoundedGainForgetting.lean` | App. E (Proposition E.1, label: `prop:bgf_1`) | `bgf_composite_firstOrder_convergence` |
| `BoundedGainForgetting.lean` | App. E (Proposition E.2, label: `prop:bgf_2`) | `bgf_composite_higherOrder_convergence` |
| `BoundedGainForgetting.lean` | App. E (Assumption E.1, label: `assmp:lower_bound`) | `isTyukinLowerBounded_of_singleLayer` |
| `BoundedGainForgetting.lean` | App. E (Proposition E.3, label: `prop:bgf_3`) | `bgf_tyukin_firstOrder_convergence` |
| `BoundedGainForgetting.lean` | App. E (Proposition E.4, label: `prop:bgf_4`) | `bgf_tyukin_higherOrder_convergence`, `bgf_tyukin_higherOrder_witness` |
| `NaturalMomentum.lean` | Sec. 8 (Proposition 8.1 specialization, label: `prop:local_ho_sg_rie`; Remark 8.1) | `norm_v_hat_deriv_le`, `natural_momentum_convergence`, `natural_momentum_mirror_convergence`, `natural_momentum_primal_convergence`, `natural_momentum_prop7_2_counterexample`, `natural_momentum_witness` |
