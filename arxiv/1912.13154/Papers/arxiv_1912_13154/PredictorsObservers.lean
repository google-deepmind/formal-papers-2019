module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicholas M. Boffi and Jean-Jacques E. Slotine, "Implicit Regularization and Momentum Algorithms in
Nonlinearly Parameterized Adaptive Control and Prediction", arXiv:1912.13154v7 (v7),
https://arxiv.org/abs/1912.13154; Neural Computation (2021) 33(3):590-673,
DOI: 10.1162/neco_a_01360 (https://doi.org/10.1162/neco_a_01360). Copyright (c) 2019-2023
Nicholas M. Boffi and Jean-Jacques E. Slotine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties per Section 5
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1912_13154.BregmanAdaptation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Papers.arxiv_1912_13154.SlidingFilter

/-!
# Regularized Adaptive Dynamics Prediction, Observers, and Recurrent Neural Networks

This module formalizes Propositions 4.1 (Section 4.1), 4.4 (Section 4.4), and 4.5 (Section 4.5),
with proofs in Appendices F.3, F.6, and F.7 of Boffi and Slotine, *Implicit Regularization and
Momentum Algorithms in Nonlinearly Parameterized Adaptive Control and Prediction*
(`arXiv:1912.13154v7`):

1. **Regularized adaptive dynamics prediction (Proposition 4.1, Section 4.1)**:
   for $\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}) + \mathbf{c}(t)$ with
   $\mathbf{f}(\mathbf{x}) = \mathbf{Y}(\mathbf{x}) \mathbf{a}$, predictor
   $\dot{\hat{\mathbf{x}}} = \mathbf{Y}(\hat{\mathbf{x}})\hat{\mathbf{a}} +
   \mathbf{g}(\hat{\mathbf{x}}, \mathbf{x}(t)) + \mathbf{c}(t)$ with arbitrary two-argument
   feedback satisfying $\mathbf{g}(\mathbf{u}, \mathbf{u}) = 0$, and mirror-descent law
   $\frac{d}{dt}\nabla\psi(\hat{\mathbf{a}}) =
   -\gamma \mathbf{Y}(\hat{\mathbf{x}})^\top \mathbf{\Gamma} (\hat{\mathbf{x}} - \mathbf{x})$, the
   Lyapunov function $V = \frac{1}{2} \mathbf{e}^\top \mathbf{\Gamma} \mathbf{e} +
   \frac{1}{\gamma} D_\psi(\mathbf{a}, \hat{\mathbf{a}})$ satisfies
   $\dot{V} = \mathbf{e}^\top \mathbf{\Gamma}
   \bigl(\mathbf{f}(\hat{\mathbf{x}}) - \mathbf{f}(\mathbf{x}) +
   \mathbf{g}(\hat{\mathbf{x}}, \mathbf{x})\bigr)
   \le -c_{\mathrm{contr}}\, \mathbf{e}^\top \mathbf{\Gamma} \mathbf{e}$ under uniform
   input-dependent metric contraction of $\mathbf{z} \mapsto \mathbf{f}(\mathbf{z}) +
   \mathbf{g}(\mathbf{z}, \mathbf{u})$.
   When $\mathbf{f}$, $\mathbf{g}$, and $\mathbf{Y}$ are continuous, the plant trajectory
   $\mathbf{x}$ is continuous and bounded, and $D_\psi(\mathbf{a}, \cdot)$ is radially unbounded,
   compactness of closed balls in finite dimensions automatically bounds $\dot{\mathbf{e}}$, giving
   $\mathbf{e} \in \mathcal{L}_2 \cap \mathcal{L}_\infty$, bounded $\hat{\mathbf{a}}$, and
   $\mathbf{e}(t) \to 0$.
2. **Regularized adaptive observer design (Proposition 4.4, Section 4.4)**:
   for linear readout $\mathbf{y} = \mathbf{C} \mathbf{x}$,
   $\dot{\mathbf{x}} = \mathbf{Y}(\mathbf{y}) \mathbf{a} + \mathbf{c}(t)$, observer
   $\dot{\hat{\mathbf{x}}} = \mathbf{Y}(\hat{\mathbf{y}})\hat{\mathbf{a}} + \mathbf{c}(t) +
   \mathbf{g}(\hat{\mathbf{y}}, \mathbf{y}(t))$ with $\mathbf{g}(\mathbf{u}, \mathbf{u}) = 0$, and
   $\frac{d}{dt}\nabla\psi(\hat{\mathbf{a}}) =
   -\gamma \mathbf{Y}(\hat{\mathbf{y}})^\top \mathbf{C}^\top \mathbf{\Gamma} \tilde{\mathbf{y}}$,
   the Lyapunov function $V = \frac{1}{2} \tilde{\mathbf{y}}^\top \mathbf{\Gamma} \tilde{\mathbf{y}}
   + \gamma^{-1} D_\psi(\mathbf{a}, \hat{\mathbf{a}})$ satisfies
   $\dot{V} \le -c_{\mathrm{contr}}\, \tilde{\mathbf{y}}^\top \mathbf{\Gamma} \tilde{\mathbf{y}}$
   under uniform input-dependent output contraction, yielding
   $\tilde{\mathbf{y}} \in \mathcal{L}_2 \cap \mathcal{L}_\infty$, bounded $\hat{\mathbf{a}}$, and
   $\tilde{\mathbf{y}}(t) \to 0$. As shown by `adaptive_observer_unobservable_counterexample`,
   full-state convergence $\hat{\mathbf{x}}(t) \to \mathbf{x}(t)$ requires an additional
   observability hypothesis (acknowledged in Appendix F.6 of the paper).
3. **Regularized dynamics prediction for recurrent neural networks (Proposition 4.5, Section 4.5)**:
   for $\tau \dot{\mathbf{x}} = -\mathbf{x} + \boldsymbol{\sigma}(\mathbf{\Theta} \mathbf{x})$ with
   coordinatewise $L_i$-Lipschitz monotone nondecreasing activations $\sigma_i$ (covering unbounded
   activations such as ReLU and softplus without assuming boundedness of $\mathbf{x}$ or
   $\boldsymbol{\sigma}$), predictor
   $\tau \dot{\hat{\mathbf{x}}} = -\hat{\mathbf{x}} +
   \boldsymbol{\sigma}(\widehat{\mathbf{\Theta}} \mathbf{x}) + k(\mathbf{x} - \hat{\mathbf{x}})$,
   and matrix mirror-descent law
   $\frac{d}{dt}\nabla\psi(\widehat{\mathbf{\Theta}}) =
   -\gamma \bigl(\boldsymbol{\sigma}(\widehat{\mathbf{\Theta}} \mathbf{x}) -
   \boldsymbol{\sigma}(\mathbf{\Theta} \mathbf{x})\bigr) \mathbf{x}^\top$, the Lyapunov function
   $V = \gamma^{-1} D_\psi(\mathbf{\Theta}, \widehat{\mathbf{\Theta}})$ satisfies
   $\dot{V} \le -\sum_i \frac{1}{L_i} \bigl(\sigma_i((\widehat{\mathbf{\Theta}}\mathbf{x})_i) -
   \sigma_i((\mathbf{\Theta}\mathbf{x})_i)\bigr)^2 \le 0$. By $\mathcal{L}_2$-input low-pass filter
   stability (`firstOrderFilter_tendsto_zero_of_L2`), each activation error lies in $\mathcal{L}_2$
   and the prediction error $\mathbf{e} = \hat{\mathbf{x}} - \mathbf{x}$ satisfies
   $e_i \in \mathcal{L}_2 \cap \mathcal{L}_\infty$ and $\mathbf{e}(t) \to 0$.

Hamiltonian predictors and Lagrangian adaptive controllers from Sections 4.2, 4.3, and Appendix G
live in `HamiltonianPrediction.lean` and `LagrangianControl.lean`.

All declarations live in `namespace Papers.arxiv_1912_13154`.

## Main declarations

- `adaptive_dynamics_prediction_lyapunov`,
  `adaptive_dynamics_prediction_convergence`: regularized adaptive dynamics
  predictor (Proposition 4.1, Section 4.1).
- `adaptive_observer_lyapunov`,
  `adaptive_observer_convergence`,
  `adaptive_observer_unobservable_counterexample`: regularized adaptive observer
  (Proposition 4.4, Section 4.4).
- `rnn_predictor_lyapunov_decay`,
  `rnn_predictor_convergence`: regularized recurrent neural network dynamics
  predictor (Proposition 4.5, Section 4.5).

## Source correspondence

All references are to `arXiv:1912.13154v7`:
- Section 4.1, Proposition 4.1 & Appendix F.3:
  `adaptive_dynamics_prediction_lyapunov`, `adaptive_dynamics_prediction_convergence`.
- Section 4.4, Proposition 4.4 & Appendix F.6: `adaptive_observer_lyapunov`,
  `adaptive_observer_convergence`, `adaptive_observer_unobservable_counterexample`.
- Section 4.5, Proposition 4.5 & Appendix F.7: `rnn_predictor_lyapunov_decay`,
  `rnn_predictor_convergence`.

## Formalization notes

- **Proposition 4.4**: The proposition statement asserts $\hat{\mathbf{x}}(t) \to \mathbf{x}(t)$
  without an observability hypothesis, whereas Appendix F.6 proves output convergence
  $\hat{\mathbf{y}}(t) \to \mathbf{y}(t)$ and explicitly notes that full-state convergence requires
  suitable observability assumptions. `adaptive_observer_convergence` establishes output convergence
  and `adaptive_observer_unobservable_counterexample` shows that unobservable kernel modes need not
  converge when $m < n$.
- **Proposition 4.5**: The proposition body omits an explicit convergence statement and Appendix F.7
  drops the $\tau > 0$ factor on $\dot{\tilde{\mathbf{x}}}$; `rnn_predictor_convergence` formalizes
  the intended conclusion $\hat{\mathbf{x}}(t) \to \mathbf{x}(t)$ with explicit $\tau > 0$ and
  $k + 1 > 0$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_1912_13154

/-! ### 1. Regularized Adaptive Dynamics Prediction -/

section DynamicsPrediction

variable {n p : ℕ}

private lemma continuous_symm_mulVec {α : Type*} [TopologicalSpace α] {m q : ℕ}
    {A : α → Matrix (Fin m) (Fin q) ℝ} {v : α → EuclideanSpace ℝ (Fin q)}
    (hA : Continuous A) (hv : Continuous v) :
    Continuous (fun z ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm ((A z).mulVec (v z).ofLp)) := by
  refine (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  change Continuous (fun z ↦ ∑ j : Fin q, A z i j * v z j)
  rw [← continuousOn_univ]
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  have hAij : Continuous (fun z ↦ A z i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  have hvj : Continuous (fun z ↦ v z j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hv
  exact (hAij.mul hvj).continuousOn

private lemma exists_prediction_error_deriv_bound
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Y : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    {x x_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {R_x R_a : ℝ}
    (hf_cont : Continuous f)
    (hg_cont : Continuous (fun uv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      g uv.1 uv.2))
    (hY_cont : Continuous Y)
    (hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x)
    (hx_hat_mem : ∀ t ≥ (0 : ℝ), x_hat t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x)
    (ha_mem : ∀ t ≥ (0 : ℝ),
      a_hat t - a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R_a) :
    ∃ M ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ‖(f (x_hat t) - f (x t) + g (x_hat t) (x t)) +
        (EuclideanSpace.equiv (Fin n) ℝ).symm ((Y (x_hat t)).mulVec (a_hat t - a).ofLp)‖ ≤ M := by
  have hKx : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x) :=
    isCompact_closedBall 0 R_x
  have hKa : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R_a) :=
    isCompact_closedBall 0 R_a
  obtain ⟨M_f, hM_f⟩ := hKx.exists_bound_of_continuousOn hf_cont.continuousOn
  obtain ⟨M_g, hM_g⟩ := (hKx.prod hKx).exists_bound_of_continuousOn hg_cont.continuousOn
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) :=
    fun zw ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm ((Y zw.1).mulVec zw.2.ofLp)
  have hΦ_cont : Continuous Φ :=
    continuous_symm_mulVec (hY_cont.comp continuous_fst) continuous_snd
  obtain ⟨M_Y, hM_Y⟩ := (hKx.prod hKa).exists_bound_of_continuousOn hΦ_cont.continuousOn
  set M : ℝ := 2 * max M_f 0 + max M_g 0 + max M_Y 0
  refine ⟨M, by positivity, fun t ht ↦ ?_⟩
  have h1 : ‖f (x_hat t)‖ ≤ max M_f 0 :=
    (hM_f (x_hat t) (hx_hat_mem t ht)).trans (le_max_left _ _)
  have h2 : ‖f (x t)‖ ≤ max M_f 0 :=
    (hM_f (x t) (hx_mem t ht)).trans (le_max_left _ _)
  have h3 : ‖g (x_hat t) (x t)‖ ≤ max M_g 0 :=
    (hM_g (x_hat t, x t) ⟨hx_hat_mem t ht, hx_mem t ht⟩).trans (le_max_left _ _)
  have h4 : ‖Φ (x_hat t, a_hat t - a)‖ ≤ max M_Y 0 :=
    (hM_Y (x_hat t, a_hat t - a) ⟨hx_hat_mem t ht, ha_mem t ht⟩).trans (le_max_left _ _)
  calc ‖(f (x_hat t) - f (x t) + g (x_hat t) (x t)) + Φ (x_hat t, a_hat t - a)‖
      ≤ ‖f (x_hat t) - f (x t) + g (x_hat t) (x t)‖ + ‖Φ (x_hat t, a_hat t - a)‖ :=
        norm_add_le _ _
    _ ≤ (‖f (x_hat t) - f (x t)‖ + ‖g (x_hat t) (x t)‖) + ‖Φ (x_hat t, a_hat t - a)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((‖f (x_hat t)‖ + ‖f (x t)‖) + ‖g (x_hat t) (x t)‖) + ‖Φ (x_hat t, a_hat t - a)‖ :=
        add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    _ ≤ M := by dsimp [M]; linarith

/-- **Lyapunov derivative for regularized adaptive dynamics prediction (Proposition 4.1,
label: `prop:dyn_predict_gen`)**: for error dynamics
`e' = (f(x_hat) - f(x) + g(x_hat, x)) + Y(x_hat)(a_hat - a)` with general two-argument feedback
`g(x_hat, x)` and mirror-descent law `d/dt ∇ψ(a_hat) = -γ Y(x_hat)ᵀ Γ e` with symmetric `Γ`, the
Lyapunov function `V = (1/2) eᵀ Γ e + (1/γ) D_ψ(a, a_hat)` has exact derivative
`V' = ⟪e, Γ (f(x_hat) - f(x) + g(x_hat, x))⟫`. -/
theorem adaptive_dynamics_prediction_lyapunov
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Y : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    {Γ : Matrix (Fin n) (Fin n) ℝ}
    {x x_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {γ t : ℝ}
    (hγ : 0 < γ) (hΓ_sym : Γᵀ = Γ)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (a_hat τ))
    (he_deriv : HasDerivAt (fun τ ↦ x_hat τ - x τ)
      ((f (x_hat t) - f (x t) + g (x_hat t) (x t)) +
        (EuclideanSpace.equiv (Fin n) ℝ).symm ((Y (x_hat t)).mulVec (a_hat t - a).ofLp)) t)
    (ha_deriv : HasDerivAt a_hat (a_hat' t) t)
    (hlaw : HasDerivAt (fun r ↦ gradient ψ (a_hat r))
      ((-γ) • (EuclideanSpace.equiv (Fin p) ℝ).symm
        ((Y (x_hat t))ᵀ.mulVec (Γ.mulVec (x_hat t - x t).ofLp))) t) :
    HasDerivAt
      (fun τ ↦ (1 / 2 : ℝ) * quadForm Γ (x_hat τ - x τ) +
        (1 / γ) * bregmanDivergence ψ a (a_hat τ))
      ⟪x_hat t - x t, (EuclideanSpace.equiv (Fin n) ℝ).symm
        (Γ.mulVec (f (x_hat t) - f (x t) + g (x_hat t) (x t)).ofLp)⟫ t := by
  have h1 := hasDerivAt_half_quadForm hΓ_sym he_deriv
  have h2 := (hasDerivAt_bregmanDivergence_right (a := a) hψ_diff ha_deriv hlaw).const_mul (1 / γ)
  refine (h1.fun_add h2).congr_deriv ?_
  set e := x_hat t - x t
  set d := f (x_hat t) - f (x t) + g (x_hat t) (x t)
  set w := (EuclideanSpace.equiv (Fin n) ℝ).symm ((Y (x_hat t)).mulVec (a_hat t - a).ofLp)
  have hlin : (EuclideanSpace.equiv (Fin n) ℝ).symm (Γ.mulVec (d + w).ofLp) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (Γ.mulVec d.ofLp) +
      (EuclideanSpace.equiv (Fin n) ℝ).symm (Γ.mulVec w.ofLp) := by
    ext i
    change (Γ *ᵥ (d.ofLp + w.ofLp)) i = (Γ *ᵥ d.ofLp) i + (Γ *ᵥ w.ofLp) i
    rw [Matrix.mulVec_add, Pi.add_apply]
  have hadj : ⟪e, (EuclideanSpace.equiv (Fin n) ℝ).symm (Γ.mulVec w.ofLp)⟫ =
      ⟪a_hat t - a, (EuclideanSpace.equiv (Fin p) ℝ).symm
        ((Y (x_hat t))ᵀ.mulVec (Γ.mulVec e.ofLp))⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hL : ∀ i, ((EuclideanSpace.equiv (Fin n) ℝ).symm (Γ.mulVec w.ofLp)).ofLp i * e.ofLp i =
        ∑ j : Fin n, ∑ k : Fin p, e.ofLp i * Γ i j * Y (x_hat t) j k * (a_hat t - a).ofLp k := by
      intro i
      change (Γ *ᵥ (Y (x_hat t) *ᵥ (a_hat t - a).ofLp)) i * e.ofLp i = _
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hR : ∀ k, ((EuclideanSpace.equiv (Fin p) ℝ).symm
        ((Y (x_hat t))ᵀ.mulVec (Γ.mulVec e.ofLp))).ofLp k * (a_hat t - a).ofLp k =
        ∑ j : Fin n, ∑ i : Fin n, e.ofLp i * Γ i j * Y (x_hat t) j k * (a_hat t - a).ofLp k := by
      intro k
      change ((Y (x_hat t))ᵀ *ᵥ (Γ *ᵥ e.ofLp)) k * (a_hat t - a).ofLp k = _
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hji : Γ j i = Γ i j := by
        have := congrFun (congrFun hΓ_sym i) j
        simpa [Matrix.transpose_apply] using this
      rw [hji]; ring
    simp_rw [hL, hR]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.sum_comm
  rw [hlin, inner_add_right, inner_smul_right, hadj]
  field_simp [hγ.ne']
  ring

/-- **Convergence of regularized adaptive dynamics prediction (Proposition 4.1,
label: `prop:dyn_predict_gen`)**: for general two-argument feedback `g : ℝ^n → ℝ^n → ℝ^n`
vanishing on the diagonal (`∀ u, g u u = 0`), under uniform input-dependent metric contraction
`⟪v - w, Γ ((f v + g v u) - (f w + g w u))⟫ ≤ -c_contr * quadForm Γ (v - w)` (`c_contr > 0`)
with positive-definite `Γ`, continuous `f`, `g`, and `Y`, continuous bounded plant state `x` on
`[0, ∞)`, and convex potential `ψ` whose Bregman divergence `v ↦ D_ψ(a, v)` is radially unbounded,
the prediction error `e = x_hat - x` and parameter estimate `a_hat` are uniformly bounded on
`[0, ∞)`, `e ∈ L²([0, ∞))`, and `e(t) → 0` as `t → ∞`. -/
theorem adaptive_dynamics_prediction_convergence
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Y : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ}
    {Γ : Matrix (Fin n) (Fin n) ℝ}
    {x x_hat : ℝ → EuclideanSpace ℝ (Fin n)}
    {a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {γ c_contr B_x : ℝ}
    (hγ : 0 < γ) (hc : 0 < c_contr)
    (hΓ_pd : Γ.PosDef)
    (hf_cont : Continuous f)
    (hg_cont : Continuous (fun uv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      g uv.1 uv.2))
    (hg_diag : ∀ u, g u u = 0)
    (hY_cont : Continuous Y)
    (hx_cont : ContinuousOn x (Ici (0 : ℝ)))
    (hx_bd : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x)
    (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_coerc : Tendsto (fun v ↦ bregmanDivergence ψ a v)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin p))) atTop)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (a_hat τ))
    (hcontr : ∀ u v w : EuclideanSpace ℝ (Fin n),
      ⟪v - w, (EuclideanSpace.equiv (Fin n) ℝ).symm
        (Γ.mulVec ((f v + g v u) - (f w + g w u)).ofLp)⟫ ≤
        -c_contr * quadForm Γ (v - w))
    (he_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ x_hat τ - x τ)
      ((f (x_hat t) - f (x t) + g (x_hat t) (x t)) +
        (EuclideanSpace.equiv (Fin n) ℝ).symm ((Y (x_hat t)).mulVec (a_hat t - a).ofLp)) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' t) t)
    (hlaw : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (a_hat r))
      ((-γ) • (EuclideanSpace.equiv (Fin p) ℝ).symm
        ((Y (x_hat t))ᵀ.mulVec (Γ.mulVec (x_hat t - x t).ofLp))) t) :
    (∃ B_e ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x_hat t - x t‖ ≤ B_e) ∧
    (∃ B_a ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ B_a) ∧
    IntegrableOn (fun t ↦ ‖x_hat t - x t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto (fun t ↦ x_hat t - x t) atTop (𝓝 0) := by
  have hΓ_sym : Γᵀ = Γ := by simpa [Matrix.IsHermitian] using hΓ_pd.isHermitian
  obtain ⟨cΓ, hcΓ_pos, hcΓ⟩ := exists_pos_mul_norm_sq_le_quadForm hΓ_pd
  set V : ℝ → ℝ := fun τ ↦
    (1 / 2 : ℝ) * quadForm Γ (x_hat τ - x τ) + (1 / γ) * bregmanDivergence ψ a (a_hat τ)
  set V' : ℝ → ℝ := fun t ↦
    ⟪x_hat t - x t, (EuclideanSpace.equiv (Fin n) ℝ).symm
      (Γ.mulVec (f (x_hat t) - f (x t) + g (x_hat t) (x t)).ofLp)⟫
  set d_diss : ℝ → ℝ := fun t ↦ c_contr * cΓ * ‖x_hat t - x t‖ ^ 2
  have hD_nonneg : ∀ τ, 0 ≤ bregmanDivergence ψ a (a_hat τ) := fun τ ↦ by
    simpa using bregmanDivergence_ge_strongConvex (l := 0)
      (by simpa [strongConvexOn_zero] using hψ_conv) (hψ_diff τ) a
  have hV_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦
    add_nonneg (mul_nonneg (by norm_num) (quadForm_nonneg hΓ_pd.posSemidef _))
      (mul_nonneg (by positivity) (hD_nonneg t))
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦
    adaptive_dynamics_prediction_lyapunov hγ hΓ_sym hψ_diff (he_deriv t ht) (ha_deriv t ht)
      (hlaw t ht)
  have he_cont : ContinuousOn (fun τ ↦ x_hat τ - x τ) (Ici (0 : ℝ)) := fun t ht ↦
    (he_deriv t ht).continuousAt.continuousWithinAt
  have hx_hat_cont : ContinuousOn x_hat (Ici (0 : ℝ)) :=
    (he_cont.add hx_cont).congr fun τ _ ↦ (sub_add_cancel (x_hat τ) (x τ)).symm
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) := by
    have hfg_diff_cont :
        ContinuousOn (fun t ↦ f (x_hat t) - f (x t) + g (x_hat t) (x t)) (Ici (0 : ℝ)) :=
      ((hf_cont.comp_continuousOn hx_hat_cont).sub (hf_cont.comp_continuousOn hx_cont)).add
        (hg_cont.comp_continuousOn (hx_hat_cont.prodMk hx_cont))
    have hΓ_lin : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦
        (EuclideanSpace.equiv (Fin n) ℝ).symm (Γ.mulVec v.ofLp)) :=
      continuous_symm_mulVec continuous_const continuous_id
    exact continuous_inner.comp_continuousOn (he_cont.prodMk (hΓ_lin.comp_continuousOn
      hfg_diff_cont))
  have hd_cont : ContinuousOn d_diss (Ici (0 : ℝ)) :=
    continuousOn_const.mul ((he_cont.norm).pow 2)
  have hdec : ∀ t ≥ (0 : ℝ), V' t ≤ -d_diss t := fun t _ ↦ by
    have h1 := hcontr (x t) (x_hat t) (x t)
    have hdiag : (f (x_hat t) + g (x_hat t) (x t)) - (f (x t) + g (x t) (x t)) =
        f (x_hat t) - f (x t) + g (x_hat t) (x t) := by
      rw [hg_diag (x t), add_zero]; abel
    rw [hdiag] at h1
    have h2 := mul_le_mul_of_nonneg_left (hcΓ (x_hat t - x t)) hc.le
    change ⟪x_hat t - x t, (EuclideanSpace.equiv (Fin n) ℝ).symm
      (Γ.mulVec (f (x_hat t) - f (x t) + g (x_hat t) (x t)).ofLp)⟫ ≤
      -(c_contr * cΓ * ‖x_hat t - x t‖ ^ 2)
    linarith
  obtain ⟨hV_le, hg_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nonneg hV_deriv
    hV'_cont hd_cont (fun t _ ↦ by dsimp [d_diss]; positivity) hdec
  have hnorm_sq_int : IntegrableOn (fun t ↦ ‖x_hat t - x t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (mul_pos hc hcΓ_pos) (he_cont.norm.pow 2)
      (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ le_rfl) hg_int
  set B_e : ℝ := Real.sqrt (2 * V 0 / cΓ)
  have hBe_nonneg : 0 ≤ B_e := Real.sqrt_nonneg _
  have he_bd : ∀ t ≥ (0 : ℝ), ‖x_hat t - x t‖ ≤ B_e := fun t ht ↦ by
    have h1 : (1 / 2 : ℝ) * (cΓ * ‖x_hat t - x t‖ ^ 2) ≤ V t := by
      have hq := hcΓ (x_hat t - x t)
      have hd : 0 ≤ (1 / γ) * bregmanDivergence ψ a (a_hat t) :=
        mul_nonneg (by positivity) (hD_nonneg t)
      dsimp [V]; linarith
    have h2 : ‖x_hat t - x t‖ ^ 2 ≤ 2 * V 0 / cΓ :=
      (le_div_iff₀ hcΓ_pos).mpr (by linarith [hV_le t ht])
    rw [← Real.sqrt_sq (norm_nonneg (x_hat t - x t))]
    exact Real.sqrt_le_sqrt h2
  obtain ⟨B_a, hBa_nonneg, hBa_spec⟩ :=
    exists_norm_le_of_tendsto_bregmanDivergence_cobounded hψ_coerc (γ * V 0)
  have ha_bounds : ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ B_a ∧ ‖a_hat t - a‖ ≤ B_a + ‖a‖ := fun t ht ↦ by
    refine hBa_spec (a_hat t) ?_
    have hq : 0 ≤ (1 / 2 : ℝ) * quadForm Γ (x_hat t - x t) :=
      mul_nonneg (by norm_num) (quadForm_nonneg hΓ_pd.posSemidef _)
    have hdiv : (1 / γ) * bregmanDivergence ψ a (a_hat t) ≤ V 0 :=
      (le_add_of_nonneg_left hq).trans (hV_le t ht)
    have hmul := mul_le_mul_of_nonneg_left hdiv hγ.le
    field_simp [hγ.ne'] at hmul
    linarith
  have hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
      (B_e + B_x) := fun t ht ↦ by
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith [hx_bd t ht]
  have hx_hat_mem : ∀ t ≥ (0 : ℝ), x_hat t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
      (B_e + B_x) := fun t ht ↦ by
    simp only [Metric.mem_closedBall, dist_zero_right]
    calc ‖x_hat t‖ = ‖(x_hat t - x t) + x t‖ := by rw [sub_add_cancel]
      _ ≤ ‖x_hat t - x t‖ + ‖x t‖ := norm_add_le _ _
      _ ≤ B_e + B_x := add_le_add (he_bd t ht) (hx_bd t ht)
  have ha_mem : ∀ t ≥ (0 : ℝ), a_hat t - a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p))
      (B_a + ‖a‖) := fun t ht ↦ by
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (ha_bounds t ht).2
  obtain ⟨M, hM_nn, he'_bd⟩ :=
    exists_prediction_error_deriv_bound hf_cont hg_cont hY_cont hx_mem hx_hat_mem ha_mem
  exact ⟨⟨B_e, hBe_nonneg, he_bd⟩, ⟨B_a, hBa_nonneg, fun t ht ↦ (ha_bounds t ht).1⟩,
    hnorm_sq_int, barbalat_sq_tendsto_zero hBe_nonneg hM_nn hnorm_sq_int he_deriv he_bd he'_bd⟩

end DynamicsPrediction

/-! ### 2. Regularized Adaptive Observer Design -/

section AdaptiveObserver

variable {m n p : ℕ}

/-- **Lyapunov derivative for regularized adaptive observer design (Proposition 4.4,
label: `prop:adaptive_observer`)**: with linear output `y = C x`, `y_hat = C x_hat`,
`y_tilde = y_hat - y`, general two-argument feedback `g_fb(y_hat, y)`, error dynamics
`y_tilde' = C (Y(y_hat) (a_hat - a) + (Y(y_hat) - Y(y)) a + g_fb(y_hat, y))`, and
adaptation law `d/dt ∇ψ(a_hat) = -γ Y(y_hat)ᵀ Cᵀ Γ y_tilde`, the Lyapunov function
`V = (1/2) y_tildeᵀ Γ y_tilde + (1/γ) D_ψ(a, a_hat)` has exact derivative
`V' = ⟪y_tilde, Γ C ((Y(y_hat) a - Y(y) a) + g_fb(y_hat, y))⟫`. -/
theorem adaptive_observer_lyapunov
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ}
    {Y : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin p) ℝ}
    {g_fb : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {Γ : Matrix (Fin m) (Fin m) ℝ}
    {y y_hat : ℝ → EuclideanSpace ℝ (Fin m)}
    {a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {γ t : ℝ}
    (hγ : 0 < γ) (hΓ_sym : Γᵀ = Γ)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (a_hat τ))
    (hy_deriv : HasDerivAt (fun τ ↦ y_hat τ - y τ)
      ((EuclideanSpace.equiv (Fin m) ℝ).symm
        (C.mulVec ((Y (y_hat t)).mulVec (a_hat t - a).ofLp +
          ((Y (y_hat t)).mulVec a.ofLp - (Y (y t)).mulVec a.ofLp) +
          (g_fb (y_hat t) (y t)).ofLp))) t)
    (ha_deriv : HasDerivAt a_hat (a_hat' t) t)
    (hlaw : HasDerivAt (fun r ↦ gradient ψ (a_hat r))
      ((-γ) • (EuclideanSpace.equiv (Fin p) ℝ).symm
        ((Y (y_hat t))ᵀ.mulVec (Cᵀ.mulVec (Γ.mulVec (y_hat t - y t).ofLp)))) t) :
    HasDerivAt
      (fun τ ↦ (1 / 2 : ℝ) * quadForm Γ (y_hat τ - y τ) +
        (1 / γ) * bregmanDivergence ψ a (a_hat τ))
      ⟪y_hat t - y t, (EuclideanSpace.equiv (Fin m) ℝ).symm
        (Γ.mulVec (C.mulVec (((Y (y_hat t)).mulVec a.ofLp - (Y (y t)).mulVec a.ofLp) +
          (g_fb (y_hat t) (y t)).ofLp)))⟫ t := by
  let f_out : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun z ↦
    (EuclideanSpace.equiv (Fin m) ℝ).symm (C.mulVec ((Y z).mulVec a.ofLp))
  let g_out : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun z u ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (C.mulVec (g_fb z u).ofLp)
  let Y_out : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin p) ℝ := fun z ↦ C * Y z
  have hrew : (EuclideanSpace.equiv (Fin m) ℝ).symm
      (C.mulVec ((Y (y_hat t)).mulVec (a_hat t - a).ofLp +
        ((Y (y_hat t)).mulVec a.ofLp - (Y (y t)).mulVec a.ofLp) +
        (g_fb (y_hat t) (y t)).ofLp)) =
      (f_out (y_hat t) - f_out (y t) + g_out (y_hat t) (y t)) +
      (EuclideanSpace.equiv (Fin m) ℝ).symm ((Y_out (y_hat t)).mulVec (a_hat t - a).ofLp) := by
    ext i
    simp only [f_out, g_out, Y_out, PiLp.add_apply, PiLp.sub_apply]
    change (C *ᵥ ((Y (y_hat t) *ᵥ (a_hat t - a).ofLp) +
        (Y (y_hat t) *ᵥ a.ofLp - Y (y t) *ᵥ a.ofLp) +
        (g_fb (y_hat t) (y t)).ofLp)) i =
      (C *ᵥ (Y (y_hat t) *ᵥ a.ofLp)) i - (C *ᵥ (Y (y t) *ᵥ a.ofLp)) i +
        (C *ᵥ (g_fb (y_hat t) (y t)).ofLp) i +
        ((C * Y (y_hat t)) *ᵥ (a_hat t - a).ofLp) i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hlaw' : HasDerivAt (fun r ↦ gradient ψ (a_hat r))
      ((-γ) • (EuclideanSpace.equiv (Fin p) ℝ).symm
        ((Y_out (y_hat t))ᵀ.mulVec (Γ.mulVec (y_hat t - y t).ofLp))) t := by
    refine hlaw.congr_deriv ?_
    simp only [Y_out, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hrew] at hy_deriv
  have hmain := adaptive_dynamics_prediction_lyapunov (f := f_out) (g := g_out) (Y := Y_out)
    hγ hΓ_sym hψ_diff hy_deriv ha_deriv hlaw'
  refine hmain.congr_deriv ?_
  congr 2
  ext i
  simp only [f_out, g_out]
  have hvec : (C *ᵥ (Y (y_hat t) *ᵥ a.ofLp)) - (C *ᵥ (Y (y t) *ᵥ a.ofLp)) +
        (C *ᵥ (g_fb (y_hat t) (y t)).ofLp) =
      C *ᵥ ((Y (y_hat t) *ᵥ a.ofLp - Y (y t) *ᵥ a.ofLp) + (g_fb (y_hat t) (y t)).ofLp) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_sub]
  change (Γ *ᵥ ((C *ᵥ (Y (y_hat t) *ᵥ a.ofLp)) - (C *ᵥ (Y (y t) *ᵥ a.ofLp)) +
      (C *ᵥ (g_fb (y_hat t) (y t)).ofLp))) i =
    (Γ *ᵥ (C *ᵥ ((Y (y_hat t) *ᵥ a.ofLp - Y (y t) *ᵥ a.ofLp) +
      (g_fb (y_hat t) (y t)).ofLp))) i
  rw [hvec]

/-- **Convergence of regularized adaptive observer design (Proposition 4.4,
label: `prop:adaptive_observer`)**:
for general two-argument feedback `g_fb : ℝ^m → ℝ^m → ℝ^n` vanishing on the diagonal
(`∀ u, g_fb u u = 0`), under uniform input-dependent output-space metric contraction
`⟪v - w, Γ C (((Y v) a + g_fb v u) - ((Y w) a + g_fb w u))⟫ ≤ -c_contr * quadForm Γ (v - w)`
(`c_contr > 0`) with positive-definite `Γ`, continuous `Y` and `g_fb`, continuous bounded plant
output `y` on `[0, ∞)`, and convex potential `ψ` whose Bregman divergence `v ↦ D_ψ(a, v)` is
radially unbounded, the output estimation error `y_tilde = y_hat - y` and parameter estimate
`a_hat` are uniformly bounded on `[0, ∞)`, `y_tilde ∈ L²([0, ∞))`, and `y_hat(t) - y(t) → 0` as
`t → ∞`. -/
theorem adaptive_observer_convergence
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ}
    {Y : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin p) ℝ}
    {g_fb : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {Γ : Matrix (Fin m) (Fin m) ℝ}
    {y y_hat : ℝ → EuclideanSpace ℝ (Fin m)}
    {a_hat a_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {γ c_contr B_y : ℝ}
    (hγ : 0 < γ) (hc : 0 < c_contr)
    (hΓ_pd : Γ.PosDef)
    (hY_cont : Continuous Y)
    (hg_cont : Continuous (fun uv : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      g_fb uv.1 uv.2))
    (hg_diag : ∀ u, g_fb u u = 0)
    (hy_cont : ContinuousOn y (Ici (0 : ℝ)))
    (hy_bd : ∀ t ≥ (0 : ℝ), ‖y t‖ ≤ B_y)
    (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_coerc : Tendsto (fun v ↦ bregmanDivergence ψ a v)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin p))) atTop)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (a_hat τ))
    (hcontr : ∀ u v w : EuclideanSpace ℝ (Fin m),
      ⟪v - w, (EuclideanSpace.equiv (Fin m) ℝ).symm
        (Γ.mulVec (C.mulVec (((Y v).mulVec a.ofLp + (g_fb v u).ofLp) -
          ((Y w).mulVec a.ofLp + (g_fb w u).ofLp))))⟫ ≤ -c_contr * quadForm Γ (v - w))
    (hy_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ y_hat τ - y τ)
      ((EuclideanSpace.equiv (Fin m) ℝ).symm
        (C.mulVec ((Y (y_hat t)).mulVec (a_hat t - a).ofLp +
          ((Y (y_hat t)).mulVec a.ofLp - (Y (y t)).mulVec a.ofLp) +
          (g_fb (y_hat t) (y t)).ofLp))) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' t) t)
    (hlaw : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (a_hat r))
      ((-γ) • (EuclideanSpace.equiv (Fin p) ℝ).symm
        ((Y (y_hat t))ᵀ.mulVec (Cᵀ.mulVec (Γ.mulVec (y_hat t - y t).ofLp)))) t) :
    (∃ B_e ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖y_hat t - y t‖ ≤ B_e) ∧
    (∃ B_a ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ B_a) ∧
    IntegrableOn (fun t ↦ ‖y_hat t - y t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto (fun t ↦ y_hat t - y t) atTop (𝓝 0) := by
  let f_out : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun z ↦
    (EuclideanSpace.equiv (Fin m) ℝ).symm (C.mulVec ((Y z).mulVec a.ofLp))
  let g_out : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun z u ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (C.mulVec (g_fb z u).ofLp)
  let Y_out : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin p) ℝ := fun z ↦ C * Y z
  have hf_out_cont : Continuous f_out :=
    continuous_symm_mulVec continuous_const (continuous_symm_mulVec hY_cont continuous_const)
  have hg_out_cont :
      Continuous (fun uv : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        g_out uv.1 uv.2) :=
    continuous_symm_mulVec continuous_const hg_cont
  have hg_out_diag : ∀ u, g_out u u = 0 := fun u ↦ by
    ext i
    simp [g_out, hg_diag u]
  have hY_out_cont : Continuous Y_out := by
    refine continuous_pi fun i ↦ continuous_pi fun k ↦ ?_
    change Continuous (fun z ↦ ∑ j : Fin n, C i j * Y z j k)
    rw [← continuousOn_univ]
    refine continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuous_const.mul ((continuous_apply k).comp
        ((continuous_apply j).comp hY_cont))).continuousOn
  have hfg_diff : ∀ u v w : EuclideanSpace ℝ (Fin m),
      ((f_out v + g_out v u) - (f_out w + g_out w u)).ofLp =
        C.mulVec (((Y v).mulVec a.ofLp + (g_fb v u).ofLp) -
          ((Y w).mulVec a.ofLp + (g_fb w u).ofLp)) := by
    intro u v w
    ext j
    change ((C *ᵥ (Y v *ᵥ a.ofLp)) j + (C *ᵥ (g_fb v u).ofLp) j) -
        ((C *ᵥ (Y w *ᵥ a.ofLp)) j + (C *ᵥ (g_fb w u).ofLp) j) =
      (C *ᵥ ((Y v *ᵥ a.ofLp + (g_fb v u).ofLp) - (Y w *ᵥ a.ofLp + (g_fb w u).ofLp))) j
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_add]
    simp only [Pi.add_apply, Pi.sub_apply]
  have hrhs : ∀ t : ℝ,
      (EuclideanSpace.equiv (Fin m) ℝ).symm
        (C.mulVec ((Y (y_hat t)).mulVec (a_hat t - a).ofLp +
          ((Y (y_hat t)).mulVec a.ofLp - (Y (y t)).mulVec a.ofLp) +
          (g_fb (y_hat t) (y t)).ofLp)) =
      (f_out (y_hat t) - f_out (y t) + g_out (y_hat t) (y t)) +
        (EuclideanSpace.equiv (Fin m) ℝ).symm
          ((Y_out (y_hat t)).mulVec (a_hat t - a).ofLp) := fun t ↦ by
    ext i
    simp only [f_out, g_out, Y_out, PiLp.add_apply, PiLp.sub_apply]
    change (C *ᵥ ((Y (y_hat t) *ᵥ (a_hat t - a).ofLp) +
        (Y (y_hat t) *ᵥ a.ofLp - Y (y t) *ᵥ a.ofLp) + (g_fb (y_hat t) (y t)).ofLp)) i =
      (C *ᵥ (Y (y_hat t) *ᵥ a.ofLp)) i - (C *ᵥ (Y (y t) *ᵥ a.ofLp)) i +
        (C *ᵥ (g_fb (y_hat t) (y t)).ofLp) i +
        ((C * Y (y_hat t)) *ᵥ (a_hat t - a).ofLp) i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  refine adaptive_dynamics_prediction_convergence (f := f_out) (g := g_out) (Y := Y_out) (a := a)
    hγ hc hΓ_pd hf_out_cont hg_out_cont hg_out_diag hY_out_cont hy_cont hy_bd hψ_conv hψ_coerc
    hψ_diff (fun u v w ↦ ?_) (fun t ht ↦ ?_) ha_deriv (fun t ht ↦ ?_)
  · rw [hfg_diff u v w]; exact hcontr u v w
  · rw [← hrhs t]; exact hy_deriv t ht
  · refine (hlaw t ht).congr_deriv ?_
    simp only [Y_out, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Necessity of observability for full-state convergence in Proposition 4.4
(label: `prop:adaptive_observer`)**:
with `m = 1 < n = 2`, full-row-rank readout `C = [1, 0]`, `Y ≡ 0`, contracting output feedback
`g_fb(y_hat, y) = -(y_hat - y) • e₀` (`g_fb(u, u) = 0`, output contraction rate `c_contr = 1` in
`Γ = I`), plant state `x(t) = (0, 0)`, and observer state `x_hat(t) = (0, 1)`, all hypotheses of
Proposition 4.4 hold and `y_hat(t) = y(t) = 0`, yet `‖x_hat(t) - x(t)‖ = 1` for all `t ≥ 0` so
`x_hat(t) - x(t) ↛ 0`. -/
theorem adaptive_observer_unobservable_counterexample :
    ∃ (C : Matrix (Fin 1) (Fin 2) ℝ)
      (g_fb : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (x x_hat : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ u, g_fb u u = 0) ∧
      (∀ u v w : EuclideanSpace ℝ (Fin 1),
        ⟪v - w, (EuclideanSpace.equiv (Fin 1) ℝ).symm
          (C.mulVec ((g_fb v u).ofLp - (g_fb w u).ofLp))⟫ ≤ -(1 : ℝ) * ‖v - w‖ ^ 2) ∧
      (∀ t : ℝ, HasDerivAt x 0 t) ∧
      (∀ t : ℝ, HasDerivAt x_hat
        (g_fb ((EuclideanSpace.equiv (Fin 1) ℝ).symm (C.mulVec (x_hat t).ofLp))
          ((EuclideanSpace.equiv (Fin 1) ℝ).symm (C.mulVec (x t).ofLp))) t) ∧
      (∀ t : ℝ, C.mulVec (x_hat t).ofLp = C.mulVec (x t).ofLp) ∧
      ¬ Tendsto (fun t ↦ x_hat t - x t) atTop (𝓝 0) := by
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let g_fb : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun y_hat y ↦ (-(y_hat 0 - y 0)) • e₀
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let x_hat : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₁
  refine ⟨C, g_fb, x, x_hat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    simp [g_fb]
  · intro u v w
    have hnorm : ‖v - w‖ ^ 2 = (v 0 - w 0) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]
      simp [sq]
    rw [hnorm, PiLp.inner_apply, Fin.sum_univ_one]
    simp [C, g_fb, e₀, dotProduct, Fin.sum_univ_two, RCLike.inner_apply]
    ring_nf; linarith
  · intro t; exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  · intro t
    have h0 : g_fb ((EuclideanSpace.equiv (Fin 1) ℝ).symm (C.mulVec (x_hat t).ofLp))
        ((EuclideanSpace.equiv (Fin 1) ℝ).symm (C.mulVec (x t).ofLp)) = 0 := by
      simp [C, g_fb, x, x_hat, e₁]
    rw [h0]
    exact hasDerivAt_const t e₁
  · intro t
    ext i
    fin_cases i
    simp [C, x, x_hat, e₁, Matrix.mulVec, dotProduct]
  · intro hlim
    have hconst : (fun t : ℝ ↦ x_hat t - x t) = fun _ ↦ e₁ := by
      ext t i; simp [x_hat, x]
    rw [hconst] at hlim
    have heq : e₁ = (0 : EuclideanSpace ℝ (Fin 2)) := tendsto_nhds_unique tendsto_const_nhds hlim
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
    simp [e₁] at h1

end AdaptiveObserver

/-! ### 3. Regularized Dynamics Prediction for Recurrent Neural Networks -/

section RecurrentNeuralNetwork

variable {n : ℕ}

private lemma continuous_of_abs_sub_le {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ u v, |φ u - φ v| ≤ L * |u - v|) : Continuous φ := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / L, div_pos hε hL, fun v huv ↦ ?_⟩
  rw [Real.dist_eq] at huv ⊢
  calc |φ v - φ u| ≤ L * |v - u| := hlip v u
    _ < L * (ε / L) := mul_lt_mul_of_pos_left huv hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- **Lyapunov decay for regularized recurrent neural network dynamics prediction (Proposition 4.5,
label: `prop:rec_net`)**:
for `n × n` weight matrices viewed in `EuclideanSpace ℝ (Fin n × Fin n)`, coordinatewise
`L_i`-Lipschitz monotone nondecreasing activations `σ_i` (`L_i > 0`), and mirror-descent weight
update `d/dt ∇ψ(Θ_hat)_{ij} = -γ (σ_i((Θ_hat x)_i) - σ_i((Θ x)_i)) x_j`, the Lyapunov function
`V(t) = (1/γ) D_ψ(Θ, Θ_hat(t))` has exact derivative
`-∑_i ((Θ_hat(t) x(t))_i - (Θ x(t))_i) * (σ_i((Θ_hat(t) x(t))_i) - σ_i((Θ x(t))_i))`, bounded
above by `-∑_i (1 / L_i) * (σ_i((Θ_hat(t) x(t))_i) - σ_i((Θ x(t))_i))^2`. -/
theorem rnn_predictor_lyapunov_decay
    {ψ : EuclideanSpace ℝ (Fin n × Fin n) → ℝ}
    {σ : Fin n → ℝ → ℝ}
    {L : Fin n → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {Θ_hat Θ_hat' : ℝ → EuclideanSpace ℝ (Fin n × Fin n)}
    {Θ : EuclideanSpace ℝ (Fin n × Fin n)} {γ t : ℝ}
    (hγ : 0 < γ) (hL : ∀ i, 0 < L i)
    (hσ_mono : ∀ i u v, u ≤ v → σ i u ≤ σ i v)
    (hσ_lip : ∀ i u v, |σ i u - σ i v| ≤ L i * |u - v|)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (Θ_hat τ))
    (hΘ_deriv : HasDerivAt Θ_hat (Θ_hat' t) t)
    (hlaw : HasDerivAt (fun r ↦ gradient ψ (Θ_hat r))
      ((EuclideanSpace.equiv (Fin n × Fin n) ℝ).symm (fun ij ↦
        -γ * (σ ij.1 (∑ k : Fin n, Θ_hat t (ij.1, k) * x t k) -
          σ ij.1 (∑ k : Fin n, Θ (ij.1, k) * x t k)) * x t ij.2)) t) :
    HasDerivAt (fun τ ↦ (1 / γ) * bregmanDivergence ψ Θ (Θ_hat τ))
      (-∑ i : Fin n, (∑ k : Fin n, (Θ_hat t (i, k) - Θ (i, k)) * x t k) *
        (σ i (∑ k : Fin n, Θ_hat t (i, k) * x t k) -
          σ i (∑ k : Fin n, Θ (i, k) * x t k))) t ∧
    -∑ i : Fin n, (∑ k : Fin n, (Θ_hat t (i, k) - Θ (i, k)) * x t k) *
        (σ i (∑ k : Fin n, Θ_hat t (i, k) * x t k) -
          σ i (∑ k : Fin n, Θ (i, k) * x t k)) ≤
      -∑ i : Fin n, (1 / L i) *
        (σ i (∑ k : Fin n, Θ_hat t (i, k) * x t k) -
          σ i (∑ k : Fin n, Θ (i, k) * x t k)) ^ 2 := by
  have hD := (hasDerivAt_bregmanDivergence_right (a := Θ) hψ_diff hΘ_deriv hlaw).const_mul (1 / γ)
  set u : Fin n → ℝ := fun i ↦ ∑ k : Fin n, Θ_hat t (i, k) * x t k
  set v : Fin n → ℝ := fun i ↦ ∑ k : Fin n, Θ (i, k) * x t k
  have hdiff_row : ∀ i : Fin n, ∑ k : Fin n, (Θ_hat t (i, k) - Θ (i, k)) * x t k = u i - v i :=
    fun i ↦ by
      dsimp [u, v]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨hD.congr_deriv ?_, ?_⟩
  · rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_row : ∑ j : Fin n,
        ((EuclideanSpace.equiv (Fin n × Fin n) ℝ).symm (fun ij ↦
          -γ * (σ ij.1 (∑ k : Fin n, Θ_hat t (ij.1, k) * x t k) -
            σ ij.1 (∑ k : Fin n, Θ (ij.1, k) * x t k)) * x t ij.2)).ofLp (i, j) *
          (Θ_hat t - Θ).ofLp (i, j) =
        -γ * (σ i (u i) - σ i (v i)) * (u i - v i) := by
      calc _ = ∑ j : Fin n,
          -γ * (σ i (u i) - σ i (v i)) * ((Θ_hat t (i, j) - Θ (i, j)) * x t j) :=
            Finset.sum_congr rfl fun j _ ↦ by
              change (-γ * (σ i (u i) - σ i (v i)) * x t j) * (Θ_hat t (i, j) - Θ (i, j)) = _
              ring
        _ = -γ * (σ i (u i) - σ i (v i)) * ∑ j : Fin n, (Θ_hat t (i, j) - Θ (i, j)) * x t j := by
            rw [← Finset.mul_sum]
        _ = -γ * (σ i (u i) - σ i (v i)) * (u i - v i) := by rw [hdiff_row i]
    rw [hsum_row, hdiff_row i]
    field_simp [hγ.ne']
    dsimp only [u, v]
    ring
  · rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hdiff_row i]
    have hsign : 0 ≤ (u i - v i) * (σ i (u i) - σ i (v i)) := by
      rcases le_total (v i) (u i) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hσ_mono i _ _ hle))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (sub_nonpos.mpr (hσ_mono i _ _ hle))
    have hsq : (σ i (u i) - σ i (v i)) ^ 2 ≤
        L i * ((u i - v i) * (σ i (u i) - σ i (v i))) := by
      have h1 := mul_le_mul_of_nonneg_right (hσ_lip i (u i) (v i))
        (abs_nonneg (σ i (u i) - σ i (v i)))
      rw [← sq, sq_abs, mul_assoc, mul_comm |u i - v i|, ← abs_mul,
        mul_comm (σ i (u i) - σ i (v i)), abs_of_nonneg hsign] at h1
      exact h1
    have hdiv : (1 / L i) * (σ i (u i) - σ i (v i)) ^ 2 ≤
        (u i - v i) * (σ i (u i) - σ i (v i)) := by
      rw [one_div, inv_mul_le_iff₀ (hL i)]
      exact hsq
    linarith

/-- **Prediction error convergence for regularized recurrent neural network predictors
(Proposition 4.5, label: `prop:rec_net`)**:
for coordinatewise `L_i`-Lipschitz monotone nondecreasing activations `σ_i` (`L_i > 0`, including
unbounded activations such as ReLU and softplus without assuming boundedness of `x` or `σ`),
continuous firing-rate trajectory `x` on `[0, ∞)`, convex potential `ψ`, mirror-descent law
`d/dt ∇ψ(Θ_hat)_{ij} = -γ (σ_i((Θ_hat x)_i) - σ_i((Θ x)_i)) x_j`, and per-coordinate prediction
error dynamics `τ_rel e_i' = -(k + 1) e_i + (σ_i((Θ_hat x)_i) - σ_i((Θ x)_i))` (`τ_rel > 0`,
`k + 1 > 0`), every neuron `i` satisfies `e_i ∈ L^∞([0, ∞)) ∩ L²([0, ∞))`,
`σ_i((Θ_hat x)_i) - σ_i((Θ x)_i) ∈ L²([0, ∞))`, and `e_i(t) → 0` (hence `e(t) → 0` in
`EuclideanSpace ℝ (Fin n)`). -/
theorem rnn_predictor_convergence
    {ψ : EuclideanSpace ℝ (Fin n × Fin n) → ℝ}
    {σ : Fin n → ℝ → ℝ}
    {L : Fin n → ℝ}
    {x e : ℝ → EuclideanSpace ℝ (Fin n)}
    {Θ_hat Θ_hat' : ℝ → EuclideanSpace ℝ (Fin n × Fin n)}
    {Θ : EuclideanSpace ℝ (Fin n × Fin n)} {γ τ_rel k : ℝ}
    (hγ : 0 < γ) (hL : ∀ i, 0 < L i) (hτ : 0 < τ_rel) (hk : 0 < k + 1)
    (hσ_mono : ∀ i u v, u ≤ v → σ i u ≤ σ i v)
    (hσ_lip : ∀ i u v, |σ i u - σ i v| ≤ L i * |u - v|)
    (hx_cont : ContinuousOn x (Ici (0 : ℝ)))
    (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (Θ_hat τ))
    (hΘ_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt Θ_hat (Θ_hat' t) t)
    (hlaw : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (Θ_hat r))
      ((EuclideanSpace.equiv (Fin n × Fin n) ℝ).symm (fun ij ↦
        -γ * (σ ij.1 (∑ j : Fin n, Θ_hat t (ij.1, j) * x t j) -
          σ ij.1 (∑ j : Fin n, Θ (ij.1, j) * x t j)) * x t ij.2)) t)
    (he_deriv : ∀ i : Fin n, ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ e r i)
        (-((k + 1) / τ_rel) * e t i +
          (1 / τ_rel) * (σ i (∑ j : Fin n, Θ_hat t (i, j) * x t j) -
            σ i (∑ j : Fin n, Θ (i, j) * x t j))) t) :
    (∀ i : Fin n,
      (∃ B_i ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |e t i| ≤ B_i) ∧
      IntegrableOn (fun t ↦ (σ i (∑ j : Fin n, Θ_hat t (i, j) * x t j) -
        σ i (∑ j : Fin n, Θ (i, j) * x t j)) ^ 2) (Ici (0 : ℝ)) volume ∧
      IntegrableOn (fun t ↦ e t i ^ 2) (Ici (0 : ℝ)) volume ∧
      Tendsto (fun t ↦ e t i) atTop (𝓝 0)) ∧
    Tendsto e atTop (𝓝 0) := by
  set d : Fin n → ℝ → ℝ := fun i t ↦
    σ i (∑ j : Fin n, Θ_hat t (i, j) * x t j) - σ i (∑ j : Fin n, Θ (i, j) * x t j)
  set w : Fin n → ℝ → ℝ := fun i t ↦ ∑ j : Fin n, (Θ_hat t (i, j) - Θ (i, j)) * x t j
  set V : ℝ → ℝ := fun t ↦ (1 / γ) * bregmanDivergence ψ Θ (Θ_hat t)
  set V' : ℝ → ℝ := fun t ↦ -∑ i : Fin n, w i t * d i t
  set g : ℝ → ℝ := fun t ↦ ∑ i : Fin n, (1 / L i) * d i t ^ 2
  have hΘ_cont : ContinuousOn Θ_hat (Ici (0 : ℝ)) := fun t ht ↦
    (hΘ_deriv t ht).continuousAt.continuousWithinAt
  have hx_coord : ∀ j : Fin n, ContinuousOn (fun t ↦ x t j) (Ici (0 : ℝ)) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hx_cont
  have hΘ_coord : ∀ i j : Fin n, ContinuousOn (fun t ↦ Θ_hat t (i, j)) (Ici (0 : ℝ)) :=
    fun i j ↦ (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).continuous.comp_continuousOn hΘ_cont
  have hd_cont : ∀ i : Fin n, ContinuousOn (d i) (Ici (0 : ℝ)) := fun i ↦ by
    have hσ_c : Continuous (σ i) := continuous_of_abs_sub_le (hL i) (hσ_lip i)
    have hsum1 : ContinuousOn (fun t ↦ ∑ j : Fin n, Θ_hat t (i, j) * x t j) (Ici (0 : ℝ)) :=
      continuousOn_finsetSum Finset.univ fun j _ ↦ (hΘ_coord i j).mul (hx_coord j)
    have hsum2 : ContinuousOn (fun t ↦ ∑ j : Fin n, Θ (i, j) * x t j) (Ici (0 : ℝ)) :=
      continuousOn_finsetSum Finset.univ fun j _ ↦ continuousOn_const.mul (hx_coord j)
    exact (hσ_c.comp_continuousOn hsum1).sub (hσ_c.comp_continuousOn hsum2)
  have hw_cont : ∀ i : Fin n, ContinuousOn (w i) (Ici (0 : ℝ)) := fun i ↦
    continuousOn_finsetSum Finset.univ fun j _ ↦
      ((hΘ_coord i j).sub continuousOn_const).mul (hx_coord j)
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) :=
    (continuousOn_finsetSum Finset.univ fun i _ ↦ (hw_cont i).mul (hd_cont i)).neg
  have hg_cont : ContinuousOn g (Ici (0 : ℝ)) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul ((hd_cont i).pow 2)
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦ by
    have hD : 0 ≤ bregmanDivergence ψ Θ (Θ_hat t) := by
      simpa using bregmanDivergence_ge_strongConvex (l := 0)
        (by simpa [strongConvexOn_zero] using hψ_conv) (hψ_diff t) Θ
    dsimp [V]; positivity
  have hstep : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t ∧ V' t ≤ -g t := fun t ht ↦ by
    obtain ⟨hVd, hVle⟩ :=
      rnn_predictor_lyapunov_decay hγ hL hσ_mono hσ_lip hψ_diff (hΘ_deriv t ht) (hlaw t ht)
    exact ⟨hVd, by simpa [V', g, w, d] using hVle⟩
  obtain ⟨_, hg_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn
    (fun t ht ↦ (hstep t ht).1) hV'_cont hg_cont
    (fun t _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (one_div_nonneg.mpr (hL i).le) (sq_nonneg _))
    (fun t ht ↦ (hstep t ht).2)
  have hper : ∀ i : Fin n,
      (∃ B_i ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |e t i| ≤ B_i) ∧
      IntegrableOn (fun t ↦ d i t ^ 2) (Ici (0 : ℝ)) volume ∧
      IntegrableOn (fun t ↦ e t i ^ 2) (Ici (0 : ℝ)) volume ∧
      Tendsto (fun t ↦ e t i) atTop (𝓝 0) := fun i ↦ by
    have hd_int : IntegrableOn (fun t ↦ d i t ^ 2) (Ici (0 : ℝ)) volume :=
      integrableOn_of_le_const_mul (one_div_pos.mpr (hL i)) ((hd_cont i).pow 2)
        (fun _ _ ↦ sq_nonneg _)
        (fun t _ ↦ Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (one_div_nonneg.mpr (hL j).le) (sq_nonneg (d j t)))
          (Finset.mem_univ i))
        hg_int
    have hu_L2 : IntegrableOn (fun t ↦ ((1 / τ_rel) * d i t) ^ 2) (Ici (0 : ℝ)) volume := by
      have heq : (fun t ↦ ((1 / τ_rel) * d i t) ^ 2) = fun t ↦ (1 / τ_rel) ^ 2 * d i t ^ 2 := by
        ext t; ring
      rw [heq]
      exact hd_int.const_mul _
    obtain ⟨hB, he_L2, he_lim⟩ := firstOrderFilter_tendsto_zero_of_L2 (div_pos hk hτ)
      (he_deriv i) (continuousOn_const.mul (hd_cont i)) hu_L2
    exact ⟨hB, hd_int, he_L2, he_lim⟩
  have he_lim : Tendsto e atTop (𝓝 0) := by
    have hpi : Tendsto (fun t (i : Fin n) ↦ e t i) atTop (𝓝 0) :=
      tendsto_pi_nhds.mpr fun i ↦ (hper i).2.2.2
    have hcomp := ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.tendsto 0).comp hpi
    exact hcomp.congr fun t ↦ by ext i; rfl
  exact ⟨hper, he_lim⟩

end RecurrentNeuralNetwork

end Papers.arxiv_1912_13154
